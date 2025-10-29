/*
 * mm.c - Segregated Free List + Best-fit + Advanced Realloc
 *   - 8바이트 정렬(WORD=size_t)
 *   - 프롤로그/에필로그
 *   - 즉시 병합(coalesce), 분할(place)
 *   - "고정 크기 구간 배열"로 bin을 직접 선언하여 관리
 *   - find_fit: 요청 asize가 속한 bin부터 위로 올라가며 best-fit
 *   - realloc: 다양한 제자리 확장(in-place) 최적화 적용
 */

#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <unistd.h>
#include <string.h>

#include "mm.h"
#include "memlib.h"

/*********************************************************
 * 팀 정보
 *********************************************************/
team_t team = {
    "your-team",
    "Your Name",
    "your@email",
    "",
    ""
};

/* ========================================================
 * Core sizes & macros
 * ======================================================== */

typedef size_t WORD;                 /* 32bit=4, 64bit=8 */

#define WSIZE       (sizeof(WORD))   /* word size */
#define DSIZE       (2 * WSIZE)      /* double word */
#define CHUNKSIZE   (1<<10)          /* heap extend size (4KB) */

#define MAX(x, y)   ((x) > (y) ? (x) : (y))

/* header/footer: [ ... size ... | ... | alloc(1) ] */
#define PACK(size, alloc)   ((WORD)(size) | (WORD)(alloc))
#define GET(p)              (*(WORD *)(p))
#define PUT(p, val)         (*(WORD *)(p) = (WORD)(val))

#define GET_SIZE(p)         (GET(p) & ~(WORD)0x7)
#define GET_ALLOC(p)        (GET(p) & (WORD)0x1)

/* bp는 payload 시작(= free면 pred 위치) */
#define HDRP(bp)            ((char *)(bp) - WSIZE)
#define FTRP(bp)            ((char *)(bp) + GET_SIZE(HDRP(bp)) - DSIZE)
#define NEXT_BLKP(bp)       ((char *)(bp) + GET_SIZE(HDRP(bp)))
#define PREV_BLKP(bp)       ((char *)(bp) - GET_SIZE(((char *)(bp) - DSIZE)))

#define ALIGNMENT           DSIZE
#define ALIGN(size)         (((size) + (ALIGNMENT-1)) & ~(WORD)0x7)

/* ========================================================
 * Segregated free lists 
 * [ Header | pred(WORD) | succ(WORD) | ...free payload... | Footer ]
 * ======================================================== */

#define PRED_PTR(bp)   ((char **)((char *)(bp) + 0))
#define SUCC_PTR(bp)   ((char **)((char *)(bp) + WSIZE))
#define PRED(bp)       (*PRED_PTR(bp))
#define SUCC(bp)       (*SUCC_PTR(bp))

/* bin 개수와 배열 크기는 반드시 컴파일 타임 상수 */
#define CLASS_CNT 16
#define LISTLIMIT CLASS_CNT

/* 고정 크기 구간 상한값*/
static const size_t CLASS_LIMITS[CLASS_CNT] = {
    16,     /*  <= 16B   */
    24,     /*  17~24    */
    32,     /*  25~32    */
    48,     /*  33~48    */
    64,     /*  49~64    */
    80,     /*  65~80    */
    96,     /*  81~96    */
    128,    /*  97~128   */
    192,    /* 129~192   */
    256,    /* 193~256   */
    384,    /* 257~384   */
    512,    /* 385~512   */
    768,    /* 513~768   */
    1024,   /* 769~1024  */
    2048,   /* 1025~2048 */
    (size_t)-1 /* 그 이상(무한대) */
};

/* 각 bin의 헤드 포인터 */
static char *seg_free_lists[LISTLIMIT];

/* ========================================================
 * Globals
 * ======================================================== */

static char *heap_listp = NULL;      /* 프롤로그 뒤 첫 payload */

static int   get_list_index(size_t size);
static void  insert_free_block(void *bp);
static void  remove_free_block(void *bp);

static void *extend_heap(size_t words);
static void *coalesce(void *bp);
static void *find_fit(size_t asize);     /* first-fit */
static void *place(void *bp, size_t asize);

/* ========================================================
 * mm_init - 프롤로그/에필로그 만들고 첫 가용 블록 확보
 * 동작 과정
 * 1. seg_free_list 배열을 모두 NULL로 초기화
 * 2. mem_sbrk를 호출하여 정렬 패딩(4B) + 프롤로그 헤더/푸터(8B) + 에필로그 헤더(4B) 확보
 * 3. 프롤로그 블록은 힙의 시작을, 에필로그 블록은 힙의 끝을 표시하는 경계 역할
 * 4. extend_heap을 호출하여 CHUNKSIZE만큼의 초기 가용 블록을 생성
 * 반환값:
 * 0:초기화 성공  -1:mem_sbrk 호출 실패로 초기화 실패
 * ======================================================== */
int mm_init(void)
{
    for (int i = 0; i < LISTLIMIT; ++i) seg_free_lists[i] = NULL;

    /* 프롤로그(8B) + 에필로그(8B) + padding(WSIZE) = 4*WSIZE */
    if ((heap_listp = mem_sbrk(4*WSIZE)) == (void *)-1)
        return -1;

    PUT(heap_listp, 0);                            
    PUT(heap_listp + (1*WSIZE), PACK(DSIZE, 1));  
    PUT(heap_listp + (2*WSIZE), PACK(DSIZE, 1));  
    PUT(heap_listp + (3*WSIZE), PACK(0, 1));       
    heap_listp += (2*WSIZE);                       /* payload */

    if (extend_heap(CHUNKSIZE/WSIZE) == NULL)
        return -1;
    return 0;
}

/* ========================================================
 * 주어진 size가 16개의 크기 클래스 중 어디 속하는지 찾아주는 함수
 * 1. 미리 정의된 CLASS_LIMITS 배열을 순회
 * 2. size가 CLASS_LIMITS[i]보다 작거나 같은 i를 찾음
 * 3. 해당 인덱스 i를 반환
 * ======================================================== */
static int get_list_index(size_t size)
{
    for (int i = 0; i < CLASS_CNT; ++i) {
        if (size <= CLASS_LIMITS[i]) return i;
    }
    return CLASS_CNT - 1;  /* 안전 장치 */
}

/* ========================================================
 * 가용 상태가 된 블록(bp)를 알맞은 크기 클래스의 가용 리스트에 삽입
 * 1. GET_SIZE로 블록 bp 전체의 크기를 알아냄
 * 2. get_list_index를 호출하여 이 블록이 속해야할 리스트의 인덱스를 얻음
 * 3. seg_free_lists[idx]가 가리키는 리스트의 맨 앞에 bp를 삽입(LIFO)
 *   3-1. bp의 다음 노드 SUCC(bp)를 기존의 헤드(seg_free_lists[idx])로 설정
 *   3-2. 기존 헤드가 있다면 그 노드의 이전노드를 bp로 설정
 *   3-3. 리스트의 새로운 헤드를 bp로 변경
 * 결과: 해제된 블록을 크기 그룹에 맞게 정리
 * ======================================================== */
static void insert_free_block(void *bp)
{
    size_t size = GET_SIZE(HDRP(bp));
    int idx = get_list_index(size);

    PRED(bp) = NULL;
    SUCC(bp) = seg_free_lists[idx];

    if (seg_free_lists[idx] != NULL)
        PRED(seg_free_lists[idx]) = bp;

    seg_free_lists[idx] = bp;
}

/* ========================================================
 * 할당되거나 다른 블록과 병합될 블록(bp)를 가용 리스트에서 제거
 * 1. bp의 이전 노드와 다음 노드를 서로 연결하여 bp를 리스트에서 건너뛰게함
 * 2. bp가 리스트의 헤더였다면(PRED(bp) == NULL) 리스트의 헤더를 SUCC(bp)로 변경
 * 결과:
 *      블록이 더 이상 가용 상태가 아닐 때 리스트에서 깔끔하게 제거하여 무결성 유지
 * ======================================================== */
static void remove_free_block(void *bp)
{
    size_t size = GET_SIZE(HDRP(bp));
    int idx = get_list_index(size);

    if (PRED(bp))  SUCC(PRED(bp)) = SUCC(bp);           //건너뛰기
    else           seg_free_lists[idx] = SUCC(bp);      //헤더라면 이후걸로

    if (SUCC(bp))  PRED(SUCC(bp)) = PRED(bp);           //쌍방향 연결

    PRED(bp) = SUCC(bp) = NULL;  
}

/* ========================================================
 * 현재 heap공간이 부족할 때, 운영체제부터 추가 메모리를 받아와 힙 메모리를 늘림
 * 새로 얻은 블록은 가용 블록으로 초기화
 * 1. 확장할 크기를 워드 단위로 받음(32bit = 4B, 64bit = 8B)
 * 2. 요청받은 크기를 짝수로 만듬, 더블 워드 정렬 보장
 * 3. mem_sbrk(size)를 호출하여 힙 확장 요청
 * 4. 새 가용 블록 초기화
 *   4-1. PUT(HDRP(bp), PACK(size, 0)): 새로 얻은 공간의 시작 부분에 헤더를 만듬
 *   4-2. PUT(FTRP(bp), PACK(size, 0)): 공간의 끝 부분에 푸터를 만듬
 *   4-2. PUT(HDRP(NEXT_BLKP(bp)), PACK(0, 1)): 에필로그 설정
 * 5. coalesce(bp)를 호출하여 인접 블록과 병합 시도
 * 반환값:
 *      성공시: 새로 생성된 가용 블록의 포인터 void*
 *      실패시: NULL
 * ======================================================== */
static void *extend_heap(size_t words)
{
    char *bp;
    size_t size = (words % 2) ? (words + 1) * WSIZE : words * WSIZE;

    if ((long)(bp = mem_sbrk(size)) == -1)
        return NULL;

    PUT(HDRP(bp), PACK(size, 0));                
    PUT(FTRP(bp), PACK(size, 0));                
    PUT(HDRP(NEXT_BLKP(bp)), PACK(0, 1));        

    return coalesce(bp);
}

/* ========================================================
 * 특정 메모리 블록이 free될 때 그 블록의 앞이나 뒤에 다른 가용 블록이 있다면 합침
 * 1. 인접 블록 상태 확인
 * 2. prev_alloc와 next_alloc가 가용상태라면, 이미 가용 리스트에 들어와있는 상태, 
 *    병합을 통해 이 블록들의 크기와 경계가 바뀔 것이므로 remove_free_block을 호출하여 미리 제거
 * 3. 4가지 경우에 따른 병합
 *   3-1. 이전 블록만 가용:
 *      3-1-1: 이전 블록과 현재 블록 사이즈를 합침
 *      3-1-2: 이전 블록 헤더와 현재 블록 푸터에 크기정보 갱신
 *      3-1-3: bp포인터를 이전 블록 헤더로 갱신
 *   3-2. 다음 블록만 가용:
 *      3-2-1: 현재 블록과 다음 블록을 합침
 *      3-2-2: 새로운 크기를 갱신하고 현재 블록의 헤더와 다음 블록의 푸터에 크기 갱신
 *   3-3. 양쪽 모두 가용:
 *      3-3-1. 사이즈 합침
 *      3-3-2. 헤더, 푸터 넣음
 *      3-3-3. bp 이전 헤더로 갱신
 *   3-4. 양쪽 할당됨:
 *      암것도 안함
 * 4. 가용 리스트에 삽입 및 시작 포인터 반환
 * 반환값:
 *  새로 만들어진(혹은 기존) bp의 시작 포인터
 * ======================================================== */ 
static void *coalesce(void *bp)
{
    size_t prev_alloc = GET_ALLOC(FTRP(PREV_BLKP(bp))); //이전 블록의 시작주소(푸터)
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(bp))); //다음 블록의 시작주소(헤더)
    size_t size       = GET_SIZE(HDRP(bp));

    if (!prev_alloc) remove_free_block(PREV_BLKP(bp));
    if (!next_alloc) remove_free_block(NEXT_BLKP(bp));

    if (!prev_alloc && next_alloc) {
        size += GET_SIZE(HDRP(PREV_BLKP(bp)));
        PUT(FTRP(bp),            PACK(size, 0));
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0));
        bp = PREV_BLKP(bp);
    } else if (prev_alloc && !next_alloc) {
        size += GET_SIZE(HDRP(NEXT_BLKP(bp)));
        PUT(HDRP(bp), PACK(size, 0));
        PUT(FTRP(bp), PACK(size, 0));
    } else if (!prev_alloc && !next_alloc) {
        size += GET_SIZE(HDRP(PREV_BLKP(bp))) + GET_SIZE(HDRP(NEXT_BLKP(bp)));
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0));
        PUT(FTRP(NEXT_BLKP(bp)), PACK(size, 0));
        bp = PREV_BLKP(bp);
    } else {
    }

    insert_free_block(bp);
    return bp;
}

/* ========================================================
 * 할당하려는 크기(asize)를 담을 수 있는 가장 적합한(best-fit) 가용 블록을 찾아냄
 * 1. 할당하려는 리스트의 인덱스를 사이즈로 찾음
 * 2. 해당 인덱스에 있는 블록들을 순회하며 asize와의 크기 차이가 가장 작은 블록을 찾음
 * 3. 만약 해당 인덱스에서 찾지 못한다면 다음 리스트의 인덱스로 넘어감
 * 4. 최적의 블록을 찾으면 그 블록의 bp를, 찾지 못하면 NULL을 반환
 * 반환값:
 *   성공시: bp
 *   실패시: NULL
 * ======================================================== */
static void *find_fit(size_t asize)
{
    void *best_bp = NULL;
    size_t min_diff = (size_t)-1; // 가장 작은 크기 차이를 저장
    int idx = get_list_index(asize);

    for (; idx < LISTLIMIT; ++idx) {
        for (char *bp = seg_free_lists[idx]; bp != NULL; bp = SUCC(bp)) {
            size_t current_size = GET_SIZE(HDRP(bp));
            if (current_size >= asize) {
                size_t diff = current_size - asize;
                if (diff < min_diff) {
                    min_diff = diff;
                    best_bp = bp;
                }
            }
        }
        // 현재 bin에서 최적의 블록을 찾았다면 더 큰 bin을 탐색할 필요 없음
        if (best_bp != NULL) {
            return best_bp;
        }
    }
    return best_bp; // 찾지 못했다면 NULL 반환
}

/* ========================================================
 * find_fit이 찾아낸 가용 블록에 요청된 크기 asize만큼을 실제로 할당,
 * 남는 블록이 충분하면 블록을 분할
 * [개선] binary 트레이스 최적화를 위해 할당 방향을 조절
 * 1. bp의 전체 크기 확인
 * 2. 이 블록은 이제 할당될것이므로 가용 리스트에서 제거
 * 3. csize-asize로 남는 공간의 크기를 계산
 * 4. 할당 처리
 *   4-1. 남는 공간이 최소 크기(2*DSIZE)보다 작으면 분할하지 않고 통째로 할당
 *   4-2. 요청 크기가 96바이트 이상이면 '큰 블록'으로 간주하여,
 *        가용 블록의 **뒷부분**에 할당하고 앞부분을 새로운 가용 블록으로 남김
 *   4-3. 요청 크기가 96바이트 미만이면 '작은 블록'으로 간주하여,
 *        가용 블록의 **앞부분**에 할당하고 뒷부분을 새로운 가용 블록으로 남김
 * ======================================================== */
static void *place(void *bp, size_t asize)
{
    size_t csize = GET_SIZE(HDRP(bp));
    remove_free_block(bp);
    size_t remainder = csize - asize;

    // 남는 공간이 최소 블록 크기보다 작으면 분할하지 않고 통째로 사용
    if (remainder < 2 * DSIZE) {
        PUT(HDRP(bp), PACK(csize, 1));
        PUT(FTRP(bp), PACK(csize, 1));
        return bp;
    }
    // 요청 크기가 96바이트 이상이면 '큰 블록'으로 간주
    else if (asize >= 96) {
        // 큰 블록은 가용 블록의 뒤쪽에 할당
        PUT(HDRP(bp), PACK(remainder, 0));
        PUT(FTRP(bp), PACK(remainder, 0));
        insert_free_block(bp);

        void *new_bp = NEXT_BLKP(bp);
        PUT(HDRP(new_bp), PACK(asize, 1));
        PUT(FTRP(new_bp), PACK(asize, 1));
        return new_bp;
    }
    else {
        // 작은 블록은 가용 블록의 앞쪽에 할당
        PUT(HDRP(bp), PACK(asize, 1));
        PUT(FTRP(bp), PACK(asize, 1));
        void *nbp = NEXT_BLKP(bp);
        PUT(HDRP(nbp), PACK(remainder, 0));
        PUT(FTRP(nbp), PACK(remainder, 0));
        coalesce(nbp);
        return bp;
    }
}

/* ========================================================
 * 요청받은 size만큼의 블록을 할당하고, 그 블록의 payload 시작주소를 반환
 * 동작과정:
 * 1. 요청 size가 NULL이면 반환하고 종료
 * 2. 요청 size에 헤더/푸터(8B)와 정렬 요구사항을 반영하여 실제 할당해야할 블록크기 asize를 계산
 *    최소 블록 크기는 16바이트
 * 3. find_fit(asize)를 호출하여 가용 리스트에서 asize를 담을 수 있는 최적의 블록을 찾음
 * 4. 블록을 찾은 경우 place(bp, asize)를 호출하여 해당 블록을 할당 상태로 만듬
 * 5. 블록을 못 찾으면 extend_heap으로 힙을 확장하고, 새 공간에 place를 호출
 * 반환값: 
 * payload 시작 void * 주소 (성공시)
 * NULL (실패시)
 * ======================================================== */
void *mm_malloc(size_t size)
{
    if (size == 0) return NULL;

    size_t asize = (size <= DSIZE) ? 2*DSIZE
                    : DSIZE * ((size + DSIZE + (DSIZE - 1)) / DSIZE);

    char *bp = find_fit(asize);
    if (bp != NULL) {
        bp = place(bp, asize);
        return bp;
    }
    
    //블록 못찾은경우
    size_t extendsize = MAX(asize, CHUNKSIZE);
    if ((bp = extend_heap(extendsize / WSIZE)) == NULL) return NULL;

    bp = place(bp, asize);
    return bp;
}

/* ========================================================
 * 이전에 malloc이나 realloc으로 할당받았던 메모리블록을 해제하여 사용가능하게 만듬
 * 1. bp 포인터를 이용하여 해당 블록의 헤더와 푸터를 찾음
 * 2. 헤더와 푸터 할당비트를 0으로 변경하여 가용 상태로 변경
 * 3. coalesce(bp)를 호출하여 이 블록의 이전 또는 다음블록이 가용상태라면 병합
 * ======================================================== */ 
void mm_free(void *bp)
{
    size_t size = GET_SIZE(HDRP(bp));
    PUT(HDRP(bp), PACK(size, 0));
    PUT(FTRP(bp), PACK(size, 0));
    coalesce(bp);
}

/* ========================================================
 * 기존에 할당된 메모리 블록(ptr)의 크기를 새로운 크기(size)로 변경하는 것
 * 1. 기본 케이스 처리: ptr이 NULL이거나 size가 0인 예외를 먼저 처리
 * 2. 크기 축소(가장 간단한 최적화): 요청한 크기가 기존보다 작으면 제자리에서 줄이고
 *    남는 부분을 가용 블록으로 만들어 메모리 낭비를 막음.
 * 3. 크기 확장 (In-place): 요청한 크기가 기존보다 클 때, 데이터 복사를 피하기 위해
 *    현재 위치에서 확장할 수 있는지 확인해봄
 *   3-1. 방법 A(뒤 블록 흡수): 바로 뒤의 블록이 가용 상태이고, 두 블록을 합친 크기가
 *          요청을 만족하면 뒤 블록을 흡수하여 확장
 *   3-2. 방법 B(힙 끝 확장): 현재 블록이 힙의 맨 끝에 있다면 mem_sbrk를 호출하여
 *          필요한 만큼 힙을 늘림
 * 4. 크기 확장(최소한의 이동): 바로 앞 블록이 가용이고 앞/현재/뒤 블록을 합쳐 요청을
 *    만족할 수 있다면 데이터를 앞 블록 위치로 이동(memmove)시켜 공간을 확보
 * 5. 최후의 수단(Fallback): 위의 모든 최적화가 실패하면, 가장 기본적인 방법을 사용
 *   5-1. mm_malloc으로 새 블록을 할당하고, memcpy로 데이터를 복사한 뒤, mm_free로 기존 블록 해제
 * ======================================================== */
void *mm_realloc(void *ptr, size_t size)
{
    if (ptr == NULL) return mm_malloc(size);
    if (size == 0)   { mm_free(ptr); return NULL; }

    size_t asize = (size <= DSIZE) ? 2*DSIZE
                    : DSIZE * ((size + DSIZE + (DSIZE - 1)) / DSIZE);

    size_t oldsize = GET_SIZE(HDRP(ptr));

    /* 1) 축소: 제자리 split */
    if (asize <= oldsize) {
        // printf("realloc: path 1 (shrink)\n");
        size_t remain = oldsize - asize;
        if (remain >= 2*DSIZE) {
            PUT(HDRP(ptr), PACK(asize, 1));
            PUT(FTRP(ptr), PACK(asize, 1));
            void *nbp = NEXT_BLKP(ptr);
            PUT(HDRP(nbp), PACK(remain, 0));
            PUT(FTRP(nbp), PACK(remain, 0));
            coalesce(nbp);
        }
        return ptr;
    }

    /* 2) 확장: 뒤 블록이 free면 흡수 (안정화된 버전) */
    void *next = NEXT_BLKP(ptr);
    if (!GET_ALLOC(HDRP(next))) {
        size_t comb = oldsize + GET_SIZE(HDRP(next));
        if (comb >= asize) {
            remove_free_block(next);
            size_t remain = comb - asize;
            if (remain >= 2*DSIZE) {
                PUT(HDRP(ptr), PACK(asize, 1));
                PUT(FTRP(ptr), PACK(asize, 1));
                void *nbp = NEXT_BLKP(ptr);
                PUT(HDRP(nbp), PACK(remain, 0));
                PUT(FTRP(nbp), PACK(remain, 0));
                coalesce(nbp);
            } else {
                PUT(HDRP(ptr), PACK(comb, 1));
                PUT(FTRP(ptr), PACK(comb, 1));
            }
            return ptr;
        }
    }

    /* 3) 힙 말단: sbrk로 확장 */
    if (GET_SIZE(HDRP(next)) == 0 && GET_ALLOC(HDRP(next)) == 1) {
        // printf("realloc: trying path 3 (extend heap end)\n");
        size_t need = asize - oldsize;
        void *brk = mem_sbrk(need);
        if (brk != (void *)-1) {
            size_t newsize = oldsize + need;
            PUT(HDRP(ptr), PACK(newsize, 1));
            PUT(FTRP(ptr), PACK(newsize, 1));
            PUT(HDRP(NEXT_BLKP(ptr)), PACK(0, 1));
            return ptr;
        }
    }

    /* 4) 앞 블록이 free면 앞으로 당겨 확장 (memmove 1회) */
    void *prev = PREV_BLKP(ptr);
    if (!GET_ALLOC(HDRP(prev))) {
        // printf("realloc: trying path 4 (move to prev)\n");
        /* prev는 리스트에서 제거 */
        remove_free_block(prev);

        size_t comb = GET_SIZE(HDRP(prev)) + oldsize;

        /* 뒤 free까지도 사용 */
        size_t total = comb;
        void *next2 = NEXT_BLKP(ptr);
        int used_next2 = 0;
        if (!GET_ALLOC(HDRP(next2))) {
            remove_free_block(next2);
            total += GET_SIZE(HDRP(next2));
            used_next2 = 1;
        }

        if (total >= asize) {
            void *newbp = prev;
            size_t remain = total - asize;

            /* 데이터 앞쪽으로 이동 (겹침 가능 → memmove) */
            size_t payload = oldsize - DSIZE; //순수한 payload 사이즈 계산
            /*memmove(newbp, ptr, payload): ptr의 코드를 newbp로 옮김, memcpy와 달리 안전한 복사를 보장*/
            memmove(newbp, ptr, payload); 

            PUT(HDRP(newbp), PACK(asize, 1));
            PUT(FTRP(newbp), PACK(asize, 1));

            if (remain >= 2*DSIZE) {
                void *nbp = NEXT_BLKP(newbp);
                PUT(HDRP(nbp), PACK(remain, 0));
                PUT(FTRP(nbp), PACK(remain, 0));
                coalesce(nbp);
            } else if (used_next2) {
                /* 사용 후 남은 것이 없으면 끝. (already merged) */
            }
            return newbp;
        } else {
            /* 실패했으면 되돌리기 */
            insert_free_block(prev);
            if (used_next2) insert_free_block(next2);
        }
    }

    /* 5) fallback: 새로 할당 → 복사 → 기존 free */
    // printf("realloc: path 5 (fallback) - SLOW PATH!\n");
    void *newp = mm_malloc(size);
    if (newp == NULL) return NULL;

    size_t oldpayload = oldsize - 2*WSIZE;
    size_t copysz = (size < oldpayload) ? size : oldpayload;
    memcpy(newp, ptr, copysz);
    mm_free(ptr);
    return newp;
}
