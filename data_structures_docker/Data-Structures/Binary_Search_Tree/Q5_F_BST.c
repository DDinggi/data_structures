//////////////////////////////////////////////////////////////////////////////////

/* CE1007/CZ1007 Data Structures
Lab Test: Section F - Binary Search Trees Questions
Purpose: Implementing the required functions for Question 5
		 Implementing 'remove node' operation for BST*/
//////////////////////////////////////////////////////////////////////////////////

#include <stdio.h>
#include <stdlib.h>

//////////////////////////////////////////////////////////////////////////////////

typedef struct _bstnode{
	int item;
	struct _bstnode *left;
	struct _bstnode *right;
} BSTNode;   // You should not change the definition of BSTNode

typedef struct _stackNode{
	BSTNode *data;
	struct _stackNode *next;
}StackNode; // You should not change the definition of StackNode

typedef struct _stack
{
	StackNode *top;
}Stack; // You should not change the definition of Stack

///////////////////////// function prototypes ////////////////////////////////////

// You should not change the prototypes of these functions
void postOrderIterativeS2(BSTNode *root);

void insertBSTNode(BSTNode **node, int value);

void push(Stack *stack, BSTNode *node);
BSTNode *pop(Stack *s);
BSTNode *peek(Stack *s);
int isEmpty(Stack *s);
void removeAll(BSTNode **node);
BSTNode* removeNodeFromTree(BSTNode *root, int value);

///////////////////////////// main() /////////////////////////////////////////////

int main()
{
	int c, i;
	c = 1;

	//Initialize the Binary Search Tree as an empty Binary Search Tree
	BSTNode * root;
	root = NULL;

	printf("1: Insert an integer into the binary search tree;\n");
	printf("2: Print the post-order traversal of the binary search tree;\n");
	printf("0: Quit;\n");


	while (c != 0)
	{
		printf("Please input your choice(1/2/0): ");
		scanf("%d", &c);

		switch (c)
		{
		case 1:
			printf("Input an integer that you want to insert into the Binary Search Tree: ");
			scanf("%d", &i);
			insertBSTNode(&root, i);
			break;
		case 2:
			printf("The resulting post-order traversal of the binary search tree is: ");
			postOrderIterativeS2(root); // You need to code this function
			printf("\n");
			break;
		case 0:
			removeAll(&root);
			break;
		default:
			printf("Choice unknown;\n");
			break;
		}

	}

	return 0;
}

//////////////////////////////////////////////////////////////////////////////////

void postOrderIterativeS2(BSTNode *root)
{
	if(root == NULL){return;} //역순 + 오른쪽으로 돌기
	Stack stack;
	stack.top = NULL;
	BSTNode *current = root;
	Stack stack2;
	stack2.top = NULL;
	while(!isEmpty(&stack)){pop(&stack);}
	
	while(current != NULL || !isEmpty(&stack)){
		while(current != NULL){
			push (&stack2, current);
			push(&stack, current);
			current = current->right;
		}
		current = pop(&stack);
		current = current->left;
	}
	while(!isEmpty(&stack2)){printf("%d ", pop(&stack2)->item);}
}

	// Stack stack1, stack2;
	// stack1.top = NULL;
	// stack2.top = NULL;
	// push(&stack1, root);

	// while(!isEmpty(&stack1)){
	// 	BSTNode *node = pop(&stack1);
	// 	push(&stack2, node);
	// 	if(node->left != NULL){push(&stack1, node->left);}
	// 	if(node->right != NULL){push(&stack1, node->right);}
	// }
	// while(!isEmpty(&stack2)){
	// 	printf("%d", pop(&stack2)->item);
	// }
    


static BSTNode* findMin(BSTNode* node) {
    // 가장 왼쪽 아래에 있는 노드가 최솟값이므로 찾아 반환합니다.
    while (node && node->left != NULL) {
        node = node->left;
    }
    return node;
}

BSTNode* removeNodeFromTree(BSTNode *root, int value)	//이건 피드백 괜찮습니다.
{
    if (root == NULL) return NULL;

    if (value < root->item) {
        // 왼쪽 서브트리에서 삭제 후, 연결 갱신
        root->left = removeNodeFromTree(root->left, value);
    } else if (value > root->item) {
        // 오른쪽 서브트리에서 삭제 후, 연결 갱신
        root->right = removeNodeFromTree(root->right, value);
    } else {
        // 삭제 대상 노드 발견
        if (root->left == NULL && root->right == NULL) {
            // 1) 리프 노드
            free(root);
            return NULL;
        } else if (root->left == NULL) {
            // 2) 오른쪽 자식만 있음
            BSTNode *r = root->right;
            free(root);
            return r;
        } else if (root->right == NULL) {
            // 3) 왼쪽 자식만 있음
            BSTNode *l = root->left;
            free(root);
            return l;
        } else {
            // 4) 두 자식 모두 있음 → 후계자(오른쪽 서브트리의 최소값)로 대체
            BSTNode *succ = findMin(root->right);
            root->item = succ->item;
            // 후계자 노드를 오른쪽 서브트리에서 제거
            root->right = removeNodeFromTree(root->right, succ->item);
        }
    }
    return root;
}

void insertBSTNode(BSTNode **node, int value){
	if (*node == NULL)
	{
		*node = malloc(sizeof(BSTNode));

		if (*node != NULL) {
			(*node)->item = value;
			(*node)->left = NULL;
			(*node)->right = NULL;
		}
	}
	else
	{
		if (value < (*node)->item)
		{
			insertBSTNode(&((*node)->left), value);
		}
		else if (value >(*node)->item)
		{
			insertBSTNode(&((*node)->right), value);
		}
		else
			return;
	}
}

//////////////////////////////////////////////////////////////////////////////////

void push(Stack *stack, BSTNode * node)
{
	StackNode *temp;

	temp = malloc(sizeof(StackNode));

	if (temp == NULL)
		return;
	temp->data = node;

	if (stack->top == NULL)
	{
		stack->top = temp;
		temp->next = NULL;
	}
	else
	{
		temp->next = stack->top;
		stack->top = temp;
	}
}


BSTNode * pop(Stack * s)
{
	StackNode *temp, *t;
	BSTNode * ptr;
	ptr = NULL;

	t = s->top;
	if (t != NULL)
	{
		temp = t->next;
		ptr = t->data;

		s->top = temp;
		free(t);
		t = NULL;
	}

	return ptr;
}

BSTNode * peek(Stack * s)
{
	StackNode *temp;
	temp = s->top;
	if (temp != NULL)
		return temp->data;
	else
		return NULL;
}

int isEmpty(Stack *s)
{
	if (s->top == NULL)
		return 1;
	else
		return 0;
}


void removeAll(BSTNode **node)
{
	if (*node != NULL)
	{
		removeAll(&((*node)->left));
		removeAll(&((*node)->right));
		free(*node);
		*node = NULL;
	}
}