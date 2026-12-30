import WhyFPMatters.Modules.Tree

/- Glueing Functions Together

This is the first kind of glue. Demonstrated with 
summing a list.

See the schema of the List datatype.
Two constructors. One of the empty list,
and one of a head element and a tail list.

So this is a linked list.
-/

#print List /- >>>
inductive List.{u} : Type u → Type u
number of parameters: 1
constructors:
List.nil : {α : Type u} → List α
List.cons : {α : Type u} → α → List α → List α
-/

def l1 : List Nat := List.nil
#eval l1 -- >>> []

def l2 : List Nat := List.cons 1 (List.cons 2 (List.cons 3 List.nil))
#eval l2 -- >>> [1, 2, 3]

/- We have a recursive sum function for adding up
the elements of a list.
-/

def naiveSum (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: xs => x + naiveSum xs

#eval naiveSum [1, 2, 3] -- >>> 6

/- You can extract the only important parts to computing
a sum. They are the value to assign to [], `0`, and the operator
for combining the head and recursive call on the tail, `+`.

We see the first necessity appear. We can define this generally
for a List of any type α by stating that there is an implicit
argument to the reduce function {α : Type}

So Lean knows that this is to be figured out from the expression
calling the reduce function.
-/

def reduce {α : Type} (op : α → α → α) (initialValue : α) : List α → α
  | [] => initialValue
  | x :: xs => op x (reduce op initialValue xs)

-- def sum := reduce (· + ·) 0
def sum {α : Type} [HAdd α α α] [OfNat α 0] (xs : List α) : α :=
  reduce (· + ·) 0 xs

#eval sum [1, 2, 3, 4] -- >>> 10


/- Using this, we can define the product almost immediately 
since this can be expressed as reduce with a different initialValue and op
-/

def product := reduce (· * ·) 1
#eval product [1, 2, 3, 4] -- >>> 24


/- We can determine if any element of a boolean 
list is true again just by using reduce
-/

def anyTrue := reduce (· || ·) false
#eval anyTrue [false, true, false] -- >>> true
#eval anyTrue [false, false, false] -- >>> false
#eval anyTrue [true, true, true] -- >> true

/- We can determine if all elements of a list of
booleans is true, again using reduce
-/

def allTrue := reduce (· && ·) true
#eval allTrue [false, true, false] -- >>> false
#eval allTrue [false, false, false] -- >>> false
#eval allTrue [true, true, true] -- >>> true


/- Thinking about `reduce f a` a bit more, you can think of it
as replacing every occurence of List.cons with f and every
instance of List.nil with a.

.cons 1 (.cons 2 (.cons 3 (.cons 4 .nil)))
→
f 1 (f 2 (f 3 (f 4 a)))

Thus `reduce cons nil` is the identity operation on lists, just
copying the list.

.cons : α → List α → List α
.nil : List α
-/

def badCopy {α : Type} : List α → List α := reduce (List.cons) List.nil 
/- >>>
Application type mismatch: The argument
  List.cons
has type
  ?m.2 → List ?m.2 → List ?m.2
but is expected to have type
  List ?m.5 → List ?m.5 → List ?m.5
in the application
  reduce List.cons
<<<

The issue is that reduce's definition is too restrictive.

reduce : (α → α → α) → α → List α → α

It requires that the operation be homogeneous,

but cons : α → List α → List α is heterogeneous. So
defining Hreduce to be heterogeneous reduction we get
-/

def Hreduce {α β : Type} (op : α → β → β) (initialValue : β) : List α → β
  | [] => initialValue
  | x :: xs => op x (Hreduce op initialValue xs)

def copy {α : Type} : List α → List α := Hreduce List.cons List.nil
#eval copy [1, 2, 3] -- >>> [1, 2, 3]

/- Now think about appending

[1, 2, 3] ++ [4, 5, 6] = [1, 2, 3, 4, 5, 6]

Now A = [1, 2, 3] = .cons 1 (.cons 2 (.cons 3 .nil))
and B = [3, 4, 5] = .cons 4 (.cons 5 (.cons 6 .nil))

So if we know our Hreduce function switches .cons for op 
and .nil for initialValue. We can create the append operation

A.append B = append A B = (Hreduce .cons B) A

Again, this necessitates Hreduce since the operation, .cons,
is heterogeneous.
-/

def append {α : Type} : List α → List α → List α := fun A B => Hreduce List.cons B A
#eval append [1, 2, 3] [4, 5, 6] -- >>> [1, 2, 3, 4, 5, 6]


/- We can make a function to double elements of a list
[1, 2, 3] -> [2, 4, 6]
replaces .cons → doubleandcons
where doubleandcons := fun x => .cons (2 * x)
replaces .nil → .nil

Now we need another feature of Lean. We must specify that this 
function can work for any type α so long as there is an instance
of the HMul type class for Nat α α so that we can sensibly
use 2 * x in the function implementation. This means we have an 
instance implicit in the definition of doubleAndCons and doubleAll
-/

def naiveDoubleAndCons {α : Type} [HMul Nat α α] (x : α) (xs : List α) : List α :=
  List.cons (2 * x) xs

def naiveDoubleAll {α : Type} [HMul Nat α α] : List α → List α :=
  Hreduce naiveDoubleAndCons List.nil

#eval naiveDoubleAll [1, 2, 3] -- >>> [2, 4, 6]

/- Down the rabbit hole we descend. We can modularise
doubleAndCons more by generalising the operation to perform
on x.

And then we can notice that this big 
Hreduce doubleAndCons List.nil : List α → List α
is actually mapping the double operation on the list
so we generalise out this mapping as well.
-/

def fAndCons {α β : Type} (f : α → β) : α → List β → List β :=
  fun x xs => List.cons (f x) xs

def double {α : Type} [HMul Nat α α] (x : α) : α :=
  2 * x

def map {α β : Type} (f : α → β) : List α → List β :=
  fun xs => Hreduce (fAndCons f) List.nil xs

def doubleAll {α : Type} [HMul Nat α α] : List α → List α :=
  map double

#eval doubleAll [1, 2, 3] -- >>> [2, 4, 6]

/- Map is another generally useful function

We finish by showing that using just what we have, we
can even sum the values in a matrix represented
as a List (List α)

To sum this matrix, we sum each interior list
and then sum the resulting list
-/

abbrev Matrix α := List (List α)

def sumMatrix {α : Type} [HAdd α α α] [OfNat α 0] (m : Matrix α) : α :=
  sum (map sum m)

def matrix := [[1, 2], [3, 4]]
#eval sumMatrix matrix -- >>> 10


/- Ok, we have done a lot of things here.
What is the takeaway? Basically, lean is hella
modulizable, and the simple tasks of prod, sum, append,
copy, doubleAll etc are easily modularised into an extremely
powerful set of base functions map, Hreduce, fAndCons

One imagines (I will try it in a bit) that this
is not quite as simple to do in python or c++
-/


/- We can look to trees for another example

inductive Tree (α : Type) where
  | node : α → List (Tree α) → Tree α

defined in WhyFPMatters.Modules.Tree along with
instance [ToString α] : Repr (Tree α) where ...
so that we can show them in the InfoView
-/

/- Note that this is muddling the constructor Tree.node with 
those of List.cons and List.nil
-/
def exampleTree : Tree Nat :=
  .node 1 
    (.cons (.node 2 .nil)
      (.cons (.node 3
        (.cons (.node 4 .nil) .nil)) .nil))

#eval exampleTree
/->>>
    1 o
     / \
    /   \
   /     \
2 o       o 3
          |
          |
          |
          o 4
<<<-/

/- We have three constructors to replace now, one for
node, one for cons, and one for nil
-/

#print Hreduce
/->>>
def Hreduce : {α β : Type} → (α → β → β) → β → List α → β :=
fun {α β} op initialValue x => List.brecOn x (Hreduce._f op initialValue)
<<<-/


/- I can't lie, I had to use claude to get this, it is an absolute beast
and I tried defining Tree a bunch of slightly incorrect
ways.

like
inductive Tree (α : Type) where
  | nil : Tree α
  | cons : Tree α → List (Tree α) → Tree α
  | node : α → List (Tree α) → Tree α

or
inductive Tree (α : Type) where
 | leaf : Tree α
 | branch : α → List (Tree α) → Tree α

I think this one is equivalent almost, but we sort of have two empty tree 
objects, one for [] and one for leaf, so getting rid of 
leaf is the right move. The definition of tree given by Hughes
does not allow for the completely empty tree, whereas the inclusion
of leaf does.

We use mutual to define two mutually dependant functions.
-/

mutual
def redtree {α β γ : Type} 
    (f : α → γ → β) -- replaces Tree.node constructor
    (g : β → γ → γ) -- replaces List.cons constructor
    (a : γ)         -- replaces List.nil  constructor
    : Tree α → β
  | .node x subtrees =>
    f x (redforest f g a subtrees)

def redforest {α β γ : Type}
    (f : α → γ → β) -- replaces Tree.node constructor
    (g : β → γ → γ) -- replaces List.cons constructor
    (a : γ)         -- replaces List.nil  constructor
    : List (Tree α) → γ
  | .nil => a
  | .cons subtree subtrees => g (redtree f g a subtree) (redforest f g a subtrees)
end

/- The types of the functions f, g, a in the above might seem a little confusing. But they
are just general representations of node, cons, and nil resp.

If we have Tree α

  node : α → List (Tree α) → Tree α
let β := Tree α ⇒ node : α → List β → β
let γ := List β ⇒ node : α → γ → β

  cons : Tree α → List (Tree α) → List (Tree α)
β = Tree α ⇒ cons : β → List β → List β
γ = List β ⇒ cons : β → γ → γ

  nil : List (Tree α)
β = Tree α ⇒ nil : List β
γ = List β ⇒ nil : γ


As is often the case with these sorts of things, the functions almost write themselves 
after we have the type signature correct. This is a lesson we learned while going through 
monads in the Functional Programming in Lean docs.

def redtree {α β γ : Type} 
    (f : α → γ → β) -- replaces Tree.node constructor
    (g : β → γ → γ) -- replaces List.cons constructor
    (a : γ)         -- replaces List.nil  constructor
    : Tree α → β
  _

We are going to have to immediately break down the Tree α into constructors

  | node x subtrees => _

We need to make a beta out of our `node x subtrees`, we know that f produces a β
when given a α and γ. We know that (x : α)

  | .node x subtrees => f x _

Now we are reducing this tree so we have applied the reduction to x, and now need to 
make sure the second arg to f has had the reduction as well. Taking a List (Tree α) and
applying the transformations f, g, a to it

  | .node x subtrees => f x (redforest f g a subtrees)


Then we move on to the redforest function

def redforest {α β γ : Type}
    (f : α → γ → β) -- replaces Tree.node constructor
    (g : β → γ → γ) -- replaces List.cons constructor
    (a : γ)         -- replaces List.nil  constructor
    : List (Tree α) → γ
  _

We break the list into its constructors with match

  | .nil => _
  | .cons subtree subtrees => _

For .nil we need to make a γ, remember a is exactly what we intended to replace
.nil with. And we said we would replace .cons with g

  | .nil => a
  | .cons subtree subtrees => g _ _

Now g takes a β and γ and produces a γ. subtree is a β and subtrees is a γ
So it makes sense that they will slot in somehow, but remember. We want to apply the reduction
to these. So we need to reduce the subtree, and reduce the subtrees.
Oh! redtree reduces a tree, and redforest reduces a list of trees.

  | .nil => a
  | .cons subtree subtrees => g (redtree f g a subtree) (redforest f g a subtrees)

Oh would you look at that, the functions are complete.

So the takeaway here is KNOW YOUR TYPES SUPER FUCKING WELL, writing the type
signature correctly is such an unlock since Lean's types are so expressive
that a working type signature is most of the work for a working implementation


The only real question I have now is what motivates the programmer to go straight to
{α β γ : Type} and general function signatures instead of {α : Type} and forcing
List (Tree α) and Tree α ???

I guess we take the lesson form reduce and Hreduce

So one might make a first guess that redtree is turning Tree α → α 
as we have in reduce

redtree (f : α → List (Tree α) → Tree α)
        (g : Tree α → List (Tree α) → List (Tree α))
        (a : List (Tree α)) 
        : Tree α → α

This is actually wrong! We make the naive type signature further down.

Ahh this last hurdle is evading me. I leave it for now, we have learned lots.

-- TODO complete this little side mission to motivate redtree so that we understand 
-- how to make redtree ourselves.

Ok, having thought about it I think it comes from generalising the most simple concept
upwards??? That means the nil. There is a bit of confusion in my mind where we
don't have the generalisations of the types before affect the types after.

For instance the generalisation takes Tree α to β in f, g but Tree α remains in the 
signature after the brackets. And instead the α becomes a β ???

Hmm no. I think that considering the actual goal instead of type signatures will
fix things up. So with naive reduce we wanted to take some arguments and then
transform List α → α, and the generalisation comes from saying "ok, but what
if we don't force it to output the same type as the one specifying the List"

For instance we could turn each element of the list into strings and then concat
the strings, so we could make the return type : List α → β

Then look at the signatures of the arguments to see how we facilitate this. Where
f slots in where cons is, and a where nil is.

reduce (f : α → α → α) (a : α) : List α → β
  | .nil => a
  | .cons x xs => f x (reduce f a xs)

So a must be type β for the first case to match the finish
type

reduce (f : α → α → α) (a : β) : List α → β

The output of (f _ _) must also be β to make it work

reduce (f : α → α → β) (a : β) : List α → β

Looking at the call the second argument to f is provided
by recusively calling the function at hand. Since we changed
that return type to β we know the second argument of f must
also be type beta.

reduce (f : α → β → β) (a : β) : List α → β

there we go.


Now circling back to generalising redtree and redforest
Let's start with naive implementations. Everything is an α

mutual
def redtree {α : Type} 
    (f : α → α → α) -- replaces Tree.node constructor
    (g : α → α → α) -- replaces List.cons constructor
    (a : α)         -- replaces List.nil  constructor
    : Tree α → α
  | .node x subtrees =>
    f x (redforest f g a subtrees)

def redforest {α : Type}
    (f : α → α → α) -- replaces Tree.node constructor
    (g : α → α → α) -- replaces List.cons constructor
    (a : α)         -- replaces List.nil  constructor
    : List (Tree α) → α
  | .nil => a
  | .cons subtree subtrees => g (redtree f g a subtree) (redforest f g a subtrees)
end

If we generalise them both to a different but same return type
maybe that gets us some of the way. so make them Tree α → β and
List (Tree α) → β. 

Motivating example:
what about if we wanted to transform a Tree Nat by turning each
nat into an Int by negating it and then summing these negative values
Thus our desired return type would be Int ≠ Nat. Generally Tree α → β

This motivates the following changes (we go one
type change at a time for demonstration purposes):
- (a : β) to satisfy types on .nil case of redforest
- (g : α → α → β) for the same reason on .cons case in redforest
- (g : α → β → β) since the second arg of g is recursive call to redforest
  which returns a β
- (g : β → β → β) since first arg of g is call to redtree
  which returns a β
- (f : α → α → β) to satisfy type of .node case in redtree
- (f : α → β → β) since second arg of f is a call to redforest
  which returns a β

mutual
def redtree {α β : Type} 
    (f : α → β → β) -- replaces Tree.node constructor
    (g : β → β → β) -- replaces List.cons constructor
    (a : β)         -- replaces List.nil  constructor
    : Tree α → β
  | .node x subtrees =>
    f x (redforest f g a subtrees)

def redforest {α : Type}
    (f : α → β → β) -- replaces Tree.node constructor
    (g : β → β → β) -- replaces List.cons constructor
    (a : β)         -- replaces List.nil  constructor
    : List (Tree α) → β
  | .nil => a
  | .cons subtree subtrees => g (redtree f g a subtree) (redforest f g a subtrees)
end

Ok now the definition is truly general to return type β. The next upgrade
comes from asking "why necessitate that redforest and redtree return the
same type?" what if redforest returned a γ instead of a β. 

Motivating example:
Negating each Nat node to an Int and then returning that tree
on the tree. So taking a Tree Nat → Tree Int
redtree : Tree α → β
redforest : List (Tree α) → γ
Where in our example β is Tree Int and γ is List (Tree Int)

This causes the next string of changes to make the types compatible:
- (a : γ) to resolve .nil case
- (g : β → β → γ) to resolve the .cons case
- (g : β → γ → γ) since second arg is recursive call to redforest
  which returns a γ
- (f : α → γ → β) since second arg of f is a call to redforest
  which returns a γ

mutual
def redtree {α β γ : Type} 
    (f : α → γ → β) -- replaces Tree.node constructor
    (g : β → γ → γ) -- replaces List.cons constructor
    (a : γ)         -- replaces List.nil  constructor
    : Tree α → β
  | .node x subtrees =>
    f x (redforest f g a subtrees)

def redforest {α β γ : Type}
    (f : α → γ → β) -- replaces Tree.node constructor
    (g : β → γ → γ) -- replaces List.cons constructor
    (a : γ)         -- replaces List.nil  constructor
    : List (Tree α) → γ
  | .nil => a
  | .cons subtree subtrees => g (redtree f g a subtree) (redforest f g a subtrees)
end

Boom, there we go. A fully general implementation of redtree and redforest
-/


#print reduce
/- >>>
def reduce : {α : Type} → (α → α → α) → α → List α → α :=
fun {α} op initialValue x => List.brecOn x (reduce._f op initialValue)
<<< -/
#print Hreduce
/- >>>
def Hreduce : {α β : Type} → (α → β → β) → β → List α → β :=
fun {α β} op initialValue x => List.brecOn x (Hreduce._f op initialValue)
<<< -/
#print List.foldr
/- >>>
def List.foldr.{u, v} : {α : Type u} → {β : Type v} → (α → β → β) → β → List α → β :=
fun {α} {β} f init x => List.brecOn x (List.foldr._f f init)
<<< -/
#print List.rec
/- >>>
recursor List.rec.{u_1, u} {α : Type u} {motive : List α → Sort u_1} (nil : motive [])
  (cons : (head : α) → (tail : List α) → motive tail → motive (head :: tail)) (t : List α) : motive t
number of parameters: 1 (position 1)
number of motives: 1 (position 2)
number of minor premises: 2 (positions 3–4)
number of indices: 0
major premise position: 5
rules:
  List.rec nil cons []
    ==> nil
  List.rec nil cons (head :: tail)
    ==> cons head tail (List.rec nil cons tail)
<<< -/

/- We can add all of the labels in a tree of numbers together 
Every time we see node, put +
Every time we see cons, put +
Every time we see nil, put 0
-/
def sumTree := redtree HAdd.hAdd HAdd.hAdd 0
#eval sumTree exampleTree -- >>> 10


/- We can create a list of the labels 
node → cons
cons → append
nil → nil
-/
def labelsFromTree {α : Type} : Tree α → List α := redtree List.cons append List.nil
#eval labelsFromTree exampleTree -- >>> [1, 2, 3, 4]


/- We can define a function analogous to map for trees as well 
node → fAndNode
cons → cons
nil → nil
-/
def fAndNode {α β : Type} (f : α → β) : α → List (Tree β) → Tree β := fun x subtrees => Tree.node (f x) subtrees
def mapTree {α β : Type} (f : α → β): Tree α → Tree β := redtree (fAndNode f) List.cons List.nil
#eval mapTree (· * 2) exampleTree
/- >>>
    2 o
     / \
    /   \
   /     \
4 o       o 6
          |
          |
          |
          o 8
<<< -/
