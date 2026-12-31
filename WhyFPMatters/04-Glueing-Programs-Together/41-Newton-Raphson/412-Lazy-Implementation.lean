/- We use Thunk to implement Lazy evaluation in lean
-/

#print Thunk
/- >>>
structure Thunk.{u} (α : Type u) : Type u
number of parameters: 1
fields:
  Thunk.fn : Unit → α
constructor:
  Thunk.mk.{u} {α : Type u} (fn : Unit → α) : Thunk α
<<< -/

#print Thunk.get
/- >>>
protected def Thunk.get.{u_1} : {α : Type u_1} → Thunk α → α :=
fun {α} x => x.fn ()
<<< -/

inductive LazyList (α : Type) where
  | nil : LazyList α
  | cons : α → Thunk (LazyList α) → LazyList α

instance : Inhabited (LazyList α) where
  default := LazyList.nil

def next (N : Float) (x : Float) : Float := (x + N / x) / 2

partial def lazyrepeat (f : Float → Float) (a : Float) : LazyList Float := 
  LazyList.cons a (lazyrepeat f (f a))

partial def semilazywithin (eps : Float) (xs : LazyList Float) : Float :=
  match xs with -- match in to first element
  | .cons a rest => 
    match rest.get with
    | .cons b rest =>
      if Float.abs (b - a) ≤ eps then
        b
      else
        semilazywithin eps (.cons b rest)
    | _ => panic! "List only has one element"
  | _ => panic! "List has no elements"

def lazysqrt (a0 eps N : Float) : Float :=
  semilazywithin eps (lazyrepeat (next N) a0)

#eval lazysqrt 10 0.001 2 -- >>> 1.414214

/- We then get to explore different implementations 
because this is modularized. For instance we might
prefer (a / b) → 1 instead of (b - a) → 0
since we are working with finite precision Floats

a / b → 1
a / b - 1 → 0
|a / b - 1| ≤ eps
|(a - b)/b| ≤ eps
|a - b| ≤ eps * |b|
-/

partial def semilazyrelative (eps : Float) (xs : LazyList Float) : Float :=
  match xs with
  | .cons a rest =>
    match rest.get with
    | .cons b rest =>
      if Float.abs (b - a) ≤ eps * Float.abs b then
        b
      else
        semilazyrelative eps (.cons b rest)
    | _ => panic! "List has only one element"
  | _ => panic! "List has no elements"

def relativesqrt (a0 eps N : Float) : Float :=
  semilazyrelative eps (lazyrepeat (next N) a0)

#eval relativesqrt 10 0.001 2 -- >>> 1.414214

/- I don't love how much we repeated in this. we should
make a new function called lazynear that takes a near function
-/

/- I think that we might be able to implement the 
nested match with monads as well.

We added the monad stuff, it is a bit scuff perhaps, but it is there
-/

def LazyList.lookup? {α : Type} (xs : LazyList α) (i : Nat) : Option (α × Thunk (LazyList α)) :=
  match xs, i with
  | .nil, _ => none
  | .cons x xs, 0 => some (x, xs)
  | .cons _ xs, n + 1 => lookup? xs.get n

partial def lazynear
    [Monad m]
    (eps : Float) 
    (xs : LazyList Float) 
    (near : Float → Float → Float → Bool) 
    (lookup : LazyList Float → Nat → m (Float × Thunk (LazyList Float)))
    : m Float := do
  let (a, _) ← lookup xs 0
  let (b, rest) ← lookup xs 1
  if near eps a b then
    pure b
  else
    lazynear eps (.cons b rest.get) near lookup

def withinBool (eps a b : Float) : Bool := Float.abs (b - a) ≤ eps
def relativeBool (eps a b : Float) : Bool := Float.abs (b - a) ≤ eps * Float.abs b



def lazyrelative (eps : Float) (xs : LazyList Float) : Option Float :=
  lazynear eps xs relativeBool LazyList.lookup?

def nicerelativesqrt (a0 eps N : Float) : Option Float :=
  lazyrelative eps (lazyrepeat (next N) a0)


def lazywithin (eps : Float) (xs : LazyList Float) : Option Float :=
  lazynear eps xs withinBool LazyList.lookup?

def nicewithinsqrt (a0 eps N : Float) : Option Float :=
  lazywithin eps (lazyrepeat (next N) a0)

#eval nicerelativesqrt 10 0.1 2 -- >>> some 1.414526
#eval nicewithinsqrt 10 0.1 2 -- >> some 1.414526

/- Ok, so we have modularised this pretty heavily with
lazy evaluation and monads with do notation for the lookups.

But now I am starting to think that modularization is a gift
AND a curse, since now we have some pretty gnarly function 
signatures.

Perhaps some schooling on how to navigate this situation
will be necessary to prevent modularisation getting so ugly
-/
