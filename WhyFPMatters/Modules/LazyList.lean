inductive LazyList (α : Type) where
  | nil : LazyList α
  | cons : α → Thunk (LazyList α) → LazyList α

instance : Inhabited (LazyList α) where
  default := LazyList.nil

/- Could we use the Id monad to return just the value? -/

def LazyList.lookup? {α : Type} (xs : LazyList α) (i : Nat) : Option (α × Thunk (LazyList α)) :=
  match xs, i with
  | .nil, _ => none
  | .cons x xs, 0 => some (x, xs)
  | .cons _ xs, n + 1 => lookup? xs.get n

def LazyList.map {α β : Type} (f : α → β) : LazyList α → LazyList β
  | .nil => .nil
  | .cons x rest => .cons (f x) (map f rest.get)

partial def lazyrepeat (f : Float → Float) (a : Float) : LazyList Float := 
  LazyList.cons a (lazyrepeat f (f a))
