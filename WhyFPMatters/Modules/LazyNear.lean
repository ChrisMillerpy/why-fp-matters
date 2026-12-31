import WhyFPMatters.Modules.LazyList

/- Implementation of iterating through a lazy list
until sequential terms satisfy some concept of nearness
using a monad for lookup
-/
partial def lazynear [Monad m]
    (eps : Float) 
    (xs : LazyList Float) 
    (near : Float → Float → Float → m Bool) 
    : Option Float := do
  let (a, _) ← LazyList.lookup? xs 0
  let (b, rest) ← LazyList.lookup? xs 1
  if (← near eps a b) then
    pure b
  else
    lazynear eps (.cons b rest.get) near

/- Definitions of two sensible concepts of nearness
-/
def withinBool (eps a b : Float) : Bool := Float.abs (b - a) ≤ eps
def relativeBool (eps a b : Float) : Bool := Float.abs (b - a) ≤ eps * Float.abs b

/- lazynear with withinBool and .lookup? as our chosen 
measure of nearness and monadic lookup
-/
def lazywithin (eps : Float) (xs : LazyList Float) : Option Float :=
  lazynear eps xs withinBool

/- lazynear with relativeBool and .lookup? as our chosen 
measure of nearness and monadic lookup
-/
def lazyrelative (eps : Float) (xs : LazyList Float) : Option Float :=
  lazynear eps xs relativeBool

/- Implementation of lazywithin generic over monadic lookup
-/
