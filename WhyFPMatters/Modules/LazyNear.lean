import WhyFPMatters.Modules.LazyList
import WhyFPMatters.Modules.State

/- Implementation of iterating through a lazy list
until sequential terms satisfy some concept of nearness
using a monad for lookup
-/

def firstTwo (xs : LazyList Float) : Option (Float × Float × Thunk (LazyList Float)) := do
  let (a, _) ← LazyList.lookup? xs 0 -- use the ← do to unpack the option
  let (b, rest) ← LazyList.lookup? xs 1
  some (a, b, rest)

partial def lazynearM [Monad m]
    (eps : Float) 
    (xs : LazyList Float) 
    (near : Float → Float → Float → m Bool) 
    : m (Option Float) := do
  if let some (a, b, rest) := firstTwo xs then
    if (← near eps a b) then
      pure b
    else
      lazynearM eps (.cons b rest.get) near
  else
    return none

/- Definitions of two sensible concepts of nearness
-/
def withinBoolS (eps a b : Float) : State Nat Bool := do
  let initState ← State.get
  let () ← State.set (initState + 1)
  pure (Float.abs (b - a) ≤ eps)

def relativeBoolS (eps a b : Float) : State Nat Bool := do
  let initState ← State.get
  let () ← State.set (initState + 1)
  pure (Float.abs (b - a) ≤ eps * Float.abs b)

/- lazynear with withinBool and .lookup? as our chosen 
measure of nearness and monadic lookup
-/
def lazywithinS (eps : Float) (xs : LazyList Float) : State Nat (Option Float) :=
  lazynearM eps xs withinBoolS

/- lazynear with relativeBool and .lookup? as our chosen 
measure of nearness and monadic lookup
-/
def lazyrelativeS (eps : Float) (xs : LazyList Float) : State Nat (Option Float) :=
  lazynearM eps xs relativeBoolS
