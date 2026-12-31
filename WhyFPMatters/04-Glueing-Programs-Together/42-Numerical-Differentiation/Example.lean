import WhyFPMatters.Modules.LazyList
import WhyFPMatters.Modules.LazyNear


/- Approximating derivative of f at x can be done
by taking 

(f (x + h) - f x ) / h

for h sufficiently small. 
-/

def easydiff (f : Float → Float) (x : Float) (h : Float) : Float :=
  (f (x + h) - f x) / h

#eval easydiff (fun x => x^2) 2 0.01 -- >>> 4.010000, close to true answer of 4 = 2*x | {x = 2}
#eval easydiff (fun x => x^2) 2 1e-15 /- >>> 3.552714 
This is off because such a small h was used that rounding 
errors corrupted the result
-/

/- But rounding errors mean that if h gets too 
small the result is unreliable.

One solution is to compute a sequence of approximations
with decreasing values of h, and choose the first approximation
that satisfies `within eps` then we can reduce the risk
of rounding errors.
-/

def halve : Float → Float :=
  fun x => x / 2

/-
easydiff f x : Float → Float
- takes h and returns `easydiff f x hz

lazyrepeat halve h0 : LazyList Float
- returns our lazy loading infinite list of decreasing h_n
- geometric series h_n := h_0 * (1/2)^n

-/
def differentiate (h0 : Float) (f : Float → Float) (x : Float) : LazyList Float :=
  LazyList.map (easydiff f x) (lazyrepeat halve h0)

#eval lazywithin 1e-5 (differentiate 1 (fun x => x^2) 2) -- >>> some 4.000008


/- The sequence of approximations converges quite slowly
lets use a stateful lookup monad to see how many iterations
it took.
-/

def State (σ : Type) (α : Type) : Type := σ → (σ × α)

def State.get {σ : Type} : State σ σ := fun s => (s, s)
def State.set {σ : Type} (s : σ) : State σ Unit := fun _ => (s, ())

def State.pure {σ α : Type} (x : α) : State σ α :=
  fun s => (s, x)

def State.bind {σ α β : Type} 
    (initialState : State σ α) 
    (f : α → State σ β) 
    : State σ β :=
  fun s =>
    let (s', x) := initialState s
    f x s'

instance : Monad (State σ) where
  pure := State.pure
  bind := State.bind


