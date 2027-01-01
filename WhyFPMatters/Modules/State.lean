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
