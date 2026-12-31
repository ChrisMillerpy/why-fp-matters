/- Newton Raphson Square Roots

This computes the square root of N starting from any number a(0)

a(n + 1) = (a(n) + N/(a(n))) / 2

convergence means a(n+1) = a(n) = a

a = (a + N / a) / 2
2a = a + N/a
a * a = N
a = sqrt(N)


Algorithm typically done as follows. Runs until two successive
approximations are within eps of each other.

```python
sqrt(N, eps):
  x = a0
  y = a0 + 2 * eps

  while abs(x - y) > eps
    y = x
    x = (x + N / x) / 2

  return x
```

Indivisible in conventional languages. But we can express
it more modularly in Lean and use lazy evaluation. Then
explore some continuations
-/

def next (N : Float) (x : Float) : Float := (x + N / x) / 2

/- The sequence of approximations is [a0, f a0, f (f a0), ...]

Make a function to complete this.
-/

-- use partial to skip termination requirement
-- myrepeat to avoid repeat keyword
partial def myrepeat (f : Float → Float) (a : Float) : List Float := 
  List.cons a (myrepeat f (f a))

/- myrepeat is a function with infinite output. This doesn't matter
because no more approximations will be computed than are necessary
-/

def within (eps : Float) (xs : List Float) : Float :=
  match xs with
  | a :: (b :: rest) => 
    if Float.abs (b - a) ≤ eps then
      b
    else
      within eps (b :: rest)
  | _ => 0

def sqrt (a0 eps N : Float) : Float :=
  within eps (myrepeat (next N) a0)

/-
#eval sqrt 10 0.1 2

Ok, so this crashes that is because laziness is opt-in in lean
which is not the case in other Lazy languages like Miranda and Haskell

To use laziness we make use of Thunk α
-/
