import WhyFPMatters.Modules.LazyList
import WhyFPMatters.Modules.LazyNear
import WhyFPMatters.Modules.State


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

#eval lazywithinS 1e-5 (differentiate 1 (fun x => x^2) 2) 0 -- >>> (17, some 4.000008)


/- The sequence of approximations converges quite slowly
See the number of iterations it took in lazywithinS, a 
stateful near checker that counts iterations

suppose the true derivative f'(x) = A and our n_th approx
is given by

h_n = h * (1/2) ^ n

a_n = A + error(h, n)

Some maths gives error(h, n) ≈ B * h ** n
for some fixed n ∈ ℕ \ {0} by expanding around x_0
and forgetting terms above the first non-linear
one.

thus a_i = A + B * (2 ^ n) * (h ^ n)
   a_i+1 = A + B * (h ^ n)

Thus A = (2^n * a(i+1) - a(i)) / (2^n - 1)

is a better approximation of f'(x0) using two
consecutive terms in the sequence assuming error
of order n

Thus we can use this instead of a simple |a(i+1) - a(i)| < ε
to arrive at more accurate approximations concluding 
when |A(i+1) - A(i)| < ε

So we need to map this correction over the list
-/

def correction (n : Nat) (a b : Float) : Float :=
  let twoToTheN : Float := ((2 : Nat) ^ n).toFloat
  (b * twoToTheN - a) / (twoToTheN - 1)

partial def elimerror (n : Nat) (xs : LazyList Float) : LazyList Float :=
  if let some (a, b, rest) := firstTwo xs then
    LazyList.cons (correction n a b) (elimerror n (LazyList.cons b rest))
  else
    xs

/- We also still need to deduce n since this correction cannot be
applied without knowing n.

for [..., a, b, c, ...] consecutive in our list of a(i)
can approximate n with round (log2 ((a - c) / (b - c) - 1))
-/

def firstThree (xs : LazyList α) : Option (α × α × α × Thunk (LazyList α)) := do
  let (a, _) ← LazyList.lookup? xs 0 -- use the ← do to unpack the option
  let (b, _) ← LazyList.lookup? xs 1
  let (c, rest) ← LazyList.lookup? xs 2
  some (a, b, c, rest)

partial def estimateOrder (xs : LazyList Float) : Nat :=
  if let some (a, b, c, _) := firstThree xs then
    ((a - c) / (b - c) - 1).log2.round.toUInt64.toNat
  else
    1

def improve (xs : LazyList Float) : LazyList Float :=
  elimerror (estimateOrder xs) xs


#eval lazywithinS 1e-5 (differentiate 1 (fun x => x^2) 2) 0 -- >>> (17, some 4.000008)
#eval lazywithinS 1e-5 (improve (differentiate 1 (fun x => x^2) 2)) 0 -- >>> (1, some 4.000000)

/- BOOM
ONE ITERATION and the result is closer

The paper does say that this is cracking a nut with a sledgehammer
which I find funny.

I think we learn from this that Lean _can_ make
use of lazy evaluation, giving the programmer
more options, but because it is a strict language
it is pretty laborious to go via Thunk
-/

def exampleF : Float → Float :=
  fun x => x^2 + x^3 + x^4 - 123 * Float.sin x

#eval lazywithinS 1e-30 (differentiate 1 exampleF 2) 0 -- >>> (28, some 99.186062)
#eval lazywithinS 1e-30 (improve (differentiate 1 exampleF 2)) 0 -- >>> (21, some 99.186061)
