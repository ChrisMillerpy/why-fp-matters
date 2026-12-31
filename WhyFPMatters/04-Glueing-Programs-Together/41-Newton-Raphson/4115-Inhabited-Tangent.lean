/- What is Inhabited used for? -/

#print Inhabited /- >>>
class Inhabited.{u} (α : Sort u) : Sort (max 1 u)
number of parameters: 1
fields:
  Inhabited.default : α
constructor:
  Inhabited.mk.{u} {α : Sort u} (default : α) : Inhabited α
<<< -/

/- Looking at Inhabited for Nat
We see that it defines one constant `Inhabited.default`
equal to Nat.zero
-/
#synth Inhabited Nat -- >>> instInhabitedNat
#print instInhabitedNat /- >>>
@[instance_reducible] def instInhabitedNat : Inhabited Nat :=
{ default := Nat.zero }
<<< -/

/- An example of when we use this is in a ! function
In List.head! we return the first element in the list
In the situation where we pass an empty list, panic is used
-/
#print List.head! /- >>>
def List.head!.{u_1} : {α : Type u_1} → [Inhabited α] → List α → α :=
fun {α} [Inhabited α] x =>
  match x with
  | [] => panicWithPosWithDecl "Init.Data.List.BasicAux" "List.head!" 80 12 "empty list"
  | a :: tail => a
<<< 

This is more complicated than the actual definition because the panic! keyword is unfolded
to this panicWithPosWithDecl by the Lean Elaborator
In Essence it is

def List.head! {α : Type} [Inhabited α] : List α → α :=
  | [] => panic! "empty list"
  | a :: _ => a

And panic
-/

#eval ([] : List Nat).head! -- >>> Some panic backtrace followed by 0 the Inhabited.default for Nat

/- Ok so defining Inhabited instance for LazyList just means that 
situations like panic! get a sensible default value

Back to the example at hand
-/
