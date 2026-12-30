/- A tree with any number of children per node, and a `Repr` that draws it. -/

inductive Tree (α : Type) where
  | node : α → List (Tree α) → Tree α

/- This is all just drawing functions made by claude to print the tree nicely -/
namespace Tree

/-- Characters at (row, column), with the root's `o` at (0, 0),
    plus the leftmost and rightmost columns used. -/
structure Pic where
  cells : List (Nat × Int × Char)
  lo : Int
  hi : Int
deriving Inhabited

/-- A straight line from the parent at (0, 0) to a child at (h + 1, x). -/
def edge (h : Nat) (x : Int) : List (Nat × Int × Char) :=
  let col (r : Nat) : Int := x.sign * ((x.natAbs * r + (h + 1) / 2) / (h + 1) : Nat)
  (List.range h).map fun i =>
    let c := col (i + 1)
    (i + 1, c, if c == col i then '|' else if x < 0 then '/' else '\\')

partial def draw [ToString α] (labelLeft : Bool) : Tree α → Pic
  | .node a ts => Id.run do
    -- the node and its label
    let s := toString a
    let start : Int := if labelLeft then -(s.length + 1) else 2
    let mut cells := (0, 0, 'o') :: s.toList.zipIdx.map fun (c, i) => (0, start + i, c)
    let mut lo := min 0 start
    let mut hi := if labelLeft then 0 else (s.length + 1 : Int)
    if ts.isEmpty then return ⟨cells, lo, hi⟩
    -- place the children left to right, the first one at column 0
    let n := ts.length
    let mut kids : List (Int × Pic) := []
    for (t, i) in ts.zipIdx do
      let p := draw (i == 0 && n > 1) t
      let x := match kids with
        | [] => 0
        | (x', p') :: _ =>
          let x := max (x' + p'.hi + 3 - p.lo) (x' + max 4 (8 / (n - 1)))
          -- keep the total width even, so the parent can be centred
          if i + 1 == n then x + x % 2 else x
      kids := (x, p) :: kids
    -- centre the parent, then join everything up
    let mid := (kids.head?.map (·.1)).getD 0 / 2
    let h := max 3 (mid.toNat - 1)
    for (x, p) in kids do
      let x := x - mid
      cells := cells ++ edge h x ++ p.cells.map fun (r, c, ch) => (r + h + 1, c + x, ch)
      lo := min lo (x + p.lo)
      hi := max hi (x + p.hi)
    return ⟨cells, lo, hi⟩

def render [ToString α] (t : Tree α) : String := Id.run do
  let p := t.draw true
  let height := p.cells.foldl (fun m (r, _, _) => max m (r + 1)) 0
  let mut grid := Array.replicate height (Array.replicate (p.hi - p.lo + 1).toNat ' ')
  for (r, c, ch) in p.cells do
    grid := grid.modify r (·.set! (c - p.lo).toNat ch)
  let rows := grid.toList.map fun row =>
    String.ofList (row.toList.reverse.dropWhile (· == ' ')).reverse
  return "\n".intercalate rows

def print [ToString α] (t : Tree α) : IO Unit := IO.println t.render

/-- `#eval` on a tree shows the drawing. -/
instance [ToString α] : Repr (Tree α) where
  reprPrec t _ := t.render

end Tree

