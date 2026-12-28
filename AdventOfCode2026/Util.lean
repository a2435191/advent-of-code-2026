def _root_.List.product (l₁ : List α) (l₂ : List β) :=
  l₁.flatMap (fun a => l₂.map (a, ·))

def dedupSorted [LE α] [DecidableLE α] [BEq α] (l : List α) : List α :=
  go (l.mergeSort (le := fun x y => x ≤ y))
where go : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: tl => if x == y then go (y :: tl) else x :: go (y :: tl)
