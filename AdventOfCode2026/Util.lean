def _root_.List.product (l₁ : List α) (l₂ : List β) :=
  l₁.flatMap (fun a => l₂.map (a, ·))

