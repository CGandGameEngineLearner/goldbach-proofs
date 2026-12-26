import Mathlib
import Conjectures.TriangleLogSaving.Oh05.Peeling
import Conjectures.TriangleLogSaving.Oh05.Leaf01
import Conjectures.TriangleLogSaving.Oh05.Leaf02
import Conjectures.TriangleLogSaving.Oh05.Leaf03
import Conjectures.TriangleLogSaving.Oh05.Leaf04
import Conjectures.TriangleLogSaving.Oh05.Leaf05
import Conjectures.TriangleLogSaving.Oh05.Leaf06
import Conjectures.TriangleLogSaving.Oh05.Leaf07
import Conjectures.TriangleLogSaving.Oh05.Leaf08
import Conjectures.TriangleLogSaving.Oh05.Leaf09
import Conjectures.TriangleLogSaving.Oh05.Leaf10
import Conjectures.TriangleLogSaving.Oh05.Leaf11
import Conjectures.TriangleLogSaving.Oh05.Leaf12
import Conjectures.TriangleLogSaving.Oh05.Leaf13
import Conjectures.TriangleLogSaving.Oh05.Leaf14
import Conjectures.TriangleLogSaving.Oh05.Leaf15
import Conjectures.TriangleLogSaving.Oh05.Leaf16
import Conjectures.TriangleLogSaving.Oh05.Leaf17
import Conjectures.TriangleLogSaving.Oh05.Leaf18
import Conjectures.TriangleLogSaving.Oh05.Leaf19

namespace Summit.Peel

theorem all_safe : Segment 0 986 :=
  ((((((((((((((((((segment01.join segment02).join segment03).join segment04).join segment05).join segment06).join segment07).join segment08).join segment09).join segment10).join segment11).join segment12).join segment13).join segment14).join segment15).join segment16).join segment17).join segment18).join segment19)

end Summit.Peel

namespace Summit
open Finset

/-- If two surviving active rows are disjoint, the difference has fewer
than three nonzero coordinates. -/
theorem large_impossible {e p q : ℕ} {m d : ℕ → ℝ}
    (he : e ∈ I) (h : Scene e m d) (hp : p ∈ active e d) (hq : q ∈ active e d)
    (hd : Disjoint (row p) (row q)) (hz : ∑ x ∈ D, d x = 0)
    (n : 3 ≤ (support d).card) : False :=
  Peel.conclusion Peel.all_safe he h hp hq hd hz n

end Summit
