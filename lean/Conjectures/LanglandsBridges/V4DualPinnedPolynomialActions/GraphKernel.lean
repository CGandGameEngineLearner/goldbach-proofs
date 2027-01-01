import Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.GraphActions
import Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.Kernel

namespace PinGraph
noncomputable section
open Orbit4 PinnedJet PinBundle PinnedPatch PinKernel

variable {k : Type} [Field k] [IsAlgClosed k] {n r : ℕ} {G : Subgroup (Sq k n)ˣ}
variable {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)}

/-- Replace unipotence in the graph criterion by a block Gaussian pivot test.
Normality and the diagonal family are derived from the graph and the model. -/
theorem unipotent_of_pivots (h : Model G w R) (J : Subgroup (G × G))
    (ht : ∃ t : MP k n, (principal G t).Nonempty ∧ ∀ y ∈ principal G t, ∃ x, (x,y) ∈ J)
    (s : Xr r)
    (hp : ∀ y : G, (1,y) ∈ J → Pivot (height w s) (Matrix.toLin' y.val.val)) :
    ∀ y : G, (1,y) ∈ J → (y.val.val-1)^n = 0 := by
  obtain ⟨t,ht,hc⟩ := ht
  have hnormal := fiber_normal J (total_right J (thick h.1 ht) hc)
  have hg := grades_of_torus w s (G := G) h.2.2.2.2.1
  exact matrix_unipotent hnormal hg hp

/-- Row-wise form for callers using finite-coordinate elimination. -/
theorem unipotent_of_rows (h : Model G w R) (J : Subgroup (G × G))
    (ht : ∃ t : MP k n, (principal G t).Nonempty ∧ ∀ y ∈ principal G t, ∃ x, (x,y) ∈ J)
    (s : Xr r)
    (hp : ∀ y : G, (1,y) ∈ J → ∀ (v : Fin n → k) (a : Fin n),
      (∀ j, height w s a < height w s j → v j = 0) →
      (∀ j, height w s j < height w s a → ∑ b, y.val.val j b * v b = 0) →
      ∑ b, y.val.val a b * v b = v a) :
    ∀ y : G, (1,y) ∈ J → (y.val.val-1)^n = 0 :=
  unipotent_of_pivots h J ht s (fun y hy => pivot_of_rows (hp y hy))

theorem trivial_of_pivots (h : Model G w R) (J : Subgroup (G × G))
    (ht : ∃ t : MP k n, (principal G t).Nonempty ∧ ∀ y ∈ principal G t, ∃ x, (x,y) ∈ J)
    (s : Xr r)
    (hp : ∀ y : G, (1,y) ∈ J → Pivot (height w s) (Matrix.toLin' y.val.val)) :
    fiber J = ⊥ :=
  fiber_trivial h J ht (unipotent_of_pivots h J ht s hp)

theorem trivial_of_minors (h : Model G w R) (J : Subgroup (G × G))
    (ht : ∃ t : MP k n, (principal G t).Nonempty ∧ ∀ y ∈ principal G t, ∃ x, (x,y) ∈ J)
    (s : Xr r)
    (hm : ∀ y : G, (1,y) ∈ J → Minors (height w s) y.val.val) :
    fiber J = ⊥ :=
  trivial_of_pivots h J ht s (fun y hy => (hm y hy).pivot)

end
end PinGraph
