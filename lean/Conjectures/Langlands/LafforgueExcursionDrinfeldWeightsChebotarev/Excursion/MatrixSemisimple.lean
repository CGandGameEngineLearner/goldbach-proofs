
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp


noncomputable section
namespace LFInfra.Excursion
variable {K G : Type*} [Field K] [Group G]
open Matrix

abbrev Mat2 (K : Type*) := Matrix (Fin 2) (Fin 2) K

def linearRep (M : G →* Mat2 K) : Representation K G (Fin 2 → K) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp M

namespace MatrixCriterion
variable {M : G →* Mat2 K} {l m : K} {u : G}

private lemma projected (U : Subrepresentation (linearRep M))
    (h : M u = !![l,0;0,m]) (hne : l ≠ m)
    (x : Fin 2 → K) (hx : x ∈ U.toSubmodule) (i : Fin 2) :
    Pi.single i (x i) ∈ U.toSubmodule := by
  have hu := U.apply_mem_toSubmodule u hx
  have h0 : Pi.single 0 (x 0) ∈ U.toSubmodule := by
    have e : Pi.single (0 : Fin 2) (x 0) =
        (l-m)⁻¹ • ((linearRep M u) x - m • x) := by
      change _ = (l-m)⁻¹ • ((M u) *ᵥ x - m • x)
      rw [h]
      funext j
      fin_cases j <;> simp [dotProduct, Fin.sum_univ_two, vecHead, vecTail]
      rw [← sub_mul, inv_mul_cancel_left₀ (sub_ne_zero.mpr hne)]
    rw [e]
    exact U.toSubmodule.smul_mem _ (U.toSubmodule.sub_mem hu (U.toSubmodule.smul_mem _ hx))
  fin_cases i
  · exact h0
  · have e : Pi.single (1 : Fin 2) (x 1) = x - Pi.single 0 (x 0) := by
      funext j
      fin_cases j <;> simp
    rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, e]
    exact U.toSubmodule.sub_mem hx h0

private def off (U : Subrepresentation (linearRep M)) : Submodule K (Fin 2 → K) :=
  { carrier := {v | ∀ i, ∀ x ∈ U.toSubmodule, x i ≠ 0 → v i = 0}, zero_mem' := fun _ _ _ _ => rfl, add_mem' := fun {a b} ha hb i x hx hi => by simp [ha i x hx hi, hb i x hx hi],
    smul_mem' := fun _ _ ha i x hx hi => by simp [ha i x hx hi] }

/-- A split simple spectrum and symmetric support suffice for complete reducibility. -/
theorem semisimple (h : M u = !![l,0;0,m]) (hne : l ≠ m)
    (sym : ∀ g i j, M g i j ≠ 0 → ∃ k, M k j i ≠ 0) :
    (linearRep M).IsSemisimpleRepresentation := by
  classical
  constructor
  intro U
  let V : Subrepresentation (linearRep M) := {
    toSubmodule := off U
    apply_mem_toSubmodule := by
      intro g v hv i x hx hi
      change (∑ j, M g i j * v j) = 0
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hg : M g i j = 0
      · rw [hg, zero_mul]
      obtain ⟨k,hk⟩ := sym g i j hg
      have hh := U.apply_mem_toSubmodule k (projected U h hne x hx i)
      have nz : linearRep M k (Pi.single i (x i)) j ≠ 0 := by
        change (M k *ᵥ Pi.single i (x i)) j ≠ 0
        simpa [mulVec, dotProduct, Pi.single_apply] using mul_ne_zero hk hi
      rw [hv j _ hh nz, mul_zero] }
  refine ⟨V, disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · apply le_bot_iff.mp
    intro x hx
    have ha : x ∈ U.toSubmodule := hx.1
    have hb : x ∈ off U := hx.2
    change x = 0
    funext i
    exact by_contradiction fun hi => hi (hb i x ha hi)
  · apply top_le_iff.mp
    intro x _
    have single (i : Fin 2) : Pi.single i (x i) ∈ U.toSubmodule ⊔ off U := by
      by_cases ha : ∃ y ∈ U.toSubmodule, y i ≠ 0
      · obtain ⟨y,hy,hi⟩ := ha
        apply Submodule.mem_sup_left
        have e : Pi.single i (x i) = (x i / y i) • Pi.single i (y i) := by
          funext j
          by_cases hij : j = i <;> simp [hij, div_mul_cancel₀ _ hi]
        rw [e]
        exact U.toSubmodule.smul_mem _ (projected U h hne y hy i)
      · apply Submodule.mem_sup_right
        intro j y hy hj
        have : j ≠ i := fun hij => ha ⟨y, hy, hij ▸ hj⟩
        simp [this]
    have e : x = Pi.single 0 (x 0) + Pi.single 1 (x 1) := by
      funext i
      fin_cases i <;> simp
    rw [e]
    exact (U.toSubmodule ⊔ off U).add_mem (single 0) (single 1)

end MatrixCriterion
end LFInfra.Excursion
