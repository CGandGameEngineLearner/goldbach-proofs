import Conjectures.TriangleLogSaving.Pa05.Dim.BasisIds

/- SPDX-License-Identifier: Apache-2.0
   In the third repair the directions indexed 185, 186, 677 and 678
   obey a primitive integral relation supported on rows 113, 148,
   163 and 180. Verify all coordinates, including the zeros. -/
namespace CollisionSpan
open Finset XFour

namespace Depend

def cell (n i : ℕ) : ℤ := if i ∈ S n then valAt 2 n i else 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
lemma relation : ∀ i : Fin 181,
    73709590 * cell (optionA 2) i.val =
      186510445 * cell 186 i.val + 4746546 * cell 677 i.val - 4003461 * cell 678 i.val :=
  by decide +kernel

lemma cell_eq (n : ℕ) (i : Fin 181) : (cell n i.val : ℝ) = vector 2 n i := by
  unfold cell vector seed
  by_cases hi : i.val ∈ S n <;> simp only [hi,ite_true,ite_false,Int.cast_zero]

lemma linear_relation :
    (73709590 : ℝ) • vector 2 (optionA 2) =
      (186510445 : ℝ) • vector 2 186 + (4746546 : ℝ) • vector 2 677 -
        (4003461 : ℝ) • vector 2 678 := by
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,←cell_eq]
  exact_mod_cast relation i

end Depend

theorem redundant (k : ℕ) (hk : k ∈ special) :
    vector k (optionA k) ∈ Submodule.span ℝ (vector k '' (↑(basisIds k) : Set ℕ)) := by
  have eq : k = 2 := mem_singleton.mp hk
  subst k
  let U := Submodule.span ℝ (vector 2 '' (↑(basisIds 2) : Set ℕ))
  have has (n : ℕ) (hn : n ∈ basisIds 2) : vector 2 n ∈ U :=
    Submodule.subset_span ⟨n,hn,rfl⟩
  apply (U.smul_mem_iff (show (73709590 : ℝ) ≠ 0 by norm_num)).mp
  rw [Depend.linear_relation]
  exact U.sub_mem
    (U.add_mem (U.smul_mem _ (has 186 (by decide +kernel))) (U.smul_mem _ (has 677 (by decide +kernel))))
    (U.smul_mem _ (has 678 (by decide +kernel)))

end CollisionSpan
