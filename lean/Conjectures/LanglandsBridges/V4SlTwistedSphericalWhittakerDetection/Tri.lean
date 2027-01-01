import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Defs
namespace TW
variable {F : Type} [Field F] {n r : ℕ}
def lastIdx (hr : r ≤ n) (i : Fin r) : Fin n := ⟨n-r+i.val, by omega⟩

theorem lastSum (b : Fin n → ℤ) (hr : r ≤ n) :
    ∑ i : Fin r, b (lastIdx hr i) = tail b r := by
  unfold tail
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => lastIdx hr i) ?_ ?_ ?_ (by intros; rfl)
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lastIdx]
    omega
  · intro i _ j _ he
    apply Fin.ext
    have e := congrArg Fin.val he
    simp only [lastIdx] at e
    omega
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    refine ⟨⟨i.val - (n-r), by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp only [lastIdx]
    omega

theorem powprod (ϖ : Fˣ) (b : Fin r → ℤ) (s : Finset (Fin r)) :
    ∏ i ∈ s, (↑(ϖ ^ b i) : F) = (↑(ϖ ^ (∑ i ∈ s, b i)) : F) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add, Units.val_mul]

theorem tailDet (ϖ : Fˣ) (b : Fin n → ℤ) (u : G F n) (hu : N u)
    (hr : r ≤ n) (I : Fin r → Fin n)
    (hI : ∀ i : Fin r, 0 < i.val → I i = lastIdx hr i) :
    ((u.val * (D ϖ b).val).submatrix I (lastIdx hr)).det =
    (∏ i : Fin r, u.val (I i) (lastIdx hr i)) * (↑(ϖ ^ tail b r) : F) := by
  have H : ((u.val * (D ϖ b).val).submatrix I (lastIdx hr)).IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    rw [Matrix.submatrix_apply, hI i (by omega)]
    have lt : lastIdx hr j < lastIdx hr i := by simp only [lastIdx, Fin.mk_lt_mk]; omega
    simp only [D, Matrix.mul_diagonal, hu.1 _ _ lt, zero_mul]
  rw [Matrix.det_of_isUpperTriangular H]
  simp only [Matrix.submatrix_apply, D, Matrix.mul_diagonal, Finset.prod_mul_distrib]
  rw [powprod ϖ (fun i => b (lastIdx hr i)), lastSum b hr]
end TW
