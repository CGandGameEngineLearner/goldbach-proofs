import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Defs

namespace TW

theorem tail_le {n : ℕ} (a : Fin n → ℤ) (ha : Antitone a)
    (r : ℕ) (hr : r ≤ n) (f : Fin r → Fin n) (hf : Function.Injective f) :
    tail a r ≤ ∑ i, a (f i) := by
  classical
  by_cases hz : r = 0
  · subst r
    have hzero (i : Fin n) : ¬n ≤ i.val := Nat.not_le.mpr i.isLt
    simp [tail, hzero]
  let t : Fin n := ⟨n - r, by omega⟩
  let S := Finset.univ.filter (fun i : Fin n => n ≤ i.val + r)
  have hS : S.card = r := by
    let u : Fin r → Fin n := fun i => ⟨n - r + i.val, by omega⟩
    have hu : Function.Injective u := by
      intro i j h
      have he := congrArg Fin.val h
      dsimp [u] at he
      omega
    have he : S = Finset.univ.image u := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        refine ⟨⟨i.val - (n-r), by omega⟩, ?_⟩
        apply Fin.ext
        dsimp [u]
        omega
      · rintro ⟨j, rfl⟩
        dsimp [u]
        omega
    rw [he, Finset.card_image_of_injective _ hu]
    simp
  let g (i : Fin n) := if n ≤ i.val + r then a i - a t else 0
  have hu : ∑ i, g i = tail a r - (r : ℤ) * a t := by
    unfold g tail
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    change ∑ i ∈ S, (a i - a t) = (∑ i ∈ S, a i) - _
    rw [Finset.sum_sub_distrib, Finset.sum_const, hS, nsmul_eq_mul]
  have hle : ∑ i, g i ≤ ∑ i : Fin r, (a (f i) - a t) := by
    calc
      _ ≤ ∑ i ∈ Finset.univ.image f, g i := by
        apply Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ _)
        intro i _ _
        dsimp only [g]
        split_ifs with h
        · exact sub_nonpos.mpr (ha (show t ≤ i from Fin.le_def.mpr (by dsimp [t]; omega)))
        · exact le_rfl
      _ = ∑ i : Fin r, g (f i) := Finset.sum_image hf.injOn
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        dsimp only [g]
        split_ifs with h
        · exact le_rfl
        · exact sub_nonneg.mpr (ha (show f i ≤ t from Fin.le_def.mpr (by dsimp [t]; omega)))
  rw [hu, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hle
  exact (sub_le_sub_iff_right _).mp hle

private theorem expDet {F : Type} [Field F] {n r : ℕ}
    (B C : Matrix (Fin n) (Fin n) F) (I J : Fin r → Fin n) :
    ((B * C).submatrix I J).det = ∑ p : Fin r → Fin n,
      (B.submatrix I p).det * ∏ i, C (p i) (J i) := by
  classical
  simp only [Matrix.det_apply', Matrix.submatrix_apply, Matrix.mul_apply, Finset.prod_univ_sum,
    Finset.mul_sum, Fintype.piFinset_univ, Finset.sum_mul, Finset.prod_mul_distrib, mul_assoc]
  rw [Finset.sum_comm]

theorem minor {F : Type} [Field F] {n : ℕ} (O : ValuationSubring F) (ϖ : Fˣ)
    (hv : ∀ a : ℤ, ((ϖ ^ a : Fˣ) : F) ∈ O ↔ 0 ≤ a)
    (a : Fin n → ℤ) (ha : Antitone a) (A C : Matrix (Fin n) (Fin n) F)
    (hA : ∀ i j, A i j ∈ O) (hC : ∀ i j, C i j ∈ O)
    (r : ℕ) (hr : r ≤ n) (I J : Fin r → Fin n) :
    ((A * (D ϖ a).val * C).submatrix I J).det / (↑(ϖ ^ tail a r) : F) ∈ O := by
  classical
  rw [expDet, Finset.sum_div]
  apply O.sum_mem
  intro p _
  by_cases hp : Function.Injective p
  · have he : (A * (D ϖ a).val).submatrix I p =
        (A.submatrix I p) * Matrix.diagonal (fun i => (↑(ϖ ^ a (p i)) : F)) := by
      ext i j
      simp [D, Matrix.mul_diagonal]
    have hprod (s : Finset (Fin r)) :
        ∏ i ∈ s, (↑(ϖ ^ a (p i)) : F) = (↑(ϖ ^ ∑ i ∈ s, a (p i)) : F) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add, Units.val_mul]
    have hdet : (A.submatrix I p).det ∈ O := by
      rw [Matrix.det_apply']
      apply O.sum_mem
      intro σ _
      exact O.toSubring.mul_mem (intCast_mem O.toSubring _) (O.toSubring.prod_mem fun _ _ => hA _ _)
    have hv' := (hv ((∑ i, a (p i)) - tail a r)).mpr (sub_nonneg.mpr (tail_le a ha r hr p hp))
    rw [zpow_sub, ← div_eq_mul_inv, Units.val_div_eq_div_val] at hv'
    rw [he, Matrix.det_mul, Matrix.det_diagonal, hprod, mul_div_right_comm, mul_div_assoc]
    exact O.toSubring.mul_mem (O.toSubring.mul_mem hdet hv') (O.toSubring.prod_mem fun _ _ => hC _ _)
  · unfold Function.Injective at hp
    push Not at hp
    obtain ⟨i,j,hij,hne⟩ := hp
    have hz : ((A * (D ϖ a).val).submatrix I p).det = 0 := by
      apply Matrix.det_zero_of_column_eq hne
      intro l
      simp only [Matrix.submatrix_apply,hij]
    rw [hz, zero_mul, zero_div]
    exact O.zero_mem

end TW
