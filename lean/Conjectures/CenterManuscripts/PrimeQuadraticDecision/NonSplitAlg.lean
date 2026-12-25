import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.NonSplitAlgCheckers

namespace PrimeQuadraticDecision

section ClauseAProof

/-- Helper: `noSmallZeroMinor` iff `M_I` is anisotropic over `ℚ`. -/
lemma noSmallZeroMinor_iff (p : QuadInput) (I_list : List ℕ) (hnd : I_list.Nodup)
    (hlt : ∀ x ∈ I_list, x < p.1) :
    let I := listToFinsetFin p.1 I_list
    noSmallZeroMinor p I_list = true ↔
      ∀ w : Fin p.1 → ℚ, (∀ j, j ∉ I → w j = 0) →
        (∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * w i * w j = 0) → ∀ i ∈ I, w i = 0 := by
  intro I
  let M : Fin I_list.length → Fin I_list.length → ℤ := fun a b =>
    quadMat p ⟨I_list[a.1], hlt _ (List.getElem_mem a.2)⟩ ⟨I_list[b.1], hlt _ (List.getElem_mem b.2)⟩
  have hMsym : ∀ a b, M a b = M b a := fun a b => quadMat_symm p _ _
  have hS_eq : (minorMatS p I_list : ℤ) = matS M := by
    have hnn : 0 ≤ ((List.range I_list.length).map (fun a =>
        ((List.range I_list.length).map (fun b => ((quadMatNat p (I_list[a]?.getD 0) (I_list[b]?.getD 0)).natAbs : ℤ))).sum)).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        exact List.sum_nonneg fun y hy => by obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy; exact Int.natCast_nonneg _
    unfold minorMatS matS
    rw [Int.natAbs_of_nonneg hnn, list_range_map_sum_eq_fin_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [list_range_map_sum_eq_fin_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [List.getElem?_eq_getElem a.2, List.getElem?_eq_getElem b.2, Option.getD_some]
    rw [quadMatNat_eq_quadMat' p ⟨I_list[a.1], hlt _ (List.getElem_mem a.2)⟩ ⟨I_list[b.1], hlt _ (List.getElem_mem b.2)⟩]
    exact Int.natCast_natAbs _
  have hQ_eq : ∀ y : List ℤ, minorMatQ p I_list y = matQ M (fun a => y[a.1]?.getD 0) := fun y => by
    unfold minorMatQ matQ
    rw [list_range_map_sum_eq_fin_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [list_range_map_sum_eq_fin_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [List.getElem?_eq_getElem a.2, List.getElem?_eq_getElem b.2, Option.getD_some]
    rw [quadMatNat_eq_quadMat' p ⟨I_list[a.1], hlt _ (List.getElem_mem a.2)⟩ ⟨I_list[b.1], hlt _ (List.getElem_mem b.2)⟩]
  have hno_iff : noSmallZeroMinor p I_list = true ↔
      ¬ ∃ x : Fin I_list.length → ℚ, x ≠ 0 ∧ ∑ a, ∑ b, (M a b : ℚ) * x a * x b = 0 := by
    rw [rat_hom_zero_iff_small hMsym]
    unfold noSmallZeroMinor
    simp only [forallBelow_eq_true_iff, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne,
      existsBelow_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro hall ⟨x, hx0, hqx, hvec⟩
      have hB_eq : (((3 * minorMatS p I_list + 2) ^ I_list.length : ℕ) : ℤ) = (3 * matS M + 2) ^ I_list.length := by
        push_cast; rw [hS_eq]
      obtain ⟨c, hc_lt, hc_eq⟩ := exists_code_of_vecH_le I_list.length ((3 * minorMatS p I_list + 2) ^ I_list.length) x (by rw [hB_eq]; exact hvec)
      rcases hall c hc_lt with hzero | hqne
      · apply hx0; funext a; by_contra hne
        exact hzero ⟨a.1, a.2, by rw [hc_eq a]; exact hne⟩
      · apply hqne; rw [hQ_eq]; convert hqx using 2; ext a; exact hc_eq a
    · intro hnone c _
      by_cases hnz : ∃ i < I_list.length, (decodeVecSigned I_list.length ((3 * minorMatS p I_list + 2) ^ I_list.length) c)[i]?.getD 0 ≠ 0
      · right; intro hq0
        apply hnone
        let x : Fin I_list.length → ℤ := fun a => (decodeVecSigned I_list.length ((3 * minorMatS p I_list + 2) ^ I_list.length) c)[a.1]?.getD 0
        refine ⟨x, ?_, ?_, ?_⟩
        · obtain ⟨i, hi, hne⟩ := hnz; intro h0; exact hne (congrFun h0 ⟨i, hi⟩)
        · rw [← hQ_eq]; exact hq0
        · have hB_eq : (((3 * minorMatS p I_list + 2) ^ I_list.length : ℕ) : ℤ) = (3 * matS M + 2) ^ I_list.length := by
            push_cast; rw [hS_eq]
          rw [← hB_eq]
          exact vecH_decodeVecSigned_le I_list.length ((3 * minorMatS p I_list + 2) ^ I_list.length) c
      · exact Or.inl hnz
  rw [hno_iff]
  have hmem_I : ∀ i : Fin p.1, i ∈ I ↔ i.1 ∈ I_list := fun i => by simp [I, listToFinsetFin]
  let e : Fin I_list.length ≃ I :=
    { toFun := fun a => ⟨⟨I_list[a.1], hlt _ (List.getElem_mem a.2)⟩, (hmem_I _).mpr (List.getElem_mem a.2)⟩
      invFun := fun i => let h := List.mem_iff_getElem.mp ((hmem_I i.1).mp i.2); ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun a => Fin.ext (by
        have h := List.mem_iff_getElem.mp (List.getElem_mem a.2)
        exact congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
          (a₁ := ⟨h.choose, h.choose_spec.1⟩) (a₂ := a) h.choose_spec.2))
      right_inv := fun i => Subtype.ext (Fin.ext (List.mem_iff_getElem.mp ((hmem_I i.1).mp i.2)).choose_spec.2) }
  constructor
  · intro hnone w hw_out hw_q i hi
    by_contra hwi
    apply hnone
    refine ⟨fun a => w (e a).1, fun h0 => hwi (by
      have := congrFun h0 (e.symm ⟨i, hi⟩); simpa using this), ?_⟩
    have hsum : ∑ a : Fin I_list.length, ∑ b : Fin I_list.length, (M a b : ℚ) * w (e a).1 * w (e b).1 =
        ∑ i ∈ I, ∑ j ∈ I, (quadMat p i j : ℚ) * w i * w j := by
      rw [← Finset.sum_coe_sort I, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_coe_sort I, ← Equiv.sum_comp e]; rfl
    rw [hsum]
    have hsub : ∑ i ∈ I, ∑ j ∈ I, (quadMat p i j : ℚ) * w i * w j =
        ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * w i * w j := by
      rw [Finset.sum_subset (Finset.subset_univ I)]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_subset (Finset.subset_univ I)]; intro j _ hj; simp [hw_out j hj]
      · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hw_out i hi]
    rw [hsub, hw_q]
  · rintro haniso ⟨x, hx0, hqx⟩
    let w : Fin p.1 → ℚ := fun i => if hi : i ∈ I then x (e.symm ⟨i, hi⟩) else 0
    have hw_out : ∀ j, j ∉ I → w j = 0 := fun j hj => by simp [w, hj]
    have hw_q : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * w i * w j = 0 := by
      have h1 : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * w i * w j =
          ∑ i ∈ I, ∑ j ∈ I, (quadMat p i j : ℚ) * w i * w j := by
        symm; rw [Finset.sum_subset (Finset.subset_univ I)]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_subset (Finset.subset_univ I)]; intro j _ hj; simp [hw_out j hj]
        · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hw_out i hi]
      rw [h1, ← Finset.sum_coe_sort I, ← Equiv.sum_comp e]
      convert hqx using 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_coe_sort I, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [w, (e a).2, (e b).2, ↓reduceDIte, Subtype.eta, Equiv.symm_apply_apply]; rfl
    have hw0 := haniso w hw_out hw_q
    apply hx0; funext a
    have := hw0 (e a).1 (e a).2
    simpa [w, (e a).2] using this

/-- Helper: `noSmallZeroAug` iff `¬ ∃ x : Fin p.1 → ℚ, quadEval p 1 x = 0` when certificate is valid and `certN ≠ 0`. -/
lemma noSmallZeroAug_iff (p : QuadInput) (I_list : List ℕ) (Δ : ℤ) (adj : List (List ℤ))
    (hcv : certValidBool p I_list Δ adj = true) (hNc : certN p I_list Δ adj ≠ 0) :
    noSmallZeroAug p I_list (certN p I_list Δ adj) = true ↔ ¬ ∃ x : Fin p.1 → ℚ, quadEval p 1 x = 0 := by
  obtain ⟨hnd, hlt, _, hΔ, hinv, hker_c, hin_c⟩ := (certValidBool_iff p I_list Δ adj).mp hcv
  let I := listToFinsetFin p.1 I_list
  obtain ⟨hcard, hΔt_ne, _, hker, hin, hN_rel⟩ :=
    cert_valid_bridge p I_list Δ adj hnd hlt hΔ hinv hker_c hin_c
  let Δ_t := minorDet (quadMat p) I
  let N_t := matQ (quadMat p) (centerVec (quadMat p) (quadLin p) I) - 2 * Δ_t ^ 2 * quadConst p
  have hNt_ne : N_t ≠ 0 := fun h0 => by
    change Δ_t ^ 2 * certN p I_list Δ adj = Δ ^ 2 * N_t at hN_rel
    rw [h0, mul_zero] at hN_rel
    exact mul_ne_zero (pow_ne_zero 2 hΔt_ne) hNc hN_rel
  let A : Fin (I_list.length + 1) → Fin (I_list.length + 1) → ℤ := fun a b =>
    augEntry p I_list (certN p I_list Δ adj) a.1 b.1
  have hAsym : ∀ a b, A a b = A b a := fun a b => by
    dsimp [A]; unfold augEntry
    by_cases ha : a.1 < I_list.length <;> by_cases hb : b.1 < I_list.length
    · simp only [ha, hb, ↓reduceIte, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some]
      have h1 := quadMatNat_eq_quadMat' p ⟨I_list[a.1], hlt _ (List.getElem_mem ha)⟩ ⟨I_list[b.1], hlt _ (List.getElem_mem hb)⟩
      have h2 := quadMatNat_eq_quadMat' p ⟨I_list[b.1], hlt _ (List.getElem_mem hb)⟩ ⟨I_list[a.1], hlt _ (List.getElem_mem ha)⟩
      rw [h1, h2, quadMat_symm]
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  have hS_eq : (augMatS p I_list (certN p I_list Δ adj) : ℤ) = matS A := by
    have hnn : 0 ≤ ((List.range (I_list.length + 1)).map (fun a =>
        ((List.range (I_list.length + 1)).map (fun b => ((augEntry p I_list (certN p I_list Δ adj) a b).natAbs : ℤ))).sum)).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        exact List.sum_nonneg fun y hy => by obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy; exact Int.natCast_nonneg _
    unfold augMatS matS
    rw [Int.natAbs_of_nonneg hnn, list_range_map_sum_eq_fin_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [list_range_map_sum_eq_fin_sum]
    refine Finset.sum_congr rfl fun b _ => Int.natCast_natAbs _
  have hQ_eq : ∀ y : List ℤ, augMatQ p I_list (certN p I_list Δ adj) y = matQ A (fun a => y[a.1]?.getD 0) := fun y => by
    unfold augMatQ matQ
    rw [list_range_map_sum_eq_fin_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [list_range_map_sum_eq_fin_sum]
  have hno_iff : noSmallZeroAug p I_list (certN p I_list Δ adj) = true ↔
      ¬ ∃ x : Fin (I_list.length + 1) → ℚ, x ≠ 0 ∧ ∑ a, ∑ b, (A a b : ℚ) * x a * x b = 0 := by
    rw [rat_hom_zero_iff_small hAsym]
    unfold noSmallZeroAug
    simp only [forallBelow_eq_true_iff, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne,
      existsBelow_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro hall ⟨x, hx0, hqx, hvec⟩
      have hB_eq : (((3 * augMatS p I_list (certN p I_list Δ adj) + 2) ^ (I_list.length + 1) : ℕ) : ℤ) =
          (3 * matS A + 2) ^ (I_list.length + 1) := by push_cast; rw [hS_eq]
      obtain ⟨c, hc_lt, hc_eq⟩ := exists_code_of_vecH_le (I_list.length + 1)
        ((3 * augMatS p I_list (certN p I_list Δ adj) + 2) ^ (I_list.length + 1)) x (by rw [hB_eq]; exact hvec)
      rcases hall c hc_lt with hzero | hqne
      · apply hx0; funext a; by_contra hne
        exact hzero ⟨a.1, a.2, by rw [hc_eq a]; exact hne⟩
      · apply hqne; rw [hQ_eq]; convert hqx using 2; ext a; exact hc_eq a
    · intro hnone c _
      by_cases hnz : ∃ i < I_list.length + 1,
          (decodeVecSigned (I_list.length + 1) ((3 * augMatS p I_list (certN p I_list Δ adj) + 2) ^ (I_list.length + 1)) c)[i]?.getD 0 ≠ 0
      · right; intro hq0
        apply hnone
        let x : Fin (I_list.length + 1) → ℤ := fun a =>
          (decodeVecSigned (I_list.length + 1) ((3 * augMatS p I_list (certN p I_list Δ adj) + 2) ^ (I_list.length + 1)) c)[a.1]?.getD 0
        refine ⟨x, ?_, ?_, ?_⟩
        · obtain ⟨i, hi, hne⟩ := hnz; intro h0; exact hne (congrFun h0 ⟨i, hi⟩)
        · rw [← hQ_eq]; exact hq0
        · have hB_eq : (((3 * augMatS p I_list (certN p I_list Δ adj) + 2) ^ (I_list.length + 1) : ℕ) : ℤ) =
              (3 * matS A + 2) ^ (I_list.length + 1) := by push_cast; rw [hS_eq]
          rw [← hB_eq]
          exact vecH_decodeVecSigned_le (I_list.length + 1) ((3 * augMatS p I_list (certN p I_list Δ adj) + 2) ^ (I_list.length + 1)) c
      · exact Or.inl hnz
  rw [hno_iff, rat_sol_iff_augMinor p I hΔt_ne hker hin hNt_ne]
  apply not_congr
  -- Show A and augMinorMat p I N_t have the same existence of nonzero ℚ-zeros!
  have hmem_I : ∀ i : Fin p.1, i ∈ I ↔ i.1 ∈ I_list := fun i => by simp [I, listToFinsetFin]
  let e1 : Fin I_list.length ≃ I :=
    { toFun := fun a => ⟨⟨I_list[a.1], hlt _ (List.getElem_mem a.2)⟩, (hmem_I _).mpr (List.getElem_mem a.2)⟩
      invFun := fun i => let h := List.mem_iff_getElem.mp ((hmem_I i.1).mp i.2); ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun a => Fin.ext (by
        have h := List.mem_iff_getElem.mp (List.getElem_mem a.2)
        exact congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
          (a₁ := ⟨h.choose, h.choose_spec.1⟩) (a₂ := a) h.choose_spec.2))
      right_inv := fun i => Subtype.ext (Fin.ext (List.mem_iff_getElem.mp ((hmem_I i.1).mp i.2)).choose_spec.2) }
  let e2 : Fin I_list.length ≃ Fin I.card := e1.trans I.equivFin
  let e_aug : Fin (I_list.length + 1) ≃ Fin (I.card + 1) :=
    { toFun := fun a => if ha : a.1 < I_list.length then ⟨(e2 ⟨a.1, ha⟩).1, Nat.lt_succ_of_lt (e2 ⟨a.1, ha⟩).2⟩
                        else ⟨I.card, Nat.lt_succ_self _⟩
      invFun := fun b => if hb : b.1 < I.card then ⟨(e2.symm ⟨b.1, hb⟩).1, Nat.lt_succ_of_lt (e2.symm ⟨b.1, hb⟩).2⟩
                         else ⟨I_list.length, Nat.lt_succ_self _⟩
      left_inv := fun a => Fin.ext (by
        by_cases ha : a.1 < I_list.length
        · simp [ha, (e2 ⟨a.1, ha⟩).2]
        · have : a.1 = I_list.length := by omega
          simp [ha, this])
      right_inv := fun b => Fin.ext (by
        by_cases hb : b.1 < I.card
        · simp [hb, (e2.symm ⟨b.1, hb⟩).2]
        · have : b.1 = I.card := by omega
          simp [hb, this]) }
  have hΔtQ : (Δ_t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΔt_ne
  have hΔQ : (Δ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΔ
  have hN_relQ : (Δ_t : ℚ) ^ 2 * (certN p I_list Δ adj : ℚ) = (Δ : ℚ) ^ 2 * (N_t : ℚ) := by exact_mod_cast hN_rel
  have hscale : ∀ (x : Fin (I_list.length + 1) → ℚ),
      let y : Fin (I.card + 1) → ℚ := fun b =>
        if hb : b.1 < I.card then (Δ_t : ℚ) * x (e_aug.symm b) else (Δ : ℚ) * x (e_aug.symm b)
      (∑ a, ∑ b, (augMinorMat p I N_t a b : ℚ) * y a * y b) =
        (Δ_t : ℚ) ^ 2 * ∑ a, ∑ b, (A a b : ℚ) * x a * x b := by
    intro x y
    rw [← Equiv.sum_comp e_aug, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp e_aug, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [y, A, augEntry, augMinorMat]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    by_cases ha : a.1 < I_list.length <;> by_cases hb : b.1 < I_list.length
    · have ha' : (e_aug a).1 < I.card := by simp [e_aug, ha, (e2 ⟨a.1, ha⟩).2]
      have hb' : (e_aug b).1 < I.card := by simp [e_aug, hb, (e2 ⟨b.1, hb⟩).2]
      simp only [ha, hb, ha', hb', ↓reduceIte, ↓reduceDIte, List.getElem?_eq_getElem ha,
        List.getElem?_eq_getElem hb, Option.getD_some]
      have hpa : (I.equivFin.symm ⟨(e_aug a).1, ha'⟩).1 = ⟨I_list[a.1], hlt _ (List.getElem_mem ha)⟩ := by
        have h1 : (⟨(e_aug a).1, ha'⟩ : Fin I.card) = e2 ⟨a.1, ha⟩ := Fin.ext (by simp [e_aug, ha])
        rw [h1]; simp [e2, e1]
      have hpb : (I.equivFin.symm ⟨(e_aug b).1, hb'⟩).1 = ⟨I_list[b.1], hlt _ (List.getElem_mem hb)⟩ := by
        have h1 : (⟨(e_aug b).1, hb'⟩ : Fin I.card) = e2 ⟨b.1, hb⟩ := Fin.ext (by simp [e_aug, hb])
        rw [h1]; simp [e2, e1]
      rw [hpa, hpb, quadMatNat_eq_quadMat' p ⟨I_list[a.1], hlt _ (List.getElem_mem ha)⟩ ⟨I_list[b.1], hlt _ (List.getElem_mem hb)⟩]
      ring
    · have ha' : (e_aug a).1 < I.card := by simp [e_aug, ha, (e2 ⟨a.1, ha⟩).2]
      have hb' : ¬ (e_aug b).1 < I.card := by simp [e_aug, hb]
      simp [ha, hb, ha', hb']
    · have ha' : ¬ (e_aug a).1 < I.card := by simp [e_aug, ha]
      have hb' : (e_aug b).1 < I.card := by simp [e_aug, hb, (e2 ⟨b.1, hb⟩).2]
      simp [ha, hb, ha', hb']
    · have ha' : ¬ (e_aug a).1 < I.card := by simp [e_aug, ha]
      have hb' : ¬ (e_aug b).1 < I.card := by simp [e_aug, hb]
      simp only [ha, hb, ha', hb', ↓reduceIte, ↓reduceDIte, Int.cast_neg]
      linear_combination (x a * x b) * hN_relQ
  constructor
  · rintro ⟨x, hx0, hqx⟩
    let y : Fin (I.card + 1) → ℚ := fun b =>
      if hb : b.1 < I.card then (Δ_t : ℚ) * x (e_aug.symm b) else (Δ : ℚ) * x (e_aug.symm b)
    refine ⟨y, fun hy0 => hx0 (funext fun a => ?_), by rw [hscale x, hqx, mul_zero]⟩
    have h := congrFun hy0 (e_aug a)
    dsimp [y] at h; rw [Equiv.symm_apply_apply] at h
    split_ifs at h
    · exact (mul_eq_zero.mp h).resolve_left hΔtQ
    · exact (mul_eq_zero.mp h).resolve_left hΔQ
  · rintro ⟨y, hy0, hqy⟩
    let x : Fin (I_list.length + 1) → ℚ := fun a =>
      if ha : a.1 < I_list.length then y (e_aug a) / (Δ_t : ℚ) else y (e_aug a) / (Δ : ℚ)
    have hy_eq : (fun b : Fin (I.card + 1) =>
        if hb : b.1 < I.card then (Δ_t : ℚ) * x (e_aug.symm b) else (Δ : ℚ) * x (e_aug.symm b)) = y := by
      funext b; dsimp [x]
      by_cases hb : b.1 < I.card
      · have hb' : (e_aug.symm b).1 < I_list.length := by simp [e_aug, hb, (e2.symm ⟨b.1, hb⟩).2]
        simp [hb, hb', mul_div_cancel₀ _ hΔtQ]
      · have hb' : ¬ (e_aug.symm b).1 < I_list.length := by simp [e_aug, hb]
        simp [hb, hb', mul_div_cancel₀ _ hΔQ]
    have hqx : ∑ a, ∑ b, (A a b : ℚ) * x a * x b = 0 := by
      have h := hscale x
      change (∑ a, ∑ b, (augMinorMat p I N_t a b : ℚ) *
        (if hb : a.1 < I.card then (Δ_t : ℚ) * x (e_aug.symm a) else (Δ : ℚ) * x (e_aug.symm a)) *
        (if hb : b.1 < I.card then (Δ_t : ℚ) * x (e_aug.symm b) else (Δ : ℚ) * x (e_aug.symm b))) =
        (Δ_t : ℚ) ^ 2 * ∑ a, ∑ b, (A a b : ℚ) * x a * x b at h
      have h_eq_y : ∀ b : Fin (I.card + 1),
          (if hb : b.1 < I.card then (Δ_t : ℚ) * x (e_aug.symm b) else (Δ : ℚ) * x (e_aug.symm b)) = y b :=
        fun b => congrFun hy_eq b
      simp_rw [h_eq_y] at h
      have hqy' : ∑ a, ∑ b, (augMinorMat p I N_t a b : ℚ) * y a * y b = 0 := hqy
      rw [hqy'] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hΔtQ)
    refine ⟨x, fun hx0 => hy0 (funext fun b => ?_), hqx⟩
    have h := congrFun hx0 (e_aug.symm b)
    dsimp [x] at h; rw [Equiv.apply_symm_apply] at h
    split_ifs at h
    · exact (div_eq_zero_iff.mp h).resolve_right hΔtQ
    · exact (div_eq_zero_iff.mp h).resolve_right hΔQ

/-- Relation between `certCenterVec`/`certKerVec` and `centerVec`/`kerVec` for any valid certificate. -/
lemma cert_center_ker_rel (p : QuadInput) (I_list : List ℕ) (Δ : ℤ) (adj : List (List ℤ))
    (hnd : I_list.Nodup) (hlt : ∀ x ∈ I_list, x < p.1)
    (hinv_c : ∀ a < I_list.length, ∀ b < I_list.length,
      ((List.range I_list.length).map (fun c =>
        quadMatNat p (I_list[a]?.getD 0) (I_list[c]?.getD 0) * certAdjEntry adj c b)).sum =
      if a = b then Δ else 0) :
    let I := listToFinsetFin p.1 I_list
    let Δ_t := minorDet (quadMat p) I
    (∀ i : Fin p.1, Δ_t * certCenterVec p I_list adj i.1 = Δ * centerVec (quadMat p) (quadLin p) I i) ∧
    (∀ k i : Fin p.1, Δ_t * certKerVec p I_list Δ adj k.1 i.1 = Δ * kerVec (quadMat p) I k i) := by
  intro I Δ_t
  have hmem_I : ∀ i : Fin p.1, i ∈ I ↔ i.1 ∈ I_list := fun i => by simp [I, listToFinsetFin]
  let e : Fin I_list.length ≃ I :=
    { toFun := fun a => ⟨⟨I_list[a.1], hlt _ (List.getElem_mem a.2)⟩, (hmem_I _).mpr (List.getElem_mem a.2)⟩
      invFun := fun i => let h := List.mem_iff_getElem.mp ((hmem_I i.1).mp i.2); ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun a => Fin.ext (by
        have h := List.mem_iff_getElem.mp (List.getElem_mem a.2)
        exact congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
          (a₁ := ⟨h.choose, h.choose_spec.1⟩) (a₂ := a) h.choose_spec.2))
      right_inv := fun i => Subtype.ext (Fin.ext (List.mem_iff_getElem.mp ((hmem_I i.1).mp i.2)).choose_spec.2) }
  let A_mat : Matrix I I ℤ := Matrix.of fun x y => certAdjEntry adj (e.symm x).1 (e.symm y).1
  have hMA : minorMat (quadMat p) I * A_mat = Δ • (1 : Matrix I I ℤ) := by
    ext x y
    change ∑ z : I, quadMat p x.1 z.1 * certAdjEntry adj (e.symm z).1 (e.symm y).1 = _
    rw [← Equiv.sum_comp e]
    simp_rw [Equiv.symm_apply_apply]
    have h := hinv_c (e.symm x).1 (e.symm x).2 (e.symm y).1 (e.symm y).2
    rw [list_range_map_sum_eq_fin_sum] at h
    have hsum_eq : ∑ z : Fin I_list.length, quadMat p x.1 (e z).1 * certAdjEntry adj z.1 (e.symm y).1 =
        ∑ z : Fin I_list.length, quadMatNat p (I_list[(e.symm x).1]?.getD 0) (I_list[z.1]?.getD 0) * certAdjEntry adj z.1 (e.symm y).1 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [List.getElem?_eq_getElem (e.symm x).2, List.getElem?_eq_getElem z.2, Option.getD_some]
      have hx_eq : (e (e.symm x)).1 = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
      have hqm : quadMatNat p (e (e.symm x)).1.1 (e z).1.1 = quadMat p (e (e.symm x)).1 (e z).1 :=
        quadMatNat_eq_quadMat' p (e (e.symm x)).1 (e z).1
      conv_rhs at hqm => rw [hx_eq]
      exact congrArg (· * certAdjEntry adj z.1 (e.symm y).1) hqm.symm
    rw [hsum_eq, h]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy; simp
    · have : (e.symm x).1 ≠ (e.symm y).1 := fun h1 => hxy (e.symm.injective (Fin.ext h1))
      simp [hxy, this]
  have hA_rel : Δ_t • A_mat = Δ • (minorMat (quadMat p) I).adjugate := by
    have h1 := congrArg ((minorMat (quadMat p) I).adjugate * ·) hMA
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h1
    exact h1
  constructor
  · intro i
    by_cases hi : i ∈ I
    · obtain ⟨a, ha, ha_eq⟩ := List.mem_iff_getElem.mp ((hmem_I i).mp hi)
      have hidx : certIdxOf I_list i.1 = some a := (certIdxOf_some_iff hnd i.1 a).mpr ⟨ha, ha_eq⟩
      simp only [certCenterVec, hidx, centerVec, hi, ↓reduceDIte]
      rw [list_range_map_sum_eq_fin_sum, mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum]
      congr 1; rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun c _ => ?_
      have ha_e : e.symm ⟨i, hi⟩ = ⟨a, ha⟩ := e.symm_apply_eq.mpr (Subtype.ext (Fin.ext ha_eq.symm))
      have hrel := congrArg (fun M => M ⟨i, hi⟩ (e c)) hA_rel
      simp only [Matrix.smul_apply, smul_eq_mul, A_mat, Matrix.of_apply, ha_e, Equiv.symm_apply_apply] at hrel
      simp only [List.getElem?_eq_getElem c.2, Option.getD_some]
      have hql : quadLinNat p I_list[c.1] = quadLin p (e c).1 := quadLinNat_eq_quadLin' p (e c).1
      rw [hql]; linear_combination (quadLin p (e c).1) * hrel
    · have hidx : certIdxOf I_list i.1 = none := (certIdxOf_none_iff I_list i.1).mpr (fun h => hi ((hmem_I i).mpr h))
      simp [certCenterVec, hidx, centerVec, hi]
  · intro k i
    by_cases hk : k ∈ I
    · have hkm : k.1 ∈ I_list := (hmem_I k).mp hk
      simp [certKerVec, hkm, kerVec, hk]
    · have hknm : k.1 ∉ I_list := fun h => hk ((hmem_I k).mpr h)
      have hknot : I_list.contains k.1 = false := Bool.eq_false_iff.mpr fun h => hknm (List.contains_iff_mem.mp h)
      by_cases hik : i = k
      · subst hik; simp [certKerVec, hknm, kerVec, hk, Δ_t]; ring
      · have hik' : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
        by_cases hi : i ∈ I
        · obtain ⟨a, ha, ha_eq⟩ := List.mem_iff_getElem.mp ((hmem_I i).mp hi)
          have hidx : certIdxOf I_list i.1 = some a := (certIdxOf_some_iff hnd i.1 a).mpr ⟨ha, ha_eq⟩
          simp only [certKerVec, hknot, Bool.false_eq_true, hik', hidx, ↓reduceIte, kerVec, hk, hik, hi, ↓reduceDIte]
          rw [list_range_map_sum_eq_fin_sum, mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum]
          congr 1; rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun c _ => ?_
          have ha_e : e.symm ⟨i, hi⟩ = ⟨a, ha⟩ := e.symm_apply_eq.mpr (Subtype.ext (Fin.ext ha_eq.symm))
          have hrel := congrArg (fun M => M ⟨i, hi⟩ (e c)) hA_rel
          simp only [Matrix.smul_apply, smul_eq_mul, A_mat, Matrix.of_apply, ha_e, Equiv.symm_apply_apply] at hrel
          simp only [List.getElem?_eq_getElem c.2, Option.getD_some]
          have hqm : quadMatNat p I_list[c.1] k.1 = quadMat p (e c).1 k := quadMatNat_eq_quadMat' p (e c).1 k
          rw [hqm]; linear_combination (quadMat p (e c).1 k) * hrel
        · have hidx : certIdxOf I_list i.1 = none := (certIdxOf_none_iff I_list i.1).mpr (fun h => hi ((hmem_I i).mpr h))
          simp [certKerVec, hknot, hik', hidx, kerVec, hk, hik, hi]

/-- Main Clause A theorem: `ComputablePred (fun p => ¬ quadSplit p ∧ quadSol L p)`. -/
theorem clause_A_nonSplit_decidable {S : Set ℕ} {inS : ℕ → Bool}
    (hinS : ∀ q, inS q = true ↔ q ∈ S)
    (hinS_comp : Computable inS)
    (hS : ∀ q ∈ S, Nat.Prime q ∧ Odd q)
    (hOddLift :
      ∀ (p : QuadInput) (I_list : List ℕ) (Δ : ℤ) (adj : List (List ℤ))
          (isCaseA : Bool) (d_w : ℕ) (num_w : List ℤ) (j_iso : ℕ),
        ¬ quadSplit p →
        certValidBool p I_list Δ adj = true →
        ((isCaseA = true ∧ certN p I_list Δ adj ≠ 0 ∧ 0 < d_w ∧ num_w.length = p.1 ∧
            quadEvalHomInt p (d_w : ℤ) num_w = 0 ∧
            ∀ q : ℕ, q.Prime → q ∉ S → q ∣ (2 * Δ.natAbs * (certN p I_list Δ adj).natAbs) →
              existsModSol p (q ^ (2 * (2 * I_list.length * padicValComp q Δ.natAbs +
                padicValComp q (certN p I_list Δ adj).natAbs) + 1)) = true) ∨
         (isCaseA = false ∧ 3 ≤ I_list.length ∧ certN p I_list Δ adj = 0 ∧
            num_w.length = p.1 ∧ j_iso < p.1 ∧
            certMatQList p num_w = 0 ∧ certGradList p num_w j_iso ≠ 0 ∧
            ∀ q : ℕ, q.Prime → q ∉ S → q ∣ (2 * Δ.natAbs * (certGradList p num_w j_iso).natAbs) →
              existsModSol p (q ^ (4 * padicValComp q (certGradList p num_w j_iso).natAbs + 1)) = true)) →
        quadSol (Algebra.adjoin ℤ ((fun r : ℕ => (r : ℚ)⁻¹) '' S)) p) :
    let L := Algebra.adjoin ℤ ((fun r : ℕ => (r : ℚ)⁻¹) '' S)
    ComputablePred (fun p => ¬ quadSplit p ∧ quadSol L p) := by
  intro L
  have hSpr : ∀ q ∈ S, Nat.Prime q := fun q hq => (hS q hq).1
  refine computablePred_of_bool_witnesses (computable_posCheck hinS_comp) (computable_negCheck hinS_comp) ?_ ?_
  · -- Positive witness equivalence
    intro p
    constructor
    · rintro ⟨hns, ⟨x, hxL, hxq⟩⟩
      let d : ℕ := ∏ i : Fin p.1, (x i).den
      have hd_pos : 0 < d := Finset.prod_pos fun i _ => (x i).den_pos
      have hd_pr : ∀ r : ℕ, r.Prime → r ∣ d → r ∈ S := by
        intro r hr hdiv
        obtain ⟨i, _, hi⟩ := Prime.exists_mem_finset_dvd hr.prime hdiv
        exact mem_adjoin_inv_den_primes hSpr (hxL i) r hr hi
      let num : List ℤ := (List.range p.1).map (fun i =>
        if h : i < p.1 then (x ⟨i, h⟩).num * ((d / (x ⟨i, h⟩).den : ℕ) : ℤ) else 0)
      have hnum_len : num.length = p.1 := by simp [num]
      have hnum_eq : ∀ i : Fin p.1, (num[i.1]?.getD 0 : ℚ) / ((d : ℤ) : ℚ) = x i := by
        intro i
        have hget : num[i.1]?.getD 0 = (x i).num * ((d / (x i).den : ℕ) : ℤ) := by
          rw [List.getElem?_eq_getElem (by rw [hnum_len]; exact i.2), Option.getD_some]
          simp [num, i.2]
        rw [hget]
        have hdvd : (x i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        have hmul : (x i).den * (d / (x i).den) = d := Nat.mul_div_cancel' hdvd
        have hdQ : (d : ℚ) = ((x i).den : ℚ) * ((d / (x i).den : ℕ) : ℚ) := by exact_mod_cast hmul.symm
        have hden0 : ((x i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x i).den_pos.ne'
        have hq0 : ((d / (x i).den : ℕ) : ℚ) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hdQ; exact (Nat.cast_ne_zero.mpr hd_pos.ne') hdQ
        have hx_rat : x i = ((x i).num : ℚ) / ((x i).den : ℚ) := (Rat.num_div_den (x i)).symm
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hdQ]
        conv_rhs => rw [hx_rat]
        field_simp [hden0, hq0]
      have hev : quadEvalHomInt p (d : ℤ) num = 0 := by
        apply Int.cast_injective (α := ℚ)
        rw [Int.cast_zero, quadEvalHomInt_eq_quadEval p (d : ℤ) (Int.natCast_ne_zero.mpr hd_pos.ne') num]
        have hx_fun : (fun i : Fin p.1 => (num[i.1]?.getD 0 : ℚ) / ((d : ℤ) : ℚ)) = x := funext hnum_eq
        rw [hx_fun, hxq, mul_zero]
      refine ⟨Encodable.encode (d, num), ?_⟩
      unfold posCheck
      rw [(findSplitCode_none_iff p).mpr hns, Encodable.encodek]
      simp only [Option.isSome_none, Bool.not_false, Bool.true_and, Bool.and_eq_true,
        allPrimeFactorsInS_iff hinS, decide_eq_true_eq]
      exact ⟨⟨⟨hd_pos, hd_pr⟩, hnum_len⟩, hev⟩
    · rintro ⟨code, hcode⟩
      unfold posCheck at hcode
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hcode
      rcases hcode with ⟨hns, hsol⟩
      have hnot_split : ¬ quadSplit p := by
        apply (findSplitCode_none_iff p).mp
        cases h : findSplitCode p with
        | none => rfl
        | some _ => rw [h] at hns; cases hns
      refine ⟨hnot_split, ?_⟩
      cases hd : Encodable.decode (α := ℕ × List ℤ) code with
      | none => rw [hd] at hsol; cases hsol
      | some dn =>
        rw [hd] at hsol; rcases dn with ⟨d, num⟩
        simp only [Bool.and_eq_true, allPrimeFactorsInS_iff hinS, decide_eq_true_eq] at hsol
        rcases hsol with ⟨⟨⟨hd_pos, hd_pr⟩, _⟩, hev⟩
        have hd_inv : (d : ℚ)⁻¹ ∈ L := inv_nat_mem_adjoin rfl hd_pos hd_pr
        refine ⟨fun i => (num[i.1]?.getD 0 : ℚ) / (d : ℚ), fun i => ?_, ?_⟩
        · dsimp only; rw [div_eq_mul_inv]; exact L.mul_mem (L.intCast_mem _) hd_inv
        · have hq := quadEvalHomInt_eq_quadEval p (d : ℤ) (Int.natCast_ne_zero.mpr hd_pos.ne') num
          rw [hev, Int.cast_zero] at hq
          exact (mul_eq_zero.mp hq.symm).resolve_left (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd_pos.ne'))
  · -- Negative witness equivalence
    intro p
    constructor
    · -- Completeness: ¬ (¬ quadSplit p ∧ quadSol L p) → ∃ code, negCheck inS p code = true
      intro hneg
      by_cases hsp : quadSplit p
      · refine ⟨Nat.pair 0 0, ?_⟩
        unfold negCheck; rw [Nat.unpair_pair]; simp only [↓reduceIte]
        cases h : findSplitCode p with
        | none => exact absurd hsp ((findSplitCode_none_iff p).mp h)
        | some _ => rfl
      · have hnsol : ¬ quadSol L p := fun hs => hneg ⟨hsp, hs⟩
        obtain ⟨I, hI_det, hker⟩ := exists_maximal_principal_minor (quadMat p) (quadMat_symm p)
        by_cases hin : ∀ k : Fin p.1, ∑ j : Fin p.1, quadLin p j * kerVec (quadMat p) I k j = 0
        · -- hin holds: split by I.card = 0, I.card = 1, or I.card ≥ 2
          by_cases hcard0 : I.card = 0
          · -- Tag 2: rank 0
            have hI_emp : I = ∅ := Finset.card_eq_zero.mp hcard0
            have hΔ1 : minorDet (quadMat p) I = 1 := by
              unfold minorDet; subst hI_emp; simp
            have hM0 : ∀ i j : Fin p.1, quadMat p i j = 0 := fun i j => by
              have h := hker j i
              have hk_eq : ∀ r : Fin p.1, kerVec (quadMat p) I j r = if r = j then 1 else 0 := fun r => by
                subst hI_emp; simp [kerVec, hΔ1]
              simp_rw [hk_eq] at h; simpa using h
            have hL0 : ∀ i : Fin p.1, quadLin p i = 0 := fun i => by
              have h := hin i
              have hk_eq : ∀ r : Fin p.1, kerVec (quadMat p) I i r = if r = i then 1 else 0 := fun r => by
                subst hI_emp; simp [kerVec, hΔ1]
              simp_rw [hk_eq] at h; simpa using h
            have hc0 : quadConst p ≠ 0 := fun hcz => hnsol ⟨fun _ => 0, fun _ => L.zero_mem, by
              rw [quadEval_one_eq, show quadEval p 0 (fun _ => 0) = 0 from by
                have := two_mul_quadEval_zero p (fun _ => 0); simp at this; linarith]
              simp [hcz]⟩
            refine ⟨Nat.pair 2 0, ?_⟩
            unfold negCheck; rw [Nat.unpair_pair]
            simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide,
              Bool.and_eq_true, forallBelow_eq_true_iff, decide_eq_true_eq]
            refine ⟨⟨fun i hi j hj => ?_, fun i hi => ?_⟩, ?_⟩
            · rw [quadMatNat_eq_quadMat' p ⟨i, hi⟩ ⟨j, hj⟩]; exact hM0 ⟨i, hi⟩ ⟨j, hj⟩
            · rw [quadLinNat_eq_quadLin' p ⟨i, hi⟩]; exact hL0 ⟨i, hi⟩
            · rw [quadConstNat_eq_quadConst']; exact hc0
          · by_cases hcard1 : I.card = 1
            · -- Tag 3: rank 1
              obtain ⟨i₀, hI_eq⟩ := Finset.card_eq_one.mp hcard1
              subst hI_eq
              have ha : quadMat p i₀ i₀ ≠ 0 := by
                unfold minorDet at hI_det; rw [Matrix.det_unique] at hI_det; exact hI_det
              have hΔ_eq : minorDet (quadMat p) {i₀} = quadMat p i₀ i₀ := by
                unfold minorDet; rw [Matrix.det_unique]; rfl
              have hadj1 : (minorMat (quadMat p) {i₀}).adjugate ⟨i₀, Finset.mem_singleton_self i₀⟩ ⟨i₀, Finset.mem_singleton_self i₀⟩ = 1 := by
                have h := congrArg (fun M => M ⟨i₀, Finset.mem_singleton_self i₀⟩ ⟨i₀, Finset.mem_singleton_self i₀⟩)
                  (Matrix.mul_adjugate (minorMat (quadMat p) {i₀}))
                simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
                have hdef : (default : ({i₀} : Finset (Fin p.1))) = ⟨i₀, Finset.mem_singleton_self i₀⟩ := Subsingleton.elim _ _
                rw [hdef] at h
                change quadMat p i₀ i₀ * _ = minorDet (quadMat p) {i₀} at h
                rw [hΔ_eq] at h
                exact mul_left_cancel₀ ha (by simpa [mul_one] using h)
              have hker_eq : ∀ k j : Fin p.1, kerVec (quadMat p) {i₀} k j =
                  if k = i₀ then 0 else if j = k then quadMat p i₀ i₀ else if j = i₀ then -quadMat p i₀ k else 0 := by
                intro k j; unfold kerVec
                by_cases hk : k = i₀
                · simp [hk]
                · by_cases hjk : j = k
                  · simp [hk, hjk, hΔ_eq]
                  · by_cases hj0 : j = i₀
                    · rw [hj0] at hjk ⊢
                      simp only [hk, hjk, Finset.mem_singleton, ↓reduceIte, ↓reduceDIte, Fintype.sum_unique]
                      have hdef : (default : ({i₀} : Finset (Fin p.1))) = ⟨i₀, Finset.mem_singleton_self i₀⟩ := Subsingleton.elim _ _
                      rw [hdef, hadj1, one_mul]
                    · simp [hk, hjk, hj0]
              have hu0_eq : centerVec (quadMat p) (quadLin p) {i₀} i₀ = -quadLin p i₀ := by
                unfold centerVec
                simp only [Finset.mem_singleton_self, ↓reduceDIte, Fintype.sum_unique]
                have hdef : (default : ({i₀} : Finset (Fin p.1))) = ⟨i₀, Finset.mem_singleton_self i₀⟩ := Subsingleton.elim _ _
                rw [hdef, hadj1, one_mul]
              have hu0_out : ∀ j : Fin p.1, j ≠ i₀ → centerVec (quadMat p) (quadLin p) {i₀} j = 0 := fun j hj => by
                unfold centerVec; simp [hj]
              have hN_eq : matQ (quadMat p) (centerVec (quadMat p) (quadLin p) {i₀}) -
                  2 * (quadMat p i₀ i₀) ^ 2 * quadConst p =
                  quadMat p i₀ i₀ * (-quadLin p i₀) * (-quadLin p i₀) -
                  2 * (quadMat p i₀ i₀ * quadMat p i₀ i₀) * quadConst p := by
                unfold matQ matB
                rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
                · rw [hu0_eq]; ring
                · intro j _ hj; simp [hu0_out j hj]
                · intro h; exact absurd (Finset.mem_univ _) h
                · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hu0_out i hi]
                · intro h; exact absurd (Finset.mem_univ _) h
              have hr1 := (rank1_sol_iff hinS hSpr p i₀ ha hker hin).not.mp hnsol
              refine ⟨Nat.pair 3 i₀.1, ?_⟩
              unfold negCheck; rw [Nat.unpair_pair]
              simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show (3 : ℕ) ≠ 1 by decide,
                show (3 : ℕ) ≠ 2 by decide]
              unfold checkRank1NoSol
              simp only [Bool.and_eq_true, decide_eq_true_eq, forallBelow_eq_true_iff, Bool.or_eq_true,
                Bool.not_eq_true', Bool.eq_false_iff]
              have ha_nat : quadMatNat p i₀.1 i₀.1 = quadMat p i₀ i₀ := quadMatNat_eq_quadMat' p i₀ i₀
              have hl_nat : quadLinNat p i₀.1 = quadLin p i₀ := quadLinNat_eq_quadLin' p i₀
              have hc_nat : quadConstNat p = quadConst p := quadConstNat_eq_quadConst' p
              refine ⟨⟨⟨⟨i₀.2, by rw [ha_nat]; exact ha⟩, fun k hk i hi => ?_⟩, fun k hk => ?_⟩, ?_⟩
              · rw [ha_nat, quadMatNat_eq_quadMat' p ⟨i, hi⟩ ⟨k, hk⟩,
                  quadMatNat_eq_quadMat' p ⟨i, hi⟩ i₀, quadMatNat_eq_quadMat' p i₀ ⟨k, hk⟩]
                by_cases hki : (⟨k, hk⟩ : Fin p.1) = i₀
                · subst hki; ring
                · have h := hker ⟨k, hk⟩ ⟨i, hi⟩
                  simp_rw [hker_eq] at h
                  have hsum : ∑ j : Fin p.1, quadMat p ⟨i, hi⟩ j *
                      (if (⟨k, hk⟩ : Fin p.1) = i₀ then 0 else if j = ⟨k, hk⟩ then quadMat p i₀ i₀
                       else if j = i₀ then -quadMat p i₀ ⟨k, hk⟩ else 0) =
                      quadMat p ⟨i, hi⟩ ⟨k, hk⟩ * quadMat p i₀ i₀ + quadMat p ⟨i, hi⟩ i₀ * (-quadMat p i₀ ⟨k, hk⟩) := by
                    simp only [hki, ↓reduceIte]
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin p.1)),
                      Finset.sum_eq_single i₀]
                    · simp [Ne.symm hki]
                    · intro j hj hji0
                      have hjk : j ≠ ⟨k, hk⟩ := (Finset.mem_erase.mp hj).1
                      simp [hjk, hji0]
                    · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ _⟩) h
                  rw [hsum] at h; linarith
              · rw [ha_nat, hl_nat, quadLinNat_eq_quadLin' p ⟨k, hk⟩, quadMatNat_eq_quadMat' p i₀ ⟨k, hk⟩]
                by_cases hki : (⟨k, hk⟩ : Fin p.1) = i₀
                · subst hki; ring
                · have h := hin ⟨k, hk⟩
                  simp_rw [hker_eq] at h
                  have hsum : ∑ j : Fin p.1, quadLin p j *
                      (if (⟨k, hk⟩ : Fin p.1) = i₀ then 0 else if j = ⟨k, hk⟩ then quadMat p i₀ i₀
                       else if j = i₀ then -quadMat p i₀ ⟨k, hk⟩ else 0) =
                      quadLin p ⟨k, hk⟩ * quadMat p i₀ i₀ + quadLin p i₀ * (-quadMat p i₀ ⟨k, hk⟩) := by
                    simp only [hki, ↓reduceIte]
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin p.1)),
                      Finset.sum_eq_single i₀]
                    · simp [Ne.symm hki]
                    · intro j hj hji0
                      have hjk : j ≠ ⟨k, hk⟩ := (Finset.mem_erase.mp hj).1
                      simp [hjk, hji0]
                    · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ _⟩) h
                  rw [hsum] at h; linarith
              · -- Either s*s ≠ D, or neither s nor -s has a congruence solution
                rw [ha_nat, hl_nat, hc_nat]
                let a := quadMat p i₀ i₀
                let N := matQ (quadMat p) (centerVec (quadMat p) (quadLin p) {i₀}) - 2 * a ^ 2 * quadConst p
                let D := a * (a * (-quadLin p i₀) * (-quadLin p i₀) - 2 * (a * a) * quadConst p)
                have hD_eq : D = a * N := by dsimp [D, N, a]; rw [hN_eq]
                let s : ℤ := (Nat.sqrt D.natAbs : ℤ)
                by_cases hsq : s * s = D
                · right
                  have hno_s : ∀ s' : ℤ, s' ^ 2 = a * N →
                      existsRank1Congr p i₀.1 a (-quadLin p i₀) s' (nonSPart inS (a * a).natAbs) ≠ true := by
                    intro s' hs' htr
                    unfold existsRank1Congr at htr
                    rw [existsBelow_eq_true_iff] at htr
                    obtain ⟨c, _, hc⟩ := htr
                    rw [intDvdNatBool_iff] at hc
                    apply hr1
                    refine ⟨s', hs', fun k => (decodeVecMod p.1 (nonSPart inS (a * a).natAbs) c)[k.1]?.getD 0, ?_⟩
                    rw [list_range_map_sum_eq_fin_sum] at hc
                    rw [hu0_eq]
                    convert hc using 2
                    refine Finset.sum_congr rfl fun k _ => ?_
                    by_cases hki : k = i₀
                    · simp [hki]
                    · have hki' : k.1 ≠ i₀.1 := fun h => hki (Fin.ext h)
                      rw [if_neg hki, if_neg hki', hker_eq k i₀, if_neg hki, if_neg (Ne.symm hki), if_pos rfl,
                        quadMatNat_eq_quadMat' p i₀ k]
                  exact ⟨hno_s s (by rw [← hD_eq, sq]; exact hsq),
                         hno_s (-s) (by rw [← hD_eq, neg_sq, sq]; exact hsq)⟩
                · exact Or.inl hsq
            · -- I.card ≥ 2!
              have hcard2 : 2 ≤ I.card := by omega
              obtain ⟨I_list, adj, hnd, hlt, hlen, hmem, hinv_c, hker_c, hin_c, hN_eq⟩ :=
                exists_cert_of_minor p I hI_det hker hin
              let Δ := minorDet (quadMat p) I
              let N_t := matQ (quadMat p) (centerVec (quadMat p) (quadLin p) I) - 2 * Δ ^ 2 * quadConst p
              have hcv : certValidBool p I_list Δ adj = true :=
                (certValidBool_iff p I_list Δ adj).mpr ⟨hnd, hlt, by omega, hI_det, hinv_c, hker_c, hin_c⟩
              by_cases hNt0 : N_t = 0
              · -- Subcase N_t = 0
                have hNc0 : certN p I_list Δ adj = 0 := hN_eq.trans hNt0
                by_cases haniso : ∀ w : Fin p.1 → ℚ, (∀ j, j ∉ I → w j = 0) →
                    (∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * w i * w j = 0) → ∀ i ∈ I, w i = 0
                · -- Tag 5: anisotropic N = 0!
                  refine ⟨Nat.pair 5 (Encodable.encode (I_list, Δ, adj)), ?_⟩
                  unfold negCheck; rw [Nat.unpair_pair]
                  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show (5 : ℕ) ≠ 1 by decide,
                    show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide,
                    Encodable.encodek, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff]
                  have hI_eq : listToFinsetFin p.1 I_list = I := by ext i; simp [listToFinsetFin, hmem]
                  refine ⟨⟨⟨hcv, hNc0⟩, (noSmallZeroMinor_iff p I_list hnd hlt).mpr (hI_eq ▸ haniso)⟩, ?_⟩
                  intro hex
                  unfold existsAnisoCongr at hex
                  rw [existsBelow_eq_true_iff] at hex
                  obtain ⟨c, _, hc⟩ := hex
                  rw [forallBelow_eq_true_iff] at hc
                  have haniso_sol := (aniso_N0_sol_iff hinS hSpr p I hI_det hker hin hNt0 haniso).not.mp hnsol
                  apply haniso_sol
                  refine ⟨fun k => (decodeVecMod p.1 (nonSPart inS Δ.natAbs) c)[k.1]?.getD 0, fun i hi => ?_⟩
                  obtain ⟨a, ha, ha_eq⟩ := List.mem_iff_getElem.mp ((hmem i).mpr hi)
                  have hca := hc a ha
                  rw [intDvdNatBool_iff] at hca
                  simp only [List.getElem?_eq_getElem ha, Option.getD_some, ha_eq] at hca
                  rw [list_range_map_sum_eq_fin_sum] at hca
                  obtain ⟨hrel_u, hrel_k⟩ := cert_center_ker_rel p I_list Δ adj hnd hlt hinv_c
                  have hbridge_u : certCenterVec p I_list adj i.1 = centerVec (quadMat p) (quadLin p) I i := by
                    have h := hrel_u i; rw [hI_eq] at h; exact mul_left_cancel₀ hI_det h
                  have hbridge_k : ∀ k : Fin p.1, certKerVec p I_list Δ adj k.1 i.1 = kerVec (quadMat p) I k i := fun k => by
                    have h := hrel_k k i; rw [hI_eq] at h; exact mul_left_cancel₀ hI_det h
                  rw [hbridge_u] at hca
                  convert hca using 2
                  refine Finset.sum_congr rfl fun k _ => ?_
                  by_cases hk : k ∈ I
                  · have hkin : I_list.contains k.1 = true := List.contains_iff_mem.mpr ((hmem k).mpr hk)
                    rw [if_pos hk, if_pos hkin]
                  · have hknot : I_list.contains k.1 = false := Bool.eq_false_iff.mpr fun h => hk ((hmem k).mp (List.contains_iff_mem.mp h))
                    rw [if_neg hk, if_neg (by rw [hknot]; simp), hbridge_k k]
                · -- M_I is isotropic over ℚ!
                  push Not at haniso
                  obtain ⟨w, hw_out, hw_q, i_nz, hi_nz, hwi_nz⟩ := haniso
                  by_cases hcard2_eq : I.card = 2
                  · -- Rank 2 isotropic => -det is a square => quadSplit p! Contradiction!
                    exfalso; apply hsp
                    let e2 : Fin 2 ≃ I := (Fintype.equivFinOfCardEq (by simp [hcard2_eq])).symm
                    let a0 : ℚ := (quadMat p (e2 0).1 (e2 0).1 : ℚ)
                    let b0 : ℚ := (quadMat p (e2 0).1 (e2 1).1 : ℚ)
                    let c0 : ℚ := (quadMat p (e2 1).1 (e2 1).1 : ℚ)
                    let x0 : ℚ := w (e2 0).1
                    let x1 : ℚ := w (e2 1).1
                    have hdet_eq : (minorDet (quadMat p) I : ℚ) = a0 * c0 - b0 ^ 2 := by
                      unfold minorDet
                      have hre := Matrix.det_reindex_self e2.symm (minorMat (quadMat p) I)
                      rw [← hre, Matrix.det_fin_two]
                      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, minorMat, Matrix.of_apply]
                      have hsym : quadMat p (e2 1).1 (e2 0).1 = quadMat p (e2 0).1 (e2 1).1 := quadMat_symm p _ _
                      rw [hsym]; push_cast; dsimp [a0, b0, c0]; ring
                    have hq_exp : a0 * x0 ^ 2 + 2 * b0 * x0 * x1 + c0 * x1 ^ 2 = 0 := by
                      have h1 : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * w i * w j =
                          ∑ i ∈ I, ∑ j ∈ I, (quadMat p i j : ℚ) * w i * w j := by
                        symm; rw [Finset.sum_subset (Finset.subset_univ I)]
                        · refine Finset.sum_congr rfl fun i _ => ?_
                          rw [Finset.sum_subset (Finset.subset_univ I)]; intro j _ hj; simp [hw_out j hj]
                        · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hw_out i hi]
                      rw [h1, ← Finset.sum_coe_sort I, ← Equiv.sum_comp e2] at hw_q
                      simp only [Fin.sum_univ_two] at hw_q
                      rw [← Finset.sum_coe_sort I, ← Equiv.sum_comp e2, Fin.sum_univ_two,
                        ← Finset.sum_coe_sort I, ← Equiv.sum_comp e2, Fin.sum_univ_two] at hw_q
                      have hsym : (quadMat p (e2 1).1 (e2 0).1 : ℚ) = b0 := by
                        dsimp [b0]; exact_mod_cast quadMat_symm p _ _
                      rw [hsym] at hw_q
                      dsimp [a0, b0, c0, x0, x1] at *; linarith
                    have hne01 : x0 ≠ 0 ∨ x1 ≠ 0 := by
                      by_contra h; push Not at h
                      have h01 : e2.symm ⟨i_nz, hi_nz⟩ = 0 ∨ e2.symm ⟨i_nz, hi_nz⟩ = 1 := by
                        generalize e2.symm ⟨i_nz, hi_nz⟩ = t
                        fin_cases t <;> simp
                      rcases h01 with h0 | h1
                      · have : w i_nz = x0 := by
                          have := congrArg (fun z : I => w z.1) (e2.apply_symm_apply ⟨i_nz, hi_nz⟩)
                          rw [h0] at this; exact this.symm
                        exact hwi_nz (this.trans h.1)
                      · have : w i_nz = x1 := by
                          have := congrArg (fun z : I => w z.1) (e2.apply_symm_apply ⟨i_nz, hi_nz⟩)
                          rw [h1] at this; exact this.symm
                        exact hwi_nz (this.trans h.2)
                    have hneg_sq' : ∃ r : ℚ, -(minorDet (quadMat p) I : ℚ) = r ^ 2 := by
                      rw [hdet_eq]
                      by_cases hx1 : x1 = 0
                      · have hx0 : x0 ≠ 0 := hne01.resolve_right (not_not.mpr hx1)
                        have ha0x : a0 * x0 ^ 2 = 0 := by rw [hx1] at hq_exp; linarith
                        have ha0 : a0 = 0 := (mul_eq_zero.mp ha0x).resolve_right (pow_ne_zero 2 hx0)
                        exact ⟨b0, by rw [ha0]; ring⟩
                      · refine ⟨(a0 * x0 + b0 * x1) / x1, ?_⟩
                        field_simp [hx1]; linear_combination -a0 * hq_exp
                    obtain ⟨r, hr⟩ := hneg_sq'
                    exact quadSplit_of_rank2_det_neg_sq p I hcard2_eq hI_det hker r hr.symm
                  · -- Rank ≥ 3 isotropic! Clear denominators of w to get z_iso : Fin p.1 → ℤ!
                    have h3 : 3 ≤ I_list.length := by omega
                    let dw : ℕ := ∏ i : Fin p.1, (w i).den
                    have hdw_pos : 0 < dw := Finset.prod_pos fun i _ => (w i).den_pos
                    have hdwQ : (dw : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdw_pos.ne'
                    let z_iso : Fin p.1 → ℤ := fun i => (w i).num * ((dw / (w i).den : ℕ) : ℤ)
                    have hz_cast : ∀ i, (z_iso i : ℚ) = (dw : ℚ) * w i := fun i => by
                      have hdvd : (w i).den ∣ dw := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
                      have hmul : (w i).den * (dw / (w i).den) = dw := Nat.mul_div_cancel' hdvd
                      have hdw_eq : (dw : ℚ) = ((w i).den : ℚ) * ((dw / (w i).den : ℕ) : ℚ) := by exact_mod_cast hmul.symm
                      have hden0 : ((w i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (w i).den_pos.ne'
                      have hwi_rat : w i = ((w i).num : ℚ) / ((w i).den : ℚ) := (Rat.num_div_den (w i)).symm
                      have h1 : (z_iso i : ℚ) = ((w i).num : ℚ) * ((dw / (w i).den : ℕ) : ℚ) := by
                        dsimp [z_iso]; rw [Int.cast_mul]; congr 1
                      rw [h1, hdw_eq]
                      calc ((w i).num : ℚ) * ((dw / (w i).den : ℕ) : ℚ)
                          = ((w i).den : ℚ) * ((dw / (w i).den : ℕ) : ℚ) * (((w i).num : ℚ) / ((w i).den : ℚ)) := by
                            field_simp [hden0]
                        _ = ((w i).den : ℚ) * ((dw / (w i).den : ℕ) : ℚ) * w i := by rw [← hwi_rat]
                    have hz_out : ∀ j, j ∉ I → z_iso j = 0 := fun j hj => by
                      apply Int.cast_injective (α := ℚ)
                      rw [hz_cast j, hw_out j hj, mul_zero, Int.cast_zero]
                    have hz_q : matQ (quadMat p) z_iso = 0 := by
                      apply Int.cast_injective (α := ℚ)
                      unfold matQ matB; push_cast
                      have h1 : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (z_iso i : ℚ) * (z_iso j : ℚ) =
                          (dw : ℚ) ^ 2 * ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * w i * w j := by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                        rw [hz_cast i, hz_cast j]; ring
                      rw [h1, hw_q, mul_zero]
                    have hgz : ∃ j_iso : Fin p.1, ∑ r : Fin p.1, quadMat p j_iso r * z_iso r ≠ 0 := by
                      by_contra hall; push Not at hall
                      have hMv : (minorMat (quadMat p) I).mulVec (fun x : I => z_iso x.1) = 0 := by
                        ext x; change ∑ y : I, quadMat p x.1 y.1 * z_iso y.1 = 0
                        have hsub : ∑ y : I, quadMat p x.1 y.1 * z_iso y.1 = ∑ r : Fin p.1, quadMat p x.1 r * z_iso r := by
                          rw [Finset.sum_coe_sort I (fun r => quadMat p x.1 r * z_iso r)]
                          exact Finset.sum_subset (Finset.subset_univ I) fun r _ hr => by simp [hz_out r hr]
                        rw [hsub]; exact hall x.1
                      have hmul := congrArg (minorMat (quadMat p) I).adjugate.mulVec hMv
                      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
                      have h0 := congrFun hmul ⟨i_nz, hi_nz⟩
                      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
                      have hzi0 : z_iso i_nz = 0 := (mul_eq_zero.mp h0).resolve_left hI_det
                      have hwi0 : (dw : ℚ) * w i_nz = 0 := by rw [← hz_cast i_nz, hzi0, Int.cast_zero]
                      exact hwi_nz ((mul_eq_zero.mp hwi0).resolve_left hdwQ)
                    obtain ⟨j_iso, hg_iso⟩ := hgz
                    let num_w : List ℤ := (List.range p.1).map (fun i => if h : i < p.1 then z_iso ⟨i, h⟩ else 0)
                    have hnum_len : num_w.length = p.1 := by simp [num_w]
                    have hnum_get : ∀ i : Fin p.1, num_w[i.1]?.getD 0 = z_iso i := fun i => by
                      rw [List.getElem?_eq_getElem (by rw [hnum_len]; exact i.2), Option.getD_some]
                      simp [num_w, i.2]
                    have hmat0 : certMatQList p num_w = 0 := by
                      rw [certMatQList_eq]; convert hz_q using 2; ext i; exact hnum_get i
                    have hgne : certGradList p num_w j_iso.1 ≠ 0 := by
                      rw [certGradList_eq p num_w j_iso]
                      convert hg_iso using 1; refine Finset.sum_congr rfl fun r _ => by rw [hnum_get r]
                    -- By hOddLift (Case B), SOME q ∉ S dividing M₀ must fail existsModSol!
                    have hfail : ¬ ∀ q : ℕ, q.Prime → q ∉ S → q ∣ (2 * Δ.natAbs * (certGradList p num_w j_iso.1).natAbs) →
                        existsModSol p (q ^ (4 * padicValComp q (certGradList p num_w j_iso.1).natAbs + 1)) = true := by
                      intro hall
                      exact hnsol (hOddLift p I_list Δ adj false 0 num_w j_iso.1 hsp hcv
                        (Or.inr ⟨rfl, h3, hNc0, hnum_len, j_iso.2, hmat0, hgne, hall⟩))
                    push Not at hfail
                    obtain ⟨q, hq, hqS, _, hno⟩ := hfail
                    let M := q ^ (4 * padicValComp q (certGradList p num_w j_iso.1).natAbs + 1)
                    refine ⟨Nat.pair 1 M, ?_⟩
                    unfold negCheck; rw [Nat.unpair_pair]
                    simp only [Nat.one_ne_zero, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
                    refine ⟨(allPrimeFactorsNotInS_iff hinS hSpr M).mpr ⟨pow_pos hq.pos _, fun r hrS => ?_⟩, hno⟩
                    refine (Nat.Coprime.pow_left _ ?_)
                    exact (hq.coprime_iff_not_dvd.mpr fun hd => hqS ((Nat.prime_dvd_prime_iff_eq hq (hSpr r hrS)).mp hd ▸ hrS))
              · -- Subcase N_t ≠ 0
                have hNc_ne : certN p I_list Δ adj ≠ 0 := by rwa [hN_eq]
                by_cases hrat : ∃ x : Fin p.1 → ℚ, quadEval p 1 x = 0
                · -- Clear denominators of x to get (d_w, num_w) and apply hOddLift Case A!
                  obtain ⟨x, hxq⟩ := hrat
                  let d_w : ℕ := ∏ i : Fin p.1, (x i).den
                  have hd_pos : 0 < d_w := Finset.prod_pos fun i _ => (x i).den_pos
                  let num_w : List ℤ := (List.range p.1).map (fun i =>
                    if h : i < p.1 then (x ⟨i, h⟩).num * ((d_w / (x ⟨i, h⟩).den : ℕ) : ℤ) else 0)
                  have hnum_len : num_w.length = p.1 := by simp [num_w]
                  have hev : quadEvalHomInt p (d_w : ℤ) num_w = 0 := by
                    apply Int.cast_injective (α := ℚ)
                    rw [Int.cast_zero, quadEvalHomInt_eq_quadEval p (d_w : ℤ) (Int.natCast_ne_zero.mpr hd_pos.ne') num_w]
                    have hx_fun : (fun i : Fin p.1 => (num_w[i.1]?.getD 0 : ℚ) / ((d_w : ℤ) : ℚ)) = x := by
                      funext i
                      have hget : num_w[i.1]?.getD 0 = (x i).num * ((d_w / (x i).den : ℕ) : ℤ) := by
                        rw [List.getElem?_eq_getElem (by rw [hnum_len]; exact i.2), Option.getD_some]; simp [num_w, i.2]
                      rw [hget]
                      have hdvd : (x i).den ∣ d_w := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
                      have hmul : (x i).den * (d_w / (x i).den) = d_w := Nat.mul_div_cancel' hdvd
                      have hdQ : (d_w : ℚ) = ((x i).den : ℚ) * ((d_w / (x i).den : ℕ) : ℚ) := by exact_mod_cast hmul.symm
                      have hden0 : ((x i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x i).den_pos.ne'
                      have hq0 : ((d_w / (x i).den : ℕ) : ℚ) ≠ 0 := by
                        intro h0; rw [h0, mul_zero] at hdQ; exact (Nat.cast_ne_zero.mpr hd_pos.ne') hdQ
                      have hx_rat : x i = ((x i).num : ℚ) / ((x i).den : ℚ) := (Rat.num_div_den (x i)).symm
                      rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hdQ]
                      conv_rhs => rw [hx_rat]
                      field_simp [hden0, hq0]
                    rw [hx_fun, hxq, mul_zero]
                  have hfail : ¬ ∀ q : ℕ, q.Prime → q ∉ S → q ∣ (2 * Δ.natAbs * (certN p I_list Δ adj).natAbs) →
                      existsModSol p (q ^ (2 * (2 * I_list.length * padicValComp q Δ.natAbs +
                        padicValComp q (certN p I_list Δ adj).natAbs) + 1)) = true := by
                    intro hall
                    exact hnsol (hOddLift p I_list Δ adj true d_w num_w 0 hsp hcv
                      (Or.inl ⟨rfl, hNc_ne, hd_pos, hnum_len, hev, hall⟩))
                  push Not at hfail
                  obtain ⟨q, hq, hqS, _, hno⟩ := hfail
                  let M := q ^ (2 * (2 * I_list.length * padicValComp q Δ.natAbs +
                    padicValComp q (certN p I_list Δ adj).natAbs) + 1)
                  refine ⟨Nat.pair 1 M, ?_⟩
                  unfold negCheck; rw [Nat.unpair_pair]
                  simp only [Nat.one_ne_zero, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
                  refine ⟨(allPrimeFactorsNotInS_iff hinS hSpr M).mpr ⟨pow_pos hq.pos _, fun r hrS => ?_⟩, hno⟩
                  refine (Nat.Coprime.pow_left _ ?_)
                  exact (hq.coprime_iff_not_dvd.mpr fun hd => hqS ((Nat.prime_dvd_prime_iff_eq hq (hSpr r hrS)).mp hd ▸ hrS))
                · -- Tag 4: no ℚ-solution!
                  refine ⟨Nat.pair 4 (Encodable.encode (I_list, Δ, adj)), ?_⟩
                  unfold negCheck; rw [Nat.unpair_pair]
                  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show (4 : ℕ) ≠ 1 by decide,
                    show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
                    Encodable.encodek, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨⟨hcv, hNc_ne⟩, (noSmallZeroAug_iff p I_list Δ adj hcv hNc_ne).mpr hrat⟩
        · -- ¬ hin: ℓ ∉ col(M)! Then M = nonSPart inS c_lin.natAbs gives a Tag 1 congruence obstruction!
          push Not at hin
          obtain ⟨k, hk⟩ := hin
          let v : Fin p.1 → ℤ := kerVec (quadMat p) I k
          let c_lin : ℤ := ∑ j : Fin p.1, quadLin p j * v j
          let M := nonSPart inS c_lin.natAbs
          have hM_pos : 0 < M := nonSPart_pos inS c_lin.natAbs
          have hM_cop : ∀ q ∈ S, Nat.Coprime M q := nonSPart_coprime hinS hSpr c_lin.natAbs
          have hno : existsModSol p M ≠ true := by
            intro hex
            obtain ⟨z, ⟨q_div, hq_div⟩⟩ := (existsModSol_iff p M hM_pos).mp hex
            have hc_pos : 0 < c_lin.natAbs := Int.natAbs_pos.mpr hk
            have hM_dvd : M ∣ c_lin.natAbs := nonSPart_dvd inS hc_pos.ne'
            let u : ℕ := c_lin.natAbs / M
            have hu_mul : M * u = c_lin.natAbs := Nat.mul_div_cancel' hM_dvd
            have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd hc_pos hM_dvd) hM_pos
            have hu_inv : (u : ℚ)⁻¹ ∈ L := inv_nat_mem_adjoin rfl hu_pos (nonSPart_quot_inS hinS hSpr hc_pos.ne')
            let t : ℚ := -((quadEvalInt p z : ℚ) / (c_lin : ℚ))
            have htL : t ∈ L := by
              have h1 : (quadEvalInt p z : ℚ) = (M : ℚ) * (q_div : ℚ) := by exact_mod_cast hq_div
              have hprod : (c_lin.natAbs : ℚ) = (M : ℚ) * (u : ℚ) := by exact_mod_cast hu_mul.symm
              have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
              have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
              dsimp [t]; rcases Int.natAbs_eq c_lin with h | h
              · have hcQ : (c_lin : ℚ) = (M : ℚ) * (u : ℚ) := by rw [← hprod]; simpa using congrArg (Int.cast (R := ℚ)) h
                rw [h1, hcQ, show -((M : ℚ) * (q_div : ℚ) / ((M : ℚ) * (u : ℚ))) = (-(q_div : ℚ)) * (u : ℚ)⁻¹ by field_simp [hM0, hu0]]
                exact L.mul_mem (L.neg_mem (L.intCast_mem q_div)) hu_inv
              · have hcQ : (c_lin : ℚ) = -((M : ℚ) * (u : ℚ)) := by rw [← hprod]; simpa using congrArg (Int.cast (R := ℚ)) h
                rw [h1, hcQ, show -((M : ℚ) * (q_div : ℚ) / -((M : ℚ) * (u : ℚ))) = (q_div : ℚ) * (u : ℚ)⁻¹ by field_simp [hM0, hu0]]
                exact L.mul_mem (L.intCast_mem q_div) hu_inv
            apply hnsol
            refine ⟨fun i => (z i : ℚ) + t * (v i : ℚ), fun i => ((⟨_, L.intCast_mem (z i)⟩ : L) + ⟨_, L.mul_mem htL (L.intCast_mem (v i))⟩).2, ?_⟩
            -- quadEval p 1 (z + t * v) = quadEval p 1 z + t * c_lin = 0!
            have hMv : ∀ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (v j : ℚ) = 0 := fun i => by exact_mod_cast hker k i
            have hq2 : 2 * quadEval p 1 (fun i => (z i : ℚ) + t * (v i : ℚ)) =
                2 * (quadEvalInt p z : ℚ) + 2 * t * (c_lin : ℚ) := by
              rw [quadEvalInt_cast, quadEval_one_eq, quadEval_one_eq, mul_add, mul_add, mul_add, mul_add,
                two_mul_quadEval_zero, two_mul_quadEval_zero]
              have hquad_eq : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * ((z i : ℚ) + t * (v i : ℚ)) * ((z j : ℚ) + t * (v j : ℚ)) =
                  ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (z i : ℚ) * (z j : ℚ) := by
                have hsp : ∀ i j : Fin p.1,
                    (quadMat p i j : ℚ) * ((z i : ℚ) + t * (v i : ℚ)) * ((z j : ℚ) + t * (v j : ℚ)) =
                    (quadMat p i j : ℚ) * (z i : ℚ) * (z j : ℚ) +
                    (z i : ℚ) * t * ((quadMat p i j : ℚ) * (v j : ℚ)) +
                    (z j : ℚ) * t * ((quadMat p j i : ℚ) * (v i : ℚ)) +
                    t * t * (v i : ℚ) * ((quadMat p i j : ℚ) * (v j : ℚ)) := fun i j => by
                  rw [quadMat_symm p j i]; ring
                simp_rw [hsp, Finset.sum_add_distrib]
                have hz1 : ∑ i : Fin p.1, ∑ j : Fin p.1, (z i : ℚ) * t * ((quadMat p i j : ℚ) * (v j : ℚ)) = 0 :=
                  Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hMv i, mul_zero]
                have hz2 : ∑ i : Fin p.1, ∑ j : Fin p.1, (z j : ℚ) * t * ((quadMat p j i : ℚ) * (v i : ℚ)) = 0 := by
                  rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, hMv j, mul_zero]
                have hz3 : ∑ i : Fin p.1, ∑ j : Fin p.1, t * t * (v i : ℚ) * ((quadMat p i j : ℚ) * (v j : ℚ)) = 0 :=
                  Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hMv i, mul_zero]
                rw [hz1, hz2, hz3]; ring
              have hlin_eq : ∑ i : Fin p.1, (quadLin p i : ℚ) * ((z i : ℚ) + t * (v i : ℚ)) =
                  (∑ i : Fin p.1, (quadLin p i : ℚ) * (z i : ℚ)) + t * (c_lin : ℚ) := by
                simp_rw [mul_add, Finset.sum_add_distrib]
                congr 1; dsimp [c_lin]; push_cast; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [hquad_eq, hlin_eq]; ring
            have hcQ0 : (c_lin : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
            have ht_canc : t * (c_lin : ℚ) = -(quadEvalInt p z : ℚ) := by dsimp [t]; field_simp [hcQ0]
            linarith
          refine ⟨Nat.pair 1 M, ?_⟩
          unfold negCheck; rw [Nat.unpair_pair]
          simp only [Nat.one_ne_zero, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
          exact ⟨(allPrimeFactorsNotInS_iff hinS hSpr M).mpr ⟨hM_pos, hM_cop⟩, hno⟩
    · -- Soundness: (∃ code, negCheck inS p code = true) → ¬ (¬ quadSplit p ∧ quadSol L p)
      rintro ⟨code, hcode⟩ ⟨hns, hsol⟩
      unfold negCheck at hcode
      dsimp only at hcode
      by_cases h0 : code.unpair.1 = 0
      · simp only [h0, ↓reduceIte] at hcode
        rw [(findSplitCode_none_iff p).mpr hns] at hcode; cases hcode
      · simp only [h0, ↓reduceIte] at hcode
        by_cases h1 : code.unpair.1 = 1
        · simp only [h1, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hcode
          rcases hcode with ⟨hcop_b, hno⟩
          obtain ⟨hM_pos, hM_cop⟩ := (allPrimeFactorsNotInS_iff hinS hSpr _).mp hcop_b
          refine not_quadSol_of_congr_obstruction hSpr p _ hM_pos hM_cop (fun z hz => hno ?_) hsol
          exact (existsModSol_iff p _ hM_pos).mpr ⟨z, hz⟩
        · simp only [h1, ↓reduceIte] at hcode
          by_cases h2 : code.unpair.1 = 2
          · simp only [h2, ↓reduceIte, Bool.and_eq_true, forallBelow_eq_true_iff, decide_eq_true_eq] at hcode
            rcases hcode with ⟨⟨hM0, hL0⟩, hc0⟩
            obtain ⟨x, _, hxq⟩ := hsol
            have hq0 : quadEval p 0 x = 0 := by
              have h := two_mul_quadEval_zero p x
              have hz : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * x i * x j = 0 :=
                Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
                  have := hM0 i.1 i.2 j.1 j.2; rw [quadMatNat_eq_quadMat' p i j] at this; simp [this]
              linarith
            have hl0 : ∑ i : Fin p.1, (quadLin p i : ℚ) * x i = 0 :=
              Finset.sum_eq_zero fun i _ => by
                have := hL0 i.1 i.2; rw [quadLinNat_eq_quadLin' p i] at this; simp [this]
            rw [quadEval_one_eq, hq0, hl0, zero_add, zero_add] at hxq
            rw [quadConstNat_eq_quadConst'] at hc0
            exact Int.cast_ne_zero.mpr hc0 hxq
          · simp only [h2, ↓reduceIte] at hcode
            by_cases h3 : code.unpair.1 = 3
            · simp only [h3, ↓reduceIte] at hcode
              unfold checkRank1NoSol at hcode
              simp only [Bool.and_eq_true, decide_eq_true_eq, forallBelow_eq_true_iff, Bool.or_eq_true,
                Bool.not_eq_true', Bool.eq_false_iff] at hcode
              rcases hcode with ⟨⟨⟨⟨hi0_lt, ha_ne⟩, hker_c⟩, hin_c⟩, hfail⟩
              let i₀ : Fin p.1 := ⟨code.unpair.2, hi0_lt⟩
              have ha_nat : quadMatNat p i₀.1 i₀.1 = quadMat p i₀ i₀ := quadMatNat_eq_quadMat' p i₀ i₀
              have hl_nat : quadLinNat p i₀.1 = quadLin p i₀ := quadLinNat_eq_quadLin' p i₀
              have hc_nat : quadConstNat p = quadConst p := quadConstNat_eq_quadConst' p
              have ha : quadMat p i₀ i₀ ≠ 0 := by rwa [← ha_nat]
              have hΔ_eq : minorDet (quadMat p) {i₀} = quadMat p i₀ i₀ := by
                unfold minorDet; rw [Matrix.det_unique]; rfl
              have hadj1 : (minorMat (quadMat p) {i₀}).adjugate ⟨i₀, Finset.mem_singleton_self i₀⟩ ⟨i₀, Finset.mem_singleton_self i₀⟩ = 1 := by
                have h := congrArg (fun M => M ⟨i₀, Finset.mem_singleton_self i₀⟩ ⟨i₀, Finset.mem_singleton_self i₀⟩)
                  (Matrix.mul_adjugate (minorMat (quadMat p) {i₀}))
                simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
                have hdef : (default : ({i₀} : Finset (Fin p.1))) = ⟨i₀, Finset.mem_singleton_self i₀⟩ := Subsingleton.elim _ _
                rw [hdef] at h
                change quadMat p i₀ i₀ * _ = minorDet (quadMat p) {i₀} at h
                rw [hΔ_eq] at h
                exact mul_left_cancel₀ ha (by simpa [mul_one] using h)
              have hker_eq : ∀ k j : Fin p.1, kerVec (quadMat p) {i₀} k j =
                  if k = i₀ then 0 else if j = k then quadMat p i₀ i₀ else if j = i₀ then -quadMat p i₀ k else 0 := by
                intro k j; unfold kerVec
                by_cases hk : k = i₀
                · simp [hk]
                · by_cases hjk : j = k
                  · simp [hk, hjk, hΔ_eq]
                  · by_cases hj0 : j = i₀
                    · rw [hj0] at hjk ⊢
                      simp only [hk, hjk, Finset.mem_singleton, ↓reduceIte, ↓reduceDIte, Fintype.sum_unique]
                      have hdef : (default : ({i₀} : Finset (Fin p.1))) = ⟨i₀, Finset.mem_singleton_self i₀⟩ := Subsingleton.elim _ _
                      rw [hdef, hadj1, one_mul]
                    · simp [hk, hjk, hj0]
              have hker : ∀ k i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * kerVec (quadMat p) {i₀} k j = 0 := by
                intro k i
                by_cases hki : k = i₀
                · subst hki; simp [hker_eq]
                · simp_rw [hker_eq]
                  simp only [hki, ↓reduceIte]
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Finset.sum_eq_single i₀]
                  · simp only [↓reduceIte, Ne.symm hki]
                    have h := hker_c k.1 k.2 i.1 i.2
                    rw [ha_nat, quadMatNat_eq_quadMat' p i k, quadMatNat_eq_quadMat' p i i₀, quadMatNat_eq_quadMat' p i₀ k] at h
                    linarith
                  · intro j hj hji0; have hjk : j ≠ k := (Finset.mem_erase.mp hj).1; simp [hjk, hji0]
                  · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ _⟩) h
              have hin : ∀ k : Fin p.1, ∑ j : Fin p.1, quadLin p j * kerVec (quadMat p) {i₀} k j = 0 := by
                intro k
                by_cases hki : k = i₀
                · subst hki; simp [hker_eq]
                · simp_rw [hker_eq]
                  simp only [hki, ↓reduceIte]
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Finset.sum_eq_single i₀]
                  · simp only [↓reduceIte, Ne.symm hki]
                    have h := hin_c k.1 k.2
                    rw [ha_nat, hl_nat, quadLinNat_eq_quadLin' p k, quadMatNat_eq_quadMat' p i₀ k] at h
                    linarith
                  · intro j hj hji0; have hjk : j ≠ k := (Finset.mem_erase.mp hj).1; simp [hjk, hji0]
                  · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ _⟩) h
              obtain ⟨s', hs'_sq, y, hy⟩ := (rank1_sol_iff hinS hSpr p i₀ ha hker hin).mp hsol
              have hu0_eq : centerVec (quadMat p) (quadLin p) {i₀} i₀ = -quadLin p i₀ := by
                unfold centerVec
                simp only [Finset.mem_singleton_self, ↓reduceDIte, Fintype.sum_unique]
                have hdef : (default : ({i₀} : Finset (Fin p.1))) = ⟨i₀, Finset.mem_singleton_self i₀⟩ := Subsingleton.elim _ _
                rw [hdef, hadj1, one_mul]
              have hu0_out : ∀ j : Fin p.1, j ≠ i₀ → centerVec (quadMat p) (quadLin p) {i₀} j = 0 := fun j hj => by
                unfold centerVec; simp [hj]
              have hN_eq : matQ (quadMat p) (centerVec (quadMat p) (quadLin p) {i₀}) -
                  2 * (quadMat p i₀ i₀) ^ 2 * quadConst p =
                  quadMat p i₀ i₀ * (-quadLin p i₀) * (-quadLin p i₀) -
                  2 * (quadMat p i₀ i₀ * quadMat p i₀ i₀) * quadConst p := by
                unfold matQ matB
                rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
                · rw [hu0_eq]; ring
                · intro j _ hj; simp [hu0_out j hj]
                · intro h; exact absurd (Finset.mem_univ _) h
                · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hu0_out i hi]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [ha_nat, hl_nat, hc_nat] at hfail
              let a := quadMat p i₀ i₀
              let D := a * (a * (-quadLin p i₀) * (-quadLin p i₀) - 2 * (a * a) * quadConst p)
              have hD_eq : D = s' ^ 2 := by dsimp [D, a]; rw [← hN_eq, hs'_sq]
              have hsq : (Nat.sqrt D.natAbs : ℤ) * (Nat.sqrt D.natAbs : ℤ) = D := by
                have hna : D.natAbs = s'.natAbs * s'.natAbs := by
                  rw [hD_eq, sq, Int.natAbs_mul]
                have hrt : Nat.sqrt D.natAbs = s'.natAbs := by rw [hna]; exact Nat.sqrt_eq s'.natAbs
                rw [hrt]
                have h1 : ((s'.natAbs : ℤ) * (s'.natAbs : ℤ)) = ((s'.natAbs * s'.natAbs : ℕ) : ℤ) := by push_cast; rfl
                rw [h1, ← hna, Int.natAbs_of_nonneg (hD_eq ▸ sq_nonneg s')]
              rcases hfail with hnsq | ⟨hno1, hno2⟩
              · exact hnsq hsq
              · have hs'_pm : s' = (Nat.sqrt D.natAbs : ℤ) ∨ s' = -(Nat.sqrt D.natAbs : ℤ) :=
                  sq_eq_sq_iff_eq_or_eq_neg.mp (by trans D; exact hD_eq.symm; rw [sq]; exact hsq.symm)
                let M₁ := nonSPart inS (a * a).natAbs
                have hM₁_pos : 0 < M₁ := nonSPart_pos inS _
                have : NeZero M₁ := ⟨hM₁_pos.ne'⟩
                have hdigits : ∀ n : ℕ, ∀ f : Fin n → ℕ, (∀ i, f i < M₁) →
                    ∃ c < M₁ ^ n, ∀ i : Fin n, HMod.hMod (c / M₁ ^ i.1) M₁ = f i := by
                  intro n; induction n with
                  | zero => intro f _; exact ⟨0, by simp, fun i => i.elim0⟩
                  | succ n ih =>
                    intro f hf
                    obtain ⟨c₀, hc₀_lt, hc₀_eq⟩ := ih (fun i : Fin n => f i.succ) (fun i => hf i.succ)
                    refine ⟨f 0 + M₁ * c₀, ?_, ?_⟩
                    · have h1 : f 0 + M₁ * c₀ < M₁ + M₁ * c₀ := Nat.add_lt_add_right (hf 0) _
                      have h2 : M₁ + M₁ * c₀ = M₁ * (c₀ + 1) := by ring
                      have h3 : M₁ * (c₀ + 1) ≤ M₁ * M₁ ^ n := Nat.mul_le_mul_left _ hc₀_lt
                      rw [pow_succ']; omega
                    · intro i; refine Fin.cases ?_ (fun j => ?_) i
                      · simp only [Fin.val_zero, pow_zero, Nat.div_one]
                        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
                      · simp only [Fin.val_succ, pow_succ']
                        rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hM₁_pos, Nat.div_eq_of_lt (hf 0), zero_add]
                        exact hc₀_eq j
                obtain ⟨c, hc_lt, hc_eq⟩ := hdigits p.1 (fun k => (y k : ZMod M₁).val) (fun k => ZMod.val_lt _)
                have hok : existsRank1Congr p i₀.1 a (-quadLin p i₀) s' M₁ = true := by
                  unfold existsRank1Congr; rw [existsBelow_eq_true_iff]
                  refine ⟨c, hc_lt, ?_⟩
                  rw [intDvdNatBool_iff, list_range_map_sum_eq_fin_sum, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
                  have hy_zmod : ((a * (-quadLin p i₀) + s' + ∑ k : Fin p.1, if k = i₀ then 0 else y k * (a * kerVec (quadMat p) {i₀} k i₀) : ℤ) : ZMod M₁) = 0 :=
                    (ZMod.intCast_zmod_eq_zero_iff_dvd _ M₁).mpr (by rwa [← hu0_eq])
                  rw [← hy_zmod]
                  push_cast; congr 1
                  refine Finset.sum_congr rfl fun k _ => ?_
                  by_cases hki : k = i₀
                  · simp [hki]
                  · have hki' : k.1 ≠ i₀.1 := fun h => hki (Fin.ext h)
                    have hget : (decodeVecMod p.1 M₁ c)[k.1]?.getD 0 = ((y k : ZMod M₁).val : ℤ) := by
                      unfold decodeVecMod
                      rw [List.getElem?_eq_getElem (by simp [k.2]), Option.getD_some, List.getElem_map, List.getElem_range]
                      exact congrArg Int.ofNat (hc_eq k)
                    rw [if_neg hki', if_neg hki, hget, hker_eq k i₀, if_neg hki, if_neg (Ne.symm hki), if_pos rfl,
                      quadMatNat_eq_quadMat' p i₀ k]
                    push_cast; rw [ZMod.natCast_zmod_val]
                rcases hs'_pm with hpos | hneg_s
                · exact hno1 (hpos ▸ hok)
                · exact hno2 (hneg_s ▸ hok)
            · simp only [h3, ↓reduceIte] at hcode
              by_cases h4 : code.unpair.1 = 4
              · simp only [h4, ↓reduceIte] at hcode
                cases hd : Encodable.decode (α := List ℕ × ℤ × List (List ℤ)) code.unpair.2 with
                | none => rw [hd] at hcode; cases hcode
                | some d =>
                  rw [hd] at hcode; rcases d with ⟨I_list, Δ, adj⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcode
                  rcases hcode with ⟨⟨hcv, hNc⟩, hno⟩
                  have hnorat := (noSmallZeroAug_iff p I_list Δ adj hcv hNc).mp hno
                  obtain ⟨x, _, hxq⟩ := hsol
                  exact hnorat ⟨x, hxq⟩
              · simp only [h4, ↓reduceIte] at hcode
                cases hd : Encodable.decode (α := List ℕ × ℤ × List (List ℤ)) code.unpair.2 with
                | none => rw [hd] at hcode; cases hcode
                | some d =>
                  rw [hd] at hcode; rcases d with ⟨I_list, Δ, adj⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff] at hcode
                  rcases hcode with ⟨⟨⟨hcv, hNc0⟩, haniso_b⟩, hno_congr⟩
                  obtain ⟨hnd, hlt, _, hΔ, hinv_c, hker_c, hin_c⟩ := (certValidBool_iff p I_list Δ adj).mp hcv
                  let I := listToFinsetFin p.1 I_list
                  obtain ⟨_, hΔt_ne, _, hker, hin, hN_rel⟩ :=
                    cert_valid_bridge p I_list Δ adj hnd hlt hΔ hinv_c hker_c hin_c
                  let Δ_t := minorDet (quadMat p) I
                  let u₀_t := centerVec (quadMat p) (quadLin p) I
                  let N_t := matQ (quadMat p) u₀_t - 2 * Δ_t ^ 2 * quadConst p
                  have hNt0 : N_t = 0 := by
                    change Δ_t ^ 2 * certN p I_list Δ adj = Δ ^ 2 * N_t at hN_rel
                    rw [hNc0, mul_zero] at hN_rel
                    exact (mul_eq_zero.mp hN_rel.symm).resolve_left (pow_ne_zero 2 hΔ)
                  have haniso := (noSmallZeroMinor_iff p I_list hnd hlt).mp haniso_b
                  -- From hsol, x ∈ L^n solves quadEval p 1 x = 0, so v_proj x i = 0 for all i ∈ I!
                  obtain ⟨x, hxL, hxq⟩ := hsol
                  -- Use Δ * x i = certCenterVec i + ∑_{k ∉ I} x k * certKerVec k i and modMap (nonSPart inS Δ.natAbs)!
                  let MΔ := nonSPart inS Δ.natAbs
                  have hMΔ_pos : 0 < MΔ := nonSPart_pos inS Δ.natAbs
                  have hMΔ_cop : ∀ q ∈ S, Nat.Coprime MΔ q := nonSPart_coprime hinS hSpr Δ.natAbs
                  have : NeZero MΔ := ⟨hMΔ_pos.ne'⟩
                  -- First get Δ_t * x i = u₀_t i + ∑_{k ∉ I} x k * kerVec k i via aniso_N0_sol_iff's v_proj
                  let v_proj : Fin p.1 → ℚ := fun j =>
                    (Δ_t : ℚ) * x j - (u₀_t j : ℚ) - ∑ k : Fin p.1, if k ∈ I then 0 else x k * (kerVec (quadMat p) I k j : ℚ)
                  have hv_out : ∀ j, j ∉ I → v_proj j = 0 := fun j hj => by
                    dsimp [v_proj]
                    have hu0 : u₀_t j = 0 := by simp [u₀_t, centerVec, hj]
                    rw [hu0, Int.cast_zero, sub_zero, Finset.sum_eq_single j]
                    · simp [hj, kerVec]; ring
                    · intro k _ hkj; by_cases hk : k ∈ I <;> simp [hk, kerVec, hkj.symm, hj]
                    · intro h; exact absurd (Finset.mem_univ j) h
                  have hv_quad : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v_proj i * v_proj j = 0 := by
                    have hcs := two_mul_quadEval_complete_square p I hker hin x
                    dsimp only at hcs
                    have hNt0Q : ((N_t : ℤ) : ℚ) = 0 := by exact_mod_cast hNt0
                    rw [hxq, mul_zero] at hcs
                    have hQ0 : ∑ i : Fin p.1, ∑ j : Fin p.1,
                        (quadMat p i j : ℚ) * ((Δ_t : ℚ) * x i - (u₀_t i : ℚ)) * ((Δ_t : ℚ) * x j - (u₀_t j : ℚ)) = 0 := by
                      dsimp [Δ_t, u₀_t, N_t] at hNt0Q ⊢; linarith
                    let v : Fin p.1 → ℚ := fun j => (Δ_t : ℚ) * x j - (u₀_t j : ℚ)
                    have hMv' : ∀ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v_proj j =
                        ∑ j : Fin p.1, (quadMat p i j : ℚ) * v j := fun i => by
                      dsimp [v_proj, v]; simp_rw [mul_sub, Finset.sum_sub_distrib]
                      suffices ∑ j : Fin p.1, (quadMat p i j : ℚ) *
                          (∑ k : Fin p.1, if k ∈ I then 0 else x k * (kerVec (quadMat p) I k j : ℚ)) = 0 by linarith
                      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                      apply Finset.sum_eq_zero; intro k _
                      by_cases hk : k ∈ I
                      · simp [hk]
                      · simp only [hk, ↓reduceIte]
                        have h1 : ∑ j : Fin p.1, (quadMat p i j : ℚ) * (x k * (kerVec (quadMat p) I k j : ℚ)) =
                            x k * ∑ j : Fin p.1, (quadMat p i j : ℚ) * (kerVec (quadMat p) I k j : ℚ) := by
                          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
                        rw [h1, show ∑ j : Fin p.1, (quadMat p i j : ℚ) * (kerVec (quadMat p) I k j : ℚ) = 0 from by
                          exact_mod_cast hker k i, mul_zero]
                    calc ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v_proj i * v_proj j
                        = ∑ i : Fin p.1, v_proj i * ∑ j : Fin p.1, (quadMat p i j : ℚ) * v_proj j := by
                          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
                      _ = ∑ i : Fin p.1, v_proj i * ∑ j : Fin p.1, (quadMat p i j : ℚ) * v j := by
                          refine Finset.sum_congr rfl fun i _ => by rw [hMv' i]
                      _ = ∑ j : Fin p.1, v j * ∑ i : Fin p.1, (quadMat p j i : ℚ) * v_proj i := by
                          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [quadMat_symm p i j]; ring
                      _ = ∑ j : Fin p.1, v j * ∑ i : Fin p.1, (quadMat p j i : ℚ) * v i := by
                          refine Finset.sum_congr rfl fun j _ => by rw [hMv' j]
                      _ = ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v i * v j := by
                          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
                      _ = 0 := hQ0
                  have hv0 : ∀ i ∈ I, v_proj i = 0 := haniso v_proj hv_out hv_quad
                  have hmem_I : ∀ i : Fin p.1, i ∈ I ↔ i.1 ∈ I_list := fun i => by simp [I, listToFinsetFin]
                  obtain ⟨hrel_u, hrel_k⟩ := cert_center_ker_rel p I_list Δ adj hnd hlt hinv_c
                  -- Now derive congruence mod MΔ using modMap MΔ (x k)!
                  let y : Fin p.1 → ℤ := fun k => ((modMap MΔ (x k)).val : ℤ)
                  have hmod_y : ∀ k, modMap MΔ (x k) = (y k : ZMod MΔ) := fun k => by simp [y, ZMod.natCast_zmod_val]
                  have hmod_int : ∀ c : ℤ, modMap MΔ (c : ℚ) = (c : ZMod MΔ) := fun c => by unfold modMap; simp
                  have hdigits : ∀ n : ℕ, ∀ f : Fin n → ℕ, (∀ i, f i < MΔ) →
                      ∃ c < MΔ ^ n, ∀ i : Fin n, HMod.hMod (c / MΔ ^ i.1) MΔ = f i := by
                    intro n; induction n with
                    | zero => intro f _; exact ⟨0, by simp, fun i => i.elim0⟩
                    | succ n ih =>
                      intro f hf
                      obtain ⟨c₀, hc₀_lt, hc₀_eq⟩ := ih (fun i : Fin n => f i.succ) (fun i => hf i.succ)
                      refine ⟨f 0 + MΔ * c₀, ?_, ?_⟩
                      · have h1 : f 0 + MΔ * c₀ < MΔ + MΔ * c₀ := Nat.add_lt_add_right (hf 0) _
                        have h2 : MΔ + MΔ * c₀ = MΔ * (c₀ + 1) := by ring
                        have h3 : MΔ * (c₀ + 1) ≤ MΔ * MΔ ^ n := Nat.mul_le_mul_left _ hc₀_lt
                        rw [pow_succ']; omega
                      · intro i; refine Fin.cases ?_ (fun j => ?_) i
                        · simp only [Fin.val_zero, pow_zero, Nat.div_one]
                          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
                        · simp only [Fin.val_succ, pow_succ']
                          rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hMΔ_pos, Nat.div_eq_of_lt (hf 0), zero_add]
                          exact hc₀_eq j
                  obtain ⟨c, hc_lt, hc_eq⟩ := hdigits p.1 (fun k => (modMap MΔ (x k)).val) (fun k => ZMod.val_lt _)
                  apply hno_congr
                  unfold existsAnisoCongr; rw [existsBelow_eq_true_iff]
                  refine ⟨c, hc_lt, ?_⟩
                  rw [forallBelow_eq_true_iff]
                  intro a ha
                  rw [intDvdNatBool_iff]
                  simp only [List.getElem?_eq_getElem ha, Option.getD_some]
                  rw [list_range_map_sum_eq_fin_sum, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
                  let ia : Fin p.1 := ⟨I_list[a], hlt _ (List.getElem_mem ha)⟩
                  have hia_mem : ia ∈ I := (hmem_I ia).mpr (List.getElem_mem ha)
                  have hlin : (Δ : ℚ) * x ia = (certCenterVec p I_list adj I_list[a] : ℚ) +
                      ∑ k : Fin p.1, if I_list.contains k.1 then 0 else x k * (certKerVec p I_list Δ adj k.1 I_list[a] : ℚ) := by
                    have hv := hv0 ia hia_mem
                    dsimp [v_proj] at hv
                    have hΔtQ : (Δ_t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΔt_ne
                    apply mul_left_cancel₀ hΔtQ
                    rw [mul_add, Finset.mul_sum]
                    have huQ : (Δ_t : ℚ) * (certCenterVec p I_list adj I_list[a] : ℚ) = (Δ : ℚ) * (u₀_t ia : ℚ) := by
                      exact_mod_cast hrel_u ia
                    have hsQ : ∑ k : Fin p.1, (Δ_t : ℚ) * (if I_list.contains k.1 = true then 0 else x k * (certKerVec p I_list Δ adj k.1 I_list[a] : ℚ)) =
                        (Δ : ℚ) * ∑ k : Fin p.1, if k ∈ I then 0 else x k * (kerVec (quadMat p) I k ia : ℚ) := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
                      by_cases hk : k ∈ I
                      · have hkc : I_list.contains k.1 = true := List.contains_iff_mem.mpr ((hmem_I k).mp hk)
                        rw [if_pos hkc, if_pos hk, mul_zero, mul_zero]
                      · have hkc : I_list.contains k.1 = false := Bool.eq_false_iff.mpr fun h => hk ((hmem_I k).mpr (List.contains_iff_mem.mp h))
                        simp only [hk, hkc, Bool.false_eq_true, ↓reduceIte]
                        have hkrQ : (Δ_t : ℚ) * (certKerVec p I_list Δ adj k.1 I_list[a] : ℚ) =
                            (Δ : ℚ) * (kerVec (quadMat p) I k ia : ℚ) := by exact_mod_cast hrel_k k ia
                        linear_combination x k * hkrQ
                    rw [huQ, hsQ]; linear_combination (Δ : ℚ) * hv
                  have hMΔ_dvd : (MΔ : ℤ) ∣ Δ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
                    (nonSPart_dvd inS (Int.natAbs_ne_zero.mpr hΔ)))
                  have hmod_lhs : modMap MΔ ((Δ : ℚ) * x ia) = 0 := by
                    rw [modMap_mul hSpr hMΔ_cop (L.intCast_mem Δ) (hxL ia), hmod_int,
                      (ZMod.intCast_zmod_eq_zero_iff_dvd Δ MΔ).mpr hMΔ_dvd, zero_mul]
                  have hsum_mod : ∀ fs : Finset (Fin p.1),
                      (∑ k ∈ fs, if I_list.contains k.1 = true then (0 : ℚ) else x k * (certKerVec p I_list Δ adj k.1 I_list[a] : ℚ)) ∈ L ∧
                      modMap MΔ (∑ k ∈ fs, if I_list.contains k.1 = true then (0 : ℚ) else x k * (certKerVec p I_list Δ adj k.1 I_list[a] : ℚ)) =
                        ∑ k ∈ fs, if I_list.contains k.1 = true then (0 : ZMod MΔ) else (y k : ZMod MΔ) * (certKerVec p I_list Δ adj k.1 I_list[a] : ZMod MΔ) := by
                    intro fs; induction fs using Finset.induction_on with
                    | empty => exact ⟨L.zero_mem, by simpa using hmod_int 0⟩
                    | insert k fs hk ih =>
                      rw [Finset.sum_insert hk, Finset.sum_insert hk]
                      have hkL : (if I_list.contains k.1 = true then (0 : ℚ) else x k * (certKerVec p I_list Δ adj k.1 I_list[a] : ℚ)) ∈ L := by
                        split_ifs; exact L.zero_mem; exact L.mul_mem (hxL k) (L.intCast_mem _)
                      refine ⟨((⟨_, hkL⟩ : L) + ⟨_, ih.1⟩).2, ?_⟩
                      rw [modMap_add hSpr hMΔ_cop hkL ih.1, ih.2]
                      congr 1; split_ifs
                      · simpa using hmod_int 0
                      · rw [modMap_mul hSpr hMΔ_cop (hxL k) (L.intCast_mem _), hmod_y k, hmod_int]
                  rw [hlin, modMap_add hSpr hMΔ_cop (L.intCast_mem _) (hsum_mod Finset.univ).1, hmod_int, (hsum_mod Finset.univ).2] at hmod_lhs
                  rw [← hmod_lhs]
                  push_cast; congr 1
                  refine Finset.sum_congr rfl fun k _ => ?_
                  by_cases hkc : I_list.contains k.1 = true
                  · rw [if_pos hkc, if_pos hkc]
                  · have hget : (decodeVecMod p.1 MΔ c)[k.1]?.getD 0 = y k := by
                      unfold decodeVecMod
                      rw [List.getElem?_eq_getElem (by simp [k.2]), Option.getD_some, List.getElem_map, List.getElem_range]
                      exact congrArg Int.ofNat (hc_eq k)
                    rw [if_neg hkc, if_neg hkc, hget]

end ClauseAProof

end PrimeQuadraticDecision
