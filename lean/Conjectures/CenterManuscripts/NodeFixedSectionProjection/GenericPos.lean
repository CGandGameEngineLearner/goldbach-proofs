import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.GenericPosAux

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve WithZero

private lemma val_le_exp_neg_one {k F : Type} [Field k] [Field F] [Algebra k F] [IsFunctionField k F]
    (P : Place k F) {z : F} (hz : P.1 z < 1) : P.1 z ≤ exp (-1 : ℤ) := by
  by_cases h0 : z = 0
  · simp [h0]
  · have hpos : 1 ≤ P.ord z := (P.valuation_lt_one_iff h0).mp hz
    rw [P.valuation_eq_exp_neg_ord h0, exp_le_exp]; omega

private lemma isAlg_of_le {L' : Type} [Field L'] [Algebra K L']
    {F₁ F₂ : IntermediateField K L'} (hle : F₁ ≤ F₂) {x : L'} (h : IsAlgebraic F₁ x) :
    IsAlgebraic F₂ x := by
  obtain ⟨p, hp0, hpe⟩ := h
  let f : F₁ →+* F₂ := (IntermediateField.inclusion hle).toRingHom
  refine ⟨p.map f, fun hz => hp0 (Polynomial.map_injective f
    (IntermediateField.inclusion_injective hle) (by simpa using hz)), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hpe

private lemma div_deg_single_one {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    [IsFunctionField k F] (P : Place k F) (c : ℤ) :
    Divisor.deg (Finsupp.single P c : Divisor k F) = c := by
  change (Finsupp.weight (fun Q : Place k F => (Q.deg : ℤ)) (Finsupp.single P c)) = c
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), P.deg_eq_one]; simp

private lemma exists_sec_diff {k F : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Algebra k F] [IsFunctionField k F] (hgen : genus k F = 1) {D E₁ E₂ : Divisor k F}
    (h1 : 0 < D.deg - E₁.deg) (h2 : 0 < D.deg - E₂.deg)
    (hlt : E₁.deg < E₂.deg) :
    ∃ f ∈ (D - E₁).sections, f ∉ (D - E₂).sections := by
  have he1 := ell_sub_eq_of_genus_one hgen (D := D) (E := E₁) h1
  have he2 := ell_sub_eq_of_genus_one hgen (D := D) (E := E₂) h2
  by_contra! hh
  have hm : (D - E₁).ell ≤ (D - E₂).ell := Submodule.finrank_mono hh
  omega

private lemma generic_pos_pair_v0_unram {L' : Type} [Field L'] [Algebra K L'] [IsAlgClosed L'] [CharZero L']
    {E_K : Type} [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    {E_L : Type} [Field E_L] [Algebra L' E_L] [Algebra E_K E_L] [IsFunctionField L' E_L]
    {fK : MvPolynomial (Fin 2) K} {x₀K x₁K : E_K}
    (hExtL : IsConstantExtension K E_K L' E_L) (hmK : IsPlaneModel fK x₀K x₁K)
    (hgenL : genus L' E_L = 1) {n : ℕ} (hn4 : 4 ≤ n)
    {g dg : Fin n → E_K} {D_L : Divisor L' E_L} (hDL_deg : D_L.deg = n)
    (hgL_span : Submodule.span L' (Set.range fun i => algebraMap E_K E_L (g i)) = D_L.sections)
    {a b : Fin n → L'} (hab_ind : AlgebraicIndependent K (Sum.elim a b))
    (hdiff_s : ∀ y : Fin n → L',
      diff L' (∑ i : Fin n, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) =
        (∑ i : Fin n, algebraMap L' E_L (y i) * algebraMap E_K E_L (dg i)) • diff L' (algebraMap E_K E_L x₀K))
    (htop_not_DL : ∀ P : Place L' E_L, P.ring.comap (algebraMap E_K E_L) = ⊤ → P ∉ D_L.support)
    (mkEvP : ∀ P : Place L' E_L, P.ring.comap (algebraMap E_K E_L) = ⊤ → E_K →ₐ[K] L')
    (hmkEvP : ∀ P htop z, mkEvP P htop z = P.value (algebraMap E_K E_L z))
    (htop_val_s : ∀ P htop (y : Fin n → L'),
      P.value (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) =
        ∑ i, mkEvP P htop (g i) * y i)
    (hs1_tr : Transcendental L' (∑ i, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)))
    (htop_ord_s : ∀ P htop (y : Fin n → L'),
      Transcendental L' (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) →
      (P.ordForm (diff L' (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i))) = 0 ↔
        ∑ i, mkEvP P htop (dg i) * y i ≠ 0) ∧
      (∑ i, mkEvP P htop (dg i) * y i = 0 →
        P.ordForm (diff L' (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i))) ≠ 0))
    (hmem_D2_iff : ∀ (P : Place L' E_L) (htop : P.ring.comap (algebraMap E_K E_L) = ⊤) f,
      f ∈ D_L.sections → ∀ df, diff L' f = df • diff L' (algebraMap E_K E_L x₀K) →
      (f ∈ (D_L - Finsupp.single P 2).sections ↔ P.value f = 0 ∧ P.value df = 0)) :
    let jL := algebraMap E_K E_L
    let s₁ := ∑ i : Fin n, algebraMap L' E_L (a i) * jL (g i)
    let s₂ := ∑ i : Fin n, algebraMap L' E_L (b i) * jL (g i)
    (∀ (Pa Pb : Place L' E_L) (htPa : Pa.ring.comap jL = ⊤) (htPb : Pb.ring.comap jL = ⊤),
      Pa ≠ Pb → ∃ i : Fin n, mkEvP Pa htPa (g i) - mkEvP Pb htPb (g i) ≠ 0) ∧
    (∀ (Pa Pb : Place L' E_L) (htPa : Pa.ring.comap jL = ⊤) (htPb : Pb.ring.comap jL = ⊤),
      Pa ≠ Pb → Pa.value s₁ = Pb.value s₁ → Pa.value s₂ = Pb.value s₂ → Pa.ordForm (diff L' s₁) = 0) := by
  classical
  intro jL s₁ s₂
  have hpair_v0_ne : ∀ (Pa Pb : Place L' E_L) (htPa : Pa.ring.comap jL = ⊤) (htPb : Pb.ring.comap jL = ⊤),
      Pa ≠ Pb → ∃ i : Fin n, mkEvP Pa htPa (g i) - mkEvP Pb htPb (g i) ≠ 0 := by
    intro Pa Pb htPa htPb hnab
    have hDa : D_L Pa = 0 := Finsupp.notMem_support_iff.mp (htop_not_DL Pa htPa)
    have hDb : D_L Pb = 0 := Finsupp.notMem_support_iff.mp (htop_not_DL Pb htPb)
    obtain ⟨f, hf1, hf2⟩ := exists_sec_diff hgenL (D := D_L)
      (E₁ := Finsupp.single Pa 1) (E₂ := Finsupp.single Pa 1 + Finsupp.single Pb 1)
      (by rw [hDL_deg, div_deg_single_one]; omega)
      (by rw [hDL_deg, map_add, div_deg_single_one, div_deg_single_one]; omega)
      (by rw [map_add, div_deg_single_one, div_deg_single_one]; omega)
    have hfD : f ∈ D_L.sections := fun R => (hf1 R).trans (exp_le_exp.mpr (by
      rw [Finsupp.sub_apply]
      exact sub_le_self _ (by by_cases hR : R = Pa <;> simp [hR])))
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun L').mp (hgL_span.symm ▸ hfD)
    by_contra! hh
    have hfa : Pa.value f = 0 := Pa.value_eq_zero ((by
      have h := hf1 Pa; rw [Finsupp.sub_apply, Finsupp.single_eq_same, hDa, zero_sub] at h; exact h : Pa.1 f ≤ exp (-1)).trans_lt
      (by rw [← exp_zero, exp_lt_exp]; omega))
    have hfb : Pb.value f = 0 := by
      have hsr : ∑ i, algebraMap L' E_L (r i) * jL (g i) = f := by
        simpa only [Algebra.smul_def] using hr
      rw [← hfa, ← hsr, htop_val_s Pb htPb r, htop_val_s Pa htPa r]
      exact Finset.sum_congr rfl fun i _ => by rw [sub_eq_zero.mp (hh i)]
    apply hf2; intro R
    by_cases hR : R = Pb
    · subst R
      change Pb.1 f ≤ exp (D_L Pb - ((Finsupp.single Pa (1 : ℤ)) Pb + (Finsupp.single Pb (1 : ℤ)) Pb))
      rw [Finsupp.single_eq_of_ne hnab.symm, Finsupp.single_eq_same, zero_add, hDb, zero_sub]
      exact val_le_exp_neg_one Pb ((Pb.value_eq_zero_iff Pb.deg_eq_one (by
        have h := hfD Pb; rw [hDb] at h; exact h)).mp hfb)
    · have h := hf1 R
      change R.1 f ≤ exp (D_L R - ((Finsupp.single Pa (1 : ℤ)) R + (Finsupp.single Pb (1 : ℤ)) R))
      change R.1 f ≤ exp (D_L R - (Finsupp.single Pa (1 : ℤ)) R) at h
      rw [Finsupp.single_eq_of_ne hR, add_zero]; exact h
  refine ⟨hpair_v0_ne, ?_⟩
  intro Pa Pb htPa htPb hnab h1 h2
  by_contra hram
  have hva0 : ∑ i, mkEvP Pa htPa (dg i) * a i = 0 := by
    by_contra hnz; exact hram ((htop_ord_s Pa htPa a hs1_tr).1.mpr hnz)
  let v0 : Fin n → L' := fun i => mkEvP Pa htPa (g i) - mkEvP Pb htPb (g i)
  let v1 : Fin n → L' := fun i => mkEvP Pa htPa (dg i)
  have hv0_a : ∑ i, v0 i * a i = 0 := by
    calc ∑ i, v0 i * a i
        = (∑ i, mkEvP Pa htPa (g i) * a i) - (∑ i, mkEvP Pb htPb (g i) * a i) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => sub_mul _ _ _
      _ = Pa.value s₁ - Pb.value s₁ := by rw [← htop_val_s Pa htPa a, ← htop_val_s Pb htPb a]
      _ = 0 := by rw [h1, sub_self]
  have hv0_b : ∑ i, v0 i * b i = 0 := by
    calc ∑ i, v0 i * b i
        = (∑ i, mkEvP Pa htPa (g i) * b i) - (∑ i, mkEvP Pb htPb (g i) * b i) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => sub_mul _ _ _
      _ = Pa.value s₂ - Pb.value s₂ := by rw [← htop_val_s Pa htPa b, ← htop_val_s Pb htPb b]
      _ = 0 := by rw [h2, sub_self]
  have hDa : D_L Pa = 0 := Finsupp.notMem_support_iff.mp (htop_not_DL Pa htPa)
  have hDb : D_L Pb = 0 := Finsupp.notMem_support_iff.mp (htop_not_DL Pb htPb)
  have hv0_ne : ∃ i, v0 i ≠ 0 := hpair_v0_ne Pa Pb htPa htPb hnab
  have hind : ∀ α : L', v1 ≠ fun i => α * v0 i := by
    intro α hα
    obtain ⟨f, hf1, hf2⟩ := exists_sec_diff hgenL (D := D_L)
      (E₁ := Finsupp.single Pa 1 + Finsupp.single Pb 1) (E₂ := Finsupp.single Pa 2 + Finsupp.single Pb 1)
      (by rw [hDL_deg, map_add, div_deg_single_one, div_deg_single_one]; omega)
      (by rw [hDL_deg, map_add, div_deg_single_one, div_deg_single_one]; omega)
      (by simp only [map_add, div_deg_single_one]; omega)
    have hfD : f ∈ D_L.sections := fun R => (hf1 R).trans (exp_le_exp.mpr (by
      rw [Finsupp.sub_apply, Finsupp.add_apply]
      exact sub_le_self _ (add_nonneg (by by_cases h : R = Pa <;> simp [h]) (by by_cases h : R = Pb <;> simp [h]))))
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun L').mp (hgL_span.symm ▸ hfD)
    have hfa : Pa.value f = 0 := Pa.value_eq_zero ((by
      have h := hf1 Pa; rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hnab, add_zero, hDa, zero_sub] at h; exact h : Pa.1 f ≤ exp (-1)).trans_lt
      (by rw [← exp_zero, exp_lt_exp]; omega))
    have hfb : Pb.value f = 0 := Pb.value_eq_zero ((by
      have h := hf1 Pb; rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hnab.symm,
        Finsupp.single_eq_same, zero_add, hDb, zero_sub] at h; exact h : Pb.1 f ≤ exp (-1)).trans_lt
      (by rw [← exp_zero, exp_lt_exp]; omega))
    have hsr : ∑ i, algebraMap L' E_L (r i) * jL (g i) = f := by
      simpa only [Algebra.smul_def] using hr
    have hv0r : ∑ i, v0 i * r i = 0 := by
      calc ∑ i, v0 i * r i
          = (∑ i, mkEvP Pa htPa (g i) * r i) - (∑ i, mkEvP Pb htPb (g i) * r i) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => sub_mul _ _ _
        _ = Pa.value f - Pb.value f := by rw [← htop_val_s Pa htPa r, ← htop_val_s Pb htPb r, hsr]
        _ = 0 := by rw [hfa, hfb, sub_self]
    have hv1r : ∑ i, v1 i * r i = 0 := by
      rw [hα]
      calc ∑ i, α * v0 i * r i
          = α * ∑ i, v0 i * r i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hv0r, mul_zero]
    have hdf_eq : diff L' f = (∑ i, algebraMap L' E_L (r i) * jL (dg i)) • diff L' (jL x₀K) := by
      rw [← hsr]; exact hdiff_s r
    have hdv0 : Pa.value (∑ i, algebraMap L' E_L (r i) * jL (dg i)) = 0 := by
      rw [map_sum, ← hv1r]; refine Finset.sum_congr rfl fun i _ => by
        rw [Pa.value_mul Pa.deg_eq_one (Pa.algebraMap_mem_ring _)
          (by change dg i ∈ Pa.ring.comap jL; rw [htPa]; trivial), Pa.value_algebraMap, ← hmkEvP Pa htPa, mul_comm]
    have hf2a := (hmem_D2_iff Pa htPa f hfD _ hdf_eq).mpr ⟨hfa, hdv0⟩
    apply hf2; intro R
    by_cases hRa : R = Pa
    · subst R
      change Pa.1 f ≤ exp (D_L Pa - ((Finsupp.single Pa (2 : ℤ)) Pa + (Finsupp.single Pb (1 : ℤ)) Pa))
      have h := hf2a Pa
      rw [Finsupp.sub_apply, Finsupp.single_eq_same, hDa, zero_sub] at h
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hnab, add_zero, hDa, zero_sub]; exact h
    · have h := hf1 R
      change R.1 f ≤ exp (D_L R - ((Finsupp.single Pa (2 : ℤ)) R + (Finsupp.single Pb (1 : ℤ)) R))
      rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hRa, zero_add] at h
      rw [Finsupp.single_eq_of_ne hRa, zero_add]; exact h
  let G : Finset L' := {mkEvP Pa htPa x₀K, mkEvP Pb htPb x₀K}
  let M : IntermediateField K L' := (algebraicClosure (adjoin K (G : Set L')) L').restrictScalars K
  have hGa : K⟮mkEvP Pa htPa x₀K⟯ ≤ adjoin K (G : Set L') := by
    rw [adjoin_le_iff]; rintro _ rfl; exact subset_adjoin K (G : Set L') (Finset.mem_insert_self _ _)
  have hGb : K⟮mkEvP Pb htPb x₀K⟯ ≤ adjoin K (G : Set L') := by
    rw [adjoin_le_iff]; rintro _ rfl; exact subset_adjoin K (G : Set L') (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hv0M (i : Fin n) : v0 i ∈ M := M.sub_mem
    (mem_algebraicClosure_iff.mpr (isAlg_of_le hGa (isAlgebraic_evP_over_x0 hExtL hmK (mkEvP Pa htPa) (g i))))
    (mem_algebraicClosure_iff.mpr (isAlg_of_le hGb (isAlgebraic_evP_over_x0 hExtL hmK (mkEvP Pb htPb) (g i))))
  have hv1M (i : Fin n) : v1 i ∈ M :=
    mem_algebraicClosure_iff.mpr (isAlg_of_le hGa (isAlgebraic_evP_over_x0 hExtL hmK (mkEvP Pa htPa) (dg i)))
  obtain ⟨k1, k2, hk12, hka1, hka2⟩ := elim_two hv0M hv1M hv0_ne hind hv0_a hva0
  obtain ⟨kb, hkb⟩ := elim_one hv0M hv0_ne hv0_b
  let rest_a := (Finset.univ.erase k1).erase k2
  let rest_b := Finset.univ.erase kb
  let S : Finset L' := G ∪ rest_a.image a ∪ rest_b.image b
  have hS_card : S.card < 2 * n := by
    have hG : G.card ≤ 2 := Finset.card_le_two
    have ca : (rest_a.image a).card ≤ n - 2 := Finset.card_image_le.trans (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk12.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega)
    have cb : (rest_b.image b).card ≤ n - 1 := Finset.card_image_le.trans (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
    have u1 := Finset.card_union_le G (rest_a.image a)
    have u2 := Finset.card_union_le (G ∪ rest_a.image a) (rest_b.image b)
    dsimp only [S]; omega
  have hM_S : ∀ z ∈ M, IsAlgebraic (adjoin K (S : Set L')) z := fun z hz =>
    isAlg_of_le (adjoin.mono K _ _ fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw))
      (mem_algebraicClosure_iff.mp hz)
  refine contradiction_of_elim_cards hab_ind hS_card (fun i => ?_) (fun i => ?_)
  · by_cases h1i : i = k1
    · subst h1i; exact isAlgebraic_of_mem_adjoin_over
        (fun w hw => Finset.mem_union_left _ (Finset.mem_union_right _ hw)) hM_S hka1
    · by_cases h2i : i = k2
      · subst h2i; exact isAlgebraic_of_mem_adjoin_over
          (fun w hw => Finset.mem_union_left _ (Finset.mem_union_right _ hw)) hM_S hka2
      · exact isAlgebraic_algebraMap (⟨a i, subset_adjoin K _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem a
            (Finset.mem_erase.mpr ⟨h2i, Finset.mem_erase.mpr ⟨h1i, Finset.mem_univ _⟩⟩))))⟩ : adjoin K (S : Set L'))
  · by_cases hbi : i = kb
    · subst hbi; exact isAlgebraic_of_mem_adjoin_over
        (fun w hw => Finset.mem_union_right _ hw) hM_S hkb
    · exact isAlgebraic_algebraMap (⟨b i, subset_adjoin K _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem b (Finset.mem_erase.mpr ⟨hbi, Finset.mem_univ _⟩)))⟩ : adjoin K (S : Set L'))

private lemma generic_pos_no_cusps {L' : Type} [Field L'] [Algebra K L'] [IsAlgClosed L'] [CharZero L']
    {E_K : Type} [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    {E_L : Type} [Field E_L] [Algebra L' E_L] [Algebra E_K E_L] [IsFunctionField L' E_L]
    {fK : MvPolynomial (Fin 2) K} {x₀K x₁K : E_K}
    (hExtL : IsConstantExtension K E_K L' E_L) (hmK : IsPlaneModel fK x₀K x₁K)
    (hgenL : genus L' E_L = 1) {n : ℕ} (hn4 : 4 ≤ n)
    {g dg : Fin n → E_K} {D_L : Divisor L' E_L} (hDL_deg : D_L.deg = n)
    (hgL_span : Submodule.span L' (Set.range fun i => algebraMap E_K E_L (g i)) = D_L.sections)
    {a b : Fin n → L'} (hab_ind : AlgebraicIndependent K (Sum.elim a b))
    (hdiff_s : ∀ y : Fin n → L',
      diff L' (∑ i : Fin n, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) =
        (∑ i : Fin n, algebraMap L' E_L (y i) * algebraMap E_K E_L (dg i)) • diff L' (algebraMap E_K E_L x₀K))
    (mkEvP : ∀ P : Place L' E_L, P.ring.comap (algebraMap E_K E_L) = ⊤ → E_K →ₐ[K] L')
    (hmkEvP : ∀ P htop z, mkEvP P htop z = P.value (algebraMap E_K E_L z))
    (hs1_tr : Transcendental L' (∑ i, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)))
    (hs2_tr : Transcendental L' (∑ i, algebraMap L' E_L (b i) * algebraMap E_K E_L (g i)))
    (htop_ord_s : ∀ P htop (y : Fin n → L'),
      Transcendental L' (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) →
      (P.ordForm (diff L' (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i))) = 0 ↔
        ∑ i, mkEvP P htop (dg i) * y i ≠ 0) ∧
      (∑ i, mkEvP P htop (dg i) * y i = 0 →
        P.ordForm (diff L' (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i))) ≠ 0))
    (hmem_D2_iff : ∀ (P : Place L' E_L) (htop : P.ring.comap (algebraMap E_K E_L) = ⊤) f,
      f ∈ D_L.sections → ∀ df, diff L' f = df • diff L' (algebraMap E_K E_L x₀K) →
      (f ∈ (D_L - Finsupp.single P 2).sections ↔ P.value f = 0 ∧ P.value df = 0))
    (P : Place L' E_L) (htop : P.ring.comap (algebraMap E_K E_L) = ⊤) (hP : P ∉ D_L.support) :
    P.ordForm (diff L' (∑ i, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i))) = 0 ∨
    P.ordForm (diff L' (∑ i, algebraMap L' E_L (b i) * algebraMap E_K E_L (g i))) = 0 := by
  classical
  let jL := algebraMap E_K E_L
  by_contra hh; push Not at hh
  have ha0 : ∑ i, mkEvP P htop (dg i) * a i = 0 := by
    by_contra hne; exact hh.1 ((htop_ord_s P htop a hs1_tr).1.mpr hne)
  have hb0 : ∑ i, mkEvP P htop (dg i) * b i = 0 := by
    by_contra hne; exact hh.2 ((htop_ord_s P htop b hs2_tr).1.mpr hne)
  have hdv_ne : ∃ i, mkEvP P htop (dg i) ≠ 0 := by
    obtain ⟨f, hf1, hf2⟩ := exists_sec_diff hgenL (D := D_L)
      (E₁ := Finsupp.single P 1) (E₂ := Finsupp.single P 2)
      (by rw [hDL_deg, div_deg_single_one]; omega)
      (by rw [hDL_deg, div_deg_single_one]; omega)
      (by rw [div_deg_single_one, div_deg_single_one]; omega)
    have hfD : f ∈ D_L.sections := fun R => (hf1 R).trans (exp_le_exp.mpr (by
      rw [Finsupp.sub_apply]; exact sub_le_self _ (by by_cases hR : R = P <;> simp [hR])))
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun L').mp (hgL_span.symm ▸ hfD)
    by_contra! hzero; apply hf2
    have hsr : ∑ i, algebraMap L' E_L (r i) * jL (g i) = f := by simpa only [Algebra.smul_def] using hr
    have hdf_eq : diff L' f = (∑ i, algebraMap L' E_L (r i) * jL (dg i)) • diff L' (jL x₀K) := by
      rw [← hsr]; exact hdiff_s r
    have hdv0 : P.value (∑ i, algebraMap L' E_L (r i) * jL (dg i)) = 0 := by
      rw [map_sum]; refine Finset.sum_eq_zero fun i _ => by
        rw [P.value_mul P.deg_eq_one (P.algebraMap_mem_ring _) (by change dg i ∈ P.ring.comap jL; rw [htop]; trivial),
          P.value_algebraMap, ← hmkEvP P htop, hzero i, mul_zero]
    have hD0 := Finsupp.notMem_support_iff.mp hP
    have hv0 : P.value f = 0 := P.value_eq_zero ((by
      have h := hf1 P; rw [Finsupp.sub_apply, Finsupp.single_eq_same, hD0, zero_sub] at h; exact h : P.1 f ≤ exp (-1)).trans_lt
      (by rw [← exp_zero, exp_lt_exp]; omega))
    exact (hmem_D2_iff P htop f hfD _ hdf_eq).mpr ⟨hv0, hdv0⟩
  let G : Finset L' := {mkEvP P htop x₀K}
  let M : IntermediateField K L' := (algebraicClosure (adjoin K (G : Set L')) L').restrictScalars K
  have hvM (i : Fin n) : mkEvP P htop (dg i) ∈ M :=
    mem_algebraicClosure_iff.mpr (isAlg_of_le (show K⟮mkEvP P htop x₀K⟯ ≤ adjoin K (G : Set L') by
      rw [adjoin_le_iff]; rintro _ rfl; exact subset_adjoin K (G : Set L') (Finset.mem_singleton_self _))
      (isAlgebraic_evP_over_x0 hExtL hmK (mkEvP P htop) (dg i)))
  obtain ⟨ka, hka⟩ := elim_one hvM hdv_ne ha0
  obtain ⟨kb, hkb⟩ := elim_one hvM hdv_ne hb0
  let S : Finset L' := G ∪ ((Finset.univ.erase ka).image a) ∪ ((Finset.univ.erase kb).image b)
  have hS_card : S.card < 2 * n := by
    have c1 := (Finset.card_image_le (s := Finset.univ.erase ka) (f := a)).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
    have c2 := (Finset.card_image_le (s := Finset.univ.erase kb) (f := b)).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
    have u1 := Finset.card_union_le G ((Finset.univ.erase ka).image a)
    have u2 := Finset.card_union_le (G ∪ (Finset.univ.erase ka).image a) ((Finset.univ.erase kb).image b)
    have : G.card = 1 := Finset.card_singleton _; dsimp only [S]; omega
  have hM_S : ∀ z ∈ M, IsAlgebraic (adjoin K (S : Set L')) z := fun z hz =>
    isAlg_of_le (adjoin.mono K _ _ fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw))
      (mem_algebraicClosure_iff.mp hz)
  refine contradiction_of_elim_cards hab_ind hS_card (fun i => ?_) (fun i => ?_)
  · by_cases hi : i = ka
    · subst hi; exact isAlgebraic_of_mem_adjoin_over
        (fun w hw => Finset.mem_union_left _ (Finset.mem_union_right _ hw)) hM_S hka
    · exact isAlgebraic_algebraMap (⟨a i, subset_adjoin K _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩))))⟩ : adjoin K (S : Set L'))
  · by_cases hi : i = kb
    · subst hi; exact isAlgebraic_of_mem_adjoin_over
        (fun w hw => Finset.mem_union_right _ hw) hM_S hkb
    · exact isAlgebraic_algebraMap (⟨b i, subset_adjoin K _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem b (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)))⟩ : adjoin K (S : Set L'))

private lemma generic_pos_no_tacnode {L' : Type} [Field L'] [Algebra K L'] [IsAlgClosed L'] [CharZero L']
    {E_K : Type} [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    {E_L : Type} [Field E_L] [Algebra L' E_L] [Algebra E_K E_L] [IsFunctionField L' E_L]
    {fK : MvPolynomial (Fin 2) K} {x₀K x₁K : E_K}
    (hExtL : IsConstantExtension K E_K L' E_L) (hmK : IsPlaneModel fK x₀K x₁K)
    (hgenL : genus L' E_L = 1) {n : ℕ} (hn4 : 4 ≤ n)
    {g dg : Fin n → E_K} {D_L : Divisor L' E_L} (hDL_deg : D_L.deg = n)
    (hgL_li : LinearIndependent L' (fun i => algebraMap E_K E_L (g i)))
    (hgL_span : Submodule.span L' (Set.range fun i => algebraMap E_K E_L (g i)) = D_L.sections)
    {a b : Fin n → L'} (hab_ind : AlgebraicIndependent K (Sum.elim a b))
    (hdiff_s : ∀ y : Fin n → L',
      diff L' (∑ i : Fin n, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) =
        (∑ i : Fin n, algebraMap L' E_L (y i) * algebraMap E_K E_L (dg i)) • diff L' (algebraMap E_K E_L x₀K))
    (mkEvP : ∀ P : Place L' E_L, P.ring.comap (algebraMap E_K E_L) = ⊤ → E_K →ₐ[K] L')
    (hmkEvP : ∀ P htop z, mkEvP P htop z = P.value (algebraMap E_K E_L z))
    (htop_val_s : ∀ P htop (y : Fin n → L'),
      P.value (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) =
        ∑ i, mkEvP P htop (g i) * y i)
    (hs1_tr : Transcendental L' (∑ i, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)))
    (htop_ord_s : ∀ P htop (y : Fin n → L'),
      Transcendental L' (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) →
      (P.ordForm (diff L' (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i))) = 0 ↔
        ∑ i, mkEvP P htop (dg i) * y i ≠ 0) ∧
      (∑ i, mkEvP P htop (dg i) * y i = 0 →
        P.ordForm (diff L' (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i))) ≠ 0))
    (hmem_D2_iff : ∀ (P : Place L' E_L) (htop : P.ring.comap (algebraMap E_K E_L) = ⊤) f,
      f ∈ D_L.sections → ∀ df, diff L' f = df • diff L' (algebraMap E_K E_L x₀K) →
      (f ∈ (D_L - Finsupp.single P 2).sections ↔ P.value f = 0 ∧ P.value df = 0))
    (P₁ P₂ : Place L' E_L) (htop1 : P₁.ring.comap (algebraMap E_K E_L) = ⊤)
    (htop2 : P₂.ring.comap (algebraMap E_K E_L) = ⊤) (hne : P₁ ≠ P₂)
    (hP1 : P₁ ∉ D_L.support) (hP2 : P₂ ∉ D_L.support)
    (hs1 : P₁.value (∑ i, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)) =
      P₂.value (∑ i, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)))
    (hs2 : P₁.value (∑ i, algebraMap L' E_L (b i) * algebraMap E_K E_L (g i)) =
      P₂.value (∑ i, algebraMap L' E_L (b i) * algebraMap E_K E_L (g i)))
    (htan : P₁.value (formRatio (diff L' (∑ i, algebraMap L' E_L (b i) * algebraMap E_K E_L (g i)))
        (diff L' (∑ i, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)))) =
      P₂.value (formRatio (diff L' (∑ i, algebraMap L' E_L (b i) * algebraMap E_K E_L (g i)))
        (diff L' (∑ i, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)))))
    (hpair_unram : ∀ (Pa Pb : Place L' E_L) (htPa : Pa.ring.comap (algebraMap E_K E_L) = ⊤)
      (htPb : Pb.ring.comap (algebraMap E_K E_L) = ⊤), Pa ≠ Pb →
      Pa.value (∑ i, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)) =
        Pb.value (∑ i, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)) →
      Pa.value (∑ i, algebraMap L' E_L (b i) * algebraMap E_K E_L (g i)) =
        Pb.value (∑ i, algebraMap L' E_L (b i) * algebraMap E_K E_L (g i)) →
      Pa.ordForm (diff L' (∑ i, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i))) = 0)
    (hv0_ne : ∃ i : Fin n, mkEvP P₁ htop1 (g i) - mkEvP P₂ htop2 (g i) ≠ 0) : False := by
  classical
  let jL := algebraMap E_K E_L
  let s₁ := ∑ i : Fin n, algebraMap L' E_L (a i) * jL (g i)
  let s₂ := ∑ i : Fin n, algebraMap L' E_L (b i) * jL (g i)
  have hD1 : D_L P₁ = 0 := Finsupp.notMem_support_iff.mp hP1
  have hD2 : D_L P₂ = 0 := Finsupp.notMem_support_iff.mp hP2
  let v0 : Fin n → L' := fun i => mkEvP P₁ htop1 (g i) - mkEvP P₂ htop2 (g i)
  let v1 : Fin n → L' := fun i => mkEvP P₁ htop1 (dg i)
  let v2 : Fin n → L' := fun i => mkEvP P₂ htop2 (dg i)
  let da1 := ∑ i, v1 i * a i; let da2 := ∑ i, v2 i * a i
  let db1 := ∑ i, v1 i * b i; let db2 := ∑ i, v2 i * b i
  have hv0_a : ∑ i, v0 i * a i = 0 := by
    calc ∑ i, v0 i * a i
        = (∑ i, mkEvP P₁ htop1 (g i) * a i) - (∑ i, mkEvP P₂ htop2 (g i) * a i) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => sub_mul _ _ _
      _ = P₁.value s₁ - P₂.value s₁ := by rw [← htop_val_s P₁ htop1 a, ← htop_val_s P₂ htop2 a]
      _ = 0 := by rw [hs1, sub_self]
  have hv0_b : ∑ i, v0 i * b i = 0 := by
    calc ∑ i, v0 i * b i
        = (∑ i, mkEvP P₁ htop1 (g i) * b i) - (∑ i, mkEvP P₂ htop2 (g i) * b i) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => sub_mul _ _ _
      _ = P₁.value s₂ - P₂.value s₂ := by rw [← htop_val_s P₁ htop1 b, ← htop_val_s P₂ htop2 b]
      _ = 0 := by rw [hs2, sub_self]
  have hda1_ne : da1 ≠ 0 := (htop_ord_s P₁ htop1 a hs1_tr).1.mp (hpair_unram P₁ P₂ htop1 htop2 hne hs1 hs2)
  have hda2_ne : da2 ≠ 0 := (htop_ord_s P₂ htop2 a hs1_tr).1.mp (hpair_unram P₂ P₁ htop2 htop1 hne.symm hs1.symm hs2.symm)
  have hval_ratio : ∀ (Pa : Place L' E_L) (htPa : Pa.ring.comap jL = ⊤),
      ∑ i, mkEvP Pa htPa (dg i) * a i ≠ 0 →
      Pa.value (formRatio (diff L' s₂) (diff L' s₁)) =
        (∑ i, mkEvP Pa htPa (dg i) * b i) / (∑ i, mkEvP Pa htPa (dg i) * a i) := by
    intro Pa htPa hda
    let fa : E_L := ∑ i, algebraMap L' E_L (a i) * jL (dg i)
    let fb : E_L := ∑ i, algebraMap L' E_L (b i) * jL (dg i)
    have hdt0_ne : diff L' (jL x₀K) ≠ 0 := (hExtL.transcendental hmK.transcendental).diff_ne_zero
    have hreg_dg (i : Fin n) : Pa.1 (jL (dg i)) ≤ 1 := by
      change dg i ∈ Pa.ring.comap jL; rw [htPa]; trivial
    have hfa_reg : Pa.1 fa ≤ 1 := Pa.1.map_sum_le fun i _ => by
      rw [map_mul]; exact (mul_le_mul' (Pa.algebraMap_mem_ring _) (hreg_dg i)).trans_eq (mul_one 1)
    have hfb_reg : Pa.1 fb ≤ 1 := Pa.1.map_sum_le fun i _ => by
      rw [map_mul]; exact (mul_le_mul' (Pa.algebraMap_mem_ring _) (hreg_dg i)).trans_eq (mul_one 1)
    have hfa_val : Pa.value fa = ∑ i, mkEvP Pa htPa (dg i) * a i := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by
        rw [Pa.value_mul Pa.deg_eq_one (Pa.algebraMap_mem_ring _) (hreg_dg i),
          Pa.value_algebraMap, ← hmkEvP Pa htPa, mul_comm]
    have hfb_val : Pa.value fb = ∑ i, mkEvP Pa htPa (dg i) * b i := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by
        rw [Pa.value_mul Pa.deg_eq_one (Pa.algebraMap_mem_ring _) (hreg_dg i),
          Pa.value_algebraMap, ← hmkEvP Pa htPa, mul_comm]
    have hfa_eq1 : Pa.1 fa = 1 :=
      le_antisymm hfa_reg (not_lt.mp ((Pa.value_eq_zero_iff Pa.deg_eq_one hfa_reg).not.mp (hfa_val ▸ hda)))
    have hfa_ne : fa ≠ 0 := fun hz => by simp [hz] at hfa_eq1
    have hr_eq : formRatio (diff L' s₂) (diff L' s₁) = fb / fa := by
      rw [hdiff_s b, hdiff_s a, show fb • diff L' (jL x₀K) = (fb / fa) • (fa • diff L' (jL x₀K)) by
        rw [smul_smul, div_mul_cancel₀ _ hfa_ne]]
      exact formRatio_smul_self (smul_ne_zero hfa_ne hdt0_ne) (fb / fa)
    rw [hr_eq, ← hfb_val, ← hfa_val]
    have hdiv_reg : Pa.1 (fb / fa) ≤ 1 := by rw [map_div₀, hfa_eq1, div_one]; exact hfb_reg
    have hmul := Pa.value_mul Pa.deg_eq_one hdiv_reg hfa_reg
    rw [div_mul_cancel₀ _ hfa_ne] at hmul
    exact eq_div_of_mul_eq (hfa_val ▸ hda) hmul.symm
  have htac_b : ∑ i, (da1 * v2 i - da2 * v1 i) * b i = 0 := by
    have hdiv : db1 / da1 = db2 / da2 := by
      rw [← hval_ratio P₁ htop1 hda1_ne, ← hval_ratio P₂ htop2 hda2_ne]; exact htan
    have hc : da1 * db2 - da2 * db1 = 0 := by
      have := (div_eq_div_iff hda1_ne hda2_ne).mp hdiv; linear_combination -this
    calc ∑ i, (da1 * v2 i - da2 * v1 i) * b i
        = da1 * db2 - da2 * db1 := by
            rw [show (∑ i, (da1 * v2 i - da2 * v1 i) * b i) =
              ∑ i, da1 * (v2 i * b i) - ∑ i, da2 * (v1 i * b i) by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring,
              ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 0 := hc
  by_cases hspan : ∀ α β : L', v2 ≠ fun i => α * v0 i + β * v1 i
  · let w : Fin n → L' := fun i => da1 * v2 i - da2 * v1 i
    have hw_ind : ∀ γ : L', w ≠ fun i => γ * v0 i := fun γ hγ => by
      apply hspan (γ / da1) (da2 / da1); ext i
      have hi := congrFun hγ i; dsimp only [w] at hi
      field_simp [hda1_ne]; linear_combination hi
    let G : Finset L' := {mkEvP P₁ htop1 x₀K, mkEvP P₂ htop2 x₀K}
    let M : IntermediateField K L' := (algebraicClosure (adjoin K (G : Set L')) L').restrictScalars K
    have hG1 : K⟮mkEvP P₁ htop1 x₀K⟯ ≤ adjoin K (G : Set L') := by
      rw [adjoin_le_iff]; rintro _ rfl; exact subset_adjoin K (G : Set L') (Finset.mem_insert_self _ _)
    have hG2 : K⟮mkEvP P₂ htop2 x₀K⟯ ≤ adjoin K (G : Set L') := by
      rw [adjoin_le_iff]; rintro _ rfl; exact subset_adjoin K (G : Set L') (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hv0M (i : Fin n) : v0 i ∈ M := M.sub_mem
      (mem_algebraicClosure_iff.mpr (isAlg_of_le hG1 (isAlgebraic_evP_over_x0 hExtL hmK (mkEvP P₁ htop1) (g i))))
      (mem_algebraicClosure_iff.mpr (isAlg_of_le hG2 (isAlgebraic_evP_over_x0 hExtL hmK (mkEvP P₂ htop2) (g i))))
    have hv1M (i : Fin n) : v1 i ∈ M :=
      mem_algebraicClosure_iff.mpr (isAlg_of_le hG1 (isAlgebraic_evP_over_x0 hExtL hmK (mkEvP P₁ htop1) (dg i)))
    have hv2M (i : Fin n) : v2 i ∈ M :=
      mem_algebraicClosure_iff.mpr (isAlg_of_le hG2 (isAlgebraic_evP_over_x0 hExtL hmK (mkEvP P₂ htop2) (dg i)))
    obtain ⟨ka, hka⟩ := elim_one hv0M hv0_ne hv0_a
    let rest_a := Finset.univ.erase ka
    let Ma : IntermediateField K L' := (adjoin (M : Type) (rest_a.image a : Set L')).restrictScalars K
    have hda1_Ma : da1 ∈ Ma := Ma.sum_mem fun i _ =>
      Ma.mul_mem ((adjoin M _).algebraMap_mem ⟨v1 i, hv1M i⟩)
        (by by_cases hi : i = ka
            · subst hi; exact hka
            · exact subset_adjoin M _ (Finset.mem_image_of_mem a (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)))
    have hda2_Ma : da2 ∈ Ma := Ma.sum_mem fun i _ =>
      Ma.mul_mem ((adjoin M _).algebraMap_mem ⟨v2 i, hv2M i⟩)
        (by by_cases hi : i = ka
            · subst hi; exact hka
            · exact subset_adjoin M _ (Finset.mem_image_of_mem a (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)))
    have hv0Ma (i : Fin n) : v0 i ∈ Ma := (adjoin M _).algebraMap_mem ⟨v0 i, hv0M i⟩
    have hwMa (i : Fin n) : w i ∈ Ma := Ma.sub_mem
      (Ma.mul_mem hda1_Ma ((adjoin M _).algebraMap_mem ⟨v2 i, hv2M i⟩))
      (Ma.mul_mem hda2_Ma ((adjoin M _).algebraMap_mem ⟨v1 i, hv1M i⟩))
    obtain ⟨kb1, kb2, hkb12, hkb1, hkb2⟩ := elim_two hv0Ma hwMa hv0_ne hw_ind hv0_b htac_b
    let rest_b := (Finset.univ.erase kb1).erase kb2
    let S : Finset L' := G ∪ rest_a.image a ∪ rest_b.image b
    have hS_card : S.card < 2 * n := by
      have hG : G.card ≤ 2 := Finset.card_le_two
      have ca : (rest_a.image a).card ≤ n - 1 := Finset.card_image_le.trans (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
      have cb : (rest_b.image b).card ≤ n - 2 := Finset.card_image_le.trans (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hkb12.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega)
      have u1 := Finset.card_union_le G (rest_a.image a)
      have u2 := Finset.card_union_le (G ∪ rest_a.image a) (rest_b.image b)
      dsimp only [S]; omega
    have hM_S : ∀ z ∈ M, IsAlgebraic (adjoin K (S : Set L')) z := fun z hz =>
      isAlg_of_le (adjoin.mono K _ _ fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw))
        (mem_algebraicClosure_iff.mp hz)
    have hMa_S : ∀ z ∈ Ma, IsAlgebraic (adjoin K (S : Set L')) z := fun z hz =>
      isAlgebraic_of_mem_adjoin_over
        (fun w hw => Finset.mem_union_left _ (Finset.mem_union_right _ hw)) hM_S hz
    refine contradiction_of_elim_cards hab_ind hS_card (fun i => ?_) (fun i => ?_)
    · by_cases hi : i = ka
      · subst hi; exact isAlgebraic_of_mem_adjoin_over
          (fun w hw => Finset.mem_union_left _ (Finset.mem_union_right _ hw)) hM_S hka
      · exact isAlgebraic_algebraMap (⟨a i, subset_adjoin K _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩))))⟩ : adjoin K (S : Set L'))
    · by_cases h1i : i = kb1
      · subst h1i; exact isAlgebraic_of_mem_adjoin_over
          (fun w hw => Finset.mem_union_right _ hw) hMa_S hkb1
      · by_cases h2i : i = kb2
        · subst h2i; exact isAlgebraic_of_mem_adjoin_over
            (fun w hw => Finset.mem_union_right _ hw) hMa_S hkb2
        · exact isAlgebraic_algebraMap (⟨b i, subset_adjoin K _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem b
              (Finset.mem_erase.mpr ⟨h2i, Finset.mem_erase.mpr ⟨h1i, Finset.mem_univ _⟩⟩)))⟩ : adjoin K (S : Set L'))
  · push_neg at hspan
    obtain ⟨α, β, hv2_eq⟩ := hspan
    exact tacnode_subcase_B_contra hExtL hmK hgenL hn4 hDL_deg hgL_li hgL_span hab_ind hdiff_s
      P₁ P₂ hne htop1 htop2 hD1 hD2 (mkEvP P₁ htop1) (mkEvP P₂ htop2)
      (hmkEvP P₁ htop1) (hmkEvP P₂ htop2) (htop_val_s P₁ htop1) (htop_val_s P₂ htop2)
      (hmem_D2_iff P₁ htop1) (hmem_D2_iff P₂ htop2) α β hv2_eq hv0_a hv0_b hv0_ne

private lemma generic_pos_no_triple {L' : Type} [Field L'] [Algebra K L'] [IsAlgClosed L'] [CharZero L']
    {E_K : Type} [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    {E_L : Type} [Field E_L] [Algebra L' E_L] [Algebra E_K E_L] [IsFunctionField L' E_L]
    {fK : MvPolynomial (Fin 2) K} {x₀K x₁K : E_K}
    (hExtL : IsConstantExtension K E_K L' E_L) (hmK : IsPlaneModel fK x₀K x₁K)
    (hgenL : genus L' E_L = 1) {n : ℕ} (hn4 : 4 ≤ n)
    {g : Fin n → E_K} {D_L : Divisor L' E_L} (hDL_deg : D_L.deg = n)
    (hgL_span : Submodule.span L' (Set.range fun i => algebraMap E_K E_L (g i)) = D_L.sections)
    {a b : Fin n → L'} (hab_ind : AlgebraicIndependent K (Sum.elim a b))
    (mkEvP : ∀ P : Place L' E_L, P.ring.comap (algebraMap E_K E_L) = ⊤ → E_K →ₐ[K] L')
    (htop_val_s : ∀ P htop (y : Fin n → L'),
      P.value (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) =
        ∑ i, mkEvP P htop (g i) * y i)
    (P₁ P₂ P₃ : Place L' E_L) (htop1 : P₁.ring.comap (algebraMap E_K E_L) = ⊤)
    (htop2 : P₂.ring.comap (algebraMap E_K E_L) = ⊤) (htop3 : P₃.ring.comap (algebraMap E_K E_L) = ⊤)
    (h12 : P₁ ≠ P₂) (h13 : P₁ ≠ P₃) (h23 : P₂ ≠ P₃)
    (hP1 : P₁ ∉ D_L.support) (hP2 : P₂ ∉ D_L.support) (hP3 : P₃ ∉ D_L.support)
    (hs12 : P₁.value (∑ i, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)) =
      P₂.value (∑ i, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)))
    (hs22 : P₁.value (∑ i, algebraMap L' E_L (b i) * algebraMap E_K E_L (g i)) =
      P₂.value (∑ i, algebraMap L' E_L (b i) * algebraMap E_K E_L (g i)))
    (hs13 : P₁.value (∑ i, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)) =
      P₃.value (∑ i, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)))
    (hs23 : P₁.value (∑ i, algebraMap L' E_L (b i) * algebraMap E_K E_L (g i)) =
      P₃.value (∑ i, algebraMap L' E_L (b i) * algebraMap E_K E_L (g i)))
    (hv1_ne : ∃ i : Fin n, mkEvP P₁ htop1 (g i) - mkEvP P₂ htop2 (g i) ≠ 0) : False := by
  classical
  let jL := algebraMap E_K E_L
  let v1 : Fin n → L' := fun i => mkEvP P₁ htop1 (g i) - mkEvP P₂ htop2 (g i)
  let v2 : Fin n → L' := fun i => mkEvP P₁ htop1 (g i) - mkEvP P₃ htop3 (g i)
  have hsum_eq (Pa Pb : Place L' E_L) (htPa : Pa.ring.comap jL = ⊤) (htPb : Pb.ring.comap jL = ⊤)
      (y : Fin n → L')
      (he : Pa.value (∑ i, algebraMap L' E_L (y i) * jL (g i)) =
        Pb.value (∑ i, algebraMap L' E_L (y i) * jL (g i))) :
      ∑ i, (mkEvP Pa htPa (g i) - mkEvP Pb htPb (g i)) * y i = 0 := by
    calc ∑ i, (mkEvP Pa htPa (g i) - mkEvP Pb htPb (g i)) * y i
        = (∑ i, mkEvP Pa htPa (g i) * y i) - (∑ i, mkEvP Pb htPb (g i) * y i) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => sub_mul _ _ _
      _ = 0 := by rw [← htop_val_s Pa htPa y, ← htop_val_s Pb htPb y, he, sub_self]
  have hv1_a := hsum_eq P₁ P₂ htop1 htop2 a hs12
  have hv1_b := hsum_eq P₁ P₂ htop1 htop2 b hs22
  have hv2_a := hsum_eq P₁ P₃ htop1 htop3 a hs13
  have hv2_b := hsum_eq P₁ P₃ htop1 htop3 b hs23
  have hind : ∀ α : L', v2 ≠ fun i => α * v1 i := by
    intro α hα
    obtain ⟨f, hf1, hf2⟩ := exists_sec_diff hgenL (D := D_L)
      (E₁ := Finsupp.single P₁ 1 + Finsupp.single P₂ 1)
      (E₂ := Finsupp.single P₁ 1 + Finsupp.single P₂ 1 + Finsupp.single P₃ 1)
      (by rw [hDL_deg, map_add, div_deg_single_one, div_deg_single_one]; omega)
      (by rw [hDL_deg, map_add, map_add, div_deg_single_one, div_deg_single_one, div_deg_single_one]; omega)
      (by simp only [map_add, div_deg_single_one]; omega)
    have hD1 := Finsupp.notMem_support_iff.mp hP1
    have hD2 := Finsupp.notMem_support_iff.mp hP2
    have hD3 := Finsupp.notMem_support_iff.mp hP3
    have hfD : f ∈ D_L.sections := fun R => (hf1 R).trans (exp_le_exp.mpr (by
      rw [Finsupp.sub_apply, Finsupp.add_apply]
      exact sub_le_self _ (add_nonneg (by by_cases h : R = P₁ <;> simp [h]) (by by_cases h : R = P₂ <;> simp [h]))))
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun L').mp (hgL_span.symm ▸ hfD)
    have hf1v : P₁.value f = 0 := P₁.value_eq_zero ((by
      have h := hf1 P₁; rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h12, add_zero, hD1, zero_sub] at h; exact h : P₁.1 f ≤ exp (-1)).trans_lt
      (by rw [← exp_zero, exp_lt_exp]; omega))
    have hf2v : P₂.value f = 0 := P₂.value_eq_zero ((by
      have h := hf1 P₂; rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne h12.symm,
        Finsupp.single_eq_same, zero_add, hD2, zero_sub] at h; exact h : P₂.1 f ≤ exp (-1)).trans_lt
      (by rw [← exp_zero, exp_lt_exp]; omega))
    have hsr : ∑ i, algebraMap L' E_L (r i) * jL (g i) = f := by simpa only [Algebra.smul_def] using hr
    have hv1r : ∑ i, v1 i * r i = 0 := hsum_eq P₁ P₂ htop1 htop2 r (by rw [hsr, hf1v, hf2v])
    have hv2r : ∑ i, v2 i * r i = 0 := by
      rw [hα]
      calc ∑ i, α * v1 i * r i
          = α * ∑ i, v1 i * r i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hv1r, mul_zero]
    have hf3v : P₃.value f = 0 := by
      have : P₁.value f - P₃.value f = 0 := by
        rw [← hv2r, ← hsr, htop_val_s P₁ htop1 r, htop_val_s P₃ htop3 r, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => (sub_mul _ _ _).symm
      rw [hf1v, zero_sub, neg_eq_zero] at this; exact this
    apply hf2; intro R
    by_cases hR : R = P₃
    · subst R
      change P₃.1 f ≤ exp (D_L P₃ - ((Finsupp.single P₁ (1 : ℤ)) P₃ +
        (Finsupp.single P₂ (1 : ℤ)) P₃ + (Finsupp.single P₃ (1 : ℤ)) P₃))
      rw [Finsupp.single_eq_of_ne h13.symm, Finsupp.single_eq_of_ne h23.symm,
        Finsupp.single_eq_same, zero_add, zero_add, hD3, zero_sub]
      exact val_le_exp_neg_one P₃ ((P₃.value_eq_zero_iff P₃.deg_eq_one (by
        have h := hfD P₃; rw [hD3] at h; exact h)).mp hf3v)
    · have h := hf1 R
      change R.1 f ≤ exp (D_L R - ((Finsupp.single P₁ (1 : ℤ)) R +
        (Finsupp.single P₂ (1 : ℤ)) R + (Finsupp.single P₃ (1 : ℤ)) R))
      change R.1 f ≤ exp (D_L R - ((Finsupp.single P₁ (1 : ℤ)) R +
        (Finsupp.single P₂ (1 : ℤ)) R)) at h
      rw [Finsupp.single_eq_of_ne hR, add_zero]; exact h
  let G : Finset L' := {mkEvP P₁ htop1 x₀K, mkEvP P₂ htop2 x₀K, mkEvP P₃ htop3 x₀K}
  let M : IntermediateField K L' := (algebraicClosure (adjoin K (G : Set L')) L').restrictScalars K
  have hG1 : K⟮mkEvP P₁ htop1 x₀K⟯ ≤ adjoin K (G : Set L') := by
    rw [adjoin_le_iff]; rintro _ rfl; exact subset_adjoin K (G : Set L') (Finset.mem_insert_self _ _)
  have hG2 : K⟮mkEvP P₂ htop2 x₀K⟯ ≤ adjoin K (G : Set L') := by
    rw [adjoin_le_iff]; rintro _ rfl; exact subset_adjoin K (G : Set L') (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hG3 : K⟮mkEvP P₃ htop3 x₀K⟯ ≤ adjoin K (G : Set L') := by
    rw [adjoin_le_iff]; rintro _ rfl; exact subset_adjoin K (G : Set L') (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hv1M (i : Fin n) : v1 i ∈ M := M.sub_mem
    (mem_algebraicClosure_iff.mpr (isAlg_of_le hG1 (isAlgebraic_evP_over_x0 hExtL hmK (mkEvP P₁ htop1) (g i))))
    (mem_algebraicClosure_iff.mpr (isAlg_of_le hG2 (isAlgebraic_evP_over_x0 hExtL hmK (mkEvP P₂ htop2) (g i))))
  have hv2M (i : Fin n) : v2 i ∈ M := M.sub_mem
    (mem_algebraicClosure_iff.mpr (isAlg_of_le hG1 (isAlgebraic_evP_over_x0 hExtL hmK (mkEvP P₁ htop1) (g i))))
    (mem_algebraicClosure_iff.mpr (isAlg_of_le hG3 (isAlgebraic_evP_over_x0 hExtL hmK (mkEvP P₃ htop3) (g i))))
  obtain ⟨ka1, ka2, hka12, hka1, hka2⟩ := elim_two hv1M hv2M hv1_ne hind hv1_a hv2_a
  obtain ⟨kb1, kb2, hkb12, hkb1, hkb2⟩ := elim_two hv1M hv2M hv1_ne hind hv1_b hv2_b
  let rest_a := (Finset.univ.erase ka1).erase ka2
  let rest_b := (Finset.univ.erase kb1).erase kb2
  let S : Finset L' := G ∪ rest_a.image a ∪ rest_b.image b
  have hS_card : S.card < 2 * n := by
    have hG : G.card ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have ca : (rest_a.image a).card ≤ n - 2 := Finset.card_image_le.trans (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hka12.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega)
    have cb : (rest_b.image b).card ≤ n - 2 := Finset.card_image_le.trans (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hkb12.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega)
    have u1 := Finset.card_union_le G (rest_a.image a)
    have u2 := Finset.card_union_le (G ∪ rest_a.image a) (rest_b.image b)
    dsimp only [S]; omega
  have hM_S : ∀ z ∈ M, IsAlgebraic (adjoin K (S : Set L')) z := fun z hz =>
    isAlg_of_le (adjoin.mono K _ _ fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw))
      (mem_algebraicClosure_iff.mp hz)
  refine contradiction_of_elim_cards hab_ind hS_card (fun i => ?_) (fun i => ?_)
  · by_cases h1i : i = ka1
    · subst h1i; exact isAlgebraic_of_mem_adjoin_over
        (fun w hw => Finset.mem_union_left _ (Finset.mem_union_right _ hw)) hM_S hka1
    · by_cases h2i : i = ka2
      · subst h2i; exact isAlgebraic_of_mem_adjoin_over
          (fun w hw => Finset.mem_union_left _ (Finset.mem_union_right _ hw)) hM_S hka2
      · exact isAlgebraic_algebraMap (⟨a i, subset_adjoin K _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem a
            (Finset.mem_erase.mpr ⟨h2i, Finset.mem_erase.mpr ⟨h1i, Finset.mem_univ _⟩⟩))))⟩ : adjoin K (S : Set L'))
  · by_cases h1i : i = kb1
    · subst h1i; exact isAlgebraic_of_mem_adjoin_over
        (fun w hw => Finset.mem_union_right _ hw) hM_S hkb1
    · by_cases h2i : i = kb2
      · subst h2i; exact isAlgebraic_of_mem_adjoin_over
          (fun w hw => Finset.mem_union_right _ hw) hM_S hkb2
      · exact isAlgebraic_algebraMap (⟨b i, subset_adjoin K _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem b
            (Finset.mem_erase.mpr ⟨h2i, Finset.mem_erase.mpr ⟨h1i, Finset.mem_univ _⟩⟩)))⟩ : adjoin K (S : Set L'))

private lemma generic_pos_lp_no_partner {L' : Type} [Field L'] [Algebra K L'] [IsAlgClosed L'] [CharZero L']
    {E_K : Type} [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    {E_L : Type} [Field E_L] [Algebra L' E_L] [Algebra E_K E_L] [IsFunctionField L' E_L]
    {fK : MvPolynomial (Fin 2) K} {x₀K x₁K : E_K}
    (hExtL : IsConstantExtension K E_K L' E_L) (hmK : IsPlaneModel fK x₀K x₁K)
    (hgenL : genus L' E_L = 1) {n : ℕ} (hn4 : 4 ≤ n)
    {liftPlace : Place K E_K → Place L' E_L}
    (hlp_val : ∀ (Q : Place K E_K) (z : E_K), Q.1 z ≤ 1 →
      (liftPlace Q).1 (algebraMap E_K E_L z) ≤ 1 ∧
      (liftPlace Q).value (algebraMap E_K E_L z) = algebraMap K L' (Q.value z))
    (hcover : ∀ P : Place L' E_L, P.ring.comap (algebraMap E_K E_L) = ⊤ ∨ ∃ Q, P = liftPlace Q)
    {g : Fin n → E_K} {D_K : Divisor K E_K} {D_L : Divisor L' E_L}
    (hDL_apply_lp : ∀ Q, D_L (liftPlace Q) = D_K Q) (hDL_deg : D_L.deg = n)
    (hgK_mem : ∀ i : Fin n, g i ∈ D_K.sections)
    (hgL_span : Submodule.span L' (Set.range fun i => algebraMap E_K E_L (g i)) = D_L.sections)
    {a b : Fin n → L'} (hab_ind : AlgebraicIndependent K (Sum.elim a b))
    (mkEvP : ∀ P : Place L' E_L, P.ring.comap (algebraMap E_K E_L) = ⊤ → E_K →ₐ[K] L')
    (hmkEvP : ∀ P htop z, mkEvP P htop z = P.value (algebraMap E_K E_L z))
    (Q : Place K E_K) (hQ : Q ∉ D_K.support) (P₂ : Place L' E_L)
    (hne : P₂ ≠ liftPlace Q) (hP2 : P₂ ∉ D_L.support)
    (hs : P₂.value (∑ i, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)) =
        (liftPlace Q).value (∑ i, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)) ∧
      P₂.value (∑ i, algebraMap L' E_L (b i) * algebraMap E_K E_L (g i)) =
        (liftPlace Q).value (∑ i, algebraMap L' E_L (b i) * algebraMap E_K E_L (g i))) : False := by
  classical
  let jL := algebraMap E_K E_L
  let gL : Fin n → E_L := fun i => jL (g i)
  let P₁ := liftPlace Q
  have hD1 : D_L P₁ = 0 := by rw [hDL_apply_lp]; exact Finsupp.notMem_support_iff.mp hQ
  have hD2 : D_L P₂ = 0 := Finsupp.notMem_support_iff.mp hP2
  have hreg1 (i : Fin n) : P₁.1 (gL i) ≤ 1 := by
    simpa [hD1] using (show gL i ∈ D_L.sections by rw [← hgL_span]; exact Submodule.subset_span ⟨i, rfl⟩) P₁
  have hreg2 (i : Fin n) : P₂.1 (gL i) ≤ 1 := by
    simpa [hD2] using (show gL i ∈ D_L.sections by rw [← hgL_span]; exact Submodule.subset_span ⟨i, rfl⟩) P₂
  let v : Fin n → L' := fun i => P₂.value (gL i) - P₁.value (gL i)
  have hv_ne : ∃ i, v i ≠ 0 := by
    obtain ⟨f, hf1, hf2⟩ := exists_sec_diff hgenL (D := D_L)
      (E₁ := Finsupp.single P₁ 1) (E₂ := Finsupp.single P₁ 1 + Finsupp.single P₂ 1)
      (by rw [hDL_deg, div_deg_single_one]; omega)
      (by rw [hDL_deg, map_add, div_deg_single_one, div_deg_single_one]; omega)
      (by rw [map_add, div_deg_single_one, div_deg_single_one]; omega)
    have hfD : f ∈ D_L.sections := fun R => (hf1 R).trans (exp_le_exp.mpr (by
      rw [Finsupp.sub_apply]; exact sub_le_self _ (by by_cases hR : R = P₁ <;> simp [hR])))
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun L').mp (hgL_span.symm ▸ hfD)
    by_contra! hh
    have hP1_v : P₁.value f = 0 := P₁.value_eq_zero ((by
      have h := hf1 P₁; rw [Finsupp.sub_apply, Finsupp.single_eq_same, hD1, zero_sub] at h; exact h : P₁.1 f ≤ exp (-1)).trans_lt
      (by rw [← exp_zero, exp_lt_exp]; omega))
    have hP2_v : P₂.value f = 0 := by
      rw [← hP1_v, ← hr, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Algebra.smul_def,
          P₂.value_mul P₂.deg_eq_one (P₂.algebraMap_mem_ring _) (hreg2 i),
          P₁.value_mul P₁.deg_eq_one (P₁.algebraMap_mem_ring _) (hreg1 i),
          P₂.value_algebraMap, P₁.value_algebraMap, sub_eq_zero.mp (hh i)]
    apply hf2; intro R
    by_cases hR : R = P₂
    · subst R
      change P₂.1 f ≤ exp (D_L P₂ - ((Finsupp.single P₁ (1 : ℤ)) P₂ + (Finsupp.single P₂ (1 : ℤ)) P₂))
      rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same, zero_add, hD2, zero_sub]
      exact val_le_exp_neg_one P₂ ((P₂.value_eq_zero_iff P₂.deg_eq_one (by
        have h := hfD P₂; rw [hD2] at h; exact h)).mp hP2_v)
    · have h := hf1 R
      change R.1 f ≤ exp (D_L R - ((Finsupp.single P₁ (1 : ℤ)) R + (Finsupp.single P₂ (1 : ℤ)) R))
      change R.1 f ≤ exp (D_L R - (Finsupp.single P₁ (1 : ℤ)) R) at h
      rw [Finsupp.single_eq_of_ne hR, add_zero]; exact h
  have hsum_v (y : Fin n → L') :
      P₂.value (∑ i, algebraMap L' E_L (y i) * gL i) = P₁.value (∑ i, algebraMap L' E_L (y i) * gL i) →
      ∑ i, v i * y i = 0 := by
    intro heq; rw [map_sum, map_sum] at heq
    have : ∑ i, P₂.value (gL i) * y i = ∑ i, P₁.value (gL i) * y i := by
      calc ∑ i, P₂.value (gL i) * y i
          = ∑ i, P₂.value (algebraMap L' E_L (y i) * gL i) := Finset.sum_congr rfl fun i _ => by
              rw [P₂.value_mul P₂.deg_eq_one (P₂.algebraMap_mem_ring _) (hreg2 i), P₂.value_algebraMap, mul_comm]
        _ = ∑ i, P₁.value (algebraMap L' E_L (y i) * gL i) := heq
        _ = ∑ i, P₁.value (gL i) * y i := Finset.sum_congr rfl fun i _ => by
              rw [P₁.value_mul P₁.deg_eq_one (P₁.algebraMap_mem_ring _) (hreg1 i), P₁.value_algebraMap, mul_comm]
    simp only [v, sub_mul, Finset.sum_sub_distrib, this, sub_self]
  have ha0 := hsum_v a hs.1; have hb0 := hsum_v b hs.2
  rcases hcover P₂ with htop2 | ⟨Q₂, rfl⟩
  · let G : Finset L' := {mkEvP P₂ htop2 x₀K}
    let M : IntermediateField K L' := (algebraicClosure (adjoin K (G : Set L')) L').restrictScalars K
    have hvM (i : Fin n) : v i ∈ M := by
      have h1m : P₁.value (gL i) ∈ M := by
        have : P₁.value (gL i) = algebraMap K L' (Q.value (g i)) := (hlp_val Q _ (by
          have h0 := Finsupp.notMem_support_iff.mp hQ
          have h := hgK_mem i Q; rw [h0] at h; exact h)).2
        rw [this]; exact M.algebraMap_mem _
      have h2m : P₂.value (gL i) ∈ M :=
        mem_algebraicClosure_iff.mpr (isAlg_of_le (show K⟮mkEvP P₂ htop2 x₀K⟯ ≤ adjoin K (G : Set L') by
          rw [adjoin_le_iff]; rintro _ rfl; exact subset_adjoin K (G : Set L') (Finset.mem_singleton_self _))
          (by rw [← hmkEvP P₂ htop2 (g i)]; exact isAlgebraic_evP_over_x0 hExtL hmK (mkEvP P₂ htop2) (g i)))
      exact M.sub_mem h2m h1m
    obtain ⟨ka, hka⟩ := elim_one hvM hv_ne ha0
    obtain ⟨kb, hkb⟩ := elim_one hvM hv_ne hb0
    let S : Finset L' := G ∪ ((Finset.univ.erase ka).image a) ∪ ((Finset.univ.erase kb).image b)
    have hS_card : S.card < 2 * n := by
      have c1 := (Finset.card_image_le (s := Finset.univ.erase ka) (f := a)).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
      have c2 := (Finset.card_image_le (s := Finset.univ.erase kb) (f := b)).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
      have u1 := Finset.card_union_le G ((Finset.univ.erase ka).image a)
      have u2 := Finset.card_union_le (G ∪ (Finset.univ.erase ka).image a) ((Finset.univ.erase kb).image b)
      have : G.card = 1 := Finset.card_singleton _; dsimp only [S]; omega
    have hM_S : ∀ z ∈ M, IsAlgebraic (adjoin K (S : Set L')) z := fun z hz =>
      isAlg_of_le (adjoin.mono K _ _ fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw))
        (mem_algebraicClosure_iff.mp hz)
    refine contradiction_of_elim_cards hab_ind hS_card (fun i => ?_) (fun i => ?_)
    · by_cases hi : i = ka
      · subst hi; exact isAlgebraic_of_mem_adjoin_over
          (fun w hw => Finset.mem_union_left _ (Finset.mem_union_right _ hw)) hM_S hka
      · exact isAlgebraic_algebraMap (⟨a i, subset_adjoin K _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩))))⟩ : adjoin K (S : Set L'))
    · by_cases hi : i = kb
      · subst hi; exact isAlgebraic_of_mem_adjoin_over
          (fun w hw => Finset.mem_union_right _ hw) hM_S hkb
      · exact isAlgebraic_algebraMap (⟨b i, subset_adjoin K _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem b (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)))⟩ : adjoin K (S : Set L'))
  · let M : IntermediateField K L' := ⊥
    have hvM (i : Fin n) : v i ∈ M := by
      have h1m : P₁.value (gL i) = algebraMap K L' (Q.value (g i)) := (hlp_val Q _ (by
        have h0 := Finsupp.notMem_support_iff.mp hQ
        have h := hgK_mem i Q; rw [h0] at h; exact h)).2
      have h2m : (liftPlace Q₂).value (gL i) = algebraMap K L' (Q₂.value (g i)) := (hlp_val Q₂ _ (by
        have h0 : D_K Q₂ = 0 := by rw [← hDL_apply_lp]; exact hD2
        have h := hgK_mem i Q₂; rw [h0] at h; exact h)).2
      rw [show v i = algebraMap K L' (Q₂.value (g i) - Q.value (g i)) by
        dsimp only [v]; rw [h2m, h1m, map_sub]]
      exact M.algebraMap_mem _
    obtain ⟨ka, hka⟩ := elim_one hvM hv_ne ha0
    obtain ⟨kb, hkb⟩ := elim_one hvM hv_ne hb0
    let S : Finset L' := ((Finset.univ.erase ka).image a) ∪ ((Finset.univ.erase kb).image b)
    have hS_card : S.card < 2 * n := by
      have c1 := (Finset.card_image_le (s := Finset.univ.erase ka) (f := a)).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
      have c2 := (Finset.card_image_le (s := Finset.univ.erase kb) (f := b)).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
      have u1 := Finset.card_union_le ((Finset.univ.erase ka).image a) ((Finset.univ.erase kb).image b)
      dsimp only [S]; omega
    have hM_S : ∀ z ∈ M, IsAlgebraic (adjoin K (S : Set L')) z := fun z hz => by
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hz
      exact isAlgebraic_algebraMap (⟨algebraMap K L' c, (adjoin K (S : Set L')).algebraMap_mem c⟩ : adjoin K (S : Set L'))
    refine contradiction_of_elim_cards hab_ind hS_card (fun i => ?_) (fun i => ?_)
    · by_cases hi : i = ka
      · subst hi; exact isAlgebraic_of_mem_adjoin_over (fun w hw => Finset.mem_union_left _ hw) hM_S hka
      · exact isAlgebraic_algebraMap (⟨a i, subset_adjoin K _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem a (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)))⟩ : adjoin K (S : Set L'))
    · by_cases hi : i = kb
      · subst hi; exact isAlgebraic_of_mem_adjoin_over (fun w hw => Finset.mem_union_right _ hw) hM_S hkb
      · exact isAlgebraic_algebraMap (⟨b i, subset_adjoin K _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem b (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)))⟩ : adjoin K (S : Set L'))

open Classical in
/-- Generic position of the rational projection `(s₁, s₂) = (∑ a_i g_i, ∑ b_i g_i)` on the
genus-1 curve `E_L` for `2 * n` algebraically independent coefficients `a, b` over `K`. -/
lemma generic_proj_general_position_proved {l : Input} {B : List (ℚ × ℚ)} {e : Bool}
    (hl : one l) (hB_nd : B.Nodup) (hB_mem : ∀ u ∈ B, u ∈ Z l)
    (he0 : e = false → B = []) (he1 : e = true → ∀ u, ¬ bad l u)
    (hn4 : 4 ≤ (poly l).totalDegree + B.length)
    {F₀ : Type} [Field F₀] [Algebra ℚ F₀] [IsFunctionField ℚ F₀] [IsIntegrallyClosedIn ℚ F₀]
    {x₀ x₁ : F₀} (hm₀ : IsPlaneModel (polyQ l) x₀ x₁)
    {E_K : Type} [Field E_K] [Algebra K E_K] [Algebra F₀ E_K] [IsFunctionField K E_K]
    (hExtK : IsConstantExtension ℚ F₀ K E_K) (hgenK : genus K E_K = 1)
    (hmK : IsPlaneModel (polyK l) (algebraMap F₀ E_K x₀) (algebraMap F₀ E_K x₁))
    {S_B : Finset (Place K E_K)} {g : Fin ((poly l).totalDegree + B.length) → F₀}
    (hD_deg :
      let x₀K := algebraMap F₀ E_K x₀
      let x₁K := algebraMap F₀ E_K x₁
      let H_infK : Divisor K E_K :=
        ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)))
      (H_infK + ∑ P ∈ S_B, Finsupp.single P 1).deg = ((poly l).totalDegree : ℤ) + (B.length : ℤ))
    (hD_span :
      let x₀K := algebraMap F₀ E_K x₀
      let x₁K := algebraMap F₀ E_K x₁
      let H_infK : Divisor K E_K :=
        ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)))
      Submodule.span K (Set.range fun i => algebraMap F₀ E_K (g i)) =
        (H_infK + ∑ P ∈ S_B, Finsupp.single P 1).sections)
    (hg_li : LinearIndependent K (fun i => algebraMap F₀ E_K (g i)))
    (hg0 : g ⟨0, by omega⟩ = 1)
    (hSB_fin : ∀ Q ∈ S_B, Q.1 (algebraMap F₀ E_K x₀) ≤ 1 ∧ Q.1 (algebraMap F₀ E_K x₁) ≤ 1)
    {L' : Type} [Field L'] [Algebra K L'] [IsAlgClosed L']
    {E_L : Type} [Field E_L] [Algebra L' E_L] [Algebra E_K E_L] [IsFunctionField L' E_L]
    (hExtL : IsConstantExtension K E_K L' E_L)
    (a b : Fin ((poly l).totalDegree + B.length) → L')
    (hab_ind : AlgebraicIndependent K (Sum.elim a b)) :
    let n := (poly l).totalDegree + B.length
    let jK := algebraMap F₀ E_K
    let jL := algebraMap E_K E_L
    let gL : Fin n → E_L := fun i => jL (jK (g i))
    let s₁ : E_L := ∑ i : Fin n, algebraMap L' E_L (a i) * gL i
    let s₂ : E_L := ∑ i : Fin n, algebraMap L' E_L (b i) * gL i
    let H_infL : Divisor L' E_L :=
      ∑ᶠ P : Place L' E_L, Finsupp.single P (max (0 : ℤ) (max (-P.ord (jL (jK x₀))) (-P.ord (jL (jK x₁)))))
    ∃ liftPlace : Place K E_K → Place L' E_L,
      let D_L : Divisor L' E_L := H_infL + ∑ P ∈ S_B.image liftPlace, Finsupp.single P 1
      genus L' E_L = 1 ∧
      D_L.deg = n ∧
      poles L' s₁ = D_L ∧
      poles L' s₂ = D_L ∧
      (∀ P ∈ D_L.support, ∀ Q ∈ D_L.support, P ≠ Q →
        P.value (s₂ / s₁) ≠ Q.value (s₂ / s₁)) ∧
      (∀ P ∈ D_L.support,
        P.ord (s₂ - algebraMap L' E_L (P.value (s₂ / s₁)) * s₁) = -(D_L P - 1)) ∧
      (∀ P : Place L' E_L, P ∉ D_L.support →
        P.ordForm (diff L' s₁) = 0 ∨ P.ordForm (diff L' s₂) = 0) ∧
      (∀ P₁ P₂ : Place L' E_L, P₁ ≠ P₂ → P₁ ∉ D_L.support → P₂ ∉ D_L.support →
        P₁.value s₁ = P₂.value s₁ → P₁.value s₂ = P₂.value s₂ →
        P₁.ordForm (diff L' s₁) = 0 ∧ P₂.ordForm (diff L' s₁) = 0) ∧
      (∀ P₁ P₂ : Place L' E_L, P₁ ≠ P₂ → P₁ ∉ D_L.support → P₂ ∉ D_L.support →
        P₁.value s₁ = P₂.value s₁ → P₁.value s₂ = P₂.value s₂ →
        (P₁.value (formRatio (diff L' s₂) (diff L' s₁)) ≠ P₂.value (formRatio (diff L' s₂) (diff L' s₁)))) ∧
      (∀ P₁ P₂ P₃ : Place L' E_L,
        P₁ ≠ P₂ → P₁ ≠ P₃ → P₂ ≠ P₃ →
        P₁ ∉ D_L.support → P₂ ∉ D_L.support → P₃ ∉ D_L.support →
        ¬ (P₁.value s₁ = P₂.value s₁ ∧ P₁.value s₂ = P₂.value s₂ ∧
           P₁.value s₁ = P₃.value s₁ ∧ P₁.value s₂ = P₃.value s₂)) ∧
      L'⟮s₁, s₂⟯ = ⊤ := by
  classical
  haveI : CharZero L' := Algebra.charZero_of_charZero K L'
  intro n jK jL gL s₁ s₂ H_infL
  letI : Algebra K E_L := ((algebraMap L' E_L).comp (algebraMap K L')).toAlgebra
  haveI : IsScalarTower K L' E_L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower K E_K E_L := IsScalarTower.of_algebraMap_eq fun c => (hExtL.commutes c).symm
  obtain ⟨liftPlace, hgenL, hlp_inj, hlp_ord, hlp_val, hlp_comap, hcover,
    hDL_apply_lp, hDL_supp, hDL_deg, hgL_li, hgL_span⟩ :=
    base_change_LD hExtL hgenK (by omega : 3 ≤ n) hD_deg hD_span hg_li hSB_fin
  let H_infK : Divisor K E_K :=
    ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord (jK x₀)) (-P.ord (jK x₁))))
  let D_K : Divisor K E_K := H_infK + ∑ P ∈ S_B, Finsupp.single P 1
  let D_L : Divisor L' E_L := H_infL + ∑ P ∈ S_B.image liftPlace, Finsupp.single P 1
  have hgK_mem (i : Fin n) : jK (g i) ∈ D_K.sections := by
    change jK (g i) ∈ (H_infK + ∑ P ∈ S_B, Finsupp.single P 1).sections
    rw [← hD_span]; exact Submodule.subset_span ⟨i, rfl⟩
  have hDK_pos : ∀ Q ∈ D_K.support, 1 ≤ D_K Q := by
    intro Q hQ
    have hne : D_K Q ≠ 0 := Finsupp.mem_support_iff.mp hQ
    have hsum_nn (s : Finset (Place K E_K)) (f : Place K E_K → ℤ) (hf : ∀ R, 0 ≤ f R) :
        0 ≤ (∑ R ∈ s, Finsupp.single R (f R)) Q := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finsupp.add_apply]
        exact add_nonneg (by by_cases h : a = Q <;> simp [h, hf]) ih
    have hH0 : 0 ≤ H_infK Q := by
      let S_inf := (poles K (jK x₀)).support ∪ (poles K (jK x₁)).support
      dsimp only [H_infK]
      rw [finsum_eq_sum_of_support_subset _ (s := S_inf) fun R hR => by
        rw [Function.mem_support] at hR; by_contra hn; apply hR
        have a0 : 0 ≤ R.ord (jK x₀) := by by_contra hlt; exact hn (Finset.mem_union_left _ (by simp [poles_apply, not_le.mp hlt]))
        have a1 : 0 ≤ R.ord (jK x₁) := by by_contra hlt; exact hn (Finset.mem_union_right _ (by simp [poles_apply, not_le.mp hlt]))
        simp [a0, a1]]
      exact hsum_nn S_inf _ fun R => le_max_left 0 _
    have hB0 : 0 ≤ (∑ R ∈ S_B, Finsupp.single R (1 : ℤ)) Q :=
      hsum_nn S_B _ fun _ => by norm_num
    have hsum : D_K Q = H_infK Q + (∑ R ∈ S_B, Finsupp.single R (1 : ℤ)) Q := rfl
    omega
  have hs_mem (y : Fin n → L') : (∑ i : Fin n, algebraMap L' E_L (y i) * gL i) ∈ D_L.sections := by
    refine D_L.sections.sum_mem fun i _ => ?_
    rw [← Algebra.smul_def]
    exact D_L.sections.smul_mem _ (hgL_span ▸ Submodule.subset_span ⟨i, rfl⟩)
  -- Helper: any nontrivial K-linear form ∑ c_i * y_i ≠ 0 when c : Fin n → K nonzero and y alg indep.
  have hlin_nz : ∀ (c : Fin n → K) (y : Fin n → L'), (∃ i, c i ≠ 0) →
      AlgebraicIndependent K y → ∑ i : Fin n, algebraMap K L' (c i) * y i ≠ 0 := by
    intro c y ⟨i₀, hi₀⟩ hy h0
    let p : MvPolynomial (Fin n) K := ∑ i : Fin n, C (c i) * X i
    have hp_ne : p ≠ 0 := fun hz => by
      have hc := congrArg (fun q : MvPolynomial (Fin n) K => q.coeff (Finsupp.single i₀ 1)) hz
      rw [AddMonoidAlgebra.coeff_zero] at hc
      simp only [p, coeff_sum, coeff_C_mul, coeff_X] at hc
      rw [Finset.sum_eq_single i₀ (fun i _ hne => by
        simp [show Finsupp.single i 1 ≠ Finsupp.single i₀ 1 from fun he => by
          have := congrArg (fun f => f i) he
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this; omega]) (fun hn => (hn (Finset.mem_univ _)).elim)] at hc
      simp [hi₀] at hc
    exact hp_ne (hy (by simpa [p, map_sum, map_mul, aeval_C, aeval_X] using h0))
  -- Helper: 2×2 determinant of two linearly independent K-vectors in (a, b) is nonzero!
  have hdet_nz : ∀ (c₁ c₂ : Fin n → K), (∃ i, c₁ i ≠ 0) →
      (∀ α : K, c₂ ≠ fun i => α * c₁ i) →
      (∑ i : Fin n, algebraMap K L' (c₁ i) * a i) * (∑ i : Fin n, algebraMap K L' (c₂ i) * b i) -
      (∑ i : Fin n, algebraMap K L' (c₁ i) * b i) * (∑ i : Fin n, algebraMap K L' (c₂ i) * a i) ≠ 0 := by
    intro c₁ c₂ ⟨i₀, hi₀⟩ hind h0
    have hdet_ne : ∃ i₁ : Fin n, c₁ i₀ * c₂ i₁ - c₁ i₁ * c₂ i₀ ≠ 0 := by
      by_contra! hh; apply hind (c₂ i₀ / c₁ i₀); ext i
      have := sub_eq_zero.mp (hh i); field_simp [hi₀]; linear_combination this
    obtain ⟨i₁, hdet⟩ := hdet_ne
    let p : MvPolynomial (Fin n ⊕ Fin n) K :=
      (∑ i : Fin n, C (c₁ i) * X (Sum.inl i)) * (∑ i : Fin n, C (c₂ i) * X (Sum.inr i)) -
      (∑ i : Fin n, C (c₁ i) * X (Sum.inr i)) * (∑ i : Fin n, C (c₂ i) * X (Sum.inl i))
    have hterm_mul (a₁ a₂ : Fin n → K) (i j : Fin n) :
        C (a₁ i) * X (Sum.inl i) * (C (a₂ j) * X (Sum.inr j)) =
          monomial (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1) (a₁ i * a₂ j) := by
      have h1 : C (a₁ i) * X (Sum.inl i) * (C (a₂ j) * X (Sum.inr j)) =
          C (a₁ i * a₂ j) * (X (Sum.inl i) * X (Sum.inr j)) := by rw [map_mul]; ring
      rw [h1, X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
    have hp_ev : aeval (Sum.elim a b) p = 0 := by
      simpa [p, map_sub, map_mul, map_sum, aeval_C, aeval_X] using h0
    have hp_ne : p ≠ 0 := fun hz => by
      let m : (Fin n ⊕ Fin n) →₀ ℕ := Finsupp.single (Sum.inl i₀) 1 + Finsupp.single (Sum.inr i₁) 1
      have hterm (c d : Fin n → K) :
          ((∑ i : Fin n, C (c i) * X (Sum.inl i)) * (∑ j : Fin n, C (d j) * X (Sum.inr j)) :
            MvPolynomial (Fin n ⊕ Fin n) K).coeff m = c i₀ * d i₁ := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single i₀]
        · rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i₁]
          · rw [hterm_mul c d i₀ i₁, coeff_monomial, ite_eq_left rfl]
          · intro j _ hj
            have hne : Finsupp.single (Sum.inl i₀) 1 + Finsupp.single (Sum.inr j) 1 ≠ m := fun he => by
              have := congrArg (fun f => f (Sum.inr j)) he
              simp [m, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show Sum.inr j ≠ Sum.inr i₁ from fun h => hj (Sum.inr.inj h))] at this
            rw [hterm_mul c d i₀ j, coeff_monomial, ite_eq_right hne]
          · intro hn; exact (hn (Finset.mem_univ _)).elim
        · intro i _ hi
          rw [MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun j _ => ?_
          have hne : Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 ≠ m := fun he => by
            have := congrArg (fun f => f (Sum.inl i)) he
            simp [m, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show Sum.inl i ≠ Sum.inl i₀ from fun h => hi (Sum.inl.inj h))] at this
          rw [hterm_mul c d i j, coeff_monomial, ite_eq_right hne]
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      have hc := congrArg (fun q : MvPolynomial (Fin n ⊕ Fin n) K => q.coeff m) hz
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_sub, hterm c₁ c₂,
        show ((∑ i : Fin n, C (c₁ i) * X (Sum.inr i)) * (∑ i : Fin n, C (c₂ i) * X (Sum.inl i))) =
          (∑ i : Fin n, C (c₂ i) * X (Sum.inl i)) * (∑ i : Fin n, C (c₁ i) * X (Sum.inr i)) from
            mul_comm _ _,
        hterm c₂ c₁] at hc
      exact hdet (by rw [mul_comm (c₁ i₁) (c₂ i₀)]; exact hc)
    exact hp_ne (hab_ind hp_ev)
  -- Leading and subleading coefficient vectors at each Q ∈ D_K.support.
  have hQ_exp : ∀ Q ∈ D_K.support,
      let mQ := D_K Q
      let t := Q.uniformizer
      ∃ (cQ dQ : Fin n → K),
        (∀ i, cQ i = Q.value (jK (g i) * t ^ mQ)) ∧
        (∀ i, dQ i = Q.value ((jK (g i) * t ^ mQ - algebraMap K E_K (cQ i)) / t)) ∧
        (∃ i, cQ i ≠ 0) ∧
        (∀ α : K, dQ ≠ fun i => α * cQ i) := by
    intro Q hQ mQ t
    have hmQ_pos : 1 ≤ mQ := hDK_pos Q hQ
    have ht_ord : Q.ord t = 1 := Q.ord_uniformizer
    have ht_ne : t ≠ 0 := Q.uniformizer_ne_zero
    have hg_reg (i : Fin n) : Q.1 (jK (g i) * t ^ mQ) ≤ 1 := by
      have hgi : jK (g i) ∈ D_K.sections := hgK_mem i
      rw [map_mul, map_zpow₀, Q.valuation_eq_exp_neg_one_of_ord_eq_one ht_ord, exp_neg,
        inv_zpow, ← exp_zsmul, smul_eq_mul, mul_one, ← exp_neg]
      calc Q.1 (jK (g i)) * exp (-mQ) ≤ exp mQ * exp (-mQ) := mul_le_mul' (hgi Q) le_rfl
        _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    let cQ (i : Fin n) : K := Q.value (jK (g i) * t ^ mQ)
    let dQ (i : Fin n) : K := Q.value ((jK (g i) * t ^ mQ - algebraMap K E_K (cQ i)) / t)
    have hsub_reg (i : Fin n) : Q.1 ((jK (g i) * t ^ mQ - algebraMap K E_K (cQ i)) / t) ≤ 1 := by
      have hlt : Q.1 (jK (g i) * t ^ mQ - algebraMap K E_K (cQ i)) < 1 :=
        Q.mem_fibre_value Q.deg_eq_one (hg_reg i)
      rw [map_div₀, Q.valuation_eq_exp_neg_one_of_ord_eq_one ht_ord]
      exact (div_le_one₀ exp_pos).mpr (val_le_exp_neg_one Q hlt)
    obtain ⟨f0, hf0_mem, hf0_ord⟩ := exists_in_sections_ord_eq hgenK (by rw [hD_deg]; omega : 2 ≤ D_K.deg) Q
    obtain ⟨r0, hr0⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hD_span.symm ▸ hf0_mem)
    have hcQ_ne : ∃ i, cQ i ≠ 0 := by
      by_contra! hh
      have hf0_lt : Q.1 (f0 * t ^ mQ) < 1 := by
        rw [← hr0, Finset.sum_mul]
        refine Q.1.map_sum_lt (by norm_num) fun i _ => ?_
        rw [Algebra.smul_def, mul_assoc]
        calc Q.1 (algebraMap K E_K (r0 i) * (jK (g i) * t ^ mQ))
            ≤ 1 * Q.1 (jK (g i) * t ^ mQ) := by rw [map_mul]; exact mul_le_mul' (Q.algebraMap_mem_ring _) le_rfl
          _ < 1 := by simpa using (Q.value_eq_zero_iff Q.deg_eq_one (hg_reg i)).mp (hh i)
      have hf0_ne : f0 ≠ 0 := fun h0 => by
        have : (0 : ℤ) = -mQ := by simpa [h0] using hf0_ord
        omega
      have heq1 : Q.1 (f0 * t ^ mQ) = 1 := by
        rw [Q.valuation_eq_exp_neg_ord (mul_ne_zero hf0_ne (zpow_ne_zero _ ht_ne))]
        change exp (-Q.1.ord (f0 * t ^ mQ)) = 1
        rw [Q.1.ord_mul hf0_ne (zpow_ne_zero _ ht_ne), Q.1.ord_zpow,
          show Q.1.ord f0 = -mQ from hf0_ord, show Q.1.ord t = 1 from ht_ord]; simp
      exact hf0_lt.ne heq1
    have hind : ∀ α : K, dQ ≠ fun i => α * cQ i := by
      intro α hα
      obtain ⟨f1, hf1_mem, hf1_not⟩ := exists_sec_diff hgenK (D := D_K)
        (E₁ := Finsupp.single Q 1) (E₂ := Finsupp.single Q 2)
        (by rw [hD_deg, div_deg_single_one]; omega)
        (by rw [hD_deg, div_deg_single_one]; omega)
        (by rw [div_deg_single_one, div_deg_single_one]; omega)
      have hf1_D : f1 ∈ D_K.sections := fun R => (hf1_mem R).trans (exp_le_exp.mpr (by
        by_cases hRQ : R = Q <;> simp [hRQ]))
      obtain ⟨r1, hr1⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hD_span.symm ▸ hf1_D)
      have hc_sum0 : ∑ i : Fin n, r1 i * cQ i = 0 := by
        have hlt : Q.1 (f1 * t ^ mQ) < 1 := by
          have h := hf1_mem Q; simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h
          rw [map_mul, map_zpow₀, Q.valuation_eq_exp_neg_one_of_ord_eq_one ht_ord, exp_neg,
            inv_zpow, ← exp_zsmul, smul_eq_mul, mul_one, ← exp_neg]
          calc Q.1 f1 * exp (-mQ) ≤ exp (mQ - 1) * exp (-mQ) := mul_le_mul' h le_rfl
            _ = exp (-1) := by rw [← exp_add]; congr 1; ring
            _ < 1 := by rw [← exp_zero, exp_lt_exp]; omega
        have hv0 := Q.value_eq_zero hlt
        rw [← hr1, Finset.sum_mul, map_sum] at hv0
        rw [← hv0]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, mul_assoc, Q.value_mul Q.deg_eq_one (Q.algebraMap_mem_ring _) (hg_reg i),
          Q.value_algebraMap]
      have hd_sum0 : ∑ i : Fin n, r1 i * dQ i = 0 := by
        rw [hα]; simp_rw [show ∀ i, r1 i * (α * cQ i) = α * (r1 i * cQ i) by intro i; ring,
          ← Finset.mul_sum, hc_sum0, mul_zero]
      have hf1_eq : (f1 * t ^ mQ) / t = ∑ i : Fin n, algebraMap K E_K (r1 i) *
          ((jK (g i) * t ^ mQ - algebraMap K E_K (cQ i)) / t) := by
        have hc0 : ∑ i : Fin n, algebraMap K E_K (r1 i) * algebraMap K E_K (cQ i) = 0 := by
          simpa [map_sum, map_mul] using congrArg (algebraMap K E_K) hc_sum0
        rw [← hr1, Finset.sum_mul, show (∑ i, r1 i • jK (g i) * t ^ mQ) =
          ∑ i, algebraMap K E_K (r1 i) * (jK (g i) * t ^ mQ - algebraMap K E_K (cQ i)) by
          simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hc0, sub_zero]
          exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_assoc],
          Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
      have hlt2 : Q.1 ((f1 * t ^ mQ) / t) < 1 := by
        apply (Q.value_eq_zero_iff Q.deg_eq_one (by
          rw [hf1_eq]; exact Q.1.map_sum_le fun i _ => by
            rw [map_mul]; exact (mul_le_mul' (Q.algebraMap_mem_ring _) (hsub_reg i)).trans_eq (mul_one 1))).mp
        rw [hf1_eq, map_sum, ← hd_sum0]
        refine Finset.sum_congr rfl fun i _ => by
          rw [Q.value_mul Q.deg_eq_one (Q.algebraMap_mem_ring _) (hsub_reg i), Q.value_algebraMap]
      apply hf1_not; intro R
      by_cases hRQ : R = Q
      · subst R; simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
        have hle := val_le_exp_neg_one Q hlt2
        have hpow_t : Q.1 t ^ mQ = exp (-mQ) := by
          rw [Q.valuation_eq_exp_neg_one_of_ord_eq_one ht_ord, ← exp_zsmul, smul_eq_mul, mul_neg_one]
        rw [map_div₀, map_mul, map_zpow₀, hpow_t,
          Q.valuation_eq_exp_neg_one_of_ord_eq_one ht_ord] at hle
        have hle' := (div_le_iff₀ exp_pos).mp hle
        rw [← exp_add] at hle'
        calc Q.1 f1 = Q.1 f1 * exp (-mQ) * exp mQ := by rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
          _ ≤ exp (-1 + -1) * exp mQ := mul_le_mul' hle' le_rfl
          _ = exp (mQ - 2) := by rw [← exp_add]; congr 1; ring
      · have h := hf1_mem R; simpa [hRQ] using h
    exact ⟨cQ, dQ, fun _ => rfl, fun _ => rfl, hcQ_ne, hind⟩
  choose cQ dQ hcQ_def hdQ_def hcQ_ne hdQ_ind using fun Q : D_K.support => hQ_exp Q.val Q.property
  -- 1. Poles of s₁ and s₂ equal D_L.
  have hpoles_ord : ∀ (Q : D_K.support),
      (liftPlace Q.val).ord s₁ = -D_L (liftPlace Q.val) ∧
      (liftPlace Q.val).ord s₂ = -D_L (liftPlace Q.val) ∧
      (liftPlace Q.val).value (s₂ / s₁) =
        (∑ i : Fin n, algebraMap K L' (cQ Q i) * b i) /
        (∑ i : Fin n, algebraMap K L' (cQ Q i) * a i) ∧
      (liftPlace Q.val).ord (s₂ - algebraMap L' E_L ((liftPlace Q.val).value (s₂ / s₁)) * s₁) =
        -(D_L (liftPlace Q.val) - 1) := by
    intro Q
    let P := liftPlace Q.val
    let mQ := D_K Q.val
    have hm_eq : D_L P = mQ := hDL_apply_lp Q.val
    let t := Q.val.uniformizer
    have ht_ord : P.ord (jL t) = 1 := (hlp_ord Q.val t).trans Q.val.ord_uniformizer
    have ht_ne : jL t ≠ 0 := fun h0 => by simp [h0] at ht_ord
    have hg_regK (i : Fin n) : Q.val.1 (jK (g i) * t ^ mQ) ≤ 1 := by
      have hgi : jK (g i) ∈ D_K.sections := hD_span ▸ Submodule.subset_span ⟨i, rfl⟩
      rw [map_mul, map_zpow₀, Q.val.valuation_eq_exp_neg_one_of_ord_eq_one Q.val.ord_uniformizer,
        exp_neg, inv_zpow, ← exp_zsmul, smul_eq_mul, mul_one, ← exp_neg]
      calc Q.val.1 (jK (g i)) * exp (-mQ) ≤ exp mQ * exp (-mQ) := mul_le_mul' (hgi Q.val) le_rfl
        _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have hval_lead (y : Fin n → L') :
        let s := ∑ i : Fin n, algebraMap L' E_L (y i) * gL i
        P.1 (s * (jL t) ^ mQ) ≤ 1 ∧
        P.value (s * (jL t) ^ mQ) = ∑ i : Fin n, algebraMap K L' (cQ Q i) * y i := by
      intro s
      have heq : s * (jL t) ^ mQ = ∑ i : Fin n, algebraMap L' E_L (y i) * jL (jK (g i) * t ^ mQ) := by
        simp only [s, gL, Finset.sum_mul, map_mul, map_zpow₀]; refine Finset.sum_congr rfl fun i _ => by ring
      have hreg (i : Fin n) := (hlp_val Q.val _ (hg_regK i))
      refine ⟨(by
        rw [heq]; exact P.1.map_sum_le fun i _ => by
          rw [map_mul]; exact (mul_le_mul' (P.algebraMap_mem_ring _) (hreg i).1).trans_eq (mul_one 1)), ?_⟩
      rw [heq, map_sum]; refine Finset.sum_congr rfl fun i _ => by
        rw [P.value_mul P.deg_eq_one (P.algebraMap_mem_ring _) (hreg i).1, P.value_algebraMap,
          (hreg i).2, hcQ_def Q i, mul_comm]
    have hlead_a_ne : ∑ i : Fin n, algebraMap K L' (cQ Q i) * a i ≠ 0 :=
      hlin_nz (cQ Q) a (hcQ_ne Q) (hab_ind.comp Sum.inl Sum.inl_injective)
    have hlead_b_ne : ∑ i : Fin n, algebraMap K L' (cQ Q i) * b i ≠ 0 :=
      hlin_nz (cQ Q) b (hcQ_ne Q) (hab_ind.comp Sum.inr Sum.inr_injective)
    have hord_of (y : Fin n → L') (hne : ∑ i : Fin n, algebraMap K L' (cQ Q i) * y i ≠ 0) :
        P.ord (∑ i : Fin n, algebraMap L' E_L (y i) * gL i) = -mQ := by
      have ⟨hle, hv⟩ := hval_lead y
      have heq1 : P.1 ((∑ i, algebraMap L' E_L (y i) * gL i) * (jL t) ^ mQ) = 1 :=
        le_antisymm hle (not_lt.mp ((P.value_eq_zero_iff P.deg_eq_one hle).not.mp (hv ▸ hne)))
      have hs_ne : ∑ i, algebraMap L' E_L (y i) * gL i ≠ 0 := fun hz => by simp [hz] at heq1
      have h0 : P.1.ord ((∑ i, algebraMap L' E_L (y i) * gL i) * (jL t) ^ mQ) = 0 := by
        have heq0 : P.1 ((∑ i, algebraMap L' E_L (y i) * gL i) * (jL t) ^ mQ) = exp (-(0 : ℤ)) := by simpa using heq1
        simpa using P.ord_eq_neg_of_valuation_eq_exp heq0
      rw [P.1.ord_mul hs_ne (zpow_ne_zero _ ht_ne), P.1.ord_zpow, show P.1.ord (jL t) = 1 from ht_ord] at h0
      change P.1.ord _ = -mQ; omega
    have ho1 : P.ord s₁ = -mQ := hord_of a hlead_a_ne
    have ho2 : P.ord s₂ = -mQ := hord_of b hlead_b_ne
    have hr_val : P.value (s₂ / s₁) =
        (∑ i : Fin n, algebraMap K L' (cQ Q i) * b i) /
        (∑ i : Fin n, algebraMap K L' (cQ Q i) * a i) := by
      have heq : s₂ / s₁ = (s₂ * (jL t) ^ mQ) / (s₁ * (jL t) ^ mQ) := by
        field_simp [zpow_ne_zero _ ht_ne]
      have h1 := hval_lead a
      have h2 := hval_lead b
      have h1_u : P.1 (s₁ * (jL t) ^ mQ) = 1 :=
        le_antisymm h1.1 (not_lt.mp ((P.value_eq_zero_iff P.deg_eq_one h1.1).not.mp (h1.2 ▸ hlead_a_ne)))
      have hdiv_le : P.1 (s₂ / s₁) ≤ 1 := by
        rw [heq, map_div₀, show P.1 (s₁ * (jL t) ^ mQ) = 1 from h1_u, div_one]; exact h2.1
      have hmul := P.value_mul P.deg_eq_one hdiv_le h1.1
      have hs1_ne : s₁ ≠ 0 := fun hz => by simp [hz] at h1_u
      rw [show (s₂ / s₁) * (s₁ * (jL t) ^ mQ) = s₂ * (jL t) ^ mQ by field_simp [hs1_ne],
        h2.2, h1.2] at hmul
      exact eq_div_of_mul_eq hlead_a_ne hmul.symm
    have hsub_ord : P.ord (s₂ - algebraMap L' E_L (P.value (s₂ / s₁)) * s₁) = -(mQ - 1) := by
      let rP := P.value (s₂ / s₁)
      let la := ∑ i : Fin n, algebraMap K L' (cQ Q i) * a i
      let lb := ∑ i : Fin n, algebraMap K L' (cQ Q i) * b i
      let da := ∑ i : Fin n, algebraMap K L' (dQ Q i) * a i
      let db := ∑ i : Fin n, algebraMap K L' (dQ Q i) * b i
      have hdet_ne : la * db - lb * da ≠ 0 := hdet_nz (cQ Q) (dQ Q) (hcQ_ne Q) (hdQ_ind Q)
      have hsub_regK (i : Fin n) : Q.val.1 ((jK (g i) * t ^ mQ - algebraMap K E_K (cQ Q i)) / t) ≤ 1 := by
        have hlt : Q.val.1 (jK (g i) * t ^ mQ - algebraMap K E_K (cQ Q i)) < 1 := by
          rw [hcQ_def Q i]; exact Q.val.mem_fibre_value Q.val.deg_eq_one (hg_regK i)
        rw [map_div₀, Q.val.valuation_eq_exp_neg_one_of_ord_eq_one Q.val.ord_uniformizer]
        exact (div_le_one₀ exp_pos).mpr (val_le_exp_neg_one Q.val hlt)
      have hsub_eq : (s₂ - algebraMap L' E_L rP * s₁) * (jL t) ^ (mQ - 1) =
          ∑ i : Fin n, algebraMap L' E_L (b i - rP * a i) *
            jL ((jK (g i) * t ^ mQ - algebraMap K E_K (cQ Q i)) / t) := by
        have hc_zero : ∑ i : Fin n, algebraMap L' E_L (b i - rP * a i) *
            algebraMap L' E_L (algebraMap K L' (cQ Q i)) = 0 := by
          simp_rw [← map_mul, ← map_sum]
          have h1 : ∑ i, (b i - rP * a i) * algebraMap K L' (cQ Q i) = lb - rP * la := by
            calc ∑ i, (b i - rP * a i) * algebraMap K L' (cQ Q i)
                = ∑ i, algebraMap K L' (cQ Q i) * b i - ∑ i, rP * (algebraMap K L' (cQ Q i) * a i) := by
                    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
              _ = lb - rP * la := by rw [← Finset.mul_sum]
          have h0L : ∑ i, (b i - rP * a i) * algebraMap K L' (cQ Q i) = 0 := by
            rw [h1, show rP = lb / la from hr_val, div_mul_cancel₀ _ hlead_a_ne, sub_self]
          exact (congrArg (algebraMap L' E_L) h0L).trans (map_zero _)
        have hpow : (jL t) ^ mQ / jL t = (jL t) ^ (mQ - 1) := by
          rw [div_eq_mul_inv, ← zpow_neg_one (jL t), ← zpow_add₀ ht_ne, sub_eq_add_neg]
        calc (s₂ - algebraMap L' E_L rP * s₁) * (jL t) ^ (mQ - 1)
            = (∑ i, algebraMap L' E_L (b i - rP * a i) * (gL i * (jL t) ^ mQ)) / jL t := by
                rw [← hpow, ← mul_div_assoc]; congr 1
                simp only [s₁, s₂, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul,
                  map_sub, map_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i, algebraMap L' E_L (b i - rP * a i) *
                (gL i * (jL t) ^ mQ - algebraMap L' E_L (algebraMap K L' (cQ Q i)))) / jL t := by
                congr 1; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hc_zero, sub_zero]
          _ = _ := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
                have hcw : algebraMap L' E_L (algebraMap K L' (cQ Q i)) = jL (algebraMap K E_K (cQ Q i)) := by
                  rw [← IsScalarTower.algebraMap_apply K L' E_L, IsScalarTower.algebraMap_apply K E_K E_L]
                rw [hcw, show gL i = jL (jK (g i)) from rfl, ← map_zpow₀, ← map_mul, ← map_sub,
                  mul_div_assoc, ← map_div₀]
      have hreg_i (i : Fin n) := hlp_val Q.val _ (hsub_regK i)
      have hle : P.1 ((s₂ - algebraMap L' E_L rP * s₁) * (jL t) ^ (mQ - 1)) ≤ 1 := by
        rw [hsub_eq]; exact P.1.map_sum_le fun i _ => by
          rw [map_mul]; exact (mul_le_mul' (P.algebraMap_mem_ring _) (hreg_i i).1).trans_eq (mul_one 1)
      have hval : P.value ((s₂ - algebraMap L' E_L rP * s₁) * (jL t) ^ (mQ - 1)) =
          (la * db - lb * da) / la := by
        rw [hsub_eq, map_sum]
        have hsum : ∑ i : Fin n, P.value (algebraMap L' E_L (b i - rP * a i) *
            jL ((jK (g i) * t ^ mQ - algebraMap K E_K (cQ Q i)) / t)) =
            ∑ i : Fin n, (b i - rP * a i) * algebraMap K L' (dQ Q i) :=
          Finset.sum_congr rfl fun i _ => by
            rw [P.value_mul P.deg_eq_one (P.algebraMap_mem_ring _) (hreg_i i).1, P.value_algebraMap,
              (hreg_i i).2, hdQ_def Q i]
        rw [hsum]
        have : ∑ i : Fin n, (b i - rP * a i) * algebraMap K L' (dQ Q i) = db - rP * da := by
          calc ∑ i, (b i - rP * a i) * algebraMap K L' (dQ Q i)
              = ∑ i, algebraMap K L' (dQ Q i) * b i - ∑ i, rP * (algebraMap K L' (dQ Q i) * a i) := by
                  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
            _ = db - rP * da := by rw [← Finset.mul_sum]
        have hla_ne : la ≠ 0 := hlead_a_ne
        rw [this, show rP = lb / la from hr_val, div_mul_eq_mul_div,
          eq_div_iff hla_ne, sub_mul, div_mul_cancel₀ _ hla_ne]; ring
      have hnz : P.value ((s₂ - algebraMap L' E_L rP * s₁) * (jL t) ^ (mQ - 1)) ≠ 0 := by
        rw [hval]; exact div_ne_zero hdet_ne hlead_a_ne
      have heq1 : P.1 ((s₂ - algebraMap L' E_L rP * s₁) * (jL t) ^ (mQ - 1)) = 1 :=
        le_antisymm hle (not_lt.mp ((P.value_eq_zero_iff P.deg_eq_one hle).not.mp hnz))
      have hd_ne : s₂ - algebraMap L' E_L rP * s₁ ≠ 0 := fun hz => by simp [hz] at heq1
      have h0 : P.1.ord ((s₂ - algebraMap L' E_L rP * s₁) * (jL t) ^ (mQ - 1)) = 0 := by
        have heq0 : P.1 ((s₂ - algebraMap L' E_L rP * s₁) * (jL t) ^ (mQ - 1)) = exp (-(0 : ℤ)) := by simpa using heq1
        simpa using P.ord_eq_neg_of_valuation_eq_exp heq0
      rw [P.1.ord_mul hd_ne (zpow_ne_zero _ ht_ne), P.1.ord_zpow, show P.1.ord (jL t) = 1 from ht_ord] at h0
      simp only [smul_eq_mul, mul_one] at h0
      exact eq_neg_of_add_eq_zero_left h0
    rw [hm_eq]; exact ⟨ho1, ho2, hr_val, hsub_ord⟩
  have hp1 : poles L' s₁ = D_L := by
    ext P
    by_cases hP : P ∈ D_L.support
    · obtain ⟨Q, hQ, rfl⟩ := (hDL_supp P).mp hP
      have hpos : 0 < D_L (liftPlace Q) := by rw [hDL_apply_lp]; exact hDK_pos Q hQ
      simp [poles_apply, (hpoles_ord ⟨Q, hQ⟩).1]; omega
    · have h0 : D_L P = 0 := Finsupp.notMem_support_iff.mp hP
      have hge : 0 ≤ P.ord s₁ := P.valuation_le_one_iff.mp (by simpa [h0] using hs_mem a P)
      simp [poles_apply, h0, hge]
  have hp2 : poles L' s₂ = D_L := by
    ext P
    by_cases hP : P ∈ D_L.support
    · obtain ⟨Q, hQ, rfl⟩ := (hDL_supp P).mp hP
      have hpos : 0 < D_L (liftPlace Q) := by rw [hDL_apply_lp]; exact hDK_pos Q hQ
      simp [poles_apply, (hpoles_ord ⟨Q, hQ⟩).2.1]; omega
    · have h0 : D_L P = 0 := Finsupp.notMem_support_iff.mp hP
      have hge : 0 ≤ P.ord s₂ := P.valuation_le_one_iff.mp (by simpa [h0] using hs_mem b P)
      simp [poles_apply, h0, hge]
  -- 2. Distinct leading ratios at D_L.support.
  have hdist_ratios : ∀ P ∈ D_L.support, ∀ Q ∈ D_L.support, P ≠ Q →
      P.value (s₂ / s₁) ≠ Q.value (s₂ / s₁) := by
    intro P hP Q hQ hPQ heq
    obtain ⟨QP, hQP, rfl⟩ := (hDL_supp P).mp hP
    obtain ⟨QQ, hQQ, rfl⟩ := (hDL_supp Q).mp hQ
    have hneQ : QP ≠ QQ := fun h => hPQ (congrArg liftPlace h)
    rw [(hpoles_ord ⟨QP, hQP⟩).2.2.1, (hpoles_ord ⟨QQ, hQQ⟩).2.2.1] at heq
    have hnaP := hlin_nz (cQ ⟨QP, hQP⟩) a (hcQ_ne ⟨QP, hQP⟩) (hab_ind.comp Sum.inl Sum.inl_injective)
    have hnaQ := hlin_nz (cQ ⟨QQ, hQQ⟩) a (hcQ_ne ⟨QQ, hQQ⟩) (hab_ind.comp Sum.inl Sum.inl_injective)
    have hcross : (∑ i, algebraMap K L' (cQ ⟨QP, hQP⟩ i) * a i) * (∑ i, algebraMap K L' (cQ ⟨QQ, hQQ⟩ i) * b i) -
        (∑ i, algebraMap K L' (cQ ⟨QP, hQP⟩ i) * b i) * (∑ i, algebraMap K L' (cQ ⟨QQ, hQQ⟩ i) * a i) = 0 := by
      have := (div_eq_div_iff hnaP hnaQ).mp heq; linear_combination -this
    have hind : ∀ α : K, cQ ⟨QQ, hQQ⟩ ≠ fun i => α * cQ ⟨QP, hQP⟩ i := by
      intro α hα
      obtain ⟨f, hf1, hf2⟩ := exists_sec_diff hgenK (D := D_K)
        (E₁ := Finsupp.single QP 1) (E₂ := Finsupp.single QP 1 + Finsupp.single QQ 1)
        (by rw [hD_deg, div_deg_single_one]; omega)
        (by rw [hD_deg, map_add, div_deg_single_one, div_deg_single_one]; omega)
        (by rw [map_add, div_deg_single_one, div_deg_single_one]; omega)
      have hfD : f ∈ D_K.sections := fun R => (hf1 R).trans (exp_le_exp.mpr (by
        by_cases hR : R = QP <;> simp [hR]))
      obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hD_span.symm ▸ hfD)
      have hsumP : ∑ i, r i * cQ ⟨QP, hQP⟩ i = 0 := by
        have htP := QP.valuation_eq_exp_neg_one_of_ord_eq_one QP.ord_uniformizer
        have hlt : QP.1 (f * QP.uniformizer ^ D_K QP) < 1 := by
          have h := hf1 QP; simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h
          rw [map_mul, map_zpow₀, htP, exp_neg, inv_zpow, ← exp_zsmul, smul_eq_mul, mul_one, ← exp_neg]
          calc QP.1 f * exp (-D_K QP) ≤ exp (D_K QP - 1) * exp (-D_K QP) := mul_le_mul' h le_rfl
            _ = exp (-1) := by rw [← exp_add]; congr 1; ring
            _ < 1 := by rw [← exp_zero, exp_lt_exp]; omega
        have hv0 := QP.value_eq_zero hlt
        rw [← hr, Finset.sum_mul, map_sum] at hv0; rw [← hv0]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hreg : QP.1 (jK (g i) * QP.uniformizer ^ D_K QP) ≤ 1 := by
          rw [map_mul, map_zpow₀, htP, exp_neg, inv_zpow, ← exp_zsmul, smul_eq_mul, mul_one, ← exp_neg]
          calc QP.1 (jK (g i)) * exp (-D_K QP) ≤ exp (D_K QP) * exp (-D_K QP) :=
                mul_le_mul' (hgK_mem i QP) le_rfl
            _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
        rw [Algebra.smul_def, mul_assoc, QP.value_mul QP.deg_eq_one (QP.algebraMap_mem_ring _) hreg,
          QP.value_algebraMap, hcQ_def]
      have hsumQ : ∑ i, r i * cQ ⟨QQ, hQQ⟩ i = 0 := by
        rw [hα]; simp_rw [show ∀ i, r i * (α * cQ ⟨QP, hQP⟩ i) = α * (r i * cQ ⟨QP, hQP⟩ i) by intro i; ring,
          ← Finset.mul_sum, hsumP, mul_zero]
      have htQ := QQ.valuation_eq_exp_neg_one_of_ord_eq_one QQ.ord_uniformizer
      have hltQ : QQ.1 (f * QQ.uniformizer ^ D_K QQ) < 1 := by
        apply (QQ.value_eq_zero_iff QQ.deg_eq_one (by
          rw [map_mul, map_zpow₀, htQ, exp_neg, inv_zpow, ← exp_zsmul, smul_eq_mul, mul_one, ← exp_neg]
          calc QQ.1 f * exp (-D_K QQ) ≤ exp (D_K QQ) * exp (-D_K QQ) := mul_le_mul' (hfD QQ) le_rfl
            _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero])).mp
        rw [← hr, Finset.sum_mul, map_sum, ← hsumQ]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hreg : QQ.1 (jK (g i) * QQ.uniformizer ^ D_K QQ) ≤ 1 := by
          rw [map_mul, map_zpow₀, htQ, exp_neg, inv_zpow, ← exp_zsmul, smul_eq_mul, mul_one, ← exp_neg]
          calc QQ.1 (jK (g i)) * exp (-D_K QQ) ≤ exp (D_K QQ) * exp (-D_K QQ) :=
                mul_le_mul' (hgK_mem i QQ) le_rfl
            _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
        rw [Algebra.smul_def, mul_assoc, QQ.value_mul QQ.deg_eq_one (QQ.algebraMap_mem_ring _) hreg,
          QQ.value_algebraMap, hcQ_def]
      apply hf2; intro R
      by_cases hRQ : R = QQ
      · subst R; simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne hneQ.symm, zero_add]
        have hle := val_le_exp_neg_one QQ hltQ
        rw [map_mul, map_zpow₀, htQ, exp_neg, inv_zpow, ← exp_zsmul, smul_eq_mul, mul_one, ← exp_neg] at hle
        calc QQ.1 f = QQ.1 f * exp (-D_K QQ) * exp (D_K QQ) := by
              rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
          _ ≤ exp (-1) * exp (D_K QQ) := mul_le_mul' hle le_rfl
          _ = exp (D_K QQ - 1) := by rw [← exp_add]; congr 1; ring
      · have h := hf1 R; simpa [hRQ] using h
    exact hdet_nz (cQ ⟨QP, hQP⟩) (cQ ⟨QQ, hQQ⟩) (hcQ_ne ⟨QP, hQP⟩) hind hcross
  -- 3. Differential coordinate representation using diff K (jK x₀).
  let t₀ : E_K := jK x₀
  have hdt₀_ne : diff K t₀ ≠ 0 := hmK.transcendental.diff_ne_zero
  choose dg hdg using fun i : Fin n => exists_smul_eq_of_ne_zero hdt₀_ne (diff K (jK (g i)))
  have hdiff_s (y : Fin n → L') :
      diff L' (∑ i : Fin n, algebraMap L' E_L (y i) * gL i) =
        (∑ i : Fin n, algebraMap L' E_L (y i) * jL (dg i)) • diff L' (jL t₀) := by
    rw [show diff L' (∑ i, algebraMap L' E_L (y i) * gL i) =
      ∑ i, diff L' (algebraMap L' E_L (y i) * gL i) from map_sum _ _ _, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd_map : diff L' (jL (jK (g i))) = jL (dg i) • diff L' (jL t₀) := by
      have h := congrArg (KaehlerDifferential.map K L' E_K E_L) (hdg i)
      rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D] at h
      rw [show diff L' (jL (jK (g i))) = dg i • diff L' (jL t₀) from h.symm]
      exact (IsScalarTower.algebraMap_smul E_L (dg i) (diff L' (jL t₀))).symm
    rw [show diff L' (algebraMap L' E_L (y i) * gL i) =
      algebraMap L' E_L (y i) • diff L' (gL i) by
      change KaehlerDifferential.D L' E_L _ = _
      rw [Derivation.leibniz, show KaehlerDifferential.D L' E_L (algebraMap L' E_L (y i)) = 0 from
        Derivation.map_algebraMap _ _, smul_zero, add_zero]]
    rw [show gL i = jL (jK (g i)) from rfl, hd_map, mul_smul]
  -- 4. Helper for K-points (P = liftPlace Q with Q ∉ D_K.support).
  have h_lp_unram : ∀ Q : Place K E_K, Q ∉ D_K.support →
      (liftPlace Q).ordForm (diff L' s₁) = 0 ∧ (liftPlace Q).ordForm (diff L' s₂) = 0 := by
    intro Q hQ
    let P := liftPlace Q
    let u := Q.uniformizer
    have hu_ord : Q.ord u = 1 := Q.ord_uniformizer
    have hdu_ne : diff K u ≠ 0 := Q.diff_ne_zero_of_ord_eq_one hu_ord
    choose dgQ hdgQ using fun i : Fin n => exists_smul_eq_of_ne_zero hdu_ne (diff K (jK (g i)))
    have hdgQ_reg (i : Fin n) : Q.1 (dgQ i) ≤ 1 := by
      have hgi : Q.1 (jK (g i)) ≤ 1 := by
        have h0 := Finsupp.notMem_support_iff.mp hQ
        simpa [h0] using hgK_mem i Q
      have hnn := Q.ordForm_diff_nonneg hgi
      by_cases hz : dgQ i = 0
      · simp [hz]
      · rw [← hdgQ i, Q.ordForm_smul hz hdu_ne, Q.ordForm_diff_of_ord_eq_one hu_ord, add_zero] at hnn
        exact Q.valuation_le_one_iff.mpr hnn
    have hdgQ_ne : ∃ i : Fin n, Q.value (dgQ i) ≠ 0 := by
      obtain ⟨f, hf1, hf2⟩ := exists_sec_diff hgenK (D := D_K)
        (E₁ := Finsupp.single Q 1) (E₂ := Finsupp.single Q 2)
        (by rw [hD_deg, div_deg_single_one]; omega)
        (by rw [hD_deg, div_deg_single_one]; omega)
        (by rw [div_deg_single_one, div_deg_single_one]; omega)
      have hD0 : D_K Q = 0 := Finsupp.notMem_support_iff.mp hQ
      have hfD : f ∈ D_K.sections := fun R => (hf1 R).trans (exp_le_exp.mpr (by
        by_cases hR : R = Q <;> simp [hR]))
      obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hD_span.symm ▸ hfD)
      by_contra! hh
      have hord1 : Q.ord f = 1 := by
        have hlt1 : 1 ≤ Q.ord f := by
          have h := hf1 Q; simp [hD0] at h
          have hf_ne : f ≠ 0 := fun h0 => hf2 (h0 ▸ (D_K - Finsupp.single Q 2).sections.zero_mem)
          rw [← WithZero.exp_log ((map_ne_zero Q.1).mpr hf_ne), exp_le_exp] at h
          change -(Q.1 f).log ≥ 1; omega
        have hlt2 : ¬ (2 ≤ Q.ord f) := fun h2' => hf2 fun R => by
          by_cases hRQ : R = Q
          · subst R; simp [hD0]
            have hf_ne : f ≠ 0 := fun h0 => by simp [h0] at h2'
            rw [← WithZero.exp_log ((map_ne_zero Q.1).mpr hf_ne), exp_le_exp]
            change -(Q.1 f).log ≥ 2 at h2'; omega
          · have h := hf1 R; simpa [hRQ] using h
        omega
      have hord_df : Q.ordForm (diff K f) = 0 := Q.ordForm_diff_of_ord_eq_one hord1
      have hsum_eq : diff K f = (∑ i : Fin n, algebraMap K E_K (r i) * dgQ i) • diff K u := by
        rw [← hr, show diff K (∑ i, r i • jK (g i)) = ∑ i, diff K (r i • jK (g i)) from map_sum _ _ _,
          Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, show diff K (algebraMap K E_K (r i) * jK (g i)) =
          algebraMap K E_K (r i) • diff K (jK (g i)) by
          change KaehlerDifferential.D K E_K _ = _
          rw [Derivation.leibniz, show KaehlerDifferential.D K E_K (algebraMap K E_K (r i)) = 0 from
            Derivation.map_algebraMap _ _, smul_zero, add_zero],
          ← hdgQ i, mul_smul]
      have hlt_val : Q.1 (∑ i : Fin n, algebraMap K E_K (r i) * dgQ i) < 1 :=
        Q.1.map_sum_lt (by norm_num) fun i _ => by
          rw [map_mul]
          calc Q.1 (algebraMap K E_K (r i)) * Q.1 (dgQ i)
              ≤ 1 * Q.1 (dgQ i) := mul_le_mul' (Q.algebraMap_mem_ring _) le_rfl
            _ < 1 := by simpa using (Q.value_eq_zero_iff Q.deg_eq_one (hdgQ_reg i)).mp (hh i)
      by_cases hz : ∑ i : Fin n, algebraMap K E_K (r i) * dgQ i = 0
      · exact (Q.transcendental_of_ord_ne_zero (by rw [hord1]; exact one_ne_zero)).diff_ne_zero (by rw [hsum_eq, hz, zero_smul])
      · rw [hsum_eq, Q.ordForm_smul hz hdu_ne, Q.ordForm_diff_of_ord_eq_one hu_ord, add_zero] at hord_df
        have := (Q.valuation_lt_one_iff hz).mp hlt_val; omega
    have hcheck (y : Fin n → L') (hy : AlgebraicIndependent K y) :
        P.ordForm (diff L' (∑ i : Fin n, algebraMap L' E_L (y i) * gL i)) = 0 := by
      have hdu_L : P.ord (jL u) = 1 := (hlp_ord Q u).trans hu_ord
      have hdiff_y : diff L' (∑ i, algebraMap L' E_L (y i) * gL i) =
          (∑ i, algebraMap L' E_L (y i) * jL (dgQ i)) • diff L' (jL u) := by
        rw [show diff L' (∑ i, algebraMap L' E_L (y i) * gL i) =
          ∑ i, diff L' (algebraMap L' E_L (y i) * gL i) from map_sum _ _ _, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hd_map : diff L' (jL (jK (g i))) = jL (dgQ i) • diff L' (jL u) := by
          have h := congrArg (KaehlerDifferential.map K L' E_K E_L) (hdgQ i)
          rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D] at h
          rw [show diff L' (jL (jK (g i))) = dgQ i • diff L' (jL u) from h.symm]
          exact (IsScalarTower.algebraMap_smul E_L (dgQ i) (diff L' (jL u))).symm
        rw [show diff L' (algebraMap L' E_L (y i) * gL i) = algebraMap L' E_L (y i) • diff L' (gL i) by
          change KaehlerDifferential.D L' E_L _ = _
          rw [Derivation.leibniz, show KaehlerDifferential.D L' E_L (algebraMap L' E_L (y i)) = 0 from
            Derivation.map_algebraMap _ _, smul_zero, add_zero]]
        rw [show gL i = jL (jK (g i)) from rfl, hd_map, mul_smul]
      have hle : P.1 (∑ i, algebraMap L' E_L (y i) * jL (dgQ i)) ≤ 1 :=
        P.1.map_sum_le fun i _ => by
          rw [map_mul]; exact (mul_le_mul' (P.algebraMap_mem_ring _) (hlp_val Q _ (hdgQ_reg i)).1).trans_eq (mul_one 1)
      have hv : P.value (∑ i, algebraMap L' E_L (y i) * jL (dgQ i)) =
          ∑ i, algebraMap K L' (Q.value (dgQ i)) * y i := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by
          rw [P.value_mul P.deg_eq_one (P.algebraMap_mem_ring _) (hlp_val Q _ (hdgQ_reg i)).1,
            P.value_algebraMap, (hlp_val Q _ (hdgQ_reg i)).2, mul_comm]
      have hnz := hlin_nz (fun i => Q.value (dgQ i)) y hdgQ_ne hy
      have heq1 : P.1 (∑ i, algebraMap L' E_L (y i) * jL (dgQ i)) = 1 :=
        le_antisymm hle (not_lt.mp ((P.value_eq_zero_iff P.deg_eq_one hle).not.mp (hv ▸ hnz)))
      have hne0 : ∑ i, algebraMap L' E_L (y i) * jL (dgQ i) ≠ 0 := fun hz => by simp [hz] at heq1
      rw [hdiff_y, P.ordForm_smul hne0 (P.diff_ne_zero_of_ord_eq_one hdu_L),
        P.ordForm_diff_of_ord_eq_one hdu_L, add_zero]
      have heq0 : P.1 (∑ i, algebraMap L' E_L (y i) * jL (dgQ i)) = exp (-(0 : ℤ)) := by simpa using heq1
      simpa using P.ord_eq_neg_of_valuation_eq_exp heq0
    exact ⟨hcheck a (hab_ind.comp Sum.inl Sum.inl_injective),
      hcheck b (hab_ind.comp Sum.inr Sum.inr_injective)⟩
  -- 5. Helper for generic L'-points (P.ring.comap jL = ⊤).
  let mkEvP (P : Place L' E_L) (htop : P.ring.comap jL = ⊤) : E_K →ₐ[K] L' := {
    toFun := fun z => P.value (jL z)
    map_one' := by simp
    map_mul' := fun u v => by
      rw [map_mul]; exact P.value_mul P.deg_eq_one
        (by change u ∈ P.ring.comap jL; rw [htop]; trivial)
        (by change v ∈ P.ring.comap jL; rw [htop]; trivial)
    map_zero' := by simp
    map_add' := fun u v => by rw [map_add]; exact map_add _ _ _
    commutes' := fun c => by rw [hExtL.commutes, P.value_algebraMap]
  }
  have htop_not_DL : ∀ P : Place L' E_L, P.ring.comap jL = ⊤ → P ∉ D_L.support := fun P htop hP => by
    obtain ⟨Q, _, rfl⟩ := (hDL_supp P).mp hP
    exact Q.ring_ne_top ((hlp_comap Q).symm.trans htop)
  have htop_val_s (P : Place L' E_L) (htop : P.ring.comap jL = ⊤) (y : Fin n → L') :
      P.value (∑ i : Fin n, algebraMap L' E_L (y i) * gL i) =
        ∑ i : Fin n, mkEvP P htop (jK (g i)) * y i := by
    have hreg (i : Fin n) : P.1 (gL i) ≤ 1 := by
      change jK (g i) ∈ P.ring.comap jL; rw [htop]; trivial
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by
      rw [P.value_mul P.deg_eq_one (P.algebraMap_mem_ring _) (hreg i), P.value_algebraMap, mul_comm]; rfl
  have htr_of_poles (s : E_L) (hp : poles L' s = D_L) : Transcendental L' s := fun ha => by
    obtain ⟨P, hP⟩ : D_L.support.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have hdeg0 : D_L.deg = 0 := by rw [Finsupp.support_eq_empty.mp he, map_zero]
      have hpos : (4 : ℤ) ≤ D_L.deg := by rw [hDL_deg]; exact_mod_cast hn4
      omega
    have := P.ord_eq_zero_of_isAlgebraic ha
    have hpo := congrArg (fun D : Divisor L' E_L => D P) hp
    simp [poles_apply, this] at hpo; exact Finsupp.mem_support_iff.mp hP hpo.symm
  have hs1_tr : Transcendental L' s₁ := htr_of_poles s₁ hp1
  have hs2_tr : Transcendental L' s₂ := htr_of_poles s₂ hp2
  have htop_ord_s (P : Place L' E_L) (htop : P.ring.comap jL = ⊤) (y : Fin n → L')
      (hs_tr : Transcendental L' (∑ i : Fin n, algebraMap L' E_L (y i) * gL i)) :
      let s := ∑ i : Fin n, algebraMap L' E_L (y i) * gL i
      let dv := ∑ i : Fin n, mkEvP P htop (dg i) * y i
      (P.ordForm (diff L' s) = 0 ↔ dv ≠ 0) ∧
      (dv = 0 → P.ordForm (diff L' s) ≠ 0) := by
    intro s dv
    have hdt0_ord : P.ordForm (diff L' (jL t₀)) = 0 :=
      ordForm_diff_x0_eq_zero_of_comap_top hl hExtL hmK htop
    have hdt0_ne : diff L' (jL t₀) ≠ 0 := (hExtL.transcendental hmK.transcendental).diff_ne_zero
    have hreg (i : Fin n) : P.1 (jL (dg i)) ≤ 1 := by
      change dg i ∈ P.ring.comap jL; rw [htop]; trivial
    have hsum_le : P.1 (∑ i : Fin n, algebraMap L' E_L (y i) * jL (dg i)) ≤ 1 :=
      P.1.map_sum_le fun i _ => by
        rw [map_mul]; exact (mul_le_mul' (P.algebraMap_mem_ring _) (hreg i)).trans_eq (mul_one 1)
    have hsum_val : P.value (∑ i : Fin n, algebraMap L' E_L (y i) * jL (dg i)) = dv := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by
        rw [P.value_mul P.deg_eq_one (P.algebraMap_mem_ring _) (hreg i), P.value_algebraMap, mul_comm]; rfl
    have hz : ∑ i : Fin n, algebraMap L' E_L (y i) * jL (dg i) ≠ 0 := fun h0 =>
      hs_tr.diff_ne_zero (by rw [hdiff_s y, h0, zero_smul])
    have hiff : P.ordForm (diff L' s) = 0 ↔ dv ≠ 0 := by
      rw [show s = ∑ i, algebraMap L' E_L (y i) * gL i from rfl, hdiff_s y,
        P.ordForm_smul hz hdt0_ne, hdt0_ord, add_zero, ← hsum_val]
      constructor
      · intro h0; exact P.value_ne_zero P.deg_eq_one
          (by rw [P.valuation_eq_exp_neg_ord hz, h0, neg_zero, exp_zero])
      · intro hne
        have heq1 : P.1 (∑ i, algebraMap L' E_L (y i) * jL (dg i)) = 1 :=
          le_antisymm hsum_le (not_lt.mp ((P.value_eq_zero_iff P.deg_eq_one hsum_le).not.mp hne))
        have heq0 : P.1 (∑ i, algebraMap L' E_L (y i) * jL (dg i)) = exp (-(0 : ℤ)) := by simpa using heq1
        simpa using P.ord_eq_neg_of_valuation_eq_exp heq0
    exact ⟨hiff, fun h0 => by intro h; exact (hiff.mp h) h0⟩
  -- Helper: evaluation and derivative at P ∈ D_Lᶜ with comap jL = ⊤ cuts out (D_L - E).sections.
  have hmem_D2_iff (P : Place L' E_L) (htop : P.ring.comap jL = ⊤) (f : E_L) (hf : f ∈ D_L.sections)
      (df : E_L) (hdf : diff L' f = df • diff L' (jL t₀)) :
      f ∈ (D_L - Finsupp.single P 2).sections ↔ P.value f = 0 ∧ P.value df = 0 := by
    have hD0 : D_L P = 0 := Finsupp.notMem_support_iff.mp (htop_not_DL P htop)
    have hdt0_ord : P.ordForm (diff L' (jL t₀)) = 0 :=
      ordForm_diff_x0_eq_zero_of_comap_top hl hExtL hmK htop
    have hdt0_ne : diff L' (jL t₀) ≠ 0 := (hExtL.transcendental hmK.transcendental).diff_ne_zero
    have hf_reg : P.1 f ≤ 1 := by simpa [hD0] using hf P
    have hdf_reg : P.1 df ≤ 1 := by
      have hnn := P.ordForm_diff_nonneg hf_reg
      by_cases hz : df = 0
      · simp [hz]
      · rw [hdf, P.ordForm_smul hz hdt0_ne, hdt0_ord, add_zero] at hnn
        exact P.valuation_le_one_iff.mpr hnn
    constructor
    · intro hf2
      have h2 := hf2 P; simp [hD0] at h2
      have hf_lt : P.1 f < 1 := h2.trans_lt (by rw [← exp_zero, exp_lt_exp]; omega)
      refine ⟨P.value_eq_zero hf_lt, ?_⟩
      by_cases hf0 : f = 0
      · have h0 : df = 0 := (smul_eq_zero.mp (by rw [← hdf, hf0, show diff L' (0 : E_L) = 0 from map_zero _])).resolve_right hdt0_ne
        simp [h0]
      · have hord_ge : 2 ≤ P.ord f := by
          rw [← WithZero.exp_log ((map_ne_zero P.1).mpr hf0), exp_le_exp] at h2
          change -(P.1 f).log ≥ 2; omega
        have hord_df : P.ordForm (diff L' f) = P.ord f - 1 :=
          P.ordForm_diff_of_ord_ne_zero (by omega)
        by_cases hdz : df = 0
        · simp [hdz]
        · rw [hdf, P.ordForm_smul hdz hdt0_ne, hdt0_ord, add_zero] at hord_df
          exact (P.value_eq_zero_iff P.deg_eq_one hdf_reg).mpr
            (P.valuation_lt_one_of_ord_pos (by omega))
    · rintro ⟨hv0, hdv0⟩ R
      by_cases hRP : R = P
      · subst R; simp [hD0]
        by_cases hf0 : f = 0
        · simp [hf0]
        · have hord_pos : 1 ≤ P.ord f :=
            (P.valuation_lt_one_iff hf0).mp ((P.value_eq_zero_iff P.deg_eq_one hf_reg).mp hv0)
          have hord_df : P.ordForm (diff L' f) = P.ord f - 1 :=
            P.ordForm_diff_of_ord_ne_zero (by omega)
          have hge2 : 2 ≤ P.ord f := by
            by_cases hdz : df = 0
            · exfalso
              have hdiff0 : diff L' f = 0 := by rw [hdf, hdz, zero_smul]
              exact (P.transcendental_of_ord_ne_zero (by omega)).diff_ne_zero hdiff0
            · have hd_lt := (P.value_eq_zero_iff P.deg_eq_one hdf_reg).mp hdv0
              have hd_pos := (P.valuation_lt_one_iff hdz).mp hd_lt
              rw [hdf, P.ordForm_smul hdz hdt0_ne, hdt0_ord, add_zero] at hord_df; omega
          rw [P.valuation_eq_exp_neg_ord hf0, exp_le_exp]; omega
      · have h := hf R; simpa [hRP] using h
  -- Helper: any K-point Q ∉ D_K.support has NO partner P₂ ≠ liftPlace Q with s(P₂) = s(liftPlace Q)!
  have h_lp_no_partner : ∀ (Q : Place K E_K), Q ∉ D_K.support → ∀ P₂ : Place L' E_L,
      P₂ ≠ liftPlace Q → P₂ ∉ D_L.support →
      ¬ (P₂.value s₁ = (liftPlace Q).value s₁ ∧ P₂.value s₂ = (liftPlace Q).value s₂) :=
    fun Q hQ P₂ hne hP2 hs => generic_pos_lp_no_partner hExtL hmK hgenL hn4 hlp_val hcover
      hDL_apply_lp hDL_deg hgK_mem hgL_span hab_ind mkEvP (fun _ _ _ => rfl) Q hQ P₂ hne hP2 hs
  obtain ⟨hpair_v0_ne, hpair_unram⟩ := generic_pos_pair_v0_unram hExtL hmK hgenL hn4 hDL_deg
    hgL_span hab_ind hdiff_s htop_not_DL mkEvP
    (fun _ _ _ => rfl) htop_val_s hs1_tr htop_ord_s hmem_D2_iff
  -- 6. Conclude all 5 remaining properties!
  refine ⟨liftPlace, hgenL, hDL_deg, hp1, hp2, hdist_ratios,
    fun P hP => by obtain ⟨Q, hQ, rfl⟩ := (hDL_supp P).mp hP; exact (hpoles_ord ⟨Q, hQ⟩).2.2.2,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- No cusps outside D_L.support
    intro P hP
    rcases hcover P with htop | ⟨Q, rfl⟩
    · exact generic_pos_no_cusps hExtL hmK hgenL hn4 hDL_deg hgL_span hab_ind
        hdiff_s mkEvP (fun _ _ _ => rfl) hs1_tr hs2_tr htop_ord_s hmem_D2_iff P htop hP
    · exact Or.inl (h_lp_unram Q (fun hQ => hP ((hDL_supp _).mpr ⟨Q, hQ, rfl⟩))).1
  · -- No vertical tangent at double points
    intro P₁ P₂ hne hP1 hP2 hs1 hs2
    have htop1 : P₁.ring.comap jL = ⊤ := by
      rcases hcover P₁ with h | ⟨Q, rfl⟩
      · exact h
      · exact (h_lp_no_partner Q (fun hQ => hP1 ((hDL_supp _).mpr ⟨Q, hQ, rfl⟩)) P₂ hne.symm hP2
          ⟨hs1.symm, hs2.symm⟩).elim
    have htop2 : P₂.ring.comap jL = ⊤ := by
      rcases hcover P₂ with h | ⟨Q, rfl⟩
      · exact h
      · exact (h_lp_no_partner Q (fun hQ => hP2 ((hDL_supp _).mpr ⟨Q, hQ, rfl⟩)) P₁ hne hP1
          ⟨hs1, hs2⟩).elim
    exact ⟨hpair_unram P₁ P₂ htop1 htop2 hne hs1 hs2,
      hpair_unram P₂ P₁ htop2 htop1 hne.symm hs1.symm hs2.symm⟩
  · -- Distinct tangents (no tacnodes) at double points!
    intro P₁ P₂ hne hP1 hP2 hs1 hs2 htan
    have htop1 : P₁.ring.comap jL = ⊤ := by
      rcases hcover P₁ with h | ⟨Q, rfl⟩
      · exact h
      · exact (h_lp_no_partner Q (fun hQ => hP1 ((hDL_supp _).mpr ⟨Q, hQ, rfl⟩)) P₂ hne.symm hP2
          ⟨hs1.symm, hs2.symm⟩).elim
    have htop2 : P₂.ring.comap jL = ⊤ := by
      rcases hcover P₂ with h | ⟨Q, rfl⟩
      · exact h
      · exact (h_lp_no_partner Q (fun hQ => hP2 ((hDL_supp _).mpr ⟨Q, hQ, rfl⟩)) P₁ hne hP1
          ⟨hs1, hs2⟩).elim
    exact generic_pos_no_tacnode hExtL hmK hgenL hn4 hDL_deg hgL_li hgL_span hab_ind
      hdiff_s mkEvP (fun _ _ _ => rfl) htop_val_s hs1_tr htop_ord_s hmem_D2_iff
      P₁ P₂ htop1 htop2 hne hP1 hP2 hs1 hs2 htan hpair_unram
      (hpair_v0_ne P₁ P₂ htop1 htop2 hne)
  · -- No triple points
    intro P₁ P₂ P₃ h12 h13 h23 hP1 hP2 hP3 ⟨hs12, hs22, hs13, hs23⟩
    have htop1 : P₁.ring.comap jL = ⊤ := by
      rcases hcover P₁ with h | ⟨Q, rfl⟩
      · exact h
      · exact (h_lp_no_partner Q (fun hQ => hP1 ((hDL_supp _).mpr ⟨Q, hQ, rfl⟩)) P₂ h12.symm hP2
          ⟨hs12.symm, hs22.symm⟩).elim
    have htop2 : P₂.ring.comap jL = ⊤ := by
      rcases hcover P₂ with h | ⟨Q, rfl⟩
      · exact h
      · exact (h_lp_no_partner Q (fun hQ => hP2 ((hDL_supp _).mpr ⟨Q, hQ, rfl⟩)) P₁ h12 hP1
          ⟨hs12, hs22⟩).elim
    have htop3 : P₃.ring.comap jL = ⊤ := by
      rcases hcover P₃ with h | ⟨Q, rfl⟩
      · exact h
      · exact (h_lp_no_partner Q (fun hQ => hP3 ((hDL_supp _).mpr ⟨Q, hQ, rfl⟩)) P₁ h13 hP1
          ⟨hs13, hs23⟩).elim
    exact generic_pos_no_triple hExtL hmK hgenL hn4 hDL_deg hgL_span hab_ind mkEvP
      htop_val_s P₁ P₂ P₃ htop1 htop2 htop3 h12 h13 h23 hP1 hP2 hP3 hs12 hs22 hs13 hs23
      (hpair_v0_ne P₁ P₂ htop1 htop2 h12)
  · -- Birationality L'⟮s₁, s₂⟯ = ⊤
    exact birational_of_no_partner hmK hn4 hlp_inj hDL_deg hDL_apply_lp hp1
      (hs_mem a) (hs_mem b) h_lp_no_partner

end Conjectures.CenterManuscripts.NodeAlg
