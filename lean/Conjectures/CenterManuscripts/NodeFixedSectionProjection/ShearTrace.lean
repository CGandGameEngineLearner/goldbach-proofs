import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.EllipticIso

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve WithZero

/-- A Galois-invariant K-subspace of K^r admits a reduced pivot basis with entries in ℚ. -/
lemma galois_pivot_basis {r : ℕ} (U : Submodule K (Fin r → K))
    (hinv : ∀ (σ : K ≃ₐ[ℚ] K) (v : Fin r → K), v ∈ U → (fun i => σ (v i)) ∈ U) :
    ∃ (P : Finset (Fin r)) (b : P → (Fin r → ℚ)),
      (∀ p : P, (fun i => algebraMap ℚ K (b p i)) ∈ U) ∧
      (∀ p q : P, b p q.val = if p = q then 1 else 0) ∧
      (Submodule.span K (Set.range fun p : P => fun i => algebraMap ℚ K (b p i)) = U) ∧
      LinearIndependent K (fun p : P => fun i => algebraMap ℚ K (b p i)) := by
  classical
  induction r with
  | zero =>
    refine ⟨∅, fun p => (Finset.notMem_empty _ p.property).elim,
      fun p => (Finset.notMem_empty _ p.property).elim,
      fun p => (Finset.notMem_empty _ p.property).elim, ?_, ?_⟩
    · apply le_antisymm
      · simp
      · intro v _
        have : v = 0 := Subsingleton.elim _ _
        rw [this]; exact Submodule.zero_mem _
    · exact linearIndependent_empty_type
  | succ r ih =>
    let tail (v : Fin (r + 1) → K) : Fin r → K := fun j => v j.succ
    let consK (w : Fin r → K) : Fin (r + 1) → K := Fin.cons (α := fun _ => K) 0 w
    let emb (w : Fin r → ℚ) : Fin (r + 1) → ℚ := Fin.cons (α := fun _ => ℚ) 0 w
    let U0 : Submodule K (Fin r → K) := {
      carrier := {w | consK w ∈ U}, add_mem' := by
        intro a b ha hb
        have : consK (a + b) = consK a + consK b := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp [consK]
        change consK (a + b) ∈ U; rw [this]; exact U.add_mem ha hb
      zero_mem' := by
        have : consK 0 = 0 := by ext i; refine Fin.cases ?_ ?_ i <;> simp [consK]
        change consK 0 ∈ U; rw [this]; exact U.zero_mem
      smul_mem' := by
        intro c a ha
        have : consK (c • a) = c • consK a := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp [consK]
        change consK (c • a) ∈ U; rw [this]; exact U.smul_mem c ha
    }
    have hinv0 : ∀ (σ : K ≃ₐ[ℚ] K) (w : Fin r → K), w ∈ U0 → (fun j => σ (w j)) ∈ U0 := by
      intro σ w hw
      have h := hinv σ (consK w) hw
      have : (fun i : Fin (r + 1) => σ (consK w i)) = consK (fun j => σ (w j)) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [consK]
      change consK (fun j => σ (w j)) ∈ U; rwa [← this]
    obtain ⟨P0, b0, hb0_mem, hb0_piv, hb0_span, hb0_li⟩ := ih U0 hinv0
    have hlift_emb (w : Fin r → ℚ) :
        (fun i => algebraMap ℚ K (emb w i)) = consK (fun j => algebraMap ℚ K (w j)) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [emb, consK]
    have hmem_zero : ∀ w : Fin r → K, w ∈ U0 →
        w ∈ Submodule.span K (Set.range fun p : P0 => fun j => algebraMap ℚ K (b0 p j)) := by
      intro w hw; rw [hb0_span]; exact hw
    have huniq_zero : ∀ w ∈ U0, (∀ q : P0, w q.val = 0) → w = 0 := by
      intro w hw hqw
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hmem_zero w hw)
      have hc0 : ∀ p : P0, c p = 0 := by
        intro p
        have h := congrFun hc p.val
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb0_piv, apply_ite (algebraMap ℚ K),
          map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
        exact h.trans (hqw p)
      rw [← hc]
      simp [hc0]
    have hpred_mem (p : Fin (r + 1)) (hp : p ∈ P0.image Fin.succ) (hne : p ≠ 0) : p.pred hne ∈ P0 := by
      obtain ⟨j', hj', hjeq⟩ := Finset.mem_image.mp hp
      have : p.pred hne = j' := by
        apply Fin.ext; rw [Fin.val_pred]
        have := congrArg Fin.val hjeq; simp at this; omega
      exact this ▸ hj'
    by_cases hex : ∃ v ∈ U, v 0 ≠ 0
    · obtain ⟨v0, hv0_mem, hv0_0⟩ := hex
      let v1 : Fin (r + 1) → K := (v0 0)⁻¹ • v0
      have hv1_mem : v1 ∈ U := U.smul_mem _ hv0_mem
      have hv1_0 : v1 0 = 1 := by simp [v1, inv_mul_cancel₀ hv0_0]
      let v : Fin (r + 1) → K :=
        v1 - ∑ p : P0, (v1 p.val.succ) • consK (fun j => algebraMap ℚ K (b0 p j))
      have hv_mem : v ∈ U := U.sub_mem hv1_mem (U.sum_mem fun p _ => U.smul_mem _ (hb0_mem p))
      have hv_0 : v 0 = 1 := by simp [v, hv1_0, consK]
      have hv_piv : ∀ q : P0, v q.val.succ = 0 := by
        intro q
        simp only [v, consK, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Fin.cons_succ, hb0_piv]
        rw [Finset.sum_eq_single q (fun p _ hpq => by simp [hpq]) (fun h => (h (Finset.mem_univ q)).elim)]
        simp
      have hv_fixed : ∀ i : Fin (r + 1), v i ∈ Set.range (algebraMap ℚ K) := by
        intro i
        apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
        intro σ
        have hsv_mem : (fun k => σ (v k)) ∈ U := hinv σ v hv_mem
        have hdiff_mem : v - (fun k => σ (v k)) ∈ U := U.sub_mem hv_mem hsv_mem
        have hdiff_0 : (v - fun k => σ (v k)) 0 = 0 := by simp [hv_0]
        have hdiff_U0 : tail (v - fun k => σ (v k)) ∈ U0 := by
          have : consK (tail (v - fun k => σ (v k))) = v - fun k => σ (v k) := by
            ext k; refine Fin.cases ?_ ?_ k <;> simp [consK, tail, hdiff_0]
          change consK _ ∈ U; rw [this]; exact hdiff_mem
        have hdiff_zero := huniq_zero _ hdiff_U0 fun q => by
          simp [tail, hv_piv q]
        have hsub : v = fun k => σ (v k) := by
          ext k
          refine Fin.cases ?_ ?_ k
          · simp [hv_0]
          · intro j
            have := congrFun hdiff_zero j
            exact sub_eq_zero.mp this
        exact (congrFun hsub i).symm
      choose vq hvq using hv_fixed
      let P : Finset (Fin (r + 1)) := insert 0 (P0.image Fin.succ)
      let b (p : P) : Fin (r + 1) → ℚ :=
        if h : p.val = 0 then vq
        else emb (b0 ⟨p.val.pred h, hpred_mem p.val ((Finset.mem_insert.mp p.property).resolve_left h) h⟩)
      have hb_cast (p : P) : (fun i => algebraMap ℚ K (b p i)) =
          if h : p.val = 0 then v
          else consK (fun k => algebraMap ℚ K
            (b0 ⟨p.val.pred h, hpred_mem p.val ((Finset.mem_insert.mp p.property).resolve_left h) h⟩ k)) := by
        by_cases h : p.val = 0
        · simp only [b, dif_pos h]; ext i; exact hvq i
        · simp only [b, dif_neg h]; exact hlift_emb _
      have hb_mem (p : P) : (fun i => algebraMap ℚ K (b p i)) ∈ U := by
        rw [hb_cast p]
        by_cases h : p.val = 0
        · simp only [dif_pos h]; exact hv_mem
        · simp only [dif_neg h]; exact hb0_mem _
      have hb_piv (p q : P) : b p q.val = if p = q then 1 else 0 := by
        apply (algebraMap ℚ K).injective
        have hp_c := congrFun (hb_cast p) q.val
        rw [hp_c]
        by_cases hp0 : p.val = 0
        · by_cases hq0 : q.val = 0
          · have hpq : p = q := Subtype.ext (hp0.trans hq0.symm)
            simp [hp0, hq0, hpq, hv_0]
          · have hpq : p ≠ q := fun h => hq0 (h ▸ hp0)
            have hmem := hpred_mem q.val ((Finset.mem_insert.mp q.property).resolve_left hq0) hq0
            simp only [dif_pos hp0, if_neg hpq, map_zero]
            simpa [Fin.succ_pred] using hv_piv ⟨q.val.pred hq0, hmem⟩
        · by_cases hq0 : q.val = 0
          · have hpq : p ≠ q := fun h => hp0 (h ▸ hq0)
            simp [hp0, hq0, hpq, consK]
          · have hmp := hpred_mem p.val ((Finset.mem_insert.mp p.property).resolve_left hp0) hp0
            have hmq := hpred_mem q.val ((Finset.mem_insert.mp q.property).resolve_left hq0) hq0
            simp only [dif_neg hp0]
            rw [show q.val = (q.val.pred hq0).succ from (Fin.succ_pred _ _).symm]
            simp only [consK, Fin.cons_succ, hb0_piv ⟨p.val.pred hp0, hmp⟩ ⟨q.val.pred hq0, hmq⟩]
            by_cases hpq : p = q
            · subst hpq; simp
            · have hne : (⟨p.val.pred hp0, hmp⟩ : P0) ≠ ⟨q.val.pred hq0, hmq⟩ := fun he =>
                hpq (Subtype.ext (by
                  have hv : p.val.pred hp0 = q.val.pred hq0 := congrArg Subtype.val he
                  rw [← Fin.succ_pred p.val hp0, ← Fin.succ_pred q.val hq0, hv]))
              simp [hpq, hne]
      refine ⟨P, b, hb_mem, hb_piv, ?_, ?_⟩
      · apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact hb_mem p
        · intro w hw
          let w' : Fin (r + 1) → K := w - (w 0) • v
          have hw'_mem : w' ∈ U := U.sub_mem hw (U.smul_mem _ hv_mem)
          have hw'_0 : w' 0 = 0 := by simp [w', hv_0]
          have hw'_U0 : tail w' ∈ U0 := by
            have : consK (tail w') = w' := by
              ext k; refine Fin.cases ?_ ?_ k <;> simp [consK, tail, hw'_0]
            change consK _ ∈ U; rw [this]; exact hw'_mem
          have htw := hmem_zero (tail w') hw'_U0
          obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp htw
          have hw'_eq : w' = ∑ p : P0, c p • consK (fun j => algebraMap ℚ K (b0 p j)) := by
            ext k; refine Fin.cases ?_ ?_ k
            · simp [hw'_0, consK]
            · intro j; simpa [consK, tail, Finset.sum_apply] using (congrFun hc j).symm
          have hw_eq : w = (w 0) • v +
              ∑ p : P0, c p • consK (fun j => algebraMap ℚ K (b0 p j)) := by
            rw [← hw'_eq]; dsimp only [w']; abel
          rw [hw_eq]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.sum_mem _ fun p _ =>
            Submodule.smul_mem _ _ ?_)
          · apply Submodule.subset_span
            refine ⟨⟨0, Finset.mem_insert_self _ _⟩, ?_⟩
            dsimp only; rw [hb_cast]; simp
          · apply Submodule.subset_span
            refine ⟨⟨p.val.succ, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ p.property)⟩, ?_⟩
            dsimp only; rw [hb_cast]
            simp [Fin.succ_ne_zero, Fin.pred_succ]
      · rw [Fintype.linearIndependent_iff]
        intro c hc q
        have h := congrFun hc q.val
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_piv, apply_ite (algebraMap ℚ K),
          map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Pi.zero_apply] at h
        exact h
    · push Not at hex
      let P : Finset (Fin (r + 1)) := P0.image Fin.succ
      have hp_ne (p : P) : p.val ≠ 0 := by
        obtain ⟨j', _, hjeq⟩ := Finset.mem_image.mp p.property
        rw [← hjeq]; exact Fin.succ_ne_zero j'
      let b (p : P) : Fin (r + 1) → ℚ :=
        emb (b0 ⟨p.val.pred (hp_ne p), hpred_mem p.val p.property (hp_ne p)⟩)
      have hb_cast (p : P) :
          (fun i => algebraMap ℚ K (b p i)) =
          consK (fun k => algebraMap ℚ K (b0 ⟨p.val.pred (hp_ne p), hpred_mem p.val p.property (hp_ne p)⟩ k)) :=
        hlift_emb _
      have hb_mem (p : P) : (fun i => algebraMap ℚ K (b p i)) ∈ U := by
        rw [hb_cast p]; exact hb0_mem _
      have hb_piv (p q : P) : b p q.val = if p = q then 1 else 0 := by
        apply (algebraMap ℚ K).injective
        rw [congrFun (hb_cast p) q.val]
        have hq0 := hp_ne q
        have hmp := hpred_mem p.val p.property (hp_ne p)
        have hmq := hpred_mem q.val q.property hq0
        rw [show q.val = (q.val.pred hq0).succ from (Fin.succ_pred _ _).symm]
        simp only [consK, Fin.cons_succ, hb0_piv ⟨p.val.pred (hp_ne p), hmp⟩ ⟨q.val.pred hq0, hmq⟩]
        by_cases hpq : p = q
        · subst hpq; simp
        · have hne : (⟨p.val.pred (hp_ne p), hmp⟩ : P0) ≠ ⟨q.val.pred hq0, hmq⟩ := fun he =>
            hpq (Subtype.ext (by
              have hv : p.val.pred (hp_ne p) = q.val.pred hq0 := congrArg Subtype.val he
              rw [← Fin.succ_pred p.val (hp_ne p), ← Fin.succ_pred q.val hq0, hv]))
          simp [hpq, hne]
      refine ⟨P, b, hb_mem, hb_piv, ?_, ?_⟩
      · apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact hb_mem p
        · intro w hw
          have hw0 : w 0 = 0 := hex w hw
          have hw_U0 : tail w ∈ U0 := by
            have : consK (tail w) = w := by
              ext k; refine Fin.cases ?_ ?_ k <;> simp [consK, tail, hw0]
            change consK _ ∈ U; rw [this]; exact hw
          obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hmem_zero _ hw_U0)
          have hw_eq : w = ∑ p : P0, c p • consK (fun j => algebraMap ℚ K (b0 p j)) := by
            ext k; refine Fin.cases ?_ ?_ k
            · simp [hw0, consK]
            · intro j; simpa [consK, tail, Finset.sum_apply] using (congrFun hc j).symm
          rw [hw_eq]
          refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
          apply Submodule.subset_span
          refine ⟨⟨p.val.succ, Finset.mem_image_of_mem _ p.property⟩, ?_⟩
          dsimp only; rw [hb_cast]; simp [Fin.pred_succ]
      · rw [Fintype.linearIndependent_iff]
        intro c hc q
        have h := congrFun hc q.val
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_piv, apply_ite (algebraMap ℚ K),
          map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Pi.zero_apply] at h
        exact h

/-- A ℚ-linear shear `t = x₀ + lam * x₁` (avoiding a finite set of forbidden values in `K`)
makes `x₁` integral over `ℚ[t]`, keeps `IsPlaneModel`, and preserves finite places. -/
lemma exists_rat_shear {F₀ : Type} [Field F₀] [Algebra ℚ F₀] [IsFunctionField ℚ F₀]
    {f : MvPolynomial (Fin 2) ℚ} {x₀ x₁ : F₀} (hm : IsPlaneModel f x₀ x₁)
    (badLam : Finset K) :
    ∃ (lam : ℚ) (h : MvPolynomial (Fin 2) ℚ),
      algebraMap ℚ K lam ∉ badLam ∧
      let t : F₀ := x₀ + algebraMap ℚ F₀ lam * x₁
      let d := f.totalDegree
      h.coeff (Finsupp.single (1 : Fin 2) d) ≠ 0 ∧
      h.totalDegree = d ∧
      h.degreeOf 1 = d ∧
      IsPlaneModel h t x₁ ∧
      (∀ (p : MvPolynomial (Fin 2) ℚ),
        aeval ![x₀, x₁] p =
          aeval ![t, x₁] (aeval ![X 0 - C lam * X 1, X 1] p)) ∧
      (Algebra.adjoin ℚ (Set.range ![x₀, x₁]) = Algebra.adjoin ℚ (Set.range ![t, x₁])) ∧
      @IsIntegral (Polynomial ℚ) F₀ _ _ (Polynomial.aeval t : Polynomial ℚ →ₐ[ℚ] F₀).toRingHom.toAlgebra x₁ := by
  classical
  let d := f.totalDegree
  let gTop : Polynomial ℚ :=
    ∑ m ∈ f.support.filter (fun m => m 0 + m 1 = d),
      Polynomial.C (f.coeff m) * (-Polynomial.X) ^ (m 0)
  have hgTop_ne : gTop ≠ 0 := by
    have hf0 : f ≠ 0 := hm.irreducible.ne_zero
    have hne : f.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro he
      exact hf0 (by rw [MvPolynomial.as_sum f, he, Finset.sum_empty])
    obtain ⟨m₀, hm₀, hsup⟩ := Finset.exists_mem_eq_sup f.support hne (fun m => m.sum fun _ e => e)
    have hm₀_deg : m₀ 0 + m₀ 1 = d := by
      simpa [d, totalDegree, Finsupp.sum_fintype, Fin.sum_univ_two] using hsup.symm
    intro h0
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff (m₀ 0)) h0
    dsimp only [gTop] at hc
    rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hc
    simp only [Polynomial.lcoeff_apply] at hc
    rw [Finset.sum_eq_single m₀] at hc
    · rw [Polynomial.coeff_C_mul,
        show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1) * Polynomial.X by simp,
        mul_pow, ← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hc
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm₀) (pow_ne_zero _ (by norm_num)) hc
    · intro m hm' hne'
      have hm_deg := (Finset.mem_filter.mp hm').2
      have h0ne : m 0 ≠ m₀ 0 := fun he => hne' (Finsupp.ext fun i => by
        fin_cases i
        · exact he
        · change m 1 = m₀ 1; omega)
      rw [Polynomial.coeff_C_mul,
        show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1) * Polynomial.X by simp,
        mul_pow, ← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right h0ne.symm, mul_zero, mul_zero]
    · intro hns; exact (hns (Finset.mem_filter.mpr ⟨hm₀, hm₀_deg⟩)).elim
  let badQ : Finset K := badLam ∪ (gTop.map (algebraMap ℚ K)).roots.toFinset
  have hbad_ne : ∃ lam : ℚ, algebraMap ℚ K lam ∉ badQ := by
    by_contra! hh
    have hsub : Set.range (algebraMap ℚ K) ⊆ (badQ : Set K) := by rintro _ ⟨q, rfl⟩; exact hh q
    exact (Set.infinite_range_of_injective (algebraMap ℚ K).injective) (badQ.finite_toSet.subset hsub)
  obtain ⟨lam, hlam⟩ := hbad_ne
  have hlam_bad : algebraMap ℚ K lam ∉ badLam := fun h => hlam (Finset.mem_union_left _ h)
  have hlam_top : gTop.eval lam ≠ 0 := by
    intro h0
    apply hlam; apply Finset.mem_union_right
    rw [Multiset.mem_toFinset, Polynomial.mem_roots ((Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr hgTop_ne),
      Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply]
    change algebraMap ℚ K (gTop.eval lam) = 0; rw [h0, map_zero]
  let shear : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    AlgEquiv.ofAlgHom
      (aeval ![X 0 - C lam * X 1, X 1])
      (aeval ![X 0 + C lam * X 1, X 1])
      (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
      (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
  let h : MvPolynomial (Fin 2) ℚ := shear f
  let t : F₀ := x₀ + algebraMap ℚ F₀ lam * x₁
  have hcoeff_md : h.coeff (Finsupp.single (1 : Fin 2) d) = gTop.eval lam := by
    let md := Finsupp.single (1 : Fin 2) d
    change (shear f).coeff md = gTop.eval lam
    rw [MvPolynomial.as_sum f, map_sum, MvPolynomial.coeff_sum]
    rw [show gTop.eval lam = ∑ m ∈ f.support.filter (fun m => m 0 + m 1 = d),
        f.coeff m * (-lam) ^ m 0 by
      dsimp only [gTop]
      rw [← Polynomial.coe_evalRingHom lam, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X]]
    symm
    calc ∑ m ∈ f.support.filter (fun m => m 0 + m 1 = d), f.coeff m * (-lam) ^ m 0
        = ∑ m ∈ f.support, if m 0 + m 1 = d then f.coeff m * (-lam) ^ m 0 else 0 :=
            Finset.sum_filter _ _
      _ = ∑ m ∈ f.support, (shear (monomial m (f.coeff m))).coeff md := by
          refine Finset.sum_congr rfl fun m hm' => ?_
          have hm_le := le_totalDegree hm'
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm_le
          rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_two, map_mul, map_pow, map_pow,
            show shear (C (f.coeff m)) = C (f.coeff m) by simp [shear],
            show shear (X 0) = X 0 - C lam * X 1 by simp [shear],
            show shear (X 1) = X 1 by simp [shear]]
          rw [coeff_C_mul]
          have hexp : (X 0 - C lam * X 1 : MvPolynomial (Fin 2) ℚ) ^ m 0 =
              ∑ k ∈ Finset.range (m 0 + 1),
                C ((m 0).choose k * (-lam) ^ k) * X 0 ^ (m 0 - k) * X 1 ^ k := by
            rw [sub_eq_add_neg, show -(C lam * X 1 : MvPolynomial (Fin 2) ℚ) =
              C (-lam) * X 1 by simp, add_comm, add_pow]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_pow, ← map_pow, map_mul,
              show C ((m 0).choose k : ℚ) = ((m 0).choose k : MvPolynomial (Fin 2) ℚ) by simp]
            ring
          rw [hexp, Finset.sum_mul, MvPolynomial.coeff_sum]
          by_cases hmeq : m 0 + m 1 = d
          · rw [ite_eq_left hmeq, Finset.sum_eq_single (m 0)]
            · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
                mul_one, mul_assoc, coeff_C_mul, X_pow_eq_monomial, mul_eq_mul_left_iff]
              left
              rw [monomial_mul_monomial, mul_one,
                show Finsupp.single (1 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1) =
                  Finsupp.single (1 : Fin 2) d by rw [← Finsupp.single_add, hmeq],
                coeff_monomial, ite_eq_left rfl, mul_one]
            · intro k hk hne'
              have hk_le : k ≤ m 0 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
              have hmn : Finsupp.single (0 : Fin 2) (m 0 - k) +
                  Finsupp.single (1 : Fin 2) (k + m 1) ≠ md := fun he => by
                have h0' := congrArg (fun g => g 0) he; simp [md] at h0'; omega
              rw [mul_assoc, mul_assoc, ← pow_add, coeff_C_mul,
                X_pow_eq_monomial, X_pow_eq_monomial,
                monomial_mul_monomial, mul_one, coeff_monomial, ite_eq_right hmn, mul_zero]
            · intro hns; exact (hns (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
          · rw [ite_eq_right hmeq]; symm
            rw [Finset.sum_eq_zero]
            · ring
            · intro k hk
              have hk_le : k ≤ m 0 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
              have hmn : Finsupp.single (0 : Fin 2) (m 0 - k) +
                  Finsupp.single (1 : Fin 2) (k + m 1) ≠ md := fun he => by
                have h0' := congrArg (fun g => g 0) he
                have h1' := congrArg (fun g => g 1) he
                simp [md] at h0' h1'; omega
              rw [mul_assoc, mul_assoc, ← pow_add, coeff_C_mul,
                X_pow_eq_monomial, X_pow_eq_monomial,
                monomial_mul_monomial, mul_one, coeff_monomial, ite_eq_right hmn, mul_zero]
  have hdeg_le : h.totalDegree ≤ d := by
    rw [show h = shear f from rfl, MvPolynomial.as_sum f, map_sum]
    refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun m hm' => ?_)
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      map_mul, map_mul, show shear (C (f.coeff m)) = C (f.coeff m) by simp [shear]]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_mul _ _).trans ?_
    have b0 : (shear (X 0 ^ m 0)).totalDegree ≤ m 0 := by
      rw [map_pow]; refine (totalDegree_pow _ _).trans ?_
      have hx0 : (shear (X 0)).totalDegree ≤ 1 := by
        rw [show shear (X 0) = X 0 - C lam * X 1 by simp [shear]]
        exact (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X])
          ((totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])))
      simpa using Nat.mul_le_mul_left (m 0) hx0
    have b1 : (shear (X 1 ^ m 1)).totalDegree ≤ m 1 := by
      rw [map_pow]; refine (totalDegree_pow _ _).trans ?_
      rw [show shear (X 1) = X 1 by simp [shear], totalDegree_X, mul_one]
    have hm_le := le_totalDegree hm'
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm_le
    omega
  have hc_ne : h.coeff (Finsupp.single (1 : Fin 2) d) ≠ 0 := hcoeff_md ▸ hlam_top
  have hdeg_one_ge : d ≤ h.degreeOf 1 := by
    have := le_degreeOf_of_mem_support 1 (MvPolynomial.mem_support_iff.mpr hc_ne)
    simpa using this
  have hdeg_one : h.degreeOf 1 = d :=
    le_antisymm ((degreeOf_le_totalDegree h 1).trans hdeg_le) hdeg_one_ge
  have htot : h.totalDegree = d :=
    le_antisymm hdeg_le (hdeg_one_ge.trans (degreeOf_le_totalDegree h 1))
  have hpull_eq (p : MvPolynomial (Fin 2) ℚ) :
      aeval ![x₀, x₁] p = aeval ![t, x₁] (aeval ![X 0 - C lam * X 1, X 1] p) := by
    have : (aeval ![t, x₁]).comp (aeval ![X 0 - C lam * X 1, X 1] :
        MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ) = aeval ![x₀, x₁] := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [t]
    exact (DFunLike.congr_fun this p).symm
  have hzero_h : aeval ![t, x₁] h = 0 := (hpull_eq f).symm.trans hm.aeval_eq_zero
  have htop_h : ℚ⟮t, x₁⟯ = ⊤ := by
    rw [← hm.adjoin_eq_top]
    apply le_antisymm
    · apply adjoin_le_iff.mpr; rintro z (rfl | rfl)
      · exact (ℚ⟮x₀, x₁⟯).add_mem (subset_adjoin ℚ _ (by simp))
          ((ℚ⟮x₀, x₁⟯).mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin ℚ _ (by simp)))
      · exact subset_adjoin ℚ _ (by simp)
    · apply adjoin_le_iff.mpr; rintro z (rfl | rfl)
      · rw [show z = t - algebraMap ℚ F₀ lam * x₁ by simp [t]]
        exact (ℚ⟮t, x₁⟯).sub_mem (subset_adjoin ℚ _ (by simp))
          ((ℚ⟮t, x₁⟯).mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin ℚ _ (by simp)))
      · exact subset_adjoin ℚ _ (by simp)
  have htr_t : Transcendental ℚ t := by
    let p_poly : Polynomial (Polynomial ℚ) :=
      ∑ m ∈ h.support, Polynomial.C (Polynomial.C (h.coeff m) * Polynomial.X ^ m 0) *
        Polynomial.X ^ m 1
    intro ⟨q, hq0, hq⟩
    -- If t is algebraic, then x₁ is also algebraic (from h(t, x₁) = 0 with leading coeff c ∈ ℚ \ {0}),
    -- contradicting hm.transcendental (since x₀ = t - lam * x₁)!
    have hx1_alg : IsAlgebraic ℚ x₁ := by
      haveI : IsAlgebraic ℚ t := ⟨q, hq0, hq⟩
      let S := ℚ⟮t⟯
      haveI : FiniteDimensional ℚ S := IntermediateField.adjoin.finiteDimensional ‹IsAlgebraic ℚ t›.isIntegral
      let q1 : Polynomial S :=
        ∑ m ∈ h.support, Polynomial.C (algebraMap ℚ S (h.coeff m) *
          (⟨t, IntermediateField.mem_adjoin_simple_self ℚ t⟩ : S) ^ m 0) * Polynomial.X ^ m 1
      have hq1_ne : q1 ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : Polynomial S => p.coeff d) h0
        dsimp only [q1] at hc
        rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hc
        simp only [Polynomial.lcoeff_apply] at hc
        rw [Finset.sum_eq_single (Finsupp.single (1 : Fin 2) d)] at hc
        · simp only [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Finsupp.single_eq_same,
            pow_zero, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self] at hc
          exact hc_ne ((algebraMap ℚ S).injective (hc.trans (map_zero _).symm))
        · intro m hm' hne'
          have hm_le := (le_totalDegree hm').trans htot.le
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm_le
          have h1ne : m 1 ≠ d := fun he => hne' (Finsupp.ext fun i => by fin_cases i <;> simp [he] <;> omega)
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg h1ne.symm, mul_zero]
        · intro hns; exact (hns (MvPolynomial.mem_support_iff.mpr hc_ne)).elim
      have hq1_ev : Polynomial.aeval x₁ q1 = 0 := by
        have heq : Polynomial.aeval x₁ q1 = aeval ![t, x₁] h := by
          conv_rhs => rw [MvPolynomial.as_sum h, map_sum]
          dsimp only [q1]; rw [map_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
          simp [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X_pow, mul_assoc]
        rw [heq, hzero_h]
      have hx1_S : IsAlgebraic S x₁ := ⟨q1, hq1_ne, hq1_ev⟩
      have hx1_int : IsIntegral ℚ x₁ := by
        have ht_int : IsIntegral ℚ t := (IsAlgebraic.isIntegral ⟨q, hq0, hq⟩)
        have hS_eq : S.toSubalgebra = Algebra.adjoin ℚ ({t} : Set F₀) :=
          IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ⟨q, hq0, hq⟩
        have hS_int : ∀ s : S, IsIntegral ℚ s := fun s =>
          (isIntegral_algebraMap_iff (A := S) (B := F₀) (R := ℚ)).mp
            (IsIntegral.of_mem_of_fg (Algebra.adjoin ℚ ({t} : Set F₀))
              ht_int.fg_adjoin_singleton s.val (by rw [← hS_eq]; exact s.property))
        haveI : Algebra.IsIntegral ℚ S := ⟨hS_int⟩
        exact isIntegral_trans (R := ℚ) (A := S) x₁ hx1_S.isIntegral
      exact hx1_int.isAlgebraic
    have hx0_alg : IsAlgebraic ℚ x₀ := by
      have ht_alg : IsAlgebraic ℚ t := ⟨q, hq0, hq⟩
      rw [show x₀ = t - algebraMap ℚ F₀ lam * x₁ by simp [t]]
      exact ht_alg.sub ((isAlgebraic_algebraMap lam).mul hx1_alg)
    exact hm.transcendental hx0_alg
  have hm_h : IsPlaneModel h t x₁ := ⟨⟨hm.irreducible.map shear, htr_t, hzero_h⟩, htop_h⟩
  have hadj_eq : Algebra.adjoin ℚ (Set.range ![x₀, x₁]) = Algebra.adjoin ℚ (Set.range ![t, x₁]) := by
    apply le_antisymm
    · apply Algebra.adjoin_le; rintro _ ⟨i, rfl⟩
      fin_cases i
      · change x₀ ∈ _; rw [show x₀ = t - algebraMap ℚ F₀ lam * x₁ by simp [t]]
        exact Subalgebra.sub_mem _ (Algebra.subset_adjoin ⟨0, rfl⟩)
          (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨1, rfl⟩))
      · exact Algebra.subset_adjoin ⟨1, rfl⟩
    · apply Algebra.adjoin_le; rintro _ ⟨i, rfl⟩
      fin_cases i
      · change t ∈ _
        exact Subalgebra.add_mem _ (Algebra.subset_adjoin ⟨0, rfl⟩)
          (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨1, rfl⟩))
      · exact Algebra.subset_adjoin ⟨1, rfl⟩
  have hint : @IsIntegral (Polynomial ℚ) F₀ _ _
      (Polynomial.aeval t : Polynomial ℚ →ₐ[ℚ] F₀).toRingHom.toAlgebra x₁ := by
    letI : Algebra (Polynomial ℚ) F₀ := (Polynomial.aeval t : Polynomial ℚ →ₐ[ℚ] F₀).toRingHom.toAlgebra
    let c := h.coeff (Finsupp.single (1 : Fin 2) d)
    let p_mon : Polynomial (Polynomial ℚ) :=
      Polynomial.C (Polynomial.C c⁻¹) *
        ∑ m ∈ h.support, Polynomial.C (Polynomial.C (h.coeff m) * Polynomial.X ^ m 0) *
          Polynomial.X ^ m 1
    refine ⟨p_mon, ?_, ?_⟩
    · have hcoeff_d : p_mon.coeff d = 1 := by
        dsimp only [p_mon]
        rw [Polynomial.coeff_C_mul, ← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply]
        rw [Finset.sum_eq_single (Finsupp.single (1 : Fin 2) d)]
        · simp only [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.single_eq_same, pow_zero, mul_one, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow_self, ← map_mul]
          rw [show Polynomial.C (c⁻¹ * h.coeff (Finsupp.single (1 : Fin 2) d)) = 1 by
            rw [inv_mul_cancel₀ hc_ne, map_one]]
        · intro m hm' hne'
          have hm_le := (le_totalDegree hm').trans htot.le
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm_le
          have h1ne : m 1 ≠ d := fun he => hne' (Finsupp.ext fun i => by fin_cases i <;> simp [he] <;> omega)
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg h1ne.symm, mul_zero]
        · intro hns; exact (hns (MvPolynomial.mem_support_iff.mpr hc_ne)).elim
      have hdeg_le' : p_mon.natDegree ≤ d := by
        dsimp only [p_mon]
        refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sum_le _ _).trans ?_)
        refine Finset.sup_le fun m hm' => ?_
        have hm_le := (le_totalDegree hm').trans htot.le
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm_le
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
      have hdeg_eq : p_mon.natDegree = d :=
        le_antisymm hdeg_le' (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact one_ne_zero))
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_d]
    · dsimp only [p_mon]
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.coe_eval₂RingHom, map_sum]
      have hsum_ev : ∑ m ∈ h.support,
          Polynomial.eval₂ (algebraMap (Polynomial ℚ) F₀) x₁
            (Polynomial.C (Polynomial.C (h.coeff m) * Polynomial.X ^ m 0) * Polynomial.X ^ m 1) =
          aeval ![t, x₁] h := by
        conv_rhs => rw [MvPolynomial.as_sum h, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
        change Polynomial.aeval t (Polynomial.C (h.coeff m) * Polynomial.X ^ m 0) * x₁ ^ m 1 = _
        simp [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, mul_assoc]
      change Polynomial.aeval t (Polynomial.C c⁻¹) *
        ∑ m ∈ h.support, Polynomial.eval₂ (algebraMap (Polynomial ℚ) F₀) x₁
          (Polynomial.C (Polynomial.C (h.coeff m) * Polynomial.X ^ m 0) * Polynomial.X ^ m 1) = 0
      rw [hsum_ev, hzero_h, mul_zero]
  exact ⟨lam, h, hlam_bad, hc_ne, htot, hdeg_one, hm_h, hpull_eq, hadj_eq, hint⟩

/-- Trace discriminant multiplier: if `IsPlaneModel h t x₁` over `ℚ` with `x₁` integral over `ℚ[t]`,
there exists a nonzero `Δ₀ : Polynomial ℚ` such that every element of `F₀` integral over `ℚ[t]`
has `Δ₀(t) * z ∈ ℚ[t, x₁]`. Moreover, the same `Δ₀` works after base change to `K` with degree bounds. -/
lemma trace_disc_mul_mem_adjoin {F₀ : Type} [Field F₀] [Algebra ℚ F₀] [IsFunctionField ℚ F₀]
    {h : MvPolynomial (Fin 2) ℚ} {t x₁ : F₀} (hm : IsPlaneModel h t x₁)
    (hint : @IsIntegral (Polynomial ℚ) F₀ _ _
      (Polynomial.aeval t : Polynomial ℚ →ₐ[ℚ] F₀).toRingHom.toAlgebra x₁) :
    let A : Subalgebra ℚ F₀ := Algebra.adjoin ℚ (Set.range ![t, x₁])
    let d := h.degreeOf 1
    ∃ (Δ₀ : Polynomial ℚ) (M_deg : ℕ), Δ₀ ≠ 0 ∧
      (∀ z : F₀, @IsIntegral (Polynomial ℚ) F₀ _ _
          (Polynomial.aeval t : Polynomial ℚ →ₐ[ℚ] F₀).toRingHom.toAlgebra z →
        Polynomial.aeval t Δ₀ * z ∈ A) ∧
      (∀ (z : F₀) (c : Fin d → Polynomial ℚ),
        (∀ j, Polynomial.aeval t (c j) = Algebra.trace ℚ⟮t⟯ F₀ (z * x₁ ^ j.val)) →
        ∃ coeff : Fin d → Polynomial ℚ,
          Polynomial.aeval t Δ₀ * z = ∑ j : Fin d, Polynomial.aeval t (coeff j) * x₁ ^ j.val ∧
          ∀ j, (coeff j).natDegree ≤ M_deg + Finset.univ.sup (fun i => (c i).natDegree)) := by
  classical
  letI : Algebra (Polynomial ℚ) F₀ := (Polynomial.aeval t : Polynomial ℚ →ₐ[ℚ] F₀).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ (Polynomial ℚ) F₀ :=
    IsScalarTower.of_algebraMap_eq fun q => by
      change algebraMap ℚ F₀ q = Polynomial.aeval t (Polynomial.C q)
      simp
  let d := h.degreeOf 1
  have hfin : Module.finrank ℚ⟮t⟯ F₀ = d := hm.finrank_eq_degreeOf
  haveI : FiniteDimensional ℚ⟮t⟯ F₀ := hm.finiteDimensional
  haveI : Nonempty (Fin d) := ⟨⟨0, by have := Module.finrank_pos (R := ℚ⟮t⟯) (M := F₀); omega⟩⟩
  haveI : Algebra.IsSeparable ℚ⟮t⟯ F₀ := inferInstance
  let b : Basis (Fin d) ℚ⟮t⟯ F₀ :=
    basisOfLinearIndependentOfCardEqFinrank
      (hm.powers_independent.comp (finCongr hfin.symm) (Equiv.injective _))
      (by simp [hfin])
  have hb_apply (j : Fin d) : b j = x₁ ^ j.val := by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  let eQ : Polynomial ℚ →ₐ[ℚ] ℚ⟮t⟯ :=
    { toFun := fun p => ⟨Polynomial.aeval t p, by
        induction p using Polynomial.induction_on' with
        | add a b ha hb => simp only [map_add]; exact ℚ⟮t⟯.add_mem ha hb
        | monomial k c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X]
          exact ℚ⟮t⟯.mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ t) k)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _)
      commutes' := fun q => Subtype.ext (by
        simp [Polynomial.algebraMap_eq]) }
  letI : Algebra (Polynomial ℚ) ℚ⟮t⟯ := eQ.toRingHom.toAlgebra
  haveI : IsScalarTower (Polynomial ℚ) ℚ⟮t⟯ F₀ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- Each trace(x₁^(i+j)) is integral over ℚ[t], hence lies in ℚ[t].
  have hmem_poly : ∀ u : F₀, IsIntegral (Polynomial ℚ) u →
      ∃ p : Polynomial ℚ, Polynomial.aeval t p = Algebra.trace ℚ⟮t⟯ F₀ u := by
    intro u hu
    have htr_int' : IsIntegral (Polynomial ℚ) (Algebra.trace ℚ⟮t⟯ F₀ u) :=
      Algebra.isIntegral_trace hu
    have hinj : Function.Injective (Polynomial.aeval t : Polynomial ℚ →ₐ[ℚ] F₀) :=
      transcendental_iff_injective.mp hm.transcendental
    -- Identify ℚ⟮t⟯ with FractionRing (Polynomial ℚ) via eQ.
    haveI : FaithfulSMul (Polynomial ℚ) ℚ⟮t⟯ :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr fun a b hab => hinj (congrArg Subtype.val hab)
    haveI : IsFractionRing (Polynomial ℚ) ℚ⟮t⟯ :=
      IsFractionRing.of_field (Polynomial ℚ) ℚ⟮t⟯ fun z => by
        obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ z.val).mp z.property
        exact ⟨p, q, Subtype.ext hpq⟩
    obtain ⟨p, hp⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Polynomial ℚ) (K := ℚ⟮t⟯)).mp htr_int'
    exact ⟨p, congrArg Subtype.val hp⟩
  have hM_exists : ∀ i j : Fin d, ∃ p : Polynomial ℚ,
      Polynomial.aeval t p = Algebra.trace ℚ⟮t⟯ F₀ (b i * b j) := fun i j =>
    hmem_poly (b i * b j) (by rw [hb_apply, hb_apply]; exact (hint.pow i.val).mul (hint.pow j.val))
  choose M hM using hM_exists
  let Mmat : Matrix (Fin d) (Fin d) (Polynomial ℚ) := M
  let Δ₀ : Polynomial ℚ := Mmat.det
  have hΔ_eq : algebraMap ℚ⟮t⟯ F₀ ⟨Polynomial.aeval t Δ₀, by
      induction Δ₀ using Polynomial.induction_on' with
      | add a b ha hb => simp only [map_add]; exact ℚ⟮t⟯.add_mem ha hb
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X]
        exact ℚ⟮t⟯.mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ t) k)⟩ =
      Algebra.discr ℚ⟮t⟯ b := by
    rw [Algebra.discr_def]
    change (Polynomial.aeval t).toRingHom Mmat.det = (algebraMap ℚ⟮t⟯ F₀) (Algebra.traceMatrix ℚ⟮t⟯ b).det
    rw [RingHom.map_det (Polynomial.aeval t).toRingHom Mmat, RingHom.map_det (algebraMap ℚ⟮t⟯ F₀)]
    congr 1; ext i j
    exact hM i j
  have hΔ_ne : Δ₀ ≠ 0 := by
    intro h0
    have hdet0 : Algebra.discr ℚ⟮t⟯ b = 0 :=
      (algebraMap ℚ⟮t⟯ F₀).injective (by
        have h1 : algebraMap ℚ⟮t⟯ F₀ (Algebra.discr ℚ⟮t⟯ b) = algebraMap ℚ⟮t⟯ F₀ ⟨Polynomial.aeval t Δ₀, _⟩ := hΔ_eq.symm
        rw [h1]; simp [h0])
    have hnd := traceForm_nondegenerate ℚ⟮t⟯ F₀
    have htr_det : (Algebra.traceMatrix ℚ⟮t⟯ b).det ≠ 0 := by
      intro hd0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
      let x : F₀ := ∑ j, v j • b j
      have hx0 : x = 0 := hnd.1 x fun y => by
        obtain ⟨w, rfl⟩ := b.equivFun.symm.surjective y
        have hrow : ∀ i : Fin d, ∑ j : Fin d, v j * Algebra.trace ℚ⟮t⟯ F₀ (b j * b i) = 0 := by
          intro i
          have h0i : (Algebra.traceMatrix ℚ⟮t⟯ b).mulVec v i = 0 := congrFun hv0 i
          change ∑ j : Fin d, Algebra.trace ℚ⟮t⟯ F₀ (b i * b j) * v j = 0 at h0i
          rw [← h0i]; refine Finset.sum_congr rfl fun j _ => by rw [mul_comm (v j), mul_comm (b j)]
        have hxy : x * b.equivFun.symm w = ∑ i : Fin d, ∑ j : Fin d, (w i * v j) • (b j * b i) := by
          dsimp only [x]; rw [Basis.equivFun_symm_apply, Finset.sum_mul]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm (v j) (w i)]
        change Algebra.trace ℚ⟮t⟯ F₀ (x * b.equivFun.symm w) = 0
        rw [hxy, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_sum]
        have : ∑ j : Fin d, Algebra.trace ℚ⟮t⟯ F₀ ((w i * v j) • (b j * b i)) =
            w i * ∑ j : Fin d, v j * Algebra.trace ℚ⟮t⟯ F₀ (b j * b i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
            rw [map_smul, smul_eq_mul, mul_assoc]
        rw [this, hrow i, mul_zero]
      have := b.equivFun.symm.injective (show b.equivFun.symm v = b.equivFun.symm 0 by simpa [x] using hx0)
      exact hv_ne this
    exact htr_det (by rwa [Algebra.discr_def] at hdet0)
  let M_deg : ℕ := Finset.univ.sup fun j : Fin d => Finset.univ.sup fun i : Fin d => (Mmat.adjugate j i).natDegree
  have hsolve : ∀ (z : F₀) (c : Fin d → Polynomial ℚ),
      (∀ j, Polynomial.aeval t (c j) = Algebra.trace ℚ⟮t⟯ F₀ (z * x₁ ^ j.val)) →
      let coeff : Fin d → Polynomial ℚ := fun j => ∑ i : Fin d, Mmat.adjugate j i * c i
      Polynomial.aeval t Δ₀ * z = ∑ j : Fin d, Polynomial.aeval t (coeff j) * x₁ ^ j.val ∧
      ∀ j, (coeff j).natDegree ≤ M_deg + Finset.univ.sup (fun i => (c i).natDegree) := by
    intro z c hc coeff
    refine ⟨?_, ?_⟩
    · let a : Fin d → ℚ⟮t⟯ := b.equivFun z
      have hz_eq : z = ∑ k : Fin d, (a k : F₀) * b k := by
        simpa [a, Algebra.smul_def] using (b.sum_equivFun z).symm
      have hc_eq (i : Fin d) : Polynomial.aeval t (c i) = ∑ k : Fin d, (a k : F₀) * Polynomial.aeval t (Mmat i k) := by
        rw [hc i, ← hb_apply i, hz_eq, Finset.sum_mul, map_sum]
        change algebraMap ℚ⟮t⟯ F₀ (∑ k : Fin d, Algebra.trace ℚ⟮t⟯ F₀ ((a k : F₀) * b k * b i)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hrew : (a k : F₀) * b k * b i = a k • (b i * b k) := by
          change (a k : F₀) * b k * b i = (a k : F₀) * (b i * b k); ring
        rw [hrew, map_smul, smul_eq_mul, map_mul]
        change (a k : F₀) * ((Algebra.trace ℚ⟮t⟯ F₀) (b i * b k) : F₀) = _
        rw [hM i k]
      have hmul : ∑ j : Fin d, Polynomial.aeval t (coeff j) * x₁ ^ j.val =
          ∑ k : Fin d, (a k : F₀) * (∑ j : Fin d,
            (∑ i : Fin d, Polynomial.aeval t (Mmat.adjugate j i) * Polynomial.aeval t (Mmat i k)) * b j) := by
        simp only [coeff, map_sum, map_mul, Finset.sum_mul, hc_eq, hb_apply, Finset.mul_sum]
        calc ∑ j, ∑ i, ∑ k, Polynomial.aeval t (Mmat.adjugate j i) * ((a k : F₀) * Polynomial.aeval t (Mmat i k)) * x₁ ^ j.val
            = ∑ k, ∑ j, ∑ i, (a k : F₀) * (Polynomial.aeval t (Mmat.adjugate j i) * Polynomial.aeval t (Mmat i k) * x₁ ^ j.val) := by
                rw [Finset.sum_comm]
                conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
          _ = _ := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
                exact rfl
      rw [hmul, hz_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hadj : ∀ j k : Fin d,
          ∑ i : Fin d, Polynomial.aeval t (Mmat.adjugate j i) * Polynomial.aeval t (Mmat i k) =
            if j = k then Polynomial.aeval t Δ₀ else 0 := by
        intro j k
        have h1 := congrFun (congrFun Mmat.adjugate_mul j) k
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero] at h1
        have := congrArg (Polynomial.aeval t) h1
        simpa [map_sum, map_mul, apply_ite] using this
      simp only [hadj, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · intro j
      dsimp only [coeff]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ?_ ?_)
      · exact le_trans (Finset.le_sup (f := fun i => (Mmat.adjugate j i).natDegree) (Finset.mem_univ i))
          (Finset.le_sup (f := fun j => Finset.univ.sup fun i => (Mmat.adjugate j i).natDegree) (Finset.mem_univ j))
      · exact Finset.le_sup (f := fun i => (c i).natDegree) (Finset.mem_univ i)
  refine ⟨Δ₀, M_deg, hΔ_ne, ?_, fun z c hc => ⟨fun j => ∑ i : Fin d, Mmat.adjugate j i * c i, hsolve z c hc⟩⟩
  intro z hz
  have hce : ∀ j : Fin d, ∃ p : Polynomial ℚ,
      Polynomial.aeval t p = Algebra.trace ℚ⟮t⟯ F₀ (z * x₁ ^ j.val) :=
    fun j => hmem_poly (z * x₁ ^ j.val) (hz.mul (hint.pow j.val))
  choose c hc using hce
  let coeff (j : Fin d) : Polynomial ℚ := ∑ i : Fin d, Mmat.adjugate j i * c i
  have hcoeff : Polynomial.aeval t Δ₀ * z = ∑ j : Fin d, Polynomial.aeval t (coeff j) * x₁ ^ j.val :=
    (hsolve z c hc).1
  rw [show Polynomial.aeval t Δ₀ * z = ∑ j : Fin d, Polynomial.aeval t (coeff j) * x₁ ^ j.val from hcoeff]
  refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (⟨(1 : Fin 2), rfl⟩ : x₁ ∈ Set.range ![t, x₁])) j.val)
  induction coeff j using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add]; exact Subalgebra.add_mem _ ha hb
  | monomial k q =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (⟨(0 : Fin 2), rfl⟩ : t ∈ Set.range ![t, x₁])) k)

end Conjectures.CenterManuscripts.NodeAlg
