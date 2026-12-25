import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.ConductorIso

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve WithZero

/-- Helper: `eval (algebraMap ℚ K ∘ x) (map (algebraMap ℚ K) d) = algebraMap ℚ K (eval x d)`. -/
private lemma eval_map_rat_K {m : ℕ} (d : MvPolynomial (Fin m) ℚ) (x : Fin m → ℚ) :
    MvPolynomial.eval (fun i => algebraMap ℚ K (x i)) (MvPolynomial.map (algebraMap ℚ K) d) =
      algebraMap ℚ K (MvPolynomial.eval x d) := by
  induction d using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => rw [map_add, eval_add, eval_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, eval_mul, eval_mul, map_mul, map_X, eval_X, eval_X, hp]

/-- Helper: a linear form `∑ i, C (c i) * X (f i)` with injective `f` and some `c i₀ ≠ 0` is nonzero. -/
private lemma linear_form_ne_zero {m n : ℕ} {c : Fin n → K} {f : Fin n → Fin m}
    (hf : Function.Injective f) {i₀ : Fin n} (hc₀ : c i₀ ≠ 0) :
    (∑ i : Fin n, MvPolynomial.C (c i) * (MvPolynomial.X (f i) : MvPolynomial (Fin m) K)) ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin m) K => p.coeff (Finsupp.single (f i₀) 1)) h0
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
  rw [Finset.sum_eq_single i₀ (fun i _ hne => by
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
    rw [if_neg (fun he => hne (hf (by
      have := congrArg (fun g : Fin m →₀ ℕ => g (f i)) he
      by_contra hfi
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hfi] at this; omega))),
      mul_zero]) (fun hn => (hn (Finset.mem_univ _)).elim)] at hc
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', if_pos rfl, mul_one] at hc
  exact hc₀ hc

/-- Helper: evaluate a monic generic bivariate polynomial of degree `≤ d`. -/
private lemma map_generic_poly_eq {R : Type} [CommRing R] {ι : Type}
    (ev : MvPolynomial ι R →+* K) (d : ℕ) (S : Finset (Fin 2 →₀ ℕ))
    (hS : ∀ s, s ∈ S ↔ s 0 + s 1 ≤ d ∧ s ≠ Finsupp.single (1 : Fin 2) d)
    (idx : S → ι) (w : MvPolynomial (Fin 2) K)
    (hw_deg : w.totalDegree ≤ d)
    (hw_lead : w.coeff (Finsupp.single (1 : Fin 2) d) = 1)
    (hev_idx : ∀ s : S, ev (MvPolynomial.X (idx s)) = w.coeff s.val) :
    MvPolynomial.map ev
      (MvPolynomial.X 1 ^ d + ∑ s : S, MvPolynomial.C (MvPolynomial.X (idx s) : MvPolynomial ι R) *
        MvPolynomial.monomial s.val 1) = w := by
  classical
  rw [map_add, map_pow, map_X, map_sum]
  apply MvPolynomial.ext; intro s
  rw [MvPolynomial.coeff_add, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_sum]
  by_cases hs : s = Finsupp.single (1 : Fin 2) d
  · subst hs
    rw [if_pos rfl, Finset.sum_eq_zero fun t _ => by
      rw [map_mul, map_C, map_monomial, map_one, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial, if_neg ((hS t.val).mp t.property).2], add_zero, hw_lead]
  · rw [if_neg (Ne.symm hs), zero_add]
    by_cases hle : s 0 + s 1 ≤ d
    · have hmem : s ∈ S := (hS s).mpr ⟨hle, hs⟩
      rw [Finset.sum_eq_single (⟨s, hmem⟩ : S)
        (fun t _ hne => by
          rw [map_mul, map_C, map_monomial, map_one, MvPolynomial.C_mul_monomial, mul_one,
            MvPolynomial.coeff_monomial, if_neg (fun h => hne (Subtype.ext h))])
        (fun hn => (hn (Finset.mem_univ _)).elim),
        map_mul, map_C, map_monomial, map_one, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial, if_pos rfl]
      exact hev_idx ⟨s, hmem⟩
    · rw [Finset.sum_eq_zero fun t _ => by
        rw [map_mul, map_C, map_monomial, map_one, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.coeff_monomial,
          if_neg (fun h => hle (by rw [← h]; exact ((hS t.val).mp t.property).1))]]
      symm; by_contra hne
      have hmem : s ∈ w.support := MvPolynomial.mem_support_iff.mpr hne
      have hd := (MvPolynomial.le_totalDegree hmem).trans hw_deg
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hd
      exact hle hd

/-- Generic absolute irreducibility locus: given `g_R ∈ R[X₀, X₁]` (with `R = ℚ[a, b]`)
of total degree `≤ n` whose `X₁^n` coefficient is a nonzero `d₀ ∈ R` (independent of `X₀`)
and which is irreducible over `L' = AlgebraicClosure (FractionRing K[a, b])`, there exists
a nonzero `b_irr ∈ K[a, b]` such that every specialization `x : Fin m → ℚ` avoiding `d₀`
and `b_irr` yields an irreducible polynomial over `K`. -/
lemma exists_b_irr {m n : ℕ} (hn : 1 ≤ n)
    (g_R : MvPolynomial (Fin 2) (MvPolynomial (Fin m) ℚ))
    (d₀ : MvPolynomial (Fin m) ℚ) (hd₀_ne : d₀ ≠ 0)
    (hg_tot : ∀ s ∈ g_R.support, s 0 + s 1 ≤ n)
    (hg_lead : g_R.coeff (Finsupp.single (1 : Fin 2) n) = d₀)
    (hg_irr : Irreducible (MvPolynomial.map
      (algebraMap (MvPolynomial (Fin m) K)
        (AlgebraicClosure (FractionRing (MvPolynomial (Fin m) K))))
      (MvPolynomial.map (MvPolynomial.map (algebraMap ℚ K)) g_R))) :
    ∃ b_irr : MvPolynomial (Fin m) K, b_irr ≠ 0 ∧
      ∀ x : Fin m → ℚ,
        MvPolynomial.eval x d₀ ≠ 0 →
        MvPolynomial.eval (fun i => algebraMap ℚ K (x i)) b_irr ≠ 0 →
        Irreducible (MvPolynomial.map (MvPolynomial.eval (fun i => algebraMap ℚ K (x i)))
          (MvPolynomial.map (MvPolynomial.map (algebraMap ℚ K)) g_R)) := by
  classical
  let R_K := MvPolynomial (Fin m) K
  let F_K := FractionRing R_K
  let L' := AlgebraicClosure F_K
  let g_K : MvPolynomial (Fin 2) R_K := MvPolynomial.map (MvPolynomial.map (algebraMap ℚ K)) g_R
  let d₀_K : R_K := MvPolynomial.map (algebraMap ℚ K) d₀
  have hd₀_K_ne : d₀_K ≠ 0 := by
    have h := (MvPolynomial.map_injective _ (algebraMap ℚ K).injective).ne hd₀_ne
    rwa [map_zero] at h
  have hg_K_tot : ∀ s ∈ g_K.support, s 0 + s 1 ≤ n := fun s hs =>
    hg_tot s (by
      rw [MvPolynomial.mem_support_iff] at hs ⊢
      intro hz; apply hs; simp [g_K, coeff_map, hz])
  have hg_K_lead : g_K.coeff (Finsupp.single (1 : Fin 2) n) = d₀_K := by
    simp [g_K, d₀_K, coeff_map, hg_lead]
  have hfactor_k : ∀ k ∈ Finset.Ico 1 n, ∃ b_k : R_K, b_k ≠ 0 ∧
      ∀ x : Fin m → ℚ,
        let xK : Fin m → K := fun i => algebraMap ℚ K (x i)
        MvPolynomial.eval x d₀ ≠ 0 →
        MvPolynomial.eval xK b_k ≠ 0 →
        ∀ u v : MvPolynomial (Fin 2) K,
          u.totalDegree = k →
          MvPolynomial.map (MvPolynomial.eval xK) g_K ≠ u * v := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkn : k < n := (Finset.mem_Ico.mp hk).2
    let mkSet (d : ℕ) : Finset (Fin 2 →₀ ℕ) :=
      ((Finset.range (d + 1) ×ˢ Finset.range (d + 1)).image
        (fun ab => Finsupp.single (0 : Fin 2) ab.1 + Finsupp.single 1 ab.2)).filter
        (fun s => s 0 + s 1 ≤ d ∧ s ≠ Finsupp.single (1 : Fin 2) d)
    have hmem_mk (d : ℕ) (s : Fin 2 →₀ ℕ) :
        s ∈ mkSet d ↔ s 0 + s 1 ≤ d ∧ s ≠ Finsupp.single (1 : Fin 2) d := by
      simp only [mkSet, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range]
      constructor
      · exact fun h => h.2
      · rintro ⟨hle, hne⟩
        refine ⟨⟨(s 0, s 1), ⟨by omega, by omega⟩, ?_⟩, hle, hne⟩
        ext i; fin_cases i <;> simp
    let S_u := mkSet k
    let S_v := mkSet (n - k)
    let ι := S_u ⊕ S_v
    let BR := MvPolynomial ι R_K
    let BF := MvPolynomial ι F_K
    let U_R : MvPolynomial (Fin 2) BR :=
      X 1 ^ k + ∑ s : S_u, C (X (Sum.inl s)) * monomial s.val 1
    let V_R : MvPolynomial (Fin 2) BR :=
      X 1 ^ (n - k) + ∑ s : S_v, C (X (Sum.inr s)) * monomial s.val 1
    let Δ_R : MvPolynomial (Fin 2) BR :=
      C (C d₀_K) * U_R * V_R - MvPolynomial.map C g_K
    let mapRF : BR →+* BF := MvPolynomial.map (algebraMap R_K F_K)
    let Δ_F : MvPolynomial (Fin 2) BF := MvPolynomial.map mapRF Δ_R
    let I_k : Ideal BF := Ideal.span (Δ_F.coeff '' (Δ_F.support : Set (Fin 2 →₀ ℕ)))
    have hI_top : I_k = ⊤ := by
      by_contra hne
      obtain ⟨φ, hφ⟩ := IsAlgClosed.exists_algHom_le_ker F_K L' hne
      have hΔ0 : MvPolynomial.map φ.toRingHom Δ_F = 0 := by
        apply MvPolynomial.ext; intro s
        rw [coeff_map]
        change φ (Δ_F.coeff s) = 0
        by_cases hs : s ∈ Δ_F.support
        · exact hφ (Ideal.subset_span ⟨s, hs, rfl⟩)
        · rw [notMem_support_iff.mp hs, map_zero]
      let ψ : BR →+* L' := φ.toRingHom.comp mapRF
      have hcomp_R (r : R_K) : ψ (C r) = algebraMap R_K L' r := by
        change φ (mapRF (C r)) = _
        have : mapRF (C r) = algebraMap F_K BF (algebraMap R_K F_K r) := by
          change MvPolynomial.map (algebraMap R_K F_K) (C r) = C (algebraMap R_K F_K r)
          rw [map_C]
        rw [this, φ.commutes]
        exact (IsScalarTower.algebraMap_apply R_K F_K L' r).symm
      have hfac : MvPolynomial.map (algebraMap R_K L') g_K =
          C (algebraMap R_K L' d₀_K) * MvPolynomial.map ψ U_R * MvPolynomial.map ψ V_R := by
        have h0 : MvPolynomial.map ψ Δ_R = 0 := by
          rw [show ψ = φ.toRingHom.comp mapRF from rfl, ← MvPolynomial.map_map]; exact hΔ0
        dsimp only [Δ_R] at h0
        rw [map_sub, map_mul, map_mul, map_C, hcomp_R, MvPolynomial.map_map] at h0
        have heq_g : MvPolynomial.map (ψ.comp C) g_K = MvPolynomial.map (algebraMap R_K L') g_K := by
          rw [show ψ.comp C = algebraMap R_K L' from RingHom.ext hcomp_R]
        rw [heq_g] at h0
        exact (sub_eq_zero.mp h0).symm
      have hdeg_pos : ∀ (d : ℕ) (hd : 1 ≤ d) (f : (Fin 2 →₀ ℕ) → L'),
          (X 1 ^ d + ∑ s ∈ mkSet d, C (f s) * monomial s 1 : MvPolynomial (Fin 2) L').coeff
            (Finsupp.single (1 : Fin 2) d) = 1 := by
        intro d _ f
        rw [MvPolynomial.coeff_add, X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_zero fun s hs => by
          rw [C_mul_monomial, mul_one, coeff_monomial, ite_eq_right ((hmem_mk d s).mp hs).2]]
        ring
      have hU_nu : ¬ IsUnit (MvPolynomial.map ψ U_R) := by
        intro hu
        have h0 := (isUnit_iff_totalDegree_zero hu.ne_zero).mp hu
        have hc : (MvPolynomial.map ψ U_R).coeff (Finsupp.single (1 : Fin 2) k) = 1 := by
          dsimp only [U_R]; rw [map_add, map_pow, map_X, map_sum]
          let fU : (Fin 2 →₀ ℕ) → L' := fun s =>
            if hs : s ∈ S_u then ψ (X (Sum.inl ⟨s, hs⟩)) else 0
          have : ∑ s : S_u, MvPolynomial.map ψ (C (X (Sum.inl s)) * monomial s.val 1) =
              ∑ s ∈ mkSet k, C (fU s) * monomial s 1 := by
            rw [← Finset.sum_attach (mkSet k)]
            refine Finset.sum_congr rfl fun s _ => by
              rw [map_mul, map_C, map_monomial, map_one]; simp [fU, s.property]
          rw [this]; exact hdeg_pos k hk1 fU
        have hm := le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hc]; exact one_ne_zero))
        simp [h0] at hm; omega
      have hV_nu : ¬ IsUnit (MvPolynomial.map ψ V_R) := by
        intro hu
        have h0 := (isUnit_iff_totalDegree_zero hu.ne_zero).mp hu
        have hc : (MvPolynomial.map ψ V_R).coeff (Finsupp.single (1 : Fin 2) (n - k)) = 1 := by
          dsimp only [V_R]; rw [map_add, map_pow, map_X, map_sum]
          let fV : (Fin 2 →₀ ℕ) → L' := fun s =>
            if hs : s ∈ S_v then ψ (X (Sum.inr ⟨s, hs⟩)) else 0
          have : ∑ s : S_v, MvPolynomial.map ψ (C (X (Sum.inr s)) * monomial s.val 1) =
              ∑ s ∈ mkSet (n - k), C (fV s) * monomial s 1 := by
            rw [← Finset.sum_attach (mkSet (n - k))]
            refine Finset.sum_congr rfl fun s _ => by
              rw [map_mul, map_C, map_monomial, map_one]; simp [fV, s.property]
          rw [this]; exact hdeg_pos (n - k) (by omega) fV
        have hm := le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hc]; exact one_ne_zero))
        rw [h0, Finsupp.sum_single_index (by simp)] at hm
        omega
      rcases hg_irr.isUnit_or_isUnit (by rw [hfac, mul_assoc]) with h1 | h2
      · exact hU_nu (by
          rcases hg_irr.isUnit_or_isUnit hfac with hCU | hV
          · exact isUnit_of_mul_isUnit_right hCU
          · exact (hV_nu hV).elim)
      · exact hV_nu h2
    have h1 : (1 : BF) ∈ I_k := hI_top.symm ▸ trivial
    obtain ⟨t_sub, ht_sub, c_raw, hc_raw⟩ := (Submodule.mem_span_image_iff_exists_fun BF).mp h1
    let c (s : Fin 2 →₀ ℕ) : BF := if hs : s ∈ t_sub then c_raw ⟨s, hs⟩ else 0
    have hc : ∑ s ∈ Δ_F.support, c s * Δ_F.coeff s = 1 := by
      have hsub : t_sub ⊆ Δ_F.support := fun s hs => ht_sub hs
      rw [← Finset.sum_subset hsub (fun s _ hns => by simp [c, hns])]
      rw [← hc_raw, ← Finset.sum_attach t_sub]
      refine Finset.sum_congr rfl fun s _ => by simp [c, s.property, smul_eq_mul]
    -- Clear denominators of all coefficients of all c s (s ∈ Δ_F.support).
    have hden_ex : ∀ (p : BF), ∃ (d : R_K) (q : BR), d ≠ 0 ∧ C (algebraMap R_K F_K d) * p = mapRF q := by
      intro p
      have hcoeff : ∀ t ∈ p.support, ∃ (a b : R_K), b ≠ 0 ∧
          p.coeff t = algebraMap R_K F_K a / algebraMap R_K F_K b := fun t _ => by
        obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R_K) (p.coeff t)
        exact ⟨a, b, nonZeroDivisors.ne_zero hb, hab.symm⟩
      choose a b hb hab using fun t : p.support => hcoeff t.val t.property
      let D : R_K := ∏ t : p.support, b t
      have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => hb t
      let q : BR := ∑ t : p.support, monomial t.val (a t * ∏ t' ∈ Finset.univ.erase t, b t')
      refine ⟨D, q, hD_ne, ?_⟩
      apply MvPolynomial.ext; intro t
      rw [coeff_C_mul, show mapRF q = MvPolynomial.map (algebraMap R_K F_K) q from rfl, coeff_map]
      rw [MvPolynomial.coeff_sum]
      simp only [q, coeff_monomial]
      by_cases ht : t ∈ p.support
      · rw [map_sum, Finset.sum_eq_single (⟨t, ht⟩ : p.support)
          (fun t' _ hne => by rw [if_neg (fun h => hne (Subtype.ext h)), map_zero])
          (fun hn => (hn (Finset.mem_univ _)).elim), if_pos rfl, hab ⟨t, ht⟩]
        have hsplit : D = b ⟨t, ht⟩ * ∏ t' ∈ Finset.univ.erase ⟨t, ht⟩, b t' :=
          (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ _)).symm
        have hb_ne : algebraMap R_K F_K (b ⟨t, ht⟩) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective R_K F_K)).mpr (hb ⟨t, ht⟩)
        rw [hsplit, map_mul, map_mul]; field_simp [hb_ne]
      · rw [map_sum, Finset.sum_eq_zero fun t' _ => by
            rw [if_neg (fun h => ht (by rw [← h]; exact t'.property)), map_zero],
          notMem_support_iff.mp ht, mul_zero]
    choose ds qs hds hqs using fun s : Δ_F.support => hden_ex (c s.val)
    let b_k : R_K := ∏ s : Δ_F.support, ds s
    have hb_k_ne : b_k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hds s
    have hbez : C b_k = ∑ s : Δ_F.support,
        (C (∏ s' ∈ Finset.univ.erase s, ds s') * qs s) * Δ_R.coeff s.val := by
      apply MvPolynomial.map_injective (algebraMap R_K F_K) (IsFractionRing.injective R_K F_K)
      change mapRF (C b_k) = mapRF _
      rw [map_C, show (C (algebraMap R_K F_K b_k) : BF) = C (algebraMap R_K F_K b_k) * 1 by ring,
        ← hc, Finset.mul_sum, map_sum, ← Finset.sum_attach Δ_F.support]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hsplit : b_k = ds s * ∏ s' ∈ Finset.univ.erase s, ds s' :=
        (Finset.mul_prod_erase Finset.univ ds (Finset.mem_univ s)).symm
      rw [map_mul, map_mul, map_C, hsplit, map_mul, C_mul,
        show C (algebraMap R_K F_K (ds s)) * C (algebraMap R_K F_K (∏ s' ∈ Finset.univ.erase s, ds s')) *
            (c s.val * Δ_F.coeff s.val) =
          C (algebraMap R_K F_K (∏ s' ∈ Finset.univ.erase s, ds s')) *
            (C (algebraMap R_K F_K (ds s)) * c s.val) * Δ_F.coeff s.val by ring,
        hqs s, show Δ_F.coeff s.val = mapRF (Δ_R.coeff s.val) by simp [Δ_F, mapRF, coeff_map]]
    refine ⟨b_k, hb_k_ne, fun x hd_ne hbk_ne u v hu_deg hgx_eq => ?_⟩
    let xK : Fin m → K := fun i => algebraMap ℚ K (x i)
    have hev_rat_d0 : MvPolynomial.eval xK d₀_K = algebraMap ℚ K (MvPolynomial.eval x d₀) :=
      eval_map_rat_K d₀ x
    let gx : MvPolynomial (Fin 2) K := MvPolynomial.map (MvPolynomial.eval xK) g_K
    have hgx_lead : gx.coeff (Finsupp.single (1 : Fin 2) n) = algebraMap ℚ K (MvPolynomial.eval x d₀) := by
      rw [show gx = MvPolynomial.map (MvPolynomial.eval xK) g_K from rfl, coeff_map, hg_K_lead, hev_rat_d0]
    have hgx_lead_ne : gx.coeff (Finsupp.single (1 : Fin 2) n) ≠ 0 := by
      rw [hgx_lead]; exact (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hd_ne
    have hgx_tot : gx.totalDegree = n := by
      apply le_antisymm
      · rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun s hs => ?_
        have hs' : s ∈ g_K.support := by
          rw [MvPolynomial.mem_support_iff] at hs ⊢
          intro hz; apply hs; simp [gx, coeff_map, hz]
        have := hg_K_tot s hs'
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      · have := le_totalDegree (MvPolynomial.mem_support_iff.mpr hgx_lead_ne)
        simpa using this
    change gx = u * v at hgx_eq
    have hu0 : u ≠ 0 := fun hz => hgx_lead_ne (by rw [hgx_eq, hz, zero_mul]; simp)
    have hv0 : v ≠ 0 := fun hz => hgx_lead_ne (by rw [hgx_eq, hz, mul_zero]; simp)
    have hv_deg : v.totalDegree = n - k := by
      have := congrArg MvPolynomial.totalDegree hgx_eq
      rw [hgx_tot, totalDegree_mul_of_isDomain hu0 hv0, hu_deg] at this; omega
    have hlead_mul : gx.coeff (Finsupp.single (1 : Fin 2) n) =
        u.coeff (Finsupp.single (1 : Fin 2) k) * v.coeff (Finsupp.single (1 : Fin 2) (n - k)) := by
      rw [hgx_eq, MvPolynomial.coeff_mul]
      rw [Finset.sum_eq_single (Finsupp.single (1 : Fin 2) k, Finsupp.single (1 : Fin 2) (n - k))]
      · rintro ⟨s1, s2⟩ hmem hne
        have hsum : s1 + s2 = Finsupp.single (1 : Fin 2) n := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
        by_cases h1 : s1 ∈ u.support
        · by_cases h2 : s2 ∈ v.support
          · exfalso
            have hd1 := (le_totalDegree h1).trans hu_deg.le
            have hd2 := (le_totalDegree h2).trans hv_deg.le
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hd1 hd2
            have hs0 := congrArg (fun s => s 0) hsum
            have hs1 := congrArg (fun s => s 1) hsum
            simp at hs0 hs1
            apply hne; apply Prod.ext <;> (ext i; fin_cases i <;> simp <;> omega)
          · rw [notMem_support_iff.mp h2, mul_zero]
        · rw [notMem_support_iff.mp h1, zero_mul]
      · intro hns
        exfalso; apply hns; apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
        rw [← Finsupp.single_add, Nat.add_sub_cancel' hkn.le]
    let α := u.coeff (Finsupp.single (1 : Fin 2) k)
    let β := v.coeff (Finsupp.single (1 : Fin 2) (n - k))
    have hα_ne : α ≠ 0 := fun hz => hgx_lead_ne (by rw [hlead_mul]; change α * β = 0; rw [hz, zero_mul])
    have hβ_ne : β ≠ 0 := fun hz => hgx_lead_ne (by rw [hlead_mul]; change α * β = 0; rw [hz, mul_zero])
    let u' : MvPolynomial (Fin 2) K := C α⁻¹ * u
    let v' : MvPolynomial (Fin 2) K := C β⁻¹ * v
    have hfac' : C (algebraMap ℚ K (MvPolynomial.eval x d₀)) * u' * v' = gx := by
      rw [← hgx_lead, hlead_mul, show C (α * β) * (C α⁻¹ * u) * (C β⁻¹ * v) =
        C (α * α⁻¹ * (β * β⁻¹)) * (u * v) by simp only [map_mul]; ring,
        mul_inv_cancel₀ hα_ne, mul_inv_cancel₀ hβ_ne, mul_one, map_one, one_mul, ← hgx_eq]
    let evBR : BR →+* K := eval₂Hom (MvPolynomial.eval xK) fun i => match i with
      | Sum.inl s => u'.coeff s.val
      | Sum.inr s => v'.coeff s.val
    have hevU : MvPolynomial.map evBR U_R = u' :=
      map_generic_poly_eq evBR k S_u (hmem_mk k) Sum.inl u'
        ((totalDegree_mul (C α⁻¹) u).trans (by rw [totalDegree_C, zero_add]; exact hu_deg.le))
        (by rw [coeff_C_mul, inv_mul_cancel₀ hα_ne])
        (fun s => by change MvPolynomial.eval₂ (MvPolynomial.eval xK) _ (X (Sum.inl s)) = _; rw [MvPolynomial.eval₂_X])
    have hevV : MvPolynomial.map evBR V_R = v' :=
      map_generic_poly_eq evBR (n - k) S_v (hmem_mk (n - k)) Sum.inr v'
        ((totalDegree_mul (C β⁻¹) v).trans (by rw [totalDegree_C, zero_add]; exact hv_deg.le))
        (by rw [coeff_C_mul, inv_mul_cancel₀ hβ_ne])
        (fun s => by change MvPolynomial.eval₂ (MvPolynomial.eval xK) _ (X (Sum.inr s)) = _; rw [MvPolynomial.eval₂_X])
    have hevΔ : MvPolynomial.map evBR Δ_R = 0 := by
      dsimp only [Δ_R]
      rw [map_sub, map_mul, map_mul, map_C, hevU, hevV, MvPolynomial.map_map]
      have hd_ev : evBR (C d₀_K) = algebraMap ℚ K (MvPolynomial.eval x d₀) := by
        have h1 : evBR (C d₀_K) = MvPolynomial.eval xK d₀_K := by
          change MvPolynomial.eval₂ (MvPolynomial.eval xK) _ (C d₀_K) = _
          rw [MvPolynomial.eval₂_C]
        exact h1.trans hev_rat_d0
      have hg_ev : MvPolynomial.map (evBR.comp C) g_K = gx := by
        have h1 : evBR.comp C = MvPolynomial.eval xK := RingHom.ext fun r => by
          change MvPolynomial.eval₂ (MvPolynomial.eval xK) _ (C r) = _
          rw [MvPolynomial.eval₂_C]
        rw [h1]
      rw [hd_ev, hg_ev, hfac', sub_self]
    have h0 := congrArg evBR hbez
    rw [show evBR (C b_k) = MvPolynomial.eval xK b_k by
      change MvPolynomial.eval₂ (MvPolynomial.eval xK) _ (C b_k) = _; rw [MvPolynomial.eval₂_C], map_sum] at h0
    have hsum0 : ∑ s : Δ_F.support, evBR ((C (∏ s' ∈ Finset.univ.erase s, ds s') * qs s) * Δ_R.coeff s.val) = 0 :=
      Finset.sum_eq_zero fun s _ => by
        rw [map_mul, show evBR (Δ_R.coeff s.val) = (MvPolynomial.map evBR Δ_R).coeff s.val by rw [coeff_map],
          hevΔ]
        simp [Finsupp.zero_apply]
    exact hbk_ne (h0.trans hsum0)
  choose bk hbk_ne hbk using fun k : Finset.Ico 1 n => hfactor_k k.val k.property
  refine ⟨∏ k : Finset.Ico 1 n, bk k, Finset.prod_ne_zero_iff.mpr fun k _ => hbk_ne k, ?_⟩
  intro x hd_ne hprod_ne
  let xK : Fin m → K := fun i => algebraMap ℚ K (x i)
  let gx : MvPolynomial (Fin 2) K := MvPolynomial.map (MvPolynomial.eval xK) g_K
  have hgx_lead : gx.coeff (Finsupp.single (1 : Fin 2) n) = algebraMap ℚ K (MvPolynomial.eval x d₀) := by
    rw [show gx = MvPolynomial.map (MvPolynomial.eval xK) g_K from rfl, coeff_map, hg_K_lead]
    exact eval_map_rat_K d₀ x
  have hgx_lead_ne : gx.coeff (Finsupp.single (1 : Fin 2) n) ≠ 0 := by
    rw [hgx_lead]; exact (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hd_ne
  have hgx_tot : gx.totalDegree = n := by
    apply le_antisymm
    · rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun s hs => ?_
      have hs' : s ∈ g_K.support := by
        rw [MvPolynomial.mem_support_iff] at hs ⊢
        intro hz; apply hs; simp [gx, coeff_map, hz]
      have := hg_K_tot s hs'
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    · have := le_totalDegree (MvPolynomial.mem_support_iff.mpr hgx_lead_ne)
      simpa using this
  have hgx_ne : gx ≠ 0 := fun hz => hgx_lead_ne (by simp [hz])
  refine ⟨fun hu => ?_, fun u v huv => ?_⟩
  · have h0 := (isUnit_iff_totalDegree_zero hgx_ne).mp hu; omega
  · change gx = u * v at huv
    have hu0 : u ≠ 0 := fun hz => hgx_ne (by rw [huv, hz, zero_mul])
    have hv0 : v ≠ 0 := fun hz => hgx_ne (by rw [huv, hz, mul_zero])
    have hsum := congrArg MvPolynomial.totalDegree huv
    rw [hgx_tot, totalDegree_mul_of_isDomain hu0 hv0] at hsum
    by_cases h0u : u.totalDegree = 0
    · exact Or.inl ((isUnit_iff_totalDegree_zero hu0).mpr h0u)
    · by_cases h0v : v.totalDegree = 0
      · exact Or.inr ((isUnit_iff_totalDegree_zero hv0).mpr h0v)
      · exfalso
        have hk : u.totalDegree ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hbk_nz : MvPolynomial.eval xK (bk ⟨u.totalDegree, hk⟩) ≠ 0 := fun hz =>
          hprod_ne (by
            rw [map_prod]
            exact Finset.prod_eq_zero (Finset.mem_univ ⟨u.totalDegree, hk⟩) hz)
        exact hbk ⟨u.totalDegree, hk⟩ x hd_ne hbk_nz u v rfl huv

/-- Linear independence over `ℚ⟮s⟯` persists over `K⟮j s⟯` under a constant extension. -/
private lemma linearIndependent_adjoin_baseChange {F₀ E_K : Type}
    [Field F₀] [Algebra ℚ F₀] [Field E_K] [Algebra K E_K] [Algebra F₀ E_K]
    (hExtK : IsConstantExtension ℚ F₀ K E_K) {s : F₀}
    (htr_Q : Transcendental ℚ s) (htr_K : Transcendental K (algebraMap F₀ E_K s))
    {dF : ℕ} (bF : Fin dF → F₀) (hbF : LinearIndependent ℚ⟮s⟯ bF) :
    LinearIndependent K⟮algebraMap F₀ E_K s⟯ (fun i : Fin dF => algebraMap F₀ E_K (bF i)) := by
  classical
  letI : Algebra ℚ E_K := ((algebraMap K E_K).comp (algebraMap ℚ K)).toAlgebra
  haveI : IsScalarTower ℚ F₀ E_K :=
    IsScalarTower.of_algebraMap_eq fun q => (hExtK.commutes q).symm
  let j := algebraMap F₀ E_K
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hex_pq : ∀ i : Fin dF, ∃ p q : Polynomial K, q ≠ 0 ∧
      (c i : E_K) = Polynomial.aeval (j s) p / Polynomial.aeval (j s) q := fun i => by
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff K (c i).val).mp (c i).property
    by_cases hq0 : q = 0
    · subst hq0; exact ⟨0, 1, one_ne_zero, by simpa using hpq⟩
    · exact ⟨p, q, hq0, hpq⟩
  choose p q hq_ne hpq using hex_pq
  let Q : Polynomial K := ∏ i : Fin dF, q i
  let r (i : Fin dF) : Polynomial K := p i * ∏ k ∈ Finset.univ.erase i, q k
  have hr_sum : ∑ i : Fin dF, Polynomial.aeval (j s) (r i) * j (bF i) = 0 := by
    have := congrArg (Polynomial.aeval (j s) Q * ·) hc
    simp only [mul_zero, Finset.mul_sum, Algebra.smul_def] at this
    rw [← this]; refine Finset.sum_congr rfl fun i _ => ?_
    change _ = Polynomial.aeval (j s) Q * ((c i : E_K) * j (bF i))
    rw [hpq i, ← mul_assoc]; congr 1
    have hsplit : Polynomial.aeval (j s) Q =
        Polynomial.aeval (j s) (q i) * Polynomial.aeval (j s) (∏ k ∈ Finset.univ.erase i, q k) := by
      dsimp only [Q]; rw [← map_mul, Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)]
    have hqi_ev : Polynomial.aeval (j s) (q i) ≠ 0 := fun hz =>
      hq_ne i (transcendental_iff_injective.mp htr_K (hz.trans (map_zero _).symm))
    rw [hsplit]; dsimp only [r]; rw [map_mul]; field_simp [hqi_ev]
  obtain ⟨ιBK, ⟨BK⟩⟩ := Module.Basis.exists_basis ℚ K
  let S : Finset (Fin dF × ℕ) := Finset.univ.biUnion fun i => ((r i).support.image (i, ·))
  let M_idx : Finset ιBK := S.biUnion fun im => (BK.repr ((r im.1).coeff im.2)).support
  let c_r (i : Fin dF) (m : ℕ) (α : ιBK) : ℚ := BK.repr ((r i).coeff m) α
  have hrep (i : Fin dF) (m : ℕ) (hm : m ∈ (r i).support) :
      (r i).coeff m = ∑ α ∈ M_idx, c_r i m α • BK α := by
    have hsub : (BK.repr ((r i).coeff m)).support ⊆ M_idx := fun α hα =>
      Finset.mem_biUnion.mpr ⟨(i, m),
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hm⟩, hα⟩
    have h1 := (BK.linearCombination_repr ((r i).coeff m)).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
    rw [Finset.sum_subset hsub (fun α _ hna => by simp [Finsupp.notMem_support_iff.mp hna])] at h1
    exact h1
  let μ := AlgHom.liftEquiv ℚ K F₀ E_K (IsScalarTower.toAlgHom ℚ F₀ E_K)
  have hμ_inj : Function.Injective μ :=
    (RingHom.injective_iff_ker_eq_bot μ).2 (hExtK.ker_liftEquiv K (j := .id ℚ F₀) fun _ _ => id)
  have hdecomp : ∑ α ∈ M_idx, algebraMap K E_K (BK α) *
      j (∑ i : Fin dF, Polynomial.aeval s (∑ m ∈ (r i).support,
        Polynomial.C (c_r i m α) * Polynomial.X ^ m) * bF i) = 0 := by
    rw [← hr_sum]
    have hinner (i : Fin dF) : Polynomial.aeval (j s) (r i) =
        ∑ α ∈ M_idx, algebraMap K E_K (BK α) *
          j (Polynomial.aeval s (∑ m ∈ (r i).support,
            Polynomial.C (c_r i m α) * Polynomial.X ^ m)) := by
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow (r i)]
      simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      calc ∑ m ∈ (r i).support, algebraMap K E_K ((r i).coeff m) * j s ^ m
          = ∑ m ∈ (r i).support, (∑ α ∈ M_idx, algebraMap K E_K (c_r i m α • BK α)) * j s ^ m := by
              refine Finset.sum_congr rfl fun m hm => ?_
              rw [hrep i m hm, map_sum]
        _ = _ := by
              simp only [Finset.sum_mul, map_sum, map_mul, map_pow, Polynomial.aeval_C,
                Polynomial.aeval_X, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => ?_
              rw [Algebra.smul_def, map_mul, hExtK.commutes]; ring
    simp_rw [hinner, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
  have htmul0 : ∑ α : M_idx, BK α.val ⊗ₜ[ℚ]
      (∑ i : Fin dF, Polynomial.aeval s (∑ m ∈ (r i).support,
        Polynomial.C (c_r i m α.val) * Polynomial.X ^ m) * bF i) = 0 := by
    apply hμ_inj; rw [map_zero, map_sum, ← hdecomp, ← Finset.sum_attach M_idx]
    refine Finset.sum_congr rfl fun α _ => by simp [μ, Algebra.smul_def, c_r, j]
  have hcomp0 : ∀ α ∈ M_idx, ∑ i : Fin dF, Polynomial.aeval s (∑ m ∈ (r i).support,
      Polynomial.C (c_r i m α) * Polynomial.X ^ m) * bF i = 0 := fun α hα => by
    let ψ : TensorProduct ℚ K F₀ →ₗ[ℚ] F₀ :=
      (TensorProduct.lid ℚ F₀).toLinearMap.comp ((BK.coord α).rTensor F₀)
    have hψ := congrArg ψ htmul0; rw [map_zero, map_sum] at hψ
    rw [← hψ, Finset.sum_eq_single (⟨α, hα⟩ : M_idx)]
    · simp [ψ, Module.Basis.coord_apply, BK.repr_self, c_r]
    · intro β _ hne; simp [ψ, Module.Basis.coord_apply, BK.repr_self, show β.val ≠ α from fun h => hne (Subtype.ext h)]
    · intro hn; exact (hn (Finset.mem_univ _)).elim
  intro i
  have hri0 : r i = 0 := Polynomial.ext fun m => by
    by_cases hm_s : m ∈ (r i).support
    · have hzero_α : ∀ α ∈ M_idx, c_r i m α = 0 := fun α hα => by
        have hmem_s (i' : Fin dF) : Polynomial.aeval s (∑ m' ∈ (r i').support,
            Polynomial.C (c_r i' m' α) * Polynomial.X ^ m') ∈ ℚ⟮s⟯ := by
          rw [map_sum]; refine ℚ⟮s⟯.sum_mem fun m' _ => ?_
          rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
          exact ℚ⟮s⟯.mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ s) m')
        have hci := Fintype.linearIndependent_iff.mp hbF
          (fun i' : Fin dF => ⟨_, hmem_s i'⟩) (by simpa [Algebra.smul_def] using hcomp0 α hα) i
        have hpoly0 : ∑ m' ∈ (r i).support, Polynomial.C (c_r i m' α) * Polynomial.X ^ m' = 0 :=
          transcendental_iff_injective.mp htr_Q (by simpa using congrArg Subtype.val hci)
        have := congrArg (fun p : Polynomial ℚ => p.coeff m) hpoly0
        rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at this
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
        rw [Finset.sum_eq_single m (fun b _ hbm => by simp [Ne.symm hbm]) (fun hn => (hn hm_s).elim)] at this
        simpa using this
      have hrep0 : BK.repr ((r i).coeff m) = 0 := Finsupp.ext fun α => by
        by_cases hα : α ∈ M_idx
        · exact hzero_α α hα
        · exact Finsupp.notMem_support_iff.mp fun hmem =>
            hα (Finset.mem_biUnion.mpr ⟨(i, m), Finset.mem_biUnion.mpr
              ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hm_s⟩, hmem⟩)
      exact BK.repr.map_eq_zero_iff.mp hrep0
    · exact Polynomial.notMem_support_iff.mp hm_s
  have hpi0 : p i = 0 := (mul_eq_zero.mp hri0).resolve_right
    (Finset.prod_ne_zero_iff.mpr fun k _ => hq_ne k)
  exact Subtype.ext (by change (c i : E_K) = 0; rw [hpq i, hpi0, map_zero, zero_div])

/-- For a plane model `F₀ = ℚ⟮x₀, x₁⟯` and any transcendental `s₁ ∈ F₀`, `F₀` is finite over `ℚ⟮s₁⟯`. -/
private lemma finiteDimensional_adjoin_of_planeModel {F₀ : Type} [Field F₀] [Algebra ℚ F₀]
    [IsFunctionField ℚ F₀] {f : MvPolynomial (Fin 2) ℚ} {x₀ x₁ s₁ : F₀}
    (hm₀ : IsPlaneModel f x₀ x₁) (htr_s1Q : Transcendental ℚ s₁) :
    FiniteDimensional ℚ⟮s₁⟯ F₀ := by
  classical
  have h1 : IsAlgebraic ℚ⟮s₁⟯ x₀ := by
    haveI : FiniteDimensional ℚ⟮x₀⟯ F₀ := hm₀.finiteDimensional
    obtain ⟨P, hP0, hPev⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ⟮x₀⟯) s₁
    have hex_ab : ∀ i : P.support, ∃ a b : Polynomial ℚ, b ≠ 0 ∧
        (P.coeff i.val : F₀) = Polynomial.aeval x₀ a / Polynomial.aeval x₀ b := fun i => by
      obtain ⟨a, b, hab⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ (P.coeff i.val).val).mp (P.coeff i.val).property
      by_cases hb0 : b = 0
      · subst hb0; exact ⟨0, 1, one_ne_zero, by simpa using hab⟩
      · exact ⟨a, b, hb0, hab⟩
    choose a b hb_ne hab using hex_ab
    let Q : Polynomial ℚ := ∏ i : P.support, b i
    let r (i : P.support) : Polynomial ℚ := a i * ∏ k ∈ Finset.univ.erase i, b k
    have hrel : ∑ i : P.support, Polynomial.aeval x₀ (r i) * s₁ ^ i.val = 0 := by
      have h0 : Polynomial.aeval x₀ Q * (∑ i ∈ P.support, (P.coeff i : F₀) * s₁ ^ i) = 0 := by
        have := hPev
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum] at this
        simpa [Algebra.smul_def] using congrArg (Polynomial.aeval x₀ Q * ·) this
      rw [← h0, Finset.mul_sum, ← Finset.sum_attach P.support]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hab i, ← mul_assoc]; congr 1
      have hsplit : Polynomial.aeval x₀ Q =
          Polynomial.aeval x₀ (b i) * Polynomial.aeval x₀ (∏ k ∈ Finset.univ.erase i, b k) := by
        dsimp only [Q]; rw [← map_mul, Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)]
      have hb_ev : Polynomial.aeval x₀ (b i) ≠ 0 := fun hz =>
        hb_ne i (transcendental_iff_injective.mp hm₀.transcendental (hz.trans (map_zero _).symm))
      rw [hsplit]; dsimp only [r]; rw [map_mul]; field_simp [hb_ev]
    let s₁E : ℚ⟮s₁⟯ := ⟨s₁, IntermediateField.mem_adjoin_simple_self ℚ s₁⟩
    let G : Polynomial ℚ⟮s₁⟯ :=
      ∑ i : P.support, Polynomial.C (s₁E ^ i.val) * (r i).map (algebraMap ℚ ℚ⟮s₁⟯)
    refine ⟨G, ?_, ?_⟩
    · obtain ⟨i₀, hi₀⟩ : P.support.Nonempty := Polynomial.support_nonempty.mpr hP0
      have hc₀ : P.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀
      have ha₀ : a ⟨i₀, hi₀⟩ ≠ 0 := fun hz => hc₀ (Subtype.ext (by
        change (P.coeff i₀ : F₀) = 0; rw [hab ⟨i₀, hi₀⟩, hz, map_zero, zero_div]))
      have hr₀ : r ⟨i₀, hi₀⟩ ≠ 0 := mul_ne_zero ha₀
        (Finset.prod_ne_zero_iff.mpr fun k _ => hb_ne k)
      obtain ⟨m, hm⟩ := Polynomial.support_nonempty.mpr hr₀
      have hm_ne : (r ⟨i₀, hi₀⟩).coeff m ≠ 0 := Polynomial.mem_support_iff.mp hm
      intro hG0
      have hcm : (G.coeff m : F₀) = 0 := by
        have := congrArg (fun p : Polynomial ℚ⟮s₁⟯ => (p.coeff m : F₀)) hG0
        simpa using this
      let qm : Polynomial ℚ := ∑ i : P.support, Polynomial.C ((r i).coeff m) * Polynomial.X ^ i.val
      have hqm_ev : Polynomial.aeval s₁ qm = 0 := by
        rw [← hcm]; dsimp only [G, qm]
        rw [← Polynomial.lcoeff_apply, map_sum, map_sum]
        change ∑ i : P.support, _ = (ℚ⟮s₁⟯.val.toAddMonoidHom) (∑ i : P.support, _)
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_map,
          map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        change algebraMap ℚ F₀ ((r i).coeff m) * s₁ ^ i.val = ℚ⟮s₁⟯.val (s₁E ^ i.val * algebraMap ℚ ℚ⟮s₁⟯ ((r i).coeff m))
        have hq : ℚ⟮s₁⟯.val (algebraMap ℚ ℚ⟮s₁⟯ ((r i).coeff m)) =
            algebraMap ℚ F₀ ((r i).coeff m) := by
          have hqr : (r i).coeff m = (((r i).coeff m).num : ℚ) / (((r i).coeff m).den : ℚ) :=
            (Rat.num_div_den _).symm
          rw [hqr, map_div₀, map_div₀, map_div₀, map_intCast, map_intCast, map_intCast,
            map_natCast, map_natCast, map_natCast]
        rw [map_mul, map_pow, show ℚ⟮s₁⟯.val s₁E = s₁ from rfl, hq]
        exact mul_comm _ _
      have hqm0 : qm = 0 := transcendental_iff_injective.mp htr_s1Q (hqm_ev.trans (map_zero _).symm)
      have := congrArg (fun p : Polynomial ℚ => p.coeff i₀) hqm0
      rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at this
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      rw [Finset.sum_eq_single ⟨i₀, hi₀⟩ (fun i _ hne => by
        have : i₀ ≠ i.val := fun he => hne (Subtype.ext he.symm)
        simp [this]) (fun hn => (hn (Finset.mem_univ _)).elim)] at this
      exact hm_ne (by simpa using this)
    · dsimp only [G]
      rw [map_sum, ← hrel]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap ℚ⟮s₁⟯ F₀).comp (algebraMap ℚ ℚ⟮s₁⟯) = algebraMap ℚ F₀ :=
        RingHom.ext fun q => (IsScalarTower.algebraMap_apply ℚ ℚ⟮s₁⟯ F₀ q).symm
      rw [hcomp, ← Polynomial.aeval_def, mul_comm]; rfl
  have htop_eq : ℚ⟮s₁⟯⟮x₀, x₁⟯ = ⊤ := by
    apply top_unique; intro z _
    have hz : z ∈ ℚ⟮x₀, x₁⟯ := by rw [hm₀.adjoin_eq_top]; trivial
    have hsub : ℚ⟮x₀, x₁⟯ ≤ (ℚ⟮s₁⟯⟮x₀, x₁⟯).restrictScalars ℚ := by
      rw [adjoin_le_iff]; rintro u (rfl | rfl)
      · exact subset_adjoin _ _ (Or.inl rfl)
      · exact subset_adjoin _ _ (Or.inr rfl)
    exact hsub hz
  let K2 : IntermediateField ℚ⟮s₁⟯ F₀ := ℚ⟮s₁⟯⟮x₀⟯
  haveI : FiniteDimensional ℚ⟮s₁⟯ K2 := IntermediateField.adjoin.finiteDimensional h1.isIntegral
  have hx1_int : IsIntegral K2 x₁ := by
    haveI : FiniteDimensional ℚ⟮x₀⟯ F₀ := hm₀.finiteDimensional
    obtain ⟨p, hp_mon, hp_ev⟩ := Algebra.IsIntegral.isIntegral (R := ℚ⟮x₀⟯) x₁
    have hsub0 : ℚ⟮x₀⟯ ≤ K2.restrictScalars ℚ :=
      adjoin_le_iff.mpr (by rintro _ rfl; exact subset_adjoin _ _ rfl)
    let inc : ℚ⟮x₀⟯ →+* K2 :=
      { toFun := fun w => ⟨w.val, hsub0 w.property⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨p.map inc, hp_mon.map inc, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap K2 F₀).comp inc = algebraMap ℚ⟮x₀⟯ F₀ :=
      RingHom.ext fun _ => rfl
    rw [hcomp]; exact hp_ev
  let K3 : IntermediateField K2 F₀ := K2⟮x₁⟯
  haveI : FiniteDimensional K2 K3 := IntermediateField.adjoin.finiteDimensional hx1_int
  have hK3_top : ∀ z : F₀, z ∈ K3 := fun z => by
    have hz : z ∈ ℚ⟮x₀, x₁⟯ := by rw [hm₀.adjoin_eq_top]; trivial
    have hsub : ℚ⟮x₀, x₁⟯ ≤ (K3.restrictScalars ℚ) := by
      rw [adjoin_le_iff]; rintro u (rfl | rfl)
      · exact K3.algebraMap_mem ⟨u, subset_adjoin _ _ rfl⟩
      · exact subset_adjoin _ _ rfl
    exact hsub hz
  let pb2 := IntermediateField.adjoin.powerBasis h1.isIntegral
  let pb3 := IntermediateField.adjoin.powerBasis hx1_int
  let b2 := pb2.basis
  let b3 := pb3.basis
  let S : Finset F₀ := Finset.univ.image fun p : Fin pb2.dim × Fin pb3.dim =>
    (b2 p.1 : F₀) * (b3 p.2 : F₀)
  refine Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨S, S.finite_toSet, ?_⟩)
  apply top_unique; intro z _
  have hz3 : (⟨z, hK3_top z⟩ : K3) ∈ Submodule.span K2 (Set.range b3) := by
    rw [b3.span_eq]; trivial
  obtain ⟨c3, hc3⟩ := (Submodule.mem_span_range_iff_exists_fun K2).mp hz3
  have hz_eq : z = ∑ j, (c3 j : F₀) * (b3 j : F₀) := by
    have := congrArg (fun w : K3 => (w : F₀)) hc3.symm
    change z = K3.val.toAddMonoidHom (∑ j, c3 j • b3 j) at this
    rw [map_sum] at this; exact this
  rw [hz_eq]; refine Submodule.sum_mem _ fun j _ => ?_
  have hc2 : c3 j ∈ Submodule.span ℚ⟮s₁⟯ (Set.range b2) := by rw [b2.span_eq]; trivial
  obtain ⟨c2, hc2⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ⟮s₁⟯).mp hc2
  have hc_eq : (c3 j : F₀) = ∑ i, (c2 i : F₀) * (b2 i : F₀) := by
    have := congrArg (fun w : K2 => (w : F₀)) hc2.symm
    change (c3 j : F₀) = K2.val.toAddMonoidHom (∑ i, c2 i • b2 i) at this
    rw [map_sum] at this; exact this
  rw [hc_eq, Finset.sum_mul]; refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_assoc]; change c2 i • ((b2 i : F₀) * (b3 j : F₀)) ∈ _
  exact Submodule.smul_mem _ (c2 i) (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)))

/-- Specialize a generic family `g_R ∈ R[X₀, X₁]` (with `R = ℚ[a, b]`, `m = 2 * n`) to a
polynomial `b ∈ R \ {0}` such that every `x : Fin (2 * n) → ℚ` with `eval x b ≠ 0` gives
a curve `w : Input` satisfying `target l B n e w` and `map alg (map (eval x) g_R) = C c * polyK w`. -/
lemma specialize_family_to_target {l : Input} {B : List (ℚ × ℚ)} {e : Bool}
    (hl : one l) (hB_mem : ∀ u ∈ B, u ∈ Z l) (he1 : e = true → ∀ u, ¬ bad l u)
    (hn4 : 4 ≤ (poly l).totalDegree + B.length)
    {F₀ : Type} [Field F₀] [Algebra ℚ F₀] [IsFunctionField ℚ F₀] [IsIntegrallyClosedIn ℚ F₀]
    {x₀ x₁ : F₀} (hm₀ : IsPlaneModel (polyQ l) x₀ x₁)
    {E_K : Type} [Field E_K] [Algebra K E_K] [Algebra F₀ E_K] [IsFunctionField K E_K]
    (hExtK : IsConstantExtension ℚ F₀ K E_K)
    (hmK : IsPlaneModel (polyK l) (algebraMap F₀ E_K x₀) (algebraMap F₀ E_K x₁))
    {S_B : Finset (Place K E_K)}
    (hSB_disj : ∀ P ∈ S_B, P.1 (algebraMap F₀ E_K x₀) ≤ 1 ∧ P.1 (algebraMap F₀ E_K x₁) ≤ 1)
    (hSB_bij : ∀ u ∈ B, ∃ P ∈ S_B,
      P ∈ fibre K (algebraMap F₀ E_K x₀) (algebraMap ℚ K u.1) ∧
      P ∈ fibre K (algebraMap F₀ E_K x₁) (algebraMap ℚ K u.2) ∧
      ∀ Q : Place K E_K,
        Q ∈ fibre K (algebraMap F₀ E_K x₀) (algebraMap ℚ K u.1) ∧
        Q ∈ fibre K (algebraMap F₀ E_K x₁) (algebraMap ℚ K u.2) → Q = P)
    (hSB_cov : ∀ P ∈ S_B, ∃ u ∈ B,
      P ∈ fibre K (algebraMap F₀ E_K x₀) (algebraMap ℚ K u.1) ∧
      P ∈ fibre K (algebraMap F₀ E_K x₁) (algebraMap ℚ K u.2))
    {g : Fin ((poly l).totalDegree + B.length) → F₀}
    (hD_deg :
      let x₀K := algebraMap F₀ E_K x₀
      let x₁K := algebraMap F₀ E_K x₁
      let H_infK : Divisor K E_K :=
        ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)))
      (H_infK + ∑ P ∈ S_B, Finsupp.single P 1).deg = ((poly l).totalDegree + B.length : ℤ))
    (hD_span :
      let x₀K := algebraMap F₀ E_K x₀
      let x₁K := algebraMap F₀ E_K x₁
      let H_infK : Divisor K E_K :=
        ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)))
      Submodule.span K (Set.range fun i => algebraMap F₀ E_K (g i)) =
        (H_infK + ∑ P ∈ S_B, Finsupp.single P 1).sections)
    (g_R : MvPolynomial (Fin 2) (MvPolynomial (Fin (2 * ((poly l).totalDegree + B.length))) ℚ))
    (d₀ : MvPolynomial (Fin (2 * ((poly l).totalDegree + B.length))) ℚ)
    (hd₀_ne : d₀ ≠ 0)
    (hg_tot : ∀ s ∈ g_R.support, s 0 + s 1 ≤ (poly l).totalDegree + B.length)
    (hg_lead : g_R.coeff (Finsupp.single (1 : Fin 2) ((poly l).totalDegree + B.length)) = d₀)
    (hg_irr : Irreducible (MvPolynomial.map
      (algebraMap (MvPolynomial (Fin (2 * ((poly l).totalDegree + B.length))) K)
        (AlgebraicClosure (FractionRing (MvPolynomial (Fin (2 * ((poly l).totalDegree + B.length))) K))))
      (MvPolynomial.map (MvPolynomial.map (algebraMap ℚ K)) g_R)))
    (hg_eval : ∀ x : Fin (2 * ((poly l).totalDegree + B.length)) → ℚ,
      let n := (poly l).totalDegree + B.length
      let s₁ : F₀ := ∑ i : Fin n, algebraMap ℚ F₀ (x ⟨i.val, by omega⟩) * g i
      let s₂ : F₀ := ∑ i : Fin n, algebraMap ℚ F₀ (x ⟨n + i.val, by omega⟩) * g i
      aeval ![s₁, s₂] (MvPolynomial.map (MvPolynomial.eval x) g_R) = 0)
    (hD_ell_sub :
      let x₀K := algebraMap F₀ E_K x₀
      let x₁K := algebraMap F₀ E_K x₁
      let H_infK : Divisor K E_K :=
        ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)))
      let D_K : Divisor K E_K := H_infK + ∑ P ∈ S_B, Finsupp.single P 1
      ∀ P ∈ D_K.support, ∃ i : Fin ((poly l).totalDegree + B.length),
        (algebraMap F₀ E_K (g i)) ≠ 0 ∧ P.ord (algebraMap F₀ E_K (g i)) = -D_K P) :
    let n := (poly l).totalDegree + B.length
    let R := MvPolynomial (Fin (2 * n)) ℚ
    ∃ b : R, b ≠ 0 ∧
      ∀ x : Fin (2 * n) → ℚ, MvPolynomial.eval x b ≠ 0 →
        ∃ w : Input, target l B n e w ∧
          ∃ c : K, c ≠ 0 ∧
            MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.map (MvPolynomial.eval x) g_R) =
              C c * polyK w := by
  classical
  let n := (poly l).totalDegree + B.length
  let R := MvPolynomial (Fin (2 * n)) ℚ
  let R_K := MvPolynomial (Fin (2 * n)) K
  let j := algebraMap F₀ E_K
  let jx₀ := j x₀; let jx₁ := j x₁
  let H_infK : Divisor K E_K :=
    ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord jx₀) (-P.ord jx₁)))
  let D_K : Divisor K E_K := H_infK + ∑ P ∈ S_B, Finsupp.single P 1
  letI : Algebra ℚ E_K := ((algebraMap K E_K).comp (algebraMap ℚ K)).toAlgebra
  haveI : IsScalarTower ℚ F₀ E_K :=
    IsScalarTower.of_algebraMap_eq fun q => (hExtK.commutes q).symm
  have hH_apply (P : Place K E_K) : H_infK P = max (0 : ℤ) (max (-P.ord jx₀) (-P.ord jx₁)) := by
    let S_inf := (poles K jx₀).support ∪ (poles K jx₁).support
    dsimp only [H_infK]
    rw [finsum_eq_sum_of_support_subset _ (s := S_inf) fun Q hQ => by
      rw [Function.mem_support] at hQ; by_contra hn; apply hQ
      have a0 : 0 ≤ Q.ord jx₀ := by by_contra hlt; exact hn (Finset.mem_union_left _ (by simp [poles_apply, not_le.mp hlt]))
      have a1 : 0 ≤ Q.ord jx₁ := by by_contra hlt; exact hn (Finset.mem_union_right _ (by simp [poles_apply, not_le.mp hlt]))
      simp [a0, a1]]
    rw [show (∑ Q ∈ S_inf, Finsupp.single Q (max (0 : ℤ) (max (-Q.ord jx₀) (-Q.ord jx₁)))) P =
      ∑ Q ∈ S_inf, (Finsupp.single Q (max (0 : ℤ) (max (-Q.ord jx₀) (-Q.ord jx₁)))) P from
      map_sum (Finsupp.applyAddHom P) _ _]
    by_cases hP : P ∈ S_inf
    · rw [Finset.sum_eq_single P (fun Q _ hne => by simp [hne]) (fun hn => (hn hP).elim),
        Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun Q hQ => by simp [show Q ≠ P from fun he => hP (he ▸ hQ)]]
      have a0 : 0 ≤ P.ord jx₀ := by by_contra hlt; exact hP (Finset.mem_union_left _ (by simp [poles_apply, not_le.mp hlt]))
      have a1 : 0 ≤ P.ord jx₁ := by by_contra hlt; exact hP (Finset.mem_union_right _ (by simp [poles_apply, not_le.mp hlt]))
      symm; simp [a0, a1]
  have hDK_apply (P : Place K E_K) : D_K P = H_infK P + if P ∈ S_B then 1 else 0 := by
    simp only [D_K, Finsupp.coe_add, Pi.add_apply]
    congr 1
    rw [show (∑ Q ∈ S_B, Finsupp.single Q (1 : ℤ)) P =
      ∑ Q ∈ S_B, (Finsupp.single Q (1 : ℤ)) P from map_sum (Finsupp.applyAddHom P) _ _]
    by_cases hP : P ∈ S_B
    · rw [Finset.sum_eq_single P (fun Q _ hne => by simp [hne]) (fun hn => (hn hP).elim),
        Finsupp.single_eq_same, ite_eq_left hP]
    · rw [Finset.sum_eq_zero fun Q hQ => by simp [show Q ≠ P from fun he => hP (he ▸ hQ)],
        ite_eq_right hP]
  -- Build leading-coefficient polynomials ℓ_P(a), ℓ_P(b) ∈ R_K for each P ∈ D_K.support.
  have hlead_poly : ∀ P ∈ D_K.support,
      ∃ (ℓa ℓb : R_K), ℓa ≠ 0 ∧ ℓb ≠ 0 ∧
        ∀ x : Fin (2 * n) → ℚ,
          let xK : Fin (2 * n) → K := fun i => algebraMap ℚ K (x i)
          let s₁ : F₀ := ∑ i : Fin n, algebraMap ℚ F₀ (x ⟨i.val, by omega⟩) * g i
          let s₂ : F₀ := ∑ i : Fin n, algebraMap ℚ F₀ (x ⟨n + i.val, by omega⟩) * g i
          (MvPolynomial.eval xK ℓa ≠ 0 → P.ord (j s₁) = -D_K P) ∧
          (MvPolynomial.eval xK ℓb ≠ 0 → P.ord (j s₂) = -D_K P) := by
    intro P hP
    let mP : ℤ := D_K P
    have hmP_pos : 1 ≤ mP := by
      have hne : mP ≠ 0 := Finsupp.mem_support_iff.mp hP
      have hH0 : 0 ≤ H_infK P := by rw [hH_apply]; omega
      have hnn : 0 ≤ mP := by dsimp only [mP]; rw [hDK_apply]; split_ifs <;> omega
      omega
    let t := P.uniformizer
    have ht_ord : P.ord t = 1 := P.ord_uniformizer
    have ht_ne : t ≠ 0 := P.uniformizer_ne_zero
    have hg_reg (i : Fin n) : P.1 (j (g i) * t ^ mP) ≤ 1 := by
      have hgi : j (g i) ∈ D_K.sections := hD_span ▸ Submodule.subset_span ⟨i, rfl⟩
      have h := hgi P
      rw [map_mul, map_zpow₀, P.valuation_eq_exp_neg_one_of_ord_eq_one ht_ord, exp_neg,
        inv_zpow, ← exp_zsmul, smul_eq_mul, mul_one, ← exp_neg]
      calc P.1 (j (g i)) * exp (-mP) ≤ exp mP * exp (-mP) := mul_le_mul' h le_rfl
        _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    let cP (i : Fin n) : K := P.value (j (g i) * t ^ mP)
    obtain ⟨i₀, hi₀_ne, hi₀_ord⟩ := hD_ell_sub P hP
    have hci₀_ne : cP i₀ ≠ 0 := by
      apply P.value_ne_zero P.deg_eq_one
      rw [P.valuation_eq_exp_neg_ord (mul_ne_zero hi₀_ne (zpow_ne_zero _ ht_ne))]
      change exp (-P.1.ord (j (g i₀) * t ^ mP)) = 1
      rw [P.1.ord_mul hi₀_ne (zpow_ne_zero _ ht_ne), P.1.ord_zpow,
        show P.1.ord (j (g i₀)) = -mP from hi₀_ord, show P.1.ord t = 1 from ht_ord]
      simp
    let ℓa : R_K := ∑ i : Fin n, C (cP i) * X ⟨i.val, by omega⟩
    let ℓb : R_K := ∑ i : Fin n, C (cP i) * X ⟨n + i.val, by omega⟩
    have hℓa_ne : ℓa ≠ 0 :=
      linear_form_ne_zero (f := fun i : Fin n => (⟨i.val, by omega⟩ : Fin (2 * n)))
        (fun i j h => Fin.ext (congrArg (Fin.val (n := 2 * n)) h)) hci₀_ne
    have hℓb_ne : ℓb ≠ 0 :=
      linear_form_ne_zero (f := fun i : Fin n => (⟨n + i.val, by omega⟩ : Fin (2 * n)))
        (fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)) hci₀_ne
    have hord_of_val (y : Fin n → ℚ) :
        let s : F₀ := ∑ i : Fin n, algebraMap ℚ F₀ (y i) * g i
        ∑ i : Fin n, algebraMap ℚ K (y i) * cP i ≠ 0 → P.ord (j s) = -mP := by
      intro s hne
      have hdecomp : j s * t ^ mP = ∑ i : Fin n, algebraMap K E_K (algebraMap ℚ K (y i)) * (j (g i) * t ^ mP) := by
        simp only [s, map_sum, map_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show j (algebraMap ℚ F₀ (y i)) = algebraMap K E_K (algebraMap ℚ K (y i)) from hExtK.commutes (y i)]
        ring
      have hval : P.value (j s * t ^ mP) = ∑ i : Fin n, algebraMap ℚ K (y i) * cP i := by
        rw [hdecomp, map_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [P.value_mul P.deg_eq_one (P.algebraMap_mem_ring _) (hg_reg i), P.value_algebraMap]
      have hnz : P.value (j s * t ^ mP) ≠ 0 := hval ▸ hne
      have hle : P.1 (j s * t ^ mP) ≤ 1 := by
        rw [hdecomp]; exact P.1.map_sum_le fun i _ => by
          rw [map_mul]; exact (mul_le_mul' (P.algebraMap_mem_ring _) (hg_reg i)).trans_eq (mul_one 1)
      have heq1 : P.1 (j s * t ^ mP) = 1 :=
        le_antisymm hle (not_lt.mp ((P.value_eq_zero_iff P.deg_eq_one hle).not.mp hnz))
      have hs_ne : j s ≠ 0 := fun hz => by simp [hz] at heq1
      have h0 : P.1.ord (j s * t ^ mP) = 0 := by
        change P.ord (j s * t ^ mP) = 0
        have heq0 : P.1 (j s * t ^ mP) = exp (-(0 : ℤ)) := by simpa using heq1
        have := P.ord_eq_neg_of_valuation_eq_exp heq0
        simpa using this
      rw [P.1.ord_mul hs_ne (zpow_ne_zero _ ht_ne), P.1.ord_zpow, show P.1.ord t = 1 from ht_ord] at h0
      change P.1.ord (j s) = -mP; omega
    refine ⟨ℓa, ℓb, hℓa_ne, hℓb_ne, fun x => ⟨fun hna => ?_, fun hnb => ?_⟩⟩
    · apply hord_of_val (fun i => x ⟨i.val, by omega⟩)
      simpa [ℓa, map_sum, map_mul, eval_C, eval_X, mul_comm] using hna
    · apply hord_of_val (fun i => x ⟨n + i.val, by omega⟩)
      simpa [ℓb, map_sum, map_mul, eval_C, eval_X, mul_comm] using hnb
  choose ℓa ℓb hℓa_ne hℓb_ne hℓ_ord using fun P : D_K.support => hlead_poly P.val P.property
  let b_poles : R_K := ∏ P : D_K.support, ℓa P * ℓb P
  have hb_poles_ne : b_poles ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun P _ => mul_ne_zero (hℓa_ne P) (hℓb_ne P)
  obtain ⟨b_irr, hb_irr_ne, hb_irr⟩ :=
    exists_b_irr (by omega : 1 ≤ n) g_R d₀ hd₀_ne hg_tot hg_lead hg_irr
  let b_K : R_K := MvPolynomial.map (algebraMap ℚ K) d₀ * b_poles * b_irr
  have hb_K_ne : b_K ≠ 0 := mul_ne_zero
    (mul_ne_zero (by
      have h := (MvPolynomial.map_injective _ (algebraMap ℚ K).injective).ne hd₀_ne
      rwa [map_zero] at h) hb_poles_ne)
    hb_irr_ne
  obtain ⟨b, hb_ne, hb_spec⟩ := collapse_rat_poly b_K hb_K_ne
  refine ⟨b, hb_ne, fun x hx => ?_⟩
  let xK : Fin (2 * n) → K := fun i => algebraMap ℚ K (x i)
  have hbK_nz : MvPolynomial.eval xK b_K ≠ 0 := hb_spec x hx
  have hd₀_nz : MvPolynomial.eval x d₀ ≠ 0 := fun hz => hbK_nz (by
    dsimp only [b_K]; rw [map_mul, map_mul, eval_map_rat_K, hz, map_zero, zero_mul, zero_mul])
  have hpoles_nz : MvPolynomial.eval xK b_poles ≠ 0 := fun hz => hbK_nz (by simp [b_K, hz])
  have hirr_nz : MvPolynomial.eval xK b_irr ≠ 0 := fun hz => hbK_nz (by simp [b_K, hz])
  let gxQ : MvPolynomial (Fin 2) ℚ := MvPolynomial.map (MvPolynomial.eval x) g_R
  let gxK : MvPolynomial (Fin 2) K := MvPolynomial.map (algebraMap ℚ K) gxQ
  have hgxK_eq : gxK = MvPolynomial.map (MvPolynomial.eval xK)
      (MvPolynomial.map (MvPolynomial.map (algebraMap ℚ K)) g_R) := by
    rw [show gxK = MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.map (MvPolynomial.eval x) g_R) from rfl,
      MvPolynomial.map_map, MvPolynomial.map_map]
    refine congrArg (fun φ => MvPolynomial.map φ g_R) (MvPolynomial.ringHom_ext ?_ ?_)
    · intro q; simp only [RingHom.comp_apply, eval_C, map_C]
    · intro i; simp only [RingHom.comp_apply, eval_X, map_X, xK]
  have hgxK_irr : Irreducible gxK := hgxK_eq ▸ hb_irr x hd₀_nz hirr_nz
  have hgxK_lead : gxK.coeff (Finsupp.single (1 : Fin 2) n) = algebraMap ℚ K (MvPolynomial.eval x d₀) := by
    rw [show gxK = MvPolynomial.map (algebraMap ℚ K) gxQ from rfl, coeff_map,
      show gxQ = MvPolynomial.map (MvPolynomial.eval x) g_R from rfl, coeff_map, hg_lead]
  have hgxK_lead_ne : gxK.coeff (Finsupp.single (1 : Fin 2) n) ≠ 0 := by
    rw [hgxK_lead]; exact (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hd₀_nz
  have hgxK_tot : gxK.totalDegree = n := by
    apply le_antisymm
    · rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun s hs => ?_
      have hs' : s ∈ g_R.support := by
        rw [MvPolynomial.mem_support_iff] at hs ⊢
        intro hz; apply hs; simp [gxK, gxQ, coeff_map, hz]
      have := hg_tot s hs'; rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    · have := le_totalDegree (MvPolynomial.mem_support_iff.mpr hgxK_lead_ne)
      simpa using this
  have hgxK_deg1 : gxK.degreeOf 1 = n := by
    apply le_antisymm ((degreeOf_le_totalDegree gxK 1).trans hgxK_tot.le)
    have := le_degreeOf_of_mem_support 1 (MvPolynomial.mem_support_iff.mpr hgxK_lead_ne)
    simpa using this
  obtain ⟨w, cQ, hcQ_ne, hgxQ_w⟩ := represent_poly_rat gxQ
  have hgxK_w : gxK = C (algebraMap ℚ K cQ) * polyK w := by
    rw [show gxK = MvPolynomial.map (algebraMap ℚ K) gxQ from rfl, hgxQ_w, map_mul, map_C,
      polyK_eq_map_polyQ]
  have hcK_ne : algebraMap ℚ K cQ ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hcQ_ne
  have hw_abs : absq w := by
    have : IsUnit (C (algebraMap ℚ K cQ) : MvPolynomial (Fin 2) K) := (isUnit_iff_ne_zero.mpr hcK_ne).map C
    exact (irreducible_isUnit_mul this).mp (hgxK_w ▸ hgxK_irr)
  have hw_deg : (poly w).totalDegree = n := by
    rw [← totalDegree_polyK, ← hgxK_tot, hgxK_w,
      totalDegree_mul_of_isDomain (C_ne_zero.mpr hcK_ne) hw_abs.ne_zero, totalDegree_C, zero_add]
  have hw_deg1 : (polyK w).degreeOf 1 = n := by
    rw [← hgxK_deg1, hgxK_w, degreeOf_mul_eq (C_ne_zero.mpr hcK_ne) hw_abs.ne_zero,
      degreeOf_C, zero_add]
  let s₁ : F₀ := ∑ i : Fin n, algebraMap ℚ F₀ (x ⟨i.val, by omega⟩) * g i
  let s₂ : F₀ := ∑ i : Fin n, algebraMap ℚ F₀ (x ⟨n + i.val, by omega⟩) * g i
  have hs_mem (y : Fin n → ℚ) :
      j (∑ i : Fin n, algebraMap ℚ F₀ (y i) * g i) ∈ D_K.sections := by
    rw [map_sum]; refine D_K.sections.sum_mem fun i _ => ?_
    rw [map_mul, hExtK.commutes, ← Algebra.smul_def]
    exact D_K.sections.smul_mem _ (hD_span ▸ Submodule.subset_span ⟨i, rfl⟩)
  have hpoles_eq (s : F₀) (hsD : j s ∈ D_K.sections)
      (hord : ∀ P ∈ D_K.support, P.ord (j s) = -D_K P) : poles K (j s) = D_K := by
    ext P
    by_cases hP : P ∈ D_K.support
    · have hne : D_K P ≠ 0 := Finsupp.mem_support_iff.mp hP
      have hH0 : 0 ≤ H_infK P := by rw [hH_apply]; omega
      have hpos : 0 < D_K P := by rw [hDK_apply] at hne ⊢; split_ifs at hne ⊢ <;> omega
      simp [poles_apply, hord P hP]; omega
    · have h0 : D_K P = 0 := Finsupp.notMem_support_iff.mp hP
      have hle : P.1 (j s) ≤ 1 := by simpa [h0] using hsD P
      have hge : 0 ≤ P.ord (j s) := P.valuation_le_one_iff.mp hle
      simp [poles_apply, h0, hge]
  have hp1 : poles K (j s₁) = D_K := hpoles_eq s₁ (hs_mem _) fun P hP => by
    have hne : MvPolynomial.eval xK (ℓa ⟨P, hP⟩) ≠ 0 := fun hz => hpoles_nz (by
      rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨P, hP⟩) (by simp [hz]))
    exact (hℓ_ord ⟨P, hP⟩ x).1 hne
  have hp2 : poles K (j s₂) = D_K := hpoles_eq s₂ (hs_mem _) fun P hP => by
    have hne : MvPolynomial.eval xK (ℓb ⟨P, hP⟩) ≠ 0 := fun hz => hpoles_nz (by
      rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨P, hP⟩) (by simp [hz]))
    exact (hℓ_ord ⟨P, hP⟩ x).2 hne
  have htr_s1K : Transcendental K (j s₁) := fun ha => by
    have hne : D_K.support.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have h0 : D_K = 0 := Finsupp.support_eq_empty.mp he
      have : D_K.deg = 0 := by rw [h0, map_zero]
      rw [hD_deg] at this; omega
    obtain ⟨P, hP⟩ := hne
    have h0 : P.ord (j s₁) = 0 := P.ord_eq_zero_of_isAlgebraic ha
    have : (poles K (j s₁)) P = 0 := by simp [poles_apply, h0]
    rw [hp1] at this; exact Finsupp.mem_support_iff.mp hP this
  have htr_s1Q : Transcendental ℚ s₁ := fun ha => by
    obtain ⟨p, hp0, hp⟩ := ha
    refine htr_s1K ⟨p.map (algebraMap ℚ K),
      (Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap K E_K).comp (algebraMap ℚ K) = j.comp (algebraMap ℚ F₀) :=
      RingHom.ext fun q => (hExtK.commutes q).symm
    rw [hcomp, ← Polynomial.hom_eval₂ p (algebraMap ℚ F₀) j s₁,
      show Polynomial.eval₂ (algebraMap ℚ F₀) s₁ p = 0 from hp, map_zero]
  have hw_evK : aeval ![j s₁, j s₂] (polyK w) = 0 := by
    have h0 : aeval ![j s₁, j s₂] gxK = 0 := by
      rw [show gxK = MvPolynomial.map (algebraMap ℚ K) gxQ from rfl, aeval_map_algebraMap]
      have hcomm : (aeval ![j s₁, j s₂] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] E_K) =
          (IsScalarTower.toAlgHom ℚ F₀ E_K).comp (aeval ![s₁, s₂]) := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i
        · simp only [aeval_X, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']; rfl
        · simp only [aeval_X, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']; rfl
      rw [DFunLike.congr_fun hcomm gxQ, AlgHom.comp_apply, hg_eval x, map_zero]
    rw [hgxK_w, map_mul, aeval_C] at h0
    exact (mul_eq_zero.mp h0).resolve_left ((map_ne_zero_iff _ (algebraMap K E_K).injective).mpr hcK_ne)
  have hw_evQ : aeval ![s₁, s₂] (polyQ w) = 0 := by
    have h0 : aeval ![s₁, s₂] gxQ = 0 := hg_eval x
    rw [hgxQ_w, map_mul, aeval_C] at h0
    exact (mul_eq_zero.mp h0).resolve_left ((map_ne_zero_iff _ (algebraMap ℚ F₀).injective).mpr hcQ_ne)
  have hfinK_s1 : Module.finrank K⟮j s₁⟯ E_K = n := by
    have h1 : (Module.finrank K⟮j s₁⟯ E_K : ℤ) = (n : ℤ) := by
      rw [← Curve.deg_poles_eq_finrank (k := K) (t := j s₁), hp1, hD_deg]; push_cast [n]; rfl
    exact_mod_cast h1
  have heqK_w : IsIrreducibleEquation (polyK w) (j s₁) (j s₂) := ⟨hw_abs, htr_s1K, hw_evK⟩
  have hmK_w : IsPlaneModel (polyK w) (j s₁) (j s₂) := by
    refine ⟨heqK_w, ?_⟩
    have hmul := heqK_w.degreeOf_mul_finrank
    rw [hw_deg1, hfinK_s1] at hmul
    have h1 : Module.finrank K⟮j s₁, j s₂⟯ E_K = 1 := by
      have hn0 : n ≠ 0 := by omega
      exact mul_left_cancel₀ hn0 (hmul.trans (mul_one n).symm)
    exact IntermediateField.finrank_eq_one_iff_eq_top.mp h1
  have heqQ_w : IsIrreducibleEquation (polyQ w) s₁ s₂ :=
    ⟨irreducible_polyQ_of_absq hw_abs, htr_s1Q, hw_evQ⟩
  have hm₀_w : IsPlaneModel (polyQ w) s₁ s₂ := by
    refine ⟨heqQ_w, ?_⟩
    haveI : FiniteDimensional ℚ⟮s₁⟯ F₀ :=
      finiteDimensional_adjoin_of_planeModel hm₀ htr_s1Q
    have hdeg1_Q : (polyQ w).degreeOf 1 = n := by
      rw [← hw_deg1, polyK_eq_map_polyQ, degreeOf_map_eq_of_injective (algebraMap ℚ K).injective]
    have hfinQ_le : Module.finrank ℚ⟮s₁⟯ F₀ ≤ n := by
      let bF := Module.finBasis ℚ⟮s₁⟯ F₀
      let dF := Module.finrank ℚ⟮s₁⟯ F₀
      have hli_K := linearIndependent_adjoin_baseChange hExtK htr_s1Q htr_s1K (fun i => bF i) bF.linearIndependent
      haveI : FiniteDimensional K⟮j s₁⟯ E_K := Module.finite_of_finrank_pos (by omega)
      have := hli_K.fintype_card_le_finrank
      rw [Fintype.card_fin, hfinK_s1] at this; exact this
    have hmul := heqQ_w.degreeOf_mul_finrank
    rw [hdeg1_Q] at hmul
    have hpos : 0 < Module.finrank ℚ⟮s₁, s₂⟯ F₀ := by
      by_contra h0; push Not at h0
      have h0' : Module.finrank ℚ⟮s₁, s₂⟯ F₀ = 0 := Nat.eq_zero_of_le_zero h0
      rw [h0', mul_zero] at hmul
      have hfp : 0 < Module.finrank ℚ⟮s₁⟯ F₀ := Module.finrank_pos
      omega
    have h1 : Module.finrank ℚ⟮s₁, s₂⟯ F₀ = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ Module.finrank ℚ⟮s₁, s₂⟯ F₀ := by omega
      have hmul_ge : n * 2 ≤ n * Module.finrank ℚ⟮s₁, s₂⟯ F₀ := Nat.mul_le_mul_left n hge2
      have hn4' : 4 ≤ n := hn4
      omega
    exact IntermediateField.finrank_eq_one_iff_eq_top.mp h1
  -- Apply conductor_iso_balanced!
  have hpoles_iff : ∀ P : Place K E_K, P.1 jx₀ ≤ 1 → P.1 jx₁ ≤ 1 →
      ((P.1 (j s₁) ≤ 1 ∧ P.1 (j s₂) ≤ 1) ↔
        ¬ ∃ u ∈ B, P ∈ fibre K jx₀ (algebraMap ℚ K u.1) ∧ P ∈ fibre K jx₁ (algebraMap ℚ K u.2)) := by
    intro P h0 h1
    have hH0 : H_infK P = 0 := by
      rw [hH_apply]; have a0 := P.valuation_le_one_iff.mp h0
      have a1 := P.valuation_le_one_iff.mp h1; omega
    have hnot_mem : P.1 (j s₁) ≤ 1 ∧ P.1 (j s₂) ≤ 1 ↔ P ∉ S_B := by
      rw [P.valuation_le_one_iff, P.valuation_le_one_iff]
      constructor
      · rintro ⟨hs1, hs2⟩ hPS
        have : (poles K (j s₁)) P = 0 := by simp [poles_apply, hs1]
        rw [hp1, hDK_apply, hH0, ite_eq_left hPS] at this; norm_num at this
      · intro hnB
        have hD0 : D_K P = 0 := by rw [hDK_apply, hH0, ite_eq_right hnB]; simp
        have c1 : (poles K (j s₁)) P = 0 := by rw [hp1, hD0]
        have c2 : (poles K (j s₂)) P = 0 := by rw [hp2, hD0]
        simp [poles_apply] at c1 c2; exact ⟨c1, c2⟩
    rw [hnot_mem]
    constructor
    · rintro hnB ⟨u, hu, hu0, hu1⟩
      obtain ⟨Q, hQ, _, _, hQuniq⟩ := hSB_bij u hu
      exact hnB (hQuniq P ⟨hu0, hu1⟩ ▸ hQ)
    · intro hn hPS
      obtain ⟨u, hu, hu0, hu1⟩ := hSB_cov P hPS
      exact hn ⟨u, hu, hu0, hu1⟩
  have hpoles_B : ∀ u ∈ B, ∀ P : Place K E_K,
      P ∈ fibre K jx₀ (algebraMap ℚ K u.1) ∧ P ∈ fibre K jx₁ (algebraMap ℚ K u.2) →
      ¬ (P.1 (j s₁) ≤ 1 ∧ P.1 (j s₂) ≤ 1) ∧ -1 ≤ P.ord (j s₁) ∧ -1 ≤ P.ord (j s₂) := by
    intro u hu P ⟨hu0, hu1⟩
    obtain ⟨Q, hQ, _, _, hQuniq⟩ := hSB_bij u hu
    have hPQ : P = Q := hQuniq P ⟨hu0, hu1⟩
    have hH0 : H_infK P = 0 := by
      rw [hH_apply]; have a0 := P.valuation_le_one_iff.mp (fibre.valuation_le_one hu0)
      have a1 := P.valuation_le_one_iff.mp (fibre.valuation_le_one hu1); omega
    have hDP : D_K P = 1 := by rw [hDK_apply, hH0, ite_eq_left (hPQ ▸ hQ)]; norm_num
    have c1 : (poles K (j s₁)) P = 1 := by rw [hp1, hDP]
    have c2 : (poles K (j s₂)) P = 1 := by rw [hp2, hDP]
    simp only [poles_apply] at c1 c2
    refine ⟨fun ⟨h1, _⟩ => by have := P.valuation_le_one_iff.mp h1; omega, by omega, by omega⟩
  have hpoles_inv : ∀ P : Place K E_K, P.1 (j s₁) ≤ 1 → P.1 (j s₂) ≤ 1 →
      P.1 jx₀ ≤ 1 ∧ P.1 jx₁ ≤ 1 := by
    intro P h1 _
    have c1 : (poles K (j s₁)) P = 0 := by simp [poles_apply, P.valuation_le_one_iff.mp h1]
    rw [hp1, hDK_apply] at c1
    have hH0 : H_infK P = 0 := by
      have h0 : 0 ≤ H_infK P := by rw [hH_apply]; omega
      split_ifs at c1 <;> omega
    rw [hH_apply] at hH0
    exact ⟨P.valuation_le_one_iff.mpr (by omega), P.valuation_le_one_iff.mpr (by omega)⟩
  obtain ⟨p, q, hiso, hbal⟩ := conductor_iso_balanced hl.1 hw_abs
    (by have := three_le_totalDegree_of_one hl; omega) (by omega) hB_mem
    hm₀ hm₀_w hExtK hmK hmK_w hpoles_iff hpoles_B hpoles_inv
  exact ⟨w, ⟨hw_abs, hw_deg, p, q, hiso, fun he hnbw => hbal (he1 he) hnbw⟩,
    algebraMap ℚ K cQ, hcK_ne, hgxK_w⟩

end Conjectures.CenterManuscripts.NodeAlg
