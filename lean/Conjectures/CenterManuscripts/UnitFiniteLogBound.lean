import Mathlib
import Conjectures.CenterManuscripts.UnitFiniteProductEstimate
import Conjectures.CenterManuscripts.UnitReducedCoordinates.MahlerBridge

namespace UnitFiniteLogBoundGlueAux

open NumberField Height Real UnitReducedCoordinates

private lemma log_le_half {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log x = Real.log (x / 2) + Real.log 2 := by
    rw [Real.log_div hx.ne' (by norm_num)]; ring
  linarith [Real.log_two_lt_d9]

private lemma log_cube_le_linear {t : ℝ} (ht : 1 ≤ t) : (Real.log t) ^ 3 ≤ 64 * t := by
  let u := Real.sqrt (Real.sqrt t)
  have ht0 : 0 ≤ t := by linarith
  have hst : 1 ≤ Real.sqrt t := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht
  have hu1 : 1 ≤ u := by
    dsimp only [u]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hst
  have hu0 : 0 < u := by linarith
  have hu2 : u ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg t)
  have hu4 : u ^ 4 = t := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt t) ^ 2 := by rw [hu2]
      _ = t := Real.sq_sqrt ht0
  have hlog : Real.log t = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]; norm_num
  have hlu : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
  have hlu0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hcube : (Real.log u) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hlu0 hlu 3
  have hu34 : u ^ 3 ≤ u ^ 4 := by nlinarith [sq_nonneg u]
  rw [hlog]; nlinarith [hu4, hu34, hcube]

private lemma mahlerLower_ge_inv (d : ℕ) (hd : 1 ≤ d) :
    (1 : ℝ) / (192 * (d : ℝ)) ≤ mahlerLower d := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold mahlerLower
  split_ifs with h1 h2 h3 h4 h5
  · rw [div_le_iff₀ (by positivity)]; linarith
  · have : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 6 ≤ d by omega)
    rw [div_le_iff₀ (by positivity)]; linarith
  · have : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 8 ≤ d by omega)
    rw [div_le_iff₀ (by positivity)]; linarith
  · have : (10 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 10 ≤ d by omega)
    rw [div_le_iff₀ (by positivity)]; linarith
  · have : (12 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 12 ≤ d by omega)
    rw [div_le_iff₀ (by positivity)]; linarith
  · have hcube : (Real.log (3 * (d : ℝ))) ^ 3 ≤ 64 * (3 * (d : ℝ)) :=
      log_cube_le_linear (by linarith)
    have hlogp : 0 < Real.log (3 * (d : ℝ)) := Real.log_pos (by linarith)
    exact one_div_le_one_div_of_le (pow_pos hlogp 3) (by linarith)

private lemma logHeight₁_ge_mahlerLower (K : Type) [Field K] [NumberField K]
    (α : K) (hα0 : α ≠ 0) (hnotroot : ¬ ∃ k : ℕ, 0 < k ∧ α ^ k = 1) :
    mahlerLower (Module.finrank ℚ K) ≤ Height.logHeight₁ α := by
  classical
  set d := Module.finrank ℚ K
  have hd_pos : 1 ≤ d := Module.finrank_pos (R := ℚ) (M := K)
  by_cases hint : IsIntegral ℤ α
  swap
  · have hsome : ∃ v : NumberField.FinitePlace K, 2 ≤ v α := by
      by_contra hall; push Not at hall
      apply hint
      have hrange : α ∈ (algebraMap (NumberField.RingOfIntegers K) K).range :=
        IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
          (R := NumberField.RingOfIntegers K) K α fun w => by
          by_contra hgt; push Not at hgt
          let v := NumberField.FinitePlace.mk w
          have hv_lt : v α < 2 := hall v
          have hne : w.valuation K α ≠ 0 := (w.valuation K).ne_zero_iff.mpr hα0
          have hv_eq : v α = (Ideal.absNorm w.asIdeal : ℝ) ^ (WithZero.log (w.valuation K α)) := by
            rw [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding',
              WithZeroMulInt.toNNReal_neg_apply (NumberField.HeightOneSpectrum.absNorm_ne_zero w) hne]
            simp [NNReal.coe_zpow]
          have hlog_pos : (1 : ℤ) ≤ WithZero.log (w.valuation K α) := by
            rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hgt; omega
          have hN2 : (2 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
            exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
          have hge2 : (2 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ (WithZero.log (w.valuation K α)) := by
            calc (2 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := hN2
              _ = (Ideal.absNorm w.asIdeal : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
              _ ≤ _ := zpow_le_zpow_right₀ (by linarith) hlog_pos
          linarith
      rcases hrange with ⟨β, rfl⟩
      exact NumberField.RingOfIntegers.isIntegral_coe β
    obtain ⟨v₀, hv₀⟩ := hsome
    have hlog2_le : Real.log 2 ≤ Height.logHeight₁ α := by
      rw [NumberField.logHeight₁_eq]
      have hinf_nn : 0 ≤ ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w α) :=
        Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
      have hfin_supp : (fun v : NumberField.FinitePlace K => Real.posLog (v α)).support.Finite := by
        refine (NumberField.FinitePlace.hasFiniteMulSupport hα0).subset fun v hv => ?_
        simp only [Function.mem_support, Function.mem_mulSupport] at hv ⊢
        intro h1; exact hv (by simp [h1, Real.posLog])
      have hv₀_le : Real.posLog (v₀ α) ≤ ∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v α) :=
        single_le_finsum v₀ hfin_supp (fun _ => Real.posLog_nonneg)
      have hpl : Real.log 2 ≤ Real.posLog (v₀ α) := by
        rw [Real.posLog_def]
        exact (Real.log_le_log (by norm_num) hv₀).trans (le_max_right _ _)
      linarith
    have hml_le : mahlerLower d ≤ 0.18 := by
      have := mahlerLower_anti (show 1 ≤ 1 by omega) hd_pos
      simpa [mahlerLower] using this
    linarith [Real.log_two_gt_d9]
  set P : Polynomial ℤ := minpoly ℤ α
  have hPmon : P.Monic := minpoly.monic hint
  have hPirr : Irreducible P := minpoly.irreducible hint
  set d' := P.natDegree
  have hα_int_Q : IsIntegral ℚ α := hint.tower_top
  have hminQ : minpoly ℚ α = P.map (algebraMap ℤ ℚ) :=
    (minpoly.eq_of_irreducible_of_monic
      ((Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hPmon.isPrimitive).mp hPirr)
      (by rw [Polynomial.aeval_def, Polynomial.eval₂_map]
          have hcomp : (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = algebraMap ℤ K := by ext n; simp
          rw [hcomp]; exact minpoly.aeval ℤ α)
      (hPmon.map (algebraMap ℤ ℚ))).symm
  have hd'_dvd : d' ∣ d := by
    have hfin : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set K)) = d' := by
      rw [IntermediateField.adjoin.finrank hα_int_Q, hminQ, hPmon.natDegree_map]
    rw [← hfin]
    exact ⟨Module.finrank (IntermediateField.adjoin ℚ ({α} : Set K)) K,
      (Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set K)) K).symm⟩
  have hd'_le : d' ≤ d := Nat.le_of_dvd (Module.finrank_pos (R := ℚ) (M := K)) hd'_dvd
  have hd'_pos : 1 ≤ d' := minpoly.natDegree_pos hint
  have hM_gt1 : 1 < pmahler P := by
    by_contra hle; push Not at hle
    have hM_ge1 : 1 ≤ pmahler P := by
      unfold pmahler LehmerDobrowolski.mahler
      rw [hPmon.leadingCoeff, Int.cast_one, norm_one, one_mul]
      have h1 : ∀ x ∈ ((P.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => max (1 : ℝ) ‖z‖)), (1 : ℝ) ≤ x := by
        intro x hx; rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; exact le_max_left 1 _
      exact Multiset.one_le_prod h1
    have hM1 : pmahler P = 1 := le_antisymm hle hM_ge1
    have hP0 : P.eval 0 ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      have hα_prod : Polynomial.eval₂ (Int.castRingHom K) α P = 0 := by
        simpa [Polynomial.aeval_def] using minpoly.aeval ℤ α
      rw [hq, map_zero, sub_zero, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hα_prod
      have hq0 := (mul_eq_zero.mp hα_prod).resolve_left hα0
      rcases hPirr.isUnit_or_isUnit (by simpa using hq) with hu | hu
      · exact not_isUnit_X_int hu
      · have hq0_deg := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hqC := Polynomial.eq_C_of_natDegree_eq_zero hq0_deg
        rw [hqC, Polynomial.eval₂_C] at hq0
        have : q.coeff 0 = 0 := by
          change ((q.coeff 0 : ℤ) : K) = 0 at hq0; exact_mod_cast hq0
        rw [hqC, this, map_zero, mul_zero] at hq; exact hPmon.ne_zero (by simpa using hq)
    have hroots_unit : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ∃ k : ℕ, 0 < k ∧ z ^ k = 1 :=
      ((LehmerDobrowolski.kronecker_mahler P hPmon.ne_zero hP0).mp hM1).2
    let σ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom
    have hσ_mem : σ α ∈ (P.map (Int.castRingHom ℂ)).roots := by
      rw [Polynomial.mem_roots (hPmon.map _).ne_zero, Polynomial.IsRoot.def, Polynomial.eval_map]
      have h1 := congrArg σ (minpoly.aeval ℤ α)
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at h1
      have hcomp : σ.comp (algebraMap ℤ K) = Int.castRingHom ℂ := RingHom.ext_int _ _
      rwa [hcomp] at h1
    obtain ⟨k, hk, hzk⟩ := hroots_unit (σ α) hσ_mem
    apply hnotroot; refine ⟨k, hk, ?_⟩
    exact σ.injective (by rw [map_pow, map_one]; exact hzk)
  have hroot_surj : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ∃ σ : K →+* ℂ, σ α = z := by
    intro z hz
    have hz0 : (P.map (Int.castRingHom ℂ)).eval z = 0 :=
      Polynomial.IsRoot.def.mp ((Polynomial.mem_roots (hPmon.map _).ne_zero).mp hz)
    have hmin_z : Polynomial.aeval z (minpoly ℚ α) = 0 := by
      rw [hminQ, Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ := by ext n; simp
      rw [hcomp]
      simpa [Polynomial.eval_map] using hz0
    let eQ : IntermediateField.adjoin ℚ ({α} : Set K) ≃ₐ[ℚ] AdjoinRoot (minpoly ℚ α) :=
      (IntermediateField.adjoinRootEquivAdjoin ℚ hα_int_Q).symm
    let φ0 : AdjoinRoot (minpoly ℚ α) →ₐ[ℚ] ℂ :=
      AdjoinRoot.liftAlgHom (minpoly ℚ α) (Algebra.ofId ℚ ℂ) z hmin_z
    let φ : IntermediateField.adjoin ℚ ({α} : Set K) →ₐ[ℚ] ℂ := φ0.comp eQ.toAlgHom
    let _ : Algebra (IntermediateField.adjoin ℚ ({α} : Set K)) ℂ := φ.toRingHom.toAlgebra
    let σ : K →ₐ[IntermediateField.adjoin ℚ ({α} : Set K)] ℂ := IsAlgClosed.lift
    refine ⟨σ.toRingHom, ?_⟩
    have hcomm := σ.commutes ⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)⟩
    have h1 : φ ⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)⟩ = z := by
      have heq_root : eQ ⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)⟩ =
          AdjoinRoot.root (minpoly ℚ α) := by
        rw [show (⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)⟩ : _) =
          IntermediateField.AdjoinSimple.gen ℚ α from rfl]
        exact IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen ℚ hα_int_Q
      change φ0 (eQ ⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)⟩) = z
      rw [heq_root]
      dsimp only [φ0]
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
    exact hcomm.trans h1
  have hH_ge_M : Real.log (pmahler P) ≤ Height.logHeight₁ α := by
    have hsum_emb : ∑ σ : K →+* ℂ, Real.posLog ‖σ α‖ =
        ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w α) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := NumberField.InfinitePlace.mk)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hcard :
          (Finset.univ.filter (fun σ : K →+* ℂ => NumberField.InfinitePlace.mk σ = w)).card =
            w.mult :=
        NumberField.InfinitePlace.card_filter_mk_eq w
      calc ∑ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => NumberField.InfinitePlace.mk σ = w),
            Real.posLog ‖σ α‖
          = ∑ _σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => NumberField.InfinitePlace.mk σ = w),
              Real.posLog (w α) :=
            Finset.sum_congr rfl fun σ hσ => by rw [← (Finset.mem_filter.mp hσ).2]; rfl
        _ = (w.mult : ℝ) * Real.posLog (w α) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hlogM_eq : Real.log (pmahler P) =
        ∑ z ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset, Real.posLog ‖z‖ := by
      have hsepQ : (P.map (algebraMap ℤ ℚ)).Separable :=
        ((Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hPmon.isPrimitive).mp hPirr).separable
      have hsepC : (P.map (Int.castRingHom ℂ)).Separable := by
        have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) := by ext n; simp
        rw [hcomp, ← Polynomial.map_map]
        exact hsepQ.map
      have hnod : (P.map (Int.castRingHom ℂ)).roots.Nodup := Polynomial.nodup_roots hsepC
      unfold pmahler LehmerDobrowolski.mahler
      rw [hPmon.leadingCoeff, Int.cast_one, norm_one, one_mul,
        show ((P.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod =
          ∏ z ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset, max (1 : ℝ) ‖z‖ by
            rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
              Multiset.dedup_eq_self.mpr hnod],
        Real.log_prod (fun z _ => (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne')]
      exact Finset.sum_congr rfl fun z _ => (Real.posLog_eq_log_max_one (norm_nonneg z)).symm
    have hsurj_le : ∑ z ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset, Real.posLog ‖z‖ ≤
        ∑ σ : K →+* ℂ, Real.posLog ‖σ α‖ := by
      have hpick : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset, ∃ σ : K →+* ℂ, σ α = z :=
        fun z hz => hroot_surj z (Multiset.mem_toFinset.mp hz)
      choose σof hσof using fun z : (P.map (Int.castRingHom ℂ)).roots.toFinset => hpick z.1 z.2
      rw [← Finset.sum_coe_sort ((P.map (Int.castRingHom ℂ)).roots.toFinset)]
      calc ∑ z : (P.map (Int.castRingHom ℂ)).roots.toFinset, Real.posLog ‖z.1‖
          = ∑ z : (P.map (Int.castRingHom ℂ)).roots.toFinset, Real.posLog ‖σof z α‖ :=
            Finset.sum_congr rfl fun z _ => by rw [hσof z]
        _ ≤ ∑ σ ∈ Finset.univ.image σof, Real.posLog ‖σ α‖ := by
            rw [Finset.sum_image (fun z₁ _ z₂ _ h =>
              Subtype.ext (by rw [← hσof z₁, ← hσof z₂, h]))]
        _ ≤ ∑ σ : K →+* ℂ, Real.posLog ‖σ α‖ :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Real.posLog_nonneg
    rw [NumberField.logHeight₁_eq]
    have hfin_nn : 0 ≤ ∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v α) :=
      finsum_nonneg fun _ => Real.posLog_nonneg
    linarith [hlogM_eq, hsurj_le, hsum_emb]
  exact (mahlerLower_anti hd'_pos hd'_le).trans
    ((log_mahler_ge_mahlerLower d' P rfl hPmon hPirr hd'_pos hM_gt1).trans hH_ge_M)

private lemma non_torsion_of_indep {K : Type} [Field K] {r : ℕ} {u : Fin r → K}
    (hu_ind : ∀ t : Fin r → ℤ, (∏ i, (u i) ^ (t i)) = 1 → t = 0) (i : Fin r) :
    ¬ ∃ k : ℕ, 0 < k ∧ (u i) ^ k = 1 := by
  rintro ⟨k, hk, huk⟩
  let t : Fin r → ℤ := Function.update 0 i (k : ℤ)
  have hprod : (∏ j : Fin r, (u j) ^ (t j)) = 1 := by
    rw [Finset.prod_eq_single i]
    · simp [t, huk]
    · intro j _ hji; simp [t, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have ht0 := hu_ind t hprod
  have hti : t i = 0 := congrFun ht0 i
  simp only [t, Function.update_self] at hti
  omega

private lemma exp_one_le_one_add_inv_pow (r : ℕ) (hr : 1 ≤ r) :
    Real.exp 1 ≤ (((r : ℝ) + 1) / (r : ℝ)) ^ (r + 1) := by
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hpos : (0 : ℝ) < (r : ℝ) / ((r : ℝ) + 1) := by positivity
  have h1 : Real.log ((r : ℝ) / ((r : ℝ) + 1)) ≤ (r : ℝ) / ((r : ℝ) + 1) - 1 :=
    Real.log_le_sub_one_of_pos hpos
  have h2 : Real.log (((r : ℝ) + 1) / (r : ℝ)) = -Real.log ((r : ℝ) / ((r : ℝ) + 1)) := by
    rw [← Real.log_inv, inv_div]
  have h3 : (1 : ℝ) / ((r : ℝ) + 1) ≤ Real.log (((r : ℝ) + 1) / (r : ℝ)) := by
    have hsub : (r : ℝ) / ((r : ℝ) + 1) - 1 = -(1 / ((r : ℝ) + 1)) := by
      field_simp [show (r : ℝ) + 1 ≠ 0 by positivity]; ring
    linarith
  have h4 : (1 : ℝ) ≤ ((r : ℝ) + 1) * Real.log (((r : ℝ) + 1) / (r : ℝ)) := by
    have := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ (r : ℝ) + 1 by positivity)
    rwa [mul_one_div_cancel (by positivity : ((r : ℝ) + 1) ≠ 0)] at this
  calc Real.exp 1 ≤ Real.exp (((r : ℝ) + 1) * Real.log (((r : ℝ) + 1) / (r : ℝ))) :=
        Real.exp_le_exp.mpr h4
    _ = Real.exp (Real.log ((((r : ℝ) + 1) / (r : ℝ)) ^ (r + 1))) := by
        rw [Real.log_pow]; push_cast; rfl
    _ = (((r : ℝ) + 1) / (r : ℝ)) ^ (r + 1) := Real.exp_log (by positivity)

private lemma factorial_le_exp_mul : ∀ r : ℕ, 1 ≤ r →
    (r.factorial : ℝ) ≤ Real.exp 1 * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r
  | 0, h => by omega
  | 1, _ => by
    simp only [Nat.factorial_one, Nat.cast_one, pow_one, mul_one]
    rw [mul_one_div_cancel (Real.exp_ne_zero 1)]
  | r + 2, _ => by
    have hr1 : 1 ≤ r + 1 := by omega
    have ih := factorial_le_exp_mul (r + 1) hr1
    have he := exp_one_le_one_add_inv_pow (r + 1) hr1
    have hpos_r1 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hstep : Real.exp 1 * ((r + 1 : ℕ) : ℝ) ^ (r + 2) ≤ ((r + 2 : ℕ) : ℝ) ^ (r + 2) := by
      have h1 := mul_le_mul_of_nonneg_right he (show (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ (r + 2) by positivity)
      have hdiv : ((((r + 1 : ℕ) : ℝ) + 1) / ((r + 1 : ℕ) : ℝ)) ^ (r + 2) *
          ((r + 1 : ℕ) : ℝ) ^ (r + 2) = ((r + 2 : ℕ) : ℝ) ^ (r + 2) := by
        rw [← mul_pow, div_mul_cancel₀ _ hpos_r1.ne']
        push_cast; ring_nf
      linarith
    have hfact : ((r + 2).factorial : ℝ) = ((r + 2 : ℕ) : ℝ) * ((r + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfact]
    calc ((r + 2 : ℕ) : ℝ) * ((r + 1).factorial : ℝ)
        ≤ ((r + 2 : ℕ) : ℝ) * (Real.exp 1 * ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = Real.exp 1 * ((r + 2 : ℕ) : ℝ) *
            ((Real.exp 1 * ((r + 1 : ℕ) : ℝ) ^ (r + 2)) / (Real.exp 1) ^ (r + 2)) := by
          rw [div_pow, pow_succ, pow_succ]
          field_simp [he_pos.ne']; ring
      _ ≤ Real.exp 1 * ((r + 2 : ℕ) : ℝ) *
            (((r + 2 : ℕ) : ℝ) ^ (r + 2) / (Real.exp 1) ^ (r + 2)) := by
          gcongr
      _ = Real.exp 1 * ((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) / Real.exp 1) ^ (r + 2) := by
          rw [div_pow]

private lemma a_le_stirling {s : ℕ} (hs : 2 ≤ s) :
    ((s - 1).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (s - 2) ≤
      2 * (Real.exp 1) ^ 2 * (s : ℝ) ^ 2 *
        ((s : ℝ) ^ 2 / (2 * (Real.exp 1) ^ 2)) ^ (s - 1) := by
  have hr : 1 ≤ s - 1 := by omega
  have hf := factorial_le_exp_mul (s - 1) hr
  have hle_s : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s 1
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hf2 : ((s - 1).factorial : ℝ) ≤ Real.exp 1 * (s : ℝ) * ((s : ℝ) / Real.exp 1) ^ (s - 1) := by
    calc ((s - 1).factorial : ℝ)
        ≤ Real.exp 1 * ((s - 1 : ℕ) : ℝ) * (((s - 1 : ℕ) : ℝ) / Real.exp 1) ^ (s - 1) := hf
      _ ≤ Real.exp 1 * (s : ℝ) * ((s : ℝ) / Real.exp 1) ^ (s - 1) := by gcongr
  have hsq : ((s - 1).factorial : ℝ) ^ 2 ≤
      (Real.exp 1) ^ 2 * (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 / (Real.exp 1) ^ 2) ^ (s - 1) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hf2 2
    calc ((s - 1).factorial : ℝ) ^ 2
        ≤ (Real.exp 1 * (s : ℝ) * ((s : ℝ) / Real.exp 1) ^ (s - 1)) ^ 2 := h1
      _ = (Real.exp 1) ^ 2 * (s : ℝ) ^ 2 * (((s : ℝ) / Real.exp 1) ^ 2) ^ (s - 1) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (s - 1) 2]
      _ = (Real.exp 1) ^ 2 * (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 / (Real.exp 1) ^ 2) ^ (s - 1) := by
          rw [div_pow]
  have h2pow : (2 : ℝ) ^ (s - 1) = 2 * (2 : ℝ) ^ (s - 2) := by
    conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega, pow_succ']
  rw [div_pow, mul_pow]
  have hden : (0 : ℝ) < (2 : ℝ) ^ (s - 2) := by positivity
  calc ((s - 1).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (s - 2)
      ≤ ((Real.exp 1) ^ 2 * (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 / (Real.exp 1) ^ 2) ^ (s - 1)) /
          (2 : ℝ) ^ (s - 2) := div_le_div_of_nonneg_right hsq hden.le
    _ = 2 * (Real.exp 1) ^ 2 * (s : ℝ) ^ 2 *
          (((s : ℝ) ^ 2) ^ (s - 1) / ((2 : ℝ) ^ (s - 1) * ((Real.exp 1) ^ 2) ^ (s - 1))) := by
        rw [div_pow, h2pow]
        field_simp [hden.ne', he_pos.ne']

private lemma a_le_s_pow {s : ℕ} (hs : 2 ≤ s) :
    ((s - 1).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (s - 2) ≤ (s : ℝ) ^ (2 * s) := by
  have h1 : ((s - 1).factorial : ℝ) ≤ (s : ℝ) ^ (s - 1) := by
    have : ∀ n : ℕ, n.factorial ≤ n ^ n := by
      intro n; induction n with
      | zero => simp
      | succ k ih =>
        rw [Nat.factorial_succ, pow_succ']
        exact Nat.mul_le_mul_left (k + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))
    have hle : ((s - 1).factorial : ℝ) ≤ ((s - 1 : ℕ) : ℝ) ^ (s - 1) := by exact_mod_cast this (s - 1)
    exact hle.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le s 1) _)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (s - 2) := one_le_pow₀ (by norm_num)
  calc ((s - 1).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (s - 2)
      ≤ ((s - 1).factorial : ℝ) ^ 2 / 1 := div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one h2
    _ = ((s - 1).factorial : ℝ) ^ 2 := div_one _
    _ ≤ ((s : ℝ) ^ (s - 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    _ = (s : ℝ) ^ (2 * (s - 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ (s : ℝ) ^ (2 * s) := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ s by omega)) (by omega)

private lemma two_pow_pred_le_fact_sq : ∀ r : ℕ, 2 ^ (r - 1) ≤ r.factorial ^ 2
  | 0 => by simp
  | 1 => by simp
  | r + 2 => by
    have ih := two_pow_pred_le_fact_sq (r + 1)
    have h1 : (r + 2) - 1 = (r + 1 - 1) + 1 := by omega
    rw [h1, pow_succ, Nat.factorial_succ, mul_pow]
    have hge2 : 2 ≤ (r + 2) ^ 2 := by rw [sq]; nlinarith
    calc 2 ^ (r + 1 - 1) * 2
        ≤ (r + 1).factorial ^ 2 * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ (r + 1).factorial ^ 2 * (r + 2) ^ 2 := Nat.mul_le_mul_left _ hge2
      _ = (r + 2) ^ 2 * (r + 1).factorial ^ 2 := Nat.mul_comm _ _

private lemma one_le_a {s : ℕ} (hs : 2 ≤ s) :
    (1 : ℝ) ≤ ((s - 1).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (s - 2) := by
  rw [one_le_div (by positivity)]
  have : s - 2 = (s - 1) - 1 := by omega
  rw [this]
  exact_mod_cast two_pow_pred_le_fact_sq (s - 1)

private lemma q_div_log_le {q p : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    (q : ℝ) / Real.log (q : ℝ) ≤ 2 * ((p : ℝ) / max 1 (Real.log (p : ℝ))) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpR : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  by_cases hp2 : p = 2
  · have hq2 : q = 2 := by omega
    subst hp2; subst hq2
    push_cast
    have hlt1 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [max_eq_left hlt1, div_one]
    have hgt : (0.69 : ℝ) ≤ Real.log (2 : ℝ) := by linarith [Real.log_two_gt_d9]
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]; norm_num; linarith
  · have hp3 : 3 ≤ p := by omega
    have hlogp_ge1 : (1 : ℝ) ≤ Real.log (p : ℝ) := by
      have h3 : (1 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
      exact h3.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hp3))
    rw [max_eq_right hlogp_ge1]
    by_cases hq2 : q = 2
    · subst hq2
      have hpe : Real.exp 1 ≤ (p : ℝ) / Real.log (p : ℝ) := by
        have h1 : Real.log ((p : ℝ) / Real.exp 1) ≤ (p : ℝ) / Real.exp 1 - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div (by positivity) (Real.exp_ne_zero 1), Real.log_exp] at h1
        have h2 : Real.log (p : ℝ) ≤ (p : ℝ) / Real.exp 1 := by linarith
        rw [le_div_iff₀ (by linarith)]
        have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
        rwa [mul_div_cancel₀ _ (Real.exp_ne_zero 1)] at h3
      have h2l : (2 : ℝ) / Real.log (2 : ℝ) ≤ 2 * Real.exp 1 := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        have h1 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have h2 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        nlinarith
      exact h2l.trans (by linarith)
    · have hq3 : 3 ≤ q := by omega
      have hlogq_ge1 : (1 : ℝ) ≤ Real.log (q : ℝ) := by
        have h3 : (1 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
        exact h3.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hq3))
      have hdiv_ge1 : (1 : ℝ) ≤ (p : ℝ) / (q : ℝ) := (one_le_div (by linarith)).mpr hpR
      have h1 : Real.log ((p : ℝ) / (q : ℝ)) ≤ ((p : ℝ) / (q : ℝ) - 1) * Real.log (q : ℝ) := by
        have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (p : ℝ) / (q : ℝ) by positivity)
        nlinarith
      rw [Real.log_div (by linarith) (by linarith)] at h1
      have h2 : Real.log (p : ℝ) ≤ (p : ℝ) / (q : ℝ) * Real.log (q : ℝ) := by linarith
      have h3 : (q : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) * Real.log (q : ℝ) := by
        have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (q : ℝ) by linarith)
        rwa [← mul_assoc, mul_div_cancel₀ _ (by linarith : (q : ℝ) ≠ 0)] at this
      have h4 : (q : ℝ) / Real.log (q : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) := by
        rw [div_le_div_iff₀ hlogq_pos (by linarith)]; exact h3
      have h5 : 0 ≤ (p : ℝ) / Real.log (p : ℝ) := by positivity
      linarith

private lemma bound_log_total {d s q : ℕ} {a M RT P δ : ℝ}
    (hd : 1 ≤ d) (hs : 2 ≤ s) (hq : 2 ≤ q)
    (ha_pos : 0 < a) (hM_pos : 0 < M) (hRT_pos : 0 < RT) (hP_pos : 0 < P) (hδ_pos : 0 < δ)
    (ha_pow : a ≤ (s : ℝ) ^ (2 * s))
    (hMP_ub : M * P / δ ≤ (M * a / (d : ℝ) ^ (s - 1)) * (1 / δ) * RT)
    (hinv_ub : 1 / δ ≤ 32 * a * (s : ℝ) ^ 4 * (d : ℝ) ^ (s + 2) * (8 * Real.exp 1) ^ (2 * (s + 1)) * (q : ℝ))
    (hM_eq : M = 2 * Real.exp (((s : ℝ) + 1) * (6 * (s : ℝ) + 5)) * (d : ℝ) ^ (3 * s) *
      Real.log (2 * (d : ℝ)) * (q : ℝ) ^ (s + 1)) :
    max 1 (Real.log (M * P / δ)) ≤
      (22 * (s : ℝ) ^ 2 + 5 * (s : ℝ) * Real.log (d : ℝ) + ((s : ℝ) + 2) * Real.log (q : ℝ)) +
        max 1 (Real.log RT) := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hlog2d_pos : 0 < Real.log (2 * (d : ℝ)) := Real.log_pos (by linarith only [hdR])
  have hlog2d_le : Real.log (2 * (d : ℝ)) ≤ (d : ℝ) := by
    have := log_le_half (show (0 : ℝ) < 2 * (d : ℝ) by positivity); linarith only [this]
  have hlog_a : Real.log a ≤ 2 * (s : ℝ) * Real.log (s : ℝ) := by
    have h1 := Real.log_le_log ha_pos ha_pow
    rw [Real.log_pow] at h1; push_cast at h1; exact h1
  have hlog_inv_δ : Real.log (1 / δ) ≤
      Real.log 32 + 2 * (s : ℝ) * Real.log (s : ℝ) + 4 * Real.log (s : ℝ) +
      ((s : ℝ) + 2) * Real.log (d : ℝ) + (2 * (s : ℝ) + 2) * Real.log (8 * Real.exp 1) + Real.log (q : ℝ) := by
    have hlog := Real.log_le_log (by positivity) hinv_ub
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith only [hlog, hlog_a]
  have hlog_Ma : Real.log (M * a / (d : ℝ) ^ (s - 1)) ≤
      Real.log 2 + ((s : ℝ) + 1) * (6 * (s : ℝ) + 5) + (2 * (s : ℝ) + 2) * Real.log (d : ℝ) +
      ((s : ℝ) + 1) * Real.log (q : ℝ) + 2 * (s : ℝ) * Real.log (s : ℝ) := by
    have hMa_eq : M * a / (d : ℝ) ^ (s - 1) =
        2 * Real.exp (((s : ℝ) + 1) * (6 * (s : ℝ) + 5)) * (d : ℝ) ^ (2 * s + 1) *
          Real.log (2 * (d : ℝ)) * (q : ℝ) ^ (s + 1) * a := by
      rw [hM_eq]
      have hdpow : (d : ℝ) ^ (3 * s) = (d : ℝ) ^ (2 * s + 1) * (d : ℝ) ^ (s - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hdpow]
      field_simp [show (d : ℝ) ^ (s - 1) ≠ 0 by positivity]
    rw [hMa_eq,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, Real.log_pow]
    have hll : Real.log (Real.log (2 * (d : ℝ))) ≤ Real.log (d : ℝ) :=
      Real.log_le_log hlog2d_pos hlog2d_le
    push_cast
    linarith only [hll, hlog_a]
  have hlog_tot : Real.log (M * P / δ) ≤
      Real.log (M * a / (d : ℝ) ^ (s - 1)) + Real.log (1 / δ) + Real.log RT := by
    have h1 := Real.log_le_log (by positivity) hMP_ub
    rwa [Real.log_mul (by positivity) hRT_pos.ne',
      Real.log_mul (by positivity) (by positivity)] at h1
  have hlog32 : Real.log 32 ≤ 4 := by
    have h32 : (32 : ℝ) = 2 ^ (5 : ℕ) := by norm_num
    rw [h32, Real.log_pow]; push_cast; linarith only [Real.log_two_lt_d9]
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hlog8e : Real.log (8 * Real.exp 1) ≤ 3.1 := by
    have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [Real.log_mul (by norm_num) he_pos.ne', h8, Real.log_pow, Real.log_exp]
    push_cast; linarith only [Real.log_two_lt_d9]
  have hlogs : Real.log (s : ℝ) ≤ (s : ℝ) / 2 := log_le_half (by linarith only [hsR])
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hdR
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith only [hqR])
  have hs_logs : 4 * (s : ℝ) * Real.log (s : ℝ) ≤ 2 * (s : ℝ) ^ 2 := by nlinarith only [hsR, hlogs]
  have hlogd_coeff : ((s : ℝ) + 2 + (2 * (s : ℝ) + 2)) * Real.log (d : ℝ) ≤ 5 * (s : ℝ) * Real.log (d : ℝ) := by
    nlinarith only [hsR, hlogd_nn]
  have h8e_term : (2 * (s : ℝ) + 2) * Real.log (8 * Real.exp 1) ≤ (2 * (s : ℝ) + 2) * 3.1 := by
    nlinarith only [hsR, hlog8e]
  have hbase_le : Real.log (M * a / (d : ℝ) ^ (s - 1)) + Real.log (1 / δ) ≤
      22 * (s : ℝ) ^ 2 + 5 * (s : ℝ) * Real.log (d : ℝ) + ((s : ℝ) + 2) * Real.log (q : ℝ) := by
    nlinarith only [hlog_Ma, hlog_inv_δ, hlog32, hlog2_le1, hlogs, hs_logs, hlogd_coeff, h8e_term, hsR]
  have hRT_le : Real.log RT ≤ max 1 (Real.log RT) := le_max_right _ _
  have hmax1 : (1 : ℝ) ≤ max 1 (Real.log RT) := le_max_left _ _
  have h1_le : (1 : ℝ) ≤ (22 * (s : ℝ) ^ 2 + 5 * (s : ℝ) * Real.log (d : ℝ) +
      ((s : ℝ) + 2) * Real.log (q : ℝ)) + max 1 (Real.log RT) := by
    nlinarith only [hsR, hlogd_nn, hlogq_nn, hmax1]
  exact max_le h1_le (by linarith only [hlog_tot, hbase_le, hRT_le])

private lemma bound_q_dist {d s q p : ℕ} {RT L : ℝ}
    (hd : 1 ≤ d) (hs : 2 ≤ s) (hq : 2 ≤ q) (hqp : q ≤ p)
    (hL : L ≤ (22 * (s : ℝ) ^ 2 + 5 * (s : ℝ) * Real.log (d : ℝ) + ((s : ℝ) + 2) * Real.log (q : ℝ)) +
      max 1 (Real.log RT)) :
    ((q : ℝ) / Real.log (q : ℝ)) * L ≤
      48 * (s : ℝ) ^ 2 * (d : ℝ) * (p : ℝ) *
        (1 + max 1 (Real.log RT) / max 1 (Real.log (p : ℝ))) := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpR : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith only [hqR])
  have hlogq_lb : (1 / 2 : ℝ) ≤ Real.log (q : ℝ) := by
    have : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    exact this.trans (Real.log_le_log (by norm_num) hqR)
  have hq_le_2p : (q : ℝ) / Real.log (q : ℝ) ≤ 2 * (p : ℝ) := by
    rw [div_le_iff₀ hlogq_pos]; nlinarith only [hqR, hqpR, hlogq_lb]
  have hlogd_half : Real.log (d : ℝ) ≤ (d : ℝ) / 2 := log_le_half (by linarith only [hdR])
  have hq_main := q_div_log_le hq hqp
  have hmaxRT_nn : 0 ≤ max 1 (Real.log RT) := le_trans zero_le_one (le_max_left _ _)
  have hterm1 : ((q : ℝ) / Real.log (q : ℝ)) *
      (22 * (s : ℝ) ^ 2 + 5 * (s : ℝ) * Real.log (d : ℝ) + ((s : ℝ) + 2) * Real.log (q : ℝ)) ≤
      48 * (s : ℝ) ^ 2 * (d : ℝ) * (p : ℝ) := by
    have hsplit : ((q : ℝ) / Real.log (q : ℝ)) *
        (22 * (s : ℝ) ^ 2 + 5 * (s : ℝ) * Real.log (d : ℝ) + ((s : ℝ) + 2) * Real.log (q : ℝ)) =
        ((q : ℝ) / Real.log (q : ℝ)) * (22 * (s : ℝ) ^ 2 + 5 * (s : ℝ) * Real.log (d : ℝ)) +
          ((s : ℝ) + 2) * (q : ℝ) := by
      field_simp [hlogq_pos.ne']
    rw [hsplit]
    have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hdR
    have hnn : 0 ≤ 22 * (s : ℝ) ^ 2 + 5 * (s : ℝ) * Real.log (d : ℝ) := by positivity
    have hpart1 : ((q : ℝ) / Real.log (q : ℝ)) * (22 * (s : ℝ) ^ 2 + 5 * (s : ℝ) * Real.log (d : ℝ)) ≤
        2 * (p : ℝ) * (22 * (s : ℝ) ^ 2 + 5 * (s : ℝ) * ((d : ℝ) / 2)) := by
      calc _ ≤ (2 * (p : ℝ)) * (22 * (s : ℝ) ^ 2 + 5 * (s : ℝ) * Real.log (d : ℝ)) :=
            mul_le_mul_of_nonneg_right hq_le_2p hnn
        _ ≤ (2 * (p : ℝ)) * (22 * (s : ℝ) ^ 2 + 5 * (s : ℝ) * ((d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (by nlinarith only [hsR, hlogd_half]) (by positivity)
    have hpart2 : ((s : ℝ) + 2) * (q : ℝ) ≤ ((s : ℝ) + 2) * (p : ℝ) :=
      mul_le_mul_of_nonneg_left hqpR (by positivity)
    have hcoef : 44 * (s : ℝ) ^ 2 + 5 * (s : ℝ) * (d : ℝ) + (s : ℝ) + 2 ≤
        48 * (s : ℝ) ^ 2 * (d : ℝ) := by
      have h1 : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 * (d : ℝ) := le_mul_of_one_le_right (sq_nonneg _) hdR
      have h2a : (s : ℝ) ≤ (s : ℝ) ^ 2 / 2 := by nlinarith only [hsR]
      have h2 : (s : ℝ) * (d : ℝ) ≤ (s : ℝ) ^ 2 * (d : ℝ) / 2 := by nlinarith only [h2a, hdR]
      have h3 : (s : ℝ) ≤ (s : ℝ) ^ 2 * (d : ℝ) / 2 := by linarith only [h1, h2a]
      have h4 : (2 : ℝ) ≤ (s : ℝ) ^ 2 * (d : ℝ) / 2 := by linarith only [hsR, h3]
      linarith only [h1, h2, h3, h4]
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := by positivity
    nlinarith only [hpart1, hpart2, hcoef, hp_nn]
  have hterm2 : ((q : ℝ) / Real.log (q : ℝ)) * max 1 (Real.log RT) ≤
      48 * (s : ℝ) ^ 2 * (d : ℝ) * (p : ℝ) * (max 1 (Real.log RT) / max 1 (Real.log (p : ℝ))) := by
    have h2le : (2 : ℝ) ≤ 48 * (s : ℝ) ^ 2 * (d : ℝ) := by nlinarith only [hsR, hdR]
    have hmaxp_pos : 0 < max 1 (Real.log (p : ℝ)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc ((q : ℝ) / Real.log (q : ℝ)) * max 1 (Real.log RT)
        ≤ (2 * ((p : ℝ) / max 1 (Real.log (p : ℝ)))) * max 1 (Real.log RT) :=
          mul_le_mul_of_nonneg_right hq_main hmaxRT_nn
      _ = 2 * ((p : ℝ) * (max 1 (Real.log RT) / max 1 (Real.log (p : ℝ)))) := by ring
      _ ≤ (48 * (s : ℝ) ^ 2 * (d : ℝ)) * ((p : ℝ) * (max 1 (Real.log RT) / max 1 (Real.log (p : ℝ)))) :=
          mul_le_mul_of_nonneg_right h2le (by positivity)
      _ = 48 * (s : ℝ) ^ 2 * (d : ℝ) * (p : ℝ) * (max 1 (Real.log RT) / max 1 (Real.log (p : ℝ))) := by ring
  calc ((q : ℝ) / Real.log (q : ℝ)) * L
      ≤ ((q : ℝ) / Real.log (q : ℝ)) *
          ((22 * (s : ℝ) ^ 2 + 5 * (s : ℝ) * Real.log (d : ℝ) + ((s : ℝ) + 2) * Real.log (q : ℝ)) +
            max 1 (Real.log RT)) := mul_le_mul_of_nonneg_left hL (by positivity)
    _ = ((q : ℝ) / Real.log (q : ℝ)) *
          (22 * (s : ℝ) ^ 2 + 5 * (s : ℝ) * Real.log (d : ℝ) + ((s : ℝ) + 2) * Real.log (q : ℝ)) +
        ((q : ℝ) / Real.log (q : ℝ)) * max 1 (Real.log RT) := mul_add _ _ _
    _ ≤ 48 * (s : ℝ) ^ 2 * (d : ℝ) * (p : ℝ) +
        48 * (s : ℝ) ^ 2 * (d : ℝ) * (p : ℝ) * (max 1 (Real.log RT) / max 1 (Real.log (p : ℝ))) := by
        linarith only [hterm1, hterm2]
    _ = 48 * (s : ℝ) ^ 2 * (d : ℝ) * (p : ℝ) *
          (1 + max 1 (Real.log RT) / max 1 (Real.log (p : ℝ))) := by ring

private lemma bound_core_factor {d s : ℕ} {A a : ℝ}
    (hd : 1 ≤ d) (hs : 2 ≤ s) (hA_pos : 0 < A) (ha_pos : 0 < a)
    (hA_ub : A ≤ (16 * Real.exp 1 * (d : ℝ)) ^ (2 * (s + 1)) * (s : ℝ) ^ 3 * (d : ℝ) ^ 2)
    (ha_st : a ≤ 2 * (Real.exp 1) ^ 2 * (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 / (2 * (Real.exp 1) ^ 2)) ^ (s - 1)) :
    (s : ℝ) * A * (d : ℝ) * a * (48 * (s : ℝ) ^ 2 * (d : ℝ)) ≤
      (d : ℝ) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set e : ℝ := Real.exp 1
  have he_pos : 0 < e := Real.exp_pos 1
  have hpow_cancel : (16 * e * (d : ℝ)) ^ (2 * (s + 1)) *
      ((s : ℝ) ^ 2 / (2 * e ^ 2)) ^ (s - 1) =
      (16 * e * (d : ℝ)) ^ 4 * (1 / 2 : ℝ) ^ (s - 1) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s - 1)) := by
    have hexp : 2 * (s + 1) = 4 + 2 * (s - 1) := by omega
    rw [hexp, pow_add, mul_assoc ((16 * e * (d : ℝ)) ^ 4), mul_assoc ((16 * e * (d : ℝ)) ^ 4)]
    congr 1
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    congr 1
    field_simp [he_pos.ne']
  have hhalf_le : (1 / 2 : ℝ) ^ (s - 1) ≤ 1 / 2 := by
    have hr : 1 ≤ s - 1 := by omega
    calc (1 / 2 : ℝ) ^ (s - 1) ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
      _ = 1 / 2 := pow_one _
  have he6 : e ^ 6 ≤ 405 := by
    have hlt : e ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
    calc e ^ 6 ≤ (2.72 : ℝ) ^ 6 := pow_le_pow_left₀ he_pos.le hlt 6
      _ ≤ 405 := by norm_num
  have hconst : 96 * e ^ 6 * 16 ^ 4 * (1 / 2 : ℝ) ^ (s - 1) ≤ (16 : ℝ) ^ 8 := by
    have h1 : 96 * e ^ 6 * 16 ^ 4 ≤ 96 * 405 * 16 ^ 4 := by nlinarith only [he6]
    have h2 : 96 * e ^ 6 * 16 ^ 4 * (1 / 2 : ℝ) ^ (s - 1) ≤ (96 * 405 * 16 ^ 4) * (1 / 2) :=
      mul_le_mul h1 hhalf_le (by positivity) (by norm_num)
    linarith only [h2]
  have h8_split : (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) =
      (16 : ℝ) ^ 8 * (d : ℝ) ^ 8 * (s : ℝ) ^ 8 * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s - 1)) := by
    have hexp : 2 * (s + 3) = 8 + 2 * (s - 1) := by omega
    rw [hexp, pow_add]; ring
  have hAa : A * a ≤ ((16 * e * (d : ℝ)) ^ (2 * (s + 1)) * (s : ℝ) ^ 3 * (d : ℝ) ^ 2) *
      (2 * e ^ 2 * (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 / (2 * e ^ 2)) ^ (s - 1)) :=
    mul_le_mul hA_ub ha_st ha_pos.le (by positivity)
  calc (s : ℝ) * A * (d : ℝ) * a * (48 * (s : ℝ) ^ 2 * (d : ℝ))
      = (A * a) * (48 * (s : ℝ) ^ 3 * (d : ℝ) ^ 2) := by ring
    _ ≤ (((16 * e * (d : ℝ)) ^ (2 * (s + 1)) * (s : ℝ) ^ 3 * (d : ℝ) ^ 2) *
          (2 * e ^ 2 * (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 / (2 * e ^ 2)) ^ (s - 1))) *
          (48 * (s : ℝ) ^ 3 * (d : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hAa (by positivity)
    _ = 96 * e ^ 2 * (d : ℝ) ^ 4 * (s : ℝ) ^ 8 *
          ((16 * e * (d : ℝ)) ^ (2 * (s + 1)) * ((s : ℝ) ^ 2 / (2 * e ^ 2)) ^ (s - 1)) := by ring
    _ = 96 * e ^ 2 * (d : ℝ) ^ 4 * (s : ℝ) ^ 8 *
          ((16 * e * (d : ℝ)) ^ 4 * (1 / 2 : ℝ) ^ (s - 1) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s - 1))) := by
        rw [hpow_cancel]
    _ = (96 * e ^ 6 * 16 ^ 4 * (1 / 2 : ℝ) ^ (s - 1)) *
          ((d : ℝ) ^ 8 * (s : ℝ) ^ 8 * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s - 1))) := by ring
    _ ≤ (16 : ℝ) ^ 8 * ((d : ℝ) ^ 8 * (s : ℝ) ^ 8 * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s - 1))) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) := by rw [h8_split]; ring
    _ ≤ (d : ℝ) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) :=
        le_mul_of_one_le_left (by positivity) hdR

private lemma finite_log_bound_core {d s q p : ℕ} {RT V H : ℝ}
    (hd : 1 ≤ d) (hs : 2 ≤ s) (hq : 2 ≤ q) (hqp : q ≤ p)
    (hH : 0 < H)
    (hV_lb : ((1 : ℝ) / (192 * (d : ℝ))) ^ (s - 1) ≤ V)
    (hV_ub : V ≤ (((s - 1).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (s - 2)) * RT)
    (hEst : ∀ B : ℝ, 1 ≤ B → (∀ _ : Unit, 2 * (if d = 1 then (((s - 1).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (s - 2)) / Real.log 2 else (((s - 1).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (s - 2)) / 2 * (Real.log (3 * (d : ℝ))) ^ 3) * H ≤ B) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      let e := Real.exp 1
      let A := (16 * e * (d : ℝ)) ^ (2 * (s + 1)) * (s : ℝ) * Real.sqrt (s : ℝ) * Real.log (2 * (s : ℝ) * (d : ℝ)) * Real.log (2 * (d : ℝ))
      let J := (2 * (d : ℝ)) ^ (2 * s + 1) * Real.log (2 * (d : ℝ)) * (Real.log (3 * (d : ℝ))) ^ 3
      let M := 2 * Real.exp (((s : ℝ) + 1) * (6 * (s : ℝ) + 5)) * (d : ℝ) ^ (3 * s) * Real.log (2 * (d : ℝ)) * (q : ℝ) ^ (s + 1)
      let P := V / (d : ℝ) ^ (s - 1)
      H ≤ (s : ℝ) * (A * (d : ℝ) ^ s * (q : ℝ) / Real.log (q : ℝ) * max (P * max 1 (Real.log (M * P / δ))) (δ * B / J))) :
    H ≤ (d : ℝ) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) * (p : ℝ) *
      (1 + max 1 (Real.log RT) / max 1 (Real.log (p : ℝ))) * RT := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hq.trans hqp)
  set a : ℝ := ((s - 1).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (s - 2)
  set c : ℝ := if d = 1 then a / Real.log 2 else a / 2 * (Real.log (3 * (d : ℝ))) ^ 3
  have ha1 : 1 ≤ a := one_le_a hs
  have ha_pos : 0 < a := by linarith only [ha1]
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_lb
  have hRT_pos : 0 < RT := by nlinarith only [hV_pos, hV_ub, ha_pos]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3d_ge1 : (1 : ℝ) ≤ Real.log (3 * (d : ℝ)) := by
    have h3 : (1 : ℝ) ≤ Real.log 3 := by linarith only [Real.log_three_gt_d9]
    exact h3.trans (Real.log_le_log (by norm_num) (by linarith only [hdR]))
  have hc_ge : a ≤ 2 * c := by
    dsimp only [c]
    split_ifs with hd1
    · have hlt : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      have hdiv : a ≤ a / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr (by nlinarith only [ha_pos, hlt])
      linarith only [ha_pos, hdiv]
    · have h1 : (1 : ℝ) ≤ (Real.log (3 * (d : ℝ))) ^ 3 := one_le_pow₀ hlog3d_ge1
      nlinarith only [ha_pos, h1]
  have hc_pos : 0 < c := by linarith only [ha_pos, hc_ge]
  by_cases hsmall : 2 * c * H < 1
  · have hH_le_inva : H ≤ 1 / a := by
      have : a * H ≤ 1 := by nlinarith only [hH, hc_ge, hsmall]
      exact (le_div_iff₀ ha_pos).mpr (by linarith only [this])
    have hRT_lb : ((1 : ℝ) / (192 * (d : ℝ))) ^ (s - 1) / a ≤ RT :=
      (div_le_iff₀ ha_pos).mpr (by linarith only [hV_lb, hV_ub])
    have h192 : (1 : ℝ) ≤ (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) * ((1 : ℝ) / (192 * (d : ℝ))) ^ (s - 1) := by
      have hbase : (1 : ℝ) ≤ (16 * (d : ℝ) * (s : ℝ)) ^ 2 * ((1 : ℝ) / (192 * (d : ℝ))) := by
        rw [mul_one_div, one_le_div (by positivity)]
        have hsq : (16 * (d : ℝ) * (s : ℝ)) ^ 2 = 256 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2 := by ring
        have hd2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hdR]
        have hs2 : (4 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith only [hsR]
        nlinarith only [hsq, hd2, hs2, hdR]
      have hpow1 : (1 : ℝ) ≤ ((16 * (d : ℝ) * (s : ℝ)) ^ 2 * ((1 : ℝ) / (192 * (d : ℝ)))) ^ (s - 1) :=
        one_le_pow₀ hbase
      rw [mul_pow, ← pow_mul] at hpow1
      have hpow_le : (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s - 1)) ≤ (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) :=
        pow_le_pow_right₀ (by nlinarith only [hdR, hsR]) (by omega)
      exact hpow1.trans (mul_le_mul_of_nonneg_right hpow_le (by positivity))
    have hfac1 : (1 : ℝ) ≤ (d : ℝ) * (p : ℝ) * (1 + max 1 (Real.log RT) / max 1 (Real.log (p : ℝ))) := by
      have h1 : (0 : ℝ) ≤ max 1 (Real.log RT) / max 1 (Real.log (p : ℝ)) :=
        div_nonneg (le_trans zero_le_one (le_max_left _ _)) (le_trans zero_le_one (le_max_left _ _))
      have hdp : (1 : ℝ) ≤ (d : ℝ) * (p : ℝ) := by nlinarith only [hdR, hpR]
      nlinarith only [h1, hdp]
    calc H ≤ 1 / a := hH_le_inva
      _ ≤ (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) * (((1 : ℝ) / (192 * (d : ℝ))) ^ (s - 1) / a) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right h192 ha_pos.le
      _ ≤ (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) * RT :=
          mul_le_mul_of_nonneg_left hRT_lb (by positivity)
      _ ≤ ((d : ℝ) * (p : ℝ) * (1 + max 1 (Real.log RT) / max 1 (Real.log (p : ℝ)))) *
            ((16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) * RT) :=
          le_mul_of_one_le_left (by positivity) hfac1
      _ = (d : ℝ) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) * (p : ℝ) *
            (1 + max 1 (Real.log RT) / max 1 (Real.log (p : ℝ))) * RT := by ring
  push Not at hsmall
  set e : ℝ := Real.exp 1
  set A : ℝ := (16 * e * (d : ℝ)) ^ (2 * (s + 1)) * (s : ℝ) * Real.sqrt (s : ℝ) *
      Real.log (2 * (s : ℝ) * (d : ℝ)) * Real.log (2 * (d : ℝ))
  set J : ℝ := (2 * (d : ℝ)) ^ (2 * s + 1) * Real.log (2 * (d : ℝ)) * (Real.log (3 * (d : ℝ))) ^ 3
  set M : ℝ := 2 * Real.exp (((s : ℝ) + 1) * (6 * (s : ℝ) + 5)) * (d : ℝ) ^ (3 * s) *
      Real.log (2 * (d : ℝ)) * (q : ℝ) ^ (s + 1)
  set P : ℝ := V / (d : ℝ) ^ (s - 1)
  have he_pos : 0 < e := Real.exp_pos 1
  have hlog2d_pos : 0 < Real.log (2 * (d : ℝ)) := Real.log_pos (by linarith only [hdR])
  have hlog2sd_pos : 0 < Real.log (2 * (s : ℝ) * (d : ℝ)) := Real.log_pos (by nlinarith only [hsR, hdR])
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith only [hqR])
  have hA_pos : 0 < A := by positivity
  have hJ_pos : 0 < J := by positivity
  have hM_pos : 0 < M := by positivity
  have hP_pos : 0 < P := by positivity
  set Kpref : ℝ := (s : ℝ) * (A * (d : ℝ) ^ s * (q : ℝ) / Real.log (q : ℝ))
  have hKpref_pos : 0 < Kpref := by positivity
  set δ : ℝ := min (1 / 2) (J / (4 * c * Kpref))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  have hmain := hEst (2 * c * H) hsmall (fun _ => le_rfl) δ hδ_pos hδ_le
  dsimp only at hmain
  rw [← mul_assoc] at hmain
  change H ≤ Kpref * max (P * max 1 (Real.log (M * P / δ))) (δ * (2 * c * H) / J) at hmain
  have hbranch2 : Kpref * (δ * (2 * c * H) / J) ≤ H / 2 := by
    have hδ2 : δ ≤ J / (4 * c * Kpref) := min_le_right _ _
    have h1 : Kpref * (δ * (2 * c * H) / J) ≤ Kpref * ((J / (4 * c * Kpref)) * (2 * c * H) / J) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hδ2 (by positivity)) hJ_pos.le)
        hKpref_pos.le
    refine h1.trans_eq ?_
    field_simp [hJ_pos.ne', hc_pos.ne', hKpref_pos.ne']; ring
  have hbranch1 : H ≤ Kpref * (P * max 1 (Real.log (M * P / δ))) := by
    rcases le_total (P * max 1 (Real.log (M * P / δ))) (δ * (2 * c * H) / J) with hlt | hge
    · rw [max_eq_right hlt] at hmain; linarith only [hmain, hbranch2, hH]
    · rwa [max_eq_left hge] at hmain
  have hP_ub : P ≤ a * RT / (d : ℝ) ^ (s - 1) := div_le_div_of_nonneg_right hV_ub (by positivity)
  have hinv_δ : 1 / δ ≤ max 2 (4 * c * Kpref / J) := by
    dsimp only [δ]
    rcases le_total (1 / 2 : ℝ) (J / (4 * c * Kpref)) with h | h
    · rw [min_eq_left h]; norm_num
    · rw [min_eq_right h, one_div_div]; exact le_max_right _ _
  have hc_ub : c ≤ 2 * a * (Real.log (3 * (d : ℝ))) ^ 3 := by
    dsimp only [c]
    split_ifs with hd1
    · have hlog2_gt : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have h1 : a / Real.log 2 ≤ 2 * a := (div_le_iff₀ hlog2_pos).mpr (by nlinarith only [ha_pos, hlog2_gt])
      have h2 : (1 : ℝ) ≤ (Real.log (3 * (d : ℝ))) ^ 3 := one_le_pow₀ hlog3d_ge1
      nlinarith only [ha_pos, h1, h2]
    · have hnn : 0 ≤ (Real.log (3 * (d : ℝ))) ^ 3 := by positivity
      nlinarith only [ha_pos, hnn]
  have hlog2sd_le : Real.log (2 * (s : ℝ) * (d : ℝ)) ≤ (s : ℝ) * (d : ℝ) := by
    have := log_le_half (show (0 : ℝ) < 2 * (s : ℝ) * (d : ℝ) by positivity); linarith only [this]
  have hlog2d_le : Real.log (2 * (d : ℝ)) ≤ (d : ℝ) := by
    have := log_le_half (show (0 : ℝ) < 2 * (d : ℝ) by positivity); linarith only [this]
  have hsqrt_le : Real.sqrt (s : ℝ) ≤ (s : ℝ) := by
    calc Real.sqrt (s : ℝ) ≤ Real.sqrt ((s : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hsR])
      _ = (s : ℝ) := Real.sqrt_sq (by linarith only [hsR])
  have hA_step : A ≤ (16 * e * (d : ℝ)) ^ (2 * (s + 1)) * (s : ℝ) * (s : ℝ) * ((s : ℝ) * (d : ℝ)) * Real.log (2 * (d : ℝ)) := by
    dsimp only [A]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hlog2sd_le hlog2sd_pos.le (by positivity))
      hlog2d_pos.le
  have hA_ub : A ≤ (16 * e * (d : ℝ)) ^ (2 * (s + 1)) * (s : ℝ) ^ 3 * (d : ℝ) ^ 2 := by
    calc A ≤ (16 * e * (d : ℝ)) ^ (2 * (s + 1)) * (s : ℝ) * (s : ℝ) * ((s : ℝ) * (d : ℝ)) * Real.log (2 * (d : ℝ)) := hA_step
      _ ≤ (16 * e * (d : ℝ)) ^ (2 * (s + 1)) * (s : ℝ) * (s : ℝ) * ((s : ℝ) * (d : ℝ)) * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hlog2d_le (by positivity)
      _ = (16 * e * (d : ℝ)) ^ (2 * (s + 1)) * (s : ℝ) ^ 3 * (d : ℝ) ^ 2 := by ring
  have h4cKJ : 4 * c * Kpref / J ≤
      16 * a * (s : ℝ) ^ 4 * (d : ℝ) ^ (s + 2) * (8 * e) ^ (2 * (s + 1)) * ((q : ℝ) / Real.log (q : ℝ)) := by
    have hK_step : Kpref ≤ (s : ℝ) * (((16 * e * (d : ℝ)) ^ (2 * (s + 1)) * (s : ℝ) * (s : ℝ) * ((s : ℝ) * (d : ℝ)) *
        Real.log (2 * (d : ℝ))) * (d : ℝ) ^ s * (q : ℝ) / Real.log (q : ℝ)) := by
      dsimp only [Kpref]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA_step (by positivity)) (by positivity))
          hlogq_pos.le)
        (by positivity)
    have h1 : 4 * c * Kpref / J ≤
        4 * (2 * a * (Real.log (3 * (d : ℝ))) ^ 3) *
          ((s : ℝ) * (((16 * e * (d : ℝ)) ^ (2 * (s + 1)) * (s : ℝ) * (s : ℝ) * ((s : ℝ) * (d : ℝ)) *
            Real.log (2 * (d : ℝ))) * (d : ℝ) ^ s * (q : ℝ) / Real.log (q : ℝ))) / J :=
      div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hc_ub (by norm_num)) hK_step hKpref_pos.le (by positivity))
        hJ_pos.le
    refine h1.trans_eq ?_
    have h16 : (16 * e * (d : ℝ)) ^ (2 * (s + 1)) =
        2 * (d : ℝ) * (2 * (d : ℝ)) ^ (2 * s + 1) * (8 * e) ^ (2 * (s + 1)) := by
      rw [show (16 * e * (d : ℝ)) = (2 * (d : ℝ)) * (8 * e) by ring, mul_pow,
        show 2 * (s + 1) = (2 * s + 1) + 1 by omega, pow_succ]
      ring
    dsimp only [J]
    rw [h16]
    have hJ0 : (2 * (d : ℝ)) ^ (2 * s + 1) ≠ 0 := by positivity
    have hL20 : Real.log (2 * (d : ℝ)) ≠ 0 := hlog2d_pos.ne'
    have hL30 : (Real.log (3 * (d : ℝ))) ^ 3 ≠ 0 := by positivity
    field_simp [hJ0, hL20, hL30, hlogq_pos.ne']
    rw [show s + 2 = s + 1 + 1 by omega, pow_succ, pow_succ]
    ring
  have hinv_ub : 1 / δ ≤
      32 * a * (s : ℝ) ^ 4 * (d : ℝ) ^ (s + 2) * (8 * e) ^ (2 * (s + 1)) * (q : ℝ) := by
    have hlogq_lb : (1 / 2 : ℝ) ≤ Real.log (q : ℝ) := by
      have : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      exact this.trans (Real.log_le_log (by norm_num) hqR)
    have hq_div_le : (q : ℝ) / Real.log (q : ℝ) ≤ 2 * (q : ℝ) := by
      rw [div_le_iff₀ hlogq_pos]; nlinarith only [hqR, hlogq_lb]
    have h4c_le : 4 * c * Kpref / J ≤
        32 * a * (s : ℝ) ^ 4 * (d : ℝ) ^ (s + 2) * (8 * e) ^ (2 * (s + 1)) * (q : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hq_div_le
        (show 0 ≤ 16 * a * (s : ℝ) ^ 4 * (d : ℝ) ^ (s + 2) * (8 * e) ^ (2 * (s + 1)) by positivity)
      linarith only [h4cKJ, h1]
    have hge2 : (2 : ℝ) ≤ 32 * a * (s : ℝ) ^ 4 * (d : ℝ) ^ (s + 2) * (8 * e) ^ (2 * (s + 1)) * (q : ℝ) := by
      have h8e1 : (1 : ℝ) ≤ (8 * e) ^ (2 * (s + 1)) := one_le_pow₀ (by linarith only [Real.exp_one_gt_d9])
      have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ (s + 2) := one_le_pow₀ hdR
      have hs1 : (1 : ℝ) ≤ (s : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hsR])
      have hp1 : (1 : ℝ) ≤ a * (s : ℝ) ^ 4 := by nlinarith only [ha1, hs1]
      have hp2 : (1 : ℝ) ≤ (d : ℝ) ^ (s + 2) * (8 * e) ^ (2 * (s + 1)) := by nlinarith only [hd1, h8e1]
      have hp3 : (1 : ℝ) ≤ (a * (s : ℝ) ^ 4) * ((d : ℝ) ^ (s + 2) * (8 * e) ^ (2 * (s + 1))) := by nlinarith only [hp1, hp2]
      nlinarith only [hp3, hqR]
    exact hinv_δ.trans (max_le hge2 h4c_le)
  have hMP_ub : M * P / δ ≤ (M * a / (d : ℝ) ^ (s - 1)) * (1 / δ) * RT := by
    have h1 : M * P / δ = M * P * (1 / δ) := by ring
    rw [h1]
    have h2 : M * P * (1 / δ) ≤ M * (a * RT / (d : ℝ) ^ (s - 1)) * (1 / δ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_ub hM_pos.le) (by positivity)
    exact h2.trans_eq (by ring)
  have hlog_MP_δ := bound_log_total hd hs hq ha_pos hM_pos hRT_pos hP_pos hδ_pos (a_le_s_pow hs) hMP_ub hinv_ub rfl
  have hq_dist := bound_q_dist hd hs hq hqp hlog_MP_δ
  have hcore_factor := bound_core_factor hd hs hA_pos ha_pos hA_ub (a_le_stirling hs)
  have hd_cancel : (d : ℝ) ^ s * (a * RT / (d : ℝ) ^ (s - 1)) = (d : ℝ) * a * RT := by
    have hexp : (d : ℝ) ^ s = (d : ℝ) * (d : ℝ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    rw [hexp]; field_simp [show (d : ℝ) ^ (s - 1) ≠ 0 by positivity]
  have hmax_nn : 0 ≤ max 1 (Real.log (M * P / δ)) := le_trans zero_le_one (le_max_left _ _)
  calc H ≤ Kpref * (P * max 1 (Real.log (M * P / δ))) := hbranch1
    _ ≤ Kpref * ((a * RT / (d : ℝ) ^ (s - 1)) * max 1 (Real.log (M * P / δ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP_ub hmax_nn) hKpref_pos.le
    _ = ((s : ℝ) * A * ((d : ℝ) ^ s * (a * RT / (d : ℝ) ^ (s - 1)))) *
          (((q : ℝ) / Real.log (q : ℝ)) * max 1 (Real.log (M * P / δ))) := by
        dsimp only [Kpref]; ring
    _ = ((s : ℝ) * A * (d : ℝ) * a * RT) *
          (((q : ℝ) / Real.log (q : ℝ)) * max 1 (Real.log (M * P / δ))) := by
        rw [hd_cancel]; ring
    _ ≤ ((s : ℝ) * A * (d : ℝ) * a * RT) *
          (48 * (s : ℝ) ^ 2 * (d : ℝ) * (p : ℝ) *
            (1 + max 1 (Real.log RT) / max 1 (Real.log (p : ℝ)))) :=
        mul_le_mul_of_nonneg_left hq_dist (by positivity)
    _ = ((s : ℝ) * A * (d : ℝ) * a * (48 * (s : ℝ) ^ 2 * (d : ℝ))) *
          ((p : ℝ) * (1 + max 1 (Real.log RT) / max 1 (Real.log (p : ℝ))) * RT) := by ring
    _ ≤ ((d : ℝ) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3))) *
          ((p : ℝ) * (1 + max 1 (Real.log RT) / max 1 (Real.log (p : ℝ))) * RT) := by
        have hfac_nn : 0 ≤ (p : ℝ) * (1 + max 1 (Real.log RT) / max 1 (Real.log (p : ℝ))) * RT := by
          have : 0 ≤ max 1 (Real.log RT) / max 1 (Real.log (p : ℝ)) :=
            div_nonneg (le_trans zero_le_one (le_max_left _ _)) (le_trans zero_le_one (le_max_left _ _))
          positivity
        exact mul_le_mul_of_nonneg_right hcore_factor hfac_nn
    _ = (d : ℝ) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) * (p : ℝ) *
          (1 + max 1 (Real.log RT) / max 1 (Real.log (p : ℝ))) * RT := by ring

end UnitFiniteLogBoundGlueAux

theorem Conjectures.CenterManuscripts.UnitFiniteLogBound : (by
  classical
  exact let N := fun {K : Type} [Field K] [NumberField K] (v : NumberField.FinitePlace K) => Ideal.absNorm v.maximalIdeal.asIdeal; let R := fun {K : Type} [Field K] [NumberField K] (T : Finset (NumberField.FinitePlace K)) => let G := Subgroup.closure {c : ClassGroup (NumberField.RingOfIntegers K) | ∃ v ∈ T, ∃ I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)), I.val = v.maximalIdeal.asIdeal ∧ ClassGroup.mk0 I = c}; (Nat.card G : ℝ) * NumberField.Units.regulator K * ∏ v ∈ T, Real.log (N v : ℝ); let C := fun (d s p : ℕ) (u : ℝ) => (d : ℝ)*(16*d*s)^(2*(s+3))*p*(1+max 1 (Real.log u)/max 1 (Real.log p))*u; ∀ (K : Type) [Field K] [NumberField K], ∀ T : Finset (NumberField.FinitePlace K), let s := Nat.card (NumberField.InfinitePlace K) + T.card; let p := max 1 (T.sup (fun v => N v)); let d := Module.finrank ℚ K; let U := fun z : K => z ≠ 0 ∧ ∀ v : NumberField.FinitePlace K, v ∉ T → v z = 1; let a := ((s-1).factorial : ℝ)^2 / (2:ℝ)^(s-2); let c := if d = 1 then a / Real.log 2 else a / 2 * (Real.log (3*(d:ℝ)))^3; let E := fun y : K => ∃ (u : Fin (s-1) → K) (b : Fin (s-1) → ℤ) (z : K), (∀ i, U (u i)) ∧ (∀ t : Fin (s-1) → ℤ, (∏ i, (u i)^(t i)) = 1 → t = 0) ∧ (∏ i, Height.logHeight₁ (u i)) ≤ a * R T ∧ (∃ k : ℕ, 0 < k ∧ z^k = 1) ∧ y = z * ∏ i, (u i)^(b i) ∧ ∀ i, |(b i : ℝ)| ≤ 2*c*Height.logHeight₁ y; ∀ x y : K, x+y = 1 → U x → U y → Height.logHeight₁ y ≤ Height.logHeight₁ x → 0 < Height.logHeight₁ x → 2 ≤ s → E y → (∃ v ∈ T, Height.logHeight₁ x ≤ -(s : ℝ) * Real.log (v x)) → Height.logHeight₁ x ≤ C d s p (R T)) := by
  classical
  intro N R C K _ _ T s p d U a c E x y hxy hUx hUy hhyx hhx hs hEy hv
  obtain ⟨u, b, z, huU, hu_ind, hprod_h, hz, hy_eq, hb_bd⟩ := hEy
  obtain ⟨v, hvT, hv_bd⟩ := hv
  have hd : 1 ≤ d := Module.finrank_pos (R := ℚ) (M := K)
  have hq : 2 ≤ N v := NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hqp : N v ≤ p := (Finset.le_sup (f := fun w => N w) hvT).trans (le_max_right 1 _)
  have h1my : 1 - y = x := (eq_sub_of_add_eq hxy).symm
  have h1my0 : 1 - y ≠ 0 := h1my.symm ▸ hUx.1
  have hV_lb : ((1 : ℝ) / (192 * (d : ℝ))) ^ (s - 1) ≤ ∏ i : Fin (s - 1), Height.logHeight₁ (u i) := by
    have h1 : ∀ i : Fin (s - 1), (1 : ℝ) / (192 * (d : ℝ)) ≤ Height.logHeight₁ (u i) := fun i =>
      (UnitFiniteLogBoundGlueAux.mahlerLower_ge_inv d hd).trans
        (UnitFiniteLogBoundGlueAux.logHeight₁_ge_mahlerLower K (u i) (huU i).1
          (UnitFiniteLogBoundGlueAux.non_torsion_of_indep hu_ind i))
    calc ((1 : ℝ) / (192 * (d : ℝ))) ^ (s - 1)
        = ∏ _i : Fin (s - 1), ((1 : ℝ) / (192 * (d : ℝ))) := by simp
      _ ≤ ∏ i : Fin (s - 1), Height.logHeight₁ (u i) := by
          gcongr with i _
          exact h1 i
  refine UnitFiniteLogBoundGlueAux.finite_log_bound_core hd hs hq hqp hhx hV_lb hprod_h ?_
  intro B hB hB_ge δ hδ_pos hδ_le
  have hb_le_B : ∀ i : Fin (s - 1), |(b i : ℝ)| ≤ B := by
    intro i
    have hc_nn : 0 ≤ c := by
      dsimp only [c, a]
      split_ifs
      · positivity
      · have hlog3d : 0 ≤ Real.log (3 * (d : ℝ)) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * d by omega))
        positivity
    calc |(b i : ℝ)| ≤ 2 * c * Height.logHeight₁ y := hb_bd i
      _ ≤ 2 * c * Height.logHeight₁ x := mul_le_mul_of_nonneg_left hhyx (by linarith)
      _ ≤ B := hB_ge ()
  have hest := Conjectures.CenterManuscripts.UnitFiniteProductEstimate K v s hs u b z
    (fun i => (huU i).1) hu_ind hz B hB hb_le_B
  dsimp only at hest
  rw [← hy_eq] at hest
  have hest' := hest h1my0 δ hδ_pos hδ_le
  rw [h1my] at hest'
  have hmul := mul_le_mul_of_nonneg_left hest' (show (0 : ℝ) ≤ (s : ℝ) by positivity)
  have hneg : -(s : ℝ) * Real.log (v x) = (s : ℝ) * (-Real.log (v x)) := by ring
  rw [hneg] at hv_bd
  exact hv_bd.trans hmul
