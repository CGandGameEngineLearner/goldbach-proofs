import New.Derivatives.Divisibility.CubicalOrigin
import New.Derivatives.Divisibility.RatCMCartierBounds
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# General-`k` Formal-Group & `p`-adic Néron–Severi Reduction of `cmField_bounds`

Reduces all four clauses of `ERH.ThetaModel.HasCMCartierBounds` (the `cmField_bounds` field of
`ERH.ThetaModelEndpointDivisibilityInputs`) for an **arbitrary totally real number field `k`**,
arbitrary stage `s`, and arbitrary good unramified odd non-split prime `p` (`p ∤ P.q₁ s`,
`p ≠ P.d`) to purely algebraic/geometric inputs on a single formal group chart `T`:

1. **`ERH.exists_prime_pow_dvd_of_forall_norm_le` & `ERH.exists_similitude_approx`:**
   any `Δ : 𝓞 E` with `∀ σ : E →+* ℂ, ‖ιₚ (σ Δ)‖ ≤ ‖(p : ℂ_[p])‖ ^ N` is divisible by `p ^ N`
   in `𝓞 E` (preserving `star`-invariance). Combined with `ERH.exists_teichmuller_seq_tendsto` and
   `ERH.embTorusWeight_mul_conj`, every `γ ∈ cmSimilitudeTorus E p hu` is approximated to arbitrary
   `p`-adic precision `p ^ N` by `(α : 𝓞 E, ν : ℕ)` satisfying `α * star α - ν = p ^ N * β`
   with `β ∈ 𝓞 E` totally real (`star β = β`).
2. **`ERH.cmLieSimQuotient_subst_mem_of_endomorphism_comparisons` (`p`-adic Néron–Severi
   approximation of CM similitudes):**
   using finite `ℤ`-generation of `(𝓞 E)⁺ = {a : 𝓞 E | star a = a}` (`b : Fin r → 𝓞 E`), the
   purely algebraic `𝓞 E`-endomorphism Picard comparisons
   `expSubst (2 • (L_α - ν • L) - p ^ N • ∑ k, m k • (L_{b_k + 1} - L_{b_k} - L)) ∈ 𝒪[[T]]`
   (whenever `α * star α - ν = p ^ N * ∑ k, m k * b_k`) converge `p`-adically as `N → ∞` to
   `((cmLieSimQuotient E p hu u γ).subst Z) ^ 2`; taking the unique square root at odd `p ≥ 3`
   proves **every `cmLieSimQuotient E p hu u γ` is integral in `Z`** without needing global norm-`ν`
   CM similitudes or frame integrality!
3. **`ERH.ThetaModel.HasCMCartierBounds.of_formalGroup_and_endomorphism_comparisons`:**
   combines our general-`E` equivariant-averaging Cartier chart constructor
   `CMCartierParameters.exists_of_integralChart_mod_prime`, strict integral coordinate-change
   invariance of `CubicalMultiplication.HasIntegralAddition` and `HasIntegralCube`, the `p`-adic
   Néron–Severi similitude theorem above, and `HasCMCartierBounds.of_cubicalChart` to supply
   `M.HasCMCartierBounds hu` directly from ONE raw formal group chart `T` (eliminating
   hand-crafted `CMCartierParameters`, `HasMultiplicationBounds`, and non-algebraic `p`-adic
   similitude tests for general `k`).
-/

noncomputable section

open New New.Raynaud NumberField MvPowerSeries Filter Topology Finset
open scoped Classical

namespace ERH

/-! ## 1. `p`-adic Divisibility in `𝓞 E` and Similitude Approximation -/

section SimilitudeApproximation

variable {E : Type} [Field E] [CMType E] {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

omit [PadicPlace p] in
/-- Ultrametric Vieta bound: if every root `r ∈ s` in `ℂ_[p]` has `‖r‖ ≤ R` (with `0 ≤ R ≤ 1`),
then the `j`-th coefficient of `∏ r ∈ s, (X - C r)` has norm `≤ R ^ (s.card - j)`. -/
private theorem norm_coeff_multiset_prod_X_sub_C_le {s : Multiset ℂ_[p]} {R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hs : ∀ r ∈ s, ‖r‖ ≤ R) (j : ℕ) :
    ‖(s.map (fun r : ℂ_[p] ↦ Polynomial.X - Polynomial.C r)).prod.coeff j‖ ≤ R ^ (s.card - j) := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.zero_sub, pow_zero]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [Polynomial.coeff_one, hj]
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have ha : ‖a‖ ≤ R := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ r ∈ s, ‖r‖ ≤ R := fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
    have hcoeff : ((Polynomial.X - Polynomial.C a) *
        (s.map (fun r : ℂ_[p] ↦ Polynomial.X - Polynomial.C r)).prod).coeff j =
        (if j = 0 then 0 else (s.map (fun r : ℂ_[p] ↦ Polynomial.X - Polynomial.C r)).prod.coeff (j - 1)) -
        a * (s.map (fun r : ℂ_[p] ↦ Polynomial.X - Polynomial.C r)).prod.coeff j := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      congr 1
      cases j with
      | zero => simp
      | succ j => simp
    rw [hcoeff, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · cases j with
      | zero => simp [pow_nonneg hR0]
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        exact ih hs' j
    · rw [norm_neg, norm_mul]
      have h1 := ih hs' j
      by_cases hle : j ≤ s.card
      · have hexp : s.card + 1 - j = (s.card - j) + 1 := by omega
        rw [hexp, pow_succ']
        exact mul_le_mul ha h1 (norm_nonneg _) hR0
      · have h0 : s.card + 1 - j = 0 := by omega
        have h0' : s.card - j = 0 := by omega
        rw [h0, pow_zero]
        rw [h0', pow_zero] at h1
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha.trans hR1)).trans h1

/-- If `Δ : 𝓞 E` has `‖ιₚ (σ Δ)‖ ≤ ‖(p : ℂ_[p])‖ ^ N` for every complex embedding `σ : E →+* ℂ`,
then `(p ^ N : 𝓞 E) ∣ Δ` in `𝓞 E`. -/
theorem exists_prime_pow_dvd_of_forall_norm_le (Δ : 𝓞 E) (N : ℕ)
    (hΔ : ∀ σ : E →+* ℂ, ‖ιₚ (σ (Δ : E))‖ ≤ ‖(p : ℂ_[p])‖ ^ N) :
    ∃ β : 𝓞 E, Δ = (p ^ N : 𝓞 E) * β := by
  let y : E := (Δ : E) / ((p ^ N : ℕ) : E)
  have hpE_ne : ((p ^ N : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero N hp.out.ne_zero)
  have hy_int : IsIntegral ℤ y := by
    let f : Polynomial ℤ := minpoly ℤ Δ
    have hf_monic : f.Monic := minpoly.monic (IsIntegral.of_finite ℤ Δ)
    have hf_eval : Polynomial.aeval (Δ : E) f = 0 := by
      have h0 : Polynomial.aeval Δ f = 0 := minpoly.aeval ℤ Δ
      have hmap := congrArg (algebraMap (𝓞 E) E) h0
      simpa only [map_zero, Polynomial.aeval_algebraMap_apply] using hmap
    let d := f.natDegree
    have hR0 : 0 ≤ ‖(p : ℂ_[p])‖ ^ N := pow_nonneg (norm_nonneg _) N
    have hR1 : ‖(p : ℂ_[p])‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℂ_[p] p)
    -- Every complex root of `f` is `σ (Δ : E)` for some `σ : E →+* ℂ`.
    let fC : Polynomial ℂ := f.map (algebraMap ℤ ℂ)
    have hfC_monic : fC.Monic := hf_monic.map _
    have hfC_splits : fC.Splits := IsAlgClosed.splits fC
    have hroot_bound : ∀ r ∈ fC.roots, ‖ιₚ r‖ ≤ ‖(p : ℂ_[p])‖ ^ N := by
      intro r hr
      have hr0 : Polynomial.aeval r f = 0 := by
        have h := (Polynomial.mem_roots hfC_monic.ne_zero).mp hr
        simpa [fC, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h
      have hfQ_eq : f.map (algebraMap ℤ ℚ) = minpoly ℚ (Δ : E) := by
        have h := (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ Δ.2).symm
        have hmin : minpoly ℤ (Δ : E) = f :=
          minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 E) E)
            (IsFractionRing.injective (𝓞 E) E) Δ
        rw [← hmin]
        exact h
      have hrQ : Polynomial.aeval r (minpoly ℚ (Δ : E)) = 0 := by
        rw [← hfQ_eq, Polynomial.aeval_map_algebraMap]
        exact hr0
      let KΔ := IntermediateField.adjoin ℚ ({(Δ : E)} : Set E)
      let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) (Δ : E))
      have hpb_min : minpoly ℚ pb.gen = minpoly ℚ (Δ : E) := by
        have h1 : KΔ.val pb.gen = (Δ : E) := by simp [pb, KΔ]
        have h2 := (minpoly.algHom_eq KΔ.val KΔ.val.injective pb.gen).symm
        rwa [h1] at h2
      let φ₀ : KΔ →ₐ[ℚ] ℂ := pb.lift r (hpb_min ▸ hrQ)
      have hφ₀_gen : φ₀ ⟨(Δ : E), IntermediateField.mem_adjoin_simple_self ℚ (Δ : E)⟩ = r := by
        have h2 : pb.gen = ⟨(Δ : E), IntermediateField.mem_adjoin_simple_self ℚ (Δ : E)⟩ :=
          Subtype.ext (by simp [pb])
        rw [← h2]
        exact pb.lift_gen r (hpb_min ▸ hrQ)
      let : Algebra KΔ ℂ := φ₀.toRingHom.toAlgebra
      have : IsScalarTower ℚ KΔ ℂ := IsScalarTower.of_algebraMap_eq fun q ↦ by
        change algebraMap ℚ ℂ q = φ₀ (algebraMap ℚ KΔ q)
        exact (φ₀.commutes q).symm
      let σAlg : E →ₐ[KΔ] ℂ := IsAlgClosed.lift (M := ℂ)
      have hσ_eq : σAlg.toRingHom (Δ : E) = r := by
        have h1 := σAlg.commutes ⟨(Δ : E), IntermediateField.mem_adjoin_simple_self ℚ (Δ : E)⟩
        exact h1.trans hφ₀_gen
      rw [← hσ_eq]
      exact hΔ σAlg.toRingHom
    have hcoeff_dvd (j : ℕ) : ((p ^ (N * (d - j)) : ℕ) : ℤ) ∣ f.coeff j := by
      have hfCp : f.map (algebraMap ℤ ℂ_[p]) =
          ((fC.roots.map ιₚ).map (fun r : ℂ_[p] ↦ Polynomial.X - Polynomial.C r)).prod := by
        have hfac := hfC_splits.eq_prod_roots_of_monic hfC_monic
        have hmap := congrArg (Polynomial.map ιₚ) hfac
        have hcomp : Polynomial.map ιₚ fC = f.map (algebraMap ℤ ℂ_[p]) := by
          rw [Polynomial.map_map]
          congr 1
          exact RingHom.ext_int _ _
        rw [hcomp, Polynomial.map_multiset_prod, Multiset.map_map] at hmap
        convert hmap using 2
        rw [Multiset.map_map]
        congr 1; funext x; simp
      have hcard : (fC.roots.map ιₚ).card = d := by
        rw [Multiset.card_map, ← Polynomial.Splits.natDegree_eq_card_roots hfC_splits]
        exact hf_monic.natDegree_map (algebraMap ℤ ℂ)
      have hnorm : ‖((f.coeff j : ℤ) : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ (N * (d - j)) := by
        have hle := norm_coeff_multiset_prod_X_sub_C_le (s := fC.roots.map ιₚ) hR0 hR1
          (fun r hr ↦ by obtain ⟨r', hr', rfl⟩ := Multiset.mem_map.mp hr; exact hroot_bound r' hr') j
        rw [← hfCp, Polynomial.coeff_map, hcard, ← pow_mul] at hle
        simpa only [eq_intCast] using hle
      by_cases h0 : f.coeff j = 0
      · rw [h0]; exact dvd_zero _
      · have hne_nat : (f.coeff j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
        have habs : ‖((f.coeff j : ℤ) : ℂ_[p])‖ = ‖((f.coeff j).natAbs : ℂ_[p])‖ := by
          rcases Int.natAbs_eq (f.coeff j) with h | h
          · conv_lhs => rw [h, Int.cast_natCast]
          · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
        have hfac_dvd : p ^ (f.coeff j).natAbs.factorization p ∣ (f.coeff j).natAbs :=
          Nat.ordProj_dvd (f.coeff j).natAbs p
        obtain ⟨m, hm_cop, hm_eq⟩ : ∃ m : ℕ, p.Coprime m ∧
            (f.coeff j).natAbs = p ^ (f.coeff j).natAbs.factorization p * m := by
          refine ⟨(f.coeff j).natAbs / p ^ (f.coeff j).natAbs.factorization p, ?_,
            (Nat.mul_div_cancel' hfac_dvd).symm⟩
          exact hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ by
            have hpow : p ^ ((f.coeff j).natAbs.factorization p + 1) ∣ (f.coeff j).natAbs := by
              rw [pow_succ]; exact Nat.mul_dvd_of_dvd_div hfac_dvd hdvd
            have hle := (hp.out.pow_dvd_iff_le_factorization hne_nat).mp hpow
            omega
        have hnorm_eq : ‖((f.coeff j : ℤ) : ℂ_[p])‖ = (p : ℝ)⁻¹ ^ (f.coeff j).natAbs.factorization p := by
          conv_lhs => rw [habs, hm_eq]
          rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow,
            hm_cop.norm_natCast_eq_one ℂ_[p], mul_one, New.norm_p_eq_inv (p := p) (F := ℂ_[p])]
        have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
        rw [hnorm_eq, New.norm_p_eq_inv (p := p) (F := ℂ_[p]), inv_pow, inv_pow] at hnorm
        have hle_pow : (p : ℝ) ^ (N * (d - j)) ≤ (p : ℝ) ^ (f.coeff j).natAbs.factorization p :=
          (inv_le_inv₀ (pow_pos (by positivity) _) (pow_pos (by positivity) _)).mp hnorm
        have hle_exp : N * (d - j) ≤ (f.coeff j).natAbs.factorization p :=
          (pow_le_pow_iff_right₀ hp1).mp hle_pow
        exact Int.natCast_dvd.mpr ((Nat.pow_dvd_pow p hle_exp).trans hfac_dvd)
    -- Build the monic polynomial `g ∈ ℤ[X]` with `g.coeff j = f.coeff j / p^(N*(d-j))` and `aeval y g = 0`.
    let g : Polynomial ℤ := ∑ j ∈ Finset.range (d + 1),
      Polynomial.monomial j (f.coeff j / ((p ^ (N * (d - j)) : ℕ) : ℤ))
    have hg_coeff (j : ℕ) :
        g.coeff j = if j ≤ d then f.coeff j / ((p ^ (N * (d - j)) : ℕ) : ℤ) else 0 := by
      rw [show g.coeff j = Polynomial.lcoeff ℤ j g from rfl, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      by_cases hj : j ≤ d
      · rw [ite_eq_left hj, Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [hbj]
        · intro hnm; exact (hnm (Finset.mem_range.mpr (by omega))).elim
      · rw [ite_eq_right hj]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hbj : b ≠ j := by rw [Finset.mem_range] at hb; omega
        simp [hbj]
    have hg_deg : g.natDegree = d := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
        rw [hg_coeff j, ite_eq_right (by omega)]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [hg_coeff d, ite_eq_left le_rfl, Nat.sub_self, mul_zero, pow_zero, Nat.cast_one,
          Int.ediv_one]
        have hlead : f.coeff d = 1 := hf_monic.leadingCoeff
        rw [hlead]; exact one_ne_zero
    have hg_monic : g.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg, hg_coeff d, ite_eq_left le_rfl,
        Nat.sub_self, mul_zero, pow_zero, Nat.cast_one, Int.ediv_one]
      exact hf_monic.leadingCoeff
    have hg_eval : Polynomial.aeval y g = 0 := by
      have hmul : ((p ^ (N * d) : ℕ) : E) * Polynomial.aeval y g = Polynomial.aeval (Δ : E) f := by
        rw [Polynomial.aeval_eq_sum_range' (n := d + 1) (by rw [hg_deg]; omega),
          Polynomial.aeval_eq_sum_range' (n := d + 1) (by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hg_coeff j, ite_eq_left hjd]
        obtain ⟨q, hq⟩ := hcoeff_dvd j
        have hdiv : f.coeff j / ((p ^ (N * (d - j)) : ℕ) : ℤ) = q := by
          rw [hq, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero))]
        rw [hdiv, hq]
        simp only [y, zsmul_eq_mul, Int.cast_mul, Nat.cast_pow, div_pow]
        have hexp : N * d = N * (d - j) + N * j := by rw [← mul_add, Nat.sub_add_cancel hjd]
        rw [hexp, pow_add, pow_mul, pow_mul, pow_mul]
        have hpE_j : (((p : E) ^ N) ^ j) ≠ 0 := pow_ne_zero j (pow_ne_zero N (Nat.cast_ne_zero.mpr hp.out.ne_zero))
        field_simp [hpE_j]
        push_cast
        ring
      rw [hf_eval] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero))
    exact ⟨g, hg_monic, hg_eval⟩
  refine ⟨⟨y, hy_int⟩, Subtype.ext ?_⟩
  change (Δ : E) = ((p : E) ^ N) * ((Δ : E) / ((p ^ N : ℕ) : E))
  rw [← Nat.cast_pow]
  exact (mul_div_cancel₀ _ hpE_ne).symm

/-- For every `γ : cmSimilitudeTorus E p hu` and precision `N : ℕ`, there exist `α : 𝓞 E`,
`ν : ℕ`, and totally real `β : 𝓞 E` (`star β = β`) with `α * star α - ν = p ^ N * β`,
approximating `embTorusWeight hu σ γ` and `cmTorusNorm E p hu γ` within `‖p‖ ^ N`. -/
theorem exists_similitude_approx
    (hu : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (γ : cmSimilitudeTorus E p hu) (N : ℕ) :
    ∃ (α : 𝓞 E) (ν : ℕ) (β : 𝓞 E),
      star β = β ∧
      α * star α - (ν : 𝓞 E) = (p ^ N : 𝓞 E) * β ∧
      (∀ σ : E →+* ℂ, ‖ιₚ (σ (α : E)) - (embTorusWeight hu σ γ : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ N) ∧
      ‖(ν : ℂ_[p]) - (cmTorusNorm E p hu γ : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ N := by
  have hε : 0 < ‖(p : ℂ_[p])‖ ^ N := pow_pos (by rw [New.norm_p_eq_inv]; exact inv_pos.mpr (mod_cast hp.out.pos)) N
  obtain ⟨x_seq, hx_lim⟩ := exists_teichmuller_seq_tendsto hu γ
  -- Approximate `cmTorusNorm E p hu γ = teichmullerZMod p γ.1.2.2` by natural powers `m ^ p ^ n`.
  have hν_lim : ∃ ν_seq : ℕ → ℕ,
      Tendsto (fun n ↦ (ν_seq n : ℂ_[p])) atTop (𝓝 (cmTorusNorm E p hu γ : ℂ_[p])) := by
    let φ := ZMod.castHom dvd_rfl (IsLocalRing.ResidueField (valRingCp p))
    let z := γ.1.2.2
    let v : valRingCp p := ⟨(teichmullerZMod p z : ℂ_[p]), teichmullerLift_mem φ z⟩
    let m := (z : ZMod p).val
    have hred : IsLocalRing.residue (valRingCp p) (m : valRingCp p) = IsLocalRing.residue (valRingCp p) v := by
      rw [map_natCast, show IsLocalRing.residue (valRingCp p) v = φ (z : ZMod p) from
        teichmullerLift_residue φ z, ← ZMod.natCast_zmod_val (z : ZMod p), map_natCast]
    have hpow : (v : ℂ_[p]) ^ (p - 1) = 1 := by
      simpa only [v, teichmullerZMod, ZMod.card, Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg Units.val (teichmullerLift_pow_card_sub_one φ z)
    have hunit : ‖(v : ℂ_[p])‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.sub_ne_zero_of_lt hp.out.one_lt)).1
        ((norm_pow _ _).symm.trans (by rw [hpow, norm_one]))
    have hfixed : (v : ℂ_[p]) ^ p = v := by
      calc (v : ℂ_[p]) ^ p = (v : ℂ_[p]) ^ ((p - 1) + 1) := congrArg ((v : ℂ_[p]) ^ ·)
            (Nat.sub_add_cancel hp.out.pos).symm
        _ = v := by rw [pow_succ, hpow, one_mul]
    have hlim := New.tendsto_pow_pow_of_residue_eq (x := (m : valRingCp p)) (y := v)
      (dvd_refl p) hred (by simpa using hunit)
      (fun i ↦ by simpa using Function.iterate_fixed (f := fun w : ℂ_[p] ↦ w ^ p) hfixed i)
    exact ⟨fun i ↦ m ^ p ^ i, by simpa [v, cmTorusNorm] using hlim⟩
  obtain ⟨ν_seq, hν_lim⟩ := hν_lim
  have hev_x : ∀ᶠ n in atTop, ∀ σ : E →+* ℂ,
      ‖ιₚ (σ (x_seq n : E)) - (embTorusWeight hu σ γ : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ N := by
    rw [eventually_all]
    intro σ
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (hx_lim σ)) (‖(p : ℂ_[p])‖ ^ N) hε
    exact Filter.eventually_atTop.mpr ⟨M, fun n hn ↦ by
      have h := hM n hn
      rw [dist_eq_norm] at h
      exact h.le⟩
  have hev_ν : ∀ᶠ n in atTop,
      ‖(ν_seq n : ℂ_[p]) - (cmTorusNorm E p hu γ : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ N := by
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hν_lim) (‖(p : ℂ_[p])‖ ^ N) hε
    exact Filter.eventually_atTop.mpr ⟨M, fun n hn ↦ by
      have h := hM n hn
      rw [dist_eq_norm] at h
      exact h.le⟩
  obtain ⟨n, hxn, hνn⟩ := (hev_x.and hev_ν).exists
  let α : 𝓞 E := x_seq n
  let ν : ℕ := ν_seq n
  let Δ : 𝓞 E := α * star α - (ν : 𝓞 E)
  have hΔ_star : star Δ = Δ := by simp [Δ, mul_comm]
  have hΔ_norm (σ : E →+* ℂ) : ‖ιₚ (σ (Δ : E))‖ ≤ ‖(p : ℂ_[p])‖ ^ N := by
    have hstar_emb : σ ((star α : 𝓞 E) : E) = starRingEnd ℂ (σ (α : E)) :=
      map_star_complex σ (α : E)
    have hsplit : ιₚ (σ (Δ : E)) =
        (ιₚ (σ (α : E)) - (embTorusWeight hu σ γ : ℂ_[p])) * ιₚ (starRingEnd ℂ (σ (α : E))) +
        (embTorusWeight hu σ γ : ℂ_[p]) *
          (ιₚ (((starRingEnd ℂ).comp σ) (α : E)) - (embTorusWeight hu ((starRingEnd ℂ).comp σ) γ : ℂ_[p])) -
        ((ν : ℂ_[p]) - (cmTorusNorm E p hu γ : ℂ_[p])) := by
      have hprod := congrArg Units.val (embTorusWeight_mul_conj hu σ γ)
      change (embTorusWeight hu σ γ : ℂ_[p]) * (embTorusWeight hu ((starRingEnd ℂ).comp σ) γ : ℂ_[p]) =
        (cmTorusNorm E p hu γ : ℂ_[p]) at hprod
      change ιₚ (σ ((α : E) * ((star α : 𝓞 E) : E) - (ν : E))) = _
      rw [map_sub, map_mul, hstar_emb, map_natCast, map_sub, map_mul, map_natCast, ← hprod]
      simp only [RingHom.comp_apply]
      ring
    rw [hsplit]
    have hα_le : ‖ιₚ (starRingEnd ℂ (σ (α : E)))‖ ≤ 1 := by
      change ‖ιₚ (((starRingEnd ℂ).comp σ) (α : E))‖ ≤ 1
      exact New.norm_iota_le_one_of_isIntegral (α.2.map ((starRingEnd ℂ).comp σ).toIntAlgHom) p
    have hw_le : ‖(embTorusWeight hu σ γ : ℂ_[p])‖ ≤ 1 := by
      let : Nonempty (cmSimilitudeTorus E p hu) := ⟨γ⟩
      have hγ : γ ^ Fintype.card (cmSimilitudeTorus E p hu) = 1 := pow_card_eq_one
      have hpow : (embTorusWeight hu σ γ) ^ Fintype.card (cmSimilitudeTorus E p hu) = 1 := by
        unfold embTorusWeight
        rcases cmFieldTorusEquiv E p hu σ with ⟨i, x⟩ | ⟨j, x, b⟩
        · rw [pow_right_comm, ← map_pow]
          have hi : (γ.1.1 i) ^ Fintype.card (cmSimilitudeTorus E p hu) = 1 := by
            have := congrArg (fun g : cmSimilitudeTorus E p hu ↦ g.1.1 i) hγ
            exact this
          rw [hi, map_one, one_pow]
        · cases b
          · rw [pow_right_comm, ← map_pow]
            have hj : (γ.1.2.1 j).1 ^ Fintype.card (cmSimilitudeTorus E p hu) = 1 := by
              have := congrArg (fun g : cmSimilitudeTorus E p hu ↦ (g.1.2.1 j).1) hγ
              exact this
            rw [hj, map_one, one_pow]
          · rw [pow_right_comm, ← map_pow]
            have hj : (γ.1.2.1 j).2 ^ Fintype.card (cmSimilitudeTorus E p hu) = 1 := by
              have := congrArg (fun g : cmSimilitudeTorus E p hu ↦ (g.1.2.1 j).2) hγ
              exact this
            rw [hj, map_one, one_pow]
      exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fintype.card_ne_zero)).mp
        ((norm_pow _ _).symm.trans (by rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one, norm_one]))).le
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) (by rw [norm_neg]; exact hνn))
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hα_le).trans (hxn σ)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw_le).trans (hxn ((starRingEnd ℂ).comp σ))
  obtain ⟨β, hβ⟩ := exists_prime_pow_dvd_of_forall_norm_le Δ N hΔ_norm
  have hβ_star : star β = β := by
    have h1 := congrArg star hβ
    have hsp : star ((p ^ N : 𝓞 E)) = (p ^ N : 𝓞 E) := by
      rw [star_pow, show star (p : 𝓞 E) = (p : 𝓞 E) by exact map_natCast (starRingEnd (𝓞 E)) p]
    rw [hΔ_star, star_mul, hsp, mul_comm (star β)] at h1
    have hp_ne : (p ^ N : 𝓞 E) ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    exact mul_left_cancel₀ hp_ne (h1.symm.trans hβ)
  exact ⟨α, ν, β, hβ_star, hβ, hxn, hνn⟩

end SimilitudeApproximation

/-! ## 2. `p`-adic Néron–Severi Approximation of CM Similitudes -/

section PadicNeronSeveri

open scoped MvPowerSeries.WithPiTopology

variable {E : Type} [Field E] [CMType E] {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

/-- The totally real subring `{a : 𝓞 E | star a = a}` of `𝓞 E` is finitely generated over `ℤ`. -/
theorem exists_fin_span_selfAdjoint (E : Type) [Field E] [CMType E] :
    ∃ (r : ℕ) (b : Fin r → 𝓞 E),
      (∀ k, star (b k) = b k) ∧
      ∀ β : 𝓞 E, star β = β → ∃ m : Fin r → ℤ, β = ∑ k : Fin r, (m k : 𝓞 E) * b k := by
  let S : Submodule ℤ (𝓞 E) :=
    { carrier := {a : 𝓞 E | star a = a}
      add_mem' := fun {a b} ha hb ↦ by change star (a + b) = a + b; rw [star_add, ha, hb]
      zero_mem' := by change star (0 : 𝓞 E) = 0; exact star_zero _
      smul_mem' := fun n {a} ha ↦ by
        change star (n • a) = n • a
        rw [zsmul_eq_mul, star_mul, show star (n : 𝓞 E) = (n : 𝓞 E) from map_intCast (starRingEnd (𝓞 E)) n,
          ha, mul_comm, ← zsmul_eq_mul] }
  have hfg : S.FG := IsNoetherian.noetherian S
  obtain ⟨s, hs⟩ := hfg
  let r := s.card
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let b : Fin r → 𝓞 E := fun k ↦ (e k).1
  refine ⟨r, b, fun k ↦ ?_, fun β hβ ↦ ?_⟩
  · have hmem : b k ∈ S := by
      rw [← hs]
      exact Submodule.subset_span (e k).2
    exact hmem
  · have hmem : β ∈ Submodule.span ℤ (s : Set (𝓞 E)) := hs.symm ▸ hβ
    rw [Finsupp.mem_span_iff_linearCombination] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨fun k ↦ c (e k), ?_⟩
    rw [← hc, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype c (fun i a ↦ a • (i : 𝓞 E)) (fun _ ↦ zero_smul _ _)]
    refine (Fintype.sum_equiv e _ _ fun k ↦ ?_).symm
    simp only [b, zsmul_eq_mul]

/-- **General-`E` `p`-adic Néron–Severi similitude theorem:**
for ANY CM field `E`, ANY odd unramified prime `p` (`3 ≤ p`), ANY formal logarithm `Z` with
`constantCoeff (Z i) = 0`, ANY normalized frame `u` (`constantCoeff u = 1`), and ANY finite
`ℤ`-spanning family `b : Fin r → 𝓞 E` of `{a : 𝓞 E | star a = a}`:
if every algebraic `𝓞 E`-endomorphism Picard comparison
`expSubst (2 • (L_α - ν • L) - p ^ N • ∑ k, m k • (L_{b_k + 1} - L_{b_k} - L))`
(for `α * star α - ν = p ^ N * ∑ k, m k * b_k`) is integral after `.subst Z`, then EVERY
`p`-adic similitude quotient `(cmLieSimQuotient E p hu u γ).subst Z` is integral! -/
theorem cmLieSimQuotient_subst_mem_of_endomorphism_comparisons
    (hu : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (hp3 : 3 ≤ p)
    (Z : InfinitePlace E → MvPowerSeries (InfinitePlace E) ℂ_[p])
    (hZ : ∀ i, constantCoeff (Z i) = 0)
    (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) (hu₀ : constantCoeff u = 1)
    {r : ℕ} (b : Fin r → 𝓞 E)
    (hb_span : ∀ β : 𝓞 E, star β = β → ∃ m : Fin r → ℤ, β = ∑ k : Fin r, (m k : 𝓞 E) * b k)
    (hcomp : ∀ (α : 𝓞 E) (ν N : ℕ) (m : Fin r → ℤ),
      α * star α - (ν : 𝓞 E) = (p ^ N : 𝓞 E) * ∑ k : Fin r, (m k : 𝓞 E) * b k →
      let L := mvLogOf u
      let L_of (a : 𝓞 E) := rescale (fun τ : InfinitePlace E ↦ ιₚ (Φ τ (a : E))) L
      (expSubst ((2 : ℂ_[p]) • (L_of α - (ν : ℂ_[p]) • L) -
        ((p ^ N : ℕ) : ℂ_[p]) • ∑ k : Fin r, (m k : ℂ_[p]) • (L_of (b k + 1) - L_of (b k) - L))).subst Z ∈
          seriesToCp.range)
    (γ : cmSimilitudeTorus E p hu) :
    (cmLieSimQuotient E p hu u γ).subst Z ∈ seriesToCp.range := by
  let L := mvLogOf u
  have hL₀ : constantCoeff L = 0 := constantCoeff_mvLogOf hu₀
  let L_of (a : 𝓞 E) := rescale (fun τ : InfinitePlace E ↦ ιₚ (Φ τ (a : E))) L
  let D_b (k : Fin r) := L_of (b k + 1) - L_of (b k) - L
  have hL_of₀ (a : 𝓞 E) : constantCoeff (L_of a) = 0 := by
    rw [constantCoeff_rescale_mv, hL₀]
  have hD_b₀ (k : Fin r) : constantCoeff (D_b k) = 0 := by
    simp [D_b, hL_of₀, hL₀]
  -- Choose sequence `(α_N, ν_N, m_N)` for every `N : ℕ`.
  have hseq (N : ℕ) : ∃ (α : 𝓞 E) (ν : ℕ) (m : Fin r → ℤ),
      α * star α - (ν : 𝓞 E) = (p ^ N : 𝓞 E) * ∑ k : Fin r, (m k : 𝓞 E) * b k ∧
      (∀ τ : InfinitePlace E, ‖ιₚ (Φ τ (α : E)) - (cmTorusWeight E p hu τ γ : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ N) ∧
      ‖(ν : ℂ_[p]) - (cmTorusNorm E p hu γ : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ N := by
    obtain ⟨α, ν, β, hβ_star, hβ_eq, hα_lim, hν_lim⟩ := exists_similitude_approx hu γ N
    obtain ⟨m, rfl⟩ := hb_span β hβ_star
    refine ⟨α, ν, m, hβ_eq, fun τ ↦ ?_, hν_lim⟩
    simpa only [embTorusWeight_phi_eq] using hα_lim (Φ τ)
  choose α_seq ν_seq m_seq h_eq hα_close hν_close using hseq
  let g_seq (N : ℕ) : MvPowerSeries (InfinitePlace E) ℂ_[p] :=
    (2 : ℂ_[p]) • (L_of (α_seq N) - (ν_seq N : ℂ_[p]) • L) -
      ((p ^ N : ℕ) : ℂ_[p]) • ∑ k : Fin r, (m_seq N k : ℂ_[p]) • D_b k
  let g_lim : MvPowerSeries (InfinitePlace E) ℂ_[p] :=
    (2 : ℂ_[p]) • (rescale (fun τ ↦ (cmTorusWeight E p hu τ γ : ℂ_[p])) L - (cmTorusNorm E p hu γ : ℂ_[p]) • L)
  have hg_seq₀ (N : ℕ) : constantCoeff (g_seq N) = 0 := by
    simp [g_seq, smul_eq_C_mul, hL_of₀, hL₀, hD_b₀]
  have hg_lim₀ : constantCoeff g_lim = 0 := by
    simp [g_lim, smul_eq_C_mul, constantCoeff_rescale_mv, hL₀]
  -- Coefficientwise convergence `g_seq N → g_lim` in `WithPiTopology`.
  have hp_lt_one : ‖(p : ℂ_[p])‖ < 1 := New.norm_p_lt_one
  have hp_pow_zero : Tendsto (fun N : ℕ ↦ ‖(p : ℂ_[p])‖ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp_lt_one
  have hα_tendsto (τ : InfinitePlace E) :
      Tendsto (fun N : ℕ ↦ ιₚ (Φ τ (α_seq N : E))) atTop (𝓝 (cmTorusWeight E p hu τ γ : ℂ_[p])) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ hα_close N τ) hp_pow_zero
  have hν_tendsto : Tendsto (fun N : ℕ ↦ (ν_seq N : ℂ_[p])) atTop (𝓝 (cmTorusNorm E p hu γ : ℂ_[p])) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hν_close hp_pow_zero
  have hg_tendsto : Tendsto g_seq atTop (𝓝 g_lim) := by
    change Tendsto (fun N d ↦ coeff d (g_seq N)) atTop (𝓝 (fun d ↦ coeff d g_lim))
    rw [tendsto_pi_nhds]
    intro d
    -- First part: `coeff d (2 • (L_of (α_seq N) - ν_seq N • L)) → coeff d g_lim`.
    have h1 : Tendsto (fun N ↦ coeff d ((2 : ℂ_[p]) • (L_of (α_seq N) - (ν_seq N : ℂ_[p]) • L)))
        atTop (𝓝 (coeff d g_lim)) := by
      simp only [g_lim, L_of, coeff_smul, map_sub, coeff_rescale]
      refine tendsto_const_nhds.mul (Tendsto.sub ?_ (hν_tendsto.mul tendsto_const_nhds))
      refine Tendsto.mul ?_ tendsto_const_nhds
      simp only [Finsupp.prod]
      have hprod : ∀ S : Finset (InfinitePlace E),
          Tendsto (fun N ↦ ∏ τ ∈ S, ιₚ (Φ τ (α_seq N : E)) ^ d τ) atTop
            (𝓝 (∏ τ ∈ S, (cmTorusWeight E p hu τ γ : ℂ_[p]) ^ d τ)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert τ S hτ ih =>
          simp_rw [Finset.prod_insert hτ]
          exact ((hα_tendsto τ).pow (d τ)).mul ih
      exact hprod d.support
    -- Second part: `coeff d ((p^N) • ∑ k, m_seq N k • D_b k) → 0`.
    have h2 : Tendsto (fun N ↦ coeff d (((p ^ N : ℕ) : ℂ_[p]) • ∑ k : Fin r, (m_seq N k : ℂ_[p]) • D_b k))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let M : ℝ := ∑ k : Fin r, ‖coeff d (D_b k)‖
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        (by simpa using hp_pow_zero.mul_const M)
      rw [coeff_smul, norm_mul, Nat.cast_pow, norm_pow, map_sum]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) N)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [coeff_smul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one ℂ_[p] (m_seq N k))
    have hsub := h1.sub h2
    simpa only [g_seq, map_sub, sub_zero] using hsub
  have hexp_tendsto : Tendsto (fun N ↦ expSubst (g_seq N)) atTop (𝓝 (expSubst g_lim)) := by
    change Tendsto (fun N d ↦ coeff d (expSubst (g_seq N))) atTop (𝓝 (fun d ↦ coeff d (expSubst g_lim)))
    rw [tendsto_pi_nhds]
    intro d
    -- In `expSubst g = ∑ n, (n!)⁻¹ • g^n`, only `n ≤ d.degree` contribute when `constantCoeff g = 0`.
    have hpow0 : ∀ (g : MvPowerSeries (InfinitePlace E) ℂ_[p]), constantCoeff g = 0 →
        ∀ (m : ℕ) (b : InfinitePlace E →₀ ℕ), b.degree < m → coeff b (g ^ m) = 0 := by
      intro g hg m
      induction m with
      | zero => intro b hb; omega
      | succ m ihm =>
        intro b hb
        rw [pow_succ, coeff_mul]
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hydeg : y.1.degree + y.2.degree = b.degree := by
          rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hy]
        by_cases hy2 : y.2 = 0
        · rw [hy2, coeff_zero_eq_constantCoeff_apply, hg, mul_zero]
        · obtain ⟨i, hi⟩ : ∃ i, y.2 i ≠ 0 := by by_contra! h; exact hy2 (Finsupp.ext h)
          have hle : y.2 i ≤ y.2.degree := by
            rw [Finsupp.degree_apply]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
          rw [ihm y.1 (by omega), zero_mul]
    have hcoeff_exp (g : MvPowerSeries (InfinitePlace E) ℂ_[p]) (hg : constantCoeff g = 0) :
        coeff d (expSubst g) =
          ∑ n ∈ Finset.range (d.degree + 1),
            PowerSeries.coeff n (PowerSeries.exp ℂ_[p]) * coeff d (g ^ n) := by
      rw [expSubst, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hg)]
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (d.degree + 1)) fun n hn ↦ by
        rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge; apply hn
        dsimp only; rw [hpow0 g hg n d (by omega), smul_zero]]
      refine Finset.sum_congr rfl fun n _ ↦ smul_eq_mul _ _
    simp_rw [hcoeff_exp (g_seq _) (hg_seq₀ _), hcoeff_exp g_lim hg_lim₀]
    have hsum_t : ∀ S : Finset ℕ,
        Tendsto (fun N ↦ ∑ n ∈ S, PowerSeries.coeff n (PowerSeries.exp ℂ_[p]) * coeff d (g_seq N ^ n))
          atTop (𝓝 (∑ n ∈ S, PowerSeries.coeff n (PowerSeries.exp ℂ_[p]) * coeff d (g_lim ^ n))) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert n S hn ih =>
        simp_rw [Finset.sum_insert hn]
        refine (tendsto_const_nhds.mul ?_).add ih
        exact ((MvPowerSeries.WithPiTopology.continuous_coeff ℂ_[p] d).continuousAt.tendsto.comp
          (hg_tendsto.pow n))
    exact hsum_t (Finset.range (d.degree + 1))
  have hsub_tendsto :
      Tendsto (fun N ↦ (expSubst (g_seq N)).subst Z) atTop (𝓝 ((expSubst g_lim).subst Z)) :=
    (New.continuous_subst_of_constantCoeff_eq_zero (Z := Z) hZ).continuousAt.tendsto.comp hexp_tendsto
  have hsq_mem : ((expSubst g_lim).subst Z) ∈ seriesToCp.range := by
    rw [mem_range_seriesToCp_iff]
    intro d
    have hd_lim : Tendsto (fun N ↦ ‖coeff d ((expSubst (g_seq N)).subst Z)‖) atTop
        (𝓝 ‖coeff d ((expSubst g_lim).subst Z)‖) :=
      ((tendsto_pi_nhds.mp hsub_tendsto) d).norm
    exact le_of_tendsto hd_lim (Eventually.of_forall fun N ↦
      mem_range_seriesToCp_iff.mp (hcomp (α_seq N) (ν_seq N) N (m_seq N) (h_eq N)) d)
  -- Now `(expSubst g_lim).subst Z = ((cmLieSimQuotient E p hu u γ).subst Z) ^ 2 = expSubst (2 • h)`.
  let h_log : MvPowerSeries (InfinitePlace E) ℂ_[p] :=
    (rescale (fun τ ↦ (cmTorusWeight E p hu τ γ : ℂ_[p])) L - (cmTorusNorm E p hu γ : ℂ_[p]) • L).subst Z
  have harg₀ : constantCoeff (rescale (fun τ ↦ (cmTorusWeight E p hu τ γ : ℂ_[p])) L -
      (cmTorusNorm E p hu γ : ℂ_[p]) • L) = 0 := by
    rw [map_sub, constantCoeff_rescale_mv, smul_eq_C_mul, map_mul, hL₀, mul_zero, sub_self]
  have hh₀ : constantCoeff h_log = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hZ) hZ harg₀
  have hsim_eq : (cmLieSimQuotient E p hu u γ).subst Z = expSubst h_log := by
    rw [cmLieSimQuotient, expSubst, expSubst, PowerSeries.subst_def, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.of_constantCoeff_zero harg₀).const
        (hasSubst_of_constantCoeff_zero hZ)]
  have hpow2_eq : expSubst h_log ^ 2 = (expSubst g_lim).subst Z := by
    rw [← hsim_eq, ← subst_pow (hasSubst_of_constantCoeff_zero hZ), cmLieSimQuotient,
      ← expSubst_nsmul harg₀ 2, ← Nat.cast_smul_eq_nsmul ℂ_[p], Nat.cast_ofNat]
  rw [hsim_eq]
  have hcop2 : p.Coprime 2 := hp.out.coprime_iff_not_dvd.mpr (by
    intro hdvd; have := Nat.le_of_dvd (by decide) hdvd; omega)
  exact expSubst_mem_range_of_pow (m := 2) hcop2 hh₀ (hpow2_eq ▸ hsq_mem)

end PadicNeronSeveri

/-! ## 3. Formal-Group Chart Invariance & Equivariant-Averaging Descent -/

section FormalGroupDescent

variable {E : Type} [Field E] [CMType E] {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

omit [PadicPlace p] in
/-- Strict integral change of coordinates preserves `CubicalMultiplication.HasIntegralAddition`. -/
theorem hasIntegralAddition_of_integralEquiv {σ : Type} [Fintype σ]
    (Z₁ Z₂ : σ → MvPowerSeries σ ℂ_[p])
    (Φ Ψ : σ → MvPowerSeries σ (valRingCp p))
    (hΦ₀ : ∀ i, constantCoeff (Φ i) = 0) (hΨ₀ : ∀ i, constantCoeff (Ψ i) = 0)
    (hΦΨ : ∀ i, (Φ i).subst Ψ = X i)
    (hZ : ∀ i, Z₂ i = (Z₁ i).subst (fun j ↦ seriesToCp (Φ j)))
    (hadd : CubicalMultiplication.HasIntegralAddition (p := p) Z₁) :
    CubicalMultiplication.HasIntegralAddition (p := p) Z₂ := by
  obtain ⟨A, hA₀, hA⟩ := hadd
  let Φ_block (v : Fin 2 × σ) : MvPowerSeries (Fin 2 × σ) (valRingCp p) :=
    rename (Prod.mk v.1) (Φ v.2)
  have hΦ_block₀ (v : Fin 2 × σ) : constantCoeff (Φ_block v) = 0 := by
    simp [Φ_block, constantCoeff_rename, hΦ₀]
  let A₂ (i : σ) : MvPowerSeries (Fin 2 × σ) (valRingCp p) :=
    (Ψ i).subst (fun j ↦ (A j).subst Φ_block)
  have hA₂₀ (i : σ) : constantCoeff (A₂ i) = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero fun j ↦
      constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hΦ_block₀) hΦ_block₀ (hA₀ j))
      (fun j ↦ constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hΦ_block₀) hΦ_block₀ (hA₀ j))
      (hΨ₀ i)
  refine ⟨A₂, hA₂₀, fun i ↦ ?_⟩
  have hΦ_cp₀ (j : σ) : constantCoeff (seriesToCp (Φ j)) = 0 := by
    rw [seriesToCp, constantCoeff_map, hΦ₀ j]; rfl
  have hA_sub₀ (j : σ) : constantCoeff ((A j).subst Φ_block) = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hΦ_block₀) hΦ_block₀ (hA₀ j)
  have hΦA₂ : (fun j ↦ (seriesToCp (Φ j)).subst (fun k ↦ seriesToCp (A₂ k))) =
      fun j ↦ seriesToCp ((A j).subst Φ_block) := by
    funext j
    rw [seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hA₂₀)]
    congr 1
    dsimp only [A₂]
    rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hΨ₀)
      (hasSubst_of_constantCoeff_zero hA_sub₀),
      hΦΨ j, subst_X (hasSubst_of_constantCoeff_zero hA_sub₀)]
  rw [hZ i, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hΦ_cp₀)
      (hasSubst_of_constantCoeff_zero fun k ↦ by rw [seriesToCp, constantCoeff_map, hA₂₀ k]; rfl),
    hΦA₂]
  have hsub_Φ := congrArg (fun f : MvPowerSeries (Fin 2 × σ) ℂ_[p] ↦
      f.subst (fun v ↦ seriesToCp (Φ_block v))) (hA i)
  have hΦ_block_cp_sub : HasSubst (fun v : Fin 2 × σ ↦ seriesToCp (Φ_block v)) :=
    hasSubst_of_constantCoeff_zero fun v ↦ by rw [seriesToCp, constantCoeff_map, hΦ_block₀ v]; rfl
  rw [subst_comp_subst_apply
      (hasSubst_of_constantCoeff_zero fun j ↦ by rw [seriesToCp, constantCoeff_map, hA₀ j]; rfl)
      hΦ_block_cp_sub] at hsub_Φ
  have hlhs : (fun j ↦ (seriesToCp (A j)).subst (fun v ↦ seriesToCp (Φ_block v))) =
      fun j ↦ seriesToCp ((A j).subst Φ_block) := by
    funext j
    rw [seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hΦ_block₀)]
  rw [hlhs] at hsub_Φ
  refine hsub_Φ.trans ?_
  rw [CubicalMultiplication.blockLog, CubicalMultiplication.blockLog,
    ← coe_substAlgHom hΦ_block_cp_sub, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [coe_substAlgHom hΦ_block_cp_sub, rename_eq_subst,
    subst_comp_subst_apply (HasSubst.X_comp (Prod.mk a)) hΦ_block_cp_sub,
    hZ i, rename_eq_subst,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hΦ_cp₀) (HasSubst.X_comp (Prod.mk a))]
  congr 1; funext j
  rw [Function.comp_apply, subst_X hΦ_block_cp_sub]
  dsimp only [Φ_block]
  rw [seriesToCp, ← rename_map, rename_eq_subst]

omit [PadicPlace p] in
/-- Strict integral change of coordinates preserves `CubicalMultiplication.HasIntegralCube`. -/
theorem hasIntegralCube_of_integralEquiv {σ : Type} [Fintype σ]
    (Z₁ Z₂ : σ → MvPowerSeries σ ℂ_[p])
    (hZ₁ : ∀ i, constantCoeff (Z₁ i) = 0) (hZ₂ : ∀ i, constantCoeff (Z₂ i) = 0)
    (Φ : σ → MvPowerSeries σ (valRingCp p)) (hΦ₀ : ∀ i, constantCoeff (Φ i) = 0)
    (hZ : ∀ i, Z₂ i = (Z₁ i).subst (fun j ↦ seriesToCp (Φ j)))
    (u : (MvPowerSeries σ ℂ_[p])ˣ)
    (hc : CubicalMultiplication.HasIntegralCube Z₁ hZ₁ u) :
    CubicalMultiplication.HasIntegralCube Z₂ hZ₂ u := by
  let Φ_block (v : Fin 3 × σ) : MvPowerSeries (Fin 3 × σ) (valRingCp p) :=
    rename (Prod.mk v.1) (Φ v.2)
  have hΦ_block₀ (v : Fin 3 × σ) : constantCoeff (Φ_block v) = 0 := by
    simp [Φ_block, constantCoeff_rename, hΦ₀]
  have hΦ_block_sub : HasSubst Φ_block := hasSubst_of_constantCoeff_zero hΦ_block₀
  have hΦ_block_cp_sub : HasSubst (fun v : Fin 3 × σ ↦ seriesToCp (Φ_block v)) :=
    hΦ_block_sub.map _
  obtain ⟨U, hU⟩ := hc
  refine ⟨Units.map (substAlgHom (R := valRingCp p) hΦ_block_sub).toMonoidHom U, ?_⟩
  apply Units.ext
  have hmap : (Units.map (seriesToCp (p := p)).toMonoidHom
      (Units.map (substAlgHom (R := valRingCp p) hΦ_block_sub).toMonoidHom U)).val =
      (Units.map (substAlgHom (R := ℂ_[p]) hΦ_block_cp_sub).toMonoidHom
        (Units.map (seriesToCp (p := p)).toMonoidHom U)).val := by
    change seriesToCp (substAlgHom hΦ_block_sub U.val) = substAlgHom hΦ_block_cp_sub (seriesToCp U.val)
    simp only [substAlgHom_apply, seriesToCp, map_subst hΦ_block_sub]
  rw [hmap, hU]
  have hpull (S : Finset (Fin 3)) :
      Units.map (substAlgHom (R := ℂ_[p]) hΦ_block_cp_sub).toMonoidHom
          (CubicalMultiplication.blockFrame Z₁ hZ₁ u S) =
        CubicalMultiplication.blockFrame Z₂ hZ₂ u S := by
    apply Units.ext
    have hb1 : (CubicalMultiplication.blockFrame Z₁ hZ₁ u S).val =
        u.val.subst (CubicalMultiplication.blockLog Z₁ S) := substAlgHom_apply _ _
    have hb2 : (CubicalMultiplication.blockFrame Z₂ hZ₂ u S).val =
        u.val.subst (CubicalMultiplication.blockLog Z₂ S) := substAlgHom_apply _ _
    change substAlgHom hΦ_block_cp_sub (CubicalMultiplication.blockFrame Z₁ hZ₁ u S).val = _
    rw [hb1, hb2, substAlgHom_apply,
      subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun i ↦ by
          simp [CubicalMultiplication.blockLog, constantCoeff_rename, hZ₁])
        hΦ_block_cp_sub]
    congr 1; funext i
    rw [CubicalMultiplication.blockLog, CubicalMultiplication.blockLog,
      ← coe_substAlgHom hΦ_block_cp_sub, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [coe_substAlgHom hΦ_block_cp_sub, rename_eq_subst,
      subst_comp_subst_apply (HasSubst.X_comp (Prod.mk a)) hΦ_block_cp_sub,
      hZ i, rename_eq_subst,
      subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun j ↦ by rw [seriesToCp, constantCoeff_map, hΦ₀ j]; rfl)
        (HasSubst.X_comp (Prod.mk a))]
    congr 1; funext j
    rw [Function.comp_apply, subst_X hΦ_block_cp_sub]
    dsimp only [Φ_block]
    rw [seriesToCp, ← rename_map, rename_eq_subst]
  have htern : Units.map (substAlgHom (R := ℂ_[p]) hΦ_block_cp_sub).toMonoidHom
      (CubicalMultiplication.ternaryQuotient (CubicalMultiplication.blockFrame Z₁ hZ₁ u)) =
      CubicalMultiplication.ternaryQuotient (CubicalMultiplication.blockFrame Z₂ hZ₂ u) := by
    simp only [CubicalMultiplication.ternaryQuotient, map_div, map_mul, hpull]
  exact congrArg Units.val htern

/-- **General-`k` formal-group & algebraic-endomorphism reduction of `cmField_bounds`:**
for EVERY totally real field `k`, EVERY `P : Parameters k`, stage `s`, good unramified odd prime
`p` (`3 ≤ p`, `hu`), and `M : ERH.ThetaModel P s`:
reduces `M.HasCMCartierBounds hu` (all four clauses of `cmField_bounds`: origin, Cartier
multiplication bounds, off-character similitude bound, and coordinate radii) directly to ONE raw
strict formal group chart `T` over `ℂ_[p]` with integral addition law `A`, mod-`(p)` CM Dieudonné
Frobenius, mod-`(p)` `cmSimilitudeTorus`-equivariance, `cmSimilitudeTorus`-stability of `𝒪[[T]]`,
ternary cube integrality, algebraic `𝓞 (P.E s)`-endomorphism Picard comparisons (ZERO non-algebraic
`p`-adic similitude tests!), and coordinate regularity in `𝒪[[T]]`. -/
theorem ThetaModel.HasCMCartierBounds.of_formalGroup_and_endomorphism_comparisons
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (M : ERH.ThetaModel P s)
    {hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1}
    (hp3 : 3 ≤ p)
    (h₀ : ‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1)
    -- 1. Raw strict formal group chart `T` with formal inverse `Z_T` and integral addition law.
    (T Z_T : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
    (hT₀ : ∀ τ, constantCoeff (T τ) = 0)
    (hT₁ : ∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (T τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) ℂ_[p]))
    (hZ_T₀ : ∀ τ, constantCoeff (Z_T τ) = 0)
    (hTZ : ∀ τ, (T τ).subst Z_T = MvPowerSeries.X τ)
    (hZT : ∀ τ, (Z_T τ).subst T = MvPowerSeries.X τ)
    (hadd : CubicalMultiplication.HasIntegralAddition (p := p) Z_T)
    -- 2. Rescaled integral chart `Y₀` satisfies mod-(p) CM Dieudonné Frobenius & mod-(p) equivariance,
    --    and `cmSimilitudeTorus` preserves the integral coordinate ring `𝒪[[T]]`.
    (scaleUnit : P.Φ s → (valRingCp p)ˣ)
    (Y₀ : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p))
    (hY₀_eq : ∀ τ,
      let t (σ : P.Φ s) : ℂ_[p] := ((CMCartierParameters.mk scaleUnit (fun _ _ ↦ 0) : CMCartierParameters (P.E s) p hu).scale σ : ℂ_[p])
      rescale t (T τ) = t τ • seriesToCp (Y₀ τ))
    (N : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p))
    (hN_low : ∀ τ (d : P.Φ s →₀ ℕ), d.degree < 2 → coeff d (N τ) = 0)
    (hN_mod : ∀ τ, C (p : valRingCp p) ∣
      N τ + MvPowerSeries.X (cmFieldWord_markEquiv (P.E s) p ((cmFieldWord (P.E s) p).predMark ((cmFieldWord_markEquiv (P.E s) p).symm τ))) ^
        p ^ (cmFieldWord (P.E s) p).predExp ((cmFieldWord_markEquiv (P.E s) p).symm τ))
    (hY₀_mul : ∀ τ, rescale (fun _ ↦ (p : ℂ_[p])) (seriesToCp (Y₀ τ)) =
      (p : ℂ_[p]) • (seriesToCp (Y₀ τ) + (seriesToCp (N τ)).subst (fun i ↦ seriesToCp (Y₀ i))))
    (hY₀_equiv_mod : ∀ (γ : cmSimilitudeTorus (P.E s) p hu) (τ : P.Φ s),
      C (p : valRingCp p) ∣
        rescale (fun σ ↦ (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) σ γ : valRingCp p)) (Y₀ τ) -
          (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) τ γ : valRingCp p) • Y₀ τ)
    (hT_torus : ∀ (γ : cmSimilitudeTorus (P.E s) p hu) (τ : P.Φ s),
      ∃ G : MvPowerSeries (P.Φ s) (valRingCp p),
        rescale (fun σ ↦ (cmTorusWeight (P.E s) p hu σ γ : ℂ_[p])) (T τ) = (seriesToCp G).subst T)
    -- 3. Ternary cube integrality on `Z_T`.
    (hcube : CubicalMultiplication.HasIntegralCube Z_T hZ_T₀ (M.goodPrimeFrame p))
    -- 4. Purely algebraic `𝓞 (P.E s)`-endomorphism Picard comparisons on `Z_T`.
    {r : ℕ} (b : Fin r → 𝓞 (P.E s))
    (hb_span : ∀ β : 𝓞 (P.E s), star β = β → ∃ m : Fin r → ℤ, β = ∑ k : Fin r, (m k : 𝓞 (P.E s)) * b k)
    (hcomp : ∀ (α : 𝓞 (P.E s)) (ν N_p : ℕ) (m : Fin r → ℤ),
      α * star α - (ν : 𝓞 (P.E s)) = (p ^ N_p : 𝓞 (P.E s)) * ∑ k : Fin r, (m k : 𝓞 (P.E s)) * b k →
      let u := (thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom)
      let L := mvLogOf u
      let L_of (a : 𝓞 (P.E s)) := rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ (a : P.E s))) L
      (expSubst ((2 : ℂ_[p]) • (L_of α - (ν : ℂ_[p]) • L) -
        ((p ^ N_p : ℕ) : ℂ_[p]) • ∑ k : Fin r, (m k : ℂ_[p]) • (L_of (b k + 1) - L_of (b k) - L))).subst Z_T ∈
          seriesToCp.range)
    -- 5. Model coordinates are regular in `Z_T`.
    (hX : ∀ τ, (((M.X τ).map (ιₚ.comp M.K.val.toRingHom)).subst Z_T) ∈ seriesToCp.range) :
    M.HasCMCartierBounds hu := by
  let C₀ : CMCartierParameters (P.E s) p hu := ⟨scaleUnit, fun _ _ ↦ 0⟩
  let t (σ : P.Φ s) : ℂ_[p] := (C₀.scale σ : ℂ_[p])
  have ht_ne (σ : P.Φ s) : t σ ≠ 0 :=
    norm_ne_zero_iff.mp ((C₀.norm_scale σ).trans_gt (Real.rpow_pos_of_pos (mod_cast hp.out.pos) _)).ne'
  have hY₀₀ (τ : P.Φ s) : constantCoeff (Y₀ τ) = 0 := by
    have h1 := congrArg constantCoeff (hY₀_eq τ)
    rw [constantCoeff_rescale_mv, hT₀ τ, smul_eq_C_mul, map_mul, constantCoeff_C] at h1
    exact Subtype.ext ((mul_eq_zero.mp h1.symm).resolve_left (ht_ne τ))
  have hY₀₁ (τ : P.Φ s) (d : P.Φ s →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (Y₀ τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp p)) := by
    have h1 := congrArg (coeff d) (hY₀_eq τ)
    rw [coeff_rescale, coeff_smul, hT₁ τ d hd] at h1
    apply Subtype.ext
    by_cases hdx : d = Finsupp.single τ 1
    · subst hdx
      rw [coeff_X, ite_eq_left rfl, mul_one,
        Finsupp.prod_single_index (h := fun s_1 m ↦ t s_1 ^ m) (pow_zero _), pow_one] at h1
      have h1' : coeff (Finsupp.single τ 1) (seriesToCp (Y₀ τ)) = 1 :=
        mul_left_cancel₀ (ht_ne τ) (h1.symm.trans (mul_one _).symm)
      simpa [seriesToCp, coeff_X] using h1'
    · rw [coeff_X, ite_eq_right hdx, mul_zero] at h1
      have h1' : coeff d (seriesToCp (Y₀ τ)) = 0 := (mul_eq_zero.mp h1.symm).resolve_left (ht_ne τ)
      simpa [seriesToCp, coeff_X, hdx] using h1'
  -- Step 1: Equivariant-averaging Cartier chart `C`.
  obtain ⟨C, hC_scaleUnit, hC_chart⟩ :=
    CMCartierParameters.exists_of_integralChart_mod_prime (E := P.E s) (p := p) (hu := hu)
      scaleUnit Y₀ hY₀₀ hY₀₁ N hN_low hN_mod hY₀_mul hY₀_equiv_mod
  have hC_scale (σ : P.Φ s) : (C.scale σ : ℂ_[p]) = t σ := by
    simp [C₀, t, CMCartierParameters.scale, hC_scaleUnit]
  -- Step 2: Express `C.unscaledChart` as an integral strict series `Ψ` in `T`.
  have hresc_smul (a : P.Φ s → ℂ_[p]) (c : ℂ_[p]) (f : MvPowerSeries (P.Φ s) ℂ_[p]) :
      rescale a (c • f) = c • rescale a f := by
    apply MvPowerSeries.ext; intro d; simp [coeff_rescale, mul_left_comm]
  have hY₀_to_T (τ : P.Φ s) : t τ • rescale (fun σ ↦ (t σ)⁻¹) (seriesToCp (Y₀ τ)) = T τ := by
    have h := congrArg (rescale (fun σ ↦ (t σ)⁻¹)) (hY₀_eq τ)
    rw [rescale_rescale, show t * (fun σ ↦ (t σ)⁻¹) = 1 from funext fun σ ↦ mul_inv_cancel₀ (ht_ne σ),
      rescale_one, RingHom.id_apply, hresc_smul] at h
    exact h.symm
  have hUnscaled_eq (τ : P.Φ s) :
      C.unscaledChart τ =
        (CMCartierParameters.torusCardInv (P.E s) p hu : ℂ_[p]) •
          ∑ γ : cmSimilitudeTorus (P.E s) p hu,
            ((((CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val : valRingCp p) : ℂ_[p]) •
              rescale (fun σ ↦ (cmTorusWeight (P.E s) p hu σ γ : ℂ_[p])) (T τ) := by
    rw [CMCartierParameters.unscaledChart, hC_scale τ, hC_chart τ]
    simp_rw [hC_scale]
    simp only [CMCartierParameters.torusAverageChart, seriesToCp_smul, map_sum,
      show ∀ γ, seriesToCp (rescale (fun σ ↦ (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) σ γ : valRingCp p)) (Y₀ τ)) =
        rescale (fun σ ↦ (cmTorusWeight (P.E s) p hu σ γ : ℂ_[p])) (seriesToCp (Y₀ τ)) from fun γ ↦ by
          rw [seriesToCp, map_rescale]
          exact congrArg (fun a ↦ rescale a (seriesToCp (Y₀ τ)))
            (funext fun σ ↦ CMCartierParameters.torusWeightVal_coe σ γ)]
    rw [hresc_smul, smul_comm (t τ), map_sum, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [hresc_smul, smul_comm (t τ)]
    congr 1
    rw [rescale_rescale, mul_comm (fun σ ↦ (cmTorusWeight (P.E s) p hu σ γ : ℂ_[p])),
      ← rescale_rescale, ← hY₀_to_T τ, hresc_smul]
  choose G_tor hG_tor using hT_torus
  let Ψ (τ : P.Φ s) : MvPowerSeries (P.Φ s) (valRingCp p) :=
    CMCartierParameters.torusCardInv (P.E s) p hu •
      ∑ γ : cmSimilitudeTorus (P.E s) p hu,
        ((CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val •
          G_tor γ τ
  have hΨ_subst (τ : P.Φ s) : (seriesToCp (Ψ τ)).subst T = C.unscaledChart τ := by
    have hT_sub : HasSubst T := hasSubst_of_constantCoeff_zero hT₀
    rw [hUnscaled_eq τ]
    simp only [Ψ, seriesToCp_smul, map_sum, ← coe_substAlgHom hT_sub, map_smul, map_sum]
    congr 1; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [coe_substAlgHom, hG_tor γ τ]
  -- `Ψ` is strict (`constantCoeff = 0` and linear part `X`), hence has a strict integral inverse `Φ`.
  have hΨ_eq_Z_T (τ : P.Φ s) : seriesToCp (Ψ τ) = (C.unscaledChart τ).subst Z_T := by
    have h := congrArg (fun f : MvPowerSeries (P.Φ s) ℂ_[p] ↦ f.subst Z_T) (hΨ_subst τ)
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT₀) (hasSubst_of_constantCoeff_zero hZ_T₀),
      show (fun σ ↦ (T σ).subst Z_T) = MvPowerSeries.X from funext hTZ, subst_self, id_eq] at h
    exact h
  have hΨ₀ (τ : P.Φ s) : constantCoeff (Ψ τ) = 0 := by
    have h := congrArg constantCoeff (hΨ_eq_Z_T τ)
    rw [constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hZ_T₀) hZ_T₀ (C.unscaledChart_zero τ),
      seriesToCp, constantCoeff_map] at h
    exact Subtype.ext h
  have hUnscaled_lin (τ : P.Φ s) (d : P.Φ s →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (C.unscaledChart τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) ℂ_[p]) := by
    have havg_lin : coeff d (CMCartierParameters.torusAverageChart (E := P.E s) (p := p) (hu := hu) Y₀ τ) =
        coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp p)) := by
      simp only [CMCartierParameters.torusAverageChart, coeff_smul, map_sum, coeff_rescale]
      have hterm (γ : cmSimilitudeTorus (P.E s) p hu) :
          ((CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val *
            (d.prod (fun σ k ↦ (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) σ γ : valRingCp p) ^ k) *
              coeff d (Y₀ τ)) =
            coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp p)) := by
        rw [hY₀₁ τ d hd]
        by_cases hdx : d = Finsupp.single τ 1
        · subst hdx; simp [coeff_X, Finsupp.prod_single_index]
        · simp [coeff_X, hdx]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        CMCartierParameters.torusCardInv_mul_card, one_mul]
    rw [CMCartierParameters.unscaledChart, hC_scale τ, hC_chart τ, coeff_smul, coeff_rescale]
    have hcoe : coeff d (seriesToCp (CMCartierParameters.torusAverageChart (E := P.E s) (p := p) (hu := hu) Y₀ τ)) =
        coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) ℂ_[p]) := by
      rw [seriesToCp, coeff_map, havg_lin]
      by_cases hdx : d = Finsupp.single τ 1
      · subst hdx; simp [coeff_X]
      · simp [coeff_X, hdx]
    rw [hcoe]
    by_cases hdx : d = Finsupp.single τ 1
    · subst hdx
      rw [coeff_X, ite_eq_left rfl, mul_one,
        Finsupp.prod_single_index (h := fun s_1 m ↦ (C.scale s_1 : ℂ_[p])⁻¹ ^ m) (pow_zero _),
        pow_one, hC_scale τ, mul_inv_cancel₀ (ht_ne τ)]
    · rw [coeff_X, ite_eq_right hdx, mul_zero, mul_zero]
  have hΨ₁ (τ : P.Φ s) (d : P.Φ s →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (Ψ τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp p)) := by
    by_cases hd0 : d = 0
    · subst hd0; rw [coeff_zero_eq_constantCoeff_apply, hΨ₀ τ, coeff_zero_eq_constantCoeff_apply, constantCoeff_X]
    · obtain ⟨σ, rfl⟩ : ∃ σ, d = Finsupp.single σ 1 := by
        obtain ⟨σ, hσ⟩ : ∃ σ, d σ ≠ 0 := by by_contra! h; exact hd0 (Finsupp.ext h)
        refine ⟨σ, Finsupp.ext fun ρ ↦ ?_⟩
        by_cases hρ : ρ = σ
        · subst hρ
          have hle : d ρ ≤ d.degree := by
            rw [Finsupp.degree_apply]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hσ)
          simp only [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hρ]
          by_contra hρ0
          have h2 : d σ + d ρ ≤ d.degree := by
            rw [Finsupp.degree_apply]
            have hsub : ({σ, ρ} : Finset (P.Φ s)) ⊆ d.support := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact Finsupp.mem_support_iff.mpr (by assumption)
            have := Finset.sum_le_sum_of_subset (f := fun x ↦ d x) hsub
            rw [Finset.sum_pair (Ne.symm hρ)] at this
            exact this
          omega
      have h1 := congrArg (coeff (Finsupp.single σ 1)) (hΨ_subst τ)
      rw [hUnscaled_lin τ (Finsupp.single σ 1) (by simp)] at h1
      have hcs : coeff (Finsupp.single σ 1) ((seriesToCp (Ψ τ)).subst T) =
          constantCoeff (pderiv σ ((seriesToCp (Ψ τ)).subst T)) := by
        simp [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv]
      rw [hcs, New.pderiv_subst (hasSubst_of_constantCoeff_zero hT₀), map_sum] at h1
      have hsum_eq : ∑ k : P.Φ s, constantCoeff ((pderiv k (seriesToCp (Ψ τ))).subst T * pderiv σ (T k)) =
          ((coeff (Finsupp.single σ 1) (Ψ τ) : valRingCp p) : ℂ_[p]) := by
        have hterm' (k : P.Φ s) :
            constantCoeff ((pderiv k (seriesToCp (Ψ τ))).subst T * pderiv σ (T k)) =
              if k = σ then ((coeff (Finsupp.single σ 1) (Ψ τ) : valRingCp p) : ℂ_[p]) else 0 := by
          have hc_sub : constantCoeff ((pderiv k (seriesToCp (Ψ τ))).subst T) =
              ((coeff (Finsupp.single k 1) (Ψ τ) : valRingCp p) : ℂ_[p]) := by
            have hsub0 : constantCoeff ((pderiv k (seriesToCp (Ψ τ)) -
                MvPowerSeries.C (constantCoeff (pderiv k (seriesToCp (Ψ τ))))).subst T) = 0 :=
              constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hT₀) hT₀
                (by rw [map_sub, constantCoeff_C, sub_self])
            have heq0 : (pderiv k (seriesToCp (Ψ τ)) -
                MvPowerSeries.C (constantCoeff (pderiv k (seriesToCp (Ψ τ))))).subst T =
                (pderiv k (seriesToCp (Ψ τ))).subst T -
                  MvPowerSeries.C (constantCoeff (pderiv k (seriesToCp (Ψ τ)))) := by
              rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero hT₀), map_sub]
              congr 1
              exact AlgHom.commutes (substAlgHom (hasSubst_of_constantCoeff_zero hT₀)) _
            rw [heq0, map_sub, constantCoeff_C, sub_eq_zero] at hsub0
            rw [hsub0, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv,
              zero_add, seriesToCp, coeff_map]; simp
          have hc_T : constantCoeff (pderiv σ (T k)) = if k = σ then 1 else 0 := by
            rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv,
              zero_add, hT₁ k (Finsupp.single σ 1) (by simp)]
            by_cases hkσ : k = σ
            · subst hkσ; simp [coeff_X]
            · rw [coeff_X, ite_eq_right (fun h ↦ hkσ ((Finsupp.single_left_inj one_ne_zero).mp h).symm),
                ite_eq_right hkσ, zero_mul]
          rw [map_mul, hc_sub, hc_T]
          split_ifs with hkσ
          · subst hkσ; rw [mul_one]
          · rw [mul_zero]
        simp_rw [hterm']; simp
      rw [hsum_eq] at h1
      apply Subtype.ext
      rw [h1]
      by_cases hστ : σ = τ
      · subst hστ; simp [coeff_X]
      · simp [coeff_X, Finsupp.single_left_inj one_ne_zero, hστ]
  obtain ⟨Φ, hΦ₀, hΦ₁, hΨΦ⟩ := CMCartierParameters.strictRightInverse Ψ hΨ₁
  obtain ⟨Ξ, hΞ₀, _, hΦΞ⟩ := CMCartierParameters.strictRightInverse Φ hΦ₁
  have hΞ_eq : Ξ = Ψ := by
    funext τ
    have h := congrArg (fun f : MvPowerSeries (P.Φ s) (valRingCp p) ↦ f.subst Ξ) (hΨΦ τ)
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hΦ₀) (hasSubst_of_constantCoeff_zero hΞ₀),
      show (fun i ↦ (Φ i).subst Ξ) = MvPowerSeries.X from funext hΦΞ,
      subst_X (hasSubst_of_constantCoeff_zero hΞ₀)] at h
    exact h.symm.trans (congrFun MvPowerSeries.subst_self _)
  have hΦΨ (τ : P.Φ s) : (Φ τ).subst Ψ = MvPowerSeries.X τ := hΞ_eq ▸ hΦΞ τ
  -- Step 3: Exact relation `C.chartLog i = (Z_T i).subst (seriesToCp ∘ Φ)`.
  have hT_chartLog (j : P.Φ s) : (T j).subst C.chartLog = seriesToCp (Φ j) := by
    have hT_eq : (seriesToCp (Φ j)).subst C.unscaledChart = T j := by
      have h2 : (seriesToCp (Φ j)).subst C.unscaledChart =
          (seriesToCp ((Φ j).subst Ψ)).subst T := by
        rw [seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hΨ₀),
          subst_comp_subst_apply
            (hasSubst_of_constantCoeff_zero fun k ↦ by rw [constantCoeff_map, hΨ₀ k]; rfl)
            (hasSubst_of_constantCoeff_zero hT₀)]
        congr 1; funext k; exact (hΨ_subst k).symm
      rw [h2, hΦΨ j, seriesToCp, map_X, subst_X (hasSubst_of_constantCoeff_zero hT₀)]
    have h3 := congrArg (fun f : MvPowerSeries (P.Φ s) ℂ_[p] ↦ f.subst C.chartLog) hT_eq
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero C.unscaledChart_zero)
        (hasSubst_of_constantCoeff_zero C.chartLog_zero),
      show (fun k ↦ (C.unscaledChart k).subst C.chartLog) = MvPowerSeries.X from funext C.unscaledChart_subst_chartLog,
      subst_self, id_eq] at h3
    exact h3.symm
  have hChartLog_eq (i : P.Φ s) : C.chartLog i = (Z_T i).subst (fun j ↦ seriesToCp (Φ j)) := by
    have h4 := congrArg (fun f : MvPowerSeries (P.Φ s) ℂ_[p] ↦ f.subst C.chartLog) (hZT i)
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT₀)
        (hasSubst_of_constantCoeff_zero C.chartLog_zero),
      subst_X (hasSubst_of_constantCoeff_zero C.chartLog_zero)] at h4
    rw [← h4]
    congr 1; funext j; exact hT_chartLog j
  have hreg_transport {F : MvPowerSeries (P.Φ s) ℂ_[p]} (hF : F.subst Z_T ∈ seriesToCp.range) :
      F.subst C.chartLog ∈ seriesToCp.range := by
    obtain ⟨G, hG⟩ := hF
    refine ⟨G.subst Φ, ?_⟩
    rw [show seriesToCp (G.subst Φ) = (seriesToCp G).subst (fun j ↦ seriesToCp (Φ j)) by
        rw [seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hΦ₀)],
      hG, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hZ_T₀)
        (hasSubst_of_constantCoeff_zero fun j ↦ by rw [seriesToCp, constantCoeff_map, hΦ₀ j]; rfl)]
    congr 1; funext j; exact (hChartLog_eq j).symm
  -- Step 4: Assemble `HasGoodPrimeCubicalChart` and apply `HasCMCartierBounds.of_cubicalChart`!
  refine ThetaModel.HasCMCartierBounds.of_cubicalChart M hp3 ?_ h₀
  refine ⟨C,
    hasIntegralAddition_of_integralEquiv Z_T C.chartLog Φ Ψ hΦ₀ hΨ₀ hΦΨ hChartLog_eq hadd,
    hasIntegralCube_of_integralEquiv Z_T C.chartLog hZ_T₀ C.chartLog_zero Φ hΦ₀ hChartLog_eq _ hcube,
    fun γ ↦ hreg_transport ?_,
    fun τ ↦ hreg_transport (hX τ)⟩
  have hu_one : constantCoeff (M.goodPrimeFrame p).val = 1 := by
    change constantCoeff ((thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom)) = 1
    rw [MvPowerSeries.constantCoeff_map, constantCoeff_thetaModelNormU, map_one]
  exact cmLieSimQuotient_subst_mem_of_endomorphism_comparisons hu hp3 Z_T hZ_T₀
    (M.goodPrimeFrame p).val hu_one b hb_span (by
      intro α ν N_p m heq
      exact hcomp α ν N_p m heq) γ

end FormalGroupDescent

end ERH
