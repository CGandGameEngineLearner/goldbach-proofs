import New.Derivatives.Divisibility.AuxPrimeOriginDisk

/-!
# Ramified-Block Teichmüller Averaging & `[P.rEInt s]`-Multiplication Law `N_ram` (`EF-PLAN-002 · D3`)

Builds directly on `AuxPrimeOriginDisk.exists_blockDecoupled_formalChart_at_d` (`A_hat ≅ A_hat_ram × A_hat_unram`)
to discharge the ramified formal-group multiplication law `N_ram` (`hN_low`, `hN_eq`, `hY_mul`, `hN_mod`)
of `ERH.VacuumDescent.CubicalFibreModel.PrincipalThetaModel.hasCanonicalAuxBasis_of_formalGroup`
(`AuxPrimeCanonicalBlocks.lean:3286–3305`) for every totally real number field `k` and every stage `s : ℕ`:

1. **§1 Teichmüller `(ZMod p)ˣ`-Averaging over `valRingCp p` (`exists_teichmuller_averaged_chart`):**
   - Proves `tendsto_natCast_pow_teichmullerZMod`: for every `u₀ : (ZMod p)ˣ`, `((u₀.val.val : ℕ) ^ (p ^ N) : ℂ_[p]) → (teichmullerZMod p u₀ : ℂ_[p])` in `ℂ_[p]` as `N → ∞`.
   - From ANY strict formal-group chart `Z : I → MvPowerSeries I ℂ_[p]` with `valRingCp p`-integral
     `ℕ`-multiplications, passes `n_N := u₀.val.val ^ (p ^ N)` to the `p`-adic limit to obtain
     `valRingCp p`-integral Teichmüller automorphisms `T_{u₀}`, and averages over `(ZMod p)ˣ`
     (whose order `p - 1` is a unit in `valRingCp p`) to produce a strict `valRingCp p`-integral
     coordinate change `Avg, Avg_inv` making `Y := (seriesToCp ∘ Avg).subst Z` and any commuting
     endomorphism `F_avg` **exactly `(ZMod p)ˣ`-equivariant** (hence vanishing on every monomial
     of degree `≢ 1 [MOD p - 1]`).
2. **§2 Ramified-Scale Conjugation (`exists_ramified_N_ram_of_teichmuller_equivariant`):**
   - For any `r_ram : ℂ_[P.d]` with `r_ram ^ (P.d - 1) = -AuxPrimeRamified.ramPi P s` (exact
     `AuxPrimeMarked` ramified radius `‖r_ram‖ = P.d ^ (-(1 / (2 * (P.d - 1))))`), conjugates
     `F_ram_avg` by `r_ram` to construct `N_ram` over `valRingCp P.d` satisfying `hN_low`, `hN_eq`,
     and `hY_mul` unconditionally, and reduces `hN_mod` (`C (auxPrimePiRam P.d) ∣ N_ram q + X (g⁻¹ q) ^ P.d`)
     solely to the mod-`auxPrimePiRam P.d` Frobenius congruence `C (auxPrimePiRam P.d) ∣ F_ram_avg q - X (g⁻¹ q) ^ P.d`!
-/

noncomputable section

open NumberField New MvPowerSeries Filter Topology Finset
open scoped Classical

namespace ERH.AuxPrimeRamifiedFormalGroup

private lemma rescale_smul_cp {I K : Type} [CommRing K] (v : I → K) (a : K) (F : MvPowerSeries I K) :
    (a • F).rescale v = a • F.rescale v := by
  ext d; simp only [MvPowerSeries.coeff_rescale, coeff_smul]; ring

private lemma rescale_X_const {I K : Type} [CommRing K] [DecidableEq I] (c : K) (q : I) :
    (MvPowerSeries.X q : MvPowerSeries I K).rescale (fun _ ↦ c) = c • MvPowerSeries.X q := by
  ext d
  simp only [MvPowerSeries.coeff_rescale, coeff_smul, MvPowerSeries.coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

private lemma prod_const_pow {I K : Type} [CommMonoid K] (a : I →₀ ℕ) (c : K) :
    a.prod (fun _ e ↦ c ^ e) = c ^ a.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl

/-! ## §1. `p`-adic Limit of `n^(p^N) → teichmullerZMod p u₀` & `(ZMod p)ˣ`-Averaging over `valRingCp p` -/

section TeichmullerAveraging

variable {p : ℕ} [hp : Fact p.Prime]

private lemma norm_natCast_le_one_cp (m : ℕ) : ‖(m : ℂ_[p])‖ ≤ 1 :=
  (m : valRingCp p).property

private lemma norm_pow_prime_sub_pow_prime_le {x y : ℂ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x ^ p - y ^ p‖ ≤ max (‖x - y‖ ^ (p - 1)) (p : ℝ)⁻¹ * ‖x - y‖ := by
  have hdiff : x = y + (x - y) := by ring
  have hsum : x ^ p - y ^ p = (x - y) ^ p +
      ∑ k ∈ Finset.Ioo 0 p, (p.choose k : ℂ_[p]) * y ^ k * (x - y) ^ (p - k) := by
    conv_lhs => rw [hdiff, add_pow]
    have h1 : Finset.range (p + 1) = insert p (Finset.range p) := Finset.range_add_one
    have h2 : p ∉ Finset.range p := by simp
    have h3 : Finset.range p = insert 0 (Finset.Ioo 0 p) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; have := hp.out.pos; omega
    have h4 : (0 : ℕ) ∉ Finset.Ioo 0 p := by simp
    rw [h1, Finset.sum_insert h2, h3, Finset.sum_insert h4]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, one_mul,
      Nat.choose_zero_right, Nat.sub_zero]
    have hring : ∑ k ∈ Finset.Ioo 0 p, y ^ k * (x - y) ^ (p - k) * (p.choose k : ℂ_[p]) =
        ∑ k ∈ Finset.Ioo 0 p, (p.choose k : ℂ_[p]) * y ^ k * (x - y) ^ (p - k) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hring]; ring
  rw [hsum]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_pow]
    have hpow : ‖x - y‖ ^ p = ‖x - y‖ ^ (p - 1) * ‖x - y‖ := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    rw [hpow]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk ↦ ?_
    obtain ⟨hk0, hkp⟩ := Finset.mem_Ioo.1 hk
    obtain ⟨m, hm⟩ := hp.out.dvd_choose_self hk0.ne' hkp
    have hch : ‖(p.choose k : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
      rw [hm, Nat.cast_mul, norm_mul, norm_p_eq_inv]
      exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one_cp m)
    have hyk : ‖y ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy
    have hpk1 : 1 ≤ p - k := by omega
    have hxy_pow : ‖(x - y) ^ (p - k)‖ ≤ ‖x - y‖ := by
      rw [norm_pow]
      have hxy1 : ‖x - y‖ ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rw [norm_neg]; exact hy))
      calc ‖x - y‖ ^ (p - k) ≤ ‖x - y‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hxy1 hpk1
        _ = ‖x - y‖ := pow_one _
    rw [norm_mul, norm_mul]
    calc ‖(p.choose k : ℂ_[p])‖ * ‖y ^ k‖ * ‖(x - y) ^ (p - k)‖
        ≤ (p : ℝ)⁻¹ * 1 * ‖x - y‖ := by
          gcongr
      _ = (p : ℝ)⁻¹ * ‖x - y‖ := by ring
      _ ≤ max (‖x - y‖ ^ (p - 1)) (p : ℝ)⁻¹ * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- For every `u₀ : (ZMod p)ˣ`, the natural-number powers `((u₀.val.val : ℕ) ^ (p ^ N) : ℂ_[p])`
converge to `(teichmullerZMod p u₀ : ℂ_[p])` as `N → ∞`. -/
theorem tendsto_natCast_pow_teichmullerZMod (u₀ : (ZMod p)ˣ) :
    Tendsto (fun N : ℕ ↦ ((u₀.val.val ^ (p ^ N) : ℕ) : ℂ_[p])) atTop
      (𝓝 (teichmullerZMod p u₀ : ℂ_[p])) := by
  let ω : ℂ_[p] := (teichmullerZMod p u₀ : ℂ_[p])
  let n : ℕ := u₀.val.val
  have hω_mem : ω ∈ valRingCp p := ERH.teichmullerLift_mem _ u₀
  have hω_le : ‖ω‖ ≤ 1 := hω_mem
  have hω_pow_p : ω ^ p = ω := by
    have h1 : teichmullerZMod p u₀ ^ (p - 1) = 1 := by
      have h := ERH.teichmullerLift_pow_card_sub_one
        (ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (valRingCp p))) u₀
      have hcard : Fintype.card (ZMod p) = p := ZMod.card p
      rwa [hcard] at h
    have h2 : ω ^ (p - 1) = 1 := by
      change (teichmullerZMod p u₀ : ℂ_[p]) ^ (p - 1) = 1
      rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
    calc ω ^ p = ω ^ (p - 1) * ω := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      _ = ω := by rw [h2, one_mul]
  -- Initial residue agreement: `‖(n : ℂ_[p]) - ω‖ < 1`.
  have hr_lt : ‖(n : ℂ_[p]) - ω‖ < 1 := by
    let zn : valRingCp p := (n : valRingCp p)
    let zω : valRingCp p := ⟨ω, hω_mem⟩
    have hres_eq : IsLocalRing.residue (valRingCp p) zn = IsLocalRing.residue (valRingCp p) zω := by
      have hzω_res : IsLocalRing.residue (valRingCp p) zω =
          (ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (valRingCp p))) (u₀ : ZMod p) :=
        ERH.teichmullerLift_residue _ u₀
      rw [hzω_res]
      have hcast : (ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (valRingCp p))) (u₀ : ZMod p) =
          (n : IsLocalRing.ResidueField (valRingCp p)) := by
        have hnv : (n : ZMod p) = (u₀ : ZMod p) := ZMod.natCast_zmod_val (u₀ : ZMod p)
        rw [← hnv, map_natCast]
      rw [hcast, map_natCast]
    have hsub_zero : IsLocalRing.residue (valRingCp p) (zn - zω) = 0 := by
      rw [map_sub, hres_eq, sub_self]
    have hnonunit : zn - zω ∈ IsLocalRing.maximalIdeal (valRingCp p) :=
      (IsLocalRing.residue_eq_zero_iff (zn - zω)).1 hsub_zero
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_integer_iff_norm_eq_one] at hnonunit
    exact lt_of_le_of_ne (zn - zω).property hnonunit
  let r : ℝ := ‖(n : ℂ_[p]) - ω‖
  let ρ : ℝ := max (r ^ (p - 1)) (p : ℝ)⁻¹
  have hρ_nn : 0 ≤ ρ := le_trans (by positivity) (le_max_right _ _)
  have hρ_lt : ρ < 1 := max_lt
    (pow_lt_one₀ (norm_nonneg _) hr_lt (Nat.sub_ne_zero_of_lt hp.out.one_lt))
    (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
  have hbound : ∀ N : ℕ, ‖((n ^ (p ^ N) : ℕ) : ℂ_[p]) - ω‖ ≤ ρ ^ N * r := by
    intro N
    induction N with
    | zero => simp [r]
    | succ N ih =>
      have hrew : ((n ^ (p ^ (N + 1)) : ℕ) : ℂ_[p]) - ω =
          (((n ^ (p ^ N) : ℕ) : ℂ_[p]) ^ p) - ω ^ p := by
        rw [hω_pow_p, pow_succ, pow_mul, Nat.cast_pow]
      rw [hrew]
      have h1 := norm_pow_prime_sub_pow_prime_le (p := p)
        (norm_natCast_le_one_cp (n ^ p ^ N)) hω_le
      have hle_r : ‖((n ^ (p ^ N) : ℕ) : ℂ_[p]) - ω‖ ≤ r :=
        ih.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hρ_nn hρ_lt.le))
      have hmax_le : max (‖((n ^ (p ^ N) : ℕ) : ℂ_[p]) - ω‖ ^ (p - 1)) (p : ℝ)⁻¹ ≤ ρ :=
        max_le_max_right _ (pow_le_pow_left₀ (norm_nonneg _) hle_r _)
      calc ‖((n ^ (p ^ N) : ℕ) : ℂ_[p]) ^ p - ω ^ p‖
          ≤ max (‖((n ^ (p ^ N) : ℕ) : ℂ_[p]) - ω‖ ^ (p - 1)) (p : ℝ)⁻¹ *
              ‖((n ^ (p ^ N) : ℕ) : ℂ_[p]) - ω‖ := h1
        _ ≤ ρ * (ρ ^ N * r) := mul_le_mul hmax_le ih (norm_nonneg _) hρ_nn
        _ = ρ ^ (N + 1) * r := by rw [pow_succ']; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ht0 : Tendsto (fun N : ℕ ↦ ρ ^ N * r) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const r
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 ht0 ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm]
  have h1 := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hρ_nn N) (norm_nonneg _))] at h1
  exact (hbound N).trans_lt h1

/-- **Teichmüller `(ZMod p)ˣ`-Averaging of any Strict Formal-Group Chart over `valRingCp p`:**
given ANY finite type `I`, ANY strict formal-group chart `Z : I → MvPowerSeries I ℂ_[p]`
(`linear part = X`) with `valRingCp p`-integral `ℕ`-multiplications, constructs a strict
`valRingCp p`-integral coordinate change `Avg, Avg_inv : I → MvPowerSeries I (valRingCp p)`
(`constantCoeff = 0`, linear part `= X`, mutual formal inverses) such that the averaged chart
`Y q := (seriesToCp (Avg q)).subst Z` satisfies:
1. **Exact `(ZMod p)ˣ`-equivariance:** `(Y q).rescale (fun _ ↦ teichmullerZMod p u₀) = teichmullerZMod p u₀ • Y q`;
2. **Exact `(ZMod p)ˣ`-equivariance of every scalar-commuting `valRingCp p`-integral endomorphism `F`**
   (`(Z q).rescale (fun _ ↦ λ) = (seriesToCp (F q)).subst Z`): the conjugated `valRingCp p`-integral
   endomorphism `F_avg q := ((Avg q).subst F).subst Avg_inv` satisfies
   `(seriesToCp (F_avg q)).rescale (fun _ ↦ teichmullerZMod p u₀) = teichmullerZMod p u₀ • seriesToCp (F_avg q)`,
   and therefore vanishes on every multi-index `d` with `¬ (d.degree ≡ 1 [MOD p - 1])`! -/
theorem exists_teichmuller_averaged_chart
    {I : Type} [Fintype I] [DecidableEq I]
    (Z : I → MvPowerSeries I ℂ_[p])
    (hZ1 : ∀ q (d : I →₀ ℕ), d.degree ≤ 1 → coeff d (Z q) = coeff d (MvPowerSeries.X q : MvPowerSeries I ℂ_[p]))
    (hNat : ∀ m : ℕ, ∃ E_m : I → MvPowerSeries I (valRingCp p),
      (∀ q, constantCoeff (E_m q) = 0) ∧
      ∀ q, (Z q).rescale (fun _ ↦ (m : ℂ_[p])) = (seriesToCp (E_m q)).subst Z) :
    ∃ (Avg Avg_inv : I → MvPowerSeries I (valRingCp p)),
      (∀ q, constantCoeff (Avg q) = 0) ∧
      (∀ q (d : I →₀ ℕ), d.degree ≤ 1 → coeff d (Avg q) = coeff d (MvPowerSeries.X q : MvPowerSeries I (valRingCp p))) ∧
      (∀ q, constantCoeff (Avg_inv q) = 0) ∧
      (∀ q, (Avg q).subst Avg_inv = MvPowerSeries.X q) ∧
      (∀ q, (Avg_inv q).subst Avg = MvPowerSeries.X q) ∧
      let Y : I → MvPowerSeries I ℂ_[p] := fun q ↦ (seriesToCp (Avg q)).subst Z
      (∀ q (d : I →₀ ℕ), d.degree ≤ 1 → coeff d (Y q) = coeff d (MvPowerSeries.X q : MvPowerSeries I ℂ_[p])) ∧
      (∀ (u₀ : (ZMod p)ˣ) q, (Y q).rescale (fun _ ↦ (teichmullerZMod p u₀ : ℂ_[p])) =
        (teichmullerZMod p u₀ : ℂ_[p]) • Y q) ∧
      (∀ (lam : ℂ_[p]) (F : I → MvPowerSeries I (valRingCp p)),
        (∀ q, constantCoeff (F q) = 0) →
        (∀ q, (Z q).rescale (fun _ ↦ lam) = (seriesToCp (F q)).subst Z) →
        let F_avg : I → MvPowerSeries I (valRingCp p) := fun q ↦ ((Avg q).subst F).subst Avg_inv
        (∀ q, constantCoeff (F_avg q) = 0) ∧
        (∀ q, (Y q).rescale (fun _ ↦ lam) = (seriesToCp (F_avg q)).subst Y) ∧
        (∀ (u₀ : (ZMod p)ˣ) q,
          (seriesToCp (F_avg q)).rescale (fun _ ↦ (teichmullerZMod p u₀ : ℂ_[p])) =
            (teichmullerZMod p u₀ : ℂ_[p]) • seriesToCp (F_avg q)) ∧
        (∀ q (d : I →₀ ℕ), ¬ (d.degree ≡ 1 [MOD p - 1]) → coeff d (F_avg q) = 0)) := by
  have hZ0 (q : I) : constantCoeff (Z q) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, hZ1 q 0 (by simp),
      MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.constantCoeff_X]
  obtain ⟨Z_inv, hZinv0, hZinv1, hZ_Zinv⟩ := ERH.CMCartierParameters.strictRightInverse Z hZ1
  obtain ⟨Z_left, hZleft0, -, hZinv_Zleft⟩ := ERH.CMCartierParameters.strictRightInverse Z_inv hZinv1
  have hZ_hs : HasSubst Z := hasSubst_of_constantCoeff_zero hZ0
  have hZinv_hs : HasSubst Z_inv := hasSubst_of_constantCoeff_zero hZinv0
  have hZleft_hs : HasSubst Z_left := hasSubst_of_constantCoeff_zero hZleft0
  have hZleft_eq (q : I) : Z_left q = Z q := by
    have h1 := congrArg (fun F ↦ F.subst Z_left) (hZ_Zinv q)
    rw [MvPowerSeries.subst_comp_subst_apply hZinv_hs hZleft_hs,
      show (fun i ↦ (Z_inv i).subst Z_left) = MvPowerSeries.X from funext hZinv_Zleft,
      MvPowerSeries.subst_self, id_eq, MvPowerSeries.subst_X hZleft_hs] at h1
    exact h1.symm
  have hZinv_Z (q : I) : (Z_inv q).subst Z = MvPowerSeries.X q := by
    simpa only [funext hZleft_eq] using hZinv_Zleft q
  have h_inv_subst (F : MvPowerSeries I ℂ_[p]) : (F.subst Z).subst Z_inv = F := by
    rw [MvPowerSeries.subst_comp_subst_apply hZ_hs hZinv_hs,
      show (fun i ↦ (Z i).subst Z_inv) = MvPowerSeries.X from funext hZ_Zinv,
      MvPowerSeries.subst_self, id_eq]
  -- Continuity of `c ↦ coeff d (((Z q).rescale (fun _ ↦ c)).subst Z_inv)` on `ℂ_[p]`.
  have h_cont (q : I) (d : I →₀ ℕ) :
      Continuous (fun c : ℂ_[p] ↦ coeff d (((Z q).rescale (fun _ ↦ c)).subst Z_inv)) := by
    have h_eq : (fun c : ℂ_[p] ↦ coeff d (((Z q).rescale (fun _ ↦ c)).subst Z_inv)) =
        fun c ↦ ∑ a ∈ (Finset.Iic d.degree).biUnion (fun n ↦ (Finset.univ : Finset I).finsuppAntidiag n),
          (c ^ a.degree) * coeff a (Z q) * coeff d (a.prod fun i e ↦ Z_inv i ^ e) := by
      funext c
      rw [MvPowerSeries.coeff_subst hZinv_hs]
      rw [finsum_eq_sum_of_support_subset _ (s := (Finset.Iic d.degree).biUnion
          (fun n ↦ (Finset.univ : Finset I).finsuppAntidiag n))]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [MvPowerSeries.coeff_rescale, prod_const_pow]
        ring
      · intro a ha
        simp only [Function.mem_support, ne_eq, smul_eq_mul, mul_eq_zero, not_or] at ha
        have hdeg : a.degree ≤ d.degree := by
          by_contra hgt
          push Not at hgt
          apply ha.2
          have hprod_van : ∀ (S : Finset I) (f : I → ℕ) (m : I →₀ ℕ),
              m.degree < ∑ i ∈ S, f i → coeff m (∏ i ∈ S, Z_inv i ^ f i) = 0 := by
            intro S
            induction S using Finset.induction_on with
            | empty => intro _ m hm; simp at hm
            | @insert x S hx ih =>
              intro f m hm
              rw [Finset.prod_insert hx, MvPowerSeries.coeff_mul]
              refine Finset.sum_eq_zero fun pq hpq ↦ ?_
              have hpq_eq : pq.1 + pq.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hpq
              have hsum_deg : pq.1.degree + pq.2.degree = m.degree := by rw [← hpq_eq, map_add]
              rw [Finset.sum_insert hx] at hm
              by_cases h1 : pq.1.degree < f x
              · have hpow_van : ∀ (r : ℕ) (u : I →₀ ℕ), u.degree < r → coeff u (Z_inv x ^ r) = 0 := by
                  intro r
                  induction r with
                  | zero => intro u hu; omega
                  | succ r ihr =>
                    intro u hu
                    rw [pow_succ, MvPowerSeries.coeff_mul]
                    refine Finset.sum_eq_zero fun ab hab ↦ ?_
                    have hab_eq : ab.1 + ab.2 = u := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
                    have hdeg_ab : ab.1.degree + ab.2.degree = u.degree := by rw [← hab_eq, map_add]
                    by_cases ha1 : ab.1.degree < r
                    · rw [ihr ab.1 ha1, zero_mul]
                    · have hb0 : ab.2.degree = 0 := by omega
                      rw [(Finsupp.degree_eq_zero_iff ab.2).1 hb0, MvPowerSeries.coeff_zero_eq_constantCoeff,
                        hZinv0 x, mul_zero]
                rw [hpow_van (f x) pq.1 h1, zero_mul]
              · rw [ih f pq.2 (by omega), mul_zero]
          exact hprod_van a.support a d hgt
        exact Finset.mem_biUnion.2 ⟨a.degree, Finset.mem_Iic.2 hdeg,
          Finset.mem_finsuppAntidiag.2
            ⟨(Finset.sum_subset (Finset.subset_univ a.support)
                (fun _ _ h ↦ Finsupp.notMem_support_iff.1 h)).symm, Finset.subset_univ _⟩⟩
    rw [h_eq]
    fun_prop
  -- Integrality of each Teichmüller automorphism `T u₀`.
  have hT_int (u₀ : (ZMod p)ˣ) (q : I) (d : I →₀ ℕ) :
      ‖coeff d (((Z q).rescale (fun _ ↦ (teichmullerZMod p u₀ : ℂ_[p]))).subst Z_inv)‖ ≤ 1 := by
    have h_tend := ((h_cont q d).norm.continuousAt.tendsto).comp (tendsto_natCast_pow_teichmullerZMod u₀)
    refine le_of_tendsto h_tend (Eventually.of_forall fun N ↦ ?_)
    obtain ⟨E_m, -, hE_m⟩ := hNat (u₀.val.val ^ (p ^ N))
    change ‖coeff d (((Z q).rescale (fun _ ↦ ((u₀.val.val ^ (p ^ N) : ℕ) : ℂ_[p]))).subst Z_inv)‖ ≤ 1
    rw [hE_m q, h_inv_subst (seriesToCp (E_m q)), coeff_map]
    exact (coeff d (E_m q)).property
  let T : (ZMod p)ˣ → I → MvPowerSeries I (valRingCp p) :=
    fun u₀ q d ↦ ⟨coeff d (((Z q).rescale (fun _ ↦ (teichmullerZMod p u₀ : ℂ_[p]))).subst Z_inv),
      hT_int u₀ q d⟩
  have hT_eq (u₀ : (ZMod p)ˣ) (q : I) :
      seriesToCp (T u₀ q) = ((Z q).rescale (fun _ ↦ (teichmullerZMod p u₀ : ℂ_[p]))).subst Z_inv := by
    ext d; rfl
  -- `(p - 1)` is a unit in `valRingCp p` (`(p - 1).Coprime p`).
  have hpm1_norm : ‖((p - 1 : ℕ) : ℂ_[p])‖ = 1 := by
    have hcop : p.Coprime (p - 1) :=
      hp.out.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.out.one_lt) (Nat.sub_lt hp.out.pos one_pos))
    exact hcop.norm_natCast_eq_one ℂ_[p]
  let inv_pm1 : valRingCp p := ⟨((p - 1 : ℕ) : ℂ_[p])⁻¹, by
    change ‖((p - 1 : ℕ) : ℂ_[p])⁻¹‖ ≤ 1
    rw [norm_inv, hpm1_norm, inv_one]⟩
  have hω_inv_mem (u₀ : (ZMod p)ˣ) : ((teichmullerZMod p u₀⁻¹ : ℂ_[p])) ∈ valRingCp p :=
    ERH.teichmullerLift_mem _ u₀⁻¹
  let ωInv (u₀ : (ZMod p)ˣ) : valRingCp p := ⟨(teichmullerZMod p u₀⁻¹ : ℂ_[p]), hω_inv_mem u₀⟩
  let Avg : I → MvPowerSeries I (valRingCp p) :=
    fun q ↦ inv_pm1 • ∑ u₀ : (ZMod p)ˣ, ωInv u₀ • T u₀ q
  have hcard_units : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have hAvg_cp (q : I) : seriesToCp (Avg q) =
      (((p - 1 : ℕ) : ℂ_[p])⁻¹) •
        ∑ u₀ : (ZMod p)ˣ, (teichmullerZMod p u₀⁻¹ : ℂ_[p]) •
          ((Z q).rescale (fun _ ↦ (teichmullerZMod p u₀ : ℂ_[p]))).subst Z_inv := by
    ext d
    simp only [Avg, seriesToCp, coeff_map, coeff_smul, map_sum, map_mul]
    rfl
  -- Linear part of `Avg q` equals `X q` (and `constantCoeff (Avg q) = 0`)!
  have hT_lin (u₀ : (ZMod p)ˣ) (q : I) (d : I →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (((Z q).rescale (fun _ ↦ (teichmullerZMod p u₀ : ℂ_[p]))).subst Z_inv) =
        (teichmullerZMod p u₀ : ℂ_[p]) * coeff d (MvPowerSeries.X q : MvPowerSeries I ℂ_[p]) := by
    let ω : ℂ_[p] := (teichmullerZMod p u₀ : ℂ_[p])
    change coeff d (((Z q).rescale (fun _ ↦ ω)).subst Z_inv) = ω * _
    rw [MvPowerSeries.coeff_subst hZinv_hs]
    by_cases hd0 : d = 0
    · subst hd0
      rw [finsum_eq_single _ 0]
      · simp [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_zero_eq_constantCoeff, hZ0 q]
      · intro a ha
        obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by by_contra! hall; apply ha; ext x; exact hall x
        have hp0 : constantCoeff (a.prod fun i e ↦ Z_inv i ^ e) = 0 := by
          rw [Finsupp.prod, map_prod]
          exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) (by rw [map_pow, hZinv0 i, zero_pow hi])
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff, hp0, smul_zero]
    · have hdeg1 : d.degree = 1 := by
        have hpos : 0 < d.degree := Nat.pos_of_ne_zero fun h ↦ hd0 ((Finsupp.degree_eq_zero_iff d).1 h)
        omega
      obtain ⟨τ, rfl⟩ : ∃ τ : I, d = Finsupp.single τ 1 := by
        obtain ⟨τ, hτ⟩ : ∃ τ, d τ ≠ 0 := by by_contra! hall; apply hd0; ext i; exact hall i
        refine ⟨τ, ?_⟩
        ext i
        by_cases hi : i = τ
        · subst hi
          have hle : d i ≤ d.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.2 hτ)
          simp only [Finsupp.single_eq_same]; omega
        · by_contra hne
          have h2 : d i + d τ ≤ d.degree := by
            have hsub : ({i, τ} : Finset I) ⊆ d.support := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finsupp.mem_support_iff.2 (by simpa [Finsupp.single_eq_of_ne hi] using hne)
              · exact Finsupp.mem_support_iff.2 hτ
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ d x) hsub (fun _ _ _ ↦ Nat.zero_le _)
            rwa [Finset.sum_pair hi] at hle
          have hi_pos : 0 < d i := Nat.pos_of_ne_zero (by simpa [Finsupp.single_eq_of_ne hi] using hne)
          omega
      rw [finsum_eq_single _ (Finsupp.single q 1)]
      · rw [MvPowerSeries.coeff_rescale, hZ1 q (Finsupp.single q 1) (by simp [Finsupp.degree_single]),
          MvPowerSeries.coeff_X, ite_eq_left rfl, mul_one]
        have hp1 : (Finsupp.single q 1).prod (fun (_ : I) m ↦ ω ^ m) = ω := by simp
        have hp2 : (Finsupp.single q 1).prod (fun i e ↦ Z_inv i ^ e) = Z_inv q := by simp
        rw [hp1, hp2, smul_eq_mul, hZinv1 q (Finsupp.single τ 1) (by simp [Finsupp.degree_single])]
      · intro a ha
        by_cases ha0 : a = 0
        · subst ha0; simp [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_zero_eq_constantCoeff, hZ0 q]
        · by_cases ha1 : a.degree = 1
          · obtain ⟨σ, rfl⟩ : ∃ σ : I, a = Finsupp.single σ 1 := by
              obtain ⟨σ, hσ⟩ : ∃ σ, a σ ≠ 0 := by by_contra! hall; apply ha0; ext i; exact hall i
              refine ⟨σ, ?_⟩
              ext i
              by_cases hi : i = σ
              · subst hi
                have hle : a i ≤ a.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.2 hσ)
                simp only [Finsupp.single_eq_same]; omega
              · by_contra hne
                have h2 : a i + a σ ≤ a.degree := by
                  have hsub : ({i, σ} : Finset I) ⊆ a.support := by
                    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · exact Finsupp.mem_support_iff.2 (by simpa [Finsupp.single_eq_of_ne hi] using hne)
                    · exact Finsupp.mem_support_iff.2 hσ
                  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ a x) hsub (fun _ _ _ ↦ Nat.zero_le _)
                  rwa [Finset.sum_pair hi] at hle
                have hi_pos : 0 < a i := Nat.pos_of_ne_zero (by simpa [Finsupp.single_eq_of_ne hi] using hne)
                omega
            have hσq : σ ≠ q := fun h ↦ ha (h ▸ rfl)
            rw [MvPowerSeries.coeff_rescale, hZ1 q (Finsupp.single σ 1) (by simp [Finsupp.degree_single]),
              MvPowerSeries.coeff_X,
              ite_eq_right (by intro h; apply hσq; have := congrArg (fun f ↦ f σ) h; simp [Finsupp.single_eq_of_ne hσq] at this),
              mul_zero, zero_smul]
          · have ha2 : 2 ≤ a.degree := by
              have hpos : 0 < a.degree := Nat.pos_of_ne_zero fun h ↦ ha0 ((Finsupp.degree_eq_zero_iff a).1 h)
              omega
            have hprod_van : ∀ (S : Finset I) (f : I → ℕ) (m : I →₀ ℕ),
                m.degree < ∑ i ∈ S, f i → coeff m (∏ i ∈ S, Z_inv i ^ f i) = 0 := by
              intro S
              induction S using Finset.induction_on with
              | empty => intro _ m hm; simp at hm
              | @insert x S hx ih =>
                intro f m hm
                rw [Finset.prod_insert hx, MvPowerSeries.coeff_mul]
                refine Finset.sum_eq_zero fun pq hpq ↦ ?_
                have hpq_eq : pq.1 + pq.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hpq
                have hsum_deg : pq.1.degree + pq.2.degree = m.degree := by rw [← hpq_eq, map_add]
                rw [Finset.sum_insert hx] at hm
                by_cases h1 : pq.1.degree < f x
                · have hpow_van : ∀ (r : ℕ) (u : I →₀ ℕ), u.degree < r → coeff u (Z_inv x ^ r) = 0 := by
                    intro r
                    induction r with
                    | zero => intro u hu; omega
                    | succ r ihr =>
                      intro u hu
                      rw [pow_succ, MvPowerSeries.coeff_mul]
                      refine Finset.sum_eq_zero fun ab hab ↦ ?_
                      have hab_eq : ab.1 + ab.2 = u := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
                      have hdeg_ab : ab.1.degree + ab.2.degree = u.degree := by rw [← hab_eq, map_add]
                      by_cases ha1' : ab.1.degree < r
                      · rw [ihr ab.1 ha1', zero_mul]
                      · have hb0 : ab.2.degree = 0 := by omega
                        rw [(Finsupp.degree_eq_zero_iff ab.2).1 hb0, MvPowerSeries.coeff_zero_eq_constantCoeff,
                          hZinv0 x, mul_zero]
                  rw [hpow_van (f x) pq.1 h1, zero_mul]
                · rw [ih f pq.2 (by omega), mul_zero]
            have hzero := hprod_van a.support a (Finsupp.single τ 1)
              (by rw [Finsupp.degree_single]; exact Nat.lt_of_lt_of_le (by decide : 1 < 2) ha2)
            rw [Finsupp.prod, hzero, smul_zero]
  have hAvg1 (q : I) (d : I →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (Avg q) = coeff d (MvPowerSeries.X q : MvPowerSeries I (valRingCp p)) := by
    apply Subtype.ext
    have hX_coe : ((coeff d (MvPowerSeries.X q : MvPowerSeries I (valRingCp p)) : valRingCp p) : ℂ_[p]) =
        coeff d (MvPowerSeries.X q : MvPowerSeries I ℂ_[p]) := by
      simp only [MvPowerSeries.coeff_X]; split_ifs <;> simp
    rw [hX_coe]
    change coeff d (seriesToCp (Avg q)) = _
    rw [hAvg_cp q, coeff_smul, map_sum]
    have hterm (u₀ : (ZMod p)ˣ) :
        coeff d ((teichmullerZMod p u₀⁻¹ : ℂ_[p]) •
          ((Z q).rescale (fun _ ↦ (teichmullerZMod p u₀ : ℂ_[p]))).subst Z_inv) =
        coeff d (MvPowerSeries.X q : MvPowerSeries I ℂ_[p]) := by
      rw [coeff_smul, hT_lin u₀ q d hd, ← mul_assoc]
      have hmul1 : (teichmullerZMod p u₀⁻¹ : ℂ_[p]) * (teichmullerZMod p u₀ : ℂ_[p]) = 1 := by
        rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
      rw [hmul1, one_mul]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, hcard_units, nsmul_eq_mul, ← mul_assoc]
    have hne0 : ((p - 1 : ℕ) : ℂ_[p]) ≠ 0 := by
      intro h0
      have h1 := hpm1_norm
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    rw [inv_mul_cancel₀ hne0, one_mul]
  have hAvg0 (q : I) : constantCoeff (Avg q) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, hAvg1 q 0 (by simp),
      MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.constantCoeff_X]
  obtain ⟨Avg_inv, hAvginv0, hAvginv1, hAvg_Avginv⟩ := ERH.CMCartierParameters.strictRightInverse Avg hAvg1
  obtain ⟨Avg_left, hAvgleft0, -, hAvginv_Avgleft⟩ := ERH.CMCartierParameters.strictRightInverse Avg_inv hAvginv1
  have hAvg_hs : HasSubst Avg := hasSubst_of_constantCoeff_zero hAvg0
  have hAvginv_hs : HasSubst Avg_inv := hasSubst_of_constantCoeff_zero hAvginv0
  have hAvgleft_hs : HasSubst Avg_left := hasSubst_of_constantCoeff_zero hAvgleft0
  have hAvgleft_eq (q : I) : Avg_left q = Avg q := by
    have h1 := congrArg (fun F ↦ F.subst Avg_left) (hAvg_Avginv q)
    rw [MvPowerSeries.subst_comp_subst_apply hAvginv_hs hAvgleft_hs,
      show (fun i ↦ (Avg_inv i).subst Avg_left) = MvPowerSeries.X from funext hAvginv_Avgleft,
      MvPowerSeries.subst_self, id_eq, MvPowerSeries.subst_X hAvgleft_hs] at h1
    exact h1.symm
  have hAvginv_Avg (q : I) : (Avg_inv q).subst Avg = MvPowerSeries.X q := by
    simpa only [funext hAvgleft_eq] using hAvginv_Avgleft q
  let Y : I → MvPowerSeries I ℂ_[p] := fun q ↦ (seriesToCp (Avg q)).subst Z
  have hY_eq (q : I) : Y q =
      (((p - 1 : ℕ) : ℂ_[p])⁻¹) •
        ∑ u₀ : (ZMod p)ˣ, (teichmullerZMod p u₀⁻¹ : ℂ_[p]) •
          (Z q).rescale (fun _ ↦ (teichmullerZMod p u₀ : ℂ_[p])) := by
    dsimp only [Y]
    rw [hAvg_cp q, MvPowerSeries.subst_smul hZ_hs]
    congr 1
    rw [show (∑ u₀ : (ZMod p)ˣ, (teichmullerZMod p u₀⁻¹ : ℂ_[p]) •
        ((Z q).rescale (fun _ ↦ (teichmullerZMod p u₀ : ℂ_[p]))).subst Z_inv).subst Z =
        ∑ u₀ : (ZMod p)ˣ, ((teichmullerZMod p u₀⁻¹ : ℂ_[p]) •
          ((Z q).rescale (fun _ ↦ (teichmullerZMod p u₀ : ℂ_[p]))).subst Z_inv).subst Z from by
      simpa only [MvPowerSeries.substAlgHom_apply] using
        map_sum (MvPowerSeries.substAlgHom hZ_hs)
          (fun u₀ : (ZMod p)ˣ ↦ (teichmullerZMod p u₀⁻¹ : ℂ_[p]) •
            ((Z q).rescale (fun _ ↦ (teichmullerZMod p u₀ : ℂ_[p]))).subst Z_inv) Finset.univ]
    refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
    rw [MvPowerSeries.subst_smul hZ_hs, MvPowerSeries.subst_comp_subst_apply hZinv_hs hZ_hs,
      show (fun i ↦ (Z_inv i).subst Z) = MvPowerSeries.X from funext hZinv_Z,
      MvPowerSeries.subst_self, id_eq]
  have hY1 (q : I) (d : I →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (Y q) = coeff d (MvPowerSeries.X q : MvPowerSeries I ℂ_[p]) := by
    rw [hY_eq q, coeff_smul, map_sum]
    have hterm (u₀ : (ZMod p)ˣ) :
        coeff d ((teichmullerZMod p u₀⁻¹ : ℂ_[p]) •
          (Z q).rescale (fun _ ↦ (teichmullerZMod p u₀ : ℂ_[p]))) =
        coeff d (MvPowerSeries.X q : MvPowerSeries I ℂ_[p]) := by
      rw [coeff_smul, MvPowerSeries.coeff_rescale, hZ1 q d hd]
      by_cases hdq : d = Finsupp.single q 1
      · subst hdq
        rw [MvPowerSeries.coeff_X, ite_eq_left rfl, mul_one]
        have hp1 : (Finsupp.single q 1).prod (fun (_ : I) m ↦ (teichmullerZMod p u₀ : ℂ_[p]) ^ m) =
            (teichmullerZMod p u₀ : ℂ_[p]) := by simp
        rw [hp1, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
      · rw [MvPowerSeries.coeff_X, ite_eq_right hdq, mul_zero, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, hcard_units, nsmul_eq_mul, ← mul_assoc]
    have hne0 : ((p - 1 : ℕ) : ℂ_[p]) ≠ 0 := by
      intro h0; have h1 := hpm1_norm; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    rw [inv_mul_cancel₀ hne0, one_mul]
  have hY0 (q : I) : constantCoeff (Y q) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, hY1 q 0 (by simp),
      MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.constantCoeff_X]
  have hY_hs : HasSubst Y := hasSubst_of_constantCoeff_zero hY0
  have hY_eqv (u₀ : (ZMod p)ˣ) (q : I) :
      (Y q).rescale (fun _ ↦ (teichmullerZMod p u₀ : ℂ_[p])) =
        (teichmullerZMod p u₀ : ℂ_[p]) • Y q := by
    rw [hY_eq q, rescale_smul_cp, map_sum, smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight u₀) _ _ fun v₀ ↦ ?_
    change ((teichmullerZMod p v₀⁻¹ : ℂ_[p]) •
        (Z q).rescale (fun _ ↦ (teichmullerZMod p v₀ : ℂ_[p]))).rescale (fun _ ↦ (teichmullerZMod p u₀ : ℂ_[p])) =
      (teichmullerZMod p u₀ : ℂ_[p]) • ((teichmullerZMod p (v₀ * u₀)⁻¹ : ℂ_[p]) •
        (Z q).rescale (fun _ ↦ (teichmullerZMod p (v₀ * u₀) : ℂ_[p])))
    rw [rescale_smul_cp, MvPowerSeries.rescale_rescale, smul_smul]
    have harg : (fun _ : I ↦ (teichmullerZMod p v₀ : ℂ_[p])) * (fun _ : I ↦ (teichmullerZMod p u₀ : ℂ_[p])) =
        fun _ : I ↦ (teichmullerZMod p (v₀ * u₀) : ℂ_[p]) := by
      ext _; simp [map_mul]
    have hcoef : (teichmullerZMod p v₀⁻¹ : ℂ_[p]) =
        (teichmullerZMod p u₀ : ℂ_[p]) * (teichmullerZMod p (v₀ * u₀)⁻¹ : ℂ_[p]) := by
      rw [← Units.val_mul, ← map_mul, mul_inv_rev, mul_inv_cancel_left]
    rw [harg, hcoef]
  have hAvginv_Y (q : I) : (seriesToCp (Avg_inv q)).subst Y = Z q := by
    have hAvgcp_hs : HasSubst (fun i ↦ seriesToCp (Avg i)) :=
      hasSubst_of_constantCoeff_zero fun i ↦ by rw [seriesToCp, constantCoeff_map, hAvg0 i, map_zero]
    change (seriesToCp (Avg_inv q)).subst (fun i ↦ (seriesToCp (Avg i)).subst Z) = Z q
    rw [← MvPowerSeries.subst_comp_subst_apply hAvgcp_hs hZ_hs]
    have hmap : (seriesToCp (Avg_inv q)).subst (fun i ↦ seriesToCp (Avg i)) =
        seriesToCp ((Avg_inv q).subst Avg) := (MvPowerSeries.map_subst hAvg_hs (Avg_inv q)).symm
    rw [hmap, hAvginv_Avg q, seriesToCp, MvPowerSeries.map_X, MvPowerSeries.subst_X hZ_hs]
  obtain ⟨Y_inv, hYinv0, -, hY_Yinv⟩ := ERH.CMCartierParameters.strictRightInverse Y hY1
  have hYinv_hs : HasSubst Y_inv := hasSubst_of_constantCoeff_zero hYinv0
  refine ⟨Avg, Avg_inv, hAvg0, hAvg1, hAvginv0, hAvg_Avginv, hAvginv_Avg, hY1, hY_eqv, ?_⟩
  intro lam F hF0 hF_subst
  have hF_hs : HasSubst F := hasSubst_of_constantCoeff_zero hF0
  let F_avg : I → MvPowerSeries I (valRingCp p) := fun q ↦ ((Avg q).subst F).subst Avg_inv
  have hFavg0 (q : I) : constantCoeff (F_avg q) = 0 := by
    dsimp only [F_avg]
    have hAF0 (i : I) : constantCoeff ((Avg i).subst F) = 0 := by
      rw [MvPowerSeries.constantCoeff_subst hF_hs, finsum_eq_single _ 0]
      · simp [MvPowerSeries.coeff_zero_eq_constantCoeff, hAvg0 i]
      · intro a ha
        obtain ⟨τ, hτ⟩ : ∃ τ, a τ ≠ 0 := by by_contra! hall; apply ha; ext r; exact hall r
        simp only [smul_eq_mul, mul_eq_zero, Finsupp.prod, map_prod, map_pow]
        exact Or.inr (Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hτ) (by rw [hF0 τ, zero_pow hτ]))
    rw [MvPowerSeries.constantCoeff_subst hAvginv_hs, finsum_eq_single _ 0]
    · simp [MvPowerSeries.coeff_zero_eq_constantCoeff, hAF0 q]
    · intro a ha
      obtain ⟨τ, hτ⟩ : ∃ τ, a τ ≠ 0 := by by_contra! hall; apply ha; ext r; exact hall r
      simp only [smul_eq_mul, mul_eq_zero, Finsupp.prod, map_prod, map_pow]
      exact Or.inr (Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hτ) (by rw [hAvginv0 τ, zero_pow hτ]))
  have hFavg_subst (q : I) : (Y q).rescale (fun _ ↦ lam) = (seriesToCp (F_avg q)).subst Y := by
    have hAvginvcp_hs : HasSubst (fun i ↦ seriesToCp (Avg_inv i)) :=
      hasSubst_of_constantCoeff_zero fun i ↦ by rw [seriesToCp, constantCoeff_map, hAvginv0 i, map_zero]
    have hFcp_hs : HasSubst (fun i ↦ seriesToCp (F i)) :=
      hasSubst_of_constantCoeff_zero fun i ↦ by rw [seriesToCp, constantCoeff_map, hF0 i, map_zero]
    have hmap1 : seriesToCp (F_avg q) =
        ((seriesToCp (Avg q)).subst (fun i ↦ seriesToCp (F i))).subst (fun i ↦ seriesToCp (Avg_inv i)) := by
      dsimp only [F_avg, seriesToCp]
      rw [MvPowerSeries.map_subst hAvginv_hs, MvPowerSeries.map_subst hF_hs]
    rw [hmap1, MvPowerSeries.subst_comp_subst_apply hAvginvcp_hs hY_hs,
      show (fun i ↦ (seriesToCp (Avg_inv i)).subst Y) = Z from funext hAvginv_Y,
      MvPowerSeries.subst_comp_subst_apply hFcp_hs hZ_hs,
      show (fun i ↦ (seriesToCp (F i)).subst Z) = (fun i ↦ (Z i).rescale (fun _ ↦ lam)) from
        funext fun i ↦ (hF_subst i).symm]
    change ((seriesToCp (Avg q)).subst Z).rescale (fun _ ↦ lam) = _
    rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_comp_subst_apply hZ_hs (HasSubst.smul_X _)]
    congr 1; funext i; exact (MvPowerSeries.rescale_eq_subst _ _).symm
  have hFavg_eqv (u₀ : (ZMod p)ˣ) (q : I) :
      (seriesToCp (F_avg q)).rescale (fun _ ↦ (teichmullerZMod p u₀ : ℂ_[p])) =
        (teichmullerZMod p u₀ : ℂ_[p]) • seriesToCp (F_avg q) := by
    let ω : ℂ_[p] := (teichmullerZMod p u₀ : ℂ_[p])
    have h_on_Y : ((seriesToCp (F_avg q)).rescale (fun _ ↦ ω)).subst Y = (ω • seriesToCp (F_avg q)).subst Y := by
      have hL : ((seriesToCp (F_avg q)).rescale (fun _ ↦ ω)).subst Y =
          (seriesToCp (F_avg q)).subst (fun i ↦ (Y i).rescale (fun _ ↦ ω)) := by
        rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_comp_subst_apply (HasSubst.smul_X _) hY_hs]
        congr 1; funext i
        change (ω • MvPowerSeries.X i).subst Y = _
        rw [MvPowerSeries.subst_smul hY_hs, MvPowerSeries.subst_X hY_hs, hY_eqv u₀ i]
      rw [hL]
      have hsub : (seriesToCp (F_avg q)).subst (fun i ↦ (Y i).rescale (fun _ ↦ ω)) =
          ((seriesToCp (F_avg q)).subst Y).rescale (fun _ ↦ ω) := by
        rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_comp_subst_apply hY_hs (HasSubst.smul_X _)]
        congr 1; funext i; exact MvPowerSeries.rescale_eq_subst _ _
      rw [hsub, ← hFavg_subst q, MvPowerSeries.rescale_rescale, mul_comm,
        ← MvPowerSeries.rescale_rescale, hY_eqv u₀ q, rescale_smul_cp, hFavg_subst q,
        MvPowerSeries.subst_smul hY_hs]
    have h1 := congrArg (fun G ↦ G.subst Y_inv) h_on_Y
    rw [MvPowerSeries.subst_comp_subst_apply hY_hs hYinv_hs,
      MvPowerSeries.subst_comp_subst_apply hY_hs hYinv_hs,
      show (fun i ↦ (Y i).subst Y_inv) = MvPowerSeries.X from funext hY_Yinv,
      MvPowerSeries.subst_self, id_eq, id_eq] at h1
    exact h1
  have hFavg_deg (q : I) (d : I →₀ ℕ) (hnd : ¬ (d.degree ≡ 1 [MOD p - 1])) :
      coeff d (F_avg q) = 0 := by
    apply Subtype.ext
    change coeff d (seriesToCp (F_avg q)) = 0
    -- `(ZMod p)ˣ` is cyclic of order `p - 1`: pick a generator `u₀`!
    obtain ⟨u₀, hu₀⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord_u : orderOf u₀ = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hu₀, Nat.card_eq_fintype_card, hcard_units]
    have hord_ω : orderOf (teichmullerZMod p u₀) = p - 1 := by
      rw [orderOf_injective (teichmullerZMod p) (ERH.teichmullerZMod_injective p) u₀, hord_u]
    have heq := congrArg (coeff d) (hFavg_eqv u₀ q)
    rw [MvPowerSeries.coeff_rescale, coeff_smul, prod_const_pow] at heq
    have hne_pow : (teichmullerZMod p u₀ : ℂ_[p]) ^ d.degree ≠ (teichmullerZMod p u₀ : ℂ_[p]) := by
      intro hpeq
      have hu_eq : teichmullerZMod p u₀ ^ d.degree = teichmullerZMod p u₀ ^ 1 := by
        apply Units.ext
        simpa only [Units.val_pow_eq_pow_val, pow_one] using hpeq
      rw [pow_eq_pow_iff_modEq, hord_ω] at hu_eq
      exact hnd hu_eq
    have hsub : ((teichmullerZMod p u₀ : ℂ_[p]) ^ d.degree - (teichmullerZMod p u₀ : ℂ_[p])) *
        coeff d (seriesToCp (F_avg q)) = 0 := by linear_combination heq
    exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne_pow)
  exact ⟨hFavg0, hFavg_subst, hFavg_eqv, hFavg_deg⟩

end TeichmullerAveraging

/-! ## §2. Ramified-Scale Conjugation Constructing `N_ram` (`hN_low`, `hN_eq`, `hY_mul`, `hN_mod`) -/

section RamifiedMultiplicationLaw

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Ramified-Scale Conjugation Constructing `N_ram` (`AuxPrimeCanonicalBlocks.lean:3286–3305`):**
given ANY `(ZMod P.d)ˣ`-equivariant `valRingCp P.d`-integral `[P.rEInt s]`-multiplication law
`F_ram_avg` on `RamRow := AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true` (supplied by
`exists_teichmuller_averaged_chart` on `exists_blockDecoupled_formalChart_at_d`!) with linear part
`ramPi • X q` and mod-`auxPrimePiRam P.d` Frobenius congruence
`C (auxPrimePiRam P.d) ∣ F_ram_avg q - X (g⁻¹ q) ^ P.d`,
and any `r_ram : ℂ_[P.d]` with `r_ram ^ (P.d - 1) = -AuxPrimeRamified.ramPi P s`
(exact `AuxPrimeMarked` ramified radius `‖r_ram‖ = P.d ^ (-(1 / (2 * (P.d - 1))))`),
constructs `N_ram` over `valRingCp P.d` satisfying ALL FOUR conditions of
`PrincipalThetaModel.hasCanonicalAuxBasis_of_formalGroup`:
1. `hN_low`: `∀ q d, d.degree < 2 → coeff d (N_ram q) = 0`,
2. `hN_mod`: `∀ q, C (auxPrimePiRam P.d) ∣ N_ram q + X (ramBlockPermG.symm q) ^ P.d`,
3. `hN_eq`: `∀ u₀ q, rescale (teichmullerZMod P.d u₀) (seriesToCp (N_ram q)) = teichmullerZMod P.d u₀ • seriesToCp (N_ram q)`,
4. `hY_mul`: `rescale ramPi (Y_scaled q) = ramPi • (Y_scaled q + (seriesToCp (N_ram q)).subst Y_scaled)`
   for `Y_scaled q := r_ram⁻¹ • (Y_ram q).rescale (fun _ ↦ r_ram)`! -/
theorem exists_ramified_N_ram_of_teichmuller_equivariant
    (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (Y_ram : ERH.AuxPrimeMarked.Row (ERH.AuxPrimeMarked.ramBlock P s) true →
      MvPowerSeries (ERH.AuxPrimeMarked.Row (ERH.AuxPrimeMarked.ramBlock P s) true) ℂ_[P.d])
    (hY0 : ∀ q, constantCoeff (Y_ram q) = 0)
    (F_ram_avg : ERH.AuxPrimeMarked.Row (ERH.AuxPrimeMarked.ramBlock P s) true →
      MvPowerSeries (ERH.AuxPrimeMarked.Row (ERH.AuxPrimeMarked.ramBlock P s) true) (valRingCp P.d))
    (hF_lin : ∀ q (d : ERH.AuxPrimeMarked.Row (ERH.AuxPrimeMarked.ramBlock P s) true →₀ ℕ),
      d.degree ≤ 1 → coeff d (seriesToCp (F_ram_avg q)) =
        ERH.AuxPrimeRamified.ramPi P s * coeff d (MvPowerSeries.X q))
    (hF_eq : ∀ (u₀ : (ZMod P.d)ˣ) q,
      (seriesToCp (F_ram_avg q)).rescale (fun _ ↦ (teichmullerZMod P.d u₀ : ℂ_[P.d])) =
        (teichmullerZMod P.d u₀ : ℂ_[P.d]) • seriesToCp (F_ram_avg q))
    (hF_deg : ∀ q (d : ERH.AuxPrimeMarked.Row (ERH.AuxPrimeMarked.ramBlock P s) true →₀ ℕ),
      ¬ (d.degree ≡ 1 [MOD P.d - 1]) → coeff d (F_ram_avg q) = 0)
    (hF_mul : ∀ q, (Y_ram q).rescale (fun _ ↦ ERH.AuxPrimeRamified.ramPi P s) =
      (seriesToCp (F_ram_avg q)).subst Y_ram)
    (hF_frob : ∀ q, MvPowerSeries.C (auxPrimePiRam P.d) ∣
      F_ram_avg q - MvPowerSeries.X ((ERH.AuxPrimeMarked.ramBlockPermG P s).symm q) ^ P.d)
    (r_ram : ℂ_[P.d]) (hr_pow : r_ram ^ (P.d - 1) = -ERH.AuxPrimeRamified.ramPi P s) :
    let Row := ERH.AuxPrimeMarked.Row (ERH.AuxPrimeMarked.ramBlock P s) true
    let Y_sc : Row → MvPowerSeries Row ℂ_[P.d] := fun q ↦ r_ram⁻¹ • (Y_ram q).rescale (fun _ ↦ r_ram)
    ∃ N_ram : Row → MvPowerSeries Row (valRingCp P.d),
      (∀ q (d : Row →₀ ℕ), d.degree < 2 → coeff d (N_ram q) = 0) ∧
      (∀ q, MvPowerSeries.C (auxPrimePiRam P.d) ∣
        N_ram q + MvPowerSeries.X ((ERH.AuxPrimeMarked.ramBlockPermG P s).symm q) ^ P.d) ∧
      (∀ (u₀ : (ZMod P.d)ˣ) q,
        (seriesToCp (N_ram q)).rescale (fun _ ↦ (teichmullerZMod P.d u₀ : ℂ_[P.d])) =
          (teichmullerZMod P.d u₀ : ℂ_[P.d]) • seriesToCp (N_ram q)) ∧
      (∀ q, (Y_sc q).rescale (fun _ ↦ ERH.AuxPrimeRamified.ramPi P s) =
        ERH.AuxPrimeRamified.ramPi P s • (Y_sc q + (seriesToCp (N_ram q)).subst Y_sc)) := by
  intro Row Y_sc
  let π₀ : ℂ_[P.d] := ERH.AuxPrimeRamified.ramPi P s
  have hπ₀_norm : ‖π₀‖ = (P.d : ℝ) ^ (-(1 / 2 : ℝ)) := ERH.AuxPrimeRamified.norm_ramPi P s
  have hπ₀_ne : π₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hπ₀_norm
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.2 P.d_prime.pos) _).ne hπ₀_norm
  have hπ₀_lt1 : ‖π₀‖ < 1 := by
    rw [hπ₀_norm]
    exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast P.d_prime.one_lt) (by norm_num)
  have hr_ne : r_ram ≠ 0 := by
    intro h0; rw [h0, zero_pow (Nat.sub_ne_zero_of_lt P.d_prime.one_lt)] at hr_pow
    exact hπ₀_ne (neg_eq_zero.1 hr_pow.symm)
  have hd3 : 3 ≤ P.d := ERH.AuxPrimeRamified.three_le_d P
  have hr_le1 : ‖r_ram‖ ≤ 1 := by
    by_contra! hgt
    have h1 : 1 < ‖r_ram‖ ^ (P.d - 1) := one_lt_pow₀ hgt (Nat.sub_ne_zero_of_lt P.d_prime.one_lt)
    rw [← norm_pow, hr_pow, norm_neg] at h1
    linarith
  -- Define `N_ram_cp q := π₀⁻¹ • (r_ram⁻¹ • (seriesToCp (F_ram_avg q)).rescale (fun _ ↦ r_ram)) - X q`.
  let N_cp : Row → MvPowerSeries Row ℂ_[P.d] := fun q ↦
    π₀⁻¹ • (r_ram⁻¹ • (seriesToCp (F_ram_avg q)).rescale (fun _ ↦ r_ram)) - MvPowerSeries.X q
  -- Show `N_cp q` is integral over `valRingCp P.d` (`‖coeff d (N_cp q)‖ ≤ 1`)!
  have hN_low_cp (q : Row) (d : Row →₀ ℕ) (hd : d.degree < 2) : coeff d (N_cp q) = 0 := by
    dsimp only [N_cp]
    rw [map_sub, coeff_smul, coeff_smul, MvPowerSeries.coeff_rescale, hF_lin q d (by omega)]
    by_cases hdq : d = Finsupp.single q 1
    · subst hdq
      have hp : (Finsupp.single q 1).prod (fun (_ : Row) e ↦ r_ram ^ e) = r_ram := by simp
      rw [MvPowerSeries.coeff_X, ite_eq_left rfl, mul_one, hp]
      field_simp [hπ₀_ne, hr_ne]
      ring
    · simp only [MvPowerSeries.coeff_X, ite_eq_right hdq, mul_zero, sub_zero]
  have hN_int (q : Row) (d : Row →₀ ℕ) : ‖coeff d (N_cp q)‖ ≤ 1 := by
    by_cases hd2 : d.degree < 2
    · rw [hN_low_cp q d hd2, norm_zero]; exact zero_le_one
    · by_cases hmod : d.degree ≡ 1 [MOD P.d - 1]
      · have hge_d : P.d ≤ d.degree := by
          have hd1 : 1 ≤ d.degree := by omega
          have hdvd : (P.d - 1) ∣ (d.degree - 1) := (Nat.modEq_iff_dvd' hd1).1 hmod.symm
          obtain ⟨m, hm⟩ := hdvd
          have hm1 : 1 ≤ m := by
            by_contra hm0; push Not at hm0; interval_cases m; omega
          have hle : (P.d - 1) * 1 ≤ (P.d - 1) * m := Nat.mul_le_mul_left _ hm1
          omega
        have hX0 : coeff d (MvPowerSeries.X q : MvPowerSeries Row ℂ_[P.d]) = 0 := by
          rw [MvPowerSeries.coeff_X, ite_eq_right]
          intro h; subst h; simp [Finsupp.degree_single] at hd2
        dsimp only [N_cp]
        rw [map_sub, hX0, sub_zero, coeff_smul, coeff_smul, MvPowerSeries.coeff_rescale,
          prod_const_pow, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow]
        have hpow_split : ‖r_ram‖ ^ d.degree = ‖r_ram‖ * ‖r_ram‖ ^ (d.degree - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d.degree)]
        have hpow_le : ‖r_ram‖ ^ (d.degree - 1) ≤ ‖π₀‖ := by
          have hle_exp : P.d - 1 ≤ d.degree - 1 := by omega
          calc ‖r_ram‖ ^ (d.degree - 1) ≤ ‖r_ram‖ ^ (P.d - 1) :=
                pow_le_pow_of_le_one (norm_nonneg _) hr_le1 hle_exp
            _ = ‖π₀‖ := by rw [← norm_pow, hr_pow, norm_neg]
        have hcoeff_le : ‖coeff d (seriesToCp (F_ram_avg q))‖ ≤ 1 := by
          rw [seriesToCp, coeff_map]; exact (coeff d (F_ram_avg q)).property
        have hπ_pos : 0 < ‖π₀‖ := norm_pos_iff.2 hπ₀_ne
        have hr_pos : 0 < ‖r_ram‖ := norm_pos_iff.2 hr_ne
        rw [hpow_split]
        calc ‖π₀‖⁻¹ * (‖r_ram‖⁻¹ * (‖r_ram‖ * ‖r_ram‖ ^ (d.degree - 1) * ‖coeff d (seriesToCp (F_ram_avg q))‖))
            = ‖π₀‖⁻¹ * (‖r_ram‖ ^ (d.degree - 1) * ‖coeff d (seriesToCp (F_ram_avg q))‖) := by
              field_simp [hπ_pos.ne', hr_pos.ne']
          _ ≤ ‖π₀‖⁻¹ * (‖π₀‖ * 1) := by gcongr
          _ = 1 := by field_simp [hπ_pos.ne']
      · have hF0 : coeff d (seriesToCp (F_ram_avg q)) = 0 := by
          rw [seriesToCp, coeff_map, hF_deg q d hmod, map_zero]
        have hX0 : coeff d (MvPowerSeries.X q : MvPowerSeries Row ℂ_[P.d]) = 0 := by
          rw [MvPowerSeries.coeff_X, ite_eq_right]
          intro h; subst h; simp [Finsupp.degree_single] at hd2
        dsimp only [N_cp]
        rw [map_sub, hX0, sub_zero, coeff_smul, coeff_smul, MvPowerSeries.coeff_rescale, hF0,
          mul_zero, mul_zero, mul_zero, norm_zero]
        exact zero_le_one
  let N_ram : Row → MvPowerSeries Row (valRingCp P.d) :=
    fun q d ↦ ⟨coeff d (N_cp q), hN_int q d⟩
  have hN_cp_eq (q : Row) : seriesToCp (N_ram q) = N_cp q := by ext d; rfl
  refine ⟨N_ram, fun q d hd ↦ Subtype.ext (hN_low_cp q d hd), fun q ↦ ?_, fun u₀ q ↦ ?_, fun q ↦ ?_⟩
  · -- `hN_mod`: `C (auxPrimePiRam P.d) ∣ N_ram q + X (g⁻¹ q) ^ P.d`.
    have hpi_norm : ‖(auxPrimePiRam P.d : ℂ_[P.d])‖ = ‖π₀‖ := by
      rw [norm_auxPrimePiRam P.d, hπ₀_norm]
    have hcoeff_dvd : ∀ d : Row →₀ ℕ,
        (auxPrimePiRam P.d : valRingCp P.d) ∣
          coeff d (N_ram q + MvPowerSeries.X ((ERH.AuxPrimeMarked.ramBlockPermG P s).symm q) ^ P.d) := by
      intro d
      rw [valRingCp.dvd_iff_norm_le, hpi_norm]
      change ‖coeff d (seriesToCp (N_ram q + MvPowerSeries.X ((ERH.AuxPrimeMarked.ramBlockPermG P s).symm q) ^ P.d))‖ ≤ ‖π₀‖
      rw [map_add, hN_cp_eq q, map_pow, seriesToCp, MvPowerSeries.map_X]
      let gq := (ERH.AuxPrimeMarked.ramBlockPermG P s).symm q
      by_cases hd2 : d.degree < 2
      · have hXg0 : coeff d ((MvPowerSeries.X gq : MvPowerSeries Row ℂ_[P.d]) ^ P.d) = 0 := by
          rw [MvPowerSeries.coeff_X_pow, ite_eq_right]
          intro h; subst h; simp [Finsupp.degree_single] at hd2; omega
        rw [map_add, hN_low_cp q d hd2, hXg0, add_zero, norm_zero]
        exact norm_nonneg _
      · by_cases hmod : d.degree ≡ 1 [MOD P.d - 1]
        · have hge_d : P.d ≤ d.degree := by
            have hd1 : 1 ≤ d.degree := by omega
            obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hd1).1 hmod.symm
            have hm1 : 1 ≤ m := by by_contra hm0; push Not at hm0; interval_cases m; omega
            have hle : (P.d - 1) * 1 ≤ (P.d - 1) * m := Nat.mul_le_mul_left _ hm1
            omega
          by_cases hd_eq : d.degree = P.d
          · -- Degree `P.d`: `r_ram ^ (P.d - 1) / π₀ = -1`, so `coeff d (N_cp q + X gq ^ P.d) = - coeff d (F_ram_avg q - X gq ^ P.d)`!
            have hX0 : coeff d (MvPowerSeries.X q : MvPowerSeries Row ℂ_[P.d]) = 0 := by
              rw [MvPowerSeries.coeff_X, ite_eq_right]
              intro h; subst h; simp [Finsupp.degree_single] at hd2
            dsimp only [N_cp]
            rw [map_add, map_sub, hX0, sub_zero, coeff_smul, coeff_smul, MvPowerSeries.coeff_rescale]
            have hp : d.prod (fun (_ : Row) e ↦ r_ram ^ e) = r_ram ^ P.d := by
              rw [prod_const_pow, hd_eq]
            have hfac : π₀⁻¹ * (r_ram⁻¹ * r_ram ^ P.d) = -1 := by
              have hsplit : r_ram ^ P.d = r_ram * r_ram ^ (P.d - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel P.d_prime.one_le]
              rw [hsplit, hr_pow]
              field_simp [hπ₀_ne, hr_ne]
              ring
            have hrew :
                π₀⁻¹ * (r_ram⁻¹ * (r_ram ^ P.d * coeff d (seriesToCp (F_ram_avg q)))) +
                  coeff d ((MvPowerSeries.X gq : MvPowerSeries Row ℂ_[P.d]) ^ P.d) =
                -(coeff d (seriesToCp (F_ram_avg q - MvPowerSeries.X gq ^ P.d))) := by
              have h1 : π₀⁻¹ * (r_ram⁻¹ * (r_ram ^ P.d * coeff d (seriesToCp (F_ram_avg q)))) =
                  (π₀⁻¹ * (r_ram⁻¹ * r_ram ^ P.d)) * coeff d (seriesToCp (F_ram_avg q)) := by ring
              have hsub_s : seriesToCp (F_ram_avg q - MvPowerSeries.X gq ^ P.d) =
                  seriesToCp (F_ram_avg q) - (MvPowerSeries.X gq : MvPowerSeries Row ℂ_[P.d]) ^ P.d := by
                rw [map_sub, map_pow, seriesToCp, MvPowerSeries.map_X]
              rw [h1, hfac, hsub_s, map_sub]
              ring
            rw [hp, hrew, norm_neg]
            obtain ⟨Q, hQ⟩ := hF_frob q
            rw [hQ, map_mul, MvPowerSeries.map_C, MvPowerSeries.coeff_C_mul, norm_mul]
            have hQ_le : ‖coeff d (seriesToCp Q)‖ ≤ 1 := by
              rw [seriesToCp, coeff_map]; exact (coeff d Q).property
            change ‖(auxPrimePiRam P.d : ℂ_[P.d])‖ * ‖coeff d (seriesToCp Q)‖ ≤ ‖π₀‖
            rw [hpi_norm]
            exact mul_le_of_le_one_right (norm_nonneg _) hQ_le
          · -- Degree `≥ 2 * P.d - 1`: `r_ram ^ (d.degree - 1) / π₀` is ALREADY divisible by `π₀`!
            have hge2 : 2 * (P.d - 1) ≤ d.degree - 1 := by
              have hd1 : 1 ≤ d.degree := by omega
              obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hd1).1 hmod.symm
              have hm2 : 2 ≤ m := by
                by_contra hm1; push Not at hm1; interval_cases m <;> omega
              calc 2 * (P.d - 1) = (P.d - 1) * 2 := mul_comm _ _
                _ ≤ (P.d - 1) * m := Nat.mul_le_mul_left _ hm2
                _ = d.degree - 1 := hm.symm
            have hX0 : coeff d (MvPowerSeries.X q : MvPowerSeries Row ℂ_[P.d]) = 0 := by
              rw [MvPowerSeries.coeff_X, ite_eq_right]
              intro h; subst h; simp [Finsupp.degree_single] at hd2
            have hXg0 : coeff d ((MvPowerSeries.X gq : MvPowerSeries Row ℂ_[P.d]) ^ P.d) = 0 := by
              rw [MvPowerSeries.coeff_X_pow, ite_eq_right]
              intro h; subst h; simp [Finsupp.degree_single] at hd_eq
            dsimp only [N_cp]
            rw [map_add, map_sub, hX0, hXg0, sub_zero, add_zero, coeff_smul, coeff_smul,
              MvPowerSeries.coeff_rescale, prod_const_pow, norm_mul, norm_mul, norm_mul,
              norm_inv, norm_inv, norm_pow]
            have hpow_split : ‖r_ram‖ ^ d.degree = ‖r_ram‖ * ‖r_ram‖ ^ (d.degree - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d.degree)]
            have hpow_le : ‖r_ram‖ ^ (d.degree - 1) ≤ ‖π₀‖ ^ 2 := by
              calc ‖r_ram‖ ^ (d.degree - 1) ≤ ‖r_ram‖ ^ (2 * (P.d - 1)) :=
                    pow_le_pow_of_le_one (norm_nonneg _) hr_le1 hge2
                _ = (‖r_ram‖ ^ (P.d - 1)) ^ 2 := by rw [mul_comm, pow_mul]
                _ = ‖π₀‖ ^ 2 := by rw [← norm_pow, hr_pow, norm_neg]
            have hcoeff_le : ‖coeff d (seriesToCp (F_ram_avg q))‖ ≤ 1 := by
              rw [seriesToCp, coeff_map]; exact (coeff d (F_ram_avg q)).property
            have hπ_pos : 0 < ‖π₀‖ := norm_pos_iff.2 hπ₀_ne
            have hr_pos : 0 < ‖r_ram‖ := norm_pos_iff.2 hr_ne
            rw [hpow_split]
            calc ‖π₀‖⁻¹ * (‖r_ram‖⁻¹ * (‖r_ram‖ * ‖r_ram‖ ^ (d.degree - 1) * ‖coeff d (seriesToCp (F_ram_avg q))‖))
                = ‖π₀‖⁻¹ * (‖r_ram‖ ^ (d.degree - 1) * ‖coeff d (seriesToCp (F_ram_avg q))‖) := by
                  field_simp [hπ_pos.ne', hr_pos.ne']
              _ ≤ ‖π₀‖⁻¹ * (‖π₀‖ ^ 2 * 1) := by gcongr
              _ = ‖π₀‖ := by field_simp [hπ_pos.ne']
        · have hF0 : coeff d (seriesToCp (F_ram_avg q)) = 0 := by
            rw [seriesToCp, coeff_map, hF_deg q d hmod, map_zero]
          have hX0 : coeff d (MvPowerSeries.X q : MvPowerSeries Row ℂ_[P.d]) = 0 := by
            rw [MvPowerSeries.coeff_X, ite_eq_right]
            intro h; subst h; simp [Finsupp.degree_single] at hd2
          have hXg0 : coeff d ((MvPowerSeries.X gq : MvPowerSeries Row ℂ_[P.d]) ^ P.d) = 0 := by
            rw [MvPowerSeries.coeff_X_pow, ite_eq_right]
            intro h; subst h; apply hmod
            rw [Finsupp.degree_single]
            exact ((Nat.modEq_iff_dvd' P.d_prime.one_le).2 dvd_rfl).symm
          dsimp only [N_cp]
          rw [map_add, map_sub, hX0, hXg0, sub_zero, add_zero, coeff_smul, coeff_smul,
            MvPowerSeries.coeff_rescale, hF0, mul_zero, mul_zero, mul_zero, norm_zero]
          exact norm_nonneg _
    choose Q_coeff hQ_coeff using hcoeff_dvd
    let Q_ser : MvPowerSeries Row (valRingCp P.d) := fun d ↦ Q_coeff d
    refine ⟨Q_ser, MvPowerSeries.ext fun d ↦ ?_⟩
    rw [MvPowerSeries.coeff_C_mul]
    have hq_eq : coeff d Q_ser = Q_coeff d := rfl
    rw [hq_eq]
    exact hQ_coeff d
  · -- `hN_eq`: `(ZMod P.d)ˣ`-equivariance of `N_ram`.
    rw [hN_cp_eq q]
    dsimp only [N_cp]
    rw [map_sub, rescale_smul_cp, rescale_smul_cp, MvPowerSeries.rescale_rescale, mul_comm,
      ← MvPowerSeries.rescale_rescale, hF_eq u₀ q, rescale_smul_cp,
      smul_comm r_ram⁻¹ (teichmullerZMod P.d u₀ : ℂ_[P.d]),
      smul_comm π₀⁻¹ (teichmullerZMod P.d u₀ : ℂ_[P.d]),
      rescale_X_const, ← smul_sub]
  · -- `hY_mul`: `Y_sc (π₀ · z) = π₀ • (Y_sc z + N_ram (Y_sc z))`.
    rw [hN_cp_eq q]
    have hYsc0 (i : Row) : constantCoeff (Y_sc i) = 0 := by
      dsimp only [Y_sc]
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_smul, MvPowerSeries.coeff_rescale,
        MvPowerSeries.coeff_zero_eq_constantCoeff, hY0 i, mul_zero, mul_zero]
    have hYsc_hs : HasSubst Y_sc := hasSubst_of_constantCoeff_zero hYsc0
    dsimp only [N_cp]
    rw [MvPowerSeries.subst_sub hYsc_hs, MvPowerSeries.subst_X hYsc_hs, add_sub_cancel,
      MvPowerSeries.subst_smul hYsc_hs, MvPowerSeries.subst_smul hYsc_hs, smul_smul,
      mul_inv_cancel₀ hπ₀_ne, one_smul]
    have h_resc_subst :
        ((seriesToCp (F_ram_avg q)).rescale (fun _ ↦ r_ram)).subst Y_sc =
          ((seriesToCp (F_ram_avg q)).subst Y_ram).rescale (fun _ ↦ r_ram) := by
      rw [MvPowerSeries.rescale_eq_subst,
        MvPowerSeries.subst_comp_subst_apply (HasSubst.smul_X _) hYsc_hs]
      have harg : (fun i : Row ↦ (((fun _ : Row ↦ r_ram) • (MvPowerSeries.X : Row → MvPowerSeries Row ℂ_[P.d])) i).subst Y_sc) =
          fun i : Row ↦ (Y_ram i).rescale (fun _ ↦ r_ram) := by
        funext i
        change (r_ram • (MvPowerSeries.X i : MvPowerSeries Row ℂ_[P.d])).subst Y_sc = _
        rw [MvPowerSeries.subst_smul hYsc_hs, MvPowerSeries.subst_X hYsc_hs]
        dsimp only [Y_sc]
        rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
      rw [harg, MvPowerSeries.rescale_eq_subst,
        MvPowerSeries.subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hY0) (HasSubst.smul_X _)]
      congr 1; funext i; exact MvPowerSeries.rescale_eq_subst (fun _ : Row ↦ r_ram) (Y_ram i)
    rw [h_resc_subst, ← hF_mul q]
    dsimp only [Y_sc]
    rw [rescale_smul_cp, MvPowerSeries.rescale_rescale, mul_comm, ← MvPowerSeries.rescale_rescale]

end RamifiedMultiplicationLaw

end ERH.AuxPrimeRamifiedFormalGroup
