import Lib.CM.Integrality.ThetaMultiplierLog
import Lib.General.Algebra.SeriesBounds
import Lib.General.Algebra.SeriesCongruences
import Lib.General.NumberTheory.PadicLimitsValuation

/-!
# Normal Form of a Theta Frame in Scaled Lie Coordinates

For a formal series `Θ : MvPowerSeries σ ℂ_[p]` with `Θ(0) = 1` representing a principal-line
theta frame in scaled Lie coordinates, given:
* an integral equivariant chart `Y : σ → MvPowerSeries σ (valRingCp p)` without constant terms;
* the `[p]`-multiplication identity `Θ(p z) = Θ(z) ^ (p ^ 2) · U(t · Y(z))` with `U = D ^ p + p • H`;
* the similitude law `log Θ(γ z) = ν(γ) • log Θ(z) + log V_γ(z)` for a prime-to-`p` finite group `Γ`;
* the degree-2 bound `hquad` and the critical-monomial first-radius condition `hradius`,

`New.Raynaud.exists_eq_mul_expSubst_of_chart` proves
`Θ = W * exp(-(s / p) • Ξ)` with `W, Ξ` integral, `p ∣ coeff d Ξ` in degrees `< 3`, and
`Ξ ≡ (∑ m ∈ P ∪ p • P, a m X^m)(Y(z))` modulo `p` in degrees `≥ 3`.
-/

namespace New

open PowerSeries

variable {σ : Type} {p : ℕ} [Fact p.Prime]

/-- The formal logarithm of a multivariate series normalized at the origin. -/
noncomputable def mvLogOf (f : MvPowerSeries σ ℂ_[p]) : MvPowerSeries σ ℂ_[p] :=
  (log ℂ_[p]).subst (f - 1)

theorem constantCoeff_mvLogOf {f : MvPowerSeries σ ℂ_[p]} (hf : f.constantCoeff = 1) :
    (mvLogOf f).constantCoeff = 0 :=
  constantCoeff_subst_eq_zero (by simp [hf]) _ constantCoeff_log

theorem expSubst_mvLogOf {f : MvPowerSeries σ ℂ_[p]} (hf : f.constantCoeff = 1) :
    expSubst (mvLogOf f) = f := by
  have hs : HasSubst (f - 1) := .of_constantCoeff_zero (by simp [hf])
  rw [expSubst, mvLogOf, ← subst_comp_subst_apply HasSubst.log hs, subst_exp_log,
    ← coe_substAlgHom hs, map_add, map_one, coe_substAlgHom, subst_X hs]
  abel

theorem mvLogOf_expSubst {f : MvPowerSeries σ ℂ_[p]} (hf : f.constantCoeff = 0) :
    mvLogOf (expSubst f) = f := by
  have hs : HasSubst f := .of_constantCoeff_zero hf
  have sub : expSubst f - 1 = (exp ℂ_[p] - 1).subst f := by
    rw [← coe_substAlgHom hs, map_sub, map_one, coe_substAlgHom]
  rw [mvLogOf, sub, ← subst_comp_subst_apply HasSubst.exp_sub_one hs, subst_log_exp_sub_one,
    subst_X hs]

theorem mvLogOf_mul {f g : MvPowerSeries σ ℂ_[p]}
    (hf : f.constantCoeff = 1) (hg : g.constantCoeff = 1) :
    mvLogOf (f * g) = mvLogOf f + mvLogOf g := by
  have hf' := constantCoeff_mvLogOf hf
  have hg' := constantCoeff_mvLogOf hg
  calc
    _ = mvLogOf (expSubst (mvLogOf f + mvLogOf g)) := by
      rw [expSubst_add _ hf' hg', expSubst_mvLogOf hf, expSubst_mvLogOf hg]
    _ = _ := mvLogOf_expSubst (by simp [hf', hg'])

end New

namespace New.Raynaud

open MvPowerSeries

variable {σ : Type} {p : ℕ} [Fact p.Prime]

private theorem mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  calc a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha hb0
    _ = b := one_mul b
    _ ≤ 1 := hb

/-- A series over `ℂ_p` in several variables comes from a series over `valRingCp p` iff all its
coefficients have norm at most one. -/
theorem mem_range_seriesToCp_iff {F : MvPowerSeries σ ℂ_[p]} :
    F ∈ (seriesToCp (p := p) (σ := σ)).range ↔ ∀ d, ‖coeff d F‖ ≤ 1 :=
  ⟨by rintro ⟨G, rfl⟩ d; exact (coeff d G).property, fun h ↦ ⟨fun d ↦ ⟨F d, h d⟩, rfl⟩⟩

private theorem constantCoeff_expSubst_mv {g : MvPowerSeries σ ℂ_[p]} (hg : constantCoeff g = 0) :
    constantCoeff (expSubst g) = 1 := by
  rw [constantCoeff_subst_of_constantCoeff_eq_zero g hg]
  simp

/-- Rescaling commutes with the exponential of a series with zero constant term. -/
theorem rescale_expSubst (a : σ → ℂ_[p]) {g : MvPowerSeries σ ℂ_[p]}
    (hg : constantCoeff g = 0) :
    rescale a (expSubst g) = expSubst (rescale a g) := by
  rw [rescale_eq_subst, rescale_eq_subst]
  exact subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hg).const
    (HasSubst.smul_X a) _

/-- The constant coefficient of a rescaled multivariate power series. -/
theorem constantCoeff_rescale_mv (a : σ → ℂ_[p]) (f : MvPowerSeries σ ℂ_[p]) :
    constantCoeff (rescale a f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply]
  simp

/-- Rescaling commutes with the logarithm of a normalized series. -/
theorem mvLogOf_rescale (a : σ → ℂ_[p]) {f : MvPowerSeries σ ℂ_[p]}
    (hf : constantCoeff f = 1) :
    mvLogOf (rescale a f) = rescale a (mvLogOf f) := by
  have h0 := constantCoeff_mvLogOf hf
  have h1 : constantCoeff (rescale a (mvLogOf f)) = 0 := by rw [constantCoeff_rescale_mv, h0]
  have h2 : rescale a f = expSubst (rescale a (mvLogOf f)) := by
    rw [← rescale_expSubst a h0, expSubst_mvLogOf hf]
  rw [h2, mvLogOf_expSubst h1]

private theorem mvLogOf_one : mvLogOf (1 : MvPowerSeries σ ℂ_[p]) = 0 := by
  have h := mvLogOf_mul (p := p) (f := (1 : MvPowerSeries σ ℂ_[p])) (g := 1) (by simp) (by simp)
  rw [mul_one] at h
  simpa using h

private theorem mvLogOf_pow {f : MvPowerSeries σ ℂ_[p]} (hf : constantCoeff f = 1) (n : ℕ) :
    mvLogOf (f ^ n) = n • mvLogOf f := by
  induction n with
  | zero => rw [pow_zero, mvLogOf_one, zero_smul]
  | succ n ih => rw [pow_succ, mvLogOf_mul (by simp [hf]) hf, ih, succ_nsmul]

private theorem mvLogOf_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ ℂ_[p])
    (hf : ∀ i, constantCoeff (f i) = 1) : mvLogOf (∏ i ∈ s, f i) = ∑ i ∈ s, mvLogOf (f i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, mvLogOf_one]
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons, mvLogOf_mul (hf i) (by simp [map_prod, hf]), ih]

private theorem expSubst_nsmul {g : MvPowerSeries σ ℂ_[p]} (hg : constantCoeff g = 0) (n : ℕ) :
    expSubst (n • g) = expSubst g ^ n := by
  have h := expSubst_sum (t := Finset.range n) (a := fun _ ↦ g) (fun _ ↦ hg)
  rwa [Finset.sum_const, Finset.prod_const, Finset.card_range] at h

private theorem eq_of_pow_eq_pow_mv {f g : MvPowerSeries σ ℂ_[p]} {m : ℕ} (hm : m ≠ 0)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) (h_pow : f ^ m = g ^ m) : f = g := by
  set S : MvPowerSeries σ ℂ_[p] := ∑ i ∈ Finset.range m, f ^ i * g ^ (m - 1 - i) with hS
  have h_geom : S * (f - g) = 0 := by rw [hS, (Commute.all f g).geom_sum₂_mul, h_pow, sub_self]
  have h_const : constantCoeff S = m := by simp [hS, hf, hg]
  have h_sum_ne : S ≠ 0 := fun h ↦ hm (by simpa [h, eq_comm] using h_const)
  simpa [h_sum_ne, sub_eq_zero] using h_geom

theorem expSubst_mem_range_of_pow {m : ℕ} (hm : p.Coprime m) {g : MvPowerSeries σ ℂ_[p]}
    (hg : constantCoeff g = 0) (h_pow : expSubst g ^ m ∈ (seriesToCp (p := p) (σ := σ)).range) :
    expSubst g ∈ (seriesToCp (p := p) (σ := σ)).range := by
  obtain ⟨b, hb_mem, hb_one, hb_pow⟩ := exists_pow_eq_one_add_X (p := p) hm
  have hm_ne : m ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hm)
  set u : MvPowerSeries σ ℂ_[p] := expSubst g ^ m - 1 with hu
  have hu_zero : constantCoeff u = 0 := by simp [hu, constantCoeff_expSubst_mv hg]
  have hs : PowerSeries.HasSubst u := .of_constantCoeff_zero hu_zero
  have hu_int : ∀ d, ‖coeff d u‖ ≤ 1 :=
    mem_range_seriesToCp_iff.1 (sub_mem h_pow (one_mem _))
  have h_root : b.subst u = expSubst g := by
    refine eq_of_pow_eq_pow_mv hm_ne ?_ (constantCoeff_expSubst_mv hg) ?_
    · rw [constantCoeff_subst_of_constantCoeff_eq_zero u hu_zero, hb_one]
    · rw [← PowerSeries.subst_pow hs, hb_pow, ← PowerSeries.coe_substAlgHom hs, map_add, map_one,
        PowerSeries.substAlgHom_X, hu]
      ring
  rw [← h_root, mem_range_seriesToCp_iff]
  intro d
  exact norm_coeff_subst_le (l := d.degree) hu_zero zero_le_one (fun k _ ↦ hu_int k)
    (fun j ↦ by simpa using mem_range_seriesToCp.1 hb_mem j) le_rfl

private theorem coeff_mvLogOf_of_multiplication {θ : MvPowerSeries σ ℂ_[p]} (hθ : constantCoeff θ = 1)
    {U : MvPowerSeries σ ℂ_[p]} (hU : constantCoeff U = 1)
    (hmul : rescale (fun _ ↦ (p : ℂ_[p])) θ = θ ^ p ^ 2 * U) (d : σ →₀ ℕ) :
    ((p : ℂ_[p]) ^ d.degree - (p : ℂ_[p]) ^ 2) * coeff d (mvLogOf θ) = coeff d (mvLogOf U) := by
  have h1 := congrArg mvLogOf hmul
  rw [mvLogOf_rescale _ hθ, mvLogOf_mul (by simp [hθ]) hU, mvLogOf_pow hθ] at h1
  have h3 : (d.prod fun _ m ↦ (p : ℂ_[p]) ^ m) = (p : ℂ_[p]) ^ d.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  have h2 := congrArg (coeff d) h1
  rw [coeff_rescale, h3, map_add, map_nsmul, nsmul_eq_mul, Nat.cast_pow] at h2
  linear_combination h2

private theorem max_norm_le_norm_sq_sub_pow {k : ℕ} (hk : k ≠ 2) :
    max ‖(p : ℂ_[p]) ^ 2‖ ‖(p : ℂ_[p]) ^ k‖ ≤ ‖(p : ℂ_[p]) ^ 2 - (p : ℂ_[p]) ^ k‖ := by
  have hp1 : ‖(p : ℂ_[p])‖ < 1 := norm_p_lt_one
  have hp0 : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have key : ∀ a b : ℂ_[p], ‖a‖ < ‖b‖ → ‖b‖ ≤ ‖b - a‖ := by
    intro a b hab
    have h1 : ‖b‖ ≤ max ‖b - a‖ ‖a‖ := by simpa using IsUltrametricDist.norm_add_le_max (b - a) a
    rcases le_max_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.mpr hab)
  rcases Nat.lt_or_gt_of_ne hk with h | h
  · have h1 : ‖(p : ℂ_[p]) ^ 2‖ < ‖(p : ℂ_[p]) ^ k‖ := by
      rw [norm_pow, norm_pow]
      exact pow_lt_pow_right_of_lt_one₀ hp0 hp1 h
    have h2 := key _ _ h1
    rw [norm_sub_rev] at h2
    exact max_le (h1.le.trans h2) h2
  · have h1 : ‖(p : ℂ_[p]) ^ k‖ < ‖(p : ℂ_[p]) ^ 2‖ := by
      rw [norm_pow, norm_pow]
      exact pow_lt_pow_right_of_lt_one₀ hp0 hp1 h
    have h2 := key _ _ h1
    exact max_le h2 (h1.le.trans h2)

private theorem sq_sub_pow_ne_zero {k : ℕ} (hk : k ≠ 2) : (p : ℂ_[p]) ^ 2 - (p : ℂ_[p]) ^ k ≠ 0 := by
  have hpC : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h2 : 0 < ‖(p : ℂ_[p]) ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero _ hpC)
  exact norm_pos_iff.mp (h2.trans_le ((le_max_left _ _).trans (max_norm_le_norm_sq_sub_pow hk)))

private theorem norm_sq_div_le_one {k : ℕ} (hk : k ≠ 2) :
    ‖(p : ℂ_[p]) ^ 2 / ((p : ℂ_[p]) ^ 2 - (p : ℂ_[p]) ^ k)‖ ≤ 1 := by
  rw [norm_div]
  exact div_le_one_of_le₀ ((le_max_left _ _).trans (max_norm_le_norm_sq_sub_pow hk)) (norm_nonneg _)

private theorem norm_sq_div_le_norm {k : ℕ} (hk : k < 2) :
    ‖(p : ℂ_[p]) ^ 2 / ((p : ℂ_[p]) ^ 2 - (p : ℂ_[p]) ^ k)‖ ≤ ‖(p : ℂ_[p])‖ := by
  have hp1 : ‖(p : ℂ_[p])‖ ≤ 1 := (norm_p_lt_one (p := p) (F := ℂ_[p])).le
  have hp0 : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hmax := (le_max_right _ _).trans (max_norm_le_norm_sq_sub_pow (p := p) (k := k) (by omega))
  have hpos : 0 < ‖(p : ℂ_[p]) ^ 2 - (p : ℂ_[p]) ^ k‖ :=
    norm_pos_iff.mpr (sq_sub_pow_ne_zero (by omega))
  have hk1 : ‖(p : ℂ_[p])‖ ≤ ‖(p : ℂ_[p]) ^ k‖ := by
    rw [norm_pow]
    calc ‖(p : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ 1 := (pow_one _).symm
      _ ≤ ‖(p : ℂ_[p])‖ ^ k := pow_le_pow_of_le_one hp0.le hp1 (by omega)
  rw [norm_div, div_le_iff₀ hpos, norm_pow, sq]
  exact mul_le_mul_of_nonneg_left (hk1.trans hmax) hp0.le

private theorem norm_pow_div_le_norm {k : ℕ} (hk : 3 ≤ k) :
    ‖(p : ℂ_[p]) ^ k / ((p : ℂ_[p]) ^ 2 - (p : ℂ_[p]) ^ k)‖ ≤ ‖(p : ℂ_[p])‖ := by
  have hp1 : ‖(p : ℂ_[p])‖ ≤ 1 := (norm_p_lt_one (p := p) (F := ℂ_[p])).le
  have hp0 : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hmax := (le_max_left _ _).trans (max_norm_le_norm_sq_sub_pow (p := p) (k := k) (by omega))
  have hpos : 0 < ‖(p : ℂ_[p]) ^ 2 - (p : ℂ_[p]) ^ k‖ :=
    norm_pos_iff.mpr (sq_sub_pow_ne_zero (by omega))
  have hk3 : ‖(p : ℂ_[p])‖ ^ k ≤ ‖(p : ℂ_[p])‖ ^ 3 := pow_le_pow_of_le_one hp0.le hp1 hk
  rw [norm_div, div_le_iff₀ hpos, norm_pow]
  calc ‖(p : ℂ_[p])‖ ^ k ≤ ‖(p : ℂ_[p])‖ ^ 3 := hk3
    _ = ‖(p : ℂ_[p])‖ * ‖(p : ℂ_[p]) ^ 2‖ := by rw [norm_pow]; ring
    _ ≤ ‖(p : ℂ_[p])‖ * ‖(p : ℂ_[p]) ^ 2 - (p : ℂ_[p]) ^ k‖ := mul_le_mul_of_nonneg_left hmax hp0.le

/-- If `p ∣ s ^ (p - 1)` in `valRingCp p`, then `‖s‖ ≤ p ^ (-1 / (p - 1))`. -/
theorem norm_le_of_dvd_pow {s : valRingCp p} (hs : (p : valRingCp p) ∣ s ^ (p - 1)) :
    ‖(s : ℂ_[p])‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
  have hp : p.Prime := Fact.out
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hp.one_lt)
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h1 : ‖(s : ℂ_[p])‖ ^ (p - 1) ≤ (p : ℝ)⁻¹ := by
    have h2 := (valRingCp.dvd_iff_norm_le _ _).1 hs
    have h3 : ‖((p : valRingCp p) : ℂ_[p])‖ = (p : ℝ)⁻¹ := norm_p_eq_inv (p := p) (F := ℂ_[p])
    rw [← h3, ← norm_pow]
    simpa using h2
  have h4 : ‖(s : ℂ_[p])‖ = (‖(s : ℂ_[p])‖ ^ (p - 1)) ^ (1 / ((p : ℝ) - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_sub hp.one_le, Nat.cast_one,
      mul_one_div_cancel hp1.ne', Real.rpow_one]
  rw [h4, Real.rpow_neg hp0.le, ← Real.inv_rpow hp0.le]
  exact Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) h1 (by positivity)

section Similitudes

variable {Γ : Type*} [Group Γ] [Fintype Γ]

private theorem expSubst_sub_characterProjection_mem_range (w : σ → Γ →* ℂ_[p]ˣ) (ν : Γ →* ℂ_[p]ˣ)
    (hc : (Nat.card Γ).Coprime p) {g : MvPowerSeries σ ℂ_[p]} (hg : constantCoeff g = 0)
    (hsim : ∀ γ, ∃ V : MvPowerSeries σ (valRingCp p), constantCoeff V = 1 ∧
      rescale (fun i ↦ (w i γ : ℂ_[p])) g = (ν γ : ℂ_[p]) • g + mvLogOf (seriesToCp V)) :
    expSubst (g - characterProjection w ν g) ∈ (seriesToCp (p := p) (σ := σ)).range := by
  classical
  choose V hV1 hV using hsim
  have hcard : (Fintype.card Γ : ℂ_[p]) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hw : ∀ i γ, ‖(w i γ : ℂ_[p])‖ = 1 := by
    intro i γ
    have h1 : (w i γ) ^ Fintype.card Γ = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
    have h2 : ‖(w i γ : ℂ_[p])‖ ^ Fintype.card Γ = 1 := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, h1, Units.val_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp h2
  have hVc : ∀ γ, constantCoeff (seriesToCp (V γ)) = 1 := fun γ ↦
    congrArg (fun z : valRingCp p ↦ (z : ℂ_[p])) (hV1 γ)
  let V' : Γ → MvPowerSeries σ ℂ_[p] := fun γ ↦
    rescale (fun i ↦ (w i γ : ℂ_[p])) (seriesToCp (V γ⁻¹))
  have hV'1 : ∀ γ, constantCoeff (V' γ) = 1 := fun γ ↦ by
    rw [constantCoeff_rescale_mv, hVc]
  have hV'int : ∀ γ d, ‖coeff d (V' γ)‖ ≤ 1 := by
    intro γ d
    rw [coeff_rescale, norm_mul, Finsupp.prod, norm_prod]
    simp only [norm_pow, hw, one_pow, Finset.prod_const_one, one_mul]
    exact (coeff d (V γ⁻¹)).property
  have key : ∀ γ, ((ν γ : ℂ_[p])⁻¹) • rescale (fun i ↦ (w i γ : ℂ_[p])) g = g - mvLogOf (V' γ) := by
    intro γ
    ext d
    have hd := congrArg (coeff d) (hV γ⁻¹)
    rw [coeff_rescale, map_add, coeff_smul, map_inv, Units.val_inv_eq_inv_val] at hd
    have hAB : (d.prod fun i e ↦ (w i γ : ℂ_[p]) ^ e) *
        (d.prod fun i e ↦ (w i γ⁻¹ : ℂ_[p]) ^ e) = 1 := by
      rw [← Finsupp.prod_mul]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      change (w i γ : ℂ_[p]) ^ d i * (w i γ⁻¹ : ℂ_[p]) ^ d i = 1
      rw [← mul_pow, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_pow]
    rw [coeff_smul, coeff_rescale, map_sub, mvLogOf_rescale _ (hVc γ⁻¹), coeff_rescale]
    linear_combination (-(d.prod fun i e ↦ (w i γ : ℂ_[p]) ^ e)) * hd + (coeff d g) * hAB
  set h := g - characterProjection w ν g with hh
  have hproj0 : constantCoeff (characterProjection w ν g) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_characterProjection,
      coeff_zero_eq_constantCoeff_apply, hg]
    simp
  have hh0 : constantCoeff h = 0 := by rw [hh, map_sub, hg, hproj0, sub_zero]
  have hsum : Fintype.card Γ • h = mvLogOf (∏ γ, V' γ) := by
    rw [mvLogOf_prod _ _ hV'1, hh, characterProjection, Finset.sum_congr rfl fun γ _ ↦ key γ,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℂ_[p], ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul,
      mul_inv_cancel₀ hcard, one_smul]
    abel
  have hpow : expSubst h ^ Fintype.card Γ = ∏ γ, V' γ := by
    rw [← expSubst_nsmul hh0, hsum, expSubst_mvLogOf (by simp [map_prod, hV'1])]
  refine expSubst_mem_range_of_pow (m := Fintype.card Γ) ?_ hh0 ?_
  · rw [← Nat.card_eq_fintype_card]
    exact hc.symm
  · rw [hpow]
    exact Subring.prod_mem _ fun γ _ ↦ mem_range_seriesToCp_iff.2 (hV'int γ)



open MvPowerSeries.WithPiTopology in
private theorem expSubst_smul_mem_of_mem_closure_nat {g : MvPowerSeries σ ℂ_[p]}
    (hg : constantCoeff g = 0) (hint : expSubst g ∈ seriesToCp.range)
    {x : ℂ_[p]} (hx : x ∈ closure (Set.range (Nat.cast : ℕ → ℂ_[p]))) :
    expSubst (x • g) ∈ seriesToCp.range := by
  have hc : Continuous fun a : ℂ_[p] ↦ expSubst (a • g) := by
    simp only [expSubst, ← subst_rescale_eq_subst_smul g (PowerSeries.HasSubst.of_constantCoeff_zero hg)]
    have hsub := New.continuous_subst_of_constantCoeff_eq_zero
      (Z := fun _ : Unit ↦ g) (fun _ ↦ hg)
    apply hsub.comp
    refine continuous_pi fun d ↦ ?_
    change Continuous fun a : ℂ_[p] ↦ MvPowerSeries.coeff d (PowerSeries.rescale a (PowerSeries.exp ℂ_[p]))
    obtain ⟨n, rfl⟩ : ∃ n, d = Finsupp.single () n := ⟨d (), Finsupp.ext fun i ↦ by cases i; simp⟩
    change Continuous fun a : ℂ_[p] ↦ PowerSeries.coeff n (PowerSeries.rescale a (PowerSeries.exp ℂ_[p]))
    simp only [PowerSeries.coeff_rescale]
    fun_prop
  apply mem_range_seriesToCp_iff.mpr
  intro d
  refine closure_minimal (t := {a : ℂ_[p] | ‖coeff d (expSubst (a • g))‖ ≤ 1}) ?_
    (isClosed_le (((MvPowerSeries.WithPiTopology.continuous_coeff _ _).comp hc).norm) continuous_const) hx
  rintro _ ⟨n, rfl⟩
  change ‖coeff d (expSubst ((n : ℂ_[p]) • g))‖ ≤ 1
  rw [Nat.cast_smul_eq_nsmul, expSubst_nsmul hg]
  exact mem_range_seriesToCp_iff.mp (Subring.pow_mem _ hint n) d

/-- An integral normalized exponential supplies each similitude discrepancy by
rescaling its coefficients and taking a limit of ordinary powers. -/
theorem similitude_integral_of_integral (w : σ → Γ →* ℂ_[p]ˣ) (ν : Γ →* ℂ_[p]ˣ)
    (γ : Γ) (hν : -(ν γ : ℂ_[p]) ∈ closure (Set.range (Nat.cast : ℕ → ℂ_[p])))
    {g : MvPowerSeries σ ℂ_[p]} (hg : constantCoeff g = 0) (hint : expSubst g ∈ seriesToCp.range) :
    expSubst (rescale (fun i ↦ (w i γ : ℂ_[p])) g - (ν γ : ℂ_[p]) • g) ∈ seriesToCp.range := by
  rw [sub_eq_add_neg, ← neg_smul, expSubst_add _ (by rw [constantCoeff_rescale_mv, hg])
    (by simp [smul_eq_C_mul, hg])]
  apply Subring.mul_mem
  · rw [← rescale_expSubst _ hg]
    apply mem_range_seriesToCp_iff.mpr
    intro d
    rw [coeff_rescale, norm_mul, Finsupp.prod, norm_prod]
    have hw (i) : ‖(w i γ : ℂ_[p])‖ = 1 := by
      let : Nonempty Γ := ⟨γ⟩
      have hpow : (w i γ) ^ Fintype.card Γ = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
      apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fintype.card_ne_zero (α := Γ))).mp
      exact (norm_pow _ _).symm.trans (by rw [show (w i γ : ℂ_[p]) ^ Fintype.card Γ = 1 from congrArg Units.val hpow, norm_one])
    simp only [norm_pow, hw, one_pow, Finset.prod_const_one, one_mul]
    exact mem_range_seriesToCp_iff.mp hint d
  · exact expSubst_smul_mem_of_mem_closure_nat hg hint hν

/-- For a finite diagonal action of order prime to `p`, all similitude discrepancies
are integral exactly when the single exponential off the multiplier character is
integral. The negative multipliers must be limits of natural exponents in `ℂ_p`. -/
theorem similitude_integral_iff_offCharacter (w : σ → Γ →* ℂ_[p]ˣ) (ν : Γ →* ℂ_[p]ˣ)
    (hc : (Nat.card Γ).Coprime p)
    (hν : ∀ γ, -(ν γ : ℂ_[p]) ∈ closure (Set.range (Nat.cast : ℕ → ℂ_[p])))
    {g : MvPowerSeries σ ℂ_[p]} (hg : constantCoeff g = 0) :
    (∀ γ, expSubst (rescale (fun i ↦ (w i γ : ℂ_[p])) g - (ν γ : ℂ_[p]) • g) ∈ seriesToCp.range) ↔
      expSubst (g - characterProjection w ν g) ∈ seriesToCp.range := by
  classical
  constructor
  · intro h
    apply expSubst_sub_characterProjection_mem_range w ν hc hg
    intro γ
    let H := rescale (fun i ↦ (w i γ : ℂ_[p])) g - (ν γ : ℂ_[p]) • g
    have hH : constantCoeff H = 0 := by simp [H, constantCoeff_rescale_mv, smul_eq_C_mul, hg]
    obtain ⟨V, hV⟩ := h γ
    refine ⟨V, Subtype.ext ?_, ?_⟩
    · change constantCoeff (seriesToCp V) = 1
      exact hV ▸ constantCoeff_expSubst_mv hH
    · rw [hV, mvLogOf_expSubst hH]
      dsimp [H]
      abel
  intro h γ
  let a (i : σ) := (w i γ : ℂ_[p])
  let r := (ν γ : ℂ_[p])
  let B := characterProjection w ν g
  let D := g - B
  have hb : constantCoeff B = 0 := by
    change constantCoeff (characterProjection w ν g) = 0
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_characterProjection, coeff_zero_eq_constantCoeff_apply, hg]
    simp
  have hd : constantCoeff D = 0 := by rw [show D = _ from rfl, map_sub, hg, hb, sub_zero]
  have he : rescale a B = r • B := by
    ext d
    simp only [B, coeff_rescale, coeff_smul, coeff_characterProjection]
    split_ifs with hχ
    · apply congrArg (fun z : ℂ_[p] ↦ z * coeff d g)
      have h' := congrArg (fun χ : Γ →* ℂ_[p]ˣ ↦ (χ γ : ℂ_[p])) hχ
      simpa [a, r, monomialCharacter, Finsupp.prod, MonoidHom.finsetProd_apply] using h'
    · simp
  have hdiff : rescale a g - r • g = rescale a D - r • D := by
    simp only [D, map_sub, he, smul_sub]
    abel
  rw [hdiff]
  exact similitude_integral_of_integral w ν γ (hν γ) hd h

/-- Substitution into the formal logarithm. -/
theorem mvLogOf_subst {f : MvPowerSeries σ ℂ_[p]} (hf : constantCoeff f = 1)
    {Z : σ → MvPowerSeries σ ℂ_[p]} (hZ : HasSubst Z) :
    mvLogOf (f.subst Z) = (mvLogOf f).subst Z := by
  have h1 : (f - 1).subst Z = f.subst Z - 1 := by rw [← coe_substAlgHom hZ, map_sub, map_one]
  rw [mvLogOf, mvLogOf, ← h1]
  exact (subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero (by simp [hf])).const hZ _).symm

/-- A series with constant coefficient one keeps it under a substitution without constant terms. -/
theorem constantCoeff_subst_of_one [Finite σ] {f : MvPowerSeries σ ℂ_[p]} (hf : constantCoeff f = 1)
    {Z : σ → MvPowerSeries σ ℂ_[p]} (hZ0 : ∀ i, constantCoeff (Z i) = 0) :
    constantCoeff (f.subst Z) = 1 := by
  have hZ : HasSubst Z := hasSubst_of_constantCoeff_zero hZ0
  have h1 : f.subst Z = (f - 1).subst Z + 1 := by
    rw [← coe_substAlgHom hZ, map_sub, map_one]
    ring
  rw [h1, map_add, constantCoeff_subst_eq_zero hZ hZ0 (by simp [hf]), map_one, zero_add]

/-- Rescaling commutes with the substitution of an equivariant family. -/
theorem rescale_subst_of_equivariant (a : σ → ℂ_[p]) {Z : σ → MvPowerSeries σ ℂ_[p]}
    (hZ : HasSubst Z) (hZa : ∀ i, rescale a (Z i) = a i • Z i) (Q : MvPowerSeries σ ℂ_[p]) :
    rescale a (Q.subst Z) = (rescale a Q).subst Z := by
  rw [rescale_eq_subst, rescale_eq_subst, subst_comp_subst_apply hZ (HasSubst.smul_X a),
    subst_comp_subst_apply (HasSubst.smul_X a) hZ]
  apply congrArg (fun z : σ → MvPowerSeries σ ℂ_[p] ↦ Q.subst z)
  funext i
  change (Z i).subst (a • X) = (a i • X i).subst Z
  rw [← rescale_eq_subst, hZa, subst_smul hZ, subst_X hZ]

private theorem characterProjection_subst (w : σ → Γ →* ℂ_[p]ˣ) (ν : Γ →* ℂ_[p]ˣ)
    {Z : σ → MvPowerSeries σ ℂ_[p]} (hZ : HasSubst Z)
    (hZeq : ∀ γ i, rescale (fun j ↦ (w j γ : ℂ_[p])) (Z i) = (w i γ : ℂ_[p]) • Z i)
    (Q : MvPowerSeries σ ℂ_[p]) :
    characterProjection w ν (Q.subst Z) = (characterProjection w ν Q).subst Z := by
  unfold characterProjection
  rw [subst_smul hZ, ← coe_substAlgHom hZ, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [coe_substAlgHom hZ, subst_smul hZ, rescale_subst_of_equivariant _ hZ (hZeq γ)]

/-- **The frame in scaled Lie coordinates is an integral unit times the exponential of an exponent
supported modulo `p` on the critical monomials in the scaled formal parameters.** -/
theorem exists_eq_mul_expSubst_of_chart [Finite σ] [DecidableEq σ]
    {Θ : MvPowerSeries σ ℂ_[p]} (hΘ : constantCoeff Θ = 1)
    (Y : σ → MvPowerSeries σ (valRingCp p)) (hY0 : ∀ i, constantCoeff (Y i) = 0)
    (w : σ → Γ →* ℂ_[p]ˣ) (ν : Γ →* ℂ_[p]ˣ) (hc : (Nat.card Γ).Coprime p) (hν : ν ^ p = ν)
    (hYeq : ∀ γ i, rescale (fun j ↦ (w j γ : ℂ_[p])) (seriesToCp (Y i)) =
      (w i γ : ℂ_[p]) • seriesToCp (Y i))
    (U : (MvPowerSeries σ (valRingCp p))ˣ) (D H : MvPowerSeries σ (valRingCp p))
    (hu : constantCoeff (U : MvPowerSeries σ (valRingCp p)) = 1)
    (hpow : (U : MvPowerSeries σ (valRingCp p)) = D ^ p + (p : valRingCp p) • H)
    (s : valRingCp p) (hs₀ : s ≠ 0) (hs : (p : valRingCp p) ∣ s ^ (p - 1)) (t : σ → valRingCp p)
    (hmul : rescale (fun _ ↦ (p : ℂ_[p])) Θ = Θ ^ p ^ 2 *
      (rescale (fun i ↦ (t i : ℂ_[p])) (seriesToCp (U : MvPowerSeries σ (valRingCp p)))).subst
        (fun i ↦ seriesToCp (Y i)))
    (hsim : ∀ γ, ∃ V : MvPowerSeries σ (valRingCp p), constantCoeff V = 1 ∧
      rescale (fun i ↦ (w i γ : ℂ_[p])) (mvLogOf Θ) =
        (ν γ : ℂ_[p]) • mvLogOf Θ + mvLogOf (seriesToCp V))
    (hquad : ∀ d : σ →₀ ℕ, d.degree = 2 → monomialCharacter w d = ν →
      ‖coeff d (mvLogOf Θ)‖ ≤ ‖(s : ℂ_[p])‖)
    (P : Finset (σ →₀ ℕ))
    (hradius : ∀ m, monomialCharacter w m = ν → (∃ j, ¬ p ∣ m j) →
      ∃ b : valRingCp p, m.prod (fun i e ↦ t i ^ e) = s * b ∧ (m ∉ P → (p : valRingCp p) ∣ b)) :
    ∃ (W Ξ : MvPowerSeries σ (valRingCp p)) (a : (σ →₀ ℕ) → valRingCp p),
      constantCoeff W = 1 ∧ constantCoeff Ξ = 0 ∧
      Θ = seriesToCp W * expSubst ((-(s : ℂ_[p]) / p) • seriesToCp Ξ) ∧
      (∀ d : σ →₀ ℕ, d.degree < 3 → (p : valRingCp p) ∣ coeff d Ξ) ∧
      ∀ d : σ →₀ ℕ, 3 ≤ d.degree → (p : valRingCp p) ∣
        coeff d (Ξ - (∑ m ∈ P ∪ P.image (fun m ↦ p • m), monomial m (a m)).subst Y) := by
  classical
  have hp : p.Prime := Fact.out
  have hpC : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpn1 : ‖(p : ℂ_[p])‖ ≤ 1 := (norm_p_lt_one (p := p) (F := ℂ_[p])).le
  have hsC : (s : ℂ_[p]) ≠ 0 := fun h ↦ hs₀ (Subtype.ext h)
  have hs0 : 0 < ‖(s : ℂ_[p])‖ := norm_pos_iff.mpr hsC
  set g := mvLogOf Θ with hg
  have hg0 : constantCoeff g = 0 := constantCoeff_mvLogOf hΘ
  set κ : ℂ_[p] := -(s : ℂ_[p]) / p with hκ
  have hκ0 : κ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hsC) hpC
  set T : σ → ℂ_[p] := fun i ↦ (t i : ℂ_[p]) with hT
  set Uc : MvPowerSeries σ ℂ_[p] := seriesToCp (U : MvPowerSeries σ (valRingCp p)) with hUc
  have hU1 : constantCoeff Uc = 1 := congrArg (fun z : valRingCp p ↦ (z : ℂ_[p])) hu
  set Yc : σ → MvPowerSeries σ ℂ_[p] := fun i ↦ seriesToCp (Y i) with hYc
  have hYc0 : ∀ i, constantCoeff (Yc i) = 0 := fun i ↦
    congrArg (fun z : valRingCp p ↦ (z : ℂ_[p])) (hY0 i)
  have hYs : HasSubst Yc := hasSubst_of_constantCoeff_zero hYc0
  have hYsO : HasSubst Y := hasSubst_of_constantCoeff_zero hY0
  have hUt1 : constantCoeff (rescale T Uc) = 1 := by rw [constantCoeff_rescale_mv, hU1]
  have hŨ1 : constantCoeff ((rescale T Uc).subst Yc) = 1 := constantCoeff_subst_of_one hUt1 hYc0
  obtain ⟨G, E, hG, hGE⟩ := characterProjection_multiplier_normalForm (valRingCp p).subtype U D H
    hu hpow s hsC hs t w ν hc hν P hradius
  set F : MvPowerSeries σ ℂ_[p] := (s : ℂ_[p])⁻¹ •
    rescale T (dividedLog p (valRingCp p).subtype (U : MvPowerSeries σ (valRingCp p))) with hF
  have hG' : seriesToCp G = characterProjection w ν F := hG
  have hlogŨ : mvLogOf ((rescale T Uc).subst Yc) = ((p : ℂ_[p]) * s) • F.subst Yc := by
    have h1 : rescale T (mvLogOf Uc) = ((p : ℂ_[p]) * s) • F := by
      ext d
      rw [hF, coeff_smul, coeff_smul, coeff_rescale, coeff_rescale, dividedLog, coeff_smul]
      change _ = (p : ℂ_[p]) * s * ((s : ℂ_[p])⁻¹ * (_ * ((p : ℂ_[p])⁻¹ * coeff d (mvLogOf Uc))))
      field_simp
    rw [mvLogOf_subst hUt1 hYs, mvLogOf_rescale _ hU1, h1, subst_smul hYs]
  set Gz : MvPowerSeries σ (valRingCp p) := G.subst Y with hGzdef
  have hGz : seriesToCp Gz = characterProjection w ν (F.subst Yc) := by
    rw [characterProjection_subst w ν hYs hYeq, ← hG', hGzdef]
    exact map_subst hYsO _
  set M : MvPowerSeries σ (valRingCp p) :=
    ∑ m ∈ P ∪ P.image (fun m ↦ p • m), monomial m (coeff m G) with hM
  have hGz2 : Gz = M.subst Y + (p : valRingCp p) • E.subst Y := by
    rw [hGzdef]
    conv_lhs => rw [hGE]
    rw [← coe_substAlgHom hYsO, map_add, map_smul]
  have hGzd : ∀ d, ((coeff d Gz : valRingCp p) : ℂ_[p]) =
      ((coeff d (M.subst Y) : valRingCp p) : ℂ_[p]) +
        (p : ℂ_[p]) * ((coeff d (E.subst Y) : valRingCp p) : ℂ_[p]) := by
    intro d
    rw [hGz2, map_add, coeff_smul]
    push_cast
    rfl
  have hgd : ∀ d, monomialCharacter w d = ν →
      ((p : ℂ_[p]) ^ d.degree - (p : ℂ_[p]) ^ 2) * coeff d g =
        (p : ℂ_[p]) * s * ((coeff d Gz : valRingCp p) : ℂ_[p]) := by
    intro d hd
    have h1 := coeff_mvLogOf_of_multiplication hΘ hŨ1 hmul d
    rw [hlogŨ, coeff_smul] at h1
    have h2 := congrArg (coeff d) hGz
    rw [coeff_characterProjection, ite_eq_left hd] at h2
    rw [h1, ← h2]
    rfl
  have hGz0 : ∀ d, monomialCharacter w d ≠ ν → ((coeff d Gz : valRingCp p) : ℂ_[p]) = 0 := by
    intro d hd
    have h2 := congrArg (coeff d) hGz
    rw [coeff_characterProjection, ite_eq_right hd] at h2
    exact h2
  set X0 : MvPowerSeries σ ℂ_[p] := κ⁻¹ • characterProjection w ν g with hX0
  have hX0d : ∀ d, coeff d X0 = if monomialCharacter w d = ν then κ⁻¹ * coeff d g else 0 := by
    intro d
    rw [hX0, coeff_smul, coeff_characterProjection]
    split_ifs <;> simp
  have hX0c : ∀ d, monomialCharacter w d = ν → d.degree ≠ 2 →
      coeff d X0 = ((coeff d Gz : valRingCp p) : ℂ_[p]) *
        ((p : ℂ_[p]) ^ 2 / ((p : ℂ_[p]) ^ 2 - (p : ℂ_[p]) ^ d.degree)) := by
    intro d hd h2
    have hdiff := sq_sub_pow_ne_zero (p := p) h2
    have hdiff' : (p : ℂ_[p]) ^ d.degree - (p : ℂ_[p]) ^ 2 ≠ 0 := fun h ↦
      hdiff (by rw [← neg_sub, h, neg_zero])
    have h1 := hgd d hd
    have h3 : coeff d g = (p : ℂ_[p]) * s * ((coeff d Gz : valRingCp p) : ℂ_[p]) /
        ((p : ℂ_[p]) ^ d.degree - (p : ℂ_[p]) ^ 2) := by
      rw [eq_div_iff hdiff', ← h1]
      ring
    rw [hX0d, ite_eq_left hd, h3, hκ]
    field_simp
    ring
  have hX0two : ∀ d, monomialCharacter w d = ν → d.degree = 2 → ‖coeff d X0‖ ≤ ‖(p : ℂ_[p])‖ := by
    intro d hd h2
    rw [hX0d, ite_eq_left hd, hκ, norm_mul, norm_inv, norm_div, norm_neg, inv_div]
    rw [div_mul_eq_mul_div, div_le_iff₀ hs0]
    exact mul_le_mul_of_nonneg_left (hquad d h2 hd) (norm_nonneg _)
  have hb1 : ∀ d, ‖coeff d X0‖ ≤ 1 := by
    intro d
    by_cases hd : monomialCharacter w d = ν
    · by_cases h2 : d.degree = 2
      · exact (hX0two d hd h2).trans hpn1
      · rw [hX0c d hd h2, norm_mul]
        exact mul_le_one_aux (coeff d Gz).property (norm_nonneg _) (norm_sq_div_le_one h2)
    · rw [hX0d, ite_eq_right hd, norm_zero]
      exact zero_le_one
  have hb2 : ∀ d : σ →₀ ℕ, d.degree < 3 → ‖coeff d X0‖ ≤ ‖(p : ℂ_[p])‖ := by
    intro d h3
    by_cases hd : monomialCharacter w d = ν
    · by_cases h2 : d.degree = 2
      · exact hX0two d hd h2
      · rw [hX0c d hd h2, norm_mul]
        calc ‖((coeff d Gz : valRingCp p) : ℂ_[p])‖ *
              ‖(p : ℂ_[p]) ^ 2 / ((p : ℂ_[p]) ^ 2 - (p : ℂ_[p]) ^ d.degree)‖
            ≤ 1 * ‖(p : ℂ_[p])‖ := mul_le_mul (coeff d Gz).property
              (norm_sq_div_le_norm (by omega)) (norm_nonneg _) zero_le_one
          _ = ‖(p : ℂ_[p])‖ := one_mul _
    · rw [hX0d, ite_eq_right hd, norm_zero]
      exact norm_nonneg _
  have hb3 : ∀ d : σ →₀ ℕ, 3 ≤ d.degree →
      ‖coeff d X0 - ((coeff d (M.subst Y) : valRingCp p) : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ := by
    intro d h3
    have hE : ‖(p : ℂ_[p]) * ((coeff d (E.subst Y) : valRingCp p) : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (coeff d (E.subst Y)).property
    by_cases hd : monomialCharacter w d = ν
    · have h2 : d.degree ≠ 2 := by omega
      have hdiff := sq_sub_pow_ne_zero (p := p) h2
      have heq : coeff d X0 - ((coeff d (M.subst Y) : valRingCp p) : ℂ_[p]) =
          ((coeff d Gz : valRingCp p) : ℂ_[p]) *
            ((p : ℂ_[p]) ^ d.degree / ((p : ℂ_[p]) ^ 2 - (p : ℂ_[p]) ^ d.degree)) +
          (p : ℂ_[p]) * ((coeff d (E.subst Y) : valRingCp p) : ℂ_[p]) := by
        rw [hX0c d hd h2]
        have h4 := hGzd d
        field_simp
        linear_combination ((p : ℂ_[p]) ^ 2 - (p : ℂ_[p]) ^ d.degree) * h4
      rw [heq]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hE)
      rw [norm_mul]
      calc ‖((coeff d Gz : valRingCp p) : ℂ_[p])‖ *
            ‖(p : ℂ_[p]) ^ d.degree / ((p : ℂ_[p]) ^ 2 - (p : ℂ_[p]) ^ d.degree)‖
          ≤ 1 * ‖(p : ℂ_[p])‖ := mul_le_mul (coeff d Gz).property
            (norm_pow_div_le_norm h3) (norm_nonneg _) zero_le_one
        _ = ‖(p : ℂ_[p])‖ := one_mul _
    · have h4 := hGzd d
      rw [hGz0 d hd] at h4
      have heq : coeff d X0 - ((coeff d (M.subst Y) : valRingCp p) : ℂ_[p]) =
          (p : ℂ_[p]) * ((coeff d (E.subst Y) : valRingCp p) : ℂ_[p]) := by
        rw [hX0d, ite_eq_right hd]
        linear_combination h4
      rw [heq]
      exact hE
  obtain ⟨Ξ, hΞ⟩ := mem_range_seriesToCp_iff.2 hb1
  have hΞd : ∀ d, ((coeff d Ξ : valRingCp p) : ℂ_[p]) = coeff d X0 := fun d ↦ by rw [← hΞ]; rfl
  obtain ⟨W, hW⟩ := expSubst_sub_characterProjection_mem_range w ν hc hg0 hsim
  have hproj0 : constantCoeff (characterProjection w ν g) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_characterProjection,
      coeff_zero_eq_constantCoeff_apply, hg0]
    simp
  have hsub0 : constantCoeff (g - characterProjection w ν g) = 0 := by
    rw [map_sub, hg0, hproj0, sub_zero]
  have hfac : Θ = seriesToCp W * expSubst (κ • seriesToCp Ξ) := by
    have h1 : g = (g - characterProjection w ν g) + characterProjection w ν g := by ring
    have h2 : κ • seriesToCp Ξ = characterProjection w ν g := by
      rw [hΞ, hX0, smul_smul, mul_inv_cancel₀ hκ0, one_smul]
    rw [h2, hW, ← expSubst_add _ hsub0 hproj0, ← h1, hg, expSubst_mvLogOf hΘ]
  refine ⟨W, Ξ, fun m ↦ coeff m G, ?_, ?_, hfac, fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · have h1 : constantCoeff (seriesToCp W) = 1 := by rw [hW, constantCoeff_expSubst_mv hsub0]
    exact Subtype.ext h1
  · have h1 : constantCoeff (seriesToCp Ξ) = 0 := by
      rw [hΞ, ← coeff_zero_eq_constantCoeff_apply, hX0d]
      simp [hg0]
    exact Subtype.ext h1
  · rw [valRingCp.dvd_iff_norm_le, hΞd]
    simpa using hb2 d hd
  · rw [valRingCp.dvd_iff_norm_le]
    have h1 : ((coeff d (Ξ - M.subst Y) : valRingCp p) : ℂ_[p]) =
        coeff d X0 - ((coeff d (M.subst Y) : valRingCp p) : ℂ_[p]) := by
      rw [map_sub, ← hΞd]
      rfl
    rw [h1]
    simpa using hb3 d hd

end Similitudes

end New.Raynaud
