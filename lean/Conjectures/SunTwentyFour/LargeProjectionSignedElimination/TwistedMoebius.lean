import Mathlib
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTPrimeDistributionSiegelWalfiszRegion
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletSeriesPerronRectangle

/-!
# Twisted Moebius cancellation bound for chi4

Proves that there exist constants C > 0 and c > 0 such that for every N >= 2,
  |sum_{n=1}^N chi4(n) * mu(n)| <= C * N * exp(-c * sqrt(log N)).

Reuses the verified Siegel-Walfisz log-derivative strip and truncated Perron contour
machinery from `Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a`
(adapted from the analytic number theory library maintained by lixiang90, Apache-2.0).
-/

noncomputable section

open Complex Finset
open scoped ArithmeticFunction.Moebius

namespace SunLargeProj

/-- The real primitive character modulo 4 as an integer-valued function on Nat. -/
def chi4Int (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

lemma chi4Int_one : chi4Int 1 = 1 := by
  simp [chi4Int]

lemma chi4Int_zero : chi4Int 0 = 0 := by
  simp [chi4Int]

lemma chi4Int_mul (a b : ℕ) : chi4Int (a * b) = chi4Int a * chi4Int b := by
  unfold chi4Int
  have hmul : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    simp [hmul, ha, hb]

lemma abs_chi4Int_le_one (n : ℕ) : |(chi4Int n : ℝ)| ≤ 1 := by
  unfold chi4Int
  split_ifs <;> norm_num

lemma chi4Int_sq_of_odd {n : ℕ} (hodd : n % 2 = 1) : chi4Int n * chi4Int n = 1 := by
  unfold chi4Int
  have h : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases h with h | h <;> simp [h]

lemma chi4Int_eq_zero_of_even {n : ℕ} (heven : n % 2 = 0) : chi4Int n = 0 := by
  unfold chi4Int
  have h : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases h with h | h <;> simp [h]

/-- The primitive Dirichlet character modulo 4 valued in Complex. -/
def chi4Char : DirichletCharacter ℂ 4 where
  toFun := fun x =>
    if x.val = 1 then 1 else if x.val = 3 then -1 else 0
  map_one' := by
    have h1 : (1 : ZMod 4).val = 1 := rfl
    simp [h1]
  map_mul' := by
    intro a b
    have hmul : (a * b).val = (a.val * b.val) % 4 := ZMod.val_mul a b
    have ha : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by
      have := ZMod.val_lt a; omega
    have hb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by
      have := ZMod.val_lt b; omega
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
      simp [hmul, ha, hb]
  map_nonunit' := by
    intro a ha
    have hv : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by
      have := ZMod.val_lt a; omega
    rcases hv with h0 | h1 | h2 | h3
    · simp [h0]
    · exfalso
      have ha1 : a = 1 := by
        rw [← ZMod.natCast_zmod_val a, h1]; rfl
      exact ha (ha1 ▸ isUnit_one)
    · simp [h2]
    · exfalso
      have ha3 : a = -1 := by
        rw [← ZMod.natCast_zmod_val a, h3]; rfl
      exact ha (ha3 ▸ isUnit_one.neg)

lemma chi4Char_natCast (n : ℕ) : chi4Char (n : ZMod 4) = (chi4Int n : ℂ) := by
  change (if (n : ZMod 4).val = 1 then (1 : ℂ) else if (n : ZMod 4).val = 3 then -1 else 0) =
    (chi4Int n : ℂ)
  rw [ZMod.val_natCast]
  unfold chi4Int
  split_ifs <;> norm_num

lemma chi4Char_ne_one : chi4Char ≠ (1 : DirichletCharacter ℂ 4) := by
  intro h
  have h3 := congrArg (fun χ : DirichletCharacter ℂ 4 => χ (3 : ZMod 4)) h
  have hL : chi4Char (3 : ZMod 4) = (-1 : ℂ) := by
    have hv : (3 : ZMod 4).val = 3 := rfl
    change (if (3 : ZMod 4).val = 1 then (1 : ℂ) else if (3 : ZMod 4).val = 3 then -1 else 0) = -1
    simp [hv]
  have hR : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = (1 : ℂ) := by
    have hu : IsUnit (3 : ZMod 4) := by
      have h3eq : (3 : ZMod 4) = -1 := rfl
      rw [h3eq]
      exact isUnit_one.neg
    exact MulChar.one_apply hu
  rw [hL, hR] at h3
  norm_num at h3

/-- Real-calculus Gronwall bound: if |f'/f| <= M on a horizontal segment [a, b] + i*t,
then |f(a + i*t)|^{-1} <= |f(b + i*t)|^{-1} * exp(M * (b - a)). -/
lemma norm_inv_le_of_logDeriv_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {t a b M : ℝ} (hab : a ≤ b) (_hM : 0 ≤ M)
    (hne : ∀ x ∈ Set.Icc a b, f ((x : ℂ) + (t : ℂ) * I) ≠ 0)
    (hld : ∀ x ∈ Set.Icc a b, ‖logDeriv f ((x : ℂ) + (t : ℂ) * I)‖ ≤ M) :
    ‖(f ((a : ℂ) + (t : ℂ) * I))⁻¹‖ ≤
      ‖(f ((b : ℂ) + (t : ℂ) * I))⁻¹‖ * Real.exp (M * (b - a)) := by
  let g : ℝ → ℂ := fun x => f ((x : ℂ) + (t : ℂ) * I)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (deriv f ((x : ℂ) + (t : ℂ) * I)) x := by
    intro x
    have hadd : HasDerivAt (fun z : ℂ => z + (t : ℂ) * I) 1 (x : ℂ) :=
      (hasDerivAt_id (x : ℂ)).add_const ((t : ℂ) * I)
    have hcomp := ((hf ((x : ℂ) + (t : ℂ) * I)).hasDerivAt.comp (x : ℂ) hadd).congr_deriv
      (mul_one _)
    exact hcomp.comp_ofReal
  let Nsq : ℝ → ℝ := fun x => (g x).re ^ 2 + (g x).im ^ 2
  have hNsq_eq : ∀ x : ℝ, Nsq x = ‖g x‖ ^ 2 := by
    intro x
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [Nsq]
    ring
  have hNsq_deriv : ∀ x : ℝ,
      HasDerivAt Nsq (2 * ((g x).re * (deriv f ((x : ℂ) + (t : ℂ) * I)).re +
        (g x).im * (deriv f ((x : ℂ) + (t : ℂ) * I)).im)) x := by
    intro x
    have hre : HasDerivAt (fun y : ℝ => (g y).re) (deriv f ((x : ℂ) + (t : ℂ) * I)).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hg_deriv x)
    have him : HasDerivAt (fun y : ℝ => (g y).im) (deriv f ((x : ℂ) + (t : ℂ) * I)).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hg_deriv x)
    have h1 := hre.pow 2
    have h2 := him.pow 2
    convert h1.add h2 using 1
    ring
  let ψ : ℝ → ℝ := fun x => Nsq x * Real.exp (-2 * M * x)
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ
      ((2 * ((g x).re * (deriv f ((x : ℂ) + (t : ℂ) * I)).re +
        (g x).im * (deriv f ((x : ℂ) + (t : ℂ) * I)).im) - 2 * M * Nsq x) *
        Real.exp (-2 * M * x)) x := by
    intro x
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-2 * M * y))
        ((-2 * M) * Real.exp (-2 * M * x)) x := by
      have hlin : HasDerivAt (fun y : ℝ => -2 * M * y) (-2 * M) x := by
        simpa using (hasDerivAt_id x).const_mul (-2 * M)
      simpa [mul_comm] using hlin.exp
    convert (hNsq_deriv x).mul hexp using 1
    ring
  have hψ_anti : AntitoneOn ψ (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun x _ => (hψ_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hψ_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hxIcc : x ∈ Set.Icc a b := interior_subset hx
    rw [(hψ_deriv x).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    let w : ℂ := deriv f ((x : ℂ) + (t : ℂ) * I)
    have hinner : (g x).re * w.re + (g x).im * w.im ≤ ‖g x‖ * ‖w‖ := by
      have hre_eq : (g x).re * w.re + (g x).im * w.im = (starRingEnd ℂ (g x) * w).re := by
        simp [Complex.mul_re]
      rw [hre_eq]
      calc
        (starRingEnd ℂ (g x) * w).re ≤ ‖starRingEnd ℂ (g x) * w‖ := Complex.re_le_norm _
        _ = ‖g x‖ * ‖w‖ := by rw [norm_mul, Complex.norm_conj]
    have hw_le : ‖w‖ ≤ M * ‖g x‖ := by
      have hgx : g x ≠ 0 := hne x hxIcc
      have hldx := hld x hxIcc
      rw [logDeriv_apply, norm_div] at hldx
      have hpos : 0 < ‖g x‖ := norm_pos_iff.mpr hgx
      exact (div_le_iff₀ hpos).mp hldx
    rw [hNsq_eq x]
    have hprod : ‖g x‖ * ‖w‖ ≤ M * ‖g x‖ ^ 2 := by
      calc
        ‖g x‖ * ‖w‖ ≤ ‖g x‖ * (M * ‖g x‖) := mul_le_mul_of_nonneg_left hw_le (norm_nonneg _)
        _ = M * ‖g x‖ ^ 2 := by ring
    linarith
  have hba : ψ b ≤ ψ a := hψ_anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only [ψ] at hba
  rw [hNsq_eq a, hNsq_eq b] at hba
  have hsq : ‖g b‖ ^ 2 ≤ (‖g a‖ * Real.exp (M * (b - a))) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hba (Real.exp_pos (2 * M * b)).le
    have hL : ‖g b‖ ^ 2 * Real.exp (-2 * M * b) * Real.exp (2 * M * b) = ‖g b‖ ^ 2 := by
      rw [mul_assoc, ← Real.exp_add]
      have : -2 * M * b + 2 * M * b = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    have hR : ‖g a‖ ^ 2 * Real.exp (-2 * M * a) * Real.exp (2 * M * b) =
        (‖g a‖ * Real.exp (M * (b - a))) ^ 2 := by
      rw [mul_assoc, ← Real.exp_add, mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    linarith
  have hnorm : ‖g b‖ ≤ ‖g a‖ * Real.exp (M * (b - a)) := by
    have h1 : 0 ≤ ‖g b‖ := norm_nonneg _
    have h2 : 0 ≤ ‖g a‖ * Real.exp (M * (b - a)) := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    nlinarith
  have hga_pos : 0 < ‖g a‖ := norm_pos_iff.mpr (hne a ⟨le_rfl, hab⟩)
  have hgb_pos : 0 < ‖g b‖ := norm_pos_iff.mpr (hne b ⟨hab, le_rfl⟩)
  rw [norm_inv, norm_inv]
  change (‖g a‖)⁻¹ ≤ (‖g b‖)⁻¹ * Real.exp (M * (b - a))
  rw [inv_eq_one_div, inv_eq_one_div, one_div_mul_eq_div, div_le_div_iff₀ hga_pos hgb_pos, one_mul]
  rwa [mul_comm (Real.exp _)]

/-- Bound for the reciprocal of L(s, chi4) on the Siegel-Walfisz rectangle. -/
lemma inv_LFunction_chi4_rectangle_bound :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧
      ∀ {u : ℝ}, 2 ≤ u → ∀ {s : ℂ},
        1 - δ / u ≤ s.re → s.re ≤ 2 → |s.im| ≤ Real.exp u →
          DirichletCharacter.LFunction chi4Char s ≠ 0 ∧
          ‖(DirichletCharacter.LFunction chi4Char s)⁻¹‖ ≤ (1 + u / δ) * Real.exp (u / 2) := by
  obtain ⟨d₀, hd₀, hd₀4, K₀, hK₀, hstrip⟩ :=
    AnalyticNumberTheory.PrimeDistribution.siegelWalfisz_logDeriv_strip (B := 2) (by norm_num)
  let δ : ℝ := min (d₀ / 2) (1 / (4 * K₀))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_d₀ : δ ≤ d₀ := (min_le_left _ _).trans (by linarith)
  have hδ_le_eighth : δ ≤ 1 / 8 := (min_le_left _ _).trans (by linarith)
  have hδK : 2 * δ * K₀ ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (4 * K₀) := min_le_right _ _
    have h2 : δ * (4 * K₀) ≤ 1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * K₀)).mp h1
    linarith
  refine ⟨δ, hδ_pos, hδ_le_eighth, ?_⟩
  intro u hu s hre hs2 him
  have hu_pos : 0 < u := by linarith
  have h4u : ((4 : ℕ) : ℝ) ≤ u ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    norm_num
    nlinarith
  have h1 : 1 - d₀ / u ≤ 1 - δ / u := by
    have : δ / u ≤ d₀ / u := div_le_div_of_nonneg_right hδ_le_d₀ hu_pos.le
    linarith
  have hs_ne : DirichletCharacter.LFunction chi4Char s ≠ 0 :=
    (hstrip (by linarith) h4u chi4Char_ne_one (h1.trans hre) hs2 him).1
  refine ⟨hs_ne, ?_⟩
  by_cases hright : 1 + δ / u ≤ s.re
  · have hre1 : 1 < s.re := by linarith [div_pos hδ_pos hu_pos]
    have hinv := AnalyticNumberTheory.DirichletLFunctions.norm_inv_LFunction_le_one_add_inv
      chi4Char hre1
    have hrecip : 1 / (s.re - 1) ≤ u / δ := by
      rw [div_le_div_iff₀ (by linarith) hδ_pos, one_mul]
      have hsub : δ / u ≤ s.re - 1 := by linarith
      have := mul_le_mul_of_nonneg_left hsub hu_pos.le
      rw [mul_div_cancel₀ _ hu_pos.ne'] at this
      linarith
    have hexp1 : 1 ≤ Real.exp (u / 2) := Real.one_le_exp (by positivity)
    have hpos_factor : 0 ≤ 1 + u / δ := by positivity
    calc
      ‖(DirichletCharacter.LFunction chi4Char s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := hinv
      _ ≤ 1 + u / δ := by linarith
      _ = (1 + u / δ) * 1 := (mul_one _).symm
      _ ≤ (1 + u / δ) * Real.exp (u / 2) := mul_le_mul_of_nonneg_left hexp1 hpos_factor
  · push Not at hright
    let b : ℝ := 1 + δ / u
    have hb_le2 : b ≤ 2 := by
      have : δ / u ≤ 1 / 16 := by
        rw [div_le_iff₀ hu_pos]; linarith
      dsimp only [b]; linarith
    have hab : s.re ≤ b := hright.le
    have hs_eq : s = (s.re : ℂ) + (s.im : ℂ) * I := (Complex.re_add_im s).symm
    have hode := norm_inv_le_of_logDeriv_le
      (DirichletCharacter.differentiable_LFunction chi4Char_ne_one)
      hab (by positivity : 0 ≤ K₀ * u ^ 2)
      (fun x hx => by
        have hxre : 1 - d₀ / u ≤ ((x : ℂ) + (s.im : ℂ) * I).re := by
          simp; linarith [hx.1]
        have hx2 : ((x : ℂ) + (s.im : ℂ) * I).re ≤ 2 := by
          simp; linarith [hx.2]
        have hxim : |((x : ℂ) + (s.im : ℂ) * I).im| ≤ Real.exp u := by simpa using him
        exact (hstrip (by linarith) h4u chi4Char_ne_one hxre hx2 hxim).1)
      (fun x hx => by
        have hxre : 1 - d₀ / u ≤ ((x : ℂ) + (s.im : ℂ) * I).re := by
          simp; linarith [hx.1]
        have hx2 : ((x : ℂ) + (s.im : ℂ) * I).re ≤ 2 := by
          simp; linarith [hx.2]
        have hxim : |((x : ℂ) + (s.im : ℂ) * I).im| ≤ Real.exp u := by simpa using him
        exact (hstrip (by linarith) h4u chi4Char_ne_one hxre hx2 hxim).2)
    rw [← hs_eq] at hode
    have hb_inv : ‖(DirichletCharacter.LFunction chi4Char ((b : ℂ) + (s.im : ℂ) * I))⁻¹‖ ≤
        1 + u / δ := by
      have hre1 : 1 < ((b : ℂ) + (s.im : ℂ) * I).re := by
        simp [b]; positivity
      have hinv := AnalyticNumberTheory.DirichletLFunctions.norm_inv_LFunction_le_one_add_inv
        chi4Char hre1
      have hsub : ((b : ℂ) + (s.im : ℂ) * I).re - 1 = δ / u := by simp [b]
      rw [hsub, one_div_div] at hinv
      exact hinv
    have hexp_le : K₀ * u ^ 2 * (b - s.re) ≤ u / 2 := by
      have hlen : b - s.re ≤ 2 * δ / u := by
        dsimp only [b]
        rw [show 2 * δ / u = δ / u + δ / u by ring]
        linarith
      calc
        K₀ * u ^ 2 * (b - s.re) ≤ K₀ * u ^ 2 * (2 * δ / u) :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = (2 * δ * K₀) * u := by field_simp [hu_pos.ne']
        _ ≤ (1 / 2) * u := mul_le_mul_of_nonneg_right hδK hu_pos.le
        _ = u / 2 := by ring
    exact hode.trans (mul_le_mul hb_inv (Real.exp_le_exp.mpr hexp_le)
      (Real.exp_pos _).le (by positivity))

private lemma sum_inv_nat_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (1 / (n : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have hm1 : 1 ≤ m' + 1 := by omega
      have hsplit : Finset.Icc 1 (m' + 2) = insert (m' + 2) (Finset.Icc 1 (m' + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hlog_step : 1 / ((m' + 2 : ℕ) : ℝ) ≤
          Real.log ((m' + 2 : ℕ) : ℝ) - Real.log ((m' + 1 : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ) := by positivity
        have h1 := Real.one_sub_inv_le_log_of_pos hpos
        rw [inv_div, Real.log_div (by positivity) (by positivity)] at h1
        have heq : 1 - ((m' + 1 : ℕ) : ℝ) / ((m' + 2 : ℕ) : ℝ) = 1 / ((m' + 2 : ℕ) : ℝ) := by
          push_cast
          field_simp
          ring
        linarith
      linarith [ih hm1]

private lemma sum_near_half_integer_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 (2 * N + 1), (1 / |((N : ℝ) + 1 / 2) - (n : ℝ)|) ≤
      4 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
  have hsplit : Finset.Icc 1 (2 * N + 1) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N + 1)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft : ∑ n ∈ Finset.Icc 1 N, (1 / |((N : ℝ) + 1 / 2) - (n : ℝ)|) ≤
      2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, (1 / |((N : ℝ) + 1 / 2) - (n : ℝ)|) ≤
        ∑ n ∈ Finset.Icc 1 N, (2 / ((N + 1 - n : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' := Finset.mem_Icc.mp hn
      have hn_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn'.2
      have hpos : (0 : ℝ) < ((N : ℝ) + 1 / 2) - (n : ℝ) := by linarith
      have hden_pos : (0 : ℝ) < ((N + 1 - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1 - n)
      rw [abs_of_pos hpos, div_le_div_iff₀ hpos hden_pos]
      have hcast : ((N + 1 - n : ℕ) : ℝ) = (N : ℝ) + 1 - (n : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      linarith
    have h2 : ∑ n ∈ Finset.Icc 1 N, (2 / ((N + 1 - n : ℕ) : ℝ)) =
        2 * ∑ j ∈ Finset.Icc 1 N, (1 / (j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun n => N + 1 - n) (fun j => N + 1 - j) ?_ ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; omega
      · intro n _; ring
    have hlog : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast Nat.le_succ N)
    linarith [h1, h2, sum_inv_nat_le_one_add_log N hN]
  have hright : ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (1 / |((N : ℝ) + 1 / 2) - (n : ℝ)|) ≤
      2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
    have h1 : ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (1 / |((N : ℝ) + 1 / 2) - (n : ℝ)|) ≤
        ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (2 / ((n - N : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' := Finset.mem_Icc.mp hn
      have hn_ge : (N : ℝ) + 1 ≤ (n : ℝ) := by
        have : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'.1
        push_cast at this; linarith
      have hneg : ((N : ℝ) + 1 / 2) - (n : ℝ) < 0 := by linarith
      have hden_pos : (0 : ℝ) < ((n - N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - N)
      rw [abs_of_neg hneg, div_le_div_iff₀ (by linarith) hden_pos]
      have hcast : ((n - N : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      linarith
    have h2 : ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (2 / ((n - N : ℕ) : ℝ)) =
        2 * ∑ j ∈ Finset.Icc 1 (N + 1), (1 / (j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun n => n - N) (fun j => j + N) ?_ ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; omega
      · intro n _; ring
    linarith [h1, h2, sum_inv_nat_le_one_add_log (N + 1) (by omega)]
  linarith

private lemma tsum_inv_rpow_le {c : ℝ} (hc : 1 < c) :
    ∑' n : ℕ, (if n = 0 then (0 : ℝ) else ((n : ℝ) ^ c)⁻¹) ≤ 1 + 1 / (c - 1) := by
  have hsumm : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) ^ c)⁻¹) := by
    refine (Real.summable_nat_rpow_inv.mpr hc).of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by
        by_cases hn : n = 0
        · simp [hn]; positivity
        · simp [hn])
  refine hsumm.tsum_le_of_sum_range_le ?_
  intro M
  cases M with
  | zero => simp; positivity
  | succ m =>
    have hsplit : ∑ n ∈ Finset.range (m + 1), (if n = 0 then (0 : ℝ) else ((n : ℝ) ^ c)⁻¹) =
        ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) ^ c)⁻¹ := by
      rw [Finset.sum_range_succ']
      simp
    rw [hsplit]
    cases m with
    | zero => simp; positivity
    | succ m' =>
      rw [Finset.sum_range_succ']
      simp only [zero_add, Nat.cast_one, Real.one_rpow, inv_one]
      have hstep : ∀ k : ℕ, (((k + 2 : ℕ) : ℝ) ^ c)⁻¹ ≤
          (((k + 1 : ℕ) : ℝ) ^ (1 - c) - ((k + 2 : ℕ) : ℝ) ^ (1 - c)) / (c - 1) := by
        intro k
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
        have hmono : ∀ t ∈ Set.uIcc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ),
            ((k + 2 : ℕ) : ℝ) ^ (-c) ≤ t ^ (-c) := by
          intro t ht
          rw [Set.uIcc_of_le hle] at ht
          have ht_pos : 0 < t := hk1.trans_le ht.1
          rw [Real.rpow_neg hk2.le, Real.rpow_neg ht_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos c)
            (Real.rpow_le_rpow ht_pos.le ht.2 (by linarith))
        have hint_val : ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), t ^ (-c) =
            (((k + 1 : ℕ) : ℝ) ^ (1 - c) - ((k + 2 : ℕ) : ℝ) ^ (1 - c)) / (c - 1) := by
          rw [integral_rpow (Or.inr ⟨by linarith, fun h0 => by
            rw [Set.uIcc_of_le hle] at h0; linarith [h0.1]⟩)]
          have heq : -c + 1 = 1 - c := by ring
          rw [heq]
          have hne : c - 1 ≠ 0 := by linarith
          have hne' : 1 - c ≠ 0 := by linarith
          field_simp [hne, hne']
          ring
        have hint_cont : ContinuousOn (fun t : ℝ => t ^ (-c))
            (Set.uIcc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)) := by
          refine ContinuousOn.rpow_const (continuousOn_id) fun t ht => Or.inl ?_
          rw [Set.uIcc_of_le hle] at ht
          linarith [ht.1]
        have hbound :
            (∫ _t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), ((k + 2 : ℕ) : ℝ) ^ (-c)) ≤
            (∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), t ^ (-c)) :=
          intervalIntegral.integral_mono_on hle
            continuousOn_const.intervalIntegrable
            hint_cont.intervalIntegrable (fun t ht => hmono t (by rwa [Set.uIcc_of_le hle]))
        rw [intervalIntegral.integral_const, smul_eq_mul, hint_val] at hbound
        have hlen : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [hlen, one_mul, Real.rpow_neg hk2.le] at hbound
        exact hbound
      have hsum_le : ∑ k ∈ Finset.range m', (((k + 2 : ℕ) : ℝ) ^ c)⁻¹ ≤
          (1 - ((m' + 1 : ℕ) : ℝ) ^ (1 - c)) / (c - 1) := by
        calc
          ∑ k ∈ Finset.range m', (((k + 2 : ℕ) : ℝ) ^ c)⁻¹
            ≤ ∑ k ∈ Finset.range m',
                (((k + 1 : ℕ) : ℝ) ^ (1 - c) - ((k + 2 : ℕ) : ℝ) ^ (1 - c)) / (c - 1) :=
              Finset.sum_le_sum fun k _ => hstep k
          _ = (∑ k ∈ Finset.range m',
                (((k + 1 : ℕ) : ℝ) ^ (1 - c) - ((k + 2 : ℕ) : ℝ) ^ (1 - c))) / (c - 1) := by
              rw [Finset.sum_div]
          _ = (1 - ((m' + 1 : ℕ) : ℝ) ^ (1 - c)) / (c - 1) := by
              have htel := Finset.sum_range_sub'
                (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (1 - c)) m'
              simp only [zero_add, Nat.cast_one, Real.one_rpow] at htel
              rw [htel]
      have hpos_rpow : 0 ≤ ((m' + 1 : ℕ) : ℝ) ^ (1 - c) := Real.rpow_nonneg (by positivity) _
      have hdiv_le : (1 - ((m' + 1 : ℕ) : ℝ) ^ (1 - c)) / (c - 1) ≤ 1 / (c - 1) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith

private lemma sq_le_four_mul_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 2 ≤ 4 * Real.exp y := by
  have h1 : y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
  have h2 : (y / 2) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 := by nlinarith
  rw [← Real.exp_nat_mul] at h2
  have h3 : (2 : ℕ) * (y / 2) = y := by push_cast; ring
  rw [h3] at h2
  linarith

section


private lemma LSeriesSummable_chi4_mul_mu {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => chi4Char n * ((μ n : ℤ) : ℂ)) s := by
  have hmul := DirichletCharacter.LSeriesSummable_mul chi4Char
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  exact hmul.congr fun n => by
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · simp [LSeries.term, hn]

private lemma LSeries_chi4_mul_mu_eq_inv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => chi4Char n * ((μ n : ℤ) : ℂ)) s =
      (DirichletCharacter.LFunction chi4Char s)⁻¹ := by
  rw [DirichletCharacter.LFunction_eq_LSeries chi4Char hs]
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one chi4Char hs
  have hcongr : LSeries (fun n : ℕ => chi4Char n * ((μ n : ℤ) : ℂ)) s =
      LSeries ((fun idxNat : ℕ => (chi4Char idxNat : ℂ)) * (fun idxNat : ℕ => ((μ : ArithmeticFunction ℤ) idxNat : ℂ))) s :=
    LSeries_congr (fun {n} _ => by simp) s
  rw [hcongr]
  exact eq_inv_of_mul_eq_one_right hmul

end

set_option maxHeartbeats 800000 in
/-- Main twisted Moebius cancellation theorem for chi4. -/
theorem twisted_moebius_chi4_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, 2 ≤ N →
        |∑ n ∈ Finset.Icc 1 N, (chi4Int n : ℝ) * ((μ n : ℤ) : ℝ)| ≤
          C * (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := by
  obtain ⟨δ, hδ_pos, hδ_le8, hrect⟩ := inv_LFunction_chi4_rectangle_bound
  let c₀ : ℝ := Real.sqrt δ / 4
  have hc₀_pos : 0 < c₀ := by positivity
  -- Threshold so that log(N + 1/2) >= max 16 (4 / δ)
  let L0 : ℝ := max 16 (4 / δ)
  let N1 : ℕ := Nat.ceil (Real.exp L0) + 2
  -- Explicit constant for large N >= N1
  let K_vert : ℝ := (Real.sqrt 2 / Real.pi) * (200 / δ + 200)
  let K_horiz : ℝ := (2 * Real.exp 1 / Real.pi) * (10 + 16 / δ)
  let K_tail1 : ℝ := (Real.exp 1 / (Real.pi * Real.log 2)) * (1 + 64 / δ)
  let K_tail2 : ℝ := (32 / Real.pi) * (1 + Real.log 2 + 64 / δ)
  let C_large : ℝ := 2 * (K_vert + K_horiz + K_tail1 + K_tail2)
  let C : ℝ := max C_large (Real.exp (c₀ * Real.sqrt (Real.log (N1 : ℝ))))
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  refine ⟨C, hC_pos, c₀, hc₀_pos, ?_⟩
  intro N hN2
  -- Rewrite real sum as norm of complex sum of a(n) = chi4Char n * mu n
  let a : ℕ → ℂ := fun n => chi4Char n * ((μ n : ℤ) : ℂ)
  have hsum_eq :
      |∑ n ∈ Finset.Icc 1 N, (chi4Int n : ℝ) * ((μ n : ℤ) : ℝ)| =
      ‖∑ n ∈ Finset.Icc 1 N, a n‖ := by
    have hcoe : (∑ n ∈ Finset.Icc 1 N, a n) =
        ((∑ n ∈ Finset.Icc 1 N, (chi4Int n : ℝ) * ((μ n : ℤ) : ℝ) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [a]
      rw [chi4Char_natCast]
    rw [hcoe, Complex.norm_real, Real.norm_eq_abs]
  rw [hsum_eq]
  have ha_norm : ∀ n : ℕ, ‖a n‖ ≤ 1 := by
    intro n
    dsimp only [a]
    rw [norm_mul]
    have h1 : ‖chi4Char n‖ ≤ 1 := chi4Char.norm_le_one n
    have h2 : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    nlinarith [norm_nonneg (chi4Char n), norm_nonneg ((μ n : ℤ) : ℂ)]
  by_cases hsmall : N < N1
  · have htriv : ‖∑ n ∈ Finset.Icc 1 N, a n‖ ≤ (N : ℝ) := by
      calc
        ‖∑ n ∈ Finset.Icc 1 N, a n‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun n _ => ha_norm n
        _ = (N : ℝ) := by simp
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (N1 : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hsmall.le)
    have hsq_le : Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt (Real.log (N1 : ℝ)) :=
      Real.sqrt_le_sqrt hlog_le
    have hC_ge : Real.exp (c₀ * Real.sqrt (Real.log (N : ℝ))) ≤ C :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq_le hc₀_pos.le)).trans (le_max_right _ _)
    have hprod : 1 ≤ C * Real.exp (-c₀ * Real.sqrt (Real.log (N : ℝ))) := by
      rw [neg_mul, Real.exp_neg]
      have hmul := mul_le_mul_of_nonneg_right hC_ge
        (inv_pos.mpr (Real.exp_pos (c₀ * Real.sqrt (Real.log (N : ℝ))))).le
      rwa [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by positivity
    calc
      ‖∑ n ∈ Finset.Icc 1 N, a n‖ ≤ (N : ℝ) := htriv
      _ = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N : ℝ) * (C * Real.exp (-c₀ * Real.sqrt (Real.log (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left hprod hN_nn
      _ = C * (N : ℝ) * Real.exp (-c₀ * Real.sqrt (Real.log (N : ℝ))) := by ring
  · push Not at hsmall
    let x : ℝ := (N : ℝ) + 1 / 2
    have hx_ge_N : (N : ℝ) ≤ x := by dsimp [x]; linarith
    have hx_le_2N : x ≤ 2 * (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      dsimp [x]; linarith
    have hx_ge_exp : Real.exp L0 ≤ x := by
      have hN1_ge : Real.exp L0 ≤ (N1 : ℝ) := by
        have h1 : Real.exp L0 ≤ (Nat.ceil (Real.exp L0) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (Real.exp L0) : ℝ) ≤ (N1 : ℝ) := by dsimp [N1]; push_cast; linarith
        linarith
      exact hN1_ge.trans ((by exact_mod_cast hsmall : (N1 : ℝ) ≤ (N : ℝ)).trans hx_ge_N)
    have hx1 : 1 ≤ x := (Real.one_le_exp (by dsimp [L0]; positivity)).trans hx_ge_exp
    have hx_pos : 0 < x := by linarith
    have hlogx_ge : L0 ≤ Real.log x := by
      rw [← Real.log_exp L0]
      exact Real.log_le_log (Real.exp_pos L0) hx_ge_exp
    have hlogx_16 : 16 ≤ Real.log x := (le_max_left _ _).trans hlogx_ge
    have hlogx_pos : 0 < Real.log x := by linarith
    have hδlog : 4 ≤ δ * Real.log x := by
      have h1 : 4 / δ ≤ Real.log x := (le_max_right _ _).trans hlogx_ge
      have := mul_le_mul_of_nonneg_left h1 hδ_pos.le
      rwa [mul_div_cancel₀ _ hδ_pos.ne'] at this
    let u : ℝ := Real.sqrt (δ * Real.log x)
    have hu_sq : u ^ 2 = δ * Real.log x := Real.sq_sqrt (by positivity)
    have hu2 : 2 ≤ u := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    have hu_pos : 0 < u := by linarith
    have hlogx_eq : Real.log x = u ^ 2 / δ := by
      rw [hu_sq, mul_div_cancel_left₀ _ hδ_pos.ne']
    let σ₀ : ℝ := 1 - δ / u
    let c : ℝ := 1 + 1 / Real.log x
    let T : ℝ := Real.exp u
    have hσ₀_ge : 1 / 2 ≤ σ₀ := by
      have : δ / u ≤ 1 / 16 := by rw [div_le_iff₀ hu_pos]; linarith
      dsimp only [σ₀]; linarith
    have hσ₀_pos : 0 < σ₀ := by linarith
    have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
    have hc_le2 : c ≤ 2 := by
      have : 1 / Real.log x ≤ 1 := (div_le_one hlogx_pos).mpr (by linarith)
      dsimp only [c]; linarith
    have hσc : σ₀ ≤ c := by dsimp only [σ₀, c]; linarith [div_pos hδ_pos hu_pos]
    have hT_pos : 0 < T := Real.exp_pos u
    -- Summability and identity LSeries a s = (LFunction chi4Char s)⁻¹ for Re s > 1
    have ha_summ : LSeriesSummable a (c : ℂ) :=
      LSeriesSummable_chi4_mul_mu (by simpa using hc_gt1)
    have hLSeries_inv : ∀ s : ℂ, 1 < s.re →
        LSeries a s = (DirichletCharacter.LFunction chi4Char s)⁻¹ :=
      fun _ hs => LSeries_chi4_mul_mu_eq_inv hs
    -- Apply rectangle shift with F(s) = (LFunction chi4Char s)⁻¹
    let B : ℝ := (1 + u / δ) * Real.exp (u / 2)
    have hB_nn : 0 ≤ B := by positivity
    have hF_rect : ∀ s ∈ Set.Icc σ₀ c ×ℂ Set.Icc (-T) T,
        DirichletCharacter.LFunction chi4Char s ≠ 0 ∧
        ‖(DirichletCharacter.LFunction chi4Char s)⁻¹‖ ≤ B := by
      intro s hs
      have hsre1 : 1 - δ / u ≤ s.re := hs.1.1
      have hsre2 : s.re ≤ 2 := hs.1.2.trans hc_le2
      have hsim : |s.im| ≤ Real.exp u := abs_le.mpr hs.2
      exact hrect hu2 hsre1 hsre2 hsim
    have hF_diff : DifferentiableOn ℂ (fun s => (DirichletCharacter.LFunction chi4Char s)⁻¹)
        (Set.Icc σ₀ c ×ℂ Set.Icc (-T) T) :=
      (DirichletCharacter.differentiable_LFunction chi4Char_ne_one).differentiableOn.inv
        (fun s hs => (hF_rect s hs).1)
    have hcontour := AnalyticNumberTheory.DirichletSeries.norm_dirichletContourIntegral_le_of_rectangle
      (a := a) (F := fun s => (DirichletCharacter.LFunction chi4Char s)⁻¹)
      hx1 hσ₀_pos hσc hT_pos hB_nn hB_nn hF_diff
      (fun t => hLSeries_inv ((c : ℂ) + (t : ℂ) * I) (by simpa using hc_gt1))
      (fun t ht => (hF_rect _ ⟨⟨by simp, by simpa using hσc⟩, by simpa using ht⟩).2)
      (fun r hr => (hF_rect _ ⟨by simpa using hr, ⟨by simp; linarith, by simp⟩⟩).2)
      (fun r hr => (hF_rect _ ⟨by simpa using hr, ⟨by simp, by simp; linarith⟩⟩).2)
    -- Apply truncated Perron at half-integer x = N + 1/2
    have hperron := AnalyticNumberTheory.DirichletSeries.perron_truncated_explicit
      (a := a) (x := x) (c := c) (T := T) hx_pos (by linarith) hT_pos ha_summ
    have hfl : ⌊x⌋₊ = N := by
      rw [Nat.floor_eq_iff hx_pos.le]; dsimp [x]; constructor <;> linarith
    have hfl2 : ⌊2 * x⌋₊ = 2 * N + 1 := by
      have h2x : 2 * x = ((2 * N + 1 : ℕ) : ℝ) := by dsimp [x]; push_cast; ring
      rw [h2x, Nat.floor_natCast]
    have hx_nonint : ∀ n : ℕ, (n : ℝ) ≠ x := by
      intro n h
      dsimp [x] at h
      rcases le_or_gt n N with hn | hn
      · have hle : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
        linarith
      · have hge : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast at hge
        linarith
    have hhit0 : (∑ n ∈ Finset.Icc 1 (2 * N + 1),
        if (n : ℝ) = x then ‖a n‖ * (1 / 2 + c / (Real.pi * T)) else 0) = 0 :=
      Finset.sum_eq_zero fun n _ => ite_eq_right (hx_nonint n)
    rw [hfl, hfl2, hhit0, add_zero] at hperron
    -- Triangle inequality
    have htri : ‖∑ n ∈ Finset.Icc 1 N, a n‖ ≤
        ‖AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral a x c T‖ +
        ‖AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral a x c T -
          ∑ n ∈ Finset.Icc 1 N, a n‖ := by
      have hid : ∑ n ∈ Finset.Icc 1 N, a n =
          AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral a x c T -
          (AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral a x c T -
            ∑ n ∈ Finset.Icc 1 N, a n) := by ring
      calc
        ‖∑ n ∈ Finset.Icc 1 N, a n‖
          = ‖AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral a x c T -
              (AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral a x c T -
                ∑ n ∈ Finset.Icc 1 N, a n)‖ := by rw [← hid]
        _ ≤ _ := norm_sub_le _ _
    -- Key powers of x and exponential absorption helpers
    have hx_pow_c : x ^ c = Real.exp 1 * x := by
      rw [Real.rpow_def_of_pos hx_pos]
      have hexp : Real.log x * c = Real.log x + 1 := by
        dsimp only [c]; field_simp [hlogx_pos.ne']
      rw [hexp, Real.exp_add, Real.exp_log hx_pos, mul_comm]
    have hx_pow_σ : x ^ σ₀ = x * Real.exp (-u) := by
      rw [Real.rpow_def_of_pos hx_pos]
      have hexp : Real.log x * σ₀ = Real.log x - u := by
        dsimp only [σ₀]
        rw [hlogx_eq]
        field_simp [hδ_pos.ne', hu_pos.ne']
      rw [hexp, sub_eq_add_neg, Real.exp_add, Real.exp_log hx_pos]
    have hu_exp : u ≤ 4 * Real.exp (u / 4) := by
      have := Real.add_one_le_exp (u / 4)
      linarith
    have hu2_exp : u ^ 2 ≤ 64 * Real.exp (u / 4) := by
      have h := sq_le_four_mul_exp (by positivity : 0 ≤ u / 4)
      nlinarith
    have hexp_half : Real.exp (u / 2) * Real.exp (-u) = Real.exp (-u / 4) * Real.exp (-u / 4) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hinv_exp : Real.exp (u / 4) * Real.exp (-u / 4) = 1 := by
      rw [← Real.exp_add, show u / 4 + -u / 4 = 0 by ring, Real.exp_zero]
    -- Bound Term 1 (left vertical)
    have hTerm1 : (Real.sqrt 2 / Real.pi) * B * x ^ σ₀ * Real.log (1 + T / σ₀) ≤
        K_vert * x * Real.exp (-u / 4) := by
      have hlogT : Real.log (1 + T / σ₀) ≤ 2 * u := by
        have h1 : 1 + T / σ₀ ≤ 3 * Real.exp u := by
          have hTσ : T / σ₀ ≤ 2 * Real.exp u := by
            dsimp only [T]
            rw [div_le_iff₀ hσ₀_pos]
            nlinarith [Real.exp_pos u]
          have h1e : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu_pos.le
          linarith
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by norm_num) (Real.exp_pos u).ne', Real.log_exp] at h2
        have hlog3 : Real.log 3 ≤ 2 := by
          have : (3 : ℝ) ≤ Real.exp 2 := by
            have := Real.add_one_le_exp (2 : ℝ); linarith
          have := Real.log_le_log (by norm_num) this
          rwa [Real.log_exp] at this
        linarith
      have hpoly : (1 + u / δ) * (2 * u) ≤ (200 / δ + 200) * Real.exp (u / 4) := by
        have h1 : (1 + u / δ) * (2 * u) = 2 * u + (2 / δ) * u ^ 2 := by ring
        rw [h1]
        have h2 : 2 * u ≤ 8 * Real.exp (u / 4) := by linarith
        have h3 : (2 / δ) * u ^ 2 ≤ (128 / δ) * Real.exp (u / 4) := by
          have := mul_le_mul_of_nonneg_left hu2_exp (by positivity : 0 ≤ 2 / δ)
          linarith [show (2 / δ) * (64 * Real.exp (u / 4)) = (128 / δ) * Real.exp (u / 4) by ring]
        have h4 : (128 / δ) * Real.exp (u / 4) ≤ (200 / δ) * Real.exp (u / 4) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hδ_pos.le)
            (Real.exp_pos _).le
        linarith [Real.exp_pos (u / 4)]
      calc
        (Real.sqrt 2 / Real.pi) * B * x ^ σ₀ * Real.log (1 + T / σ₀)
          ≤ (Real.sqrt 2 / Real.pi) * ((1 + u / δ) * Real.exp (u / 2)) *
              (x * Real.exp (-u)) * (2 * u) := by
            rw [hx_pow_σ]
            exact mul_le_mul_of_nonneg_left hlogT (by positivity)
        _ = (Real.sqrt 2 / Real.pi) * ((1 + u / δ) * (2 * u)) *
              (Real.exp (u / 2) * Real.exp (-u)) * x := by ring
        _ ≤ (Real.sqrt 2 / Real.pi) * ((200 / δ + 200) * Real.exp (u / 4)) *
              (Real.exp (-u / 4) * Real.exp (-u / 4)) * x := by
            rw [hexp_half]
            gcongr
        _ = (Real.sqrt 2 / Real.pi) * (200 / δ + 200) *
              (Real.exp (u / 4) * Real.exp (-u / 4)) * x * Real.exp (-u / 4) := by ring
        _ = K_vert * x * Real.exp (-u / 4) := by
            rw [hinv_exp, mul_one]
    -- Bound Term 2 (horizontal)
    have hTerm2 : ((c - σ₀) / (Real.pi * T)) * B * x ^ c ≤ K_horiz * x * Real.exp (-u / 4) := by
      have hcσ : c - σ₀ ≤ 2 := by linarith
      have h1u : 1 + u / δ ≤ (10 + 16 / δ) * Real.exp (u / 4) := by
        have h1e : 1 ≤ Real.exp (u / 4) := Real.one_le_exp (by positivity)
        have huδ : u / δ ≤ (4 / δ) * Real.exp (u / 4) := by
          rw [div_le_iff₀ hδ_pos]
          have : (4 / δ) * Real.exp (u / 4) * δ = 4 * Real.exp (u / 4) := by
            field_simp [hδ_pos.ne']
          linarith
        have huδ2 : (4 / δ) * Real.exp (u / 4) ≤ (16 / δ) * Real.exp (u / 4) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hδ_pos.le)
            (Real.exp_pos _).le
        linarith [Real.exp_pos (u / 4)]
      have hdivT : Real.exp (u / 2) / T = Real.exp (-u / 4) * Real.exp (-u / 4) := by
        dsimp only [T]
        rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring
      calc
        ((c - σ₀) / (Real.pi * T)) * B * x ^ c
          ≤ (2 / (Real.pi * T)) * B * (Real.exp 1 * x) := by
            rw [hx_pow_c]
            gcongr
        _ = (2 * Real.exp 1 / Real.pi) * (1 + u / δ) * (Real.exp (u / 2) / T) * x := by
            dsimp only [B]; ring
        _ ≤ (2 * Real.exp 1 / Real.pi) * ((10 + 16 / δ) * Real.exp (u / 4)) *
              (Real.exp (-u / 4) * Real.exp (-u / 4)) * x := by
            rw [hdivT]
            gcongr
        _ = (2 * Real.exp 1 / Real.pi) * (10 + 16 / δ) *
              (Real.exp (u / 4) * Real.exp (-u / 4)) * x * Real.exp (-u / 4) := by ring
        _ = K_horiz * x * Real.exp (-u / 4) := by rw [hinv_exp, mul_one]
    -- Bound Term 3 (Perron LSeries tail)
    have hTerm3 : (x ^ c / (Real.pi * T * Real.log 2)) *
        ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ ≤ K_tail1 * x * Real.exp (-u / 4) := by
      have htsum_le : ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ ≤ 1 + Real.log x := by
        have h1 : ∀ n : ℕ, ‖LSeries.term a (c : ℂ) n‖ ≤
            if n = 0 then (0 : ℝ) else ((n : ℝ) ^ c)⁻¹ := by
          intro n
          by_cases hn : n = 0
          · simp [hn, LSeries.term]
          · simp only [hn, ↓reduceIte, LSeries.term, norm_div]
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
            have hnorm_pow : ‖((n : ℂ) ^ (c : ℂ))‖ = (n : ℝ) ^ c := by
              rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]; simp
            rw [hnorm_pow, div_eq_mul_inv]
            exact mul_le_of_le_one_left (by positivity) (ha_norm n)
        have hsumm_rhs : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) ^ c)⁻¹) :=
          (Real.summable_nat_rpow_inv.mpr hc_gt1).of_nonneg_of_le
            (fun n => by split_ifs <;> positivity)
            (fun n => by
              by_cases hn : n = 0
              · simp [hn]; positivity
              · simp [hn])
        have hle := Summable.tsum_le_tsum h1 ha_summ.norm hsumm_rhs
        have hcsub : 1 / (c - 1) = Real.log x := by
          dsimp only [c]; rw [add_sub_cancel_left, one_div_one_div]
        exact hle.trans (hcsub ▸ tsum_inv_rpow_le hc_gt1)
      have h1log : 1 + Real.log x ≤ (1 + 64 / δ) * Real.exp (u / 4) := by
        rw [hlogx_eq]
        have h1e : 1 ≤ Real.exp (u / 4) := Real.one_le_exp (by positivity)
        have hu2δ : u ^ 2 / δ ≤ (64 / δ) * Real.exp (u / 4) := by
          rw [div_le_iff₀ hδ_pos]
          have : (64 / δ) * Real.exp (u / 4) * δ = 64 * Real.exp (u / 4) := by
            field_simp [hδ_pos.ne']
          linarith
        linarith
      have hTinv : (1 : ℝ) / T ≤ Real.exp (-u / 4) * Real.exp (-u / 4) := by
        dsimp only [T]
        rw [one_div, ← Real.exp_neg, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      calc
        (x ^ c / (Real.pi * T * Real.log 2)) * ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖
          ≤ (Real.exp 1 * x / (Real.pi * T * Real.log 2)) * (1 + Real.log x) := by
            rw [hx_pow_c]; gcongr
        _ = (Real.exp 1 / (Real.pi * Real.log 2)) * (1 + Real.log x) * (1 / T) * x := by ring
        _ ≤ (Real.exp 1 / (Real.pi * Real.log 2)) * ((1 + 64 / δ) * Real.exp (u / 4)) *
              (Real.exp (-u / 4) * Real.exp (-u / 4)) * x := by
            gcongr
        _ = (Real.exp 1 / (Real.pi * Real.log 2)) * (1 + 64 / δ) *
              (Real.exp (u / 4) * Real.exp (-u / 4)) * x * Real.exp (-u / 4) := by ring
        _ = K_tail1 * x * Real.exp (-u / 4) := by rw [hinv_exp, mul_one]
    -- Bound Term 4 (Perron near-sum)
    have hTerm4 :
        (∑ n ∈ Finset.Icc 1 (2 * N + 1),
          if x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≠ x then
            ‖a n‖ * (2 ^ c * (2 * x) / (Real.pi * T * |x - (n : ℝ)|))
          else 0) ≤ K_tail2 * x * Real.exp (-u / 4) := by
      have h2c : (2 : ℝ) ^ c ≤ 4 := by
        calc
          (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc_le2
          _ = 4 := by norm_num
      have hsum_near :
          (∑ n ∈ Finset.Icc 1 (2 * N + 1),
            if x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≠ x then
              ‖a n‖ * (2 ^ c * (2 * x) / (Real.pi * T * |x - (n : ℝ)|))
            else 0) ≤
          (8 * x / (Real.pi * T)) * ∑ n ∈ Finset.Icc 1 (2 * N + 1), (1 / |x - (n : ℝ)|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        split_ifs with hcond
        · have hdist_pos : 0 < |x - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hcond.2.symm)
          calc
            ‖a n‖ * (2 ^ c * (2 * x) / (Real.pi * T * |x - (n : ℝ)|))
              ≤ 1 * (4 * (2 * x) / (Real.pi * T * |x - (n : ℝ)|)) := by
                refine mul_le_mul (ha_norm n) ?_ (by positivity) zero_le_one
                gcongr
            _ = (8 * x / (Real.pi * T)) * (1 / |x - (n : ℝ)|) := by ring
        · positivity
      have hlogN1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log x := by
        have hle : ((N + 1 : ℕ) : ℝ) ≤ 2 * x := by dsimp [x]; push_cast; linarith
        have h := Real.log_le_log (by positivity) hle
        rwa [Real.log_mul (by norm_num) hx_pos.ne'] at h
      have hnear_bound : ∑ n ∈ Finset.Icc 1 (2 * N + 1), (1 / |x - (n : ℝ)|) ≤
          4 * (1 + Real.log 2 + Real.log x) := by
        have h := sum_near_half_integer_le N (by omega)
        dsimp only [x]
        linarith
      have h1log2 : 1 + Real.log 2 + Real.log x ≤ (1 + Real.log 2 + 64 / δ) * Real.exp (u / 4) := by
        rw [hlogx_eq]
        have h1e : 1 ≤ Real.exp (u / 4) := Real.one_le_exp (by positivity)
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hu2δ : u ^ 2 / δ ≤ (64 / δ) * Real.exp (u / 4) := by
          rw [div_le_iff₀ hδ_pos]
          have : (64 / δ) * Real.exp (u / 4) * δ = 64 * Real.exp (u / 4) := by
            field_simp [hδ_pos.ne']
          linarith
        nlinarith
      have hTinv : (1 : ℝ) / T ≤ Real.exp (-u / 4) * Real.exp (-u / 4) := by
        dsimp only [T]
        rw [one_div, ← Real.exp_neg, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        _ ≤ (8 * x / (Real.pi * T)) * (4 * (1 + Real.log 2 + Real.log x)) :=
          hsum_near.trans (mul_le_mul_of_nonneg_left hnear_bound (by positivity))
        _ = (32 / Real.pi) * (1 + Real.log 2 + Real.log x) * (1 / T) * x := by ring
        _ ≤ (32 / Real.pi) * ((1 + Real.log 2 + 64 / δ) * Real.exp (u / 4)) *
              (Real.exp (-u / 4) * Real.exp (-u / 4)) * x := by gcongr
        _ = (32 / Real.pi) * (1 + Real.log 2 + 64 / δ) *
              (Real.exp (u / 4) * Real.exp (-u / 4)) * x * Real.exp (-u / 4) := by ring
        _ = K_tail2 * x * Real.exp (-u / 4) := by rw [hinv_exp, mul_one]
    -- Combine all 4 bounds and switch from x to N
    have htotal : ‖∑ n ∈ Finset.Icc 1 N, a n‖ ≤
        (K_vert + K_horiz + K_tail1 + K_tail2) * x * Real.exp (-u / 4) := by
      linarith
    have hu_ge_cN : c₀ * Real.sqrt (Real.log (N : ℝ)) ≤ u / 4 := by
      have hlog_mono : Real.log (N : ℝ) ≤ Real.log x :=
        Real.log_le_log (by positivity) hx_ge_N
      have hsq : Real.sqrt (δ * Real.log (N : ℝ)) ≤ u :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_mono hδ_pos.le)
      rw [Real.sqrt_mul hδ_pos.le] at hsq
      dsimp only [c₀]
      linarith
    have hexp_mono : Real.exp (-u / 4) ≤ Real.exp (-c₀ * Real.sqrt (Real.log (N : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hKsum_nn : 0 ≤ K_vert + K_horiz + K_tail1 + K_tail2 := by
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      dsimp only [K_vert, K_horiz, K_tail1, K_tail2]
      positivity
    have hC_ge_large : C_large ≤ C := le_max_left _ _
    calc
      ‖∑ n ∈ Finset.Icc 1 N, a n‖
        ≤ (K_vert + K_horiz + K_tail1 + K_tail2) * x * Real.exp (-u / 4) := htotal
      _ ≤ (K_vert + K_horiz + K_tail1 + K_tail2) * (2 * (N : ℝ)) *
            Real.exp (-c₀ * Real.sqrt (Real.log (N : ℝ))) := by
          gcongr
      _ = C_large * (N : ℝ) * Real.exp (-c₀ * Real.sqrt (Real.log (N : ℝ))) := by
          dsimp only [C_large]; ring
      _ ≤ C * (N : ℝ) * Real.exp (-c₀ * Real.sqrt (Real.log (N : ℝ))) := by gcongr

end SunLargeProj
