import Mathlib
import Conjectures.Goldbach.AtgWheelAssembly
import Conjectures.Goldbach.AtgWheelTail
import Conjectures.Goldbach.AtgQuarterMixedSaving
import Conjectures.Goldbach.AtgOriginResidualSaving
import Conjectures.Goldbach.AtgResidualMajor
import Conjectures.Goldbach.AtgRestoreLogs

theorem Conjectures.Goldbach.RedFlatPairStrength : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  let raw (x : ℕ) := err x / l x
  let flat (n : ℕ) := l n ^ 2 * ∫ t in r₀ n..(1/4:ℝ),
    @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n raw raw t)
  let S (n : ℕ) := (Finset.Icc 3 (n-3)).filter fun x => x.Prime ∧ (n-x).Prime
  let G (n : ℕ) := ∑ x ∈ S n, l x * l (n-x)
  let F (n : ℕ) (f g : ℕ → ℝ) := ∫ t in (0:ℝ)..(1/4:ℝ), J n f g t
  let O (n : ℕ) := ∫ t in (0:ℝ)..r₀ n, J n err err t
  let K (n : ℕ) := F n model model + 2*F n model err + O n + (arc n err err - cutArc n)
  exact (Ev fun n => -(9/100:ℝ)*n ≤ flat n) → Ev fun n => (3/5:ℝ)*n ≤ G n) := by
  classical
  intro Ev l pr model err wave J r₀ arc major minor cutArc raw flat S G F O K hflat
  obtain ⟨N0, _, hN0⟩ := Conjectures.Goldbach.AtgRestoreLogs
  obtain ⟨N1, hN1_40, hN1⟩ := Conjectures.Goldbach.AtgQuarterMixedSaving (1 / 10000 : ℝ) (by norm_num)
  obtain ⟨N2, _, hN2⟩ := Conjectures.Goldbach.AtgOriginResidualSaving (1 / 10000 : ℝ) (by norm_num)
  obtain ⟨N3, _, hN3⟩ := Conjectures.Goldbach.AtgResidualMajor
  obtain ⟨N4, _, hN4⟩ := hflat
  refine ⟨max (max (max N0 N1) N2) (max N3 N4),
    hN1_40.trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)), ?_⟩
  intro n hn heven
  have hn0 : N0 ≤ n := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hn
  have hn1 : N1 ≤ n := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hn
  have hn2 : N2 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn3 : N3 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn4 : N4 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn40 : 40003 ≤ n := hN1_40.trans hn1
  have hn_r : (40003 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
  have hrest : |cutArc n - flat n| ≤ (n : ℝ) / 40 :=
    hN0 n hn0 heven
  have hflat_n : -(9 / 100 : ℝ) * (n : ℝ) ≤ flat n :=
    hN4 n hn4 heven
  have hcut_n : -(23 / 200 : ℝ) * (n : ℝ) ≤ cutArc n := by
    have hlo := (abs_le.mp hrest).1
    linarith
  have hfull_me : |∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.err t| ≤
      (1 / 10000 : ℝ) * (n : ℝ) :=
    hN1 n hn1 heven
  have horig_ee : |∫ t in (0 : ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.err AtgWheel.err t| ≤
      (1 / 10000 : ℝ) * (n : ℝ) :=
    hN2 n hn2 heven
  have hres_maj : -(8 / 100 : ℝ) * (n : ℝ) ≤ AtgWheel.arc n AtgWheel.err AtgWheel.err - cutArc n :=
    hN3 n hn3 heven
  have hfull_mm : (45 / 128 : ℝ) * (n : ℝ) - 32 ≤
      ∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.model t := by
    have hcounts := (WT.counts n hn40 heven).2
    have hB : (n : ℝ) ≤ 10 * ((WT.B n).card : ℝ) + 90 := by
      exact_mod_cast (show n ≤ 10 * (WT.B n).card + 90 by omega)
    have hF_eq : (∫ t in (0 : ℝ)..(1 / 4 : ℝ), WT.F n t) =
        ∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.model t := by
      apply intervalIntegral.integral_congr
      intro t _
      let P (x : ℕ) (t : ℝ) := Complex.exp (2 * Real.pi * Complex.I * x * t)
      have hw : AtgWheel.wave n AtgWheel.model t = ∑ x ∈ WT.A n, (15 / 4 : ℂ) * P x t := by
        unfold AtgWheel.wave AtgWheel.model WT.A P
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> simp
      change WT.F n t = (AtgWheel.wave n AtgWheel.model t * AtgWheel.wave n AtgWheel.model t *
        Complex.exp (-2 * Real.pi * Complex.I * n * t)).re
      rw [hw, Finset.sum_mul_sum, Finset.sum_mul, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro y _
      let u : ℝ := 2 * Real.pi * (x + (y : ℝ) - n) * t
      have eq : (15 / 4 : ℂ) * P x t * (15 / 4 * P y t) * Complex.exp (-2 * Real.pi * Complex.I * n * t) =
          ((225 / 16 : ℝ) : ℂ) * Complex.exp ((u : ℂ) * Complex.I) := by
        unfold P u
        rw [show ∀ a b c : ℂ, 15 / 4 * a * (15 / 4 * b) * c = 225 / 16 * (a * b * c) by intros; ring,
          ← Complex.exp_add, ← Complex.exp_add]
        push_cast
        congr 2 <;> ring
      rw [eq, Complex.re_ofReal_mul]
      simp [WT.K, Complex.exp_re, u]
    have hval := WT.full n heven
    rw [hF_eq] at hval
    rw [hval]
    linarith
  have hfull_split :
      (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.pr AtgWheel.pr t) =
      (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.model t) +
        2 * (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.err t) +
        (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.err AtgWheel.err t) := by
    have hw (t : ℝ) : AtgWheel.wave n AtgWheel.pr t =
        AtgWheel.wave n AtgWheel.model t + AtgWheel.wave n AtgWheel.err t := by
      unfold AtgWheel.wave AtgWheel.err
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by push_cast; ring
    have heq : AtgWheel.J n AtgWheel.pr AtgWheel.pr = fun t =>
        AtgWheel.J n AtgWheel.model AtgWheel.model t +
          2 * AtgWheel.J n AtgWheel.model AtgWheel.err t +
          AtgWheel.J n AtgWheel.err AtgWheel.err t := by
      ext t
      unfold AtgWheel.J
      rw [hw]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
      ring
    have ha := (AtgWheel.cont n AtgWheel.model AtgWheel.model).intervalIntegrable (0 : ℝ) (1 / 4 : ℝ)
      (μ := MeasureTheory.volume)
    have hb := (show Continuous (fun t => 2 * AtgWheel.J n AtgWheel.model AtgWheel.err t) from
      continuous_const.mul (AtgWheel.cont n AtgWheel.model AtgWheel.err)).intervalIntegrable
      (0 : ℝ) (1 / 4 : ℝ) (μ := MeasureTheory.volume)
    have hc := (AtgWheel.cont n AtgWheel.err AtgWheel.err).intervalIntegrable (0 : ℝ) (1 / 4 : ℝ)
      (μ := MeasureTheory.volume)
    rw [heq, intervalIntegral.integral_add (ha.add hb) hc, intervalIntegral.integral_add ha hb,
      intervalIntegral.integral_const_mul]
  have hee_split :
      (∫ t in (0 : ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.err AtgWheel.err t) +
        AtgWheel.arc n AtgWheel.err AtgWheel.err =
      ∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.err AtgWheel.err t :=
    intervalIntegral.integral_add_adjacent_intervals
      ((AtgWheel.cont n AtgWheel.err AtgWheel.err).intervalIntegrable _ _)
      ((AtgWheel.cont n AtgWheel.err AtgWheel.err).intervalIntegrable _ _)
  have hF_pr_eq :
      (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.pr AtgWheel.pr t) = G n / 4 := by
    simp_rw [AtgWheel.expand n AtgWheel.pr AtgWheel.pr]
    have hu (x y : ℕ) : Continuous fun t : ℝ =>
        (AtgWheel.pr x * AtgWheel.pr y) * Real.cos (AtgWheel.freq n x y * t) := by fun_prop
    rw [intervalIntegral.integral_finsetSum (fun x _ =>
      (continuous_finsetSum _ (fun y _ => hu x y)).intervalIntegrable _ _)]
    have hinner (x : ℕ) (hx : x ∈ Finset.Icc 3 (n - 3)) :
        (∫ t in (0 : ℝ)..(1 / 4 : ℝ), ∑ y ∈ Finset.Icc 3 (n - 3),
          (AtgWheel.pr x * AtgWheel.pr y) * Real.cos (AtgWheel.freq n x y * t)) =
        if x.Prime ∧ (n - x).Prime then (l x * l (n - x)) / 4 else 0 := by
      rw [intervalIntegral.integral_finsetSum (fun y _ => (hu x y).intervalIntegrable _ _)]
      have hterm (y : ℕ) (hy : y ∈ Finset.Icc 3 (n - 3)) :
          (∫ t in (0 : ℝ)..(1 / 4 : ℝ),
            (AtgWheel.pr x * AtgWheel.pr y) * Real.cos (AtgWheel.freq n x y * t)) =
          if y = n - x then (AtgWheel.pr x * AtgWheel.pr y) / 4 else 0 := by
        have hx' := Finset.mem_Icc.mp hx
        have hy' := Finset.mem_Icc.mp hy
        by_cases hxy : y = n - x
        · subst hxy
          have hsum_zero : AtgWheel.freq n x (n - x) = 0 := by
            unfold AtgWheel.freq
            rw [Nat.cast_sub (by omega : x ≤ n)]
            ring
          rw [if_pos rfl]
          simp [hsum_zero, intervalIntegral.integral_const, smul_eq_mul]
          ring
        · rw [if_neg hxy]
          by_cases xp : x.Prime
          · by_cases yp : y.Prime
            · have nz : (x : ℝ) + (y : ℝ) - (n : ℝ) ≠ 0 := by
                intro hz
                have h : x + y = n := by exact_mod_cast (sub_eq_zero.mp hz)
                exact hxy (by omega)
              have fq : AtgWheel.freq n x y ≠ 0 := by
                unfold AtgWheel.freq
                exact mul_ne_zero (by positivity) nz
              obtain ⟨i, hi⟩ := xp.odd_of_ne_two (by omega)
              obtain ⟨j, hj⟩ := yp.odd_of_ne_two (by omega)
              obtain ⟨k, hk⟩ := heven
              have e : AtgWheel.freq n x y * (1 / 4 : ℝ) =
                  ((((i : ℤ) + j + 1 - k : ℤ) : ℝ)) * Real.pi := by
                unfold AtgWheel.freq
                rw [hi, hj, hk]
                push_cast
                ring
              rw [intervalIntegral.integral_const_mul,
                intervalIntegral.integral_comp_mul_left Real.cos fq,
                integral_cos, e, Real.sin_int_mul_pi, mul_zero, Real.sin_zero,
                sub_zero, smul_zero, mul_zero]
            · simp [AtgWheel.pr, yp]
          · simp [AtgWheel.pr, xp]
      rw [Finset.sum_congr rfl hterm]
      have hx' := Finset.mem_Icc.mp hx
      have hny_mem : n - x ∈ Finset.Icc 3 (n - 3) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single (n - x)]
      · rw [if_pos rfl]
        by_cases hcond : x.Prime ∧ (n - x).Prime
        · simp [AtgWheel.pr, l, hcond.1, hcond.2]
        · rw [if_neg hcond]
          by_cases xp : x.Prime
          · have yp : ¬ (n - x).Prime := fun hy => hcond ⟨xp, hy⟩
            simp [AtgWheel.pr, xp, yp]
          · simp [AtgWheel.pr, xp]
      · intro y _ hne
        exact if_neg hne
      · intro hnot
        exact absurd hny_mem hnot
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    dsimp [G, S]
    rw [Finset.sum_div]
  have hme_lo := (abs_le.mp hfull_me).1
  have horig_lo := (abs_le.mp horig_ee).1
  linarith
