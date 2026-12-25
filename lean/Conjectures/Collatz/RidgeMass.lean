import Mathlib
import Conjectures.Collatz.RidgeArc

open scoped BigOperators
open MeasureTheory intervalIntegral

namespace RidgeMassAux

private def T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t
private def O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1)
private def W : ℕ → ℕ → ℕ := fun t x => (O t x).card
private def C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x
private noncomputable def a : ℝ := Real.log 3 / Real.log 2
private noncomputable def D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ)
private noncomputable def hgt : ℕ → ℕ → ℝ := fun i x => Real.log (X i x : ℝ) / Real.log 2
private def J : ℕ → ℕ → ℕ → Finset ℕ := fun x s e => (Finset.Ico s e).filter (fun i => X i x % 2 = 1)

private lemma T_pos {y : ℕ} (hy : 0 < y) : 0 < T y := by
  unfold T
  split_ifs with h
  · exact Nat.div_pos (by omega) (by norm_num)
  · exact Nat.div_pos (by omega) (by norm_num)

private lemma X_pos {x : ℕ} (hx : 0 < x) : ∀ i : ℕ, 0 < X i x := by
  intro i
  induction i with
  | zero => change 0 < x; exact hx
  | succ i ih => rw [show X (i + 1) x = T (X i x) from rfl]; exact T_pos ih

private lemma arc_apply {x A : ℕ} (hC : C x A) {s e : ℕ} (hse : s ≤ e) (hle : e ≤ s + A)
    {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q) {y u : ℝ} (hu : 0 ≤ u) :
    (((J x s e).filter (fun i => y ≤ hgt i x ∧ hgt i x ≤ y + u)).card : ℝ)
      ≤ ((J x s e).card : ℝ) * (u + 1 / (q : ℝ) + |(q : ℝ) * a - (p : ℝ)|)
        + (q : ℝ) * (1 + D A x) := by
  exact Conjectures.Collatz.RidgeArc x A hC s e hse hle p q hq hcop y u hu

private noncomputable def g0 : ℝ → ℝ := fun u => Real.exp (-(u * Real.log 2))

private lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma g0_pos (u : ℝ) : 0 < g0 u := Real.exp_pos _

private lemma g0_one : g0 1 = 1 / 2 := by
  unfold g0
  rw [show -((1:ℝ) * Real.log 2) = -Real.log 2 by ring, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

private lemma g0_one_sub (v : ℝ) : g0 (1 - v) = (1 / 2) * Real.exp (v * Real.log 2) := by
  unfold g0
  rw [show -((1 - v) * Real.log 2) = -Real.log 2 + v * Real.log 2 by ring, Real.exp_add,
    Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  ring

private lemma g0_deriv (u : ℝ) : HasDerivAt g0 (-(Real.log 2) * g0 u) u := by
  have h1 : HasDerivAt (fun y : ℝ => -(y * Real.log 2)) (-(Real.log 2)) u := by
    have h := (hasDerivAt_id u).const_mul (-(Real.log 2))
    convert h using 1
    · funext y; simp only [id]; ring
    · ring
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-(y * Real.log 2)))
      (Real.exp (-(u * Real.log 2)) * (-(Real.log 2))) u := by
    have h := (Real.hasDerivAt_exp (-(u * Real.log 2))).comp u h1
    simpa [Function.comp_def] using h
  have h3 : HasDerivAt g0 (Real.exp (-(u * Real.log 2)) * (-(Real.log 2))) u := h2
  convert h3 using 1
  unfold g0
  ring

private lemma integral_exp_lin (a' b' : ℝ) :
    ∫ v in a'..b', Real.exp (v * Real.log 2)
      = (Real.exp (b' * Real.log 2) - Real.exp (a' * Real.log 2)) / Real.log 2 := by
  have hl2ne : Real.log 2 ≠ 0 := log2_pos.ne'
  let F : ℝ → ℝ := fun v => Real.exp (v * Real.log 2) / Real.log 2
  have hderiv : ∀ v ∈ Set.uIcc a' b', HasDerivAt F (Real.exp (v * Real.log 2)) v := by
    intro v hv
    have h1 : HasDerivAt (fun v : ℝ => v * Real.log 2) (Real.log 2) v := by
      have := (hasDerivAt_id v).mul_const (Real.log 2)
      simpa using this
    have h2 : HasDerivAt (fun v : ℝ => Real.exp (v * Real.log 2))
        (Real.exp (v * Real.log 2) * Real.log 2) v := by
      have h := (Real.hasDerivAt_exp (v * Real.log 2)).comp v h1
      simpa [Function.comp_def] using h
    have h3 := h2.div_const (Real.log 2)
    convert h3 using 1
    field_simp
  have hint : IntervalIntegrable (fun v => Real.exp (v * Real.log 2)) volume a' b' := by
    apply Continuous.intervalIntegrable
    exact Real.continuous_exp.comp (continuous_id.mul continuous_const)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [show (∫ v in a'..b', Real.exp (v * Real.log 2)) = F b' - F a' from h]
  unfold F
  field_simp [hl2ne]

private lemma integral_const_mul_exp (c a' b' : ℝ) :
    ∫ v in a'..b', c * Real.exp (v * Real.log 2)
      = c * ((Real.exp (b' * Real.log 2) - Real.exp (a' * Real.log 2)) / Real.log 2) := by
  rw [intervalIntegral.integral_const_mul, integral_exp_lin]

private lemma integral_step {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ u in (0:ℝ)..1, Set.indicator (Set.Ici t) g0 u = (g0 t - 1 / 2) / Real.log 2 := by
  have hl2ne : Real.log 2 ≠ 0 := log2_pos.ne'
  set f : ℝ → ℝ := Set.indicator (Set.Ici t) g0 with hf
  change ∫ u in (0:ℝ)..1, f u = (g0 t - 1 / 2) / Real.log 2
  have hcomp := intervalIntegral.integral_comp_sub_left (f := f) (a := (0:ℝ)) (b := 1) (d := 1)
  have hcomp' : ∫ x in (0:ℝ)..1, f (1 - x) = ∫ x in (0:ℝ)..1, f x := by simpa using hcomp
  rw [← hcomp']
  have hcongr : Set.EqOn (fun v : ℝ => f (1 - v))
      (Set.indicator (Set.Iic (1 - t)) (fun v : ℝ => (1 / 2) * Real.exp (v * Real.log 2)))
      (Set.uIcc (0:ℝ) 1) := by
    intro v hv
    rw [Set.mem_uIcc] at hv
    have hiff : t ≤ 1 - v ↔ v ≤ 1 - t := by constructor <;> intro h <;> linarith
    by_cases hcase : v ≤ 1 - t
    · have hmem : (1 - v) ∈ Set.Ici t := by
        rw [Set.mem_Ici]; linarith
      have hmem2 : v ∈ Set.Iic (1 - t) := hcase
      change Set.indicator (Set.Ici t) g0 (1 - v)
        = Set.indicator (Set.Iic (1 - t)) (fun v : ℝ => (1 / 2) * Real.exp (v * Real.log 2)) v
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2, g0_one_sub]
    · have hmem : (1 - v) ∉ Set.Ici t := by
        rw [Set.mem_Ici]; linarith
      have hmem2 : v ∉ Set.Iic (1 - t) := hcase
      change Set.indicator (Set.Ici t) g0 (1 - v)
        = Set.indicator (Set.Iic (1 - t)) (fun v : ℝ => (1 / 2) * Real.exp (v * Real.log 2)) v
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem2]
  rw [intervalIntegral.integral_congr hcongr]
  rw [show Set.Iic (1 - t) = {x : ℝ | x ≤ 1 - t} from rfl]
  rw [intervalIntegral.integral_indicator (a₁ := (0:ℝ)) (a₂ := 1 - t) (a₃ := 1)
    (f := fun v : ℝ => (1 / 2) * Real.exp (v * Real.log 2))
    ⟨by linarith, by linarith⟩]
  rw [intervalIntegral.integral_const_mul]
  rw [integral_exp_lin (0:ℝ) (1 - t)]
  have hexp : Real.exp ((1 - t) * Real.log 2) = 2 * g0 t := by
    rw [show (1 - t) * Real.log 2 = Real.log 2 + (-(t * Real.log 2)) by ring, Real.exp_add,
      Real.exp_log (by norm_num : (0:ℝ) < 2)]
    unfold g0
    ring
  rw [hexp]
  rw [show Real.exp ((0:ℝ) * Real.log 2) = 1 by simp]
  field_simp [hl2ne]

private lemma pointwise_ineq {t : ℝ} (ht0 : 0 ≤ t) :
    g0 t ≤ 1 / 2 + Real.log 2 * ∫ u in (0:ℝ)..1, Set.indicator (Set.Ici t) g0 u := by
  have hl2pos := log2_pos
  by_cases ht1 : t ≤ 1
  · rw [integral_step ht0 ht1]
    field_simp [hl2pos.ne']
    linarith
  · have ht1' : 1 < t := lt_of_not_ge ht1
    have h1 : g0 t ≤ 1 / 2 := by
      have harg : -t * Real.log 2 ≤ -(1:ℝ) * Real.log 2 := by
        nlinarith
      have h2 : g0 t ≤ g0 1 := Real.exp_le_exp.mpr (by simpa [g0] using harg)
      rw [g0_one] at h2
      exact h2
    have hI : 0 ≤ ∫ u in (0:ℝ)..1, Set.indicator (Set.Ici t) g0 u := by
      apply intervalIntegral.integral_nonneg (by norm_num)
      intro u hu
      by_cases hmem : u ∈ Set.Ici t
      · rw [Set.indicator_of_mem hmem]
        exact (g0_pos u).le
      · rw [Set.indicator_of_notMem hmem]
    nlinarith

private lemma integral_linear (L c0 : ℝ) :
    ∫ u in (0:ℝ)..1, Real.log 2 * ((L * u + c0) * g0 u)
      = L / (2 * Real.log 2) - L / 2 + c0 / 2 := by
  have hl2ne : Real.log 2 ≠ 0 := log2_pos.ne'
  let F : ℝ → ℝ := fun u => -(L * u + c0 + L / Real.log 2) * g0 u
  have hderiv : ∀ u ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt F (Real.log 2 * ((L * u + c0) * g0 u)) u := by
    intro u hu
    have h1 : HasDerivAt (fun u : ℝ => L * u + c0 + L / Real.log 2) L u := by
      have h := (hasDerivAt_id u).const_mul L
      have h2 := h.add_const (c0 + L / Real.log 2)
      simpa using h2
    have h2 := h1.mul (g0_deriv u)
    have h3 := h2.neg
    convert h3 using 1
    · funext x
      simp only [Pi.neg_apply, Pi.mul_apply]
      ring
    · field_simp [hl2ne]
      ring
  have hint : IntervalIntegrable (fun u => Real.log 2 * ((L * u + c0) * g0 u)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    apply Continuous.mul continuous_const
    apply Continuous.mul
    · exact (continuous_const.mul continuous_id).add continuous_const
    · exact Real.continuous_exp.comp ((continuous_id.mul continuous_const).neg)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [show (∫ u in (0:ℝ)..1, Real.log 2 * ((L * u + c0) * g0 u))
      = F 1 - F 0 from h]
  unfold F
  rw [g0_one]
  unfold g0
  simp
  field_simp
  ring


private lemma g0_log_div {m X : ℕ} (hm : 0 < m) (hX : 0 < X) :
    g0 (Real.log ((X : ℝ) / (m : ℝ)) / Real.log 2) = (m : ℝ) / (X : ℝ) := by
  have hl2ne : Real.log 2 ≠ 0 := log2_pos.ne'
  have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hratio : (0 : ℝ) < (X : ℝ) / (m : ℝ) := by positivity
  unfold g0
  have harg : -(Real.log ((X : ℝ) / (m : ℝ)) / Real.log 2 * Real.log 2)
      = -Real.log ((X : ℝ) / (m : ℝ)) := by
    field_simp [hl2ne]
  rw [harg, Real.exp_neg, Real.exp_log hratio]
  field_simp [hXR.ne']

private lemma intervalIntegrable_indicator (t : ℝ) :
    IntervalIntegrable (Set.indicator (Set.Ici t) g0) volume (0:ℝ) 1 := by
  rw [intervalIntegrable_iff]
  have hg0 : IntegrableOn g0 (Set.uIoc (0:ℝ) 1) volume := by
    rw [← intervalIntegrable_iff]
    apply Continuous.intervalIntegrable
    exact Real.continuous_exp.comp ((continuous_id.mul continuous_const).neg)
  exact IntegrableOn.indicator hg0 measurableSet_Ici

private theorem main : ∀ (x A : ℕ), C x A → ∀ (s e : ℕ), s ≤ e → e ≤ s + A →
    ∀ (p q : ℕ), 0 < q → Nat.Coprime p q → ∀ (m : ℕ), 0 < m →
    (∀ i ∈ J x s e, m ≤ X i x) →
    let L : ℝ := ((J x s e).card : ℝ);
    let b : ℝ := 1 / (2 * Real.log 2) + (1 / (q : ℝ) + |(q : ℝ) * a - (p : ℝ)|) / 2;
    (∑ i ∈ J x s e, (m : ℝ) / (X i x : ℝ)) ≤ b * L + (q : ℝ) * (1 + D A x) / 2 := by
  classical
  intro x A hC s e hse hle p q hq hcop m hm hboundJ
  have hl2pos : 0 < Real.log 2 := log2_pos
  have hl2ne : Real.log 2 ≠ 0 := hl2pos.ne'
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set L : ℝ := ((J x s e).card : ℝ) with hLdef
  set y : ℝ := Real.log (m : ℝ) / Real.log 2 with hydef
  set t : ℕ → ℝ := fun i => Real.log ((X i x : ℝ) / (m : ℝ)) / Real.log 2 with htdef
  set C0 : ℝ := 1 / (q : ℝ) + |(q : ℝ) * a - (p : ℝ)| with hC0def
  set Q0 : ℝ := (q : ℝ) * (1 + D A x) with hQ0def
  set c0 : ℝ := L * C0 + Q0 with hc0def
  have hti : ∀ i ∈ J x s e, t i = hgt i x - y := by
    intro i hi
    have hmle : m ≤ X i x := hboundJ i hi
    have hXpos : 0 < X i x := lt_of_lt_of_le hm hmle
    have hXne : (X i x : ℝ) ≠ 0 := by exact_mod_cast hXpos.ne'
    unfold t hgt y
    rw [Real.log_div hXne hmR.ne']
    ring
  have ht_nonneg : ∀ i ∈ J x s e, 0 ≤ t i := by
    intro i hi
    have hmle : m ≤ X i x := hboundJ i hi
    unfold t
    apply div_nonneg
    · apply Real.log_nonneg
      rw [le_div_iff₀ hmR]
      have hle' : (m : ℝ) ≤ (X i x : ℝ) := by exact_mod_cast hmle
      linarith
    · exact hl2pos.le
  have hg0eq : ∀ i ∈ J x s e, g0 (t i) = (m : ℝ) / (X i x : ℝ) := by
    intro i hi
    have hmle : m ≤ X i x := hboundJ i hi
    have hXpos : 0 < X i x := lt_of_lt_of_le hm hmle
    exact g0_log_div hm hXpos
  have hfilter_eq : ∀ u : ℝ, (J x s e).filter (fun i => t i ≤ u)
      = (J x s e).filter (fun i => y ≤ hgt i x ∧ hgt i x ≤ y + u) := by
    intro u
    apply Finset.filter_congr
    intro i hi
    constructor
    · intro hlt
      have h1 : t i = hgt i x - y := hti i hi
      exact ⟨by linarith [ht_nonneg i hi], by linarith⟩
    · intro h
      have h1 : t i = hgt i x - y := hti i hi
      linarith [h.2]
  have hterm : ∀ i ∈ J x s e, (m : ℝ) / (X i x : ℝ) ≤
      1 / 2 + Real.log 2 * ∫ u in (0:ℝ)..1, Set.indicator (Set.Ici (t i)) g0 u := by
    intro i hi
    rw [← hg0eq i hi]
    exact pointwise_ineq (ht_nonneg i hi)
  have hstep1 : ∑ i ∈ J x s e, (m : ℝ) / (X i x : ℝ) ≤
      L * (1 / 2) + Real.log 2 * ∑ i ∈ J x s e,
        ∫ u in (0:ℝ)..1, Set.indicator (Set.Ici (t i)) g0 u := by
    have h := Finset.sum_le_sum hterm
    have hsum_const : ∑ i ∈ J x s e, (1 / 2 + Real.log 2 *
        ∫ u in (0:ℝ)..1, Set.indicator (Set.Ici (t i)) g0 u)
        = L * (1 / 2) + Real.log 2 * ∑ i ∈ J x s e,
          ∫ u in (0:ℝ)..1, Set.indicator (Set.Ici (t i)) g0 u := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.mul_sum]
      simp only [nsmul_eq_mul]
      rw [show ((J x s e).card : ℝ) = L from hLdef.symm]
    rw [← hsum_const]
    exact h
  have hint_i : ∀ i ∈ J x s e,
      IntervalIntegrable (Set.indicator (Set.Ici (t i)) g0) volume (0:ℝ) 1 :=
    fun i _ => intervalIntegrable_indicator (t i)
  have hswap : ∑ i ∈ J x s e, ∫ u in (0:ℝ)..1, Set.indicator (Set.Ici (t i)) g0 u
      = ∫ u in (0:ℝ)..1, ∑ i ∈ J x s e, Set.indicator (Set.Ici (t i)) g0 u :=
    (intervalIntegral.integral_finsetSum hint_i).symm
  have hsum_pt : ∀ u : ℝ,
      ∑ i ∈ J x s e, Set.indicator (Set.Ici (t i)) g0 u
        = (((J x s e).filter (fun i => t i ≤ u)).card : ℝ) * g0 u := by
    intro u
    have h1 : ∀ i ∈ J x s e,
        Set.indicator (Set.Ici (t i)) g0 u = (if t i ≤ u then (1:ℝ) else 0) * g0 u := by
      intro i hi
      by_cases hc : t i ≤ u
      · rw [Set.indicator_of_mem (show u ∈ Set.Ici (t i) from hc)]
        simp [hc]
      · rw [Set.indicator_of_notMem (show u ∉ Set.Ici (t i) from hc)]
        simp [hc]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_boole]
  have hmajor_pt : ∀ u ∈ Set.Icc (0:ℝ) 1,
      ∑ i ∈ J x s e, Set.indicator (Set.Ici (t i)) g0 u ≤ (L * u + c0) * g0 u := by
    intro u hu
    rw [hsum_pt u]
    have harc := arc_apply hC hse hle hq hcop (y := y) (u := u) hu.1
    rw [← hfilter_eq u] at harc
    rw [show ((J x s e).card : ℝ) = L from hLdef.symm] at harc
    have hbound2 : (((J x s e).filter (fun i => t i ≤ u)).card : ℝ)
        ≤ L * u + c0 := by
      have hEq : L * (u + 1 / (q : ℝ) + |(q : ℝ) * a - (p : ℝ)|) + (q : ℝ) * (1 + D A x)
          = L * u + c0 := by
        rw [hc0def, hC0def, hQ0def]
        ring
      linarith
    exact mul_le_mul_of_nonneg_right hbound2 (g0_pos u).le
  have hN_int : IntervalIntegrable
      (fun u : ℝ => ∑ i ∈ J x s e, Set.indicator (Set.Ici (t i)) g0 u) volume (0:ℝ) 1 := by
    have h := IntervalIntegrable.sum (J x s e) (fun i hi => intervalIntegrable_indicator (t i))
    convert h using 1
    funext u
    rw [Finset.sum_apply]
  have hR_int : IntervalIntegrable (fun u : ℝ => (L * u + c0) * g0 u) volume (0:ℝ) 1 := by
    apply Continuous.intervalIntegrable
    apply Continuous.mul
    · exact (continuous_const.mul continuous_id).add continuous_const
    · exact Real.continuous_exp.comp ((continuous_id.mul continuous_const).neg)
  have hint_le : ∫ u in (0:ℝ)..1, ∑ i ∈ J x s e, Set.indicator (Set.Ici (t i)) g0 u
      ≤ ∫ u in (0:ℝ)..1, (L * u + c0) * g0 u :=
    intervalIntegral.integral_mono_on (by norm_num) hN_int hR_int hmajor_pt
  have hlin := integral_linear L c0
  have hmulint : ∫ u in (0:ℝ)..1, Real.log 2 * ((L * u + c0) * g0 u)
      = Real.log 2 * ∫ u in (0:ℝ)..1, (L * u + c0) * g0 u := by
    rw [intervalIntegral.integral_const_mul]
  have hstep2 : Real.log 2 * ∑ i ∈ J x s e,
      ∫ u in (0:ℝ)..1, Set.indicator (Set.Ici (t i)) g0 u
        ≤ L / (2 * Real.log 2) - L / 2 + c0 / 2 := by
    rw [hswap]
    have h1 : Real.log 2 * ∫ u in (0:ℝ)..1,
        ∑ i ∈ J x s e, Set.indicator (Set.Ici (t i)) g0 u
        ≤ Real.log 2 * ∫ u in (0:ℝ)..1, (L * u + c0) * g0 u :=
      mul_le_mul_of_nonneg_left hint_le hl2pos.le
    have h2 : Real.log 2 * ∫ u in (0:ℝ)..1, (L * u + c0) * g0 u
        = L / (2 * Real.log 2) - L / 2 + c0 / 2 := by
      rw [← hmulint]
      exact hlin
    linarith
  calc ∑ i ∈ J x s e, (m : ℝ) / (X i x : ℝ)
      ≤ L * (1 / 2) + Real.log 2 * ∑ i ∈ J x s e,
          ∫ u in (0:ℝ)..1, Set.indicator (Set.Ici (t i)) g0 u := hstep1
    _ ≤ L * (1 / 2) + (L / (2 * Real.log 2) - L / 2 + c0 / 2) := by linarith
    _ = (1 / (2 * Real.log 2) + (1 / (q : ℝ) + |(q : ℝ) * a - (p : ℝ)|) / 2) * L
          + (q : ℝ) * (1 + D A x) / 2 := by
        rw [hc0def, hC0def, hQ0def]
        ring

end RidgeMassAux


theorem Conjectures.Collatz.RidgeMass : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let J : ℕ → ℕ → ℕ → Finset ℕ := fun x s e => (Finset.Ico s e).filter (fun i => X i x % 2 = 1); ∀ x A : ℕ, C x A → ∀ s e : ℕ, s ≤ e → e ≤ s + A → ∀ p q : ℕ, 0 < q → Nat.Coprime p q → ∀ m : ℕ, 0 < m → (∀ i ∈ J x s e, m ≤ X i x) → let L : ℝ := ((J x s e).card : ℝ); let b : ℝ := 1 / (2 * Real.log 2) + (1 / (q : ℝ) + |(q : ℝ) * a - (p : ℝ)|) / 2; (∑ i ∈ J x s e, (m : ℝ) / (X i x : ℝ)) ≤ b * L + (q : ℝ) * (1 + D A x) / 2)) := by
  classical
  exact RidgeMassAux.main
