import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter Topology

namespace Conjectures.Goldbach.StrictSumEndpointCriterion_aux

private lemma ceil_in_cell {n : ℕ} {x : ℝ} (hx : (n : ℝ) < x) (hx' : x ≤ (n + 1 : ℕ)) :
    ⌈x⌉₊ = n + 1 :=
  (Nat.ceil_le.mpr hx').antisymm (Nat.succ_le_of_lt (Nat.lt_ceil.mpr hx))

/-- On the cell `(n,n+1]` the strict sum has cutoff `n+1`. The lower bound is
checked at the right endpoint. The upper bound uses the right limit at the left endpoint. -/
theorem cells_iff (a b : ℕ) (F : ℕ → ℝ) (L U : ℝ → ℝ)
    (hL : MonotoneOn L (Icc (a : ℝ) b)) (hU : MonotoneOn U (Icc (a : ℝ) b))
    (hc : ContinuousOn U (Icc (a : ℝ) b)) :
    (∀ x ∈ Ioc (a : ℝ) b, L x ≤ F ⌈x⌉₊ ∧ F ⌈x⌉₊ ≤ U x) ↔
      ∀ n : ℕ, a ≤ n → n < b → L (n + 1 : ℕ) ≤ F (n + 1) ∧ F (n + 1) ≤ U n := by
  constructor
  · intro h n han hnb
    have left : (a : ℝ) ≤ n := by exact_mod_cast han
    have right : ((n + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.succ_le_of_lt hnb
    have step : (n : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
    have incl : Ioc (n : ℝ) (n + 1 : ℕ) ⊆ Ioc (a : ℝ) b :=
      fun _ hx => ⟨left.trans_lt hx.1, hx.2.trans right⟩
    refine ⟨by simpa only [Nat.ceil_natCast] using (h _ (incl ⟨step, le_rfl⟩)).1, ?_⟩
    let : (𝓝[Ioc (n : ℝ) (n + 1 : ℕ)] (n : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioc step.ne]; exact ⟨le_rfl, step.le⟩)
    apply ge_of_tendsto ((hc (x := (n : ℝ)) ⟨left, step.le.trans right⟩).mono
      (fun x hx => ⟨(incl hx).1.le, (incl hx).2⟩))
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [ceil_in_cell hx.1 hx.2] using (h x (incl hx)).2
  · intro h x hx
    let n := ⌈x⌉₊ - 1
    have ha : a < ⌈x⌉₊ := Nat.lt_ceil.mpr hx.1
    have hb : ⌈x⌉₊ ≤ b := Nat.ceil_le.mpr hx.2
    have hn : n + 1 = ⌈x⌉₊ := by dsimp [n]; omega
    have ha' : a ≤ n := by omega
    have hb' : n < b := by omega
    obtain ⟨lo, hi⟩ := h n ha' hb'
    rw [hn] at lo hi
    have hl : (n : ℝ) < x := Nat.lt_ceil.mp (by omega)
    have hr := Nat.le_ceil x
    have a_le_n : (a : ℝ) ≤ n := by exact_mod_cast ha'
    have ceil_le_b : (⌈x⌉₊ : ℝ) ≤ b := by exact_mod_cast hb
    have xmem : x ∈ Icc (a : ℝ) b := ⟨hx.1.le, hx.2⟩
    exact ⟨(hL xmem ⟨hx.1.le.trans hr, ceil_le_b⟩ hr).trans lo,
      hi.trans (hU ⟨a_le_n, hl.le.trans hx.2⟩ xmem hl.le)⟩

/-- Only the marked indices can change `F`. Away from them the lower checks propagate
backwards, and the upper checks propagate forwards. No sign condition on the jumps is needed. -/
theorem support_iff (a b : ℕ) (F : ℕ → ℝ) (P : ℕ → Prop) (L U : ℝ → ℝ)
    (hflat : ∀ n, a < n → n < b → ¬ P n → F (n + 1) = F n)
    (hL : MonotoneOn L (Icc (a : ℝ) b)) (hU : MonotoneOn U (Icc (a : ℝ) b))
    (hc : ContinuousOn U (Icc (a : ℝ) b)) :
    (∀ x ∈ Ioc (a : ℝ) b, L x ≤ F ⌈x⌉₊ ∧ F ⌈x⌉₊ ≤ U x) ↔
      (∀ n : ℕ, a < n → n ≤ b → n = b ∨ P n → L n ≤ F n) ∧
      (∀ n : ℕ, a ≤ n → n < b → n = a ∨ P n → F (n + 1) ≤ U n) := by
  rw [cells_iff a b F L U hL hU hc]
  constructor
  · intro h
    constructor
    · intro n han hnb _
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact (h k (by omega) (by omega)).1
    · intro n han hnb _
      exact (h n han hnb).2
  · rintro ⟨lo, hi⟩
    have lower : ∀ d n : ℕ, b - n = d → a < n → n ≤ b → L n ≤ F n := by
      intro d
      induction d with
      | zero =>
        intro n hd han hnb
        exact lo n han hnb (Or.inl (by omega))
      | succ d ih =>
        intro n hd han hnb
        by_cases hp : P n
        · exact lo n han hnb (Or.inr hp)
        · have hstep : n + 1 ≤ b := by omega
          have mono : L n ≤ L (n + 1 : ℕ) := by
            apply hL ?_ ?_ (by exact_mod_cast Nat.le_succ n) <;> constructor <;> exact_mod_cast (by omega)
          rw [← hflat n han (by omega) hp]
          exact mono.trans (ih (n + 1) (by omega) (by omega) hstep)
    have upper (n : ℕ) (han : a ≤ n) : n < b → F (n + 1) ≤ U n := by
      induction n, han using Nat.le_induction with
      | base => exact fun hab => hi a le_rfl hab (Or.inl rfl)
      | succ n han ih =>
        intro hnb
        by_cases hp : P (n + 1)
        · exact hi _ (by omega) hnb (Or.inr hp)
        · have mono : U n ≤ U (n + 1 : ℕ) := by
            apply hU ?_ ?_ (by exact_mod_cast Nat.le_succ n) <;> constructor <;> exact_mod_cast (by omega)
          rw [hflat (n + 1) (by omega) hnb hp]
          exact (ih (by omega)).trans mono
    exact fun n han hnb => ⟨lower _ (n + 1) rfl (by omega) (by omega), upper n han hnb⟩

/-- The prime weights strictly below the natural cutoff. -/
def primePrefix (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range n).filter Nat.Prime, w p

/-- At the left endpoint and at a prime, the upper check includes the term at that
index. The lower check at the right endpoint or a prime excludes the term there. -/
def EndpointChecks (w : ℕ → ℝ) (a b : ℕ) (L U : ℝ → ℝ) : Prop :=
  (∀ n : ℕ, a < n → n ≤ b → n = b ∨ Nat.Prime n → L n ≤ primePrefix w n) ∧
  (∀ n : ℕ, a ≤ n → n < b → n = a ∨ Nat.Prime n → primePrefix w (n + 1) ≤ U n)

end Conjectures.Goldbach.StrictSumEndpointCriterion_aux

open Conjectures.Goldbach.StrictSumEndpointCriterion_aux in
/-- Two-sided bounds on a strict weighted prime sum throughout `(a,b]` are equivalent
to checks just before each prime and just after it, with the two boundary checks. -/
theorem Conjectures.Goldbach.StrictSumEndpointCriterion (a b : ℕ) (w : ℕ → ℝ) (L U : ℝ → ℝ)
    (hL : MonotoneOn L (Icc (a : ℝ) b)) (hU : MonotoneOn U (Icc (a : ℝ) b))
    (hc : ContinuousOn U (Icc (a : ℝ) b)) :
    (∀ x ∈ Ioc (a : ℝ) b, L x ≤ primePrefix w ⌈x⌉₊ ∧ primePrefix w ⌈x⌉₊ ≤ U x) ↔
      EndpointChecks w a b L U := by
  apply support_iff a b (primePrefix w) Nat.Prime L U _ hL hU hc
  intro n _ _ hn
  simp [primePrefix, Finset.sum_filter, Finset.sum_range_succ, hn]

namespace Conjectures.Goldbach.StrictSumEndpointCriterion_aux

private lemma monotone_continuous_of_derivative {f : ℝ → ℝ}
    (h : ∀ x ∈ Ici (16 : ℝ), ∃ d, HasDerivAt f d x ∧ 0 ≤ d) :
    MonotoneOn f (Ici 16) ∧ ContinuousOn f (Ici 16) := by
  have hc : ContinuousOn f (Ici 16) := fun x hx =>
    ((h x hx).choose_spec.1.continuousAt).continuousWithinAt
  refine ⟨monotoneOn_of_deriv_nonneg (convex_Ici _) hc ?_ ?_, hc⟩
  · exact fun x hx => (h x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨d, hd, hpos⟩ := h x (interior_subset hx)
    rwa [hd.deriv]

private lemma one_le_log {x : ℝ} (hx : 16 ≤ x) : 1 ≤ Real.log x :=
  (Real.le_log_iff_exp_le (by linarith)).2 (Real.exp_one_lt_three.le.trans (by linarith))

/-- The logarithmic error envelope allows negative coefficients for lower bounds. -/
theorem logEnvelope_regular (M c : ℝ) (hc : c ≤ 1) :
    let f := fun x : ℝ => Real.log (Real.log x) + M + c / Real.log x
    MonotoneOn f (Ici 16) ∧ ContinuousOn f (Ici 16) := by
  apply monotone_continuous_of_derivative
  intro x (h16 : 16 ≤ x)
  have hx : 0 < x := by linarith
  have h1 := one_le_log h16
  have hl : 0 < Real.log x := by linarith
  have hlog := Real.hasDerivAt_log hx.ne'
  have hmain := ((Real.hasDerivAt_log hl.ne').comp x hlog).add_const M
  refine ⟨(Real.log x - c) / (x * Real.log x ^ 2), ?_,
    div_nonneg (sub_nonneg.mpr (hc.trans h1)) (by positivity)⟩
  convert hmain.add ((hasDerivAt_const x c).div hlog hl.ne') using 1 <;> try rfl
  field_simp [hx.ne', hl.ne']
  ring

/-- The square-root error envelope for the prime reciprocal sum is increasing on this ray. -/
theorem sqrtEnvelope_regular (M : ℝ) :
    let f := fun x : ℝ => Real.log (Real.log x) + M + 2 / (√x * Real.log x)
    MonotoneOn f (Ici 16) ∧ ContinuousOn f (Ici 16) := by
  apply monotone_continuous_of_derivative
  intro x (h16 : 16 ≤ x)
  have hx : 0 < x := by linarith
  have h1 := one_le_log h16
  have hl : 0 < Real.log x := by linarith
  have hs : 0 < √x := Real.sqrt_pos.2 hx
  have hs4 : 4 ≤ √x := Real.le_sqrt_of_sq_le (by nlinarith)
  have hlog := Real.hasDerivAt_log hx.ne'
  have hmain := ((Real.hasDerivAt_log hl.ne').comp x hlog).add_const M
  have hprod := (Real.hasDerivAt_sqrt hx.ne').mul hlog
  refine ⟨((√x - 1) * Real.log x - 2) / (x * √x * Real.log x ^ 2), ?_,
    div_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hs4) hl.le]) (by positivity)⟩
  convert hmain.add ((hasDerivAt_const x (2 : ℝ)).div hprod (mul_ne_zero hs.ne' hl.ne')) using 1 <;> try rfl
  dsimp
  field_simp [hx.ne', hs.ne', hl.ne']
  generalize he : Real.log x = l
  generalize hr : √x = s
  have hsq := Real.sq_sqrt hx.le
  rw [hr] at hsq
  rw [← hsq]
  ring

/-- Endpoint certificates for the two branches of the Mertens upper envelope.
The value at the switch belongs to the square-root branch. -/
theorem mertens_intervals_iff (a t b : ℕ) (ha : 16 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (M : ℝ) :
    let w := fun p : ℕ => (1 : ℝ) / p
    let L := fun x : ℝ => Real.log (Real.log x) + M - 2964e-9 / Real.log x
    let U₁ := fun x : ℝ => Real.log (Real.log x) + M + 2 / (√x * Real.log x)
    let U₂ := fun x : ℝ => Real.log (Real.log x) + M + 6836e-9 / Real.log x
    (∀ x ∈ Ioc (a : ℝ) b, L x ≤ primePrefix w ⌈x⌉₊ ∧
      primePrefix w ⌈x⌉₊ ≤ (if (t : ℝ) < x then U₂ x else U₁ x)) ↔
      EndpointChecks w a t L U₁ ∧ EndpointChecks w t b L U₂ := by
  intro w L U₁ U₂
  have logLo : MonotoneOn L (Ici 16) := by
    simpa [L, sub_eq_add_neg, neg_div] using (logEnvelope_regular M (-2964e-9) (by norm_num)).1
  have sqrtHi := sqrtEnvelope_regular M
  have logHi := logEnvelope_regular M 6836e-9 (by norm_num)
  have a16 : (16 : ℝ) ≤ a := by exact_mod_cast ha
  have at' : (a : ℝ) ≤ t := by exact_mod_cast hat
  have tb : (t : ℝ) ≤ b := by exact_mod_cast htb
  have left : Icc (a : ℝ) t ⊆ Ici 16 := fun _ hx => a16.trans hx.1
  have right : Icc (t : ℝ) b ⊆ Ici 16 := fun _ hx => (a16.trans at').trans hx.1
  have small := Conjectures.Goldbach.StrictSumEndpointCriterion a t w L U₁
    (logLo.mono left) (sqrtHi.1.mono left) (sqrtHi.2.mono left)
  have large := Conjectures.Goldbach.StrictSumEndpointCriterion t b w L U₂
    (logLo.mono right) (logHi.1.mono right) (logHi.2.mono right)
  constructor
  · intro h
    constructor
    · apply small.mp
      intro x hx
      simpa only [ite_eq_right (not_lt.mpr hx.2)] using h x ⟨hx.1, hx.2.trans tb⟩
    · apply large.mp
      intro x hx
      simpa only [ite_eq_left hx.1] using h x ⟨at'.trans_lt hx.1, hx.2⟩
  · rintro ⟨hs, hl⟩ x hx
    by_cases ht : (t : ℝ) < x
    · simpa only [ite_eq_left ht] using large.mpr hl x ⟨ht, hx.2⟩
    · simpa only [ite_eq_right ht] using small.mpr hs x ⟨hx.1, le_of_not_gt ht⟩

end Conjectures.Goldbach.StrictSumEndpointCriterion_aux
