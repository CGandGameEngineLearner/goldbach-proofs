import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Conjectures.Goldbach.VinogradovThreePrimes
import Conjectures.Goldbach.Bregman1973MincPermanentUpperBound
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Original formalization. Community results from goldbach-proofs are used
under Apache-2.0. -/

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
An elementary pair of discrete log integral bounds. -/

namespace PyramidCount
open Real

lemma log_step (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have t := mul_le_mul_of_nonneg_left h hx.le
  rwa [mul_sub x (y / x), mul_div_cancel₀ _ hx.ne', mul_one] at t

lemma factorial_error (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ log n.factorial - n * (log n - 1) ∧
    log n.factorial - n * (log n - 1) ≤ 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : (0 : ℝ) < n + 1 := by positivity
    have ha := log_step _ _ hp hs
    have hb := log_step _ _ hs hp
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_succ]
    constructor <;> linarith

lemma log_factorial_tangent (d : ℕ) (hd : 1 ≤ d) (x : ℝ) (hx : 0 < x) :
    (1 / (d : ℝ)) * log d.factorial ≤
      log x - 1 + ((d : ℝ) - x) / x + (1 + log d) / d := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have h : log d - log x ≤ (d - x) / x := by
    rw [le_div_iff₀ hx, mul_comm]
    exact log_step x d hx hp
  have hb : (1 / (d : ℝ)) * log d.factorial ≤ log d - 1 + (1 + log d) / d := by
    field_simp
    linarith [(factorial_error d hd).2]
  linarith

end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Discrete moment bounds for the logarithmic weight. -/

namespace PyramidCount
open Real Finset
noncomputable section

def gap (n i : ℕ) : ℝ := if i = 0 then 0 else log n - log i

lemma gap_zero (n : ℕ) : gap n 0 = 0 := by simp [gap]
lemma gap_self (n : ℕ) : gap n n = 0 := by simp [gap]
lemma gap_nonneg {i n : ℕ} (hi : i ≤ n) : 0 ≤ gap n i := by
  by_cases h : i = 0
  · simp [h, gap_zero]
  rw [gap, ite_eq_right h]
  exact sub_nonneg.mpr (log_le_log (by positivity) (by exact_mod_cast hi))

lemma gap_step {i n : ℕ} (hi : 0 < i) :
    gap n (i+1) ≤ gap n i ∧ (i:ℝ) * (gap n i - gap n (i+1)) ≤ 1 := by
  have hp : (0 : ℝ) < i := by positivity
  simp only [gap, hi.ne', Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  constructor
  · exact sub_le_sub_left (log_le_log hp (by linarith)) _
  · linarith [log_step i (i+1) hp (by positivity)]

lemma moment_sum (n : ℕ) (f g : ℕ → ℝ) (h0 : f 0 = 0) (hn : f n = 0)
    (step : ∀ i < n, (i:ℝ) * (f i - f (i+1)) ≤ g i) :
    (∑ i ∈ range (n+1), f i) ≤ ∑ i ∈ range n, g i := by
  let F (i : ℕ) := (i:ℝ) * f i
  have h : (∑ i ∈ range n, f (i+1)) ≤ ∑ i ∈ range n, (g i + (F (i+1) - F i)) := by
    apply sum_le_sum
    intro i hi
    unfold F
    push_cast
    linarith [step i (mem_range.mp hi)]
  rw [sum_add_distrib, sum_range_sub, show F n = 0 by simp [F, hn],
      show F 0 = 0 by simp [F], sub_zero, add_zero] at h
  rwa [sum_range_succ', h0, add_zero]

lemma moments (n : ℕ) :
    (∑ i ∈ range (n+1), gap n i) ≤ n ∧
    (∑ i ∈ range (n+1), gap n i ^ 2) ≤ 2 * (n:ℝ) ∧
    (∑ i ∈ range (n+1), gap n i ^ 3) ≤ 6 * (n:ℝ) := by
  have h1 : (∑ i ∈ range (n+1), gap n i) ≤ n := by
    refine (moment_sum n (gap n) (fun _ => 1) (gap_zero n) (gap_self n) ?_).trans (by simp)
    intro i _
    by_cases h : i = 0
    · simp [h]
    exact (gap_step (n := n) (Nat.pos_of_ne_zero h)).2
  have h2 : (∑ i ∈ range (n+1), gap n i ^ 2) ≤ 2 * (n:ℝ) := by
    refine (moment_sum n (fun i => gap n i ^ 2) (fun i => 2 * gap n i)
      (by simp [gap_zero]) (by simp [gap_self]) ?_).trans ?_
    case refine_2 =>
      rw [← mul_sum]
      rw [sum_range_succ, gap_self, add_zero] at h1
      exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    intro i hi
    by_cases h : i = 0
    · simp [h, gap_zero]
    obtain ⟨hd, hs⟩ := gap_step (n := n) (Nat.pos_of_ne_zero h)
    have ha := gap_nonneg hi.le
    have hb := gap_nonneg (show i+1 ≤ n from hi)
    calc
      _ = ((i:ℝ) * (gap n i - gap n (i+1))) * (gap n i + gap n (i+1)) := by ring
      _ ≤ 1 * (gap n i + gap n (i+1)) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ ≤ _ := by linarith
  refine ⟨h1, h2, ?_⟩
  refine (moment_sum n (fun i => gap n i ^ 3) (fun i => 3 * gap n i ^ 2)
    (by simp [gap_zero]) (by simp [gap_self]) ?_).trans ?_
  case refine_2 =>
    rw [← mul_sum]
    rw [sum_range_succ, gap_self, zero_pow (by decide : 2 ≠ 0), add_zero] at h2
    linarith
  intro i hi
  by_cases h : i = 0
  · simp [h, gap_zero]
  obtain ⟨hd, hs⟩ := gap_step (n := n) (Nat.pos_of_ne_zero h)
  have ha := gap_nonneg hi.le
  have hb := gap_nonneg (show i+1 ≤ n from hi)
  calc
    _ = ((i:ℝ) * (gap n i - gap n (i+1))) *
        (gap n i ^ 2 + gap n i * gap n (i+1) + gap n (i+1) ^ 2) := by ring
    _ ≤ 1 * (gap n i ^ 2 + gap n i * gap n (i+1) + gap n (i+1) ^ 2) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ _ := by nlinarith

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
The uniform rational frequency bound is from goldbach-proofs,
Goldbach.VinogradovThreePrimes, Apache-2.0. -/

namespace PyramidCount
open Finset Filter GoldbachMajorArc GoldbachMajorArc.Polylog
open scoped Topology
noncomputable section

def theta (m : ℕ) : ℝ := ∑ k ∈ range (m+1), primeWeight k

lemma logPowerSmall (k : ℕ) :
    Tendsto (fun n : ℕ => (Real.log n) ^ k / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.rpow_natCast, Real.rpow_one] using
    ((isLittleO_log_rpow_rpow_atTop (k : ℝ) (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))

lemma theta_error (m n : ℕ) (hm : m ≤ n) :
    |theta m - m| ≤ prefixError n 0 (unitMean 1 0) + 1 := by
  have hu : unitMean 1 0 = 1 := by
    simp [unitMean, phase]
  have h := Finset.le_sup' (s := range (n+2))
    (fun r => ‖∑ k ∈ range r, centerErrorTerm 0 (unitMean 1 0) k‖)
    (show m+1 ∈ range (n+2) from mem_range.mpr (by omega))
  change ‖∑ k ∈ range (m+1), centerErrorTerm 0 (unitMean 1 0) k‖ ≤
    prefixError n 0 (unitMean 1 0) at h
  have he : (∑ k ∈ range (m+1), centerErrorTerm 0 (unitMean 1 0) k) =
      ((theta m - (m+1 : ℝ) : ℝ) : ℂ) := by
    simp [theta, centerErrorTerm, hu, phase, sum_sub_distrib]
  rw [he, Complex.norm_real, Real.norm_eq_abs] at h
  refine (abs_sub_le (theta m) ((m:ℝ)+1) m).trans (add_le_add h ?_)
  simp

theorem theta_uniform (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n →
      |theta m - m| ≤ (n : ℝ) / (Real.log n)^k := by
  obtain ⟨M, _, hM⟩ := uniform_prefix_error 1 k (by decide)
  have ht := (envelope_saving 1 k M).add (logPowerSmall k)
  rw [add_zero] at ht
  filter_upwards [hM, ht.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 2]
      with n h e hn
  intro m hm
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp := Real.log_pos hn'
  have hc : 1 ≤ cutoff 1 n := by
    rw [cutoff, pow_one]
    exact Nat.log_pos (by decide) (by omega)
  have hh := h 1 0 (by decide) hc
  simp only [Nat.cast_zero, zero_div, Nat.cast_one, one_mul] at hh
  refine (theta_error m n hm).trans ((add_le_add_left hh 1).trans ?_)
  change (Real.log n)^k * errorEnvelope 1 k M n / n + (Real.log n)^k / n < 1 at e
  rw [← add_div, div_lt_iff₀ (by linarith : (0:ℝ) < n), one_mul] at e
  rw [le_div_iff₀ (by positivity)]
  linarith

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Uses the logarithmic prime weights of the goldbach-proofs community, Apache-2.0.
The cubic identity avoids division at the lower endpoint. -/

namespace PyramidCount
open Finset Real Filter GoldbachMajorArc
noncomputable section

lemma abel_bound (u f : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (A : ℝ) (ha : 0 ≤ A)
    (hu : ∀ m ≤ n, |∑ i ∈ range m, u i| ≤ A)
    (hf : ∀ i < n, 0 ≤ f i)
    (hdec : ∀ i, i+1 < n → f (i+1) ≤ f i)
    (m : ℕ) (hm : m ≤ n) :
    |∑ i ∈ range m, u i * f i| ≤ A * f 0 + 0 := by
  let S (j : ℕ) := ∑ i ∈ range j, u i
  let T (j : ℕ) := ∑ i ∈ range j, u i * f i
  have key (j : ℕ) (hj : j < n) :
      |T j - S j * f j| ≤ A * (f 0 - f j) := by
    induction j with
    | zero => simp [T, S]
    | succ j ih =>
      have hs : T (j+1) - S (j+1) * f (j+1) =
          T j - S j * f j + S (j+1) * (f j - f (j+1)) := by
        simp only [T, S, sum_range_succ]
        ring
      rw [hs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hdec j hj))]
      have hh : |S (j+1)| ≤ A := hu _ hj.le
      linarith [ih (by omega), mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (hdec j hj))]
  cases m with
  | zero =>
    simp only [range_zero, sum_empty, abs_zero, add_zero]
    exact mul_nonneg ha (hf 0 (by omega))
  | succ m =>
    have e : T (m+1) = T m - S m * f m + S (m+1) * f m := by
      simp only [S, T, sum_range_succ]
      ring
    change |T (m+1)| ≤ _
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have hfm := hf m hm
    rw [abs_mul, abs_of_nonneg hfm]
    have hh : |S (m+1)| ≤ A := hu _ hm
    linarith [key m hm, mul_le_mul_of_nonneg_right hh hfm]

def poly (n i : ℕ) : ℝ :=
  log n ^ 2 + log n * gap n (i+1) + gap n (i+1) ^ 2

def indicator (i : ℕ) : ℝ := if i.Prime then 1 else 0

lemma cubic_identity (n i : ℕ) :
    log n ^ 3 * indicator (i+1) =
      (primeWeight (i+1) - 1) * poly n i + poly n i +
      indicator (i+1) * gap n (i+1) ^ 3 := by
  by_cases h : (i+1).Prime
  · simp only [indicator, primeWeight, h, ↓reduceIte, poly, gap, Nat.succ_ne_zero]
    ring
  · simp [indicator, primeWeight, h]

lemma sum_indicator (m : ℕ) :
    (∑ i ∈ range m, indicator (i+1)) = (m.primeCounting : ℝ) := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range,
    card_filter, sum_range_succ', Nat.cast_add, Nat.cast_sum]
  simp [indicator]

lemma sum_gap (n m : ℕ) :
    (∑ i ∈ range m, gap n (i+1)) = m * log n - log m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, gap, ite_eq_right (Nat.succ_ne_zero m),
      Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_succ]
    ring

lemma sum_theta_sub (m : ℕ) :
    (∑ i ∈ range m, (primeWeight (i+1) - 1)) = theta m - m := by
  simp [sum_sub_distrib, theta, sum_range_succ', primeWeight]

lemma poly_error {n : ℕ} (hn : 1 ≤ n) (A : ℝ) (ha : 0 ≤ A)
    (hθ : ∀ m ≤ n, |theta m - m| ≤ A) (m : ℕ) (hm : m ≤ n) :
    |∑ i ∈ range m, (primeWeight (i+1) - 1) * poly n i| ≤ A * (3 * log n ^ 2) := by
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have hp : poly n 0 = 3 * log n ^ 2 := by simp [poly, gap]; ring
  rw [← hp, ← add_zero (A * poly n 0)]
  refine abel_bound _ _ n hn A ha ?_ ?_ ?_ m hm
  · intro j hj
    rw [sum_theta_sub]
    exact hθ j hj
  · intro j hj
    have := gap_nonneg (show j+1 ≤ n from hj)
    unfold poly
    positivity
  · intro i hi
    have h := (gap_step (n := n) (Nat.succ_pos i)).1
    have hg := gap_nonneg (show i+1+1 ≤ n from hi)
    unfold poly
    gcongr

lemma remainder_bound {n m : ℕ} (hm : m ≤ n) :
    0 ≤ ∑ i ∈ range m, (gap n (i+1)^2 + indicator (i+1) * gap n (i+1)^3) ∧
    (∑ i ∈ range m, (gap n (i+1)^2 + indicator (i+1) * gap n (i+1)^3)) ≤
      8 * (n:ℝ) := by
  have hg (i : ℕ) (hi : i ∈ range n) : 0 ≤ gap n (i+1) := gap_nonneg (mem_range.mp hi)
  constructor
  · apply sum_nonneg
    intro i hi
    have := hg i (range_mono hm hi)
    unfold indicator
    split <;> positivity
  calc
    _ ≤ ∑ i ∈ range m, (gap n (i+1)^2 + gap n (i+1)^3) := by
      apply sum_le_sum
      intro i hi
      have := hg i (range_mono hm hi)
      unfold indicator
      split <;> simp [pow_nonneg this]
    _ ≤ ∑ i ∈ range n, (gap n (i+1)^2 + gap n (i+1)^3) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono hm)
      intro i hi _
      have := hg i hi
      positivity
    _ ≤ _ := by
      obtain ⟨_, h2, h3⟩ := moments n
      simp only [sum_range_succ', gap_zero, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 3 ≠ 0), add_zero] at h2 h3
      rw [sum_add_distrib]
      linarith

theorem prime_expansion :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n,
      |log n ^ 3 * m.primeCounting - (log n ^ 2 * m +
        log n * (m * log n - log m.factorial))| ≤ 11 * (n:ℝ) := by
  filter_upwards [theta_uniform 2, eventually_ge_atTop 2] with n hθ hn
  intro m hm
  have hl : 0 < log n := log_pos (by exact_mod_cast hn)
  have he := poly_error (by omega : 1 ≤ n) _ (by positivity) hθ m hm
  rw [show (n:ℝ) / log n ^ 2 * (3 * log n ^ 2) = 3 * n by field_simp] at he
  obtain ⟨h0, h1⟩ := remainder_bound hm
  rw [← sum_indicator, ← sum_gap]
  have eid :
      log n ^ 3 * (∑ i ∈ range m, indicator (i+1)) -
        (log n ^ 2 * m + log n * ∑ i ∈ range m, gap n (i+1)) =
      (∑ i ∈ range m, (primeWeight (i+1) - 1) * poly n i) +
      ∑ i ∈ range m, (gap n (i+1)^2 + indicator (i+1) * gap n (i+1)^3) := by
    rw [mul_sum, show log n ^ 2 * m = ∑ _i ∈ range m, log n ^ 2 by simp [mul_comm],
      mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [cubic_identity]
    unfold poly
    ring
  rw [eid]
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg h0]; linarith)

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026, section 2.
The permanent inequality is due to the goldbach-proofs community, Apache-2.0.
We allow the closing column in every row. -/

namespace PyramidCount

open Finset
noncomputable section

def Rows (n : ℕ) := {σ : Equiv.Perm (Fin n) | (∀ i, i.val = 0 → (σ i).val = 0) ∧
    (∀ i, i.val+1 = n → (σ i).val+1 = n) ∧
    ∀ i j, i.val+1 = j.val → Nat.Prime ((σ i).val + (σ j).val + 2)}

def count (n : ℕ) : ℕ := Nat.card (Rows n)

variable {n : ℕ}

def arc (i j : Fin n) : ℕ :=
  if j.val = 0 ∨ Nat.Prime (i.val + j.val + 2) then 1 else 0

def degree (i : Fin n) := ∑ j, arc i j

def closeRow (σ : Rows n) : Equiv.Perm (Fin n) :=
  σ.val.symm.trans ((finRotate n).trans σ.val)

lemma closeRow_step (σ : Rows n) (i : Fin n) :
    closeRow σ (σ.val i) = σ.val (finRotate n i) := by
  simp [closeRow]

lemma closeRow_injective : Function.Injective (closeRow (n := n)) := by
  cases n with
  | zero =>
    intro σ τ _
    apply Subtype.ext
    exact Equiv.ext fun i => Fin.elim0 i
  | succ n =>
    intro σ τ h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    induction i using Fin.induction with
    | zero => exact Fin.ext ((σ.property.1 0 rfl).trans (τ.property.1 0 rfl).symm)
    | succ j hj =>
      have hr : finRotate (n+1) j.castSucc = j.succ := by
        apply Fin.ext
        rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last j)]
        rfl
      rw [← hr, ← closeRow_step, ← closeRow_step, h, hj]

lemma closeRow_arc (σ : Rows n) (i : Fin n) : arc i (closeRow σ i) = 1 := by
  obtain ⟨j, rfl⟩ := σ.val.surjective i
  rw [closeRow_step, arc, ite_eq_left]
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    by_cases h : j = Fin.last n
    · exact Or.inl (σ.property.1 _ (by rw [h, finRotate_last]; rfl))
    · exact Or.inr (σ.property.2.2 _ _ (coe_finRotate_of_ne_last h).symm)

lemma degree_pos (i : Fin n) : 1 ≤ degree i := by
  let z : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  calc
    1 = arc i z := by simp [arc, z]
    _ ≤ degree i := single_le_sum (f := arc i) (fun _ _ => Nat.zero_le _) (mem_univ z)

lemma degree_bounds (i : Fin n) :
    let v := i.val + 1
    Nat.primeCounting (v+n) ≤ Nat.primeCounting v + degree i ∧
    Nat.primeCounting v + degree i ≤ Nat.primeCounting (v+n) + 1 := by
  let v := i.val + 1
  let f (k : ℕ) : ℕ := if k.Prime then 1 else 0
  have eq (m : ℕ) : Nat.primeCounting m = ∑ k ∈ range (m+1), f k := by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range, card_filter]
  have split : Nat.primeCounting (v+n) =
      Nat.primeCounting v + ∑ j : Fin n, f (v+1+j.val) := by
    rw [eq, eq, show v + n + 1 = v + 1 + n by omega, sum_range_add,
      Fin.sum_univ_eq_sum_range (fun j => f (v+1+j))]
  have arg (j : Fin n) : v+1+j.val = i.val+j.val+2 := by unfold v; omega
  change Nat.primeCounting (v+n) ≤ Nat.primeCounting v + degree i ∧
    Nat.primeCounting v + degree i ≤ Nat.primeCounting (v+n) + 1
  rw [split, add_assoc (Nat.primeCounting v) _ 1]
  constructor
  · apply Nat.add_le_add_left
    apply sum_le_sum
    intro j _
    rw [arg]
    by_cases hp : Nat.Prime (i.val+j.val+2)
    · simp [arc, f, hp]
    · simp [arc, f, hp]
  · apply Nat.add_le_add_left
    let z : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    have one : (∑ j : Fin n, if j = z then (1 : ℕ) else 0) = 1 := by simp
    conv_rhs => rhs; rw [← one]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [arg]
    have hz : j = z ↔ j.val = 0 := Fin.ext_iff
    simp only [hz]
    by_cases hp : Nat.Prime (i.val+j.val+2) <;> by_cases hj : j.val = 0 <;> simp [arc, f, hp, hj]

lemma count_le_permanent (n : ℕ) :
    (count n : ℝ) ≤ ∑ π : Equiv.Perm (Fin n), ∏ i, (arc i (π i) : ℝ) := by
  classical
  let S := (univ : Finset (Rows n)).image closeRow
  have hcard : S.card = count n := by
    rw [show S = _ from rfl, card_image_of_injective _ closeRow_injective, card_univ,
      count, Nat.card_eq_fintype_card]
  calc
    (count n : ℝ) = ∑ π ∈ S, ∏ i, (arc i (π i) : ℝ) := by
      rw [← hcard]
      symm
      convert sum_congr (s₁ := S) rfl (g := fun _ => (1:ℝ)) ?_ using 1
      · simp
      intro π hπ
      obtain ⟨σ, _, rfl⟩ := mem_image.mp hπ
      simp [closeRow_arc]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => by positivity)

theorem count_bregman (hn : 1 ≤ n) :
    (count n : ℝ) ≤ ∏ i : Fin n, ((degree i).factorial : ℝ) ^ (1 / (degree i : ℝ)) := by
  refine (count_le_permanent n).trans ?_
  convert Conjectures.Goldbach.Bregman1973MincPermanentUpperBound n hn arc
    (fun i j => by unfold arc; split <;> simp) degree_pos using 1
  congr 2
  exact Subsingleton.elim _ _
  rfl

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
The sum of logarithms of factorials is estimated by a discrete difference. -/

namespace PyramidCount
open Real Finset Filter
noncomputable section

def primitive (x : ℝ) := x^2 / 2 * (log x - 3 / 2)
def area (m : ℕ) := ∑ j ∈ range m, log (j+1).factorial

lemma primitive_step (m : ℕ) :
    |log (m+1).factorial - (primitive (m+1) - primitive m)| ≤ 3 + 2 * log (m+1) := by
  have hf := factorial_error (m+1) (by omega)
  rw [Nat.cast_succ] at hf
  cases m with
  | zero =>
    norm_num [primitive]
  | succ m =>
    let x : ℝ := ↑(m+1 : ℕ)
    have hx : 1 ≤ x := by unfold x; exact_mod_cast Nat.succ_pos m
    have hp : 0 < x := by linarith
    have hs : 0 < x+1 := by linarith
    have h0 := log_nonneg (show 1 ≤ x+1 by linarith)
    have ha := mul_le_mul_of_nonneg_left (log_step x (x+1) hp hs) hp.le
    have hb := mul_le_mul_of_nonneg_left (log_step (x+1) x hs hp) hp.le
    have hc := log_step x (x+1) hp hs
    change |log (m+1+1).factorial - (primitive (x+1) - primitive x)| ≤ 3 + 2 * log (x+1)
    change 1 ≤ log (m+1+1).factorial - (x+1) * (log (x+1) - 1) ∧
      log (m+1+1).factorial - (x+1) * (log (x+1) - 1) ≤ 1 + log (x+1) at hf
    unfold primitive
    rw [abs_le]
    constructor <;> linarith

lemma area_error (m : ℕ) : |area m - primitive m| ≤ m * (3 + 2 * log m) := by
  induction m with
  | zero => simp [area, primitive]
  | succ m ih =>
    have hm : log m ≤ log ((m:ℝ)+1) := by
      by_cases h : m = 0
      · simp [h]
      exact log_le_log (by positivity) (by linarith)
    rw [show area (m+1) = area m + log (m+1).factorial from sum_range_succ _ _, Nat.cast_succ]
    rw [show area m + log (m+1).factorial - primitive (m+1) =
      (area m - primitive m) + (log (m+1).factorial - (primitive (m+1) - primitive m)) by ring]
    have he := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) m)
    exact (abs_add_le _ _).trans (by linarith [primitive_step m])

def corr (n v : ℕ) : ℝ :=
  n * log (2 * (n:ℝ)) - log (v+n).factorial + log v.factorial

lemma corr_sum (n : ℕ) :
    (∑ i : Fin n, corr n (i.val+1)) =
      n * (n * log (2 * (n:ℝ))) - area (2*n) + 2 * area n := by
  have he : area (2*n) = area n + ∑ i ∈ range n, log (i+1+n).factorial := by
    unfold area
    rw [two_mul, sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show n+i+1 = i+1+n by omega]
  rw [Fin.sum_univ_eq_sum_range (fun j => corr n (j+1)), he]
  simp only [corr, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, area]
  ring

lemma corr_average {n : ℕ} (hn : 0 < n) :
    |(∑ i : Fin n, corr n (i.val+1)) - (3/2 - log 2) * n^2| ≤
      4 * n * (3 + 2 * log (2 * (n:ℝ))) := by
  have hp : 0 < (n:ℝ) := by positivity
  have h := area_error (2*n)
  push_cast at h
  have e := area_error n
  have he := mul_le_mul_of_nonneg_left
    (log_le_log hp (show (n:ℝ) ≤ 2*n by linarith)) hp.le
  rw [corr_sum]
  rw [abs_le] at h e ⊢
  unfold primitive at h e
  rw [log_mul (by norm_num) hp.ne'] at h he ⊢
  constructor <;> linarith

lemma corr_bounds {n v : ℕ} (hv : v ≤ n) :
    0 ≤ corr n v ∧ corr n v ≤ 2 * (n:ℝ) := by
  have get (k : ℕ) (hk : k ≤ 2*n) :
      0 ≤ (∑ i ∈ range k, gap (2*n) (i+1)) ∧
      (∑ i ∈ range k, gap (2*n) (i+1)) ≤ 2 * (n:ℝ) := by
    have h := (moments (2*n)).1
    rw [sum_range_succ', gap_zero, add_zero, Nat.cast_mul, Nat.cast_ofNat] at h
    have h0 (i : ℕ) (hi : i ∈ range (2*n)) : 0 ≤ gap (2*n) (i+1) :=
      gap_nonneg (mem_range.mp hi)
    exact ⟨sum_nonneg fun i hi => h0 i (range_mono hk hi),
      (sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i hi _ => h0 i hi)).trans h⟩
  have h := get (v+n) (by omega)
  have h' := get v (by omega)
  have hs : (∑ i ∈ range v, gap (2*n) (i+1)) ≤ ∑ i ∈ range (v+n), gap (2*n) (i+1) := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right v n))
    intro i hi _
    exact gap_nonneg (by have := mem_range.mp hi; omega)
  simp only [sum_gap, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add] at h h' hs
  unfold corr
  constructor <;> linarith

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
The extra closing column changes each degree by at most one. -/

namespace PyramidCount
open Real Finset Filter
noncomputable section

def scale (n : ℕ) := log (2 * (n:ℝ))

lemma scale_eventually :
    ∀ᶠ n : ℕ in atTop, 10 ≤ scale n ∧ scale n ^ 4 ≤ n := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  have hp := (logPowerSmall 4).comp ht
  filter_upwards [hl.eventually_ge_atTop 10, hp.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/2 by norm_num)), eventually_ge_atTop 1] with n hn he h
  simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat] at hn he
  rw [div_lt_iff₀ (by positivity)] at he
  exact ⟨hn, by unfold scale; linarith⟩

lemma scale_bounds {n : ℕ} (hl : 10 ≤ scale n) (hp : scale n ^ 4 ≤ n) :
    scale n ^ 3 ≤ n ∧ 4 * scale n * (3 + 2 * scale n) ≤ n := by
  have h : 0 ≤ scale n := by linarith
  have h1 : 10 * scale n ^ 3 ≤ scale n ^ 4 := by
    linarith [mul_le_mul_of_nonneg_right hl (pow_nonneg h 3)]
  have h2 : 10 * scale n ^ 2 ≤ scale n ^ 3 := by
    linarith [mul_le_mul_of_nonneg_right hl (pow_nonneg h 2)]
  have h3 : 10 * scale n ≤ scale n ^ 2 := by nlinarith
  constructor <;> linarith

theorem degree_expansion :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
      |scale n ^ 3 * degree i - (scale n ^ 2 * n + scale n * corr n (i.val+1))| ≤
        45 * (n:ℝ) := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  filter_upwards [ht.eventually prime_expansion, scale_eventually] with n h hs
  intro i
  let v := i.val+1
  have hv : v ≤ n := i.isLt
  have h1 := h v (by omega)
  have h2 := h (v+n) (by omega)
  have h3 := degree_bounds i
  change (v+n).primeCounting ≤ v.primeCounting + degree i ∧
    v.primeCounting + degree i ≤ (v+n).primeCounting + 1 at h3
  have hd : ((v+n).primeCounting:ℝ) ≤ v.primeCounting + (degree i : ℝ) ∧
      (v.primeCounting:ℝ) + degree i ≤ (v+n).primeCounting + (1:ℝ) := by exact_mod_cast h3
  have hs3 := (scale_bounds hs.1 hs.2).1
  have h0 : 0 ≤ scale n ^ 3 := pow_nonneg (by linarith [hs.1]) _
  have hb := mul_le_mul_of_nonneg_left hd.1 h0
  have hc := mul_le_mul_of_nonneg_left hd.2 h0
  rw [abs_le] at h1 h2 ⊢
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add] at h1 h2
  unfold corr scale at *
  dsimp only [v] at *
  constructor <;> linarith only [hb, hc, h1, h2, hs3, Nat.cast_nonneg (α := ℝ) n]

theorem degree_summary :
    ∀ᶠ n : ℕ in atTop,
      (∀ i : Fin n, (n:ℝ) ≤ 2 * scale n * degree i) ∧
      |scale n ^ 3 * (∑ i : Fin n, (degree i : ℝ)) -
        (scale n ^ 2 * (n:ℝ)^2 + scale n * (3/2 - log 2) * n^2)| ≤ 46 * (n:ℝ)^2 := by
  filter_upwards [degree_expansion, scale_eventually, eventually_ge_atTop 1] with n h hs hn
  have hl : 0 < scale n := by linarith [hs.1]
  have hn0 : 0 < (n:ℝ) := by positivity
  constructor
  · intro i
    have hc := mul_nonneg hl.le (corr_bounds (show i.val+1 ≤ n from i.isLt)).1
    have he := (abs_le.mp (h i)).1
    have hsq : 90 ≤ scale n ^ 2 := by nlinarith [hs.1]
    apply le_of_mul_le_mul_left _ (pow_pos hl 2)
    linarith only [hc, he, mul_le_mul_of_nonneg_right hsq hn0.le]
  have hsum := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun i _ => h i))
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have ha := corr_average hn
  have hc := (scale_bounds hs.1 hs.2).2
  rw [abs_le] at hsum ha ⊢
  change -(4 * n * (3 + 2 * scale n)) ≤ _ ∧ _ ≤ 4 * n * (3 + 2 * scale n) at ha
  have hlow := mul_le_mul_of_nonneg_left ha.1 hl.le
  have hupp := mul_le_mul_of_nonneg_left ha.2 hl.le
  have he := mul_le_mul_of_nonneg_left hc hn0.le
  constructor <;> linarith only [hsum, hlow, hupp, he]

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Uses the goldbach-proofs community Brégman inequality, Apache-2.0. -/

namespace PyramidCount
open Real Finset Filter
noncomputable section

lemma degree_le {n : ℕ} (i : Fin n) : degree i ≤ n := by
  calc
    degree i ≤ ∑ _ : Fin n, (1 : ℕ) := by
      apply sum_le_sum
      intro j _
      unfold arc
      split <;> simp
    _ = _ := by simp

lemma tangent_row {n : ℕ} (i : Fin n) (hs : 10 ≤ scale n)
    (hp : scale n ^ 4 ≤ n) (hd : (n:ℝ) ≤ 2 * scale n * degree i) :
    1 / (degree i : ℝ) * log (degree i).factorial ≤
      log n - log (scale n) - 2 + scale n / n * degree i + 4 / scale n ^ 2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hpos : 0 < (degree i:ℝ) := by exact_mod_cast degree_pos i
  have hl : 0 < scale n := by linarith
  have hlog : log (degree i) ≤ scale n := by
    apply log_le_log hpos
    have hi : (degree i:ℝ) ≤ n := by exact_mod_cast degree_le i
    linarith
  have hrem : (1 + log (degree i)) / degree i ≤ 4 / scale n ^ 2 := by
    rw [div_le_div_iff₀ hpos (by positivity)]
    apply le_of_mul_le_mul_left _ hl
    linarith only [hd, hp, mul_le_mul_of_nonneg_right (show 1 + log (degree i) ≤
      2 * scale n by linarith) (pow_nonneg hl.le 3)]
  refine (log_factorial_tangent _ (degree_pos i) (n / scale n) (by positivity)).trans ?_
  rw [log_div hn.ne' hl.ne', show ((degree i:ℝ) - n / scale n) / (n / scale n) =
    scale n / n * degree i - 1 by field_simp]
  linarith

lemma log_count_le {n : ℕ} (hn : 1 ≤ n) (hc : 0 < count n) :
    log (count n) ≤ ∑ i : Fin n, (1 / (degree i : ℝ)) * log (degree i).factorial := by
  have h := log_le_log (by positivity : 0 < (count n:ℝ)) (count_bregman hn)
  rw [log_prod (fun i _ => (Real.rpow_pos_of_pos (by positivity :
    (0:ℝ) < (degree i).factorial) (1 / (degree i:ℝ))).ne')] at h
  refine h.trans (sum_le_sum fun i _ => ?_)
  rw [log_rpow (by positivity)]

lemma average_tangent {H N S : ℝ} (hp : 0 < H) (hn : 0 < N)
    (hs : |H^3 * S - (H^2 * N^2 + H * (3/2 - log 2) * N^2)| ≤ 46 * N^2) :
    H / N * S ≤ N + N * ((3/2 - log 2) / H) + 46*N/H^2 := by
  field_simp
  linarith [(abs_le.mp hs).2]

lemma scale_correction {n : ℕ} (hn : 1 < n) :
    -log (scale n) + (3/2 - log 2) / scale n ≤
      -log (log n) + (3/2 - 2 * log 2) / log n := by
  have hp : 0 < log n := log_pos (by exact_mod_cast hn)
  have he : scale n = log 2 + log n := log_mul (by norm_num) (by positivity)
  have hl : log n ≤ scale n := by linarith [log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
  have hh := hp.trans_le hl
  have h1 : log (log n) - log (scale n) ≤ -log 2 / scale n := by
    rw [le_div_iff₀ hh, mul_comm]
    exact (log_step _ _ hh hp).trans (by linarith)
  have h2 : (3/2 - 2 * log 2) / scale n ≤ (3/2 - 2 * log 2) / log n :=
    div_le_div_of_nonneg_left (by linarith [Real.log_two_lt_d9]) hp hl
  rw [show (3/2 - log 2) / scale n = (3/2 - 2 * log 2) / scale n + log 2 / scale n
    by ring]
  rw [neg_div] at h1
  linarith

theorem upper :
    ∀ᶠ n : ℕ in atTop, 0 < count n →
      log (count n) - n * (log n - log (log n) - 1 + (3/2 - 2 * log 2) / log n)
        ≤ 50 * n / (log n)^2 := by
  filter_upwards [scale_eventually, degree_summary, eventually_ge_atTop 2] with n hs hd hn
  intro hc
  have hp : (0:ℝ) < n := by positivity
  have hl : 0 < log n := log_pos (by exact_mod_cast hn)
  have he : log n ≤ scale n := log_le_log hp (by linarith)
  have hh := hl.trans_le he
  have hr : 50 * n / scale n ^ 2 ≤ 50 * n / (log n)^2 := by gcongr
  have h := (log_count_le (by omega : 1 ≤ n) hc).trans
    (sum_le_sum (fun i _ => tangent_row i hs.1 hs.2 (hd.1 i)))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h
  have h1 := average_tangent hh hp hd.2
  have h2 := mul_le_mul_of_nonneg_left (scale_correction (show 1 < n from hn)) hp.le
  apply le_trans _ hr
  simp only [div_eq_mul_inv] at h h1 h2 ⊢
  linarith only [h, h1, h2]

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
We use the rational and minor arc estimates of goldbach-proofs,
Goldbach.VinogradovThreePrimes, Apache-2.0. -/

namespace PyramidCount
open Finset Filter GoldbachMajorArc GoldbachMajorArc.Polylog
open scoped Topology
noncomputable section

lemma ram_size (q : ℕ) (hq : 0 < q) :
    ‖ram q 1‖ ≤ 1 ∧ (ram q 1 = 0 ∨ q ∣ 6 ∨ 4 ≤ q.totient) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p j hp =>
    cases j with
    | zero => simp [ram_one]
    | succ k =>
      cases k with
      | zero =>
        rw [pow_one, ram_prime hp, ite_eq_right hp.not_dvd_one, zero_sub, norm_neg, norm_one,
          Nat.totient_prime hp]
        refine ⟨le_rfl, Or.inr ?_⟩
        have h := hp.two_le
        have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
        by_cases h2 : p = 2
        · subst p; exact Or.inl (by decide)
        by_cases h3 : p = 3
        · subst p; exact Or.inl (by decide)
        exact Or.inr (by omega)
      | succ t =>
        have h (k : ℕ) : ¬ p^(k+1) ∣ 1 := fun e =>
          hp.not_dvd_one ((dvd_pow_self p (Nat.succ_ne_zero k)).trans e)
        rw [ram_primePower _ _ _ hp, ite_eq_right (h _), ite_eq_right (h _)]
        simp
  | coprime a b ha hb hab ia ib =>
    obtain ⟨ha1,ha2⟩ := ia (by omega)
    obtain ⟨hb1,hb2⟩ := ib (by omega)
    rw [ram_mul (by omega) (by omega) hab]
    refine ⟨?_,?_⟩
    · rw [norm_mul]
      exact (mul_le_mul ha1 hb1 (norm_nonneg _) zero_le_one).trans (by norm_num)
    have ha3 : a.totient ≤ (a*b).totient :=
      Nat.le_of_dvd (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd (dvd_mul_right _ _))
    have hb3 : b.totient ≤ (a*b).totient :=
      Nat.le_of_dvd (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd (dvd_mul_left _ _))
    rcases ha2 with h|h|h
    · exact Or.inl (by rw [h, zero_mul])
    · rcases hb2 with h'|h'|h'
      · exact Or.inl (by rw [h', mul_zero])
      · exact Or.inr (Or.inl (hab.mul_dvd_of_dvd_of_dvd h h'))
      · exact Or.inr (Or.inr (h'.trans hb3))
    · exact Or.inr (Or.inr (h.trans ha3))

lemma unit_bound {a q : ℕ} (hq : 0 < q) (hc : a.Coprime q) :
    (¬ q ∣ 2 → ‖unitMean q a‖ ≤ 1/2) ∧ (¬ q ∣ 6 → ‖unitMean q a‖ ≤ 1/4) := by
  have h := ram_size q hq
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [unitMean_eq_ram hc, norm_div, Complex.norm_natCast]
  constructor
  · intro h2
    have ht : 2 ≤ q.totient := by
      by_contra! hlt
      exact h2 (Nat.dvd_two_of_totient_le_one hq (by omega))
    rw [div_le_iff₀ hp]
    linarith [h.1, show (2:ℝ) ≤ q.totient by exact_mod_cast ht]
  · intro h6
    rcases h.2 with hz|hz|hz
    · rw [hz, norm_zero, zero_div]; norm_num
    · exact (h6 hz).elim
    rw [div_le_iff₀ hp]
    linarith [h.1, show (4:ℝ) ≤ q.totient by exact_mod_cast hz]

lemma major_uniform :
    ∀ᶠ n : ℕ in atTop, ∀ q a : ℕ, 0 < q → q ≤ cutoff 18 n →
    ∀ β : ℝ, |β| ≤ (cutoff 18 n:ℝ) / ((q:ℝ)*n) →
      ‖primeSum n ((a:ℝ)/q+β) - unitMean q a * kernel n β‖ ≤ (n:ℝ)/100 := by
  obtain ⟨M,hM,h⟩ := uniform_prefix_error 18 18 (by decide)
  let C : ℝ := (1+2*Real.pi)*4^18
  have hc : 0 < C := by unfold C; positivity
  have ht := (envelope_saving 18 18 M).const_mul C
  rw [mul_zero] at ht
  filter_upwards [h, eventually_ge_atTop 2, ht.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/100 by norm_num))] with n hn hn2 he
  intro q a hq hqn β hβ
  have hp : (0:ℝ) < q := by positivity
  have hQ : (q:ℝ) ≤ cutoff 18 n := by exact_mod_cast hqn
  have he0 : 0 ≤ errorEnvelope 18 18 M n := by
    have hl := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn2)
    unfold errorEnvelope
    positivity
  have hq' := cutoff_le_log 18 hn2
  rw [mul_pow] at hq'
  have hm : (q:ℝ) + 2*Real.pi*cutoff 18 n ≤ C * Real.log n ^ 18 := by
    unfold C
    linarith [mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ 2 * Real.pi)]
  change C * (Real.log n ^ 18 * errorEnvelope 18 18 M n / n) < 1 / 100 at he
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at he
  calc
    _ ≤ _ := rational_arc_error (a := a) (by omega : 0 < n) hq hβ
    _ ≤ q * errorEnvelope 18 18 M n * (1 + 2 * Real.pi * ((cutoff 18 n:ℝ) / q)) :=
      mul_le_mul_of_nonneg_right (hn q a hq hqn) (by positivity)
    _ = ((q:ℝ) + 2*Real.pi*cutoff 18 n) * errorEnvelope 18 18 M n := by field_simp
    _ ≤ _ := by linarith only [he, mul_le_mul_of_nonneg_right hm he0]

lemma arc_dichotomy :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖primeSum n t‖ ≤ (n:ℝ)/4 ∨
      ∃ q a : ℕ, 0 < q ∧ a ≤ q ∧ a.Coprime q ∧
        ‖primeSum n t‖ ≤ ‖unitMean q a‖ * ‖kernel n (t-a/q)‖ + (n:ℝ)/100 := by
  obtain ⟨N,hN⟩ := GoldbachEstermann.uniformMinorSum 1 (by norm_num)
  rw [show 2*⌈(1:ℝ)⌉₊ + 16 = 18 by norm_num] at hN
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [major_uniform, eventually_ge_atTop N, ht.eventually_ge_atTop 4]
    with n hn h hn4
  intro t ht'
  by_cases ha : t ∈ GoldbachBlockGeometry.arcs (cutoff 18 n) n
  · obtain ⟨q,a,hq,hqn,ha,hc,hβ⟩ := ha
    have he := hn q a hq hqn (t-a/q) hβ
    rw [add_sub_cancel] at he
    refine Or.inr ⟨q,a,hq,ha,hc,?_⟩
    rw [← norm_mul]
    linarith [norm_sub_norm_le (primeSum n t) (unitMean q a * kernel n (t-a/q))]
  · left
    have hh : ‖primeSum n t‖ ≤ (n:ℝ) * Real.log n ^ (-(1:ℝ)) :=
      (hN n h t ht' ha).2
    change 4 ≤ Real.log n at hn4
    rw [Real.rpow_neg (by linarith), Real.rpow_one, ← div_eq_mul_inv] at hh
    exact hh.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hn4)

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
A grid divisible by twelve separates the rational modes of denominator
dividing six from the odd frequencies. The arc estimates are from
goldbach-proofs, Apache-2.0. -/

namespace PyramidCount
open Finset Filter GoldbachMajorArc
open scoped ComplexConjugate
noncomputable section

lemma wave_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma wave_conj (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp
  congr 1
lemma wave_pow (k : ℕ) (x : ℝ) : phase ((k:ℝ)*x) = (phase x)^k := by
  induction k with
  | zero => simp [phase]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, wave_add, ih, pow_succ]

lemma wave_integer (m : ℤ) : phase m = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  push_cast
  ring

lemma wave_ne {x : ℝ} (hx : |x| < 1) (h0 : x ≠ 0) : phase x ≠ 1 := by
  intro he
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp he
  have hpi : (2:ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have h : x = k := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ hpi
    push_cast at hk ⊢
    rw [← hk]
    ring
  rw [h, abs_lt] at hx
  have hl : (-1:ℤ) < k := by exact_mod_cast hx.1
  have hu : k < (1:ℤ) := by exact_mod_cast hx.2
  rw [show k = 0 by omega, Int.cast_zero] at h
  exact h0 h

lemma cancel_wave (n : ℕ) (t : ℝ) (ht : |t| < 1) (hne : t ≠ 0)
    (hz : ∃ z : ℤ, (n:ℝ)*t = z) :
    (∑ k ∈ range n, phase ((k:ℝ)*t)) = 0 := by
  obtain ⟨z,hz⟩ := hz
  simp only [wave_pow]
  rw [geom_sum_eq (wave_ne ht hne), ← wave_pow, hz, wave_integer, sub_self, zero_div]

lemma cancel_kernel {n k a q : ℕ} (hk : 0 < k) (hkn : k < n) (hq : 0 < q)
    (ha : a ≤ q) (hd : q ∣ n) (hne : (k:ℝ)/n ≠ (a:ℝ)/q) :
    ‖kernel n ((k:ℝ)/n - (a:ℝ)/q)‖ = 1 := by
  have hn : 0 < n := hk.trans hkn
  have hk' : (k:ℝ) < n := by exact_mod_cast hkn
  have ht : |(k:ℝ)/n - (a:ℝ)/q| < 1 := by
    have h1 : 0 < (k:ℝ)/n := by positivity
    have h2 : (k:ℝ)/n < 1 := (div_lt_one (by positivity)).mpr hk'
    have h3 : 0 ≤ (a:ℝ)/q := by positivity
    have h4 : (a:ℝ)/q ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
    rw [abs_lt]
    constructor <;> linarith
  have hz : ∃ z : ℤ, (n:ℝ) * ((k:ℝ)/n - (a:ℝ)/q) = z := by
    obtain ⟨b,hb⟩ := hd
    refine ⟨(k:ℤ)-a*b,?_⟩
    rw [mul_sub, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0), hb]
    push_cast
    field_simp
  rw [kernel, sum_range_succ, cancel_wave _ _ ht (sub_ne_zero.mpr hne) hz, zero_add]
  exact Complex.norm_exp_ofReal_mul_I _

def rate (k : ℕ) : ℝ := if Even k then 52/100 else 27/100

theorem grid_bound :
    ∀ᶠ n : ℕ in atTop, 12 ∣ n → ∀ k : ℕ, 0 < k → k < n → 2*k ≠ n →
      ‖primeSum n ((k:ℝ)/n)‖ ≤ rate k * n := by
  filter_upwards [arc_dichotomy, eventually_ge_atTop 100] with n h hn
  intro hd k hk hkn hk2
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have ht : (k:ℝ)/n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hkn.le)⟩
  rcases h _ ht with h|⟨q,a,hq,ha,hc,h⟩
  · unfold rate
    split <;> linarith
  have hb := unit_bound hq hc
  have hu := BulkCircle.norm_kernel_le n ((k:ℝ)/n - (a:ℝ)/q)
  have h0 := norm_nonneg (kernel n ((k:ℝ)/n - (a:ℝ)/q))
  by_cases h6 : q ∣ 6
  · have h12 : q ∣ n := h6.trans ((by decide : 6 ∣ 12).trans hd)
    by_cases he : (k:ℝ)/n = (a:ℝ)/q
    · have he' := (div_eq_div_iff (by positivity : (n:ℝ) ≠ 0)
        (by positivity : (q:ℝ) ≠ 0)).mp he
      have hm : k*q = a*n := by exact_mod_cast he'
      have h2 : ¬ q ∣ 2 := by
        intro ht
        obtain ⟨b,hb'⟩ := ht
        have he2 : 2*k = (a*b)*n := by
          calc
            _ = (k*q)*b := by rw [hb']; ring
            _ = _ := by rw [hm]; ring
        have hlt : a*b < 2 := Nat.lt_of_mul_lt_mul_right (by rw [← he2]; omega)
        have hab : a*b = 1 := by
          have : a*b ≠ 0 := by intro h'; rw [h',zero_mul] at he2; omega
          omega
        rw [hab, one_mul] at he2
        exact hk2 he2
      have hkE : Even k := by
        obtain ⟨b,hb'⟩ := h6
        obtain ⟨d,hd'⟩ := hd
        refine ⟨a*b*d, Nat.eq_of_mul_eq_mul_right hq ?_⟩
        rw [hm, hd', show 12 = 2*(q*b) by omega]
        ring
      rw [rate, ite_eq_left hkE]
      linarith [mul_le_mul_of_nonneg_right (hb.1 h2) h0]
    · rw [cancel_kernel hk hkn hq ha h12 he, mul_one] at h
      have hs := BulkCircle.unitMean_norm q a hq
      unfold rate
      split <;> linarith
  · have hs := mul_le_mul_of_nonneg_right (hb.2 h6) h0
    unfold rate
    split <;> linarith

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Parity splitting on a finite Fourier grid, with the exponential convention
of the goldbach-proofs community, Apache-2.0. -/

namespace PyramidCount
open Finset GoldbachMajorArc
open scoped ComplexConjugate
noncomputable section

lemma half_phase (k : ℕ) :
    phase ((k:ℝ)*(1/2)) = if Even k then 1 else -1 := by
  have h : phase (1/2) = -1 := by
    unfold phase
    convert Complex.exp_pi_mul_I using 2
    push_cast
    ring
  rw [wave_pow, h]
  rcases Nat.even_or_odd k with he|ho
  · rw [ite_eq_left he, he.neg_one_pow]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), ho.neg_one_pow]

lemma rate_phase (k : ℕ) (t : ℝ) :
    (rate k : ℂ) * phase (k*t) = 79/200 * phase (k*t) + 1/8 * phase (k*(t+1/2)) := by
  rw [mul_add, wave_add, half_phase, rate]
  split <;> push_cast <;> ring

lemma weighted_ortho {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) (u v : ℕ)
    (hu : 2*u < n) (hv : 2*v < n) :
    (∑ k ∈ range n, (rate k:ℂ) * phase (k * ((u:ℝ)/n - (v:ℝ)/n))) =
      if u = v then 79/200 * (n:ℂ) else 0 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hu' : (u:ℝ)/n < 1/2 := by
    rw [div_lt_div_iff₀ hn' (by norm_num)]
    linarith [show 2*(u:ℝ) < n by exact_mod_cast hu]
  have hv' : (v:ℝ)/n < 1/2 := by
    rw [div_lt_div_iff₀ hn' (by norm_num)]
    linarith [show 2*(v:ℝ) < n by exact_mod_cast hv]
  have hu0 : 0 ≤ (u:ℝ)/n := by positivity
  have hv0 : 0 ≤ (v:ℝ)/n := by positivity
  have hz : ∃ z : ℤ, (n:ℝ) * (u/n - v/n + 1/2) = z := by
    obtain ⟨b,hb⟩ := h2
    refine ⟨(u:ℤ)-v+b,?_⟩
    rw [mul_add, mul_sub, mul_div_cancel₀ _ hn'.ne', mul_div_cancel₀ _ hn'.ne', hb]
    push_cast
    ring
  simp only [rate_phase, sum_add_distrib, ← mul_sum]
  rw [cancel_wave n _ (by rw [abs_lt]; constructor <;> linarith) (by linarith) hz,
    mul_zero, add_zero]
  by_cases h : u = v
  · simp [h, phase, mul_comm]
  have hne : (u:ℝ)/n - v/n ≠ 0 := by
    rw [sub_ne_zero, Ne, div_left_inj₀ hn'.ne']
    exact_mod_cast h
  have hz' : ∃ z : ℤ, (n:ℝ) * (u/n - v/n) = z := by
    refine ⟨(u:ℤ)-v,?_⟩
    rw [mul_sub, mul_div_cancel₀ _ hn'.ne', mul_div_cancel₀ _ hn'.ne']
    push_cast
    rfl
  rw [cancel_wave n _ (by rw [abs_lt]; constructor <;> linarith) hne hz', ite_eq_right h, mul_zero]

variable {I J : Type} [Fintype I] [Fintype J]

def modes (n : ℕ) (v : I → ℕ) (a : I → ℝ) (k : ℕ) : ℂ :=
  ∑ i, (a i:ℂ) * phase ((k:ℝ) * (v i / (n:ℝ)))

lemma swap_three (s : Finset ℕ) (F : ℕ → I → J → ℂ) :
    (∑ k ∈ s, ∑ i, ∑ j, F k i j) = ∑ i, ∑ j, ∑ k ∈ s, F k i j := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

lemma energy {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) (v : I → ℕ) (a : I → ℝ)
    (hv : ∀ i, 2 * v i < n) (hinj : Function.Injective v) :
    (∑ k ∈ range n, rate k * ‖modes n v a k‖ ^ 2) = 79/200 * n * ∑ i, a i ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have e (k : ℕ) : (rate k:ℂ) * (‖modes n v a k‖:ℂ) ^ 2 =
      ∑ i, ∑ j, ((a i:ℂ) * a j) * ((rate k:ℂ) *
        phase (k * ((v i:ℝ)/n - v j/n))) := by
    rw [← Complex.mul_conj']
    simp only [modes, map_sum, map_mul, Complex.conj_ofReal, wave_conj,
      sum_mul, mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [mul_sub, sub_eq_add_neg, wave_add]
    ring
  simp_rw [e]
  rw [swap_three, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [← mul_sum, weighted_ortho hn h2 _ _ (hv _) (hv _), hinj.eq_iff,
    mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  ring

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Prime weights and phase convention from goldbach-proofs, Apache-2.0. -/

namespace PyramidCount
open Finset Filter GoldbachMajorArc
open scoped ComplexConjugate
noncomputable section

lemma isolate_weight {n u : ℕ} (hu : 0 < u) (hun : u < n) :
    (∑ k ∈ range n, primeSum n ((k:ℝ)/n) * phase (-(k*(u/(n:ℝ))))) =
      (n:ℂ) * primeWeight u := by
  have hn := hu.trans hun
  have hn' : 0 < (n:ℝ) := by positivity
  have h (k v : ℕ) :
      ((primeWeight v:ℂ) * phase ((v:ℝ)*(k/(n:ℝ)))) * phase (-(k*(u/(n:ℝ)))) =
        (primeWeight v:ℂ) * phase (k * ((v:ℝ)/n-u/n)) := by
    rw [mul_assoc, ← wave_add]
    congr 2
    ring
  simp only [primeSum, sum_mul, h]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_eq_single_of_mem u (mem_range.mpr (by omega))]
  · simp [phase, mul_comm]
  intro v hv hne
  have hv' : v ≤ n := Nat.le_of_lt_succ (mem_range.mp hv)
  have ht : |(v:ℝ)/n-u/n| < 1 := by
    have h1 : (v:ℝ)/n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hv')
    have h2 : (u:ℝ)/n < 1 := (div_lt_one hn').mpr (by exact_mod_cast hun)
    have h3 : 0 ≤ (v:ℝ)/n := by positivity
    have h4 : 0 < (u:ℝ)/n := by positivity
    rw [abs_lt]
    constructor <;> linarith
  have hz : ∃ z : ℤ, (n:ℝ)*(v/n-u/n) = z := by
    refine ⟨(v:ℤ)-u,?_⟩
    rw [mul_sub, mul_div_cancel₀ _ hn'.ne', mul_div_cancel₀ _ hn'.ne']
    push_cast
    rfl
  have ht' : (v:ℝ)/n-u/n ≠ 0 := by
    rw [sub_ne_zero, Ne, div_left_inj₀ hn'.ne']
    exact_mod_cast hne
  rw [cancel_wave n _ ht ht' hz, mul_zero]

variable {I J : Type} [Fintype I] [Fintype J]

lemma invert_block {n : ℕ} (u : I → ℕ) (v : J → ℕ) (a : I → ℝ) (b : J → ℝ)
    (hu : ∀ i, 0 < u i) (hsize : ∀ i j, u i + v j < n) :
    (∑ k ∈ range n, primeSum n ((k:ℝ)/n) * conj (modes n u a k) * conj (modes n v b k)) =
      (n:ℂ) * ((∑ i, ∑ j, a i * b j * primeWeight (u i + v j) : ℝ) : ℂ) := by
  have h (k : ℕ) : primeSum n ((k:ℝ)/n) * conj (modes n u a k) * conj (modes n v b k) =
      ∑ i, ∑ j, ((a i:ℂ)*b j) * (primeSum n ((k:ℝ)/n) *
        phase (-(k * (((u i + v j : ℕ):ℝ)/n)))) := by
    simp only [modes, map_sum, map_mul, Complex.conj_ofReal, wave_conj]
    rw [mul_sum _ _ (primeSum n ((k:ℝ)/n)), sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [Nat.cast_add, add_div, mul_add, neg_add, wave_add]
    ring
  simp_rw [h]
  rw [swap_three]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum, isolate_weight (Nat.add_pos_left (hu i) _) (hsize i j)]
  ring

lemma mode_zero {n k : ℕ} (hn : 0 < n) (u : I → ℕ) (a : I → ℝ) (ha : ∑ i, a i = 0)
    (he : ∀ i, Even (u i)) (hk : k = 0 ∨ 2*k = n) :
    modes n u a k = 0 := by
  have hw (i : I) : phase (k * (u i / (n:ℝ))) = 1 := by
    rcases hk with h|h
    · simp [h, phase]
    rw [show k * (u i / (n:ℝ)) = u i * (1/2:ℝ) by
      have : (2:ℝ)*k = n := by exact_mod_cast h
      field_simp
      rw [← this]; ring, half_phase, ite_eq_left (he i)]
  simp only [modes, hw, mul_one, ← Complex.ofReal_sum, ha, Complex.ofReal_zero]

theorem bilinear :
    ∀ᶠ n : ℕ in atTop, 12 ∣ n →
    ∀ (I J : Type) [Fintype I] [Fintype J] (u : I → ℕ) (v : J → ℕ) (a : I → ℝ) (b : J → ℝ),
    Function.Injective u → Function.Injective v →
    (∀ i, 0 < u i) → (∀ i, Even (u i)) → (∀ i, 2 * u i < n) → (∀ j, 2 * v j < n) →
    (∑ i, a i = 0) →
    2 * |∑ i, ∑ j, a i * b j * primeWeight (u i + v j)| ≤
      79/200 * n * ((∑ i, a i ^ 2) + ∑ j, b j ^ 2) := by
  filter_upwards [grid_bound, eventually_ge_atTop 1] with n hg hn
  intro hd I J _ _ u v a b hi hj hu he h0 h1 ha
  have hn' : 0 < (n:ℝ) := by positivity
  have h2 : 2 ∣ n := (by decide : 2 ∣ 12).trans hd
  have hs (i j) : u i + v j < n := by have := h0 i; have := h1 j; omega
  have h (k) (hk : k ∈ range n) :
      ‖primeSum n ((k:ℝ)/n) * conj (modes n u a k) * conj (modes n v b k)‖ ≤
        n/2 * (rate k * ‖modes n u a k‖^2 + rate k * ‖modes n v b k‖^2) := by
    have hr : 0 ≤ rate k := by unfold rate; split <;> norm_num
    by_cases hz : k = 0 ∨ 2*k = n
    · rw [mode_zero hn u a ha he hz, map_zero, mul_zero, zero_mul, norm_zero]
      positivity
    have hbound := hg hd k (by omega) (mem_range.mp hk) (by omega)
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbound (norm_nonneg (modes n u a k)))
      (norm_nonneg (modes n v b k))
    linarith only [hm, mul_nonneg (mul_nonneg hr hn'.le)
      (sq_nonneg (‖modes n u a k‖ - ‖modes n v b k‖))]
  have hh := (norm_sum_le _ _).trans (sum_le_sum h)
  rw [invert_block u v a b hu hs, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, ← mul_sum, sum_add_distrib, energy hn h2 u a h0 hi,
    energy hn h2 v b h1 hj] at hh
  apply le_of_mul_le_mul_left _ hn'
  linarith

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026, section 3.
Real inequalities for the centered prime weight matrix and for transport. -/

namespace PyramidCount

lemma centered_bound {m x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hzx : z ≤ x) (hs : x + z ≤ m) :
    Real.sqrt (x * (m-x) * (z * (m-z))) ≤ x * (m-x) := by
  have h1 : 0 ≤ x * (m-x) := mul_nonneg hx (by linarith)
  have h2 : z * (m-z) ≤ x * (m-x) := by
    linarith [mul_nonneg (sub_nonneg.mpr hzx) (show 0 ≤ m-x-z by linarith)]
  apply Real.sqrt_le_iff.mpr
  exact ⟨h1, by rw [sq]; exact mul_le_mul_of_nonneg_left h2 h1⟩

lemma cut_of_discrepancy {m x z row inside : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hzx : z ≤ x) (hs : x + z ≤ m)
    (hrow : (2 - 1/100)*m*x ≤ row)
    (herr : inside - 2*x*z ≤
      17/10 * Real.sqrt (x*(m-x)*(z*(m-z))) + 4/100*m*x) :
    m*x/10 ≤ row - inside := by
  have h := centered_bound hx hz hzx hs
  have h1 := mul_le_mul_of_nonneg_left hzx hx
  have h2 := mul_le_mul_of_nonneg_left hs hx
  linarith

lemma residual_demand {D d eta delta : ℝ} (hD : 0 < D) (hδ : 0 ≤ delta)
    (hδ' : delta ≤ 1) (hd : |d - D| ≤ eta * delta * D) :
    |(1 - (1 - delta) * d / D) - delta| ≤ eta * delta := by
  rw [show (1 - (1 - delta) * d / D) - delta = -((1-delta)*(d-D)/D) by
    field_simp; ring, abs_neg, abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr hδ'),
    abs_of_pos hD, div_le_iff₀ hD]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hd

lemma flow_cut {c eta x t e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e)
    (hη : 0 < eta) (hη' : eta ≤ 1/100) (hc : 100 * eta ≤ c)
    (hdeg : x-t-eta*(x+t) ≤ e)
    (hcut : t ≤ x → c*x ≤ e)
    (henlarge : x ≤ t → c*x - (1+eta)*(t-x) ≤ e) :
    x-t+eta*(x+t) ≤ 2*e := by
  have hc' := mul_le_mul_of_nonneg_right hc hx
  have h0 := mul_nonneg hη.le hx
  rcases le_total t x with h|h
  · have ht' := mul_le_mul_of_nonneg_left h hη.le
    linarith [hcut h]
  · have ht' := mul_le_mul_of_nonneg_right hη' (sub_nonneg.mpr h)
    by_cases hb : x-t+eta*(x+t) ≤ 0
    · linarith
    · linarith [henlarge h]

end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026, section 3.
A least squares proof of capacitated bipartite transport. -/

namespace PyramidCount
open Finset
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def deficit (a : I → ℝ) (f : I → J → ℝ) (i : I) :=
  a i - ∑ j, f i j

def loss (a : I → ℝ) (b : J → ℝ) (f : I → J → ℝ) :=
  (∑ i, deficit a f i ^ 2) + ∑ j, deficit b (Function.swap f) j ^ 2

lemma loss_change [DecidableEq I] (r : I → ℝ) (i : I) (s : ℝ) :
    (∑ k, (r k - if k = i then s else 0) ^ 2) =
    (∑ k, r k ^ 2) - 2 * s * r i + s ^ 2 := by
  have e (k : I) : (r k - if k = i then s else 0) ^ 2 =
      r k ^ 2 + if k = i then -2 * s * r i + s ^ 2 else 0 := by
    by_cases h : k = i
    · subst k
      simp
      ring
    · simp [h]
  simp only [e, sum_add_distrib]
  simp
  ring

lemma optimal_entry {a : I → ℝ} {b : J → ℝ} {f c : I → J → ℝ}
    (hf : f ∈ Set.Icc 0 c) (hmin : IsMinOn (loss a b) (Set.Icc 0 c) f)
    (i : I) (j : J) :
    let d := deficit a f i + deficit b (Function.swap f) j
    (0 < d → f i j = c i j) ∧ (d < 0 → f i j = 0) := by
  classical
  let d := deficit a f i + deficit b (Function.swap f) j
  have pert (s : ℝ) (hs : 0 ≤ f i j + s) (hs' : f i j + s ≤ c i j) :
      0 ≤ s * (s - d) := by
    let g (k : I) (l : J) := f k l + if k = i ∧ l = j then s else 0
    have hbox (k : I) (l : J) : 0 ≤ g k l ∧ g k l ≤ c k l := by
      by_cases h : k = i ∧ l = j
      · obtain ⟨rfl,rfl⟩ := h
        simpa [g] using And.intro hs hs'
      · simpa [g, h] using And.intro (show 0 ≤ f k l from hf.1 k l) (hf.2 k l)
    have hg : g ∈ Set.Icc 0 c := ⟨fun k l => (hbox k l).1, fun k l => (hbox k l).2⟩
    have hrow (k : I) : deficit a g k = deficit a f k - if k = i then s else 0 := by
      by_cases h : k = i <;> simp [deficit, g, h, sum_add_distrib, sub_add_eq_sub_sub]
    have hcol (l : J) : deficit b (Function.swap g) l =
        deficit b (Function.swap f) l - if l = j then s else 0 := by
      by_cases h : l = j <;> simp [deficit, Function.swap, g, h, sum_add_distrib, sub_add_eq_sub_sub]
    have hh : loss a b f ≤ loss a b g := hmin hg
    simp only [loss, hrow, hcol, loss_change] at hh
    unfold d
    linarith
  have h0 : 0 ≤ f i j := hf.1 i j
  have h1 := hf.2 i j
  constructor
  · intro h
    change 0 < d at h
    by_contra hne
    let s := min (c i j - f i j) (d/2)
    have hs : 0 < s := lt_min (sub_pos.mpr (lt_of_le_of_ne h1 hne)) (by linarith)
    have ha : s ≤ c i j - f i j := min_le_left _ _
    have hb : s ≤ d/2 := min_le_right _ _
    exact (not_lt_of_ge (pert s (by linarith) (by linarith)))
      (mul_neg_of_pos_of_neg hs (by linarith))
  · intro h
    change d < 0 at h
    by_contra hne
    let s := min (f i j) (-d/2)
    have hs : 0 < s := lt_min (lt_of_le_of_ne h0 (Ne.symm hne)) (by linarith)
    have ha : s ≤ f i j := min_le_left _ _
    have hb : s ≤ -d/2 := min_le_right _ _
    exact (not_lt_of_ge (pert (-s) (by linarith) (by linarith)))
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (by linarith))

theorem transport [DecidableEq I] [DecidableEq J] (a : I → ℝ) (b : J → ℝ) (c : I → J → ℝ)
    (hc : 0 ≤ c) (ht : ∑ i, a i = ∑ j, b j)
    (hcut : ∀ X : Finset I, ∀ Z : Finset J,
      (∑ i ∈ X, a i) - (∑ j ∈ Z, b j) ≤ ∑ i ∈ X, ∑ j ∈ Zᶜ, c i j) :
    ∃ f : I → J → ℝ, (0 ≤ f ∧ f ≤ c) ∧
      (∀ i, ∑ j, f i j = a i) ∧ (∀ j, ∑ i, f i j = b j) := by
  classical
  have hcont : Continuous (loss a b) := by
    unfold loss deficit Function.swap
    fun_prop
  obtain ⟨f,hf,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hc) hcont.continuousOn
  let r := deficit a f
  let s := deficit b (Function.swap f)
  let X := univ.filter (fun i => 0 < r i)
  let Z := univ.filter (fun j => s j < 0)
  have hx (i) : i ∈ X ↔ 0 < r i := by simp [X]
  have hz (j) : j ∈ Z ↔ s j < 0 := by simp [Z]
  have hs (i) (hi : i ∈ X) (j) (hj : j ∈ Zᶜ) : c i j = f i j :=
    ((optimal_entry hf hmin i j).1 (add_pos_of_pos_of_nonneg ((hx i).mp hi)
      (le_of_not_gt (fun h => mem_compl.mp hj ((hz j).mpr h))))).symm
  have hzero (j) (hj : j ∈ Z) (i) (hi : i ∈ Xᶜ) : f i j = 0 :=
    (optimal_entry hf hmin i j).2 (add_neg_of_nonpos_of_neg
      (le_of_not_gt (fun h => mem_compl.mp hi ((hx i).mpr h))) ((hz j).mp hj))
  have hcx : (∑ i ∈ X, ∑ j ∈ Zᶜ, c i j) =
      (∑ i ∈ X, ∑ j, f i j) - ∑ j ∈ Z, ∑ i, f i j := by
    have e (j) (hj : j ∈ Z) : ∑ i, f i j = ∑ i ∈ X, f i j := by
      rw [← sum_add_sum_compl X, sum_eq_zero (hzero j hj), add_zero]
    rw [sum_congr rfl (fun i hi => sum_congr rfl (hs i hi)), sum_congr rfl e,
      sum_comm (s := Z), ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [← sum_add_sum_compl Z (f i)]; ring
  have hd : ∑ i ∈ X, r i ≤ ∑ j ∈ Z, s j := by
    have h := hcut X Z
    rw [hcx] at h
    simp only [r, s, deficit, Function.swap, sum_sub_distrib]
    linarith
  have hr : (∑ i ∈ X, r i) ≤ 0 := hd.trans (sum_nonpos fun j hj => ((hz j).mp hj).le)
  have ht' : (∑ i, r i) = ∑ j, s j := by
    simp only [r, s, deficit, Function.swap, sum_sub_distrib, ht]
    rw [sum_comm (f := f)]
  have hr0 (i) : r i ≤ 0 := by
    by_contra! h
    have hpos := single_le_sum (f := r) (fun k hk => ((hx k).mp hk).le) ((hx i).mpr h)
    exact h.not_ge (hpos.trans hr)
  have hs0 (j) : 0 ≤ s j := by
    by_contra! h
    have hp := sum_nonneg (s := X) (f := r) fun k hk => ((hx k).mp hk).le
    have hneg := sum_neg' (s := Z) (f := s) (fun k hk => ((hz k).mp hk).le)
      ⟨j, (hz j).mpr h, h⟩
    exact hneg.not_ge (hp.trans hd)
  have hsr : (∑ i, r i) = 0 :=
    le_antisymm (sum_nonpos fun i _ => hr0 i) (ht'.symm ▸ sum_nonneg fun j _ => hs0 j)
  have hss : (∑ j, s j) = 0 := ht'.symm.trans hsr
  refine ⟨f, hf, fun i => ?_, fun j => ?_⟩
  · exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonpos (fun k _ => hr0 k)).mp hsr i
      (mem_univ i))).symm
  · exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun k _ => hs0 k)).mp hss j
      (mem_univ j))).symm

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026, section 3.
The input weights have already been divided by the mean degree. -/

namespace PyramidCount
open Finset
noncomputable section

variable {I : Type} [Fintype I]

def block (W : I → I → ℝ) (X Y : Finset I) := ∑ i ∈ X, ∑ j ∈ Y, W i j
def demand (W : I → I → ℝ) (δ : ℝ) (i : I) := 1 - (1-δ) * ∑ j, W i j

def Expands (W : I → I → ℝ) (c : ℝ) : Prop :=
  ∀ X Y : Finset I, Fintype.card I ≤ X.card + Y.card →
    c * (min X.card Y.card : ℕ) ≤ block W X Y

def Flat (W : I → I → ℝ) (ε : ℝ) : Prop :=
  ∀ i, |(∑ j, W i j) - 1| ≤ ε

omit [Fintype I] in
lemma block_swap (W : I → I → ℝ) (X Y : Finset I) :
    block (Function.swap W) X Y = block W Y X := by
  unfold block Function.swap
  rw [sum_comm]

lemma total_demand (W : I → I → ℝ) (δ : ℝ) :
    ∑ i, demand W δ i = ∑ j, demand (Function.swap W) δ j := by
  simp only [demand, Function.swap, sum_sub_distrib, ← mul_sum]
  rw [sum_comm (f := W)]

lemma demand_bounds {W : I → I → ℝ} {δ η : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hw : Flat W (η*δ)) (X : Finset I) :
    X.card * (δ - η*δ) ≤ ∑ i ∈ X, demand W δ i ∧
    (∑ i ∈ X, demand W δ i) ≤ X.card * (δ + η*δ) := by
  have h (i : I) : |demand W δ i - δ| ≤ η*δ := by
    simpa [demand] using residual_demand (D := 1) (d := ∑ j, W i j) (eta := η)
      zero_lt_one hδ hδ' (by simpa using hw i)
  constructor
  · simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum (s := X) (fun i _ => show δ - η*δ ≤ demand W δ i by
      linarith [(abs_le.mp (h i)).1]))
  · simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum (s := X) (fun i _ => show demand W δ i ≤ δ + η*δ by
      linarith [(abs_le.mp (h i)).2]))

lemma block_col {W : I → I → ℝ} {η : ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hf : Flat (Function.swap W) η) (X Z : Finset I) :
    block W X Z ≤ Z.card * (1+η) := by
  rw [← block_swap]
  have h (j : I) : (∑ i ∈ X, Function.swap W j i) ≤ 1+η := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun i _ _ => hw i j)).trans ?_
    linarith [(abs_le.mp (hf j)).2]
  simpa only [block, sum_const, nsmul_eq_mul] using sum_le_sum (s := Z) fun j _ => h j

variable [DecidableEq I]

lemma oriented_cut {W : I → I → ℝ} {c η : ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hr : Flat W η) (hc : Flat (Function.swap W) η) (he : Expands W c)
    (hη : 0 < η) (hη' : η ≤ 1/100) (hcn : 100 * η ≤ c)
    (X Z : Finset I) (hx : X.card ≤ Zᶜ.card) :
    (X.card:ℝ)-Z.card+η*(X.card+Z.card) ≤ 2 * block W X Zᶜ := by
  have hz : Zᶜ.card + Z.card = Fintype.card I := card_compl_add_card Z
  apply flow_cut (e := block W X Zᶜ) (c := c) (by positivity) (sum_nonneg fun i _ =>
    sum_nonneg fun j _ => hw i j) hη hη' hcn
  · have hl : X.card * (1-η) ≤ block W X univ := by
      simpa only [block, sum_const, nsmul_eq_mul] using sum_le_sum (s := X) fun i _ =>
        (show 1-η ≤ ∑ j, W i j by linarith [(abs_le.mp (hr i)).1])
    have h : block W X Z + block W X Zᶜ = block W X univ := by
      unfold block
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_add_sum_compl Z (W i)
    linarith [block_col hw hc X Z]
  · intro ht
    have ht' : Z.card ≤ X.card := by exact_mod_cast ht
    simpa only [min_eq_left hx] using he X Zᶜ (by omega)
  · intro ht
    have ht' : X.card ≤ Z.card := by exact_mod_cast ht
    obtain ⟨U,hu,hu'⟩ := exists_subset_card_eq ht'
    have hle : Zᶜ ⊆ Uᶜ := compl_subset_compl.mpr hu
    have hcard : ((Uᶜ \ Zᶜ).card:ℝ) = Z.card - (X.card:ℝ) := by
      rw [eq_sub_iff_add_eq, ← Nat.cast_add]
      exact_mod_cast (show (Uᶜ \ Zᶜ).card + X.card = Z.card by
        rw [card_sdiff_of_subset hle, card_compl, card_compl]; omega)
    have hsize := card_compl_add_card U
    have hle' := card_le_card hle
    have hc' := he X Uᶜ (by omega)
    rw [min_eq_left (hx.trans hle')] at hc'
    have hadd : block W X (Uᶜ \ Zᶜ) + block W X Zᶜ = block W X Uᶜ := by
      unfold block
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_sdiff hle
    have hcol := block_col hw hc X (Uᶜ \ Zᶜ)
    rw [hcard] at hcol
    linarith

lemma demand_cut {W : I → I → ℝ} {c η δ : ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hr : Flat W (η*δ)) (hc : Flat (Function.swap W) (η*δ)) (he : Expands W c)
    (hη : 0 < η) (hη' : η ≤ 1/100) (hcn : 100 * η ≤ c)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (X Z : Finset I) (hx : X.card ≤ Zᶜ.card) :
    (∑ i ∈ X, demand W δ i) - (∑ j ∈ Z, demand (Function.swap W) δ j) ≤
      2 * δ * block W X Zᶜ := by
  have hh : η*δ ≤ η := mul_le_of_le_one_right hη.le hδ'
  have h := oriented_cut hw (fun i => (hr i).trans hh) (fun j => (hc j).trans hh)
    he hη hη' hcn X Z hx
  linarith only [(demand_bounds hδ hδ' hr X).2, (demand_bounds hδ hδ' hc Z).1,
    mul_le_mul_of_nonneg_left h hδ]

theorem balance {W : I → I → ℝ} {c η δ : ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hr : Flat W (η*δ)) (hc : Flat (Function.swap W) (η*δ)) (he : Expands W c)
    (hη : 0 < η) (hη' : η ≤ 1/100) (hcn : 100 * η ≤ c)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    ∃ P : I → I → ℝ, (∀ i j, 0 ≤ P i j ∧ |P i j - W i j| ≤ δ * W i j) ∧
      (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1) := by
  let C i j := 2 * δ * W i j
  have h0 : 0 ≤ C := fun i j => mul_nonneg (by positivity) (hw i j)
  have hcut (X Z : Finset I) :
      (∑ i ∈ X, demand W δ i) - (∑ j ∈ Z, demand (Function.swap W) δ j) ≤
        ∑ i ∈ X, ∑ j ∈ Zᶜ, C i j := by
    simp only [C, ← mul_sum]
    rcases le_total X.card Zᶜ.card with h|h
    · exact demand_cut hw hr hc he hη hη' hcn hδ hδ' X Z h
    have he' : Expands (Function.swap W) c := by
      intro S T ht
      rw [block_swap, min_comm]
      exact he T S (by omega)
    have ht := demand_cut (W := Function.swap W) (fun i j => hw j i) hc hr he'
      hη hη' hcn hδ hδ' Zᶜ Xᶜ (by simpa)
    rw [compl_compl, block_swap] at ht
    have hsum := total_demand W δ
    rw [← sum_add_sum_compl X, ← sum_add_sum_compl Z (demand (Function.swap W) δ)] at hsum
    change _ ≤ 2 * δ * block W X Zᶜ
    change (∑ j ∈ Zᶜ, demand (Function.swap W) δ j) -
      (∑ i ∈ Xᶜ, demand W δ i) ≤ _ at ht
    linarith
  obtain ⟨f,hf,hfr,hfc⟩ := transport _ _ C h0 (total_demand W δ) hcut
  refine ⟨fun i j => (1-δ) * W i j + f i j, ?_, ?_, ?_⟩
  · intro i j
    have hlo : 0 ≤ f i j := hf.1 i j
    have hup : f i j ≤ 2 * δ * W i j := hf.2 i j
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hδ') (hw i j)) hlo,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · intro i
    rw [sum_add_distrib, ← mul_sum, hfr, demand]
    ring
  · intro j
    rw [sum_add_distrib, ← mul_sum, hfc, demand]
    unfold Function.swap
    ring

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Centering the two indicators makes the discrepancy proportional to the
product of the set sizes whenever their sum reaches the side length. -/

namespace PyramidCount
open Finset
noncomputable section
variable {m : ℕ}

def centered (X : Finset (Fin m)) (i : Fin m) : ℝ :=
  (if i ∈ X then 1 else 0) - X.card / (m:ℝ)

lemma centered_sum (X : Finset (Fin m)) (f : Fin m → ℝ) :
    ∑ i, centered X i * f i = (∑ i ∈ X, f i) - X.card / (m:ℝ) * ∑ i, f i := by
  simp only [centered, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, ← mul_sum]
  rw [← sum_filter]
  simp

lemma centered_zero (hm : 0 < m) (X : Finset (Fin m)) : ∑ i, centered X i = 0 := by
  have h := centered_sum X (fun _ => 1)
  simpa [div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] using h

lemma centered_square (hm : 0 < m) (X : Finset (Fin m)) :
    (∑ i, centered X i ^ 2) = X.card - (X.card:ℝ)^2 / m := by
  simp only [sq, centered_sum, centered_zero hm, mul_zero, sub_zero]
  have h : ∑ i ∈ X, centered X i = ∑ _i ∈ X, (1-X.card/(m:ℝ)) :=
    sum_congr rfl fun i hi => by simp [centered, hi]
  rw [h, sum_const, nsmul_eq_mul]
  ring

lemma centered_form (W : Fin m → Fin m → ℝ) (X Y : Finset (Fin m)) :
    (∑ i, ∑ j, centered X i * centered Y j * W i j) =
    block W X Y - Y.card / (m:ℝ) * block W X univ -
    X.card / (m:ℝ) * (block W univ Y - Y.card / (m:ℝ) * block W univ univ) := by
  simp only [mul_assoc, ← mul_sum, centered_sum, sum_sub_distrib, block]

lemma center_numeric {m x y t r s u b : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (ht' : t ≤ 21/5*m) (hs : m ≤ x+y)
    (hr : 199/100*m*x ≤ r) (hc : 199/100*m*y ≤ s) (hu : u ≤ 201/100*m*m)
    (he : 2 * |b - y/m*r - x/m * (s-y/m*u)| ≤
      79/200 * t * (x - x^2/m + (y-y^2/m))) :
    x*y/4 ≤ b := by
  have h1 : x - x^2/m + (y-y^2/m) ≤ 2*x*y/m := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right hs (add_nonneg hx hy)]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 79/200*t by positivity)
  have h4 : y/m*r ≥ 199/100*x*y := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left hr hy]
  have h5 : x/m * (s-y/m*u) ≥ -2/100*x*y := by
    have h6 : y/m*u ≤ 201/100*m*y := by
      field_simp
      linarith [mul_le_mul_of_nonneg_left hu hy]
    have h7 : -2/100*m*y ≤ s-y/m*u := by linarith
    field_simp
    field_simp at h7
    linarith [mul_le_mul_of_nonneg_left h7 hx]
  have h8 : 79/200*t*(2*x*y/m) ≤ 79/200*(21/5)*(2*x*y) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right ht' (mul_nonneg hx hy)]
  linarith only [he, neg_le_abs (b-y/m*r-x/m*(s-y/m*u)),h2,h4,h5,h8,mul_nonneg hx hy]

lemma center_cut (hm : 0 < m) (W : Fin m → Fin m → ℝ) (X Y : Finset (Fin m))
    (hs : m ≤ X.card + Y.card) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 21/5*m)
    (hr : ∀ i, 199/100 * m ≤ ∑ j, W i j)
    (hc : ∀ j, 199/100 * m ≤ ∑ i, W i j)
    (hu : ∀ i, (∑ j, W i j) ≤ 201/100 * m)
    (he : 2 * |∑ i, ∑ j, centered X i * centered Y j * W i j| ≤
      79/200 * t * ((∑ i, centered X i ^ 2) + ∑ j, centered Y j ^ 2)) :
    (X.card:ℝ)*Y.card/4 ≤ block W X Y := by
  rw [centered_form, centered_square hm, centered_square hm] at he
  refine center_numeric (by positivity : 0 < (m:ℝ)) (by positivity) (by positivity)
    ht ht' (by exact_mod_cast hs) ?_ ?_ ?_ he
  · rw [mul_comm _ (X.card:ℝ)]
    simpa only [sum_const, nsmul_eq_mul, block] using sum_le_sum (s := X) fun i _ => hr i
  · rw [mul_comm _ (Y.card:ℝ), block, sum_comm]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := Y) fun j _ => hc j
  · rw [mul_comm _ (m:ℝ)]
    simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, block] using
      sum_le_sum (s := univ) fun i _ => hu i

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
A direct cut estimate for the full initial interval using the prime arc
bounds of goldbach-proofs, Apache-2.0. -/

namespace PyramidCount
open Finset Filter GoldbachMajorArc
noncomputable section

variable {m : ℕ}

def evenLabel (i : Fin m) := 2 * i.val + 2
def oddLabel (i : Fin m) := 2 * i.val + 1

def logEdge (i j : Fin m) := primeWeight (evenLabel i + oddLabel j)
def edge (i j : Fin m) := indicator (evenLabel i + oddLabel j)

lemma even_zero (i j : ℕ) : primeWeight (2*i+2+2*j+2) = 0 := by
  have h : ¬ Nat.Prime (2*i+2+2*j+2) := by
    intro h
    have := h.eq_two_or_odd
    omega
  simp [primeWeight,h]

lemma theta_interval (i k : ℕ) :
    (∑ j ∈ range k, primeWeight (2*i+2+(2*j+1))) =
      theta (2*i+2+2*k) - theta (2*i+2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    have hθ : theta (2*i+2+2*(k+1)) =
        theta (2*i+2+2*k) + primeWeight (2*i+2+(2*k+1)) := by
      rw [show 2*i+2+2*(k+1) = 2*i+2+2*k+1+1 by omega]
      unfold theta
      rw [sum_range_succ, sum_range_succ, show 2*i+2+2*k+1+1 = 2*i+2+2*k+2 by omega,
        even_zero, add_zero, show 2*i+2+2*k+1 = 2*i+2+(2*k+1) by omega]
    rw [hθ]
    ring

lemma logEdge_sum (i : Fin m) :
    (∑ j, logEdge i j) = theta (2*i.val+2+2*m) - theta (2*i.val+2) := by
  rw [← theta_interval, ← Fin.sum_univ_eq_sum_range]
  rfl

lemma logEdge_symm (i j : Fin m) : logEdge i j = logEdge j i := by
  unfold logEdge evenLabel oddLabel
  congr 1
  omega

def gridSize (m : ℕ) : ℕ := 12*(m/3+1)

lemma grid_span (m : ℕ) : 4*m < gridSize m := by unfold gridSize; omega
lemma grid_tendsto : Tendsto gridSize atTop atTop :=
  tendsto_atTop_mono (fun m => show m ≤ gridSize m by have := grid_span m; omega) tendsto_id

lemma grid_small {m : ℕ} (hm : 60 ≤ m) : (gridSize m:ℝ) ≤ 21/5*m := by
  have h : 5 * gridSize m ≤ 21*m := by unfold gridSize; omega
  linarith [show (5:ℝ)*gridSize m ≤ 21*m by exact_mod_cast h]

lemma logEdge_density :
    ∀ᶠ m : ℕ in atTop, ∀ i : Fin m,
      199/100 * (m:ℝ) ≤ ∑ j, logEdge i j ∧ (∑ j, logEdge i j) ≤ 201/100 * (m:ℝ) := by
  have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp grid_tendsto
  filter_upwards [grid_tendsto.eventually (theta_uniform 1), ht.eventually_ge_atTop 1000,
    eventually_ge_atTop 60] with m h hlog hm
  intro i
  have hsize := grid_span m
  change 1000 ≤ Real.log (gridSize m) at hlog
  have herr : (gridSize m:ℝ) / Real.log (gridSize m) ^ 1 ≤ m/200 := by
    rw [pow_one, div_le_iff₀ (by linarith)]
    linarith [grid_small hm, mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) m)]
  have h1 := abs_le.mp ((h (2*i.val+2+2*m) (by omega)).trans herr)
  have h2 := abs_le.mp ((h (2*i.val+2) (by omega)).trans herr)
  push_cast at h1 h2
  rw [logEdge_sum]
  constructor <;> linarith

theorem weighted_cut :
    ∀ᶠ m : ℕ in atTop, ∀ X Y : Finset (Fin m), m ≤ X.card + Y.card →
      (X.card:ℝ)*Y.card/4 ≤ block logEdge X Y := by
  filter_upwards [grid_tendsto.eventually bilinear, logEdge_density,
    eventually_ge_atTop 60] with m h hd hm
  intro X Y hs
  have hsize := grid_span m
  refine center_cut (by omega) _ X Y hs (by positivity) (grid_small hm)
    (fun i => (hd i).1) ?_ (fun i => (hd i).2) ?_
  · intro j
    rw [sum_congr rfl (fun i _ => logEdge_symm i j)]
    exact (hd j).1
  exact h (dvd_mul_right _ _) (Fin m) (Fin m) evenLabel oddLabel (centered X) (centered Y)
    (fun i j hij => Fin.ext (by unfold evenLabel at hij; omega))
    (fun i j hij => Fin.ext (by unfold oddLabel at hij; omega))
    (fun i => by unfold evenLabel; omega) (fun i => ⟨i.val+1, by unfold evenLabel; omega⟩)
    (fun i => by unfold evenLabel; omega) (fun i => by unfold oddLabel; omega)
    (centered_zero (by omega) X)

theorem prime_cut :
    ∀ᶠ m : ℕ in atTop, ∀ X Y : Finset (Fin m), m ≤ X.card + Y.card →
      (X.card:ℝ)*Y.card/4 ≤ Real.log (4*(m:ℝ)) * block edge X Y := by
  filter_upwards [weighted_cut] with m h
  intro X Y hs
  refine (h X Y hs).trans ?_
  unfold block
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  change primeWeight _ ≤ _ * indicator _
  unfold primeWeight indicator
  split
  · rw [mul_one]
    apply Real.log_le_log (by unfold evenLabel oddLabel; positivity)
    exact_mod_cast (show evenLabel i + oddLabel j ≤ 4*m by unfold evenLabel oddLabel; omega)
  · simp

end
end PyramidCount
