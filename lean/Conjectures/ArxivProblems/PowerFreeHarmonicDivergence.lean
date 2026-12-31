import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.Analysis.SumOverResidueClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.NormNum

section
open Finset
namespace CotangentPath

lemma block_sum (f : ℕ → ℂ) (n m : ℕ) :
    ∑ t ∈ range (n*m), f t = ∑ j ∈ range m, ∑ i ∈ range n, f (n*j+i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ m]

end CotangentPath
end

section
open Finset Filter Topology
noncomputable section
namespace HarmonicDilations

variable {N d : ℕ} {f : ℕ → ℂ}

def ordinary (g : ℕ → ℂ) (x : ℕ) := ∑ i ∈ range x, g (i+1)
def harm (g : ℕ → ℂ) (x : ℕ) := ∑ i ∈ range x, g (i+1)/↑(i+1)
def sample (g : ℕ → ℂ) (k x : ℕ) := g (k*x)
def height (g : ℕ → ℂ) (n : ℕ) := ∑ i ∈ range n, ‖g i‖

theorem mass (g : ℕ → ℂ) (n : ℕ) :
    ordinary g n = n * harm g n - ∑ i ∈ range n, harm g i := by
  induction n with
  | zero => simp [ordinary]
  | succ n ih =>
    have step : harm g (n+1) = harm g n + g (n+1) / ↑(n+1) := sum_range_succ _ _
    have h : ordinary g (n+1) = ordinary g n + g (n+1) := sum_range_succ _ _
    have ne : (↑(n+1) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [h, ih, step, sum_range_succ (harm g), mul_add, mul_div_cancel₀ _ ne, Nat.cast_add,
        Nat.cast_one]
    ring

theorem mean (h : Tendsto (harm f) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (↑n : ℂ)⁻¹ * ordinary f n) atTop (𝓝 0) := by
  have hh := h.sub h.cesaro_smul
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with i hi
  have ne : (i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
  rw [mass, mul_sub, ← mul_assoc, inv_mul_cancel₀ ne, one_mul, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast]

theorem mean_zero (hn : 0 < N) (per : Function.Periodic f N)
    (h : Tendsto (harm f) atTop (𝓝 0)) : ordinary f N = 0 := by
  have step (m : ℕ) : ordinary f (N*m) = m * ordinary f N := by
    unfold ordinary
    rw [CotangentPath.block_sum (fun i => f (i+1)) N m]
    have z (k i : ℕ) : f (N*k+i+1) = f (i+1) := by
      have rep : Function.Periodic f (N*k) := by
        simpa only [Nat.cast_id, Nat.mul_comm k N] using per.nat_mul k
      rw [Nat.add_assoc, Nat.add_comm (N*k), rep]
    simp only [z, sum_const, card_range, nsmul_eq_mul]
  have shift : Tendsto (fun n => N*n) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i hn) tendsto_id
  have limit : Tendsto (fun _ : ℕ => (N:ℂ)⁻¹ * ordinary f N) atTop (𝓝 0) := by
    apply ((mean h).comp shift).congr'
    filter_upwards [eventually_gt_atTop 0] with i hi
    have ne : (i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
    simp only [Function.comp_apply, step, Nat.cast_mul, mul_inv, mul_assoc,
      inv_mul_cancel_left₀ ne]
  have e := tendsto_nhds_unique tendsto_const_nhds limit
  exact (mul_eq_zero.mp e).resolve_left (inv_ne_zero (by exact_mod_cast hn.ne'))

theorem sample_periodic (per : Function.Periodic f N) (k : ℕ) :
    Function.Periodic (sample f k) N := by
  intro i
  have rep : Function.Periodic f (k*N) := by simpa using per.nat_mul k
  simp only [sample, Nat.mul_add]
  exact rep _

theorem mass_bound (hn : 0 < N) (per : Function.Periodic f N)
    (h : Tendsto (harm (sample f d)) atTop (𝓝 0)) (n : ℕ) :
    ‖ordinary (sample f d) n‖ ≤ N * height f N := by
  have rep := sample_periodic per d
  have loop : Function.Periodic (ordinary (sample f d)) N := by
    intro x
    rw [Nat.add_comm, ordinary, sum_range_add]
    have start : ∑ i ∈ range N, sample f d (i+1) = 0 := mean_zero hn rep h
    rw [start, zero_add, ordinary]
    apply sum_congr rfl
    intro i _
    rw [Nat.add_assoc, Nat.add_comm N, rep]
  rw [← loop.map_mod_nat n, ordinary]
  apply (norm_sum_le _ _).trans
  have hh : 0 ≤ height f N := sum_nonneg (fun _ _ => norm_nonneg _)
  refine (sum_le_card_nsmul _ _ (height f N) ?_).trans ?_
  · intro i _
    unfold sample
    rw [← per.map_mod_nat (d*(i+1))]
    exact single_le_sum (f := fun j => ‖f j‖) (fun j _ => norm_nonneg _) (mem_range.mpr
      (Nat.mod_lt _ hn))
  · rw [card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt n hn).le) hh

theorem tail {B : ℝ} (hb : ∀ n, ‖ordinary f n‖ ≤ B)
    (h : Tendsto (harm f) atTop (𝓝 0)) (n : ℕ) :
    ‖harm f n‖ ≤ 2*B/↑(n+1) := by
  let z (m : ℕ) := harm f m - harm f n - ordinary f m / ↑(m+1)
  have core (m : ℕ) (hn : n ≤ m) : ‖z m‖ + B/↑(m+1) ≤ 2*B/↑(n+1) := by
    induction m, hn using Nat.le_induction with
    | base =>
      have ineq := div_le_div_of_nonneg_right (hb n) (show (0:ℝ) ≤ ↑(n+1) by positivity)
      simp only [z, sub_self, zero_sub, norm_neg, norm_div, Complex.norm_natCast]
      rw [mul_div_assoc]
      linarith
    | succ m _ ih =>
      have diff : z (m+1) = z m + ordinary f (m+1) *
          ((↑(m+1) : ℂ)⁻¹ - (↑(m+1+1) : ℂ)⁻¹) := by
        have eq : harm f (m+1) = harm f m + f (m+1) / ↑(m+1) := sum_range_succ _ _
        have eq' : ordinary f (m+1) = ordinary f m + f (m+1) := sum_range_succ _ _
        simp only [z, eq, eq', div_eq_mul_inv]
        ring
      have pos : (0:ℝ) ≤ (↑(m+1):ℝ)⁻¹-(↑(m+1+1):ℝ)⁻¹ :=
        sub_nonneg.mpr (by
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ (m+1)))
      rw [diff]
      apply (add_le_add_left (norm_add_le _ _) _).trans
      rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast (m+1+1),
        ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg pos]
      have bd := mul_le_mul_of_nonneg_right (hb (m+1)) pos
      simp only [div_eq_mul_inv] at ih ⊢
      linarith only [ih, bd]
  have lim := (h.sub_const (harm f n)).norm
  have bound : ‖(0:ℂ)-harm f n‖ ≤ 2*B/↑(n+1) := by
    apply le_of_tendsto lim
    filter_upwards [eventually_ge_atTop n] with m hm
    have x : harm f m - harm f n = z m + ordinary f m / ↑(m+1) := by simp [z]
    rw [x]
    apply (norm_add_le _ _).trans
    rw [norm_div, Complex.norm_natCast]
    apply le_trans _ (core m hm)
    exact add_le_add (le_refl _) (div_le_div_of_nonneg_right (hb _) (by positivity))
  simpa using bound

def divisor (u : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ range n, if i+1 ∣ n then u (i+1) else 0

theorem single (_hd : 0 < d) (n : ℕ) :
    (∑ i ∈ range n, if d ∣ i+1 then f (i+1) / ↑(i+1) else 0) =
      harm (sample f d) (n/d) / d := by
  induction n with
  | zero => simp [harm]
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases hk : d ∣ n+1
    · have val : d*(n/d+1) = n+1 := by
        simpa only [Nat.succ_div_of_dvd hk] using Nat.mul_div_cancel' hk
      have step (g : ℕ → ℂ) (m : ℕ) : harm g (m+1) = harm g m + g (m+1)/↑(m+1) :=
        sum_range_succ _ _
      rw [ite_eq_left hk, Nat.succ_div_of_dvd hk, step, sample, val, add_div, div_div,
        mul_comm (↑(n/d+1) : ℂ), ← Nat.cast_mul, val]
    · rw [ite_eq_right hk, add_zero, Nat.succ_div, ite_eq_right hk, add_zero]

theorem sum_formula (u : ℕ → ℂ) (n : ℕ) :
    harm (fun i => f i * divisor u i) n =
      ∑ j ∈ range n, u (j+1) * (harm (sample f (j+1)) (n/(j+1)) / ↑(j+1)) := by
  have ex (i : ℕ) (hi : i ∈ range n) : divisor u (i+1) =
      ∑ j ∈ range n, if j+1 ∣ i+1 then u (j+1) else 0 := by
    apply sum_subset (range_mono (mem_range.mp hi))
    intro j _ hj
    apply ite_eq_right
    intro h
    exact hj (mem_range.mpr (Nat.le_of_dvd (Nat.succ_pos _) h))
  have flat : harm (fun i => f i * divisor u i) n =
      ∑ i ∈ range n, ∑ j ∈ range n,
        u (j+1) * (if j+1 ∣ i+1 then f (i+1) / ↑(i+1) else 0) := by
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [ex i hi, mul_sum, sum_div]
    apply sum_congr rfl
    intro j _
    by_cases h : j+1 ∣ i+1 <;> simp [h, ← mul_div_assoc, mul_comm]
  rw [flat, sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum, single (Nat.succ_pos j)]

def sparse (u : ℕ → ℂ) (n : ℕ) : ℝ :=
  (∑ j ∈ range n, ‖u (j+1)‖) / n

theorem estimate (hn : 0 < N) (per : Function.Periodic f N) (u : ℕ → ℂ)
    (h : ∀ d, 0 < d → u d ≠ 0 → Tendsto (harm (sample f d)) atTop (𝓝 0)) (n : ℕ) :
    ‖harm (fun i => f i * divisor u i) n‖ ≤ (2*(N * height f N))*sparse u n := by
  rw [sum_formula]
  refine (norm_sum_le _ _).trans ?_
  unfold sparse
  rw [← mul_div_assoc, mul_sum, sum_div]
  apply sum_le_sum
  intro j hj
  have pos : 0 < n := Nat.zero_lt_of_lt (mem_range.mp hj)
  rw [norm_mul, norm_div, Complex.norm_natCast]
  by_cases hu : u (j+1) = 0
  · simp [hu]
  rw [mul_comm (_ * _) ‖u (j+1)‖, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have lim := h _ (Nat.succ_pos _) hu
  apply (div_le_div_of_nonneg_right (tail (mass_bound hn per lim) lim _) (by positivity)).trans
  rw [div_div, mul_comm (↑(n/(j+1)+1) : ℝ), ← Nat.cast_mul]
  have hh : 0 ≤ height f N := sum_nonneg (fun _ _ => norm_nonneg _)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast (Nat.lt_mul_div_succ n (Nat.succ_pos j)).le)

theorem stable (hn : 0 < N) (per : Function.Periodic f N) (u : ℕ → ℂ)
    (h : ∀ d, 0 < d → u d ≠ 0 → Tendsto (harm (sample f d)) atTop (𝓝 0))
    (hu : Tendsto (sparse u) atTop (𝓝 0)) :
    Tendsto (harm (fun i => f i * divisor u i)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have upper := hu.const_mul (2*(N * height f N))
  rw [mul_zero] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun _ => norm_nonneg _) (estimate hn per u h)

theorem transfer (hn : 0 < N) (per : Function.Periodic f N) (P : ℕ → Prop) :
    (∀ d, 0 < d → P d → Tendsto (harm (sample f d)) atTop (𝓝 0)) ↔
    (∀ u : ℕ → ℂ, (∀ d, 0 < d → u d ≠ 0 → P d) →
      Tendsto (sparse u) atTop (𝓝 0) →
      Tendsto (harm (fun i => f i * divisor u i)) atTop (𝓝 0)) := by
  constructor
  · exact fun h u hs => stable hn per u (fun d hd hu => h d hd (hs d hd hu))
  intro h d hd hp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let u : ℕ → ℂ := fun i => if i = j+1 then ↑(j+1) else 0
  have hs : ∀ i, 0 < i → u i ≠ 0 → P i := by
    intro i _ hi
    by_cases e : i = j+1
    · exact e.symm ▸ hp
    · exact False.elim (hi (ite_eq_right e))
  have hz : Tendsto (sparse u) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => ‖u (j+1)‖ / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply ht.congr'
    filter_upwards [eventually_gt_atTop j] with n hnj
    unfold sparse
    rw [sum_eq_single_of_mem j (mem_range.mpr hnj)]
    intro b _ hb
    simp [u, hb]
  have shift : Tendsto (fun n => n * (j+1)) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right i hd) tendsto_id
  apply ((h u hs hz).comp shift).congr'
  filter_upwards [eventually_ge_atTop 1] with n hnj
  have hj : j ∈ range (n*(j+1)) :=
    mem_range.mpr (Nat.le_mul_of_pos_left (j+1) hnj)
  have ne : (↑(j+1) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Function.comp_apply, sum_formula]
  rw [sum_eq_single_of_mem j hj, Nat.mul_div_cancel _ hd, show u (j+1) = ↑(j+1) from
    ite_eq_left rfl, mul_div_cancel₀ _ ne]
  intro b _ hb
  simp [u, hb]

end HarmonicDilations
end
end

section
open Filter Topology Finset
noncomputable section
namespace HarmonicDominance

variable {a : ℕ → ℕ → ℂ} {B : ℝ}

def rest (a : ℕ → ℕ → ℂ) (d k j : ℕ) : ℂ :=
  if d < j then (d:ℂ)^k*(a k j/(j:ℂ)^k) else 0

lemma one_term (hb : ∀ k j, ‖a k j‖ ≤ B) (d k j : ℕ) :
    ‖rest a d k j‖ ≤ B*((d:ℝ)/(j:ℝ))^k := by
  have pos := (norm_nonneg _).trans (hb k j)
  unfold rest
  split
  · rw [norm_mul, norm_pow, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
      div_pow, ← mul_div_assoc, mul_comm, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hb k j) (by positivity))
      (by positivity)
  · rw [norm_zero]
    positivity

lemma major (B : ℝ) (d : ℕ) :
    Summable (fun j : ℕ => B*((d:ℝ)/(j:ℝ))^2) := by
  apply ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left
    (B*(d:ℝ)^2)).congr
  intro i
  rw [div_pow]
  ring

theorem negligible (hb : ∀ k j, ‖a k j‖ ≤ B) (d : ℕ) :
    Tendsto (fun k => ∑' j, rest a d k j) atTop (𝓝 0) := by
  have each (j : ℕ) : Tendsto (fun k => rest a d k j) atTop (𝓝 0) := by
    by_cases h : d < j
    · have lt : (d:ℝ)/j < 1 := (div_lt_one (by exact_mod_cast Nat.zero_lt_of_lt h)).mpr
        (by exact_mod_cast h)
      have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) lt).const_mul B
      rw [mul_zero] at lim
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
          (fun _ => norm_nonneg _) (fun k => one_term hb d k j))
    · simp [rest, h]
  have dom : ∀ᶠ k in atTop, ∀ j, ‖rest a d k j‖ ≤ B*((d:ℝ)/(j:ℝ))^2 := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    intro j
    have hB := (norm_nonneg _).trans (hb k j)
    by_cases h : d < j
    · refine (one_term hb d k j).trans (mul_le_mul_of_nonneg_left ?_ hB)
      exact pow_le_pow_of_le_one (by positivity)
        ((div_le_one (by exact_mod_cast Nat.zero_lt_of_lt h)).mpr (by exact_mod_cast h.le)) hk
    rw [rest, ite_eq_right h, norm_zero]
    positivity
  have lim := tendsto_tsum_of_dominated_convergence (major B d) each dom
  rwa [tsum_zero] at lim

theorem retreat (hb : ∀ k j, ‖a k j‖ ≤ B) (k : ℕ) (hk : 1 < k) (d : ℕ) (hd : 0 < d)
    (prev : ∀ i < d, 0 < i → a k i = 0)
    (hz : ∑' i, a k i/(i:ℂ)^k = 0) : -(∑' i, rest a d k i) = a k d := by
  have summable : Summable (fun i => a k i/(i:ℂ)^k) := by
    apply Summable.of_norm_bounded ((Real.summable_one_div_nat_pow.mpr hk).mul_left B)
    intro i
    rw [norm_div, norm_pow, Complex.norm_natCast, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (hb k i) (by positivity)
  rw [summable.tsum_eq_add_tsum_ite d] at hz
  have eq : (∑' i, rest a d k i) =
      (d:ℂ)^k * ∑' i, if i = d then 0 else a k i/(i:ℂ)^k := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    rcases lt_trichotomy i d with lt | eq | gt
    · by_cases h0 : i = 0
      · simp [rest, h0, zero_pow (by omega : k ≠ 0)]
      simp [rest, lt.not_gt, prev i lt (Nat.pos_of_ne_zero h0)]
    · subst i
      simp [rest]
    simp [rest, gt, gt.ne']
  rw [eq, ← mul_neg, ← eq_neg_of_add_eq_zero_left hz, mul_div_cancel₀]
  exact pow_ne_zero _ (by exact_mod_cast hd.ne')

theorem extract (hb : ∀ k j, ‖a k j‖ ≤ B)
    (hf : ∀ j, (Set.range fun k => a k j).Finite) (d : ℕ) :
    ∀ᶠ k in atTop, 0 < d → (∑' j, a k j/(j:ℂ)^k) = 0 → a k d = 0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have prior : ∀ᶠ k in atTop, ∀ i ∈ range d,
        0 < i → (∑' j, a k j/(j:ℂ)^k) = 0 → a k i = 0 :=
      (eventually_all_finset _).mpr fun i hi => ih i (mem_range.mp hi)
    let E := Set.range (fun k => a k d) \ {0}
    have ho : IsOpen Eᶜ := ((hf d).sdiff (t := {0})).isClosed.isOpen_compl
    have mem : (0:ℂ) ∈ Eᶜ := fun h => h.2 rfl
    have lim := (negligible hb d).neg
    rw [neg_zero] at lim
    filter_upwards [prior, lim.eventually_mem (ho.mem_nhds mem), eventually_gt_atTop 1]
      with k hprev hk hk'
    intro hd hz
    rw [retreat hb k hk' d hd (fun i hi hp => hprev i (mem_range.mpr hi) hp hz) hz] at hk
    by_contra ne
    exact hk ⟨⟨k,rfl⟩, ne⟩

theorem obstruction (hb : ∀ k j, ‖a k j‖ ≤ B)
    (hf : ∀ j, (Set.range fun k => a k j).Finite) {d : ℕ} (hd : 0 < d)
    (ha : ∀ᶠ k in atTop, a k d ≠ 0) :
    ∀ᶠ k in atTop, (∑' j, a k j/(j:ℂ)^k) ≠ 0 := by
  filter_upwards [extract hb hf d, ha] with k hk h
  exact fun hz => h (hk hd hz)

end HarmonicDominance
end
end

section
open Finset Filter Topology ArithmeticFunction HarmonicDilations
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
namespace HarmonicFree

variable {N k n d : ℕ} {f : ℕ → ℂ}

def clean (k n : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬p^k ∣ n

def sieve (k : ℕ) (f : ℕ → ℂ) (n : ℕ) := if clean k n then f n else 0

theorem exists_root (hn : 0 < n) (hk : 0 < k) :
    ∃ b : ℕ, 0 < b ∧ ∀ d : ℕ, d ∣ b ↔ d^k ∣ n := by
  let a : ℕ →₀ ℕ := Finsupp.mapRange (fun j => j/k) (Nat.zero_div k) n.factorization
  let b := a.prod (fun p j => p^j)
  have hp (p : ℕ) (h : p ∈ a.support) : p.Prime := by
    have h' : p ∈ n.factorization.support := Finsupp.support_mapRange h
    rw [Nat.support_factorization] at h'
    exact Nat.prime_of_mem_primeFactors h'
  have hb : 0 < b := prod_pos fun p h => pow_pos (hp p h).pos _
  have eq : b.factorization = a := Nat.factorization_prod_pow_eq_self hp
  refine ⟨b, hb, fun d => ?_⟩
  by_cases z : d = 0
  · simp [z, zero_pow hk.ne', hb.ne', hn.ne']
  rw [← Nat.factorization_le_iff_dvd z hb.ne',
      ← Nat.factorization_le_iff_dvd (pow_ne_zero _ z) hn.ne', eq, Nat.factorization_pow]
  constructor
  · intro h p
    have v := h p
    change d.factorization p ≤ n.factorization p / k at v
    rw [Finsupp.smul_apply, smul_eq_mul, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hk).mp v
  intro h p
  have v := h p
  rw [Finsupp.smul_apply, smul_eq_mul, Nat.mul_comm] at v
  exact (Nat.le_div_iff_mul_le hk).mpr v

theorem indicator (hn : 0 < n) (hk : 0 < k) (hN : n ≤ N) :
    (∑ d ∈ range (N+1), if d^k ∣ n then μ d else 0) =
      if clean k n then 1 else (0:ℤ) := by
  obtain ⟨b, hb, h⟩ := exists_root hn hk
  have eq : (range (N+1)).filter (fun d => d^k ∣ n) = b.divisors := by
    ext d
    rw [mem_filter, mem_range, Nat.mem_divisors, h]
    exact ⟨fun u => ⟨u.2, hb.ne'⟩, fun u => ⟨Nat.lt_succ_of_le
      ((Nat.le_self_pow hk.ne' d).trans ((Nat.le_of_dvd hn u.1).trans hN)), u.1⟩⟩
  have cond : clean k n ↔ b = 1 := by
    constructor
    · intro H
      by_contra ne
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd ne
      exact H p hp ((h p).mp hd)
    rintro rfl p hp hd
    exact hp.ne_one (Nat.eq_one_of_dvd_one ((h p).mpr hd))
  rw [← sum_filter, eq, ← coe_zeta_mul_apply, coe_zeta_mul_moebius,
      ArithmeticFunction.one_apply, cond]
  by_cases hb1 : b = 1 <;> simp [hb1]

theorem split (hk : 0 < k) (hn : 0 < n) (hN : n ≤ N) :
    sieve k f n =
      ∑ d ∈ range (N+1), (μ d:ℂ) * (if d^k ∣ n then f n else 0) := by
  have eq : sieve k f n = (((if clean k n then 1 else 0):ℤ):ℂ)*f n := by
    unfold sieve
    split <;> simp
  rw [eq, ← indicator hn hk hN, Int.cast_sum, sum_mul]
  exact sum_congr rfl (fun i _ => by split <;> simp)

theorem ordinary_single (_hd : 0 < d) (n : ℕ) :
    (∑ i ∈ range n, if d ∣ i+1 then f (i+1) else 0) =
        ordinary (sample f d) (n/d) := by
  induction n with
  | zero => simp [ordinary]
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases hk : d ∣ n+1
    · have val : d*(n/d+1) = n+1 := by
        simpa only [Nat.succ_div_of_dvd hk] using Nat.mul_div_cancel' hk
      rw [ite_eq_left hk, Nat.succ_div_of_dvd hk, ordinary, ordinary, sum_range_succ]
      simp only [sample, val]
    · rw [ite_eq_right hk, add_zero, Nat.succ_div, ite_eq_right hk, add_zero]
theorem ordinary_total (hk : 0 < k) (n : ℕ) :
    ordinary (sieve k f) n = ∑' d : ℕ, (μ d:ℂ)*ordinary (sample f (d^k)) (n/d^k) := by
  rw [tsum_eq_sum (s := range (n+1))]
  · unfold ordinary
    have eq (i : ℕ) (hi : i ∈ range n) :=
      split (f := f) hk (Nat.succ_pos i) (mem_range.mp hi : i+1 ≤ n)
    rw [sum_congr rfl eq, sum_comm]
    apply sum_congr rfl
    intro d _
    rw [← mul_sum]
    by_cases z : d = 0
    · simp [z]
    rw [ordinary_single (pow_pos (Nat.pos_of_ne_zero z) k), ordinary]
  · intro d hd
    have h : n < d^k :=
      lt_of_lt_of_le (by simpa using hd : n < d) (Nat.le_self_pow hk.ne' d)
    simp [Nat.div_eq_of_lt h, ordinary]

theorem ordinary_period (per : Function.Periodic f N) (m : ℕ) :
    ordinary f (N*m) = m * ordinary f N := by
  unfold ordinary
  rw [CotangentPath.block_sum (fun i => f (i+1)) N m]
  have z (k i : ℕ) : f (N*k+i+1) = f (i+1) := by
    have rep : Function.Periodic f (N*k) := by
      simpa only [Nat.cast_id, Nat.mul_comm k N] using per.nat_mul k
    rw [Nat.add_assoc, Nat.add_comm (N*k), rep]
  simp only [z, sum_const, card_range, nsmul_eq_mul]

theorem mean_of_converges {z : ℂ} (h : Tendsto (harm f) atTop (𝓝 z)) :
    Tendsto (fun n : ℕ => (↑n : ℂ)⁻¹ * ordinary f n) atTop (𝓝 0) := by
  have hh := h.sub h.cesaro_smul
  rw [sub_self] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with i hi
  have ne : (i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
  rw [mass, mul_sub, ← mul_assoc, inv_mul_cancel₀ ne, one_mul, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast]

end HarmonicFree
end
end

section
open Finset Filter Topology ArithmeticFunction HarmonicDilations HarmonicFree
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
namespace HarmonicDensity

variable {N k n d : ℕ} {f : ℕ → ℂ}

def coeff (N : ℕ) (f : ℕ → ℂ) (k d : ℕ) :=
  (μ d:ℂ)*(N:ℂ)⁻¹*ordinary (sample f (d^k)) N

def term (f : ℕ → ℂ) (k X d : ℕ) :=
  (X:ℂ)⁻¹*((μ d:ℂ)*ordinary (sample f (d^k)) (X/d^k))

def block (N k t : ℕ) := N*t.factorial^k

theorem basic_bound (hn : 0 < N) (per : Function.Periodic f N) (d n : ℕ) :
    ‖ordinary (sample f d) n‖ ≤ n * height f N := by
  unfold ordinary
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ (height f N) ?_).trans ?_
  · intro i _
    unfold sample
    rw [← per.map_mod_nat (d*(i+1))]
    exact single_le_sum (f := fun j => ‖f j‖) (fun j _ => norm_nonneg _) (mem_range.mpr
      (Nat.mod_lt _ hn))
  · rw [card_range, nsmul_eq_mul]

theorem moebius_bound (d : ℕ) : ‖(μ d:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n := d))

theorem coeff_bound (hn : 0 < N) (per : Function.Periodic f N) (k d : ℕ) :
    ‖coeff N f k d‖ ≤ height f N := by
  have ne : (N:ℝ) ≠ 0 := by positivity
  rw [coeff, mul_assoc, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_right (moebius_bound _) (by positivity)).trans
  rw [one_mul]
  apply (mul_le_mul_of_nonneg_left (basic_bound hn per _ _) (by positivity)).trans
  rw [inv_mul_cancel_left₀ ne]

theorem term_bound (hn : 0 < N) (per : Function.Periodic f N) {X : ℕ} (hp : 0 < X)
    (k d : ℕ) : ‖term f k X d‖ ≤ height f N * (1 / (d:ℝ)^k) := by
  have ne : (X:ℝ) ≠ 0 := by positivity
  have pos : 0 ≤ height f N := sum_nonneg (fun _ _ => norm_nonneg _)
  rw [term, norm_mul, norm_inv, Complex.norm_natCast, norm_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (moebius_bound _)
    (norm_nonneg _)) (by positivity)).trans
  rw [one_mul]
  apply (mul_le_mul_of_nonneg_left (basic_bound hn per _ _) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_div_le (m:=X) (n:=d^k)) pos) (by positivity)).trans
  rw [Nat.cast_pow, div_eq_mul_inv, mul_assoc (X:ℝ), inv_mul_cancel_left₀ ne, one_div, mul_comm]

theorem exact_block (per : Function.Periodic f N) (k d : ℕ) :
    ∀ᶠ t in atTop, term f k (block N k t) d = coeff N f k d/(d:ℂ)^k := by
  filter_upwards [eventually_ge_atTop d] with t ht
  by_cases h : d = 0
  · simp [h, term, coeff]
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero h) ht
  have hm' : m ≠ 0 := by
    intro he
    have p := Nat.factorial_pos t
    simp [hm, he] at p
  have eq : block N k t = N*m^k*d^k := by
    rw [block, hm, mul_pow, Nat.mul_comm (d^k), Nat.mul_assoc]
  rw [term, eq, Nat.mul_div_cancel _ (pow_pos (Nat.pos_of_ne_zero h) _),
      ordinary_period (sample_periodic per _), coeff, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_pow]
  have nd : (d:ℂ) ≠ 0 := by exact_mod_cast h
  have nm : (m:ℂ) ≠ 0 := by exact_mod_cast hm'
  field_simp

theorem block_limit (hn : 0 < N) (per : Function.Periodic f N) (hk : 1 < k) :
    Tendsto (fun t => ((block N k t:ℕ):ℂ)⁻¹ * ordinary (sieve k f) (block N k t)) atTop
      (𝓝 (∑' d, coeff N f k d/(d:ℂ)^k)) := by
  have each (d : ℕ) :
      Tendsto (fun t => term f k (block N k t) d) atTop (𝓝 (coeff N f k d/(d:ℂ)^k)) :=
    tendsto_const_nhds.congr' ((exact_block per k d).mono (fun _ ht => ht.symm))
  have dom : ∀ᶠ t in atTop, ∀ d, ‖term f k (block N k t) d‖ ≤ height f N * (1 / (d:ℝ)^k) :=
    Eventually.of_forall fun t => term_bound hn per
      (Nat.mul_pos hn (pow_pos (Nat.factorial_pos t) k)) k
  have h := tendsto_tsum_of_dominated_convergence
    ((Real.summable_one_div_nat_pow.mpr hk).mul_left (height f N)) each dom
  apply h.congr'
  filter_upwards with t
  simp only [term, tsum_mul_left, ← ordinary_total (by omega : 0 < k)]

theorem necessary (hn : 0 < N) (per : Function.Periodic f N) (hk : 1 < k)
    {z : ℂ} (h : Tendsto (harm (sieve k f)) atTop (𝓝 z)) :
    ∑' d, coeff N f k d/(d:ℂ)^k = 0 := by
  have shift : Tendsto (block N k) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro t
    exact (Nat.self_le_factorial t).trans
      ((Nat.le_self_pow (by omega : k ≠ 0) t.factorial).trans (Nat.le_mul_of_pos_left _ hn))
  exact tendsto_nhds_unique (block_limit hn per hk) ((mean_of_converges h).comp shift)

theorem sample_mod (per : Function.Periodic f N) (d : ℕ) :
    sample f (d % N) = sample f d := by
  funext i
  have hc : d % N ≡ d [MOD N] := Nat.mod_mod d N
  unfold sample
  rw [← per.map_mod_nat (d % N*i), ← per.map_mod_nat (d*i), hc.mul_right i]

theorem finite_values (hn : 0 < N) (per : Function.Periodic f N) (d : ℕ) :
    (Set.range fun k => coeff N f k d).Finite := by
  refine ((Set.finite_Iio N).image (fun x => (μ d:ℂ)*(N:ℂ)⁻¹*ordinary (sample f x) N)).subset ?_
  rintro _ ⟨k,rfl⟩
  exact ⟨(d^k) % N, Nat.mod_lt _ hn, by simp only [coeff, sample_mod per]⟩

def rad (N : ℕ) := ∏ p ∈ N.primeFactors, p

theorem large (hn : 0 < N) : ∀ᶠ k in atTop, N ∣ (rad N)^k := by
  have high : ∀ᶠ k in atTop, ∀ p ∈ N.primeFactors, N.factorization p ≤ k :=
    (eventually_all_finset _).mpr fun p _ => eventually_ge_atTop (N.factorization p)
  have pr : ∏ p ∈ N.primeFactors, p^(N.factorization p) = N := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn.ne'
  filter_upwards [high] with k h
  rw [rad, ← prod_pow]
  have div := prod_dvd_prod_of_dvd (s := N.primeFactors) (fun p => p^(N.factorization p)) (fun p => p^k)
    (fun p hp => pow_dvd_pow p (h p hp))
  rw [pr] at div
  exact div

theorem last_coeff (hn : 0 < N) (per : Function.Periodic f N) (h : N ∣ d^k) :
    coeff N f k d = (μ d:ℂ)*f 0 := by
  have eq : sample f (d^k) = fun _ => f 0 := by
    rw [← sample_mod per (d^k), Nat.mod_eq_zero_of_dvd h]
    ext
    simp [sample]
  have ne : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [coeff, eq, ordinary, sum_const, card_range, nsmul_eq_mul, mul_assoc,
    inv_mul_cancel_left₀ ne]

theorem divergence (hn : 0 < N) (per : Function.Periodic f N) (hf : f 0 ≠ 0) :
    ∀ᶠ k in atTop, ∀ z, ¬ Tendsto (harm (sieve k f)) atTop (𝓝 z) := by
  have pos : 0 < rad N := prod_pos fun p h => (Nat.prime_of_mem_primeFactors h).pos
  have ne : (μ (rad N):ℂ) ≠ 0 := by
    exact_mod_cast moebius_ne_zero_iff_squarefree.mpr (Nat.squarefree_prod_primeFactors N)
  have hc : ∀ᶠ k in atTop, coeff N f k (rad N) ≠ 0 := by
    filter_upwards [large hn] with k hk
    rw [last_coeff hn per hk]
    exact mul_ne_zero ne hf
  have obs := HarmonicDominance.obstruction (coeff_bound hn per) (finite_values hn per) pos hc
  filter_upwards [obs, eventually_gt_atTop 1] with k h hk
  exact fun _ h' => h (necessary hn per hk h')

end HarmonicDensity
end
end

theorem Conjectures.ArxivProblems.PowerFreeHarmonicDivergence :
  (by
  classical
  exact let H := fun (g : ℕ → ℂ) (x : ℕ) => ∑ i ∈ Finset.range x, g (i+1)/↑(i+1)
    ∀ (N : ℕ) (f : ℕ → ℂ), 0 < N → Function.Periodic f N → f 0 ≠ 0 →
    Filter.Eventually (fun k : ℕ => ∀ z : ℂ, ¬ Filter.Tendsto
      (H (fun n => if ∀ p : ℕ, p.Prime → ¬p^k ∣ n then f n else 0))
      Filter.atTop (nhds z)) Filter.atTop) := by
  classical
  intro H N f hn per hf
  exact HarmonicDensity.divergence hn per hf
