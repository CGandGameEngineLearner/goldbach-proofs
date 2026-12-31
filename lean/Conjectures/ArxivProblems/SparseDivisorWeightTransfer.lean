import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.Analysis.SumOverResidueClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.PSeries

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

theorem Conjectures.ArxivProblems.SparseDivisorWeightTransfer :
  (by
  classical
  exact let H := fun (g : ℕ → ℂ) (x : ℕ) => ∑ i ∈ Finset.range x, g (i+1)/↑(i+1)
    let van := fun g => Filter.Tendsto (H g) Filter.atTop (nhds 0)
    let av := fun (u : ℕ → ℂ) (n : ℕ) => (∑ j ∈ Finset.range n, ‖u (j+1)‖) / n
    let div := fun (u : ℕ → ℂ) (n : ℕ) => ∑ i ∈ Finset.range n, if i+1 ∣ n then u (i+1) else 0
    ∀ (N : ℕ) (f : ℕ → ℂ), 0 < N → Function.Periodic f N → ∀ P : ℕ → Prop,
    (∀ d, 0 < d → P d → van (fun i => f (d*i))) ↔
    (∀ u : ℕ → ℂ, (∀ d, 0 < d → u d ≠ 0 → P d) →
      Filter.Tendsto (av u) Filter.atTop (nhds 0) → van (fun i => f i * div u i))) := by
  intro H van av div N f hn per P
  exact HarmonicDilations.transfer hn per P
