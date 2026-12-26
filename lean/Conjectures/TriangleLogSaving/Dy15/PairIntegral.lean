import Conjectures.TriangleLogSaving.Dy15.PairDefs

/-!
The prime measure has atoms tp N p divided by p. Only the first four moments
are needed. We use the logarithmic prime cutoffs of Dy14.PrimeMomentsDefs,
which use Goldbach.BinaryShiftShortMixedEnergy and Sushaan Kandukoori's
erdos-straus-lean, Apache-2.0.
-/

namespace TriangleDensity

open Finset Filter
open scoped Classical
noncomputable section
namespace PairIntegral

private def atom (N p : ℕ) : ℝ := tp N p / (p : ℝ)

private def avg (N : ℕ) (x : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ upto N x, atom N p * f (tp N p)

private def moment (N : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  mass (upto N x) (fun p => tp N p ^ (j + 1))

private def closeMoment (N : ℕ) (δ : ℝ) (j : ℕ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    |moment N x j - x ^ (j + 1) / ((j : ℝ) + 1)| ≤ δ

private def Accurate (N : ℕ) (δ : ℝ) : Prop :=
  ∀ j : ℕ, j < 4 → closeMoment N δ j

private def poly (a b c d x : ℝ) : ℝ := a + b * x + c * x ^ 2 + d * x ^ 3

private def primitive (a b c d x : ℝ) : ℝ :=
  a * x + b * (x ^ 2 / 2) + c * (x ^ 3 / 3) + d * (x ^ 4 / 4)

private theorem poly_avg (N : ℕ) (x a b c d : ℝ) :
    avg N x (poly a b c d) =
      a * moment N x 0 + b * moment N x 1 + c * moment N x 2 + d * moment N x 3 := by
  unfold avg moment mass
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold atom poly
  ring

private theorem term_error {a e δ : ℝ} (ha : |a| ≤ 2) (he : |e| ≤ δ) :
    |a * e| ≤ 2 * δ := by
  rw [abs_mul]
  exact mul_le_mul ha he (abs_nonneg _) (by norm_num)

set_option maxHeartbeats 600000 in
private theorem poly_error {N : ℕ} {δ : ℝ} (H : Accurate N δ)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (a b c d : ℝ)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hc : |c| ≤ 2) (hd : |d| ≤ 2) :
    |avg N x (poly a b c d) - primitive a b c d x| ≤ 8 * δ := by
  have h0 := H 0 (by norm_num) x hx hx'
  have h1 := H 1 (by norm_num) x hx hx'
  have h2 := H 2 (by norm_num) x hx hx'
  have h3 := H 3 (by norm_num) x hx hx'
  norm_num at h0 h1 h2 h3
  have e0 := abs_le.mp (term_error ha h0)
  have e1 := abs_le.mp (term_error hb h1)
  have e2 := abs_le.mp (term_error hc h2)
  have e3 := abs_le.mp (term_error hd h3)
  rw [poly_avg, primitive, abs_le]
  exact ⟨by linarith only [e0.1, e1.1, e2.1, e3.1],
    by linarith only [e0.2, e1.2, e2.2, e3.2]⟩

private theorem mem_cutoff {N p : ℕ} (hN : Dyadic N) (hp : p.Prime) (b : ℝ) :
    p ∈ upto N b ↔ tp N p ≤ b := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  rw [mem_upto, and_iff_right hp, tp, div_le_iff₀ hN.log_pos,
    ← Real.log_le_log_iff hp0 (Real.rpow_pos_of_pos hN.pos b), Real.log_rpow hN.pos, lg]

private theorem filter_cutoff {N : ℕ} {b c : ℝ} (hN : Dyadic N) (h : c ≤ b) :
    (upto N b).filter (fun p => tp N p ≤ c) = upto N c := by
  ext p
  rw [mem_filter]
  constructor
  · rintro ⟨hp, hpc⟩
    exact (mem_cutoff hN (mem_upto.mp hp).1 c).mpr hpc
  · intro hp
    have hpr := (mem_upto.mp hp).1
    have hpc := (mem_cutoff hN hpr c).mp hp
    exact ⟨(mem_cutoff hN hpr b).mpr (hpc.trans h), hpc⟩

private theorem tp_range {N p : ℕ} (hN : Dyadic N) (hp : p ∈ upto N (1 / 2)) :
    0 ≤ tp N p ∧ tp N p ≤ 1 / 2 :=
  ⟨div_nonneg (Real.log_natCast_nonneg p) hN.log_pos.le,
    (mem_cutoff hN (mem_upto.mp hp).1 _).mp hp⟩

private def lower (u : ℝ) : ℝ := max u (1 / 2 - u)

private theorem lower_range {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) :
    0 ≤ lower u ∧ lower u ≤ 1 / 2 :=
  ⟨hu.trans (le_max_left _ _), max_le hu' (sub_le_self _ hu)⟩

/-- The two strict inequalities are precisely the open lower endpoint for q. -/
private theorem pair_iff {N p q : ℕ} (hN : Dyadic N) (hp : p.Prime) (hq : q.Prime) :
    p < q ∧ N < (p * q) ^ 2 ↔ lower (tp N p) < tp N q := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hlt : p < q ↔ tp N p < tp N q := by
    rw [tp, tp, div_lt_div_iff_of_pos_right hN.log_pos, Real.log_lt_log_iff hp0 hq0]
    exact Nat.cast_lt.symm
  have hprod : N < (p * q) ^ 2 ↔ 1 / 2 - tp N p < tp N q := by
    have hcast : N < (p * q) ^ 2 ↔ (N : ℝ) < ((p : ℝ) * (q : ℝ)) ^ 2 := by norm_cast
    rw [hcast, ← Real.log_lt_log_iff hN.pos (by positivity), Real.log_pow,
      Real.log_mul hp0.ne' hq0.ne', sub_lt_iff_lt_add, tp, tp, ← add_div,
      lt_div_iff₀ hN.log_pos, lg, Nat.cast_ofNat]
    constructor <;> intro h <;> linarith only [h]
  rw [hlt, hprod, lower, max_lt_iff]

private def row (N : ℕ) (u : ℝ) : ℝ :=
  avg N (1 / 2) (pairKernel u) - avg N (lower u) (pairKernel u)

private theorem row_sum {N p : ℕ} (hN : Dyadic N) (hp : p ∈ upto N (1 / 2)) :
    row N (tp N p) = ∑ q ∈ upto N (1 / 2),
      if p < q ∧ N < (p * q) ^ 2 then atom N q * pairKernel (tp N p) (tp N q) else 0 := by
  obtain ⟨hu, hu'⟩ := tp_range hN hp
  have hl := (lower_range hu hu').2
  unfold row avg
  rw [← filter_cutoff hN hl, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  have hiff := pair_iff hN (mem_upto.mp hp).1 (mem_upto.mp hq).1
  by_cases h : lower (tp N p) < tp N q
  · rw [ite_eq_right (not_le.mpr h), sub_zero, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_left (not_lt.mp h), sub_self, ite_eq_right (fun h' => h (hiff.mp h'))]

private theorem pair_eq {N : ℕ} (hN : Dyadic N) :
    pairMass N (1 / 2) = avg N (1 / 2) (row N) := by
  unfold pairMass pairSet avg
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun p hp => ?_
  rw [row_sum hN hp, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : p < q ∧ N < (p * q) ^ 2
  · rw [ite_eq_left h, ite_eq_left h, pairWeight, atom, atom, Nat.cast_mul]
    ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

private def k0 (u : ℝ) : ℝ := 2 * u ^ 2 / 3 + 2 * u / 3 - 1 / 3

private def k1 (u : ℝ) : ℝ := 2 / 3 - 8 * u / 3

private def rowMain (u : ℝ) : ℝ :=
  primitive (k0 u) (k1 u) (2 / 3) 0 (1 / 2) -
    primitive (k0 u) (k1 u) (2 / 3) 0 (lower u)

private theorem row_error {N : ℕ} {δ u : ℝ}
    (H : Accurate N δ) (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) :
    |row N u - rowMain u| ≤ 16 * δ := by
  have hk : pairKernel u = poly (k0 u) (k1 u) (2 / 3) 0 := by
    funext v
    unfold pairKernel poly k0 k1
    ring
  have ha : |k0 u| ≤ 2 := by
    rw [k0, abs_le]
    have hs := pow_le_pow_left₀ hu hu' 2
    constructor <;> nlinarith [sq_nonneg u]
  have hb : |k1 u| ≤ 2 := by
    rw [k1, abs_le]
    constructor <;> linarith
  obtain ⟨hl, hl'⟩ := lower_range hu hu'
  have htop := abs_le.mp (poly_error H (1 / 2) (by norm_num) (by norm_num)
    (k0 u) (k1 u) (2 / 3) 0 ha hb (by norm_num) (by norm_num))
  have hbot := abs_le.mp (poly_error H (lower u) hl (hl'.trans (by norm_num))
    (k0 u) (k1 u) (2 / 3) 0 ha hb (by norm_num) (by norm_num))
  rw [row, hk, rowMain, abs_le]
  exact ⟨by linarith only [htop.1, hbot.2], by linarith only [htop.2, hbot.1]⟩

private theorem total_le {N : ℕ} {δ : ℝ} (H : Accurate N δ) (hd : δ ≤ 1 / 2) :
    (∑ p ∈ upto N (1 / 2), atom N p) ≤ 1 := by
  have h := H 0 (by norm_num) (1 / 2) (by norm_num) (by norm_num)
  norm_num at h
  have hid : (∑ p ∈ upto N (1 / 2), atom N p) = moment N (1 / 2) 0 := by
    simp [atom, moment, mass]
  rw [hid]
  linarith only [(abs_le.mp h).2, hd]

private theorem avg_error {N : ℕ} {δ : ℝ} (hN : Dyadic N)
    (H : Accurate N δ) (hd : 0 < δ) (hd' : δ ≤ 1 / 2) :
    |avg N (1 / 2) (row N) - avg N (1 / 2) rowMain| ≤ 16 * δ := by
  unfold avg
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ upto N (1 / 2), atom N p * (16 * δ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hu, hu'⟩ := tp_range hN hp
      have hpos : 0 ≤ atom N p := div_nonneg hu (Nat.cast_nonneg _)
      rw [← mul_sub, abs_mul, abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_left (row_error H hu hu') hpos
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) (total_le H hd')

/- Extend the upper branch down to zero, then add its correction up to one quarter. -/
private def base : ℝ → ℝ := poly (-1 / 18) (1 / 3) (-2 / 3) (4 / 9)

private def correction : ℝ → ℝ := poly (1 / 18) (-1 / 6) (-2 / 3) (16 / 9)

set_option maxHeartbeats 800000 in
private theorem row_split (u : ℝ) :
    rowMain u = base u + (if u ≤ 1 / 4 then correction u else 0) := by
  unfold rowMain lower primitive k0 k1 base correction poly
  by_cases h : u ≤ 1 / 4
  · rw [max_eq_right (by linarith : u ≤ 1 / 2 - u), ite_eq_left h]
    ring
  · rw [max_eq_left (by linarith : 1 / 2 - u ≤ u), ite_eq_right h]
    ring

private theorem main_avg {N : ℕ} (hN : Dyadic N) :
    avg N (1 / 2) rowMain = avg N (1 / 2) base + avg N (1 / 4) correction := by
  unfold avg
  simp only [row_split, mul_add, mul_ite, mul_zero, sum_add_distrib]
  rw [← sum_filter, filter_cutoff hN (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)]

private theorem cancellation {N : ℕ} {δ : ℝ} (hN : Dyadic N) (H : Accurate N δ) :
    |avg N (1 / 2) rowMain| ≤ 16 * δ := by
  have hbase : |avg N (1 / 2) base - (-1 / 144)| ≤ 8 * δ := by
    rw [show (-1 : ℝ) / 144 = primitive (-1 / 18) (1 / 3) (-2 / 3) (4 / 9) (1 / 2)
      by norm_num [primitive]]
    exact poly_error H (1 / 2) (by norm_num) (by norm_num)
      (-1 / 18) (1 / 3) (-2 / 3) (4 / 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcorr : |avg N (1 / 4) correction - 1 / 144| ≤ 8 * δ := by
    rw [show (1 : ℝ) / 144 = primitive (1 / 18) (-1 / 6) (-2 / 3) (16 / 9) (1 / 4)
      by norm_num [primitive]]
    exact poly_error H (1 / 4) (by norm_num) (by norm_num)
      (1 / 18) (-1 / 6) (-2 / 3) (16 / 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [main_avg hN, abs_le]
  exact ⟨by linarith only [(abs_le.mp hbase).1, (abs_le.mp hcorr).1],
    by linarith only [(abs_le.mp hbase).2, (abs_le.mp hcorr).2]⟩

end PairIntegral

open PairIntegral in
theorem pair_integral
    (hMom : ∀ (j : ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in Filter.atTop, ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
        |mass (upto N b) (fun p => tp N p ^ (j + 1)) -
          b ^ (j + 1) / ((j : ℝ) + 1)| ≤ C / lg N)
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in Filter.atTop, Dyadic N → |pairMass N (1 / 2)| ≤ t := by
  let δ := min (t / 32) (1 / 2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1 / 2 := min_le_right _ _
  have hdt : δ ≤ t / 32 := min_le_left _ _
  have hlog : Tendsto lg atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h4 : ∀ᶠ N : ℕ in atTop, ∀ j : Fin 4, closeMoment N δ j.val := by
    refine Filter.eventually_all.mpr fun j => ?_
    obtain ⟨C, hC, h⟩ := hMom j.val
    filter_upwards [h, hlog.eventually (eventually_ge_atTop (C / δ))] with N hN hL
    intro b hb hb'
    have hpos := (div_pos hC hd).trans_le hL
    refine (hN b hb hb').trans ((div_le_iff₀ hpos).mpr ?_)
    exact ((div_le_iff₀ hd).mp hL).trans_eq (mul_comm _ _)
  filter_upwards [h4] with N h
  intro hN
  have H : Accurate N δ := fun j hj => h ⟨j, hj⟩
  have he := abs_le.mp (avg_error hN H hd hd')
  have hc := abs_le.mp (cancellation hN H)
  rw [pair_eq hN, abs_le]
  exact ⟨by linarith only [he.1, hc.1, hdt], by linarith only [he.2, hc.2, hdt]⟩

end
end TriangleDensity
