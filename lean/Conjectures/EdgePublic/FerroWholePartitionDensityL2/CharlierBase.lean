import Mathlib
import Conjectures.EdgePublic.FerroWholePartitionDensityL2.EwensMoments

/-
Heat-theta series exponential decay, 1D/multivariate Charlier polynomials,
generating functions, and uniform `L²(Q_q)` truncation bound `‖G1 - charlierTrunc‖₂ → 0`.
-/

noncomputable section
open Finset BigOperators Filter Topology
open scoped Classical

namespace FerroWPD

private lemma hasSum_int_of_even_nat {f : ℤ → ℝ} (heven : ∀ k : ℤ, f (-k) = f k)
    (hnat : Summable (fun n : ℕ => f (n : ℤ))) :
    HasSum f ((∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) := by
  have hpos_sum : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) := (summable_nat_add_iff 1).mpr hnat
  have h1 : HasSum (fun k : ℤ => if 0 ≤ k then f k else 0) (∑' n : ℕ, f (n : ℤ)) := by
    have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := fun a b h => by dsimp at h; omega
    rw [← hinj.hasSum_iff (fun k hk => by
      by_contra h0; exact hk ⟨k.toNat, Int.toNat_of_nonneg (by by_contra hn; exact h0 (if_neg hn))⟩)]
    refine hnat.hasSum.congr_fun fun n => ?_
    change f (n : ℤ) = if (0 : ℤ) ≤ (n : ℤ) then f (n : ℤ) else 0
    rw [if_pos (Int.natCast_nonneg n)]
  have h2 : HasSum (fun k : ℤ => if k < 0 then f k else 0) (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) := by
    have hinj : Function.Injective (fun n : ℕ => -((n + 1 : ℕ) : ℤ)) := fun a b h => by dsimp at h; omega
    rw [← hinj.hasSum_iff (fun k hk => by
      by_contra h0
      have hlt : k < 0 := by by_contra hn; exact h0 (if_neg (not_lt.mpr (not_lt.mp hn)))
      exact hk ⟨(-k).toNat - 1, by dsimp; omega⟩)]
    refine hpos_sum.hasSum.congr_fun fun n => ?_
    dsimp only [Function.comp_apply]
    rw [if_pos (by omega), heven]
  refine (h1.add h2).congr_fun fun k => ?_
  by_cases h : 0 ≤ k
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

lemma summable_int_of_even_nat {f : ℤ → ℝ} (heven : ∀ k : ℤ, f (-k) = f k)
    (hnat : Summable (fun n : ℕ => f (n : ℤ))) : Summable f :=
  (hasSum_int_of_even_nat heven hnat).summable

def htEnergy (k : Fin 3 → ℤ) : ℝ := 2 * Real.pi ^ 2 * ∑ i : Fin 3, (k i : ℝ) ^ 2

def htTheta (t : ℝ) (j : ℕ) : ℝ := ∑' k : Fin 3 → ℤ, Real.exp (-t * (j : ℝ) * htEnergy k)

def ht1D (s : ℝ) : ℝ := ∑' m : ℤ, Real.exp (-2 * Real.pi ^ 2 * s * (m : ℝ) ^ 2)

lemma ht1D_summable {s : ℝ} (hs : 0 < s) :
    Summable (fun m : ℤ => Real.exp (-2 * Real.pi ^ 2 * s * (m : ℝ) ^ 2)) := by
  have hpi : 0 < 2 * Real.pi ^ 2 * s := by positivity
  have hnat : Summable (fun n : ℕ => Real.exp (-2 * Real.pi ^ 2 * s * ((n : ℝ) ^ 2))) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast (by simpa [sq] using Nat.le_mul_self n : n ≤ n ^ 2)
      nlinarith)
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)))
  exact summable_int_of_even_nat (fun k => by push_cast; ring_nf) (by simpa using hnat)

lemma ht1D_sub_one_bounds {s : ℝ} (hs : 0 < s) :
    0 < ht1D s - 1 ∧
      ht1D s - 1 ≤ 2 * Real.exp (-2 * Real.pi ^ 2 * s) / (1 - Real.exp (-2 * Real.pi ^ 2 * s)) := by
  have hpi : 0 < 2 * Real.pi ^ 2 * s := by positivity
  have hr_lt : Real.exp (-2 * Real.pi ^ 2 * s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnat : Summable (fun n : ℕ => Real.exp (-2 * Real.pi ^ 2 * s * ((n : ℤ) : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast (by simpa [sq] using Nat.le_mul_self n : n ≤ n ^ 2)
      push_cast; nlinarith)
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt)
  have hpos : Summable (fun n : ℕ => Real.exp (-2 * Real.pi ^ 2 * s * (((n + 1 : ℕ) : ℝ) ^ 2))) :=
    ((summable_nat_add_iff 1).mpr hnat).congr fun n => by push_cast; rfl
  have hsplit : ht1D s = 1 + 2 * ∑' n : ℕ, Real.exp (-2 * Real.pi ^ 2 * s * (((n + 1 : ℕ) : ℝ) ^ 2)) := by
    have hhs := hasSum_int_of_even_nat
      (f := fun m : ℤ => Real.exp (-2 * Real.pi ^ 2 * s * (m : ℝ) ^ 2))
      (fun k => by push_cast; ring_nf) hnat
    unfold ht1D
    rw [hhs.tsum_eq, hnat.tsum_eq_zero_add]
    have h0 : Real.exp (-2 * Real.pi ^ 2 * s * (((0 : ℕ) : ℤ) : ℝ) ^ 2) = 1 := by simp
    have hts : ∑' n : ℕ, Real.exp (-2 * Real.pi ^ 2 * s * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) =
        ∑' n : ℕ, Real.exp (-2 * Real.pi ^ 2 * s * (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      tsum_congr fun n => by push_cast; rfl
    rw [h0, hts]; ring
  constructor
  · rw [hsplit]
    linarith [lt_of_lt_of_le (Real.exp_pos _) (hpos.le_tsum 0 fun _ _ => (Real.exp_pos _).le)]
  · rw [hsplit, add_sub_cancel_left]
    have hgeom : Summable (fun n : ℕ => Real.exp (-2 * Real.pi ^ 2 * s) * (Real.exp (-2 * Real.pi ^ 2 * s)) ^ n) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _
    have hle : ∑' n : ℕ, Real.exp (-2 * Real.pi ^ 2 * s * (((n + 1 : ℕ) : ℝ) ^ 2)) ≤
        ∑' n : ℕ, Real.exp (-2 * Real.pi ^ 2 * s) * (Real.exp (-2 * Real.pi ^ 2 * s)) ^ n :=
      hpos.tsum_le_tsum (fun n => by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hsq : (1 : ℝ) + (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
          have : 1 + n ≤ (n + 1) * (n + 1) := by nlinarith
          exact_mod_cast (by simpa [sq] using this : 1 + n ≤ (n + 1) ^ 2)
        nlinarith) hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt] at hle
    calc 2 * ∑' n : ℕ, Real.exp (-2 * Real.pi ^ 2 * s * (((n + 1 : ℕ) : ℝ) ^ 2))
        ≤ 2 * (Real.exp (-2 * Real.pi ^ 2 * s) * (1 - Real.exp (-2 * Real.pi ^ 2 * s))⁻¹) := by linarith
      _ = 2 * Real.exp (-2 * Real.pi ^ 2 * s) / (1 - Real.exp (-2 * Real.pi ^ 2 * s)) := by ring

private lemma tsum_mul_eq_tsum_prod {α β : Type} {f1 : α → ℝ} {f2 : β → ℝ}
    (hs1 : Summable f1) (hs2 : Summable f2) (hn1 : ∀ a, 0 ≤ f1 a) (hn2 : ∀ b, 0 ≤ f2 b) :
    (∑' a, f1 a) * (∑' b, f2 b) = ∑' p : α × β, f1 p.1 * f2 p.2 := by
  have hprod : Summable (fun p : α × β => f1 p.1 * f2 p.2) := Summable.mul_of_nonneg hs1 hs2 hn1 hn2
  rw [hprod.tsum_prod]
  simp_rw [tsum_mul_left, tsum_mul_right]

lemma htTheta_eq_cube {t : ℝ} (ht : 0 < t) {j : ℕ} (hj : 1 ≤ j) :
    htTheta t j = (ht1D (t * (j : ℝ))) ^ 3 := by
  have hs : 0 < t * (j : ℝ) := by positivity
  let g : ℤ → ℝ := fun m => Real.exp (-2 * Real.pi ^ 2 * (t * (j : ℝ)) * (m : ℝ) ^ 2)
  have h1 : Summable g := ht1D_summable hs
  have hgn : ∀ m, 0 ≤ g m := fun _ => (Real.exp_pos _).le
  have h2 := tsum_mul_eq_tsum_prod h1 h1 hgn hgn
  have hs2 : Summable (fun p : ℤ × ℤ => g p.1 * g p.2) := Summable.mul_of_nonneg h1 h1 hgn hgn
  have h3 := tsum_mul_eq_tsum_prod h1 hs2 hgn (fun p => mul_nonneg (hgn _) (hgn _))
  have hcube : (∑' m : ℤ, g m) ^ 3 = ∑' k : ℤ × (ℤ × ℤ), g k.1 * (g k.2.1 * g k.2.2) := by
    calc (∑' m, g m) ^ 3 = (∑' m, g m) * ((∑' m, g m) * (∑' m, g m)) := by ring
      _ = (∑' m, g m) * ∑' p : ℤ × ℤ, g p.1 * g p.2 := by rw [h2]
      _ = ∑' k : ℤ × (ℤ × ℤ), g k.1 * (g k.2.1 * g k.2.2) := h3
  change ∑' k : Fin 3 → ℤ, Real.exp (-t * (j : ℝ) * htEnergy k) = (∑' m : ℤ, g m) ^ 3
  rw [hcube]
  let e : ℤ × (ℤ × ℤ) ≃ (Fin 3 → ℤ) :=
    { toFun := fun ⟨a, b, c⟩ => ![a, b, c]
      invFun := fun k => (k 0, k 1, k 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun k => funext fun i => by fin_cases i <;> rfl }
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun ⟨a, b, c⟩ => ?_
  dsimp [g, e, htEnergy]; rw [← Real.exp_add, ← Real.exp_add, Fin.sum_univ_three]
  congr 1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]; ring

lemma htTheta_sub_one_exp_bound {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j →
      0 < htTheta t j - 1 ∧ htTheta t j - 1 ≤ C * Real.exp (-2 * Real.pi ^ 2 * t * (j : ℝ)) := by
  let r₀ := Real.exp (-2 * Real.pi ^ 2 * t)
  have hr₀_lt : r₀ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos Real.pi_pos])
  have hd_pos : 0 < 1 - r₀ := sub_pos.mpr hr₀_lt
  let B := 2 / (1 - r₀)
  refine ⟨B * (3 + 3 * B + B ^ 2), by positivity, fun j hj => ?_⟩
  rw [htTheta_eq_cube ht hj]
  have hs : 0 < t * (j : ℝ) := by positivity
  have ⟨hpos1, hle1⟩ := ht1D_sub_one_bounds hs
  have hrj_le : Real.exp (-2 * Real.pi ^ 2 * (t * (j : ℝ))) ≤ r₀ :=
    Real.exp_le_exp.mpr (by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have h1 : t ≤ t * (j : ℝ) := le_mul_of_one_le_right ht.le hj1
      nlinarith [sq_pos_of_pos Real.pi_pos])
  set δ := ht1D (t * (j : ℝ)) - 1
  have hδ_le : δ ≤ B * Real.exp (-2 * Real.pi ^ 2 * t * (j : ℝ)) := by
    have hden : 1 - r₀ ≤ 1 - Real.exp (-2 * Real.pi ^ 2 * (t * (j : ℝ))) := by linarith
    calc δ ≤ 2 * Real.exp (-2 * Real.pi ^ 2 * (t * (j : ℝ))) /
              (1 - Real.exp (-2 * Real.pi ^ 2 * (t * (j : ℝ)))) := hle1
      _ ≤ 2 * Real.exp (-2 * Real.pi ^ 2 * (t * (j : ℝ))) / (1 - r₀) :=
            div_le_div_of_nonneg_left (by positivity) hd_pos hden
      _ = B * Real.exp (-2 * Real.pi ^ 2 * t * (j : ℝ)) := by dsimp [B]; ring_nf
  have hδ_leB : δ ≤ B := hδ_le.trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_pos_of_pos Real.pi_pos])))
  have hcube : (ht1D (t * (j : ℝ))) ^ 3 - 1 = δ * (3 + 3 * δ + δ ^ 2) := by
    have : ht1D (t * (j : ℝ)) = 1 + δ := by dsimp [δ]; ring
    rw [this]; ring
  rw [hcube]
  refine ⟨by positivity, ?_⟩
  calc δ * (3 + 3 * δ + δ ^ 2)
      ≤ (B * Real.exp (-2 * Real.pi ^ 2 * t * (j : ℝ))) * (3 + 3 * B + B ^ 2) :=
        mul_le_mul hδ_le (by nlinarith) (by positivity) (by positivity)
    _ = B * (3 + 3 * B + B ^ 2) * Real.exp (-2 * Real.pi ^ 2 * t * (j : ℝ)) := by ring

lemma htTheta_summable_bound {t : ℝ} (ht : 0 < t) {η : ℝ} (hη : η < 2 * Real.pi ^ 2 * t) :
    Summable (fun j : ℕ => Real.exp (η * ((j + 1 : ℕ) : ℝ)) * (htTheta t (j + 1) - 1)) := by
  obtain ⟨C, _, hC⟩ := htTheta_sub_one_exp_bound ht
  have hr_lt : Real.exp (η - 2 * Real.pi ^ 2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (Real.exp_pos _).le (hC (j + 1) (Nat.succ_pos j)).1.le)
    (fun j => ?_)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left (C * Real.exp (η - 2 * Real.pi ^ 2 * t)))
  calc Real.exp (η * ((j + 1 : ℕ) : ℝ)) * (htTheta t (j + 1) - 1)
      ≤ Real.exp (η * ((j + 1 : ℕ) : ℝ)) * (C * Real.exp (-2 * Real.pi ^ 2 * t * ((j + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hC (j + 1) (Nat.succ_pos j)).2 (Real.exp_pos _).le
    _ = C * Real.exp ((η - 2 * Real.pi ^ 2 * t) * ((j + 1 : ℕ) : ℝ)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ = C * Real.exp (η - 2 * Real.pi ^ 2 * t) * (Real.exp (η - 2 * Real.pi ^ 2 * t)) ^ j := by
        rw [mul_assoc C, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; push_cast; ring

lemma htTheta_summable_div {t : ℝ} (ht : 0 < t) :
    Summable (fun j : ℕ => (htTheta t (j + 1) - 1) / ((j : ℝ) + 1)) := by
  obtain ⟨C, _, hC⟩ := htTheta_sub_one_exp_bound ht
  have hs := htTheta_summable_bound ht (η := 0) (by positivity)
  refine Summable.of_nonneg_of_le
    (fun j => div_nonneg (hC (j + 1) (Nat.succ_pos j)).1.le (by positivity))
    (fun j => by
      have h1 := div_le_self (hC (j + 1) (Nat.succ_pos j)).1.le (by linarith [Nat.cast_nonneg (α := ℝ) j] : (1 : ℝ) ≤ (j : ℝ) + 1)
      simpa using h1)
    hs

/-- 1D Charlier polynomial with parameter `1 / j`: coefficient of `z^m / m!` in `e^{-z/j} (1+z)^c`. -/
def charlier1 (j c m : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1),
    (-1 / (j : ℝ)) ^ (m - r) * (m.choose r : ℝ) * (c.descFactorial r : ℝ)

/-- Multivariate Charlier polynomial on permutations for exponent vector `a : Fin K → ℕ`. -/
def charlierK {X : Type*} [Fintype X] [DecidableEq X] {K : ℕ} (a : Fin K → ℕ) (σ : Equiv.Perm X) : ℝ :=
  ∏ i : Fin K, charlier1 (i.1 + 1) (cycNum σ (i.1 + 1)) (a i)

/-- Weighted degree `∑ i, (i + 1) * a i`. -/
def wdeg {K : ℕ} (a : Fin K → ℕ) : ℕ := ∑ i : Fin K, (i.1 + 1) * a i

/-- Absolute Charlier upper-bound function: coefficient of `u^m / m!` in `e^{u/j} (1+u)^c`. -/
def charlier1Pos (j c m : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1),
    (1 / (j : ℝ)) ^ (m - r) * (m.choose r : ℝ) * (c.descFactorial r : ℝ)

lemma charlier1_abs_le_pos (j c m : ℕ) : |charlier1 j c m| ≤ charlier1Pos j c m := by
  unfold charlier1 charlier1Pos
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [abs_mul, abs_mul, abs_pow, neg_div, abs_neg,
    abs_of_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg j)),
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]

private lemma hasSum_charlier_gen (j c : ℕ) (sgn u : ℝ) :
    HasSum (fun m : ℕ => (u ^ m / (m.factorial : ℝ)) *
      ∑ r ∈ Finset.range (m + 1), (sgn / (j : ℝ)) ^ (m - r) * (m.choose r : ℝ) * (c.descFactorial r : ℝ))
      (Real.exp (sgn * u / (j : ℝ)) * (1 + u) ^ c) := by
  have he : HasSum (fun s : ℕ => (sgn * u / (j : ℝ)) ^ s / (s.factorial : ℝ)) (Real.exp (sgn * u / (j : ℝ))) :=
    Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (sgn * u / (j : ℝ))
  -- Expand as a FINITE sum over `r ∈ range (c + 1)` of shifted exponential series!
  let term (r m : ℕ) : ℝ :=
    if r ≤ m then
      (u ^ r / (r.factorial : ℝ) * (c.descFactorial r : ℝ)) *
        ((sgn * u / (j : ℝ)) ^ (m - r) / ((m - r).factorial : ℝ))
    else 0
  have hterm_sum : ∀ r ∈ Finset.range (c + 1),
      HasSum (term r) ((u ^ r / (r.factorial : ℝ) * (c.descFactorial r : ℝ)) * Real.exp (sgn * u / (j : ℝ))) := by
    intro r _
    have hshift : HasSum (fun s : ℕ => term r (s + r))
        ((u ^ r / (r.factorial : ℝ) * (c.descFactorial r : ℝ)) * Real.exp (sgn * u / (j : ℝ))) := by
      have h := he.mul_left (u ^ r / (r.factorial : ℝ) * (c.descFactorial r : ℝ))
      refine h.congr_fun fun s => ?_
      simp [term, Nat.le_add_left]
    rw [← hasSum_nat_add_iff' r]
    have h0 : ∑ i ∈ Finset.range r, term r i = 0 :=
      Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega)
    simpa [h0] using hshift
  have hfin := hasSum_sum hterm_sum
  have hrhs : ∑ r ∈ Finset.range (c + 1),
      (u ^ r / (r.factorial : ℝ) * (c.descFactorial r : ℝ)) * Real.exp (sgn * u / (j : ℝ)) =
      Real.exp (sgn * u / (j : ℝ)) * (1 + u) ^ c := by
    rw [← Finset.sum_mul, ← one_add_pow_eq_sum_descFactorial u c c le_rfl, mul_comm]
  rw [hrhs] at hfin
  refine hfin.congr_fun fun m => ?_
  rw [Finset.mul_sum]
  have htrunc : ∑ r ∈ Finset.range (c + 1), term r m = ∑ r ∈ Finset.range (m + 1),
      if r ≤ c then term r m else 0 := by
    refine Finset.sum_bij_ne_zero (fun r _ _ => r)
      (fun r _ hne => by
        have hrm : r ≤ m := by by_contra h; exact hne (if_neg h)
        exact Finset.mem_range.mpr (by omega))
      (fun _ _ _ _ _ _ h => h)
      (fun r hr hne => by
        have hrc : r ≤ c := by by_contra h; exact hne (if_neg h)
        exact ⟨r, Finset.mem_range.mpr (by omega), by rwa [if_pos hrc] at hne, rfl⟩)
      (fun r hr _ => (if_pos (by have := Finset.mem_range.mp hr; omega)).symm)
  rw [htrunc]; refine Finset.sum_congr rfl fun r hr => ?_
  have hrm : r ≤ m := by have := Finset.mem_range.mp hr; omega
  by_cases hrc : r ≤ c
  · rw [if_pos hrc]; dsimp [term]; rw [if_pos hrm]
    have hch : (m.choose r : ℝ) * (r.factorial : ℝ) * ((m - r).factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrm
    have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (r.factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((m - r).factorial : ℝ) ≠ 0 := by positivity
    have hpow : u ^ m = u ^ (m - r) * u ^ r := by rw [← pow_add, Nat.sub_add_cancel hrm]
    rw [hpow, show (sgn * u / (j : ℝ)) ^ (m - r) = (sgn / (j : ℝ)) ^ (m - r) * u ^ (m - r) by
      rw [← mul_pow]; congr 1; ring]
    field_simp [h1, h2, h3]; rw [← hch]; ring
  · rw [if_neg hrc, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c < r), Nat.cast_zero, mul_zero, mul_zero]

lemma charlier1_genfun (j c : ℕ) (u : ℝ) :
    HasSum (fun m : ℕ => (u ^ m / (m.factorial : ℝ)) * charlier1 j c m)
      (Real.exp (-u / (j : ℝ)) * (1 + u) ^ c) := by
  simpa [charlier1, neg_div] using hasSum_charlier_gen j c (-1) u

lemma charlier1Pos_genfun (j c : ℕ) (u : ℝ) :
    HasSum (fun m : ℕ => (u ^ m / (m.factorial : ℝ)) * charlier1Pos j c m)
      (Real.exp (u / (j : ℝ)) * (1 + u) ^ c) := by
  simpa [charlier1Pos] using hasSum_charlier_gen j c 1 u

/-- `PK`: truncation of the Charlier expansion of `G1` to weighted degree `≤ K`. -/
def charlierTrunc {X : Type*} [Fintype X] [DecidableEq X] (t : ℝ) (K : ℕ) (σ : Equiv.Perm X) : ℝ :=
  ∑ a ∈ (Finset.univ : Finset (Fin K → Fin (K + 1))).filter
      (fun a => wdeg (fun i => (a i).1) ≤ K),
    (∏ i : Fin K, (htTheta t (i.1 + 1) - 1) ^ (a i).1 / ((a i).1.factorial : ℝ)) *
      charlierK (fun i => (a i).1) σ

/-- `G1_cut`: the first `K` cycle-length factors of `G1`. -/
def G1Cut {X : Type*} [Fintype X] [DecidableEq X] (t : ℝ) (K : ℕ) (σ : Equiv.Perm X) : ℝ :=
  ∏ i : Fin K, Real.exp (-(htTheta t (i.1 + 1) - 1) / ((i.1 + 1 : ℕ) : ℝ)) *
    (htTheta t (i.1 + 1)) ^ (cycNum σ (i.1 + 1))

/-- `G1`: exact `q = 1` limiting density `exp(-A_t) * ∏_{j=1}^V ht(t, j)^{C_j}`. -/
def G1 {X : Type*} [Fintype X] [DecidableEq X] (t : ℝ) (σ : Equiv.Perm X) : ℝ :=
  Real.exp (-(∑' j : ℕ, (htTheta t (j + 1) - 1) / ((j : ℝ) + 1))) *
    ∏ j ∈ Finset.range (Fintype.card X), (htTheta t (j + 1)) ^ (cycNum σ (j + 1))

/-- `Gq`: exact `q` limiting density `exp(-q * A_t) * ∏_{j=1}^V ht(t, j)^{C_j}`. -/
def Gq {X : Type*} [Fintype X] [DecidableEq X] (q : ℕ) (t : ℝ) (σ : Equiv.Perm X) : ℝ :=
  Real.exp (-(q : ℝ) * (∑' j : ℕ, (htTheta t (j + 1) - 1) / ((j : ℝ) + 1))) *
    ∏ j ∈ Finset.range (Fintype.card X), (htTheta t (j + 1)) ^ (cycNum σ (j + 1))

lemma Gq_eq_mul_G1 {X : Type*} [Fintype X] [DecidableEq X] (q : ℕ) (t : ℝ) (σ : Equiv.Perm X) :
    Gq q t σ = Real.exp (-((q : ℝ) - 1) * (∑' j : ℕ, (htTheta t (j + 1) - 1) / ((j : ℝ) + 1))) * G1 t σ := by
  unfold Gq G1; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma prod_le_prod_of_nn {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma tsum_prod_pi_nonneg : ∀ (K : ℕ) (f : Fin K → ℕ → ℝ),
    (∀ i m, 0 ≤ f i m) → (∀ i, Summable (f i)) →
    Summable (fun a : Fin K → ℕ => ∏ i : Fin K, f i (a i)) ∧
      ∑' a : Fin K → ℕ, ∏ i : Fin K, f i (a i) = ∏ i : Fin K, ∑' m : ℕ, f i m := by
  intro K; induction K with
  | zero =>
    intro _ _ _
    exact ⟨hasSum_fintype _ |>.summable, by simp [tsum_fintype]⟩
  | succ K ih =>
    intro f hf_nn hf_sum
    obtain ⟨hs', ht'⟩ := ih (fun i => f i.succ) (fun i m => hf_nn i.succ m) (fun i => hf_sum i.succ)
    let e : (ℕ × (Fin K → ℕ)) ≃ (Fin (K + 1) → ℕ) :=
      Fin.consEquiv (fun _ : Fin (K + 1) => ℕ)
    have hprod : Summable (fun p : ℕ × (Fin K → ℕ) => f 0 p.1 * ∏ i : Fin K, f i.succ (p.2 i)) :=
      (summable_prod_of_nonneg (f := fun p : ℕ × (Fin K → ℕ) => f 0 p.1 * ∏ i : Fin K, f i.succ (p.2 i))
        (fun p => mul_nonneg (hf_nn 0 p.1) (Finset.prod_nonneg fun i _ => hf_nn i.succ (p.2 i)))).mpr
        ⟨fun m0 => hs'.mul_left (f 0 m0),
          by simpa only [tsum_mul_left] using (hf_sum 0).mul_right (∑' a' : Fin K → ℕ, ∏ i : Fin K, f i.succ (a' i))⟩
    have hsum_eq : ∀ p : ℕ × (Fin K → ℕ),
        ∏ i : Fin (K + 1), f i (e p i) = f 0 p.1 * ∏ i : Fin K, f i.succ (p.2 i) := fun ⟨m0, a'⟩ => by
      rw [Fin.prod_univ_succ]
      change f 0 (Fin.cons (α := fun _ => ℕ) m0 a' 0) * ∏ i : Fin K, f i.succ (Fin.cons (α := fun _ => ℕ) m0 a' i.succ) = _
      simp only [Fin.cons_zero, Fin.cons_succ]
    have hsumm : Summable (fun a : Fin (K + 1) → ℕ => ∏ i : Fin (K + 1), f i (a i)) :=
      (e.summable_iff (f := fun a : Fin (K + 1) → ℕ => ∏ i : Fin (K + 1), f i (a i))).mp
        (hprod.congr fun p => (hsum_eq p).symm)
    refine ⟨hsumm, ?_⟩
    rw [← Equiv.tsum_eq e, tsum_congr hsum_eq, hprod.tsum_prod]
    calc ∑' m0 : ℕ, ∑' a' : Fin K → ℕ, f 0 m0 * ∏ i : Fin K, f i.succ (a' i)
        = ∑' m0 : ℕ, f 0 m0 * ∑' a' : Fin K → ℕ, ∏ i : Fin K, f i.succ (a' i) :=
          tsum_congr fun m0 => tsum_mul_left
      _ = ∑' m0 : ℕ, f 0 m0 * ∏ i : Fin K, ∑' m : ℕ, f i.succ m := by rw [ht']
      _ = (∑' m0 : ℕ, f 0 m0) * ∏ i : Fin K, ∑' m : ℕ, f i.succ m := tsum_mul_right
      _ = ∏ i : Fin (K + 1), ∑' m : ℕ, f i m :=
          (Fin.prod_univ_succ (fun i : Fin (K + 1) => ∑' m : ℕ, f i m)).symm

private lemma tsum_prod_pi_abs : ∀ (K : ℕ) (f : Fin K → ℕ → ℝ),
    (∀ i, Summable (fun m => |f i m|)) →
    ∑' a : Fin K → ℕ, ∏ i : Fin K, f i (a i) = ∏ i : Fin K, ∑' m : ℕ, f i m := by
  intro K; induction K with
  | zero => intro _ _; simp [tsum_fintype]
  | succ K ih =>
    intro f hff
    have hpos_m : Summable (fun a' : Fin K → ℕ => ∏ i : Fin K, |f i.succ (a' i)|) :=
      (tsum_prod_pi_nonneg K (fun i m => |f i.succ m|) (fun _ _ => abs_nonneg _) (fun i => hff i.succ)).1
    let e : (ℕ × (Fin K → ℕ)) ≃ (Fin (K + 1) → ℕ) :=
      Fin.consEquiv (fun _ : Fin (K + 1) => ℕ)
    have hsm : Summable (fun p : ℕ × (Fin K → ℕ) => f 0 p.1 * ∏ i : Fin K, f i.succ (p.2 i)) :=
      (Summable.mul_of_nonneg (f := fun m0 => |f 0 m0|) (g := fun a' : Fin K → ℕ => ∏ i : Fin K, |f i.succ (a' i)|)
        (hff 0) hpos_m (fun _ => abs_nonneg _)
        (fun _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)).of_norm_bounded fun p => by
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    rw [← Equiv.tsum_eq e]
    have heq : ∀ p : ℕ × (Fin K → ℕ),
        ∏ i : Fin (K + 1), f i (e p i) = f 0 p.1 * ∏ i : Fin K, f i.succ (p.2 i) := fun ⟨n0, a'⟩ => by
      rw [Fin.prod_univ_succ]
      change f 0 (Fin.cons (α := fun _ => ℕ) n0 a' 0) * ∏ i : Fin K, f i.succ (Fin.cons (α := fun _ => ℕ) n0 a' i.succ) = _
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [tsum_congr heq, hsm.tsum_prod]
    calc ∑' n0 : ℕ, ∑' a' : Fin K → ℕ, f 0 n0 * ∏ i : Fin K, f i.succ (a' i)
        = ∑' n0 : ℕ, f 0 n0 * ∑' a' : Fin K → ℕ, ∏ i : Fin K, f i.succ (a' i) :=
          tsum_congr fun n0 => tsum_mul_left
      _ = ∑' n0 : ℕ, f 0 n0 * ∏ i : Fin K, ∑' m : ℕ, f i.succ m := by
          rw [ih (fun i => f i.succ) (fun i => hff i.succ)]
      _ = (∑' n0 : ℕ, f 0 n0) * ∏ i : Fin K, ∑' m : ℕ, f i.succ m := tsum_mul_right
      _ = ∏ i : Fin (K + 1), ∑' m : ℕ, f i m :=
          (Fin.prod_univ_succ (fun i : Fin (K + 1) => ∑' m : ℕ, f i m)).symm

private lemma abs_tsum_sub_sum_le_of_bound {α : Type*} {f g : α → ℝ} {S : Finset α} {c : ℝ}
    (hc : 0 ≤ c) (hg_nn : ∀ a, 0 ≤ g a) (hg_sum : Summable g)
    (habs_sum : Summable (fun a => |f a|)) (h_le : ∀ a, a ∉ S → |f a| ≤ c * g a) :
    |(∑' a, f a) - ∑ a ∈ S, f a| ≤ c * ∑' a, g a := by
  have hfs : Summable f := habs_sum.of_abs
  have hsub : (∑' a, f a) - ∑ a ∈ S, f a = ∑' a : {a : α // a ∉ S}, f a.1 :=
    sub_eq_of_eq_add' (hfs.sum_add_tsum_compl (s := S)).symm
  rw [hsub]
  have hns : HasSum (fun a : {a : α // a ∉ S} => f a.1) (∑' a : {a : α // a ∉ S}, f a.1) :=
    (hfs.comp_injective Subtype.val_injective).hasSum
  exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hns) (Filter.Eventually.of_forall fun T => by
    calc |∑ a ∈ T, f a.1|
        ≤ ∑ a ∈ T, |f a.1| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ a ∈ T, c * g a.1 := Finset.sum_le_sum fun a _ => h_le a.1 a.2
      _ = c * ∑ a ∈ T.image Subtype.val, g a := by
          rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), Finset.mul_sum]
      _ ≤ c * ∑' a, g a := mul_le_mul_of_nonneg_left (hg_sum.sum_le_tsum _ fun a _ => hg_nn a) hc)

lemma abs_G1Cut_sub_charlierTrunc_le {X : Type*} [Fintype X] [DecidableEq X]
    {t : ℝ} (ht : 0 < t) {η : ℝ} (hη_pos : 0 < η) (K : ℕ) (σ : Equiv.Perm X) :
    |G1Cut t K σ - charlierTrunc t K σ| ≤
      Real.exp (-η * (K : ℝ)) *
        ∏ i : Fin K, Real.exp (Real.exp (η * ((i.1 + 1 : ℕ) : ℝ)) * (htTheta t (i.1 + 1) - 1) / ((i.1 + 1 : ℕ) : ℝ)) *
          (1 + Real.exp (η * ((i.1 + 1 : ℕ) : ℝ)) * (htTheta t (i.1 + 1) - 1)) ^ (cycNum σ (i.1 + 1)) := by
  let w : Fin K → ℝ := fun i => htTheta t (i.1 + 1) - 1
  have hw_pos : ∀ i : Fin K, 0 < w i := fun i => by
    obtain ⟨_, _, hC⟩ := htTheta_sub_one_exp_bound ht; exact (hC (i.1 + 1) (Nat.succ_pos _)).1
  let f : Fin K → ℕ → ℝ := fun i m =>
    ((w i) ^ m / (m.factorial : ℝ)) * charlier1 (i.1 + 1) (cycNum σ (i.1 + 1)) m
  let g : Fin K → ℕ → ℝ := fun i m =>
    ((Real.exp (η * ((i.1 + 1 : ℕ) : ℝ)) * w i) ^ m / (m.factorial : ℝ)) *
      charlier1Pos (i.1 + 1) (cycNum σ (i.1 + 1)) m
  have hg_sum : ∀ i : Fin K, HasSum (g i)
      (Real.exp (Real.exp (η * ((i.1 + 1 : ℕ) : ℝ)) * w i / ((i.1 + 1 : ℕ) : ℝ)) *
        (1 + Real.exp (η * ((i.1 + 1 : ℕ) : ℝ)) * w i) ^ (cycNum σ (i.1 + 1))) :=
    fun i => charlier1Pos_genfun (i.1 + 1) (cycNum σ (i.1 + 1)) _
  have hg_nn : ∀ i m, 0 ≤ g i m := fun i m =>
    mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le (hw_pos i).le) _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hf_le_g : ∀ i m, |f i m| ≤ g i m := fun i m => by
    have h1 : 1 ≤ Real.exp (η * ((i.1 + 1 : ℕ) : ℝ)) := Real.one_le_exp (by positivity)
    dsimp [f, g]
    rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (hw_pos i).le _) (Nat.cast_nonneg _))]
    exact mul_le_mul (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (hw_pos i).le (le_mul_of_one_le_left (hw_pos i).le h1) m) (Nat.cast_nonneg _))
      (charlier1_abs_le_pos _ _ _) (abs_nonneg _)
      (div_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le (hw_pos i).le) _) (Nat.cast_nonneg _))
  have hρ_le : ∀ a : Fin K → ℕ, |∏ i : Fin K, f i (a i)| ≤
      Real.exp (-η * (wdeg a : ℝ)) * ∏ i : Fin K, g i (a i) := fun a => by
    rw [Finset.abs_prod]
    have hexp_eq : Real.exp (-η * (wdeg a : ℝ)) * ∏ i : Fin K, (Real.exp (η * ((i.1 + 1 : ℕ) : ℝ))) ^ (a i) = 1 := by
      simp_rw [← Real.exp_nat_mul]; rw [← Real.exp_sum, ← Real.exp_add]
      have h0 : -η * (wdeg a : ℝ) + ∑ i : Fin K, (a i : ℝ) * (η * ((i.1 + 1 : ℕ) : ℝ)) = 0 := by
        unfold wdeg; push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun i _ => by ring
      rw [h0, Real.exp_zero]
    calc ∏ i : Fin K, |f i (a i)|
        = Real.exp (-η * (wdeg a : ℝ)) *
            ((∏ i : Fin K, (Real.exp (η * ((i.1 + 1 : ℕ) : ℝ))) ^ (a i)) * ∏ i : Fin K, |f i (a i)|) := by
            rw [← mul_assoc, hexp_eq, one_mul]
      _ = Real.exp (-η * (wdeg a : ℝ)) * ∏ i : Fin K, ((Real.exp (η * ((i.1 + 1 : ℕ) : ℝ))) ^ (a i) * |f i (a i)|) := by
            rw [Finset.prod_mul_distrib]
      _ ≤ Real.exp (-η * (wdeg a : ℝ)) * ∏ i : Fin K, g i (a i) :=
            mul_le_mul_of_nonneg_left (prod_le_prod_of_nn Finset.univ
              (fun i _ => mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (abs_nonneg _))
              fun i _ => by
                dsimp [f, g]
                rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (hw_pos i).le _) (Nat.cast_nonneg _)), mul_pow]
                have hfac_eq : (Real.exp (η * ((i.1 + 1 : ℕ) : ℝ))) ^ (a i) *
                    ((w i) ^ (a i) / ((a i).factorial : ℝ) * |charlier1 (i.1 + 1) (cycNum σ (i.1 + 1)) (a i)|) =
                    ((Real.exp (η * ((i.1 + 1 : ℕ) : ℝ))) ^ (a i) * (w i) ^ (a i) / ((a i).factorial : ℝ)) *
                      |charlier1 (i.1 + 1) (cycNum σ (i.1 + 1)) (a i)| := by ring
                rw [hfac_eq]
                exact mul_le_mul_of_nonneg_left (charlier1_abs_le_pos _ _ _)
                  (div_nonneg (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (pow_nonneg (hw_pos i).le _)) (Nat.cast_nonneg _)))
              (Real.exp_pos _).le
  obtain ⟨hg_ps, hg_pt⟩ := tsum_prod_pi_nonneg K g hg_nn (fun i => (hg_sum i).summable)
  have hf_abs_ps : Summable (fun a : Fin K → ℕ => |∏ i : Fin K, f i (a i)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun a => (hρ_le a).trans (mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => hg_nn i _)
        (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (wdeg a)])))) hg_ps
  have hf_ps : Summable (fun a : Fin K → ℕ => ∏ i : Fin K, f i (a i)) := hf_abs_ps.of_abs
  have hf_pt : ∑' a : Fin K → ℕ, ∏ i : Fin K, f i (a i) = G1Cut t K σ := by
    rw [tsum_prod_pi_abs K f (fun i => (hg_sum i).summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hf_le_g i))]
    unfold G1Cut; refine Finset.prod_congr rfl fun i _ => ?_
    have := (charlier1_genfun (i.1 + 1) (cycNum σ (i.1 + 1)) (w i)).tsum_eq
    simpa [f, w, add_sub_cancel] using this
  let S : Finset (Fin K → ℕ) := ((Finset.univ : Finset (Fin K → Fin (K + 1))).filter
    (fun a => wdeg (fun i => (a i).1) ≤ K)).image (fun a i => (a i).1)
  have hS_iff : ∀ a : Fin K → ℕ, a ∈ S ↔ wdeg a ≤ K := fun a => by
    constructor
    · rintro ha; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha; exact (Finset.mem_filter.mp hb).2
    · intro hle
      have hbd : ∀ i : Fin K, a i < K + 1 := fun i => by
        have h1 : a i ≤ (i.1 + 1) * a i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have h2 : (i.1 + 1) * a i ≤ wdeg a :=
          Finset.single_le_sum (f := fun k : Fin K => (k.1 + 1) * a k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      exact Finset.mem_image.mpr ⟨fun i => ⟨a i, hbd i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, rfl⟩
  have hPK_eq : charlierTrunc t K σ = ∑ a ∈ S, ∏ i : Fin K, f i (a i) := by
    unfold charlierTrunc
    refine Finset.sum_bij (fun a _ i => (a i).1)
      (fun a ha => Finset.mem_image_of_mem _ ha)
      (fun _ _ _ _ h => funext fun i => Fin.ext (congrFun h i))
      (fun a ha => by obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha; exact ⟨b, hb, rfl⟩)
      (fun a _ => by simp [f, w, charlierK, Finset.prod_mul_distrib])
  rw [← hf_pt, hPK_eq]
  have hbd := abs_tsum_sub_sum_le_of_bound (Real.exp_pos (-η * (K : ℝ))).le
    (fun a => Finset.prod_nonneg fun i _ => hg_nn i _) hg_ps hf_abs_ps fun a ha => by
      have hgt : K < wdeg a := by have := mt (hS_iff a).mpr ha; omega
      exact (hρ_le a).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hgt.le) (by linarith)))
        (Finset.prod_nonneg fun i _ => hg_nn i _))
  refine hbd.trans_eq ?_
  rw [hg_pt]; congr 1
  exact Finset.prod_congr rfl fun i _ => (hg_sum i).tsum_eq

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

lemma ewensE_G1_sub_G1Cut_sq_unif {X : Type*} [Fintype X] [DecidableEq X]
    {q K : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) (hK : K ≤ Fintype.card X) :
    let w : ℕ → ℝ := fun j => htTheta t (j + 1) - 1
    let R := ∑' j : ℕ, w (K + j) / (((K + j : ℕ) : ℝ) + 1)
    let u4 : ℕ → ℝ := fun j => (1 + w j) ^ 4 - 1
    ewensE q (fun σ : Equiv.Perm X => (G1 t σ - G1Cut t K σ) ^ 2) ≤
      2 * Real.sqrt (Real.exp (∑' j : ℕ, (q : ℝ) * u4 j / ((j : ℝ) + 1))) *
        (Real.sqrt (Real.exp (∑' j : ℕ, (q : ℝ) * u4 (K + j) / (((K + j : ℕ) : ℝ) + 1)) - 1) +
          (1 - Real.exp (-R))) := by
  intro w R u4
  have hwt_nn : ∀ σ : Equiv.Perm X, 0 ≤ ewensWt q σ := fun σ => by rw [ewensWt_eq_pow hq]; positivity
  have hsum_pos : 0 < ∑ σ : Equiv.Perm X, ewensWt q σ := by
    rw [sum_ewensWt_eq hq]; exact mul_pos (by positivity) (by exact_mod_cast ewensM_pos hq _)
  have hw_nn : ∀ j, 0 ≤ w j := fun j => by
    obtain ⟨_, _, hC⟩ := htTheta_sub_one_exp_bound ht; exact (hC (j + 1) (Nat.succ_pos _)).1.le
  have h1w : ∀ j, 1 + w j = htTheta t (j + 1) := fun j => by dsimp [w]; ring
  have hu4_nn : ∀ j, 0 ≤ u4 j := fun j => by
    dsimp [u4]
    have h1 : 1 ≤ 1 + w j := by linarith [hw_nn j]
    exact sub_nonneg.mpr (one_le_pow₀ h1)
  have hA_sum : Summable (fun j : ℕ => w j / ((j : ℝ) + 1)) := htTheta_summable_div ht
  have hu4_sum : Summable (fun j : ℕ => (q : ℝ) * u4 j / ((j : ℝ) + 1)) := by
    obtain ⟨C, _, hC⟩ := htTheta_sub_one_exp_bound ht
    have hs0 := htTheta_summable_bound ht (η := 0) (by positivity)
    have hbd : ∀ j, w j ≤ C := fun j =>
      (hC (j + 1) (Nat.succ_pos _)).2.trans (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by
          have hp : 0 ≤ 2 * Real.pi ^ 2 * t * ((j + 1 : ℕ) : ℝ) := by positivity
          linarith)))
    refine Summable.of_nonneg_of_le (fun j => div_nonneg (mul_nonneg (Nat.cast_nonneg q) (hu4_nn j)) (by positivity))
      (fun j => ?_) (hs0.mul_left ((q : ℝ) * (4 + 6 * C + 4 * C ^ 2 + C ^ 3)))
    have h0 := hw_nn j; have h1 := hbd j
    have hpoly : u4 j ≤ (4 + 6 * C + 4 * C ^ 2 + C ^ 3) * w j := by
      dsimp [u4]; rw [show (1 + w j) ^ 4 - 1 = w j * (4 + 6 * w j + 4 * (w j) ^ 2 + (w j) ^ 3) by ring]
      have hsq : (w j) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ h0 h1 2
      have hcu : (w j) ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ h0 h1 3
      have hc : 4 + 6 * w j + 4 * (w j) ^ 2 + (w j) ^ 3 ≤ 4 + 6 * C + 4 * C ^ 2 + C ^ 3 := by linarith
      calc w j * (4 + 6 * w j + 4 * (w j) ^ 2 + (w j) ^ 3)
          ≤ w j * (4 + 6 * C + 4 * C ^ 2 + C ^ 3) := mul_le_mul_of_nonneg_left hc h0
        _ = (4 + 6 * C + 4 * C ^ 2 + C ^ 3) * w j := mul_comm _ _
    calc (q : ℝ) * u4 j / ((j : ℝ) + 1)
        ≤ (q : ℝ) * u4 j := div_le_self (mul_nonneg (Nat.cast_nonneg q) (hu4_nn j)) (by linarith [Nat.cast_nonneg (α := ℝ) j])
      _ ≤ (q : ℝ) * ((4 + 6 * C + 4 * C ^ 2 + C ^ 3) * w j) := mul_le_mul_of_nonneg_left hpoly (Nat.cast_nonneg q)
      _ = (q : ℝ) * (4 + 6 * C + 4 * C ^ 2 + C ^ 3) * (Real.exp (0 * ((j + 1 : ℕ) : ℝ)) * (htTheta t (j + 1) - 1)) := by
          simp only [zero_mul, Real.exp_zero, one_mul]; dsimp [w]; ring
  have hR_eq : ∑' j : ℕ, w j / ((j : ℝ) + 1) =
      (∑ j ∈ Finset.range K, w j / ((j : ℝ) + 1)) + ∑' j : ℕ, w (K + j) / (((K + j : ℕ) : ℝ) + 1) := by
    rw [← hA_sum.sum_add_tsum_nat_add K]
    refine congrArg ((∑ j ∈ Finset.range K, w j / ((j : ℝ) + 1)) + ·) (tsum_congr fun j => ?_)
    rw [Nat.add_comm]
  let R' := ∑' j : ℕ, w (K + j) / (((K + j : ℕ) : ℝ) + 1)
  have hR'_nn : 0 ≤ R' := tsum_nonneg fun j => div_nonneg (hw_nn _) (by positivity)
  let Z : Equiv.Perm X → ℝ := fun σ =>
    ∏ j ∈ Finset.range (Fintype.card X - K), (1 + w (K + j)) ^ (cycNum σ (K + j + 1))
  have hZ : ∀ σ : Equiv.Perm X, G1 t σ = G1Cut t K σ * (Real.exp (-R') * Z σ) := fun σ => by
    unfold G1 G1Cut; dsimp [Z]
    have hsplit_p : ∏ j ∈ Finset.range (Fintype.card X), (htTheta t (j + 1)) ^ (cycNum σ (j + 1)) =
        (∏ i : Fin K, (htTheta t (i.1 + 1)) ^ (cycNum σ (i.1 + 1))) *
          ∏ j ∈ Finset.range (Fintype.card X - K), (1 + w (K + j)) ^ (cycNum σ (K + j + 1)) := by
      conv_lhs => rw [show Fintype.card X = K + (Fintype.card X - K) by omega]
      rw [Finset.prod_range_add]
      congr 1
      · exact (Fin.prod_univ_eq_prod_range (fun j => (htTheta t (j + 1)) ^ (cycNum σ (j + 1))) K).symm
      · exact Finset.prod_congr rfl fun j _ => by rw [h1w]
    have hsplit_e : Real.exp (-(∑' j : ℕ, (htTheta t (j + 1) - 1) / ((j : ℝ) + 1))) =
        (∏ i : Fin K, Real.exp (-(htTheta t (i.1 + 1) - 1) / ((i.1 + 1 : ℕ) : ℝ))) * Real.exp (-R') := by
      rw [← Real.exp_sum, ← Real.exp_add]; congr 1
      have hA : ∑' j : ℕ, (htTheta t (j + 1) - 1) / ((j : ℝ) + 1) =
          (∑ j ∈ Finset.range K, w j / ((j : ℝ) + 1)) + R' := hR_eq
      rw [hA]
      have hsumK : ∑ i : Fin K, -(htTheta t (i.1 + 1) - 1) / ((i.1 + 1 : ℕ) : ℝ) =
          -(∑ j ∈ Finset.range K, w j / ((j : ℝ) + 1)) := by
        have h1 : ∀ i : Fin K, -(htTheta t (i.1 + 1) - 1) / ((i.1 + 1 : ℕ) : ℝ) =
            -(w i.1 / ((i.1 : ℝ) + 1)) := fun i => by dsimp [w]; push_cast; ring
        simp_rw [h1, Finset.sum_neg_distrib]
        rw [Fin.sum_univ_eq_sum_range (fun j => w j / ((j : ℝ) + 1)) K]
      rw [hsumK]; ring
    rw [hsplit_p, hsplit_e, Finset.prod_mul_distrib]; ring
  have hZ_diff : ∀ σ : Equiv.Perm X,
      (Real.exp (-R') * Z σ - 1) ^ 2 ≤ 2 * (Z σ - 1) ^ 2 + 2 * (1 - Real.exp (-R')) ^ 2 := fun σ => by
    have hZ_ge : 1 ≤ Z σ := one_le_prod_real _ fun j _ => one_le_pow₀ (by linarith [hw_nn (K + j)])
    have he_le : Real.exp (-R') ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he_nn : 0 ≤ Real.exp (-R') := (Real.exp_pos _).le
    have h1 : |Real.exp (-R') * Z σ - 1| ≤ (Z σ - 1) + (1 - Real.exp (-R')) := by
      rw [show Real.exp (-R') * Z σ - 1 = Real.exp (-R') * (Z σ - 1) - (1 - Real.exp (-R')) by ring]
      calc |Real.exp (-R') * (Z σ - 1) - (1 - Real.exp (-R'))|
          ≤ |Real.exp (-R') * (Z σ - 1)| + |1 - Real.exp (-R')| := abs_sub _ _
        _ = Real.exp (-R') * (Z σ - 1) + (1 - Real.exp (-R')) := by
            rw [abs_of_nonneg (mul_nonneg he_nn (by linarith)), abs_of_nonneg (by linarith)]
        _ ≤ 1 * (Z σ - 1) + (1 - Real.exp (-R')) := by nlinarith
        _ = _ := by ring
    calc (Real.exp (-R') * Z σ - 1) ^ 2 = |Real.exp (-R') * Z σ - 1| ^ 2 := (sq_abs _).symm
      _ ≤ ((Z σ - 1) + (1 - Real.exp (-R'))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ 2 * (Z σ - 1) ^ 2 + 2 * (1 - Real.exp (-R')) ^ 2 := by nlinarith [sq_nonneg ((Z σ - 1) - (1 - Real.exp (-R')))]
  have hGcut4 : ewensE q (fun σ : Equiv.Perm X => (G1Cut t K σ) ^ 4) ≤
      Real.exp (∑' j : ℕ, (q : ℝ) * u4 j / ((j : ℝ) + 1)) := by
    have hpt : ∀ σ : Equiv.Perm X, (G1Cut t K σ) ^ 4 ≤
        ∏ i : Fin K, (1 + u4 i.1) ^ (cycNum σ (i.1 + 1)) := fun σ => by
      unfold G1Cut; rw [← Finset.prod_pow]
      refine prod_le_prod_of_nn Finset.univ (fun i _ => pow_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith [hw_nn i.1, h1w i.1]) _)) _) fun i _ => ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      have he1 : Real.exp ((4 : ℕ) * (-(htTheta t (i.1 + 1) - 1) / ((i.1 + 1 : ℕ) : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg 4)
          (div_nonpos_of_nonpos_of_nonneg (by linarith [hw_nn i.1]) (Nat.cast_nonneg _)))
      exact (mul_le_of_le_one_left (pow_nonneg (pow_nonneg (by linarith [hw_nn i.1, h1w i.1]) _) _) he1).trans_eq
        (by rw [← pow_mul, mul_comm _ 4, pow_mul]; congr 1; dsimp [u4]; rw [h1w]; ring)
    have hmono : ewensE q (fun σ : Equiv.Perm X => (G1Cut t K σ) ^ 4) ≤
        ewensE q (fun σ : Equiv.Perm X => ∏ i : Fin K, (1 + u4 i.1) ^ (cycNum σ (i.1 + 1))) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hwt_nn σ)) hsum_pos.le
    refine hmono.trans ((ewens_prod_pow_le_exp hq (fun i => hu4_nn i.1)).trans (Real.exp_le_exp.mpr ?_))
    have hsumK : ∑ i : Fin K, (q : ℝ) * u4 i.1 / ((i.1 + 1 : ℕ) : ℝ) =
        ∑ j ∈ Finset.range K, (q : ℝ) * u4 j / ((j : ℝ) + 1) := by
      simp_rw [Nat.cast_add, Nat.cast_one]
      exact Fin.sum_univ_eq_sum_range (fun j => (q : ℝ) * u4 j / ((j : ℝ) + 1)) K
    rw [hsumK]
    exact hu4_sum.sum_le_tsum (Finset.range K) fun j _ => div_nonneg (mul_nonneg (Nat.cast_nonneg q) (hu4_nn j)) (by positivity)
  have hcs : ∀ f g : Equiv.Perm X → ℝ,
      ewensE q (fun σ => f σ * g σ) ≤ Real.sqrt (ewensE q (fun σ => (f σ) ^ 2)) * Real.sqrt (ewensE q (fun σ => (g σ) ^ 2)) := by
    intro f g; unfold ewensE
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun σ : Equiv.Perm X => Real.sqrt (ewensWt q σ) * f σ)
      (fun σ : Equiv.Perm X => Real.sqrt (ewensWt q σ) * g σ)
    have hlhs : ∑ σ, (Real.sqrt (ewensWt q σ) * f σ) * (Real.sqrt (ewensWt q σ) * g σ) =
        ∑ σ, ewensWt q σ * (f σ * g σ) := Finset.sum_congr rfl fun σ _ => by
      calc (Real.sqrt (ewensWt q σ) * f σ) * (Real.sqrt (ewensWt q σ) * g σ)
          = (Real.sqrt (ewensWt q σ) * Real.sqrt (ewensWt q σ)) * (f σ * g σ) := by ring
        _ = ewensWt q σ * (f σ * g σ) := by rw [Real.mul_self_sqrt (hwt_nn σ)]
    have hrhs1 : ∑ σ, (Real.sqrt (ewensWt q σ) * f σ) ^ 2 = ∑ σ, ewensWt q σ * (f σ) ^ 2 :=
      Finset.sum_congr rfl fun σ _ => by rw [mul_pow, Real.sq_sqrt (hwt_nn σ)]
    have hrhs2 : ∑ σ, (Real.sqrt (ewensWt q σ) * g σ) ^ 2 = ∑ σ, ewensWt q σ * (g σ) ^ 2 :=
      Finset.sum_congr rfl fun σ _ => by rw [mul_pow, Real.sq_sqrt (hwt_nn σ)]
    rw [hlhs, hrhs1, hrhs2] at h1
    rw [← Real.sqrt_mul (div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (hwt_nn σ) (sq_nonneg _)) hsum_pos.le)]
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (mul_nonneg (div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (hwt_nn σ) (sq_nonneg _)) hsum_pos.le)
      (div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (hwt_nn σ) (sq_nonneg _)) hsum_pos.le)),
      div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  have hZ4_le : ewensE q (fun σ : Equiv.Perm X => (Z σ - 1) ^ 4) ≤
      Real.exp (∑' j : ℕ, (q : ℝ) * u4 (K + j) / (((K + j : ℕ) : ℝ) + 1)) - 1 := by
    have hpt : ∀ σ : Equiv.Perm X, (Z σ - 1) ^ 4 ≤ (Z σ) ^ 4 - 1 := fun σ => by
      have hz : 1 ≤ Z σ := one_le_prod_real _ fun j _ => one_le_pow₀ (by linarith [hw_nn (K + j)])
      have hfac : (Z σ) ^ 4 - 1 - (Z σ - 1) ^ 4 = 2 * (Z σ - 1) * (2 * (Z σ) ^ 2 - Z σ + 1) := by ring
      have hq_nn : 0 ≤ 2 * (Z σ) ^ 2 - Z σ + 1 := by nlinarith [sq_nonneg (Z σ - 1)]
      nlinarith
    have h1 : ewensE q (fun σ : Equiv.Perm X => (Z σ - 1) ^ 4) ≤ ewensE q (fun σ : Equiv.Perm X => (Z σ) ^ 4) - 1 := by
      unfold ewensE
      have hlin : (∑ σ : Equiv.Perm X, ewensWt q σ * ((Z σ) ^ 4 - 1)) / ∑ σ : Equiv.Perm X, ewensWt q σ =
          (∑ σ : Equiv.Perm X, ewensWt q σ * (Z σ) ^ 4) / ∑ σ : Equiv.Perm X, ewensWt q σ - 1 := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sub_div, div_self hsum_pos.ne']
      rw [← hlin]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hwt_nn σ)) hsum_pos.le
    let uFull : Fin (Fintype.card X) → ℝ := fun i => if i.1 < K then 0 else u4 i.1
    have hZ4_eq : ∀ σ : Equiv.Perm X, (Z σ) ^ 4 = ∏ i : Fin (Fintype.card X), (1 + uFull i) ^ (cycNum σ (i.1 + 1)) := by
      intro σ; dsimp [Z]; rw [← Finset.prod_pow]
      have hsplit : ∏ i : Fin (Fintype.card X), (1 + uFull i) ^ (cycNum σ (i.1 + 1)) =
          (∏ j ∈ Finset.range K, (1 + (if j < K then 0 else u4 j)) ^ (cycNum σ (j + 1))) *
          ∏ j ∈ Finset.range (Fintype.card X - K), (1 + (if K + j < K then 0 else u4 (K + j))) ^ (cycNum σ (K + j + 1)) := by
        rw [Fin.prod_univ_eq_prod_range (fun j => (1 + (if j < K then 0 else u4 j)) ^ (cycNum σ (j + 1))) (Fintype.card X)]
        conv_lhs => rw [show Fintype.card X = K + (Fintype.card X - K) by omega]
        exact Finset.prod_range_add _ K (Fintype.card X - K)
      rw [hsplit]
      have hhead : ∏ j ∈ Finset.range K, (1 + (if j < K then 0 else u4 j)) ^ (cycNum σ (j + 1)) = 1 :=
        Finset.prod_eq_one fun j hj => by rw [if_pos (Finset.mem_range.mp hj), add_zero, one_pow]
      rw [hhead, one_mul]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [if_neg (by omega), ← pow_mul, mul_comm _ 4, pow_mul]; congr 1; dsimp [u4]; ring
    have heg := ewens_prod_pow_le_exp (X := X) hq (u := uFull)
      (fun i => by dsimp [uFull]; split_ifs <;> [exact le_rfl; exact hu4_nn _])
    have hsum_tail : ∑ i : Fin (Fintype.card X), (q : ℝ) * uFull i / ((i.1 + 1 : ℕ) : ℝ) ≤
        ∑' j : ℕ, (q : ℝ) * u4 (K + j) / (((K + j : ℕ) : ℝ) + 1) := by
      have hcast : ∑ i : Fin (Fintype.card X), (q : ℝ) * uFull i / ((i.1 + 1 : ℕ) : ℝ) =
          ∑ j ∈ Finset.range (Fintype.card X), (q : ℝ) * (if j < K then 0 else u4 j) / ((j : ℝ) + 1) := by
        simp_rw [uFull, Nat.cast_add, Nat.cast_one]
        exact Fin.sum_univ_eq_sum_range (fun j => (q : ℝ) * (if j < K then 0 else u4 j) / ((j : ℝ) + 1)) (Fintype.card X)
      rw [hcast]
      conv_lhs => rw [show Fintype.card X = K + (Fintype.card X - K) by omega]
      rw [Finset.sum_range_add, Finset.sum_eq_zero (fun j hj => by rw [if_pos (Finset.mem_range.mp hj), mul_zero, zero_div]), zero_add]
      have hts_nn : ∀ j : ℕ, 0 ≤ (q : ℝ) * u4 (K + j) / (((K + j : ℕ) : ℝ) + 1) := fun j =>
        div_nonneg (mul_nonneg (Nat.cast_nonneg q) (hu4_nn _)) (by positivity)
      have hts_sum : Summable (fun j : ℕ => (q : ℝ) * u4 (K + j) / (((K + j : ℕ) : ℝ) + 1)) :=
        ((summable_nat_add_iff K).mpr hu4_sum).congr fun j => by push_cast; ring_nf
      calc ∑ j ∈ Finset.range (Fintype.card X - K),
              (q : ℝ) * (if K + j < K then 0 else u4 (K + j)) / (((K + j : ℕ) : ℝ) + 1)
          = ∑ j ∈ Finset.range (Fintype.card X - K),
              (q : ℝ) * u4 (K + j) / (((K + j : ℕ) : ℝ) + 1) :=
            Finset.sum_congr rfl fun j _ => by rw [if_neg (by omega)]
        _ ≤ ∑' j : ℕ, (q : ℝ) * u4 (K + j) / (((K + j : ℕ) : ℝ) + 1) :=
            hts_sum.sum_le_tsum _ fun _ _ => hts_nn _
    have hZ4_ew : ewensE q (fun σ : Equiv.Perm X => (Z σ) ^ 4) ≤
        Real.exp (∑' j : ℕ, (q : ℝ) * u4 (K + j) / (((K + j : ℕ) : ℝ) + 1)) := by
      have : ewensE q (fun σ : Equiv.Perm X => (Z σ) ^ 4) =
          ewensE q (fun σ : Equiv.Perm X => ∏ i : Fin (Fintype.card X), (1 + uFull i) ^ (cycNum σ (i.1 + 1))) := by
        simp_rw [hZ4_eq]
      rw [this]; exact heg.trans (Real.exp_le_exp.mpr hsum_tail)
    linarith
  have hE1 : ewensE q (fun σ : Equiv.Perm X => (G1Cut t K σ) ^ 2 * (Z σ - 1) ^ 2) ≤
      Real.sqrt (Real.exp (∑' j : ℕ, (q : ℝ) * u4 j / ((j : ℝ) + 1))) *
        Real.sqrt (Real.exp (∑' j : ℕ, (q : ℝ) * u4 (K + j) / (((K + j : ℕ) : ℝ) + 1)) - 1) := by
    refine (hcs (fun σ => (G1Cut t K σ) ^ 2) (fun σ => (Z σ - 1) ^ 2)).trans ?_
    have ha : ewensE q (fun σ : Equiv.Perm X => ((G1Cut t K σ) ^ 2) ^ 2) = ewensE q (fun σ : Equiv.Perm X => (G1Cut t K σ) ^ 4) := by congr 1; funext σ; ring
    have hb : ewensE q (fun σ : Equiv.Perm X => ((Z σ - 1) ^ 2) ^ 2) = ewensE q (fun σ : Equiv.Perm X => (Z σ - 1) ^ 4) := by congr 1; funext σ; ring
    rw [ha, hb]
    exact mul_le_mul (Real.sqrt_le_sqrt hGcut4) (Real.sqrt_le_sqrt hZ4_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hE2 : ewensE q (fun σ : Equiv.Perm X => (G1Cut t K σ) ^ 2) ≤
      Real.sqrt (Real.exp (∑' j : ℕ, (q : ℝ) * u4 j / ((j : ℝ) + 1))) := by
    have h := hcs (fun σ => (G1Cut t K σ) ^ 2) (fun _ => 1)
    have ha : ewensE q (fun σ : Equiv.Perm X => ((G1Cut t K σ) ^ 2) ^ 2) = ewensE q (fun σ : Equiv.Perm X => (G1Cut t K σ) ^ 4) := by congr 1; funext σ; ring
    have hb : ewensE q (fun _ : Equiv.Perm X => (1 : ℝ) ^ 2) = 1 := by unfold ewensE; simp [div_self hsum_pos.ne']
    simp only [mul_one, ha, hb, Real.sqrt_one] at h
    exact h.trans (Real.sqrt_le_sqrt hGcut4)
  have hlin_bd : ewensE q (fun σ : Equiv.Perm X => (G1 t σ - G1Cut t K σ) ^ 2) ≤
      2 * ewensE q (fun σ : Equiv.Perm X => (G1Cut t K σ) ^ 2 * (Z σ - 1) ^ 2) +
        2 * (1 - Real.exp (-R')) ^ 2 * ewensE q (fun σ : Equiv.Perm X => (G1Cut t K σ) ^ 2) := by
    unfold ewensE
    have hpt : ∀ σ : Equiv.Perm X, (G1 t σ - G1Cut t K σ) ^ 2 ≤
        2 * ((G1Cut t K σ) ^ 2 * (Z σ - 1) ^ 2) + 2 * (1 - Real.exp (-R')) ^ 2 * (G1Cut t K σ) ^ 2 := fun σ => by
      rw [show G1 t σ - G1Cut t K σ = G1Cut t K σ * (Real.exp (-R') * Z σ - 1) by rw [hZ σ]; ring, mul_pow]
      nlinarith [hZ_diff σ, sq_nonneg (G1Cut t K σ)]
    calc (∑ σ, ewensWt q σ * (G1 t σ - G1Cut t K σ) ^ 2) / ∑ σ, ewensWt q σ
        ≤ (∑ σ, ewensWt q σ * (2 * ((G1Cut t K σ) ^ 2 * (Z σ - 1) ^ 2) +
            2 * (1 - Real.exp (-R')) ^ 2 * (G1Cut t K σ) ^ 2)) / ∑ σ, ewensWt q σ :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hwt_nn σ)) hsum_pos.le
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, add_div, mul_left_comm (ewensWt q _), ← Finset.mul_sum, mul_div_assoc]
  have h1e_le : (1 - Real.exp (-R')) ^ 2 ≤ 1 - Real.exp (-R') := by
    have h0 : 0 ≤ 1 - Real.exp (-R') := by linarith [Real.exp_le_one_iff.mpr (by linarith : -R' ≤ 0)]
    have h1 : 1 - Real.exp (-R') ≤ 1 := by linarith [Real.exp_pos (-R')]
    nlinarith
  have hE2_nn : 0 ≤ ewensE q (fun σ => (G1Cut t K σ) ^ 2) :=
    div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (hwt_nn σ) (sq_nonneg _)) hsum_pos.le
  calc ewensE q (fun σ => (G1 t σ - G1Cut t K σ) ^ 2)
      ≤ 2 * ewensE q (fun σ => (G1Cut t K σ) ^ 2 * (Z σ - 1) ^ 2) +
          2 * (1 - Real.exp (-R')) ^ 2 * ewensE q (fun σ => (G1Cut t K σ) ^ 2) := hlin_bd
    _ ≤ 2 * (Real.sqrt (Real.exp (∑' j : ℕ, (q : ℝ) * u4 j / ((j : ℝ) + 1))) *
          Real.sqrt (Real.exp (∑' j : ℕ, (q : ℝ) * u4 (K + j) / (((K + j : ℕ) : ℝ) + 1)) - 1)) +
        2 * (1 - Real.exp (-R')) * Real.sqrt (Real.exp (∑' j : ℕ, (q : ℝ) * u4 j / ((j : ℝ) + 1))) := by
        nlinarith [Real.sqrt_nonneg (Real.exp (∑' j : ℕ, (q : ℝ) * u4 j / ((j : ℝ) + 1)))]
    _ = _ := by ring

end FerroWPD
