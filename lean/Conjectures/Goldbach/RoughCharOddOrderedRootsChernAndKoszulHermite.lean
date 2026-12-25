import Mathlib

/-!
# Signed binomial coefficients, interpolation, contraction and growth

Independent formalization of the supplied Chapter 17 statements from
OurGoldbachProofs/anon-manuscript (Apache-2.0). For the complex over
ZMod 2, the differential at an inserted point decomposes into a
deletion and the differential on the smaller set. Insertion of a
fixed point then contracts the complex.
-/

namespace Ordered

open Polynomial

private def gb (a : ℤ) (k : ℕ) : ℚ :=
    (∏ i ∈ Finset.range k, ((a - (i : ℤ) : ℤ) : ℚ)) / (Nat.factorial k : ℚ)

private lemma gb_reflect (m k : ℕ) :
    gb ((k : ℤ) - 1 - m) k = (-1 : ℚ) ^ k * (Nat.choose m k : ℚ) := by
  rw [gb, Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range,
    ← mul_div_assoc]
  congr 1
  rw [← Finset.prod_range_reflect (fun i => (m : ℚ) - (i : ℚ)) k]
  rw [show (-1 : ℚ) ^ k = ∏ _i ∈ Finset.range k, (-1 : ℚ) by simp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hh : ((↑k - 1 - ↑m - ↑i : ℤ) : ℚ) =
      (((↑(k - 1 - i : ℕ) - ↑m : ℤ)) : ℚ) := by
    congr 1
    omega
  rw [hh]
  push_cast
  ring

private lemma coeff_two (a d : ℕ) :
    ((1 + Polynomial.C 2 * Polynomial.X : Polynomial ℚ) ^ a).coeff d =
      (2 : ℚ) ^ d * (Nat.choose a d : ℚ) := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← Polynomial.C_pow,
    Polynomial.coeff_mul_natCast, Polynomial.coeff_C_mul_X_pow]
  by_cases h : d ≤ a
  · rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega)), ite_eq_left rfl]
    intro i _ hi
    rw [ite_eq_right (Ne.symm hi), zero_mul]
  · rw [Nat.choose_eq_zero_of_lt (by omega : a < d), Nat.cast_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [ite_eq_right (by omega : d ≠ i), zero_mul]

private lemma coeff_bound (a b d : ℕ) :
    (((1 + Polynomial.C 2 * Polynomial.X) ^ a *
      (1 + Polynomial.X) ^ b : Polynomial ℚ).coeff d) ≤
      (2 : ℚ) ^ d * (Nat.choose (a + b) d : ℚ) := by
  rw [Polynomial.coeff_mul, Nat.add_choose_eq, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro ij hij
  have he : ij.1 + ij.2 = d := by simpa using hij
  rw [coeff_two, Polynomial.coeff_one_add_X_pow, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

private lemma coeff_eq (a b d : ℕ) :
    (-1 : ℚ) ^ d *
      (∑ k ∈ Finset.range (d + 1),
        gb ((d : ℤ) - 1 - (a + b : ℕ)) k *
          ((-1 : ℚ) ^ (d - k) * (Nat.choose a (d - k) : ℚ))) =
      (((1 + Polynomial.C 2 * Polynomial.X) ^ a *
        (1 + Polynomial.X) ^ b : Polynomial ℚ).coeff d) := by
  have he : (1 + Polynomial.C 2 * Polynomial.X : Polynomial ℚ) =
      Polynomial.X + (1 + Polynomial.X) := by
    rw [map_ofNat]
    ring
  rw [he, add_pow, Finset.sum_mul, Polynomial.finsetSum_coeff, Finset.mul_sum]
  rw [← Finset.sum_range_reflect _ (d + 1)]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
  · intro i hi ha
    have h₁ := Finset.mem_range.mp hi
    have h₂ := mt Finset.mem_range.mpr ha
    rw [show d - (d - i) = i by omega, Nat.choose_eq_zero_of_lt (by omega : a < i)]
    simp
  · intro i _ hd
    have h₂ := mt Finset.mem_range.mpr hd
    rw [mul_right_comm, Polynomial.coeff_mul_natCast, mul_assoc,
      Polynomial.coeff_X_pow_mul', ite_eq_right (by omega : ¬i ≤ d), zero_mul]
  · intro i hi ha
    have h₁ := Finset.mem_range.mp hi
    have h₂ := Finset.mem_range.mp ha
    rw [show d - (d - i) = i by omega,
      show (d : ℤ) - 1 - (a + b : ℕ) = ((d - i : ℕ) : ℤ) - 1 - (a - i + b : ℕ) by omega,
      gb_reflect]
    conv_rhs =>
      rw [mul_right_comm, Polynomial.coeff_mul_natCast, mul_assoc, ← pow_add,
        Polynomial.coeff_X_pow_mul', ite_eq_left (by omega : i ≤ d), Polynomial.coeff_one_add_X_pow]
    have hsign : (-1 : ℚ) ^ d * ((-1 : ℚ) ^ (d - i) * (-1 : ℚ) ^ i) = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : i ≤ d), ← mul_pow]
      norm_num
    calc
      _ = ((-1 : ℚ) ^ d * ((-1 : ℚ) ^ (d - i) * (-1 : ℚ) ^ i)) *
          ((Nat.choose (a - i + b) (d - i) : ℚ) * (Nat.choose a i : ℚ)) := by ring
      _ = _ := by rw [hsign, one_mul]

theorem comb : (by
  classical
  let gBinom (a : ℤ) (k : ℕ) : ℚ :=
    (∏ i ∈ Finset.range k, ((a - (i : ℤ) : ℤ) : ℚ)) / (Nat.factorial k : ℚ)
  exact
    ((∀ n k : ℕ, 3 ≤ n → k ≤ n →
      gBinom (2 - ((n - k : ℕ) : ℤ)) k = (-1 : ℚ) ^ k * (Nat.choose (n - 3) k : ℚ)) ∧
      (∀ h r d : ℕ, (h = 1 ∨ h = 2) → 3 * h ≤ r →
        (-1 : ℚ) ^ d *
          (∑ k ∈ Finset.range (d + 1),
            gBinom ((d : ℤ) - (r : ℤ) - (h : ℤ)) k *
              ((-1 : ℚ) ^ (d - k) * (Nat.choose (r - 3 * h) (d - k) : ℚ))) =
          ((((1 + Polynomial.C 2 * Polynomial.X) ^ (r - 3 * h) *
            (1 + Polynomial.X) ^ (4 * h - 1) : Polynomial ℚ).coeff d)) ∧
        ((((1 + Polynomial.C 2 * Polynomial.X) ^ (r - 3 * h) *
          (1 + Polynomial.X) ^ (4 * h - 1) : Polynomial ℚ).coeff d)) ≤
          (2 : ℚ) ^ d * (Nat.choose (r + h - 1) d : ℚ)))) := by
  dsimp only
  constructor
  · intro n k hn hk
    rw [show 2 - ((n - k : ℕ) : ℤ) = (k : ℤ) - 1 - (n - 3 : ℕ) by omega]
    exact gb_reflect (n - 3) k
  · intro h r d hh hr
    have hsum : r - 3 * h + (4 * h - 1) = r + h - 1 := by omega
    constructor
    · rw [show (d : ℤ) - r - h = (d : ℤ) - 1 - (r - 3 * h + (4 * h - 1) : ℕ) by omega]
      exact coeff_eq (r - 3 * h) (4 * h - 1) d
    · rw [← hsum]
      exact coeff_bound (r - 3 * h) (4 * h - 1) d

end Ordered

namespace Ordered

open Polynomial Finset

private lemma nodes_dvd {K : Type} [Field K] (S : Finset K) (f : Polynomial K)
    (hf : ∀ x ∈ S, f.eval x = 0) : Lagrange.nodal S id ∣ f := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp [Lagrange.nodal]
  | @insert x T hx ih =>
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot f x from hf x (mem_insert_self _ _))
    rw [Lagrange.nodal_insert_eq_nodal hx]
    refine mul_dvd_mul_left _ (ih g ?_)
    intro y hy
    have hyx : y ≠ x := ne_of_mem_of_not_mem hy hx
    have hg := hf y (mem_insert_of_mem hy)
    rw [eval_mul, eval_sub, eval_X, eval_C] at hg
    exact (mul_eq_zero.mp hg).resolve_left (sub_ne_zero.mpr hyx)

theorem hermite : (∀ {K : Type} [Field K] (S : Finset K) (v : K → K),
      S.Nonempty →
      let H : Polynomial K := ∏ x ∈ S, (Polynomial.X - Polynomial.C x)
      (∃ hH : Polynomial K,
        hH.natDegree < 2 * S.card ∧
        (∀ x ∈ S, hH.eval x = 0 ∧ (Polynomial.derivative hH).eval x = v x) ∧
        (∀ a b w : Polynomial K, ∀ x ∈ S,
          (a * (w + hH) + b).eval x = (a * w + b).eval x ∧
          (Polynomial.derivative (a * (w + hH) + b)).eval x =
            (Polynomial.derivative (a * w + b)).eval x + a.eval x * v x)) ∧
      (∀ h1 h2 : Polynomial K,
        (∀ x ∈ S, h1.eval x = h2.eval x ∧ (Polynomial.derivative h1).eval x = (Polynomial.derivative h2).eval x) →
        H ^ 2 ∣ (h1 - h2))) := by
  classical
  intro K _ S v hS H
  have hz (x : K) (hx : x ∈ S) : H.eval x = 0 :=
    Lagrange.eval_nodal_at_node (v := id) hx
  have hd (x : K) (hx : x ∈ S) : (derivative H).eval x ≠ 0 := by
    change eval (id x) (derivative (Lagrange.nodal S id)) ≠ 0
    rw [Lagrange.eval_nodal_derivative_eval_node_eq hx]
    exact Lagrange.eval_nodal_not_at_node fun _ hy => (mem_erase.mp hy).1.symm
  constructor
  · let r : K → K := fun x => v x / (derivative H).eval x
    let P := Lagrange.interpolate S id r
    have hi : Set.InjOn (id : K → K) S := Function.injective_id.injOn
    have hP (x : K) (hx : x ∈ S) : P.eval x = r x :=
      Lagrange.eval_interpolate_at_node r hi hx
    have he (x : K) (hx : x ∈ S) :
        (H * P).eval x = 0 ∧ (derivative (H * P)).eval x = v x := by
      rw [eval_mul, hz x hx, zero_mul, derivative_mul, eval_add, eval_mul,
        eval_mul, hz x hx, zero_mul, add_zero, hP x hx]
      exact ⟨rfl, mul_div_cancel₀ _ (hd x hx)⟩
    refine ⟨H * P, ?_, he, ?_⟩
    · have hp : P.natDegree ≤ S.card - 1 :=
        natDegree_le_of_degree_le (Lagrange.degree_interpolate_le r hi)
      have hH : H.natDegree = S.card := Lagrange.natDegree_nodal (v := id) (s := S)
      have hs := hS.card_pos
      exact lt_of_le_of_lt natDegree_mul_le (by omega)
    · intro a b w x hx
      obtain ⟨h0, h1⟩ := he x hx
      simp only [map_add, derivative_mul (f := a), eval_add, eval_mul, h0, h1, add_zero]
      exact ⟨trivial, by ring⟩
  · intro f g h
    have hdiv : H ∣ f - g := nodes_dvd S (f - g) (fun x hx => by
      rw [eval_sub, (h x hx).1, sub_self])
    obtain ⟨q, hq⟩ := hdiv
    have hq' : H ∣ q := by
      apply nodes_dvd S
      intro x hx
      have hsub : (derivative (f - g)).eval x = 0 := by
        rw [map_sub, eval_sub, (h x hx).2, sub_self]
      rw [hq, derivative_mul, eval_add, eval_mul, eval_mul, hz x hx, zero_mul, add_zero] at hsub
      exact (mul_eq_zero.mp hsub).resolve_left (hd x hx)
    rw [hq, sq]
    exact mul_dvd_mul_left _ hq'

end Ordered

namespace Ordered
open Finset

theorem koszul : (∀ {α : Type} [DecidableEq α] (M : Finset α),
      M.Nonempty →
      let dK : (Finset α → ZMod 2) → (Finset α → ZMod 2) :=
        fun F S => ∑ x ∈ S, F (S.erase x)
      (∀ (F : Finset α → ZMod 2) (S : Finset α), dK (dK F) S = 0) ∧
      (∀ x0 ∈ M,
        let hK : (Finset α → ZMod 2) → (Finset α → ZMod 2) :=
          fun F S => if x0 ∈ S then 0 else F (insert x0 S)
        ∀ (F : Finset α → ZMod 2) (S : Finset α), S ⊆ M →
          dK (hK F) S + hK (dK F) S = F S) ∧
      (∀ F : Finset α → ZMod 2, (∀ S ⊆ M, dK F S = 0) →
        ∃ G : Finset α → ZMod 2, ∀ S ⊆ M, dK G S = F S)) := by
  intro α _ M hm d
  have dbl (x : ZMod 2) : x + x = 0 := by rw [← two_mul, show (2:ZMod 2) = 0 by decide, zero_mul]
  have ins (x : α) (S : Finset α) (hx : x ∉ S) (F : Finset α → ZMod 2) :
      d F (insert x S) = F S + d (fun T => F (insert x T)) S := by
    unfold d
    rw [sum_insert hx,erase_insert hx]
    congr 1
    apply sum_congr rfl
    intro y hy
    rw [erase_insert_of_ne (show x ≠ y by rintro rfl; contradiction)]
  let H (x : α) (F : Finset α → ZMod 2) (S : Finset α) :=
    if x ∈ S then (0:ZMod 2) else F (insert x S)
  have contract (x : α) (F : Finset α → ZMod 2) (S : Finset α) :
      d (H x F) S + H x (d F) S = F S := by
    by_cases hx : x ∈ S
    · simp only [H,hx,ite_true,add_zero]
      unfold d
      rw [sum_eq_single_of_mem x hx]
      · simp [insert_erase hx]
      · intro y _ hne
        exact ite_eq_left (mem_erase.mpr ⟨hne.symm,hx⟩)
    · have h₁ : d (H x F) S = d (fun T => F (insert x T)) S := by
        apply sum_congr rfl
        intro y _
        exact ite_eq_right (fun h => hx (mem_of_mem_erase h))
      rw [h₁,show H x (d F) S = d F (insert x S) from ite_eq_right hx,
        ins x S hx, add_left_comm,dbl,add_zero]
  refine ⟨?_,fun x _ F S _ => contract x F S,?_⟩
  · intro F S
    induction S using Finset.induction_on generalizing F with
    | empty => simp [d]
    | @insert x S hx ih =>
      rw [ins x S hx]
      have h₂ : d (fun T => d F (insert x T)) S =
          d F S + d (d (fun T => F (insert x T))) S := by
        change (∑ y ∈ S, d F (insert x (S.erase y))) =
          (∑ y ∈ S, F (S.erase y)) + ∑ y ∈ S, d (fun T => F (insert x T)) (S.erase y)
        rw [← sum_add_distrib]
        exact sum_congr rfl fun y _ => ins x _ (fun h => hx (mem_of_mem_erase h)) F
      rw [h₂,ih (fun T => F (insert x T)),add_zero,dbl]
  · intro F hf
    obtain ⟨x,hx⟩ := hm
    refine ⟨H x F,?_⟩
    intro S hs
    have h₀ : H x (d F) S = 0 := by simp [H,hf _ (insert_subset hx hs)]
    simpa only [h₀, add_zero] using contract x F S

end Ordered

namespace Ordered

open Finset

theorem growth : (by
  classical
  let kappa (l : ℕ) : ℕ := l / 2 - 5
  exact
    ((∀ l : ℕ, 1 ≤ l → kappa l ≤ kappa (l - 1) + 1) ∧
      (∀ (κ d : ℕ) (a c : ℕ → ℝ),
        κ ≤ d → (∀ i, 0 ≤ c i) →
        (∀ i ∈ Finset.Icc κ d, a i ≤ c i + ∑ j ∈ Finset.Ico κ i, a j) →
        (∀ i ∈ Finset.Icc κ d,
          a i ≤ c i + ∑ j ∈ Finset.Ico κ i, (2 : ℝ) ^ (i - j - 1) * c j) ∧
        (∀ q : ℝ, 4 < q →
          ∑ i ∈ Finset.Icc κ d, a i * q ^ (-(i : ℝ) / 2) ≤
            (1 + 1 / (Real.sqrt q - 2)) * ∑ i ∈ Finset.Icc κ d, c i * q ^ (-(i : ℝ) / 2))))) := by
  constructor
  · intro l hl
    dsimp
    omega
  intro κ d a c hkd hc ha
  let U (i : ℕ) := ∑ j ∈ Ico κ i, (2:ℝ)^(i-j-1) * c j
  have h₀ : U κ = 0 := by simp [U]
  have hpos (i : ℕ) : 0 ≤ U i :=
    sum_nonneg fun j _ => mul_nonneg (by positivity) (hc j)
  have step (i : ℕ) (hi : κ ≤ i) : U (i+1) = 2 * U i + c i := by
    unfold U
    rw [sum_Ico_succ_top hi, show i+1-i-1 = 0 by omega,pow_zero,one_mul,mul_sum]
    congr 1
    refine sum_congr rfl ?_
    intro j hj
    have hji := (mem_Ico.mp hj).2
    rw [show i+1-j-1 = (i-j-1)+1 by omega,pow_succ]
    ring
  have hsum (i : ℕ) (hi : κ ≤ i) (hid : i ≤ d) : ∑ j ∈ Ico κ i, a j ≤ U i := by
    induction i,hi using Nat.le_induction with
    | base => simp [h₀]
    | succ i hi ih =>
      rw [sum_Ico_succ_top hi,step i hi]
      linarith only [ih (by omega),ha i (mem_Icc.mpr ⟨hi,by omega⟩)]
  have hu (i : ℕ) (hi : i ∈ Icc κ d) : a i ≤ c i + U i :=
    (ha i hi).trans (add_le_add_right (hsum i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2) _)
  refine ⟨hu,?_⟩
  intro q hq
  have hq' : 0 < q := by linarith
  have hr : 2 < Real.sqrt q := by
    nlinarith [Real.sq_sqrt hq'.le,Real.sqrt_nonneg q]
  let w (i : ℕ) := q ^ (-(i:ℝ)/2)
  have hw (i : ℕ) : 0 ≤ w i := Real.rpow_nonneg hq'.le _
  have wstep (i : ℕ) : Real.sqrt q * w (i+1) = w i := by
    unfold w
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq']
    push_cast
    ring_nf
  have hbalance : (∑ i ∈ Icc κ d, c i * w i) =
      (Real.sqrt q - 2) * (∑ i ∈ Icc κ d, U i * w i) +
      Real.sqrt q * (U (d+1) * w (d+1) - U κ * w κ) := by
    rw [← sum_Icc_sub hkd (fun i => U i * w i),mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    rw [step i (mem_Icc.mp hi).1]
    linear_combination -(2 * U i + c i) * wstep i
  have hbound : ∑ i ∈ Icc κ d, U i * w i ≤
      (1 / (Real.sqrt q - 2)) * ∑ i ∈ Icc κ d, c i * w i := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (sub_pos.mpr hr)]
    rw [h₀,zero_mul,sub_zero] at hbalance
    have hb := mul_nonneg (Real.sqrt_nonneg q) (mul_nonneg (hpos (d+1)) (hw (d+1)))
    linarith only [hbalance,hb]
  calc
    _ ≤ ∑ i ∈ Icc κ d, (c i + U i) * w i :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hu i hi) (hw i)
    _ ≤ _ := by
      simp only [add_mul,sum_add_distrib,one_mul]
      exact add_le_add le_rfl hbound

end Ordered

theorem Conjectures.Goldbach.RoughCharOddOrderedRootsChernAndKoszulHermite : (by
  classical
  let gBinom (a : ℤ) (k : ℕ) : ℚ :=
    (∏ i ∈ Finset.range k, ((a - (i : ℤ) : ℤ) : ℚ)) / (Nat.factorial k : ℚ)
  let kappa (l : ℕ) : ℕ := l / 2 - 5
  exact
    ((∀ n k : ℕ, 3 ≤ n → k ≤ n →
      gBinom (2 - ((n - k : ℕ) : ℤ)) k = (-1 : ℚ) ^ k * (Nat.choose (n - 3) k : ℚ)) ∧
      (∀ h r d : ℕ, (h = 1 ∨ h = 2) → 3 * h ≤ r →
        (-1 : ℚ) ^ d *
          (∑ k ∈ Finset.range (d + 1),
            gBinom ((d : ℤ) - (r : ℤ) - (h : ℤ)) k *
              ((-1 : ℚ) ^ (d - k) * (Nat.choose (r - 3 * h) (d - k) : ℚ))) =
          ((((1 + Polynomial.C 2 * Polynomial.X) ^ (r - 3 * h) *
            (1 + Polynomial.X) ^ (4 * h - 1) : Polynomial ℚ).coeff d)) ∧
        ((((1 + Polynomial.C 2 * Polynomial.X) ^ (r - 3 * h) *
          (1 + Polynomial.X) ^ (4 * h - 1) : Polynomial ℚ).coeff d)) ≤
          (2 : ℚ) ^ d * (Nat.choose (r + h - 1) d : ℚ))) ∧
    (∀ {K : Type} [Field K] (S : Finset K) (v : K → K),
      S.Nonempty →
      let H : Polynomial K := ∏ x ∈ S, (Polynomial.X - Polynomial.C x)
      (∃ hH : Polynomial K,
        hH.natDegree < 2 * S.card ∧
        (∀ x ∈ S, hH.eval x = 0 ∧ (Polynomial.derivative hH).eval x = v x) ∧
        (∀ a b w : Polynomial K, ∀ x ∈ S,
          (a * (w + hH) + b).eval x = (a * w + b).eval x ∧
          (Polynomial.derivative (a * (w + hH) + b)).eval x =
            (Polynomial.derivative (a * w + b)).eval x + a.eval x * v x)) ∧
      (∀ h1 h2 : Polynomial K,
        (∀ x ∈ S, h1.eval x = h2.eval x ∧ (Polynomial.derivative h1).eval x = (Polynomial.derivative h2).eval x) →
        H ^ 2 ∣ (h1 - h2))) ∧
    (∀ {α : Type} [DecidableEq α] (M : Finset α),
      M.Nonempty →
      let dK : (Finset α → ZMod 2) → (Finset α → ZMod 2) :=
        fun F S => ∑ x ∈ S, F (S.erase x)
      (∀ (F : Finset α → ZMod 2) (S : Finset α), dK (dK F) S = 0) ∧
      (∀ x0 ∈ M,
        let hK : (Finset α → ZMod 2) → (Finset α → ZMod 2) :=
          fun F S => if x0 ∈ S then 0 else F (insert x0 S)
        ∀ (F : Finset α → ZMod 2) (S : Finset α), S ⊆ M →
          dK (hK F) S + hK (dK F) S = F S) ∧
      (∀ F : Finset α → ZMod 2, (∀ S ⊆ M, dK F S = 0) →
        ∃ G : Finset α → ZMod 2, ∀ S ⊆ M, dK G S = F S)) ∧
    ((∀ l : ℕ, 1 ≤ l → kappa l ≤ kappa (l - 1) + 1) ∧
      (∀ (κ d : ℕ) (a c : ℕ → ℝ),
        κ ≤ d → (∀ i, 0 ≤ c i) →
        (∀ i ∈ Finset.Icc κ d, a i ≤ c i + ∑ j ∈ Finset.Ico κ i, a j) →
        (∀ i ∈ Finset.Icc κ d,
          a i ≤ c i + ∑ j ∈ Finset.Ico κ i, (2 : ℝ) ^ (i - j - 1) * c j) ∧
        (∀ q : ℝ, 4 < q →
          ∑ i ∈ Finset.Icc κ d, a i * q ^ (-(i : ℝ) / 2) ≤
            (1 + 1 / (Real.sqrt q - 2)) * ∑ i ∈ Finset.Icc κ d, c i * q ^ (-(i : ℝ) / 2))))) := by
  exact ⟨Ordered.comb, Ordered.hermite, Ordered.koszul, Ordered.growth⟩
