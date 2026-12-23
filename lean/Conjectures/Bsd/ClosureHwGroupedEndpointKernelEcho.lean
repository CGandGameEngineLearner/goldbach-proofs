import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Basic
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionShiftedMangoldtMean

noncomputable section

open Finset

namespace G325Endpoint

theorem schur_bound {ι : Type*} [Fintype ι] (m : ι → ℝ) (K : ι → ι → ℝ) (C : ℝ)
    (h₀ : ∀ i j, 0 ≤ K i j)
    (hr : ∀ i, (∑ j, K i j) ≤ C) (hc : ∀ j, (∑ i, K i j) ≤ C) :
    (∑ i, ∑ j, m i * m j * K i j) ≤ C * ∑ i, (m i)^2 := by
  have hb (i j : ι) : m i * m j * K i j ≤ (m i^2*K i j + m j^2*K i j)/2 := by
    have h : m i * m j ≤ (m i^2+m j^2)/2 := by nlinarith [sq_nonneg (m i-m j)]
    convert mul_le_mul_of_nonneg_right h (h₀ i j) using 1
    ring
  let D : ℝ := ∑ i, (m i)^2
  have hrl : (∑ i, ∑ j, m i^2 * K i j) ≤ C * D := by
    calc
      _ = ∑ i, m i^2 * ∑ j, K i j := by simp only [mul_sum]
      _ ≤ ∑ i, C * m i^2 := sum_le_sum (fun i _ => by
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _))
      _ = _ := by simp only [D, mul_sum]
  have hcl : (∑ i, ∑ j, m j^2 * K i j) ≤ C * D := by
    rw [sum_comm]
    calc
      _ = ∑ j, m j^2 * ∑ i, K i j := by simp only [mul_sum]
      _ ≤ ∑ j, C * m j^2 := sum_le_sum (fun j _ => by
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left (hc j) (sq_nonneg _))
      _ = _ := by simp only [D, mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, (m i^2*K i j + m j^2*K i j)/2 :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => hb i j))
    _ = ((∑ i, ∑ j, m i^2 * K i j) + (∑ i, ∑ j, m j^2 * K i j))/2 := by
      simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
    _ ≤ _ := by change _ ≤ C * D; linarith

theorem rank_two_spectral {ι : Type*} [Fintype ι] (a p q : ι → ℝ) (β z : ℝ)
    (hβ : 0 ≤ β) (hsmall : 2*β ≤ 1) (hz : -1 ≤ z) :
    0 ≤ ∑ i, ∑ j, a i * a j * ((1+2*β*z) * (p i*p j+q i*q j)) := by
  have hcoef : 0 ≤ 1+2*β*z := by nlinarith [mul_nonneg hβ (show 0 ≤ z+1 by linarith)]
  have hterm (i j : ι) :
      a i*a j*((1+2*β*z)*(p i*p j+q i*q j)) =
        (1+2*β*z) * ((a i*p i)*(a j*p j)+(a i*q i)*(a j*q j)) := by ring
  simp only [hterm, ← mul_sum, sum_add_distrib, ← sum_mul, ← pow_two]
  exact mul_nonneg hcoef (add_nonneg (sq_nonneg _) (sq_nonneg _))

end G325Endpoint

open Finset

namespace G325Endpoint

theorem group_sum {ι κ F : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [AddCommMonoid F]
    (b : ι → κ) (f : ι → ι → F) :
    ∑ i, ∑ j, f i j = ∑ k : κ, ∑ l : κ,
      ∑ i ∈ univ.filter (fun i => b i = k), ∑ j ∈ univ.filter (fun j => b j = l), f i j := by
  have h (g : ι → F) : ∑ k : κ, ∑ i ∈ univ.filter (fun i => b i = k), g i = ∑ i, g i :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) g
  rw [← h (fun i => ∑ j, f i j)]
  apply sum_congr rfl
  intro k _
  have hh (i : ι) : ∑ j, f i j =
      ∑ l : κ, ∑ j ∈ univ.filter (fun j => b j = l), f i j := (h (f i)).symm
  simp_rw [hh]
  rw [sum_comm]

theorem group_kernel_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (b : ι → κ) (a : ι → ℝ) (K : ι → ι → ℝ) (J : κ → κ → ℝ) (C : ℝ)
    (hK : ∀ i j, |K i j| ≤ J (b i) (b j))
    (hJ : ∀ k l, 0 ≤ J k l)
    (hr : ∀ k, (∑ l, J k l) ≤ C) (hc : ∀ l, (∑ k, J k l) ≤ C) :
    |∑ i, ∑ j, a i*a j*K i j| ≤ C * ∑ k : κ,
      (∑ i ∈ univ.filter (fun i => b i = k), |a i|)^2 := by
  let m : κ → ℝ := fun k => ∑ i ∈ univ.filter (fun i => b i = k), |a i|
  calc
    _ ≤ ∑ i, ∑ j, |a i*a j*K i j| := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |a i| * |a j| * J (b i) (b j) := sum_le_sum fun i _ =>
      sum_le_sum fun j _ => by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hK i j) (by positivity)
    _ = ∑ k : κ, ∑ l : κ, m k*m l*J k l := by
      rw [group_sum b]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro l _
      dsimp [m]
      simp only [sum_mul, mul_sum]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      rw [(mem_filter.mp hi).2, (mem_filter.mp hj).2]
    _ ≤ _ := schur_bound m J C hJ hr hc

end G325Endpoint

open Finset

namespace G325Endpoint

private theorem half_geometric {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℝ)
    (h₀ : ∀ i ∈ s, 0 ≤ d i) (hinj : Set.InjOn (fun i => ⌊d i⌋₊) (↑s : Set ι)) :
    (∑ i ∈ s, Real.exp (-d i / 2)) ≤ 1 / (1-Real.exp (-(1:ℝ)/2)) := by
  let r := Real.exp (-(1:ℝ)/2)
  have hr : 0 ≤ r := Real.exp_nonneg _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  let A := s.image (fun i => ⌊d i⌋₊)
  let N := A.sup id + 1
  have hA : A ⊆ range N := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  calc
    _ ≤ ∑ i ∈ s, r^(⌊d i⌋₊) := sum_le_sum (fun i hi => by
      dsimp [r]
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith [Nat.floor_le (h₀ i hi)]))
    _ = ∑ j ∈ A, r^j := (sum_image hinj).symm
    _ ≤ ∑ j ∈ range N, r^j := sum_le_sum_of_subset_of_nonneg hA
      (fun _ _ _ => pow_nonneg hr _)
    _ ≤ _ := by
      apply (le_div_iff₀ (sub_pos.mpr hr₁)).2
      rw [geom_sum_mul_neg]
      linarith [pow_nonneg hr N]

theorem separated_exponential_row {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (h : ∀ i j, i ≠ j → 1 ≤ |x i - x j|) (a : ℝ) :
    (∑ i, Real.exp (-|x i-a|/2)) ≤ 2 / (1-Real.exp (-(1:ℝ)/2)) := by
  classical
  have hhalf (s : Finset ι) (d : ι → ℝ)
      (h₀ : ∀ i ∈ s, 0 ≤ d i)
      (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |d i-d j|) :
      (∑ i ∈ s, Real.exp (-d i/2)) ≤ 1 / (1-Real.exp (-(1:ℝ)/2)) := by
    apply half_geometric s d h₀
    intro i hi j hj heq
    by_contra hne
    have hi' := Nat.floor_le (h₀ i hi)
    have hj' := Nat.floor_le (h₀ j hj)
    have hi'' := Nat.lt_floor_add_one (d i)
    have hj'' := Nat.lt_floor_add_one (d j)
    change ⌊d i⌋₊ = ⌊d j⌋₊ at heq
    rw [heq] at hi' hi''
    have hz : |d i-d j| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    exact (not_le.mpr hz) (hsep i hi j hj hne)
  let s : Finset ι := Finset.univ.filter (fun i => a ≤ x i)
  let t : Finset ι := Finset.univ.filter (fun i => ¬ a ≤ x i)
  have hs₀ (i : ι) (hi : i ∈ s) : 0 ≤ x i-a := sub_nonneg.mpr (mem_filter.mp hi).2
  have ht₀ (i : ι) (hi : i ∈ t) : 0 ≤ a-x i :=
    sub_nonneg.mpr (lt_of_not_ge (mem_filter.mp hi).2).le
  have hs := hhalf s (fun i => x i-a) hs₀ (fun i _ j _ hne => by
    simpa only [show x i-a-(x j-a)=x i-x j by ring] using h i j hne)
  have ht := hhalf t (fun i => a-x i) ht₀ (fun i _ j _ hne => by
    simpa only [show a-x i-(a-x j)=x j-x i by ring] using h j i (Ne.symm hne))
  have hs' : ∑ i ∈ s, Real.exp (-|x i-a|/2) = ∑ i ∈ s, Real.exp (-(x i-a)/2) :=
    sum_congr rfl (fun i hi => by rw [abs_of_nonneg (hs₀ i hi)])
  have ht' : ∑ i ∈ t, Real.exp (-|x i-a|/2) = ∑ i ∈ t, Real.exp (-(a-x i)/2) :=
    sum_congr rfl (fun i hi => by
      rw [abs_of_nonpos (by linarith [ht₀ i hi]), neg_sub])
  rw [← sum_filter_add_sum_filter_not univ (fun i => a ≤ x i), hs', ht']
  exact (add_le_add hs ht).trans_eq (by ring)

end G325Endpoint

open Finset

namespace G325Endpoint

noncomputable def decayConstant : ℝ :=
  Real.exp 1 * (2/(1-Real.exp (-(1:ℝ)/2)))

theorem group_exponential_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (b : ι → κ) (x : κ → ℝ) (t a : ι → ℝ) (rate δ : ℝ)
    (hrate : 1/2 ≤ rate) (hsep : ∀ k l, k ≠ l → 1 ≤ |x k-x l|)
    (ht : ∀ i, |t i-x (b i)| ≤ 1/10) :
    |∑ i, ∑ j, a i*a j*Real.exp (-rate * |t i-t j+δ|)| ≤ decayConstant *
      ∑ k : κ, (∑ i ∈ univ.filter (fun i => b i=k), |a i|)^2 := by
  let K := fun i j : ι => Real.exp (-rate*|t i-t j+δ|)
  let J := fun k l : κ => Real.exp 1 * Real.exp (-|x k-x l+δ|/2)
  have hK (i j : ι) : |K i j| ≤ J (b i) (b j) := by
    have htri : |x (b i)-x (b j)+δ| ≤ |t i-t j+δ| + 1/5 := by
      calc
        _ = |(t i-t j+δ) + ((x (b i)-t i)+(t j-x (b j)))| := by congr 1; ring
        _ ≤ |t i-t j+δ| + (|x (b i)-t i| + |t j-x (b j)|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        _ ≤ _ := by rw [abs_sub_comm (x (b i))]; linarith [ht i, ht j]
    dsimp [K,J]
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.2
    calc
      -rate*|t i-t j+δ| ≤ -(1/2)*|t i-t j+δ| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ _ := by linarith
  have hrow (k : κ) : (∑ l, J k l) ≤ decayConstant := by
    dsimp [J, decayConstant]
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    have h := separated_exponential_row x hsep (x k+δ)
    convert h using 2
    rw [abs_sub_comm]
    congr 2
    ring
  have hcol (l : κ) : (∑ k, J k l) ≤ decayConstant := by
    dsimp [J, decayConstant]
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    have h := separated_exponential_row x hsep (x l-δ)
    convert h using 2
    congr 2
    ring
  exact group_kernel_bound b a K J decayConstant hK
    (fun _ _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hrow hcol

end G325Endpoint

open Finset

namespace G325Endpoint

theorem affine_two_fibers_zero {ι : Type*} (s t : Finset ι) (a f : ι → ℝ)
    (h₁ : ∑ i ∈ s, a i = 0) (h₂ : ∑ j ∈ t, a j = 0) (c d : ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, a i*a j*(c*(f i-f j+d))) = 0 := by
  have h (i j : ι) : a i*a j*(c*(f i-f j+d)) =
      (a i*(c*(f i+d)))*a j - (a i*(c*(a j*f j))) := by ring
  simp only [h, sum_sub_distrib, ← mul_sum, h₂, mul_zero, zero_sub]
  rw [sum_neg_distrib, ← sum_mul, h₁, zero_mul, neg_zero]

theorem linear_group_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (b : ι → κ) (x : κ → ℝ) (a t : ι → ℝ)
    (hsep : ∀ k l, k ≠ l → 1 ≤ |x k-x l|)
    (ht : ∀ i, x (b i) ≤ t i ∧ t i ≤ x (b i)+1/10)
    (hbal : ∀ k, ∑ i ∈ univ.filter (fun i => b i=k), a i = 0) :
    |∑ i, ∑ j, a i*a j*(|t i-t j|)| ≤ (1/10 : ℝ) *
      ∑ k : κ, (∑ i ∈ univ.filter (fun i => b i=k), |a i|)^2 := by
  classical
  let s := fun k : κ => univ.filter (fun i => b i=k)
  have hpair (k l : κ) (hk : k ≠ l) :
      (∑ i ∈ s k, ∑ j ∈ s l, a i*a j*|t i-t j|) = 0 := by
    rcases le_total (x k) (x l) with hkl | hlk
    · have hgap := hsep k l hk
      rw [abs_of_nonpos (sub_nonpos.mpr hkl)] at hgap
      have hneg (i : ι) (hi : i ∈ s k) (j : ι) (hj : j ∈ s l) : t i-t j ≤ 0 := by
        have hi' := (ht i).2
        have hj' := (ht j).1
        rw [(mem_filter.mp hi).2] at hi'
        rw [(mem_filter.mp hj).2] at hj'
        linarith
      calc
        _ = ∑ i ∈ s k, ∑ j ∈ s l, a i*a j*((-1)*(t i-t j+0)) := by
          exact sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => by
            rw [abs_of_nonpos (hneg i hi j hj)]; ring))
        _ = _ := affine_two_fibers_zero _ _ a t (hbal k) (hbal l) (-1) 0
    · have hgap := hsep k l hk
      rw [abs_of_nonneg (sub_nonneg.mpr hlk)] at hgap
      have hpos (i : ι) (hi : i ∈ s k) (j : ι) (hj : j ∈ s l) : 0 ≤ t i-t j := by
        have hi' := (ht i).1
        have hj' := (ht j).2
        rw [(mem_filter.mp hi).2] at hi'
        rw [(mem_filter.mp hj).2] at hj'
        linarith
      calc
        _ = ∑ i ∈ s k, ∑ j ∈ s l, a i*a j*(1*(t i-t j+0)) := by
          exact sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => by
            rw [abs_of_nonneg (hpos i hi j hj), add_zero, one_mul]))
        _ = _ := affine_two_fibers_zero _ _ a t (hbal k) (hbal l) 1 0
  rw [group_sum b]
  have hdiag (k : κ) :
      (∑ l : κ, ∑ i ∈ s k, ∑ j ∈ s l, a i*a j*|t i-t j|) =
        ∑ i ∈ s k, ∑ j ∈ s k, a i*a j*|t i-t j| :=
    sum_eq_single k (fun l _ hn => hpair k l (Ne.symm hn)) (by simp)
  have htotal :
      (∑ k : κ, ∑ l : κ, ∑ i ∈ s k, ∑ j ∈ s l, a i*a j*|t i-t j|) =
        ∑ k : κ, ∑ i ∈ s k, ∑ j ∈ s k, a i*a j*|t i-t j| :=
    sum_congr rfl (fun k _ => hdiag k)
  change |∑ k : κ, ∑ l : κ, ∑ i ∈ s k, ∑ j ∈ s l, a i*a j*(|t i-t j|)| ≤ _
  rw [htotal]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  refine ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)).trans ?_
  calc
    (∑ i ∈ s k, ∑ j ∈ s k, |a i*a j*(|t i-t j|)|) ≤
        ∑ i ∈ s k, ∑ j ∈ s k, |a i| * |a j| * (1/10 : ℝ) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have hi' := ht i
      have hj' := ht j
      rw [(mem_filter.mp hi).2] at hi'
      rw [(mem_filter.mp hj).2] at hj'
      rw [abs_mul, abs_mul, abs_abs]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    _ = _ := by simp only [← mul_sum, ← sum_mul, pow_two, s]; ring

end G325Endpoint

open Finset

namespace G325Endpoint

theorem cosine_echo_psd {ι : Type*} [Fintype ι] (a t : ι → ℝ) (γ β g : ℝ)
    (hβ : 0 ≤ β) (hsmall : 2*β ≤ 1) :
    0 ≤ ∑ i, ∑ j, a i*a j*(Real.cos (γ*(t i-t j)) +
      β * (Real.cos (γ*(t i-t j-g)) + Real.cos (γ*(t i-t j+g)))) := by
  have hcos (i j : ι) :
      Real.cos (γ*(t i-t j)) +
          β * (Real.cos (γ*(t i-t j-g)) + Real.cos (γ*(t i-t j+g))) =
        (1+2*β*Real.cos (γ*g)) *
          (Real.cos (γ*t i)*Real.cos (γ*t j) + Real.sin (γ*t i)*Real.sin (γ*t j)) := by
    have hd : γ*(t i-t j) = γ*t i-γ*t j := by ring
    rw [show γ*(t i-t j-g)=γ*(t i-t j)-γ*g by ring,
      show γ*(t i-t j+g)=γ*(t i-t j)+γ*g by ring,
      Real.cos_add, Real.cos_sub (γ*(t i-t j)), hd,
      Real.cos_sub (γ*t i) (γ*t j)]
    ring
  simp_rw [hcos]
  exact rank_two_spectral a (fun i => Real.cos (γ*t i)) (fun i => Real.sin (γ*t i))
    β (Real.cos (γ*g)) hβ hsmall (Real.neg_one_le_cos _)

end G325Endpoint

open Finset

namespace G326Endpoint

variable {ι : Type*} [Fintype ι]

def quad (a : ι → ℝ) (K : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * a j * K i j

def score (a t : ι → ℝ) (β g : ℝ) (F : ℝ → ℝ) : ℝ :=
  quad a (fun i j => F (t i-t j) + β*(F (t i-t j-g) + F (t i-t j+g)))

theorem score_def (a t : ι → ℝ) (β g : ℝ) (F : ℝ → ℝ) :
    score a t β g F =
      ∑ i, ∑ j, a i*a j*(F (t i-t j) + β*(F (t i-t j-g)+F (t i-t j+g))) := by
  rfl

theorem score_shift (a t : ι → ℝ) (β g : ℝ) (F : ℝ → ℝ) :
    score a t β g F =
      quad a (fun i j => F (t i-t j)) +
        β*(quad a (fun i j => F (t i-t j-g)) + quad a (fun i j => F (t i-t j+g))) := by
  simp only [score, quad, mul_add, sum_add_distrib, mul_left_comm (a _ * a _) β, mul_sum]

theorem score_add (a t : ι → ℝ) (β g : ℝ) (F G : ℝ → ℝ) :
    score a t β g (fun d => F d + G d) = score a t β g F + score a t β g G := by
  simp only [score_shift, quad, mul_add, sum_add_distrib]
  ring

theorem score_mul (a t : ι → ℝ) (β g c : ℝ) (F : ℝ → ℝ) :
    score a t β g (fun d => c*F d) = c*score a t β g F := by
  simp only [score_shift, quad, mul_left_comm (a _ * a _) c, ← mul_sum]
  ring

theorem score_sub (a t : ι → ℝ) (β g : ℝ) (F G : ℝ → ℝ) :
    score a t β g (fun d => F d - G d) = score a t β g F - score a t β g G := by
  simp only [score_shift, quad, mul_sub, sum_sub_distrib]
  ring

theorem score_const (a t : ι → ℝ) (β g c : ℝ) (ha : ∑ i, a i = 0) :
    score a t β g (fun _ => c) = 0 := by
  simp only [score, quad, ← sum_mul, ← mul_sum, ha, mul_zero, zero_mul, sum_const_zero]

theorem score_hasSum {η : Type*} (a t : ι → ℝ) (β g : ℝ) (F : η → ℝ → ℝ) (G : ℝ → ℝ)
    (h : ∀ u, HasSum (fun n => F n u) (G u)) :
    HasSum (fun n => score a t β g (F n)) (score a t β g G) := by
  simp only [score, quad]
  refine hasSum_sum (fun i _ => hasSum_sum (fun j _ => ?_))
  exact ((h (t i-t j)).add (((h _).add (h _)).mul_left β)).mul_left (a i*a j)

theorem balanced_total {κ : Type*} [Fintype κ] [DecidableEq κ] (b : ι → κ) (a : ι → ℝ)
    (hbal : ∀ k, ∑ i ∈ univ.filter (fun i => b i=k), a i = 0) :
    ∑ i, a i = 0 := by
  have hh : (∑ k : κ, ∑ i ∈ univ.filter (fun i => b i = k), a i) = ∑ i, a i :=
    sum_fiberwise_of_maps_to (fun i _ => mem_univ (b i)) a
  rw [← hh]
  simp only [hbal, sum_const_zero]

end G326Endpoint

open Finset

namespace G326Endpoint

open G325Endpoint

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem exp_echo_bound (b : ι → κ) (x : κ → ℝ) (a t : ι → ℝ) (β g r : ℝ)
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hr : 1/2 ≤ r)
    (hsep : ∀ k l, k ≠ l → 1 ≤ |x k-x l|)
    (ht : ∀ i, |t i-x (b i)| ≤ 1/10) :
    score a t β g (fun d => Real.exp (-r*|d|)) ≤ 3*decayConstant*
      ∑ k : κ, (∑ i ∈ univ.filter (fun i => b i=k), |a i|)^2 := by
  let M : ℝ := ∑ k : κ, (∑ i ∈ univ.filter (fun i => b i=k), |a i|)^2
  have bound (δ : ℝ) :
      quad a (fun i j => Real.exp (-r*|t i-t j+δ|)) ≤ decayConstant*M :=
    (le_abs_self _).trans (group_exponential_bound b x t a r δ hr hsep ht)
  have h₀ := bound 0
  simp only [add_zero] at h₀
  have h₁ := bound (-g)
  simp only [← sub_eq_add_neg] at h₁
  have h₂ := bound g
  have hn : 0 ≤ decayConstant*M :=
    (abs_nonneg _).trans (group_exponential_bound b x t a r g hr hsep ht)
  rw [score_shift]
  have hsum := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hβ
  have hscale := mul_le_mul_of_nonneg_right hβ₁ (show 0 ≤ decayConstant*M + decayConstant*M by positivity)
  linarith

theorem linear_echo_bound (b : ι → κ) (x : κ → ℝ) (a t : ι → ℝ) (β g U : ℝ)
    (hx : ∀ k, 0 ≤ x k ∧ x k ≤ U) (hg : U+100 < g)
    (hsep : ∀ k l, k ≠ l → 1 ≤ |x k-x l|)
    (ht : ∀ i, x (b i) ≤ t i ∧ t i ≤ x (b i)+1/10)
    (hbal : ∀ k, ∑ i ∈ univ.filter (fun i => b i=k), a i = 0) :
    |score a t β g (fun d => |d|)| ≤ (1/10 : ℝ)*
      ∑ k : κ, (∑ i ∈ univ.filter (fun i => b i=k), |a i|)^2 := by
  have hdist (i j : ι) : |t i-t j-g| + |t i-t j+g| = 2*g := by
    have hi := ht i
    have hj := ht j
    have hxi := hx (b i)
    have hxj := hx (b j)
    rw [abs_of_neg (by linarith : t i-t j-g < 0),
      abs_of_pos (by linarith : 0 < t i-t j+g)]
    ring
  have htotal := balanced_total b a hbal
  have hconst : quad a (fun _ _ => β*(2*g)) = 0 := by
    simp only [quad, ← sum_mul, ← mul_sum, htotal, mul_zero, zero_mul, sum_const_zero]
  simp only [quad] at hconst
  simp only [score_def, hdist, mul_add, sum_add_distrib, hconst, add_zero]
  exact linear_group_bound b x a t hsep ht hbal

theorem all_endpoint_bounds (c : ℝ) (γ r : ℕ → ℝ)
    (hγ : Summable (fun n => (γ n ^ 2)⁻¹)) (hr : Summable (fun n => (r n ^ 2)⁻¹))
    (hrate : ∀ n, 1/2 ≤ r n) :
    ∃ C > 0, ∀ (n m : ℕ) (x : Fin m → ℝ) (b : Fin n → Fin m)
      (t a : Fin n → ℝ) (U g : ℝ), 0 ≤ U →
      (∀ j, 0 ≤ x j ∧ x j ≤ U) →
      (∀ j k, j ≠ k → 100 < |x j-x k|) →
      (∀ i, x (b i) ≤ t i ∧ t i ≤ x (b i)+1/10) →
      (∀ j, ∑ i ∈ univ.filter (fun i => b i=j), a i = 0) →
      U+100 < g →
      -score a t (Real.exp (-g/2)) g (fun d =>
        c*|d| + 4*(1-Real.exp (-(1/2)*|d|)) +
          (∑' j, (γ j ^ 2)⁻¹ * (Real.cos (γ j*d)-1)) +
          (∑' j, (r j ^ 2)⁻¹ * (1-Real.exp (-r j*|d|)))) ≤ C *
      ∑ j : Fin m, (∑ i ∈ univ.filter (fun i => b i=j), |a i|)^2 := by
  have hk : 0 < decayConstant := by
    unfold decayConstant
    have he : Real.exp (-(1 : ℝ)/2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    positivity
  have hrs : 0 ≤ ∑' j, (r j ^ 2)⁻¹ := tsum_nonneg (fun _ => by positivity)
  refine ⟨|c|/10 + 12*decayConstant + (3*decayConstant) * (∑' j, (r j ^ 2)⁻¹) + 1,
    by positivity, ?_⟩
  intro n m x b t a U g hU hx hsep ht hbal hg
  let β := Real.exp (-g/2)
  let M : ℝ := ∑ j : Fin m, (∑ i ∈ univ.filter (fun i => b i=j), |a i|)^2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hβ : 0 ≤ β := Real.exp_nonneg _
  have hβs : 2*β ≤ 1 := by
    have he : 2 ≤ Real.exp (g/2) := by linarith [Real.add_one_le_exp (g/2)]
    rw [show β = (Real.exp (g/2))⁻¹ by dsimp [β]; rw [← Real.exp_neg]; congr 1; ring,
      ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).2 he
  have hβ₁ : β ≤ 1 := by linarith
  have hs (j k : Fin m) (h : j ≠ k) : 1 ≤ |x j-x k| := by linarith [hsep j k h]
  have ha (i : Fin n) : |t i-x (b i)| ≤ 1/10 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (ht i).1)]
    linarith [(ht i).2]
  have hconst (v : ℝ) : score a t β g (fun _ => v) = 0 :=
    score_const a t β g v (balanced_total b a hbal)
  have hl : -(score a t β g (fun d => c*|d|)) ≤ |c|/10*M := by
    rw [score_mul]
    calc
      _ ≤ |c * score a t β g (fun d => |d|)| := neg_le_abs _
      _ = |c| * |score a t β g (fun d => |d|)| := abs_mul _ _
      _ ≤ |c| * ((1/10)*M) :=
        mul_le_mul_of_nonneg_left (linear_echo_bound b x a t β g U hx hg hs ht hbal) (abs_nonneg _)
      _ = _ := by ring
  have hexp (q : ℝ) (hq : 1/2 ≤ q) :
      -score a t β g (fun d => 1-Real.exp (-q*|d|)) ≤ 3*decayConstant*M := by
    rw [score_sub, hconst, zero_sub, neg_neg]
    exact exp_echo_bound b x a t β g q hβ hβ₁ hq hs ha
  let F : ℕ → ℝ → ℝ := fun j d => (γ j ^ 2)⁻¹ * (Real.cos (γ j*d)-1)
  let T : ℕ → ℝ → ℝ := fun j d => (r j ^ 2)⁻¹ * (1-Real.exp (-r j*|d|))
  have hF (d : ℝ) : Summable (fun j => F j d) := by
    apply (hγ.mul_left 2).of_norm_bounded
    intro j
    dsimp [F]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (γ j ^ 2)⁻¹), mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_le]
    constructor <;> linarith [Real.neg_one_le_cos (γ j*d), Real.cos_le_one (γ j*d)]
  have hT (d : ℝ) : Summable (fun j => T j d) := by
    apply hr.of_norm_bounded
    intro j
    have hle : Real.exp (-r j*|d|) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [hrate j]) (abs_nonneg _))
    dsimp [T]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r j ^ 2)⁻¹)]
    nth_rw 2 [← mul_one ((r j ^ 2)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [Real.exp_pos (-r j*|d|)]
  have hS := score_hasSum a t β g F (fun d => ∑' j, F j d) (fun d => (hF d).hasSum)
  have hTS := score_hasSum a t β g T (fun d => ∑' j, T j d) (fun d => (hT d).hasSum)
  have hSpos : 0 ≤ score a t β g (fun d => ∑' j, F j d) := by
    rw [← hS.tsum_eq]
    apply tsum_nonneg
    intro j
    dsimp [F]
    rw [score_mul, score_sub, hconst, sub_zero, score_def]
    exact mul_nonneg (by positivity) (cosine_echo_psd a t (γ j) β g hβ hβs)
  have hTbound : -score a t β g (fun d => ∑' j, T j d) ≤
      (3*decayConstant*M)*(∑' j, (r j ^ 2)⁻¹) := by
    rw [← hTS.neg.tsum_eq, ← tsum_mul_left]
    apply (hTS.neg.summable).tsum_le_tsum _ (hr.mul_left _)
    intro j
    dsimp [T]
    rw [score_mul, ← mul_neg, mul_comm (3*decayConstant*M)]
    exact mul_le_mul_of_nonneg_left (hexp _ (hrate j)) (by positivity)
  have hE : -score a t β g (fun d => 4*(1-Real.exp (-(1/2)*|d|))) ≤
      12*decayConstant*M := by
    rw [score_mul, ← mul_neg]
    linarith [hexp (1/2) le_rfl]
  change -score a t β g (fun d => _ + _ + _ + _) ≤ _ * M
  rw [score_add, score_add, score_add]
  linarith

end G326Endpoint

namespace G326Endpoint

open Complex

theorem real_pole (pole : ℂ → ℝ → ℂ)
    (hp : ∀ z u, 0 ≤ u → pole z u = (Complex.exp (z * (u : ℂ))-1) / z^2)
    (q u : ℝ) (hu : 0 ≤ u) :
    (pole (q : ℂ) u).re = (q^2)⁻¹ * (Real.exp (q*u)-1) := by
  rw [hp _ _ hu, ← ofReal_mul, ← ofReal_exp, ← ofReal_one, ← ofReal_sub,
    ← ofReal_pow, ← ofReal_div, ofReal_re, div_eq_mul_inv, mul_comm]

theorem imaginary_pole (pole : ℂ → ℝ → ℂ)
    (hp : ∀ z u, 0 ≤ u → pole z u = (Complex.exp (z * (u : ℂ))-1) / z^2)
    (q d : ℝ) :
    (pole ((q : ℂ)*I) |d|).re = -((q^2)⁻¹ * (Real.cos (q*d)-1)) := by
  have hsq : ((q : ℂ)*I)^2 = ((-(q^2) : ℝ) : ℂ) := by
    rw [mul_pow, I_sq, ofReal_neg, ofReal_pow]
    ring
  have hmul : (q : ℂ)*I*(|d| : ℝ) = ((q*|d| : ℝ) : ℂ)*I := by
    push_cast
    ring
  have hcos : Real.cos (q*|d|) = Real.cos (q*d) := by
    rcases le_total 0 d with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  have hexp : (Complex.exp (((q*|d| : ℝ) : ℂ)*I)).re = Real.cos (q*d) := by
    rw [Complex.exp_re, mul_I_re, mul_I_im, ofReal_re, ofReal_im, neg_zero,
      Real.exp_zero, one_mul, hcos]
  rw [hp _ _ (abs_nonneg d), hsq, hmul, div_eq_mul_inv, ← ofReal_inv, mul_comm,
    re_ofReal_mul, sub_re, one_re, hexp, inv_neg, neg_mul]

theorem pole_expansion (pole : ℂ → ℝ → ℂ)
    (hp : ∀ z u, 0 ≤ u → pole z u = (Complex.exp (z * (u : ℂ))-1) / z^2)
    (S : ℝ → ℂ) (c : ℂ) (γ r : ℕ → ℝ)
    (hFormula : ∀ u, S u =
      pole ((1/2 : ℝ) : ℂ) |u| + c*(|u| : ℝ) -
        (∑' j, pole ((γ j : ℂ)*I) |u|) - ∑' j, pole ((-r j : ℝ) : ℂ) |u|)
    (hγ : ∀ u, Summable (fun j => pole ((γ j : ℂ)*I) |u|))
    (hr : ∀ u, Summable (fun j => pole ((-r j : ℝ) : ℂ) |u|))
    (d : ℝ) :
    (S d).re - 4 * (Real.exp (|d|/2) + Real.exp (-(|d|/2)) - 2) =
      c.re*|d| + 4*(1-Real.exp (-(1/2)*|d|)) +
        (∑' j, (γ j ^ 2)⁻¹ * (Real.cos (γ j*d)-1)) +
        (∑' j, (r j ^ 2)⁻¹ * (1-Real.exp (-r j*|d|))) := by
  have ht (j : ℕ) :
      (pole ((-r j : ℝ) : ℂ) |d|).re = -((r j ^ 2)⁻¹ * (1-Real.exp (-r j*|d|))) := by
    rw [real_pole pole hp _ _ (abs_nonneg _), neg_sq]
    ring
  rw [hFormula, sub_re, sub_re, add_re, Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    re_tsum (hγ d), re_tsum (hr d), real_pole pole hp _ _ (abs_nonneg _)]
  simp_rw [imaginary_pole pole hp, ht, tsum_neg]
  norm_num
  rw [show (|d|/2) = (1/2)*|d| by ring, show -( (1/2 : ℝ)*|d|) = -(1/2)*|d| by ring]
  ring

end G326Endpoint

open Finset

namespace G326Endpoint

theorem bound_from_poles (pole : ℂ → ℝ → ℂ)
    (hp : ∀ z u, 0 ≤ u → pole z u = (Complex.exp (z*(u : ℂ))-1) / z^2)
    (HS : ∀ (v : ℕ → ℂ), (∀ j, (v j).re ≤ 0) →
      Summable (fun j => (‖v j‖^2)⁻¹) → ∀ u, Summable (fun j => pole (v j) u))
    (S : ℝ → ℂ) (c : ℂ) (p q : ℕ → ℂ) (r : ℕ → ℝ)
    (hp_re : ∀ j, (p j).re = 0) (hq_r : ∀ j, q j = ((-r j : ℝ) : ℂ))
    (hS₁ : Summable (fun j => (‖p j‖^2)⁻¹)) (hS₂ : Summable (fun j => (‖q j‖^2)⁻¹))
    (hrate : ∀ j, 1/2 ≤ r j)
    (hForm : ∀ d, S d = pole ((1/2 : ℝ) : ℂ) |d| + c*(|d| : ℝ) -
      (∑' j, pole (p j) |d|) - ∑' j, pole (q j) |d|) :
    ∃ C > 0, ∀ (n m : ℕ) (x : Fin m → ℝ) (b : Fin n → Fin m)
      (t a : Fin n → ℝ) (U g : ℝ), 0 ≤ U →
      (∀ j, 0 ≤ x j ∧ x j ≤ U) →
      (∀ j k, j ≠ k → 100 < |x j-x k|) →
      (∀ i, x (b i) ≤ t i ∧ t i ≤ x (b i)+1/10) →
      (∀ j, ∑ i, (if b i=j then a i else 0) = 0) →
      U+100 < g →
      (let G : ℝ → ℝ := fun d => (S d).re -
        4*(Real.exp (|d|/2) + Real.exp (-(|d|/2))-2);
       let w : ℝ := Real.exp (-g/2);
       let total : ℝ := ∑ i, ∑ j, a i*a j*(G (t i-t j) +
         w*(G (t i-t j-g)+G (t i-t j+g)));
       -total ≤ C * ∑ j : Fin m, (∑ i, if b i=j then |a i| else 0)^2) := by
  let γ : ℕ → ℝ := fun j => (p j).im
  have hγ_eq (j : ℕ) : p j = (γ j : ℂ)*Complex.I := by
    apply Complex.ext
    · simp [hp_re j, Complex.mul_I_re, γ]
    · simp [Complex.mul_I_im, γ]
  have hγ_sq (j : ℕ) : ‖p j‖^2 = γ j ^ 2 := by
    rw [hγ_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hr_sq (j : ℕ) : ‖q j‖^2 = r j ^ 2 := by
    rw [hq_r, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq]
  have hγ : Summable (fun j => (γ j^2)⁻¹) := by simpa only [hγ_sq] using hS₁
  have hr : Summable (fun j => (r j^2)⁻¹) := by simpa only [hr_sq] using hS₂
  have hγp (d : ℝ) : Summable (fun j => pole ((γ j : ℂ)*Complex.I) |d|) := by
    simpa only [hγ_eq] using HS p (fun j => (hp_re j).le) hS₁ |d|
  have hrp (d : ℝ) : Summable (fun j => pole ((-r j : ℝ) : ℂ) |d|) := by
    have hq (j : ℕ) : (q j).re ≤ 0 := by rw [hq_r, Complex.ofReal_re]; linarith [hrate j]
    simpa only [hq_r] using HS q hq hS₂ |d|
  have hfun := pole_expansion pole hp S c γ r
    (fun d => by simpa only [hγ_eq, hq_r] using hForm d) hγp hrp
  obtain ⟨C, hC, h⟩ := all_endpoint_bounds c.re γ r hγ hr hrate
  refine ⟨C, hC, ?_⟩
  intro n m x b t a U g hU hx hsep ht hbal hg
  have hbal' (j : Fin m) : (∑ i ∈ univ.filter (fun i => b i=j), a i) = 0 := by
    rw [sum_filter]
    exact hbal j
  have bound := h n m x b t a U g hU hx hsep ht hbal' hg
  rw [score_def] at bound
  simp only [sum_filter] at bound
  simpa only [← hfun] using bound

end G326Endpoint

-- The explicit formula used below is the verified community contribution
-- PrimeDistributionShiftedMangoldtMean, ported from lixiang90's AnalyticNumberTheory.
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.DirichletSeries
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.RiemannZeta

theorem Conjectures.Bsd.ClosureHwGroupedEndpointKernelEcho : (∀ (hζ : riemannZeta (1 / 2 : ℂ) ≠ 0)
  (hRH : ∀ ρ : ℂ, ρ ∈ AnalyticNumberTheory.RiemannZeta.CriticalStripZeros →
    ρ.re = 1 / 2),
  ∃ C : ℝ, 0 < C ∧
    ∀ (n m : ℕ) (x : Fin m → ℝ) (b : Fin n → Fin m)
      (t a : Fin n → ℝ) (U g : ℝ),
      0 ≤ U →
      (∀ j, 0 ≤ x j ∧ x j ≤ U) →
      (∀ j k, j ≠ k → 100 < |x j - x k|) →
      (∀ i, x (b i) ≤ t i ∧ t i ≤ x (b i) + 1 / 10) →
      (∀ j, Finset.sum Finset.univ (fun i : Fin n => if b i = j then a i else 0) = 0) →
      U + 100 < g →
      (let G : ℝ → ℝ := fun u =>
        ((AnalyticNumberTheory.DirichletSeries.logWeightedSum
          (AnalyticNumberTheory.DirichletSeries.powMul (-(1 / 2 : ℂ))
            (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)))
          (Real.exp |u|)).re
          - 4 * (Real.exp (|u| / 2) + Real.exp (-(|u| / 2)) - 2));
       let w : ℝ := Real.exp (-g / 2);
       let total : ℝ := Finset.sum Finset.univ (fun i : Fin n =>
         Finset.sum Finset.univ (fun j : Fin n =>
           a i * a j * (G (t i - t j) +
             w * (G (t i - t j - g) + G (t i - t j + g)))));
       -total ≤ C * Finset.sum Finset.univ (fun j : Fin m =>
         (Finset.sum Finset.univ (fun i : Fin n => if b i = j then |a i| else 0)) ^ 2))) := by
  intro hζ hRH
  obtain ⟨Z, _⟩ := exists_centered_logDeriv_riemannZeta
  let c : ℂ := -deriv riemannZeta (1/2 : ℂ) / riemannZeta (1/2 : ℂ)
  let S : ℝ → ℂ := fun u =>
    logWeightedSum
      (powMul (-(1/2 : ℂ)) (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)))
      (Real.exp |u|)
  let p : ℕ → ℂ := fun j => Z.zero j-(1/2 : ℂ)
  let q : ℕ → ℂ := fun j => trivialZetaZero j-(1/2 : ℂ)
  let r : ℕ → ℝ := fun j => 2*((j : ℝ)+1)+1/2
  have half_cast : ((1/2 : ℝ) : ℂ) = (1/2 : ℂ) := by push_cast; rfl
  have hp_re (j : ℕ) : (p j).re = 0 := by
    rw [show p j = Z.zero j-(1/2 : ℂ) by rfl, Complex.sub_re, ← half_cast,
      Complex.ofReal_re, hRH _ (Z.mem_strip j), sub_self]
  have hq_r (j : ℕ) : q j = ((-r j : ℝ) : ℂ) := by
    dsimp [q, r, trivialZetaZero]
    push_cast
    ring
  have hrate (j : ℕ) : 1/2 ≤ r j := by
    dsimp [r]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hhalf : (1/2 : ℂ) ≠ 1 := by
    rw [← half_cast, ← Complex.ofReal_one]
    exact_mod_cast (by norm_num : (1/2 : ℝ) ≠ 1)
  have hFormula (d : ℝ) :
      S d = integratedPole ((1/2 : ℝ) : ℂ) |d| + c*(|d| : ℝ) -
        (∑' j, integratedPole (p j) |d|) - ∑' j, integratedPole (q j) |d| := by
    have he := logWeightedSum_shifted_vonMangoldt Z hhalf hζ (Real.one_le_exp (abs_nonneg d))
    rw [Real.log_exp, integratedPartialFractions] at he
    simpa only [S, c, p, q, half_cast, show (1 : ℂ) - 1/2 = 1/2 by ring] using he
  exact G326Endpoint.bound_from_poles integratedPole
    (fun z u hu => by rw [integratedPole, max_eq_left hu])
    (fun _ hv hS u => summable_integratedPole hv hS u)
    S c p q r hp_re hq_r (Z.summable_inv_sq_sub (1/2 : ℂ))
    (summable_trivialZetaZero_inv_sq_sub (1/2 : ℂ)) hrate hFormula
