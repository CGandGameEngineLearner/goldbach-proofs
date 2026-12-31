import Conjectures.TriangleLogSaving.Gh08.Pack
import Conjectures.TriangleLogSaving.Gh08.Ints

open Finset Filter
open scoped Classical
noncomputable section
namespace AreaH

private def region (n : ℕ) (hi : Bool) := (marks n).filter fun a =>
  if hi then n^2 < a.1^5 else a.1^5 ≤ n^2

private theorem countBoth (x : ℕ) (hi : Bool) :
    (∑ n ∈ (Ico x (2*x)).filter Even, ((region n hi).card : ℝ)) =
      (actual x hi false).card + ((actual x hi true).card : ℝ) := by
  simp only [actual, card_sigma, Nat.cast_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  rw [← Nat.cast_add]
  congr 1
  simpa only [region, filter_filter, groupP, Bool.false_eq_true, ite_false, ite_true] using
    (card_filter_add_card_filter_not (s := region n hi) (fun a => a.2.Prime)).symm

private theorem countLast (x : ℕ) :
    (∑ n ∈ (Ico x (2*x)).filter Even,
      (((region n false).filter (fun a => ¬a.2.Prime)).card : ℝ)) =
      ((actual x false true).card : ℝ) := by
  simp only [actual, card_sigma, Nat.cast_sum, region, filter_filter, groupP,
    Bool.false_eq_true, ite_false, ite_true]

private def valInt (hi : Bool) :=
  ∫ a in (leftE hi)..(rightE hi), Real.log (3-4*a)/(a*(1-a))

private theorem lastInt (hi : Bool) :
    (∫ a in (leftE hi)..(rightE hi), (1/a)*curve true a) = valInt hi := by
  unfold valInt
  apply intervalIntegral.integral_congr
  intro a _
  simp only [curve, ite_true, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem mergeErr {a b c d k ε : ℝ} (h : |k*a-c| ≤ ε/2)
    (g : |k*b-d| ≤ ε/2) : |k*(a+b)-(c+d)| ≤ ε := by
  rw [show k*(a+b)-(c+d) = k*a-c+(k*b-d) by ring]
  exact (abs_add_le _ _).trans (by linarith)

theorem conclude (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ∀ hi j : Bool, ∀ η : ℝ,
    |η| ≤ margin x → |model x (leftE hi) (rightE hi) η j -
    (∫ a in (leftE hi)..(rightE hi), (1/a)*curve j a)| ≤ ε) :
(open scoped Classical in
let counts := fun n : ℕ =>
 let A := ((Finset.Icc 2 n) ×ˢ (Finset.Icc 2 n)).filter fun a =>
  let p := a.1
  let u := a.2
  p.Prime ∧ n < p^3 ∧ p ≤ u ∧ n ≤ 4*(p*u) ∧ 2*(p*u) < n ∧
  (n-p*u).Prime ∧ n < u.minFac^4
 let E := A.filter fun a => a.1^5 ≤ n^2
 let U := A.filter fun a => n^2 < a.1^5
 let D := E.filter fun a => ¬ a.2.Prime
 ((E.card:ℝ),(U.card:ℝ),(D.card:ℝ))
let f := fun a : ℝ => Real.log (3-4*a)/(a*(1-a))
let b := ∫ a in (1/3:ℝ)..(2/5:ℝ), f a
let g := ∫ a in (2/5:ℝ)..(1/2:ℝ), f a
∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → 1024 ≤ x →
let S := (Finset.Ico x (2*x)).filter Even
let k := 8*(Real.log x)^2/(3*(x:ℝ)^2)
|k*(∑ n ∈ S, (counts n).1) - (Real.log (4/3)+b)| ≤ ε ∧
|k*(∑ n ∈ S, (counts n).2.1) - (Real.log (3/2)+g)| ≤ ε ∧
|k*(∑ n ∈ S, (counts n).2.2) - b| ≤ ε) := by
  intro counts f b g ε he
  obtain ⟨x₀,h₀⟩ := eventually_atTop.1 ((hm (ε/2) (by positivity)).and pack)
  refine ⟨x₀, ?_⟩
  intro x hx _ S k
  obtain ⟨h, hp⟩ := h₀ x hx
  have hmar : 0 ≤ margin x := by
    unfold margin
    exact div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_cast; omega))
  have hk : 0 ≤ rate x := by unfold rate; positivity
  have err (hi j : Bool) : |rate x * (actual x hi j).card -
      (∫ a in (leftE hi)..(rightE hi), (1/a)*curve j a)| ≤ ε/2 := by
    have hlo := (abs_le.mp (h hi j (margin x) (abs_of_nonneg hmar).le)).1
    have hhi := (abs_le.mp (h hi j (-margin x) (by rw [abs_neg, abs_of_nonneg hmar]))).2
    obtain ⟨lo,up⟩ := hp hi j
    exact abs_le.mpr ⟨hlo.trans (sub_le_sub (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lo) hk) le_rfl),
      (sub_le_sub (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr up) hk) le_rfl).trans hhi⟩
  have both (hi : Bool) :
      |rate x * (∑ n ∈ S, ((region n hi).card : ℝ)) -
      ((if hi then Real.log (3/2) else Real.log (4/3)) + valInt hi)| ≤ ε := by
    unfold S
    rw [countBoth, ← outerInt, ← lastInt]
    exact mergeErr (err hi false) (err hi true)
  refine ⟨both false, both true, ?_⟩
  change |rate x * (∑ n ∈ S, (((region n false).filter
    (fun a => ¬a.2.Prime)).card : ℝ)) - valInt false| ≤ ε
  unfold S
  rw [countLast, ← lastInt]
  exact (err false true).trans (by linarith)

end AreaH
