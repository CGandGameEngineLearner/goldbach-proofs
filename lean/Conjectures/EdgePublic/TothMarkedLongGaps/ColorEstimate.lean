import Conjectures.EdgePublic.TothMarkedLongGaps.ColorPoint
import Conjectures.EdgePublic.TothMarkedLongGaps.ColorMod
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open SymRankBasics SegmentSwapRanks Finset MeasureTheory
open scoped Classical
noncomputable section
variable {m : ℕ}

lemma prob_abs {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
    {h : W → ℝ} {C : ℝ} (hb : ∀ r, |h r| ≤ C) :
    |∫ r, h r ∂κ| ≤ C := by
  have ht : ∀ᵐ r ∂κ, ‖h r‖ ≤ C := ae_of_all _ fun r => (Real.norm_eq_abs _).trans_le (hb r)
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const ht

lemma int_ideal {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
    {q : W → Fin (m+1) → ℝ} (hq : Measurable q)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {P : Θ → ℕ → ℝ} (hP : Measurable P) (η : ℝ)
    {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
    (hf : Continuous (Function.uncurry f)) (hb : ∀ x y, |f x y| ≤ 1) :
    Integrable (fun r => ∫ θ, f (fun i => η * q r i.castSucc)
      (fun j => η * q r (Fin.last m) * P θ j) ∂ν) κ := by
  have h1 (i) : Measurable (fun p : W × Θ => η*q p.1 i) :=
    measurable_const.mul ((measurable_pi_apply i).comp (hq.comp measurable_fst))
  have h2 (i) : Measurable (fun p : W × Θ => P p.2 i) :=
    (measurable_pi_apply i).comp (hP.comp measurable_snd)
  have h3 : Measurable (fun p : W × Θ => f (fun i => η*q p.1 i.castSucc)
      (fun j => η*q p.1 (Fin.last m) * P p.2 j)) :=
    hf.measurable.comp ((measurable_pi_iff.mpr fun i : Fin m => h1 i.castSucc).prodMk
      (measurable_pi_iff.mpr fun j => (h1 (Fin.last m)).mul (h2 j)))
  refine Integrable.of_bound (h3.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable
    1 (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]
  exact prob_abs fun θ => hb _ _

set_option maxHeartbeats 600000 in
theorem colorEstimate {ι : Type} [Fintype ι]
    {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
    {q : W → Fin (m+1) → ℝ} (hq : Measurable q)
    (hs : ∀ w, (∀ i, 0 ≤ q w i) ∧ ∑ i, q w i = 1)
    (hM : ∀ k : Fin (m+1) → ℕ, (∫ w, ∏ i, (q w i)^(k i) ∂κ) =
      (m.factorial:ℝ)*(∏ i, ((k i).factorial:ℝ))/((m+∑ i, k i).factorial:ℝ))
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → ℕ → ℝ} (hU : Measurable U) (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    {η : ℝ} (hη : 0 ≤ η) (ht : η ≤ 1)
    {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
    (hf : Continuous (Function.uncurry f)) (hb : ∀ x y, |f x y| ≤ 1)
    {ε L : ℝ} (_hε : 0 ≤ ε) (hL : 0 ≤ L) (hm : ModTest f ε L)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1)
    {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (x : ∀ c : ι → Fin (m+1), BOrd c → Equiv.Perm (Fin (N c)) → Fin m → ℝ)
    (y : ∀ c : ι → Fin (m+1), BOrd c → Equiv.Perm (Fin (N c)) → ℕ → ℝ)
    (hx : ∀ c o ρ i, x c o ρ i ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ c o ρ j, y c o ρ j ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ c o ρ i, |x c o ρ i - bucket w c i.castSucc| ≤ B)
    (hr : ∀ c o ρ j, |y c o ρ j - bucket w c (Fin.last m) * ranksK (N c) ρ j| ≤
      R + dev (N c) ρ (fun a => w (tailEq c a).val)) :
    |(1 / ((m+Fintype.card ι).factorial:ℝ)) *
       (∑ c : ι → Fin (m+1), ∑ o : BOrd c, ∑ ρ : Equiv.Perm (Fin (N c)), f (x c o ρ) (y c o ρ))
      - (∫ r, ∫ θ, f (fun i => η*q r i.castSucc)
          (fun j => η*q r (Fin.last m)*P θ j) ∂ν ∂κ) / (m.factorial:ℝ)|
    ≤ 2*ε + L * (B + R + |(∑ i, w i) - η| + ((m:ℝ)+10)*Real.sqrt (∑ i, w i ^ 2)) := by
  let Z := fun c o ρ => f (x c o ρ) (y c o ρ)
  have hi : Integrable (fun r => ∑ c, pw (q r) c * orderAvg Z c) κ :=
    integrable_finsetSum _ fun c _ => (int_pw hq hs c).mul_const _
  have hm1 : (1:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [colorReweight hq hs hM Z, ← sub_div, ← integral_sub hi (int_ideal hq hP η hf hb),
    abs_div, abs_of_nonneg (by positivity : 0 ≤ (m.factorial:ℝ))]
  refine (div_le_self (abs_nonneg _) hm1).trans ?_
  exact prob_abs fun r => pointCompare (hs r).1 (hs r).2 hU hP hu hlaw hp hη ht
    hf hb hL hm w hw hw1 hB hR x y hx hy hg hr

end
end Mark783
