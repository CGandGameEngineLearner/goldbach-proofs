import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RAlign
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RBase

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783 CyclicFourierFejer

variable {d l r m k p : ℕ}

variable {σ : Perm (X d l)} {T : Fin k → X d l} {hT : Function.Injective T}

lemma sum_sign_card {α : Type} [Fintype α] (A : Finset α) :
    ∑ x, Sign (x ∈ A) = (A.card : ℝ) := by
  have he (x : α) : Sign (x ∈ A) = (if x ∈ A then 1 else 0 : ℝ) := by
    by_cases hx : x ∈ A
    · rw [sign_yes hx,ite_eq_left hx]
    rw [sign_no hx,ite_eq_right hx]
  simp_rw [he]
  rw [← sum_filter, show (univ.filter (fun x => x ∈ A)) = A by ext; simp,
      sum_const,nsmul_eq_mul,mul_one]

lemma uniq_count {α : Type} [Fintype α] (F : α → Prop)
    (h : ∀ i j, F i → F j → i = j) :
    Sign (∃ i, F i) = ∑ i, Sign (F i) := by
  by_cases he : ∃ i, F i
  · rw [sign_yes he]
    obtain ⟨i,hi⟩ := he
    rw [sum_eq_single i,sign_yes hi]
    · exact fun j _ hj => sign_no fun hh => hj (h j i hh hi)
    · simp
  rw [sign_no he]
  push Not at he
  simp [sign_no (he _)]

lemma mass_count (σ : Perm (X d l)) (hT : Function.Injective T) :
    cutMass σ T hT = (1 / (V d l:ℝ)) * ∑ x, Sign (Reached σ T x) := by
  have he (x : X d l) :
      Sign (Reached σ T x) = ∑ j, Sign (x ∈ inArc σ T hT j) := by
    rw [mem_reached hT]
    exact uniq_count _ fun i j hi hj => (arc_trace hi).choose_spec.index (arc_trace hj).choose_spec hT
  simp_rw [he]
  rw [sum_comm]
  simp_rw [sum_sign_card,card_inArc]
  unfold cutMass segWeight
  rw [← sum_div,one_div,div_eq_inv_mul]

lemma align_count (σ : Perm (X d l)) (hT : Function.Injective T) :
    (∑ j, segWeight σ T hT j ^ 2) =
    (1 / (V d l:ℝ)^2) * ∑ x, ∑ y, Sign (Aligned σ T hT x y) := by
  have he (x y : X d l) :
      Sign (Aligned σ T hT x y) = ∑ j, Sign (x ∈ inArc σ T hT j) * Sign (y ∈ inArc σ T hT j) := by
    unfold Aligned
    rw [uniq_count _ (fun i j hi hj =>
      (arc_trace hi.1).choose_spec.index (arc_trace hj.1).choose_spec hT)]
    refine sum_congr rfl fun j _ => ?_
    unfold Sign
    split_ifs <;> simp_all
  simp_rw [he]
  conv_rhs =>
    arg 2
    arg 2
    ext x
    rw [sum_comm]
  simp_rw [← mul_sum,sum_sign_card,card_inArc]
  rw [sum_comm]
  simp_rw [← sum_mul,sum_sign_card,card_inArc,← sq]
  unfold segWeight
  simp_rw [div_pow]
  rw [← sum_div,one_div,div_eq_inv_mul]

lemma mean_align (hp : 1 ≤ p) (σ : Perm (X d l)) (hT : Function.Injective T)
    (ι : Fin p ↪ Fin k) :
    unifK k (fun π => ∑ j,
      (segWeight (σ * liftPerm T hT π) (T ∘ ι) (hT.comp ι.injective) j)^2) ≤
      (∑ j, segWeight σ T hT j ^ 2) + 2 / p := by
  simp_rw [align_count, unifK_smul, unifK_sum]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ =>
      aligned_bound hp σ hT ι x y) (by positivity : (0:ℝ) ≤ 1 / (V d l:ℝ)^2)).trans ?_
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  have hV : (0:ℝ) < (V d l:ℝ) := volP d l
  have hc : Fintype.card (X d l) = V d l := by simp [X,V,ZMod.card]
  rw [hc,mul_add]
  apply le_of_eq
  congr 1
  field_simp

lemma mean_norm {J : Perm (Fin k) → ℝ} :
    unifK k J ^ 2 ≤ unifK k (fun π => J π ^ 2) := by
  have he := unifK_mono (k:=k) (fun π =>
    show 2 * unifK k J * J π ≤ J π ^ 2 + (unifK k J)^2 by nlinarith [sq_nonneg (J π-unifK k J)])
  rw [unifK_smul,unifK_add,unifK_const] at he
  linarith

lemma mean_size (hp : 1 ≤ p) (σ : Perm (X d l)) (hT : Function.Injective T)
    (ι : Fin p ↪ Fin k) :
    unifK k (fun π =>
      size (σ * liftPerm T hT π) (T ∘ ι) (hT.comp ι.injective)) ≤
      size σ T hT + Real.sqrt (2 / p) := by
  unfold size
  apply le_of_sq_le_sq _ (by positivity)
  refine mean_norm.trans ?_
  simp_rw [Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
  exact (mean_align hp σ hT ι).trans (by
    rw [add_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _)

end
end Mask847
