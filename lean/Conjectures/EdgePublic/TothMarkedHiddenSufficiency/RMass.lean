import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RCount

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

variable {σ : Perm (X d l)} {T : Fin k → X d l} {S : Fin p → X d l} {x : X d l}

def lost (σ : Perm (X d l)) (T : Fin k → X d l) (S : Fin p → X d l) : ℝ :=
  (1 / (V d l : ℝ)) * ∑ x, Sign (Reached σ T x ∧ ¬ Reached σ S x)

lemma lost_nonneg (σ : Perm (X d l)) (T : Fin k → X d l) (S : Fin p → X d l) :
    0 ≤ lost σ T S := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sign_nn _)

lemma lost_pass {ι : Fin p ↪ Fin k} {i : Fin k} (hi : T i ∈ cycleFinset σ x)
    (h : ¬ Reached σ (T ∘ ι) x) : Pass σ (T ∘ ι) (T i) (T i) := by
  obtain ⟨hp,_,he,_⟩ := len_spec d l σ (T i)
  refine ⟨_,hp,he,?_⟩
  rintro t _ _ ⟨j,hj⟩
  apply h
  refine ⟨j,?_⟩
  rw [← SegmentSwapRanks.cycleFinset_eq_of_mem hi,mem_cycleFinset_iff_exists_iterate]
  exact ⟨t,hj.symm⟩

lemma lost_bound (hp : 1 ≤ p) (σ : Perm (X d l)) (hT : Function.Injective T)
    (ι : Fin p ↪ Fin k) (x : X d l) :
    unifK k (fun π => Sign (Reached (σ * liftPerm T hT π) T x ∧
      ¬ Reached (σ * liftPerm T hT π) (T ∘ ι) x)) ≤ 1 / p := by
  by_cases h : Reached σ T x
  · obtain ⟨i,hi⟩ := (mem_reached hT).mp h
    refine le_trans ?_ (pass_bound hp σ hT ι i (T i))
    refine unifK_mono fun π => sign_mono fun hx => lost_pass ?_ hx.2
    obtain ⟨a,ha⟩ := arc_trace ((lift_arc_iff π).mpr hi)
    exact (mem_cycleFinset_iff_exists_iterate _ _ _).mpr ⟨a,ha.1⟩
  simp only [lift_reached hT,h,false_and,sign_no (show ¬False by simp),unifK_const]
  positivity

lemma mean_lost (hp : 1 ≤ p) (σ : Perm (X d l)) (hT : Function.Injective T)
    (ι : Fin p ↪ Fin k) :
    unifK k (fun π => lost (σ * liftPerm T hT π) T (T ∘ ι)) ≤ 1 / p := by
  unfold lost
  rw [unifK_smul,unifK_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun x _ =>
    lost_bound hp σ hT ι x) (by positivity)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card (X d l) = V d l by simp [X,V,ZMod.card]]
  have hV := volP d l
  exact le_of_eq (by field_simp)

lemma mass_lost (σ : Perm (X d l)) (hT : Function.Injective T)
    (ι : Fin p ↪ Fin k) (π : Perm (Fin k)) :
    cutMass (σ * liftPerm T hT π) (T ∘ ι) (hT.comp ι.injective) =
      cutMass σ T hT - lost (σ * liftPerm T hT π) T (T ∘ ι) := by
  rw [mass_count,mass_count,lost,← mul_sub,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← lift_reached hT π]
  let α := σ * liftPerm T hT π
  by_cases h : Reached α (T ∘ ι) x
  · rw [sign_yes h,sign_yes h.full,sign_no (fun g => g.2 h),sub_zero]
  dsimp only [α] at h
  simp only [h,not_false_eq_true,and_true,sub_self]
  exact sign_no (by simp)

lemma mass_abs_le (σ : Perm (X d l)) (hT : Function.Injective T)
    (ι : Fin p ↪ Fin k) (π : Perm (Fin k)) (η : ℝ) :
    |cutMass (σ * liftPerm T hT π) (T ∘ ι) (hT.comp ι.injective) - η| ≤
      |cutMass σ T hT - η| + lost (σ * liftPerm T hT π) T (T ∘ ι) := by
  rw [mass_lost,sub_right_comm]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (lost_nonneg _ _ _)])

lemma miss_len {S : Fin p → X d l} (h : ¬ Reached σ S x) :
    (len d l σ x:ℝ) / V d l ≤ maxUncut σ S := by
  unfold maxUncut
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (le_sup (f:=len d l σ) (mem_filter.mpr
    ⟨mem_univ _,fun i hi => h ⟨i,hi⟩⟩))

lemma miss_coarse (σ : Perm (X d l)) (hT : Function.Injective T) (π : Perm (Fin k))
    (h : ¬ Reached (σ * liftPerm T hT π) T x) :
    (len d l (σ * liftPerm T hT π) x:ℝ) / V d l ≤ maxUncut σ T := by
  have hm : ¬ Reached σ T x := by rwa [lift_reached hT π] at h
  have e : cycleFinset (σ * liftPerm T hT π) x = cycleFinset σ x := by
    ext y
    rw [mem_cycleFinset_iff_exists_iterate,mem_cycleFinset_iff_exists_iterate]
    apply exists_congr
    intro n
    have q : d0 (σ * liftPerm T hT π) x n = d0 σ x n := by
      refine lifted_until hT π ?_
      rintro u _ ⟨j,hj⟩
      exact hm ⟨j,(mem_cycleFinset_iff_exists_iterate _ _ _).mpr ⟨u,hj.symm⟩⟩
    change d0 _ x n = y ↔ d0 σ x n = y
    rw [q]
  rw [← card_cycleFinset_eq_len,e,card_cycleFinset_eq_len]
  exact miss_len hm

lemma uncut_lost (σ : Perm (X d l)) (hT : Function.Injective T)
    (ι : Fin p ↪ Fin k) (π : Perm (Fin k)) :
    maxUncut (σ * liftPerm T hT π) (T ∘ ι) ≤
      maxUncut σ T + lost (σ * liftPerm T hT π) T (T ∘ ι) := by
  let α := σ * liftPerm T hT π
  let S := T ∘ ι
  let U := univ.filter (fun x => ∀ j, S j ∉ cycleFinset α x)
  have hu : 0 ≤ maxUncut σ T := by unfold maxUncut; positivity
  have hl := lost_nonneg α T S
  change ((U.sup (len d l α):ℕ):ℝ) / V d l ≤ _
  by_cases hU : U.Nonempty
  · obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup U hU (len d l α)
    rw [he]
    by_cases ht : Reached α T x
    · apply le_add_of_nonneg_of_le hu
      rw [← card_cycleFinset_eq_len,div_eq_inv_mul,lost,one_div,← sum_sign_card]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => sign_mono fun hy => ?_) (by positivity)
      have hn : ¬Reached α S x := fun ⟨i,hi⟩ => (mem_filter.mp hx).2 i hi
      change Reached α T y ∧ ¬Reached α S y
      simpa only [Reached,SegmentSwapRanks.cycleFinset_eq_of_mem hy] using
        (show Reached α T x ∧ ¬Reached α S x from ⟨ht,hn⟩)
    exact le_add_of_le_of_nonneg (miss_coarse σ hT π ht) hl
  rw [not_nonempty_iff_eq_empty.mp hU,sup_empty]
  simp only [bot_eq_zero',Nat.cast_zero,zero_div]; exact add_nonneg hu hl

end
end Mask847
