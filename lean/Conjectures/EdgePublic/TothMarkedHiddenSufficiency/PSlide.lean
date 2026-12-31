import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PDist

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




open Equiv (swap)
variable {root : Fin r → X d l}

lemma p_step_route (σ : Perm (X d l)) (x y z : X d l) (he : σ y = z) :
    route {z} (σ * swap x y) (σ * swap x z) := by
  intro a ha
  rw [notMem_singleton] at ha
  have hout : ∀ u, u ≠ y → σ u ∉ ({z} : Finset (X d l)) :=
    fun u hu => notMem_singleton.mpr (fun h => hu (σ.injective (h.trans he.symm)))
  by_cases hz : z = y
  · rw [hz] at ha he hout ⊢
    by_cases hax : a = x
    · subst a
      refine ⟨σ x,hout x ha,?_,?_⟩
      all_goals exact (leg_one (by simp [he])).cat (mem_singleton_self y) (leg_one (by simp))
    · exact ⟨σ a, hout a ha, leg_one (by simp [Equiv.swap_apply_def,hax,ha]),
        leg_one (by simp [Equiv.swap_apply_def,hax,ha])⟩
  by_cases hx : x = z
  · subst x
    by_cases hay : a = y
    · subst a
      refine ⟨σ z,hout z hz,leg_one (by simp),?_⟩
      exact (leg_one (by simp [he])).cat (mem_singleton_self z) (leg_one (by simp))
    · exact ⟨σ a,hout a hay,leg_one (by simp [Equiv.swap_apply_def,ha,hay]),
        leg_one (by simp)⟩
  by_cases hax : a = x
  · subst a
    refine ⟨σ z,hout z hz,?_,leg_one (by simp)⟩
    exact (leg_one (by simp [he])).cat (mem_singleton_self z)
      (leg_one (by simp [Equiv.swap_apply_def,hz,Ne.symm hx]))
  by_cases hay : a = y
  · subst a
    refine ⟨σ x,hout x (Ne.symm hax),leg_one (by simp),?_⟩
    exact (leg_one (by simp [Equiv.swap_apply_def,hax,Ne.symm hz,he])).cat
      (mem_singleton_self z) (leg_one (by simp))
  exact ⟨σ a,hout a hay,leg_one (by simp [Equiv.swap_apply_def,hax,hay]),
    leg_one (by simp [Equiv.swap_apply_def,hax,ha])⟩

lemma slide (σ : Perm (X d l)) (x y : X d l) (n : ℕ)
    (h : ∀ i j, 0 < j → j ≤ n → d0 σ y j ≠ root i) :
    PClose root (σ * swap x y) (σ * swap x (d0 σ y n)) ((n:ℝ) / V d l) := by
  induction n with
  | zero => simpa [d0] using PClose.ident root (σ * swap x y)
  | succ n ih =>
    have ht := via_route (p_step_route σ x (d0 σ y n) (d0 σ y (n+1))
      (by rw [d0_add]; rfl)) (root := root)
      (fun i => notMem_singleton.mpr (h i _ (Nat.succ_pos n) le_rfl).symm)
    simpa [Nat.cast_succ,add_div] using
      (ih fun i j hj h' => h i j hj (by omega)).chain ht

lemma slide_both (σ : Perm (X d l)) (x y : X d l) (n m : ℕ)
    (hx : ∀ i j, 0 < j → j ≤ n → d0 σ x j ≠ root i)
    (hy : ∀ i j, 0 < j → j ≤ m → d0 σ y j ≠ root i) :
    PClose root (σ * swap x y) (σ * swap (d0 σ x n) (d0 σ y m))
      ((n:ℝ) / V d l + (m:ℝ) / V d l) := by
  have ht := slide σ y x n hx
  rw [Equiv.swap_comm y,Equiv.swap_comm y] at ht
  exact ht.chain (slide σ _ y m hy)

end
end Mask847
