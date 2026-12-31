import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.Spin

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l : ℕ} {β s r : ℝ} {W : Type} [MeasurableSpace W] {ρ : Measure W}
  [IsProbabilityMeasure ρ] {L : W → Bells d l}

lemma spin_read (s : ℝ) (hL : ∀ w, valid β (L w)) (hm : Readable L) :
    Readable (fun w => spin β s (L w)) := by
  intro z A hA
  simp only [spin_cnt s (hL _)]
  exact hm _ _ (measurableSet_Ioc.inter (hA.preimage (rot_meas β s)))

omit [IsProbabilityMeasure ρ] in
lemma spin_law (hs : 0 ≤ s) (hs' : s ≤ β) (hL : ∀ w, valid β (L w))
    (hl : Usha409.countLaw β ρ (fun w => cnt (L w))) :
    Usha409.countLaw β ρ (fun w => cnt (spin β s (L w))) := by
  intro n u A k hA hu
  let T (i) := Set.Ioc 0 β ∩ rot β s ⁻¹' A i
  have ht (i) : MeasurableSet (T i) ∧ T i ⊆ Set.Ioc 0 β :=
    ⟨measurableSet_Ioc.inter ((hA i).1.preimage (rot_meas β s)), Set.inter_subset_left⟩
  have hd (i j) (hne : i ≠ j) (he : u i = u j) : Disjoint (T i) (T j) :=
    Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (hu i j hne he) hx.2 hy.2
  simp only [spin_cnt s (hL _)]
  refine (hl n u T k ht hd).trans ?_
  apply prod_congr rfl
  intro i _
  unfold Usha409.poisMass T
  rw [rot_vol hs hs' (hA i).1 (hA i).2]

def spun (β s : ℝ) (A : Set ℝ) := Set.Ioc 0 β ∩ rot β (β-s) ⁻¹' A

lemma spun_meas (β s : ℝ) {A : Set ℝ} (hA : MeasurableSet A) : MeasurableSet (spun β s A) :=
  measurableSet_Ioc.inter (hA.preimage (rot_meas _ _))

lemma spun_cnt (hs : 0 ≤ s) (hs' : s ≤ β) {R : Bells d l} (hL : valid β R)
    (z : E d l) (A : Set ℝ) :
    cnt (spin β s R) z (spun β s A) = cnt R z A := by
  rw [spin_cnt s hL]
  unfold cnt
  congr 1
  apply List.filter_congr
  intro p hp
  have ht := hL.1 p hp
  simp only [spun,Set.mem_inter_iff,Set.mem_preimage,ht,rot_mem hs hs' ht,
    rot_inv hs hs' ht,true_and]

lemma spun_vol (hs : 0 ≤ s) (hr : 0 < r) (hs' : s + r ≤ β)
    {B : Set ℝ} (hB : MeasurableSet B) :
    volume.real (spun β s B ∩ Set.Ioc 0 r) = volume.real (B ∩ Set.Ioc s (s+r)) := by
  have hsb : s ≤ β := by linarith
  have hm := (spun_meas β s hB).inter (measurableSet_Ioc (a:=0) (b:=r))
  have hsub : spun β s B ∩ Set.Ioc 0 r ⊆ Set.Ioc 0 β := fun _ ht => ht.1.1
  rw [← rot_vol hs hsb hm hsub]
  apply congrArg volume.real
  ext t
  by_cases ht : t ∈ Set.Ioc 0 β
  · simp only [spun,Set.mem_inter_iff,Set.mem_preimage,ht,rot_mem hs hsb ht,
      rot_inv hs hsb ht,rot_pre hs hs' hr ht,true_and]
  have hn : t ∉ Set.Ioc s (s+r) := fun h => ht (Set.Ioc_subset_Ioc hs hs' h)
  simp only [Set.mem_inter_iff,ht,hn,false_and,and_false]

end
end Hide801
