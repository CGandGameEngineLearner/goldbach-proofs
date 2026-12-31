import Conjectures.EdgePublic.TothConditionalHistoryPath.Base
namespace Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Finset Equiv CyclicFourierFejer

def arcImg {d l k : ℕ} (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (C : Finset (Fin k)) := C.biUnion (inArc σ T hT)

lemma endpoint_in {d l k : ℕ} (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (i : Fin k) : T i ∈ inArc σ T hT i :=
  mem_image.mpr ⟨_,mem_Icc.mpr ⟨inLen_pos σ T hT i,le_rfl⟩,iterate_inLen_eq σ T hT i⟩

lemma arcImg_injective {d l k : ℕ} (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) : Function.Injective (arcImg σ T hT) := by
  have h (C : Finset (Fin k)) (i : Fin k) : T i ∈ arcImg σ T hT C ↔ i ∈ C := by
    constructor
    · intro h
      obtain ⟨j,hj,hij⟩ := mem_biUnion.mp h
      have he : i = j := by
        by_contra hn
        exact disjoint_left.mp (inArc_disjoint σ T hT hn) (endpoint_in σ T hT i) hij
      exact he.symm ▸ hj
    exact fun hi => mem_biUnion.mpr ⟨i,hi,endpoint_in σ T hT i⟩
  intro C D he
  ext i
  rw [← h C i, he, h D i]

lemma arcImg_mass {d l k : ℕ} (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (C : Finset (Fin k)) :
    ((arcImg σ T hT C).card:ℝ) / V d l = ∑ i ∈ C, segWeight σ T hT i := by
  have hd : Set.PairwiseDisjoint (C:Set (Fin k)) (inArc σ T hT) :=
    fun _ _ _ _ h => inArc_disjoint σ T hT h
  unfold arcImg segWeight
  rw [card_biUnion hd, Nat.cast_sum, sum_div]
  simp_rw [card_inArc]

lemma arcImg_mem {d l k : ℕ} (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (τ : Perm (Fin k)) (C : Finset (Fin k))
    (hC : C ∈ cyclesOf (segPerm σ T hT * τ)) :
    arcImg σ T hT C ∈ cyclesOfX (σ * liftPerm T hT τ) := by
  let ρ := σ * liftPerm T hT τ
  let π := segPerm σ T hT * τ
  let pt (i : Fin k) (n : ℕ) := (σ : X d l → X d l)^[n] (T ((segPerm σ T hT)⁻¹ i))
  have hstep (i : Fin k) (n : ℕ) (hn : 1 ≤ n) (hle : n < inLen σ T hT i) :
      ρ (pt i n) = pt i (n+1) := by
    have hnT (j : Fin k) : T j ≠ pt i n :=
      ((outLen_spec σ T _).2.2.2 n hn hle j).symm
    change σ (liftPerm T hT τ (pt i n)) = _
    rw [liftPerm_apply_not_mem hT τ hnT]
    exact (Function.iterate_succ_apply' _ n _).symm
  have hinv (i : Fin k) : (segPerm σ T hT)⁻¹ (π i) = τ i := by
    simp [π]
  have hfst (i : Fin k) : ρ (T i) = pt (π i) 1 := by
    change σ (liftPerm T hT τ (T i)) = σ (T _)
    rw [liftPerm_apply_mem, hinv]
  have hit (i : Fin k) (n : ℕ) (hn : 1 ≤ n) (hle : n ≤ inLen σ T hT (π i)) :
      (ρ : X d l → X d l)^[n] (T i) = pt (π i) n := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact hfst i
      rw [ih h (by omega),hstep _ _ h (by omega)]
  obtain ⟨x,_,rfl⟩ := mem_image.mp hC
  refine mem_image.mpr ⟨T x, mem_univ _, ?_⟩
  have hTcycle (i : Fin k) (hi : i ∈ orbitOf π x) : T i ∈ cycleFinset ρ (T x) := by
    obtain ⟨n,rfl⟩ := sameCycle_iff_exists_nat_iterate.mp (mem_orbitOf.mp hi)
    clear hi
    induction n with
    | zero => exact self_mem_cycleFinset _ _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      let j := (π : Fin k → Fin k)^[n] x
      rw [← cycleFinset_eq_of_mem ih, mem_cycleFinset_iff_exists_iterate]
      refine ⟨inLen σ T hT (π j),?_⟩
      exact (hit j _ (inLen_pos σ T hT _) le_rfl).trans (iterate_inLen_eq σ T hT _)
  change cycleFinset ρ (T x) = arcImg σ T hT (orbitOf π x)
  ext v
  constructor
  · intro hv
    obtain ⟨m,rfl⟩ := (mem_cycleFinset_iff_exists_iterate _ _ _).mp hv
    clear hv
    induction m with
    | zero => exact mem_biUnion.mpr ⟨x,self_mem_orbitOf π x,endpoint_in σ T hT x⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨j,hj,hv⟩ := mem_biUnion.mp ih
      obtain ⟨n,hn,he⟩ := mem_image.mp hv
      obtain ⟨hn0,hn1⟩ := mem_Icc.mp hn
      change pt j n = _ at he
      rw [← he]
      rcases hn1.eq_or_lt with h | h
      · have hπ : π j ∈ orbitOf π x := by
          apply mem_orbitOf.mpr
          refine (mem_orbitOf.mp hj).trans (sameCycle_iff_exists_nat_iterate.mpr ⟨1,rfl⟩)
        rw [h, show pt j _ = T j from iterate_inLen_eq σ T hT j, hfst]
        exact mem_biUnion.mpr ⟨π j,hπ,mem_image.mpr
          ⟨1,mem_Icc.mpr ⟨le_rfl,inLen_pos σ T hT _⟩,rfl⟩⟩
      rw [hstep j n hn0 h]
      exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨n+1,mem_Icc.mpr ⟨by omega,h⟩,rfl⟩⟩
  intro hv
  obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
  obtain ⟨hn0,hn1⟩ := mem_Icc.mp hn
  let i := π⁻¹ j
  have he : π i = j := π.apply_symm_apply j
  have hi : i ∈ orbitOf π x := by
    apply mem_orbitOf.mpr
    refine (mem_orbitOf.mp hj).trans (Equiv.Perm.SameCycle.symm ?_)
    exact sameCycle_iff_exists_nat_iterate.mpr ⟨1,he⟩
  rw [← cycleFinset_eq_of_mem (hTcycle i hi), mem_cycleFinset_iff_exists_iterate]
  exact ⟨n,by simpa only [he] using hit i n hn0 (by rw [he];exact hn1)⟩

end
end Path765
