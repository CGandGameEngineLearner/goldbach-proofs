import Conjectures.EdgePublic.TothMarkedLongGaps.ResidualArc
import Conjectures.EdgePublic.TothMarkedLongGaps.ResidualBound
import Conjectures.EdgePublic.TothMarkedLongGaps.BucketOrbit
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset CyclicFourierFejer

private lemma uncut_bound {d l k : ℕ} (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (τ : Perm (Fin k)) (x : X d l)
    (h : ∀ j, T j ∉ cycleFinset σ x) :
    ((cycleFinset (σ * liftPerm T hT τ) x).card:ℝ) / V d l ≤ maxUncut σ T := by
  have he (n : ℕ) : ((σ * liftPerm T hT τ : Perm (X d l)) : X d l → X d l)^[n] x =
      (σ : X d l → X d l)^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      have hnT (j : Fin k) : T j ≠ (σ : X d l → X d l)^[n] x :=
        fun hj => h j ((mem_cycleFinset_iff_exists_iterate _ _ _).mpr ⟨n,hj.symm⟩)
      change σ (liftPerm T hT τ _) = _
      rw [liftPerm_apply_not_mem hT τ hnT]
  have hc : cycleFinset (σ * liftPerm T hT τ) x = cycleFinset σ x := by
    ext y
    simp only [mem_cycleFinset_iff_exists_iterate,he]
  rw [hc,card_cycleFinset_eq_len]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  exact Finset.le_sup (f:=fun v => len d l σ v) (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem residualGeom {d l r m k : ℕ} {root : Fin r → X d l}
    {σ : Perm (X d l)} {T : Fin k → X d l} (hT : Function.Injective T)
    (start stop : Fin m → Fin k) (hs : Function.Injective start)
    (ht : Function.Injective stop) (hr : Set.range start = Set.range stop)
    (hmark : ∀ j, j ∈ Set.range start ↔ ∃ i, root i ∈ inArc σ T hT j)
    (c : U start → Fin (m+1)) (γ : Perm (Fin m)) (o : BOrd c) (ρ : Perm (Fin (N c))) :
    let π := encode start stop hs ht hr c γ o ρ
    let σ' := σ * liftPerm T hT ((segPerm σ T hT)⁻¹ * π)
    let w := fun x : U start => segWeight σ T hT x.val
    let v := fun i => w (tailEq c i).val
    ∀ j, |residual root σ' j - bucket w c (Fin.last m) * ranksK (N c) ρ j| ≤
      maxUncut σ T + dev (N c) ρ v := by
  intro π σ' w v j
  let τ := (segPerm σ T hT)⁻¹ * π
  have hπ : segPerm σ T hT * τ = π := by simp [τ]
  let φ (C : Finset (Fin (N c))) := arcImg σ T hT (C.image (tailMap c))
  have hφ : Function.Injective φ :=
    (arcImg_injective σ T hT).comp (image_injective (tailMap_inj c))
  have hfull (x : Fin k) : arcImg σ T hT (orbitOf π x) ∈ cyclesOfX σ' := by
    refine arcImg_mem σ T hT τ _ ?_
    rw [hπ]
    exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
  have hfree (C) (hC : C ∈ cyclesOf ρ) : φ C ∈ freeCycles root σ' := by
    refine mem_filter.mpr ⟨?_,?_⟩
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hC
      unfold φ
      rw [← orbit_tail start stop hs ht hr c γ o ρ]
      exact hfull _
    intro i hi
    obtain ⟨u,hu,hi⟩ := mem_biUnion.mp hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    exact (tailEq c x).val.property ((hmark _).mpr ⟨i,hi⟩)
  have hm (C) (_ : C ∈ cyclesOf ρ) : ((φ C).card:ℝ) / V d l = ∑ i ∈ C,v i := by
    unfold φ
    rw [arcImg_mass, sum_image (tailMap_inj c).injOn]
    rfl
  have hv (i : Fin (N c)) : 0 ≤ v i := by dsimp only [v,w,segWeight]; positivity
  have hleft (D : Finset (X d l)) (hD : D ∈ freeCycles root σ')
      (hs' : D ∉ (cyclesOf ρ).image φ) : (D.card:ℝ) / V d l ≤ maxUncut σ T := by
    obtain ⟨hX,hR⟩ := mem_filter.mp hD
    obtain ⟨x,_,rfl⟩ := mem_image.mp hX
    refine uncut_bound σ T hT τ x ?_
    intro y hy
    have hu : x ∈ (univ : Finset (Fin k)).biUnion (inArc σ T hT) := by
      rw [biUnion_inArc_eq σ T hT]
      exact mem_filter.mpr ⟨mem_univ _,y,hy⟩
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
    have he : cycleFinset σ' x = arcImg σ T hT (orbitOf π i) := by
      by_contra hne
      exact disjoint_left.mp (cycleFinset_disjoint_of_ne hX (hfull i) hne)
        (self_mem_cycleFinset σ' x) (mem_biUnion.mpr ⟨i,self_mem_orbitOf π i,hi⟩)
    have hno (m' : Fin m) : start m' ∉ orbitOf π i := by
      intro ha
      obtain ⟨b,hb⟩ := (hmark _).mp (Set.mem_range_self m')
      apply hR b
      rw [he]
      exact mem_biUnion.mpr ⟨_,ha,hb⟩
    obtain ⟨i',hi'⟩ := free_orbit_tail start stop hs ht hr c γ o ρ i hno
    apply hs'
    refine mem_image.mpr ⟨orbitOf ρ i',mem_image.mpr ⟨i',mem_univ _,rfl⟩,?_⟩
    rw [he,← hi']
    unfold φ
    rw [← orbit_tail start stop hs ht hr c γ o ρ]
  rw [← tailSum c w]
  exact residualBound root σ' ρ v hv φ hφ hfree hm (by unfold maxUncut; positivity) hleft j

end
end Mark783
