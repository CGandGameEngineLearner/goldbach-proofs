import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PRoutes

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




variable {σ τ : Perm (X d l)} {S : Finset (X d l)} {root : Fin r → X d l}

def parcels (root : Fin r → X d l) (σ : Perm (X d l)) (i : Fin r) :=
  (Finset.range (gap root σ i)).image (d0 σ (root i))

lemma parcels_card (root : Fin r → X d l) (σ : Perm (X d l)) (i : Fin r) :
    (parcels root σ i).card = gap root σ i := by
  have hle : gap root σ i ≤ cycleLen σ (root i) := by
    rw [← card_cycleFinset,card_cycleFinset_eq_len]
    exact (gap_spec root σ i).2.1
  exact (card_image_of_injOn
    ((iterate_injOn_range_cycleLen σ (root i)).mono (range_mono hle))).trans (card_range _)

lemma route.parcels_sub (h : route S σ τ) (hm : ∀ i, root i ∉ S) (i : Fin r) :
    parcels root σ i ⊆ parcels root τ i ∪ S := by
  intro y hy
  by_cases hyS : y ∈ S
  · exact mem_union_right _ hyS
  apply mem_union_left
  obtain ⟨n,hn,hn'⟩ := mem_image.mp hy
  have hb := mem_range.mp hn
  subst y
  obtain ⟨hp,_,_,ha⟩ := gap_spec root σ i
  rcases Nat.eq_zero_or_pos n with h0|hnp
  · exact mem_image.mpr ⟨0,mem_range.mpr (gap_spec root τ i).1,by rw [h0];rfl⟩
  have hur : leg σ (root i) (d0 σ (root i) n) (fun z => ∀ j, z ≠ root j) :=
    ⟨n,hnp,rfl,fun t ht ht' => ha t ht (ht'.trans hb)⟩
  have hh : ∀ z ∈ S, ∀ j, z ≠ root j := fun _ hz j he => hm j (he ▸ hz)
  obtain ⟨m,_,hme,hmc⟩ := h.transfer (hm i) hyS hh hur
  refine mem_image.mpr ⟨m,mem_range.mpr ?_,hme⟩
  obtain ⟨hq,_,⟨j,hj⟩,_⟩ := gap_spec root τ i
  rcases lt_trichotomy m (gap root τ i) with hlt|he|hgt
  · exact hlt
  · exact False.elim (ha n hnp hb j (hme.symm.trans (he.symm ▸ hj)))
  · exact False.elim (hmc _ hq hgt j hj)

lemma route.gap_le (h : route S σ τ) (hm : ∀ i, root i ∉ S) (i : Fin r) :
    gap root σ i ≤ gap root τ i + S.card := by
  rw [← parcels_card root σ,← parcels_card root τ]
  exact (card_le_card (h.parcels_sub hm i)).trans (card_union_le _ _)

lemma route.ends_imp (h : route S σ τ) (hm : ∀ i, root i ∉ S) (i j : Fin r)
    (he : ends root σ i j) : ends root τ i j := by
  obtain ⟨hp,_,_,ha⟩ := gap_spec root σ i
  have hur : leg σ (root i) (root j) (fun z => ∀ j, z ≠ root j) :=
    ⟨_,hp,he,ha⟩
  have hh : ∀ z ∈ S, ∀ j, z ≠ root j := fun _ hz j he => hm j (he ▸ hz)
  obtain ⟨m,hmp,hme,hmc⟩ := h.transfer (hm i) (hm j) hh hur
  obtain ⟨hq,_,⟨q,hq'⟩,ht⟩ := gap_spec root τ i
  rcases lt_trichotomy m (gap root τ i) with hlt|he|hgt
  · exact False.elim (ht m hmp hlt j hme)
  · rw [he] at hme; exact hme
  · exact False.elim (hmc _ hq hgt q hq')

end
end Mask847
