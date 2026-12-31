import Conjectures.EdgePublic.TothHiddenClockThreshold.MarkSafe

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

variable {d l r m k : ℕ}

variable {root : Fin r → X d l} {σ : Perm (X d l)} {T : Fin k → X d l}
  {hT : Function.Injective T} {cut : ℕ}

def point (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (j : Fin k) (t : ℕ) : X d l :=
  d0 σ (T ((segPerm σ T hT)⁻¹ j)) t

lemma point_last (j : Fin k) :
    point σ T hT j (inLen σ T hT j) = T j := iterate_inLen_eq σ T hT j

lemma point_step (j : Fin k) (t u : ℕ) :
    d0 σ (point σ T hT j t) u = point σ T hT j (t+u) :=
  (d0_add σ _ t u).symm

lemma point_not_cut (j : Fin k) (s : ℕ) (hs : 0 < s) (h : s < inLen σ T hT j) :
    point σ T hT j s ∉ Set.range T := by
  rintro ⟨i,hi⟩
  exact (outLen_spec σ T ((segPerm σ T hT)⁻¹ j)).2.2.2 s hs h i hi.symm

lemma point_mem {j : Fin k} {s : ℕ} (hs : 0 < s) (h : s ≤ inLen σ T hT j) :
    point σ T hT j s ∈ inArc σ T hT j := mem_image.mpr ⟨s, mem_Icc.mpr ⟨hs,h⟩, rfl⟩

def Marked (root : Fin r → X d l) (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (j : Fin k) := ∃ i, root i ∈ inArc σ T hT j

def positions (root : Fin r → X d l) (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (j : Fin k) :=
  (Icc 1 (inLen σ T hT j)).filter (fun t => ∃ i, point σ T hT j t = root i)

lemma pos_ne {j : Fin k} (hj : Marked root σ T hT j) :
    (positions root σ T hT j).Nonempty := by
  obtain ⟨i,hi⟩ := hj
  obtain ⟨s,hs,hs'⟩ := mem_image.mp hi
  exact ⟨s,mem_filter.mpr ⟨hs,i,hs'⟩⟩

lemma safe_zero (h : Safe root cut σ T) (i : Fin r) : root i ∉ Set.range T :=
  h.1 i 0 (Nat.zero_le _)

lemma point_diff (h : Safe root cut σ T) {j : Fin k} {i : Fin r} {s : ℕ}
    (hs : s ≤ inLen σ T hT j) (hi : point σ T hT j s = root i) :
    cut < inLen σ T hT j - s := by
  by_contra! hw
  apply h.1 i _ hw
  refine ⟨j, ?_⟩
  rw [← hi, point_step, Nat.add_sub_of_le hs, point_last]

lemma point_to_end {j : Fin k} {s : ℕ} (hs : s ≤ inLen σ T hT j) :
    d0 σ (point σ T hT j s) (inLen σ T hT j - s) = T j := by
  rw [point_step, Nat.add_sub_of_le hs, point_last]

lemma long_mem (hT : Function.Injective T) (h : Safe root cut σ T) {i : Fin r}
    (hi : cut < gap root σ i) : ∃ j, root i ∈ inArc σ T hT j := by
  obtain ⟨t,_,j,hj⟩ := h.2 i hi
  have hz : T j ∈ cycleFinset σ (root i) :=
    (mem_cycleFinset_iff_exists_iterate _ _ _).mpr ⟨t,hj.symm⟩
  have hmem : root i ∈ (univ : Finset (Fin k)).biUnion (inArc σ T hT) := by
    rw [biUnion_inArc_eq]
    exact mem_filter.mpr ⟨mem_univ _, j, hz⟩
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hmem
  exact ⟨x,hx⟩

lemma long_last (h : Safe root cut σ T) {i : Fin r} {j : Fin k} {s : ℕ}
    (hi : cut < gap root σ i) (hs : 0 < s) (hu : s ≤ inLen σ T hT j)
    (hp : point σ T hT j s = root i) :
    inLen σ T hT j - s < gap root σ i := by
  obtain ⟨t,ht,hh⟩ := h.2 i hi
  by_contra! hw
  rw [← hp,point_step] at hh
  exact point_not_cut j (s+t) (by omega) (by omega) hh

lemma last_long (h : Safe root cut σ T) {i : Fin r} {j : Fin k} {s : ℕ}
    (hs : 0 < s) (hu : s ≤ inLen σ T hT j)
    (hp : point σ T hT j s = root i)
    (hmax : ∀ t ∈ positions root σ T hT j, t ≤ s) :
    cut < gap root σ i := by
  have hw := point_diff h hu hp
  obtain ⟨ht,_,⟨a,ha⟩,_⟩ := gap_spec root σ i
  by_contra! hg
  rw [← hp,point_step] at ha
  have ht' := hmax _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,a,ha⟩)
  omega

lemma long_unique (hroot : Function.Injective root) (h : Safe root cut σ T)
    {i i' : Fin r} {j : Fin k} (hi : cut < gap root σ i) (hi' : cut < gap root σ i')
    (ha : root i ∈ inArc σ T hT j) (hb : root i' ∈ inArc σ T hT j) :
    i = i' := by
  obtain ⟨s,hs,he⟩ := mem_image.mp ha
  obtain ⟨s',hs',he'⟩ := mem_image.mp hb
  change point σ T hT j s = root i at he
  change point σ T hT j s' = root i' at he'
  obtain ⟨hs,hu⟩ := mem_Icc.mp hs
  obtain ⟨hs',hu'⟩ := mem_Icc.mp hs'
  have hw := long_last h hi hs hu he
  have hw' := long_last h hi' hs' hu' he'
  rcases lt_trichotomy s s' with hh | hh | hh
  · apply False.elim
    apply (gap_spec root σ i).2.2.2 (s'-s) (by omega) (by omega) i'
    rw [← he,point_step,Nat.add_sub_of_le hh.le,he']
  · exact hroot (he.symm.trans ((congrArg _ hh).trans he'))
  · apply False.elim
    apply (gap_spec root σ i').2.2.2 (s-s') (by omega) (by omega) i
    rw [← he',point_step,Nat.add_sub_of_le hh.le,he]

lemma first_long (h : Safe root cut σ T) {i : Fin r} {j : Fin k} {s : ℕ}
    (hs : 0 < s) (hu : s ≤ inLen σ T hT j)
    (hp : point σ T hT j s = root i)
    (hmin : ∀ t ∈ positions root σ T hT j, s ≤ t) :
    ∀ a : Fin r, J root cut σ a i = 0 := by
  intro a
  unfold J
  apply ite_eq_right
  rintro ⟨hle,he⟩
  unfold ends at he
  have hg := (gap_spec root σ a).1
  by_cases hcmp : gap root σ a < s
  · have hw : point σ T hT j (s - gap root σ a) = root a := by
      apply σ.injective.iterate (gap root σ a)
      change d0 σ _ _ = d0 σ _ _
      rw [point_step,Nat.sub_add_cancel hcmp.le,hp,he]
    have ht := hmin _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,a,hw⟩)
    omega
  · have hw : d0 σ (root a) (gap root σ a - s) = T ((segPerm σ T hT)⁻¹ j) := by
      apply σ.injective.iterate s
      change d0 σ (d0 σ (root a) _) s = point σ T hT j s
      rw [← d0_add,Nat.sub_add_cancel (le_of_not_gt hcmp),he,hp]
    exact h.1 a _ (by omega : gap root σ a - s ≤ cut) ⟨_, hw.symm⟩

end
end Mark783
