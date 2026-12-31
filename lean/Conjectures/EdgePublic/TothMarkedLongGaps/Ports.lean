import Conjectures.EdgePublic.TothMarkedLongGaps.Position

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
  {hT : Function.Injective T} {cut : ℕ} {a b : Fin m → Fin r}

def FirstIn (root : Fin r → X d l) (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (j : Fin k) (i : Fin r) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ s ≤ inLen σ T hT j ∧ point σ T hT j s = root i ∧
    ∀ t ∈ positions root σ T hT j, s ≤ t

lemma first_mem {i : Fin r} {j : Fin k} (hi : FirstIn root σ T hT j i) :
    root i ∈ inArc σ T hT j := by
  obtain ⟨s,hs,hu,hx,_⟩ := hi
  rw [← hx]
  exact point_mem hs hu

lemma first_exists (h : Safe root cut σ T) (he : event root cut a b σ)
    {j : Fin k} (hj : Marked root σ T hT j) :
    ∃ i : Fin m, FirstIn root σ T hT j (b i) := by
  let A := positions root σ T hT j
  have hA : A.Nonempty := pos_ne hj
  let s := A.min' hA
  obtain ⟨hs,i,hi⟩ := mem_filter.mp (A.min'_mem hA)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hs
  have hm : ∀ t ∈ A, s ≤ t := fun t ht => A.min'_le t ht
  obtain ⟨v,hv⟩ := (he.2 i).mp (first_long h hl hu hi hm)
  exact ⟨v,s,hl,hu,hi.trans (congrArg root hv.symm),hm⟩

lemma last_exists (h : Safe root cut σ T) (he : event root cut a b σ)
    {j : Fin k} (hj : Marked root σ T hT j) :
    ∃ i : Fin m, root (a i) ∈ inArc σ T hT j := by
  let A := positions root σ T hT j
  have hA : A.Nonempty := pos_ne hj
  let s := A.max' hA
  obtain ⟨hs,i,hi⟩ := mem_filter.mp (A.max'_mem hA)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hs
  have hm : ∀ t ∈ A, t ≤ s := fun t ht => A.le_max' t ht
  obtain ⟨v,hv⟩ := (he.1 i).mp (last_long h hl hu hi hm)
  refine ⟨v, ?_⟩
  rw [hv, ← hi]
  exact point_mem hl hu

lemma port_eq {i : Fin r} {j z : Fin k} (hj : root i ∈ inArc σ T hT j)
    (hz : root i ∈ inArc σ T hT z) : j = z :=
  by_contra fun h => disjoint_left.mp (inArc_disjoint σ T hT h) hj hz

lemma ports (hroot : Function.Injective root) (ha : Function.Injective a)
    (hT : Function.Injective T) (h : Safe root cut σ T) (he : event root cut a b σ) :
    ∃ (start stop : Fin m → Fin k) (_ : Function.Injective start) (_ : Function.Injective stop)
      (_ : Set.range start = Set.range stop),
      (∀ j, j ∈ Set.range start ↔ Marked root σ T hT j) ∧
      (∀ i, root (a i) ∈ inArc σ T hT (start i)) ∧
      (∀ i, FirstIn root σ T hT (stop i) (b i)) := by
  have hl (i : Fin m) : cut < gap root σ (a i) := (he.1 _).mpr ⟨i,rfl⟩
  choose start hs using fun i : Fin m => long_mem hT h (hl i)
  have hsi : Function.Injective start := by
    intro i j hij
    apply ha
    apply long_unique hroot h (hl i) (hl j) (hs i)
    rw [hij]
    exact hs j
  have hmark (j) : j ∈ Set.range start ↔ Marked root σ T hT j := by
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨a i,hs i⟩
    · intro hj
      obtain ⟨i,hi⟩ := last_exists h he hj
      exact ⟨i,port_eq (hs i) hi⟩
  choose f hf using fun i : Fin m => first_exists h he ((hmark _).mp ⟨i,rfl⟩)
  have hfi : Function.Injective f := by
    intro i j hij
    apply hsi
    apply port_eq (first_mem (hf i))
    rw [hij]
    exact first_mem (hf j)
  let g := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  let stop := start ∘ g.symm
  have hr : Set.range start = Set.range stop := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨g i,congrArg start (g.symm_apply_apply i)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨g.symm i,rfl⟩
  refine ⟨start,stop,hsi,hsi.comp g.symm.injective,hr,hmark,hs,?_⟩
  intro i
  have heq : f (g.symm i) = i := g.apply_symm_apply i
  have hx := hf (g.symm i)
  rw [heq] at hx
  exact hx

end
end Mark783
