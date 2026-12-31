import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RPass
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup1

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


def Trace (σ : Perm (X d l)) (T : Fin k → X d l) (x y : X d l) (n : ℕ) : Prop :=
  d0 σ x n = y ∧ ∀ t, t < n → d0 σ x t ∉ Set.range T

def Reached (σ : Perm (X d l)) (T : Fin k → X d l) (x : X d l) : Prop :=
  ∃ j, T j ∈ cycleFinset σ x

def Aligned (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (x y : X d l) : Prop := ∃ j, x ∈ inArc σ T hT j ∧ y ∈ inArc σ T hT j

variable {σ : Perm (X d l)} {S : Fin p → X d l} {T : Fin k → X d l} {x y z : X d l}
  {i j : Fin k} {n a b : ℕ} {hT : Function.Injective T}

lemma mem_reached {x : X d l} (hT : Function.Injective T) :
    Reached σ T x ↔ ∃ i, x ∈ inArc σ T hT i := by
  have h := Finset.ext_iff.mp (biUnion_inArc_eq σ T hT) x
  simpa [Reached] using h.symm

lemma arc_trace (hx : x ∈ inArc σ T hT i) : ∃ n, Trace σ T x (T i) n := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨hs,he⟩ := mem_Icc.mp hs
  refine ⟨inLen σ T hT i - s,point_to_end he,?_⟩
  intro t ht
  change d0 σ (point σ T hT i s) t ∉ _
  rw [point_step]
  exact point_not_cut _ _ (by omega) (by omega)

lemma Trace.index (ha : Trace σ T x (T i) a) (hb : Trace σ T x (T j) b)
    (hT : Function.Injective T) : i = j := by
  rcases lt_trichotomy a b with hl|hl|hl
  · exact (hb.2 a hl ⟨i,ha.1.symm⟩).elim
  · subst b; exact hT (ha.1.symm.trans hb.1)
  · exact (ha.2 b hl ⟨j,hb.1.symm⟩).elim

lemma Trace.arc (h : Trace σ T x (T i) a) (hT : Function.Injective T) :
    x ∈ inArc σ T hT i := by
  have hx : Reached σ T x := ⟨i,(mem_cycleFinset_iff_exists_iterate _ _ _).mpr ⟨a,h.1⟩⟩
  obtain ⟨j,hj⟩ := (mem_reached hT).mp hx
  obtain ⟨b,hb⟩ := arc_trace hj
  rwa [h.index hb hT]

lemma Trace.lift (h : Trace σ T x y n) (hT : Function.Injective T) (π : Perm (Fin k)) :
    Trace (σ * liftPerm T hT π) T x y n := by
  refine ⟨(lifted_until hT π h.2).trans h.1,?_⟩
  intro s hs
  rw [lifted_until hT π (fun t ht => h.2 t (ht.trans hs))]
  exact h.2 _ hs

lemma lift_arc_iff (π : Perm (Fin k)) :
    x ∈ inArc (σ * liftPerm T hT π) T hT i ↔ x ∈ inArc σ T hT i := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := arc_trace h
    have he := (ha.lift hT π⁻¹).arc hT
    rwa [mul_assoc,← liftPerm_mul,mul_inv_cancel,liftPerm_one,mul_one] at he
  intro h
  obtain ⟨a,ha⟩ := arc_trace h
  exact (ha.lift hT π).arc hT

lemma lift_reached (hT : Function.Injective T) (π : Perm (Fin k)) :
    Reached (σ * liftPerm T hT π) T x ↔ Reached σ T x := by
  simp only [mem_reached hT,lift_arc_iff]

lemma Trace.restrict (h : Trace σ T x y n) (ι : Fin p ↪ Fin k) :
    Trace σ (T ∘ ι) x y n :=
  ⟨h.1,fun _ ht ⟨j,hj⟩ => h.2 _ ht ⟨ι j,hj⟩⟩

lemma Trace.cat (h : Trace σ S x y a) (g : Trace σ S y z b) :
    Trace σ S x z (a+b) := by
  refine ⟨by rw [d0_add,h.1,g.1],?_⟩
  intro t ht
  by_cases hlt : t < a
  · exact h.2 _ hlt
  rw [show t = a + (t-a) by omega,d0_add,h.1]
  exact g.2 _ (by omega)

lemma Trace.portion (h : Trace σ S x z a) (e : d0 σ x b = y) (hle : b < a) :
    Pass σ S y z := by
  refine ⟨a-b,by omega,?_,?_⟩
  · rw [← e,← d0_add,Nat.add_sub_of_le hle.le,h.1]
  intro t _ ht
  rw [← e,← d0_add]
  exact h.2 _ (by omega)

lemma Trace.between (h : Trace σ S x z a) (e : d0 σ x b = y) (hle : b ≤ a) :
    Trace σ S x y b :=
  ⟨e, fun _ ht => h.2 _ (ht.trans_le hle)⟩

lemma Trace.prev (h : Trace σ S x z a) (g : Trace σ S y z b) (hle : b ≤ a) :
    Trace σ S x y (a-b) := by
  refine h.between ?_ (Nat.sub_le _ _)
  apply σ.injective.iterate b
  change d0 σ (d0 σ x (a-b)) b = d0 σ y b
  rw [← d0_add,Nat.sub_add_cancel hle,h.1,g.1]

end
end Mask847
