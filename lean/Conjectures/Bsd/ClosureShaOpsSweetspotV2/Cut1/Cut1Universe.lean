import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1Internal
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1InternalLaw

/- Testable domains in arbitrary universes. A hyperfinite object retracts
   onto a W2 probe with the same cardinality. This recovers the universe
   parameters of openai/math, RankCircuits.NSA.InternalLaw
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Filter Conjectures.Bsd.ShaAvArenaV2.NSA Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
universe u v

def finiteU (A : Obj.{u}) : Prop := (G.map Finite A.token).1 = (gc Prop True).1

def cardU (A : Obj.{u}) : Hy ℕ := (germEquiv ℕ).symm (G.map Nat.card A.token)

class TestableU (A : Obj.{u}) : Prop where
  finite : finiteU A
  card : ∃ n, underN W1.horizonN (cardU A) n

instance ofTestable {A : Obj.{0}} [h : Testable A] : TestableU A :=
  ⟨h.finite, h.card⟩

theorem testableU_iff {A : Obj.{0}} : TestableU A ↔ Testable A :=
  ⟨fun h => ⟨h.finite,h.card⟩, fun h => ⟨h.finite,h.card⟩⟩

private theorem finiteU_rep {A : Obj.{u}} {s : Stage} {α : Sample → Type u}
    (ha : Rep s A α) : Transfer.Tr s (finiteU A) (fun k => Finite (α k)) := by
  have h := rep_truth (rep_germ s (fun k => Finite (α k)))
  unfold Transfer.Tr Truth germ at h
  rw [Equiv.apply_symm_apply] at h
  unfold Transfer.Tr finiteU
  rw [rep_obj.mp ha]
  exact h

private theorem cardU_rep {A : Obj.{u}} {s : Stage} {α : Sample → Type u}
    (ha : Rep s A α) : Rep s (cardU A) (fun k => Nat.card (α k)) := by
  apply rep_hy.mpr
  rw [cardU, Equiv.apply_symm_apply, rep_obj.mp ha]
  rfl

theorem TestableU.exists_retract {A : Obj.{u}} [h : TestableU A] :
    ∃ (I : Probe) (r : ArrU I.obj A) (s : ArrU A I.obj),
      ∀ a, evalU r (evalU s a) = a := by
  classical
  obtain ⟨j,α,ha⟩ := exists_rep_hy A
  obtain ⟨q,_,hq⟩ := reindex_of_eventually ((finiteU_rep ha).mp h.finite)
  have hp : Testable (HFin (cardU A)) := by
    refine ⟨(inferInstance : HFinite (HFin (cardU A))).out, ?_⟩
    rw [hcard_hFin]
    exact h.card
  let I : Probe := ⟨HFin (cardU A),hp⟩
  have hA := ha.reidx q
  have hI : Rep q.stage I.obj (fun k => Fin (Nat.card (α (q k)))) := (cardU_rep hA).fin
  let e (k : Sample) : α (q k) ≃ Fin (Nat.card (α (q k))) := by
    letI : Finite (α (q k)) := hq k
    letI := Fintype.ofFinite (α (q k))
    exact Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  obtain ⟨r,hr⟩ := (hI.arrU hA).exists_represented (fun k => (e k).symm)
  obtain ⟨s,hs⟩ := (hA.arrU hI).exists_represented (fun k => e k)
  refine ⟨I,r,s,fun a => ?_⟩
  obtain ⟨t,av,hav⟩ := hA.exists_rep a
  have hv := Rep.evalU (hA.reidx t) (hI.reidx t) (hs.reidx t) hav
  have hu := Rep.evalU (hI.reidx t) (hA.reidx t) (hr.reidx t) hv
  exact (hu.eq_iff hav).mpr (Filter.Eventually.of_forall fun k => (e (t k)).symm_apply_apply _)

theorem Legal.internal_of_testableU {A : Obj.{u}} {B : Obj.{v}} [TestableU A]
    {f : A → B} (h : Legal f) : InternalMap f := by
  obtain ⟨I,r,s,e⟩ := TestableU.exists_retract (A := A)
  have hr : Plot (fun a : I => evalU r a) :=
    (plot_internalU (I := I) _).mpr ⟨r, rfl⟩
  have hs : InternalMap (fun a => evalU s a) := ⟨s, rfl⟩
  simpa only [e] using (h.map hr).internalU.comp hs

theorem Legal.dinternalU {A : Obj.{u}} [TestableU A] {B : ArrU A (fixed (Type v))}
    {x : ∀ a : A, Obj.El (evalU B a)} (h : Legal x) :
    ∃ g : DArr B, x = deval g := by
  have hx : Legal (fun a => ibox (x a)) :=
    legal_fun fun _ _ hr => plot_ibox (h.map hr)
  exact exists_darr_of_box hx.internal_of_testableU

def IsPredicateU {A : Obj.{u}} (p : A → Prop) : Prop :=
  ∃ q : ArrU A (fixed Prop), ∀ a, p a ↔ Truth (evalU q a)

theorem predicateU_iff {A : Obj.{u}} (p : A → Prop) :
    IsPredicateU p ↔ InternalMap (fun a => std (p a)) := by
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q,funext fun a => truth_ext ((truth_std _).trans (h a))⟩
  · rintro ⟨q,h⟩
    exact ⟨q,fun a => (truth_std _).symm.trans
      (iff_of_eq (congrArg Truth (congrFun h a)))⟩

theorem isPredicateU_iff {A : Obj.{0}} (p : A → Prop) : IsPredicateU p ↔ IsPredicate p :=
  (predicateU_iff p).trans (internalMap_iff.trans (predicate_iff p).symm)

theorem IsPredicateU.legal {A : Obj.{u}} {p : A → Prop} (h : IsPredicateU p) : Legal p :=
  legal_fun fun _ _ hx => ((predicateU_iff p).mp h).comp hx.internalU

theorem Legal.predicateU {A : Obj.{u}} [TestableU A] {p : A → Prop} (h : Legal p) :
    IsPredicateU p :=
  (predicateU_iff p).mpr <| Legal.internal_of_testableU <|
    legal_fun fun _ _ hx => legal_std_prop.map (h.map hx)

end Conjectures.Bsd.ShaInitialV2.W2
