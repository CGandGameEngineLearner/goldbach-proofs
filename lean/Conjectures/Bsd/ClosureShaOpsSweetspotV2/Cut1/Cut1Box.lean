import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1Shadow

/- Dynamic values and recovery of dependent sections in the bounded-support
   model of openai/math, RankCircuits.NSA.InternalLaw
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit
universe u v

abbrev Dyn := fixed GermKit.D

def ibox {A : Obj.{u}} (x : A) : Dyn.{u} :=
  (germEquiv D).symm (payload x)

theorem ibox_inj {A : Obj.{u}} {x y : A} (h : ibox x = ibox y) : x = y :=
  payload_inj ((germEquiv D).symm.injective h)

theorem rep_ibox {j : Stage} {A : Obj.{u}} {x : A} {d : Sample → D.{u}} :
    Rep j (ibox x) d ↔ payload x = g j d := by
  rw [rep_hy, ibox, Equiv.apply_symm_apply]

theorem InternalMap.ibox {A : Obj.{u}} {B : Obj.{v}} {f : A → B} (h : InternalMap f) :
    InternalMap (fun x => NSA.ibox (f x)) := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨s, a, b, ha, hb⟩ := pair_rep_hy A B
  obtain ⟨r, fv, hf⟩ := (ha.arrU hb).exists_rep f
  refine InternalMap.of_rep (ha.reidx r) (rep_std r.stage D.{v})
    (fun k x => D.mk _ (fv k x)) ?_
  intro x t xv hx
  exact rep_ibox.mpr (Rep.evalU ((ha.reidx r).reidx t) ((hb.reidx r).reidx t)
    (hf.reidx t) hx)

/-- Recover a family of dependent functions from a boxed map. The equality of
    type tokens transfers to all arguments at once, so a single reindexing
    suffices even for a nonconstant family of codomains. -/
theorem unbox_family {A : Obj.{u}} {B : A → Obj.{v}} {x : ∀ a, B a}
    {s : Stage} {α : Sample → Type u} (ha : Rep s A α)
    (β : ∀ k, α k → Type v)
    (hb : ∀ (a : A) (r : Reidx s) (av : ∀ k, α (r k)), Rep r.stage a av →
      Rep r.stage (B a) (fun k => β (r k) (av k)))
    (h : InternalMap (fun a => ibox (x a))) :
    ∃ r : Reidx s, ∃ f : ∀ k a, β (r k) a,
      ∀ (a : A) (t : Reidx r.stage) (av : ∀ k, α (r (t k))), Rep t.stage a av →
        Rep t.stage (x a) (fun k => f (t k) (av k)) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨r, d, hd⟩ := (ha.arrU (rep_std s D.{v})).exists_rep g
  have data : ∀ (a : A) (t : Reidx r.stage) (av : ∀ k, α (r (t k))),
      Rep t.stage a av → payload (x a) = GermKit.g t.stage (fun k => d (t k) (av k)) := by
    intro a t av hav
    apply rep_ibox.mp
    rw [show ibox (x a) = evalU g a from congrFun hg a]
    exact Rep.evalU ((ha.reidx r).reidx t) (rep_std t.stage D.{v}) (hd.reidx t) hav
  have ht : ∀ᶠ k in base r.stage, ∀ a, (d k a).type = β (r k) a := by
    refine (Transfer.tr_all A _ (fun _ => True) (fun k a => (d k a).type = β (r k) a)
      (ha.reidx r) ?_).mp (fun _ => trivial)
    intro a t av hav
    have eq := (tok_payload (x a)).trans (rep_obj.mp (hb a (r.comp t) av hav))
    rw [data a t av hav] at eq
    exact iff_of_true trivial (geq.mp eq)
  obtain ⟨q, _, hq⟩ := reindex_of_eventually ht
  refine ⟨r.comp q, fun k a => cast (hq k a) (d (q k) a).val, ?_⟩
  intro a t av hav
  refine (data a (q.comp t) av hav).trans (geq.mpr (Filter.Eventually.of_forall fun k => ?_))
  exact (D.mk.injEq ..).mpr ⟨hq (t k) (av k), (cast_heq _ _).symm⟩

theorem internalMap_ibox {A : Obj.{u}} {B : Obj.{v}} (f : A → B) :
    InternalMap (fun a => ibox (f a)) ↔ InternalMap f := by
  refine ⟨fun h => ?_, InternalMap.ibox⟩
  obtain ⟨s, a, b, ha, hb⟩ := pair_rep_hy A B
  obtain ⟨r, fv, hf⟩ := unbox_family (B := fun _ => B) (x := f) ha
    (fun k _ => b k) (fun _ t _ _ => hb.reidx t) h
  exact InternalMap.of_rep (ha.reidx r) (hb.reidx r) fv hf

end Conjectures.Bsd.ShaAvArenaV2.NSA
