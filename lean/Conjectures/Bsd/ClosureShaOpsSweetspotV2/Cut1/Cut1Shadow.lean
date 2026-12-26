import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1Arrows

/- Universe-polymorphic arrows over the existing bounded-support ultrapower.
   RankCircuits.NSA.Internal and InternalLaw, openai/math
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   Each evaluation has a pointwise representation at any common stage. -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit
universe u v w

/-- At universe zero this is definitionally the arena's Arr. -/
def ArrU (A : Obj.{u}) (B : Obj.{v}) : Obj.{max u v} :=
  Obj.ofToken (G.map₂ (fun (a : Type u) (b : Type v) => a → b) A.token B.token)

variable {A : Obj.{u}} {B : Obj.{v}} {C : Obj.{w}} {j : Stage}
variable {α : Sample → Type u} {β : Sample → Type v}

theorem Rep.arrU (a : Rep j A α) (b : Rep j B β) :
    Rep j (ArrU A B) (fun k => α k → β k) := by
  apply rep_obj.mpr
  rw [ArrU, Obj.token_ofToken, rep_obj.mp a, rep_obj.mp b]
  rfl

private def runD (t : Type u × Type v) (p : D.{max u v} × D.{u}) : D.{v} := by
  classical
  exact if hf : p.1.type = (t.1 → t.2) then
    if hx : p.2.type = t.1 then ⟨t.2, (cast hf p.1.val) (cast hx p.2.val)⟩
    else ⟨PUnit, PUnit.unit⟩
  else ⟨PUnit, PUnit.unit⟩

private theorem runD_mk {a : Type u} {b : Type v} (f : a → b) (x : a) :
    runD (a,b) (⟨_,f⟩, ⟨_,x⟩) = ⟨_,f x⟩ := by
  simp [runD]

private def runG (f : ArrU A B) (x : A) : G D.{v} :=
  G.map₂ runD (G.map₂ Prod.mk A.token B.token) (G.map₂ Prod.mk (payload f) (payload x))

private theorem runG_rep {f : ArrU A B} {x : A} {fv : ∀ k, α k → β k} {xv : ∀ k, α k}
    (a : Rep j A α) (b : Rep j B β) (hf : Rep j f fv) (hx : Rep j x xv) :
    runG f x = pay j (fun k => fv k (xv k)) := by
  unfold runG
  rw [rep_obj.mp a, rep_obj.mp b, show payload f = pay j fv from hf,
      show payload x = pay j xv from hx]
  exact geq.mpr (Filter.Eventually.of_forall fun k => runD_mk (fv k) (xv k))

private theorem runG_tok (f : ArrU A B) (x : A) : tok (runG f x) = B.token := by
  obtain ⟨s, a, b, ha, hb⟩ := pair_rep_hy A B
  obtain ⟨r, fv, hf⟩ := (ha.arrU hb).exists_rep f
  obtain ⟨t, xv, hx⟩ := (ha.reidx r).exists_rep x
  have hb' := (hb.reidx r).reidx t
  rw [runG_rep ((ha.reidx r).reidx t) hb' (hf.reidx t) hx, tok_pay, rep_obj.mp hb']

def evalU (f : ArrU A B) (x : A) : B :=
  fromPayload B (runG f x) (runG_tok f x)

theorem Rep.evalU {f : ArrU A B} {x : A} {fv : ∀ k, α k → β k} {xv : ∀ k, α k}
    (a : Rep j A α) (b : Rep j B β) (hf : Rep j f fv) (hx : Rep j x xv) :
    Rep j (NSA.evalU f x) (fun k => fv k (xv k)) :=
  (payload_fromPayload _ _ _).trans (runG_rep a b hf hx)

theorem evalU_eq {P Q : Obj.{0}} (f : Arr P Q) (x : P) :
    evalU (A := P) (B := Q) f x = ieval f x := by
  obtain ⟨s, a, b, ha, hb⟩ := pair_rep_hy P Q
  obtain ⟨r, fv, hf⟩ := (ha.arr hb).exists_rep f
  obtain ⟨t, xv, hx⟩ := (ha.reidx r).exists_rep x
  have hp := (ha.reidx r).reidx t
  have hq := (hb.reidx r).reidx t
  exact (Rep.evalU hp hq (f := f) (hf.reidx t) hx).unique (Rep.eval hp hq (hf.reidx t) hx)

/-- Internal functions with arbitrary source and target universes. -/
def InternalMap (f : A → B) : Prop := ∃ g : ArrU A B, f = evalU g

theorem InternalMap.of_rep {f : A → B} (a : Rep j A α) (b : Rep j B β)
    (fv : ∀ k, α k → β k)
    (h : ∀ (x : A) (r : Reidx j) (xv : ∀ k, α (r k)), Rep r.stage x xv →
      Rep r.stage (f x) (fun k => fv (r k) (xv k))) : InternalMap f := by
  obtain ⟨g, hg⟩ := (a.arrU b).exists_represented fv
  refine ⟨g, funext fun x => ?_⟩
  obtain ⟨r, xv, hx⟩ := a.exists_rep x
  exact (h x r xv hx).unique (Rep.evalU (a.reidx r) (b.reidx r) (hg.reidx r) hx)

theorem InternalMap.const (A : Obj.{u}) (y : B) : InternalMap (fun _ : A => y) := by
  obtain ⟨s, a, b, ha, hb⟩ := pair_rep_hy A B
  obtain ⟨r, yv, hy⟩ := hb.exists_rep y
  exact .of_rep (ha.reidx r) (hb.reidx r) (fun i _ => yv i) (fun _ t _ _ => hy.reidx t)

theorem InternalMap.comp {f : B → C} {g : A → B} (hf : InternalMap f) (hg : InternalMap g) :
    InternalMap (fun x => f (g x)) := by
  obtain ⟨f, rfl⟩ := hf
  obtain ⟨g, rfl⟩ := hg
  obtain ⟨s, a, b, ha, hb⟩ := pair_rep_hy A B
  obtain ⟨q, c, hc⟩ := (rep_std s (Type w)).exists_rep C
  obtain ⟨r, gv, hg⟩ := ((ha.reidx q).arrU (hb.reidx q)).exists_rep g
  obtain ⟨t, fv, hf⟩ := (((hb.reidx q).arrU hc).reidx r).exists_rep f
  have ha' := ((ha.reidx q).reidx r).reidx t
  have hb' := ((hb.reidx q).reidx r).reidx t
  have hc' := (hc.reidx r).reidx t
  refine .of_rep ha' hc' (fun i => fv i ∘ gv (t i)) ?_
  intro x e xv hx
  exact Rep.evalU (hb'.reidx e) (hc'.reidx e) (hf.reidx e)
    (Rep.evalU (ha'.reidx e) (hb'.reidx e) ((hg.reidx t).reidx e) hx)

theorem InternalMap.empty (h : ¬Nonempty A) (f : A → B) : InternalMap f := by
  obtain ⟨s, a, b, ha, hb⟩ := pair_rep_hy A B
  have he := (Transfer.tr_not _ _ (Transfer.tr_nonempty A a ha)).mp h
  obtain ⟨r, _, hr⟩ := reindex_of_eventually he
  exact .of_rep (ha.reidx r) (hb.reidx r) (fun k x => (hr k ⟨x⟩).elim)
    (fun x => (h ⟨x⟩).elim)

theorem internalMap_iff {P Q : Obj.{0}} {f : P → Q} :
    InternalMap f ↔ Conjectures.Bsd.ShaInitialV2.W2.IsInternal f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, funext fun x => evalU_eq (P := P) (Q := Q) g x⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, funext fun x => (evalU_eq g x).symm⟩

theorem InternalMap.patch {I : Obj.{0}} (p : IPred I) {x y z : I → B}
    (hx : InternalMap x) (hy : InternalMap y)
    (hl : ∀ i, Truth (ieval p i) → z i = x i)
    (hr : ∀ i, ¬ Truth (ieval p i) → z i = y i) : InternalMap z := by
  classical
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  obtain ⟨s, a, b, ha, hb⟩ := pair_rep_hy I B
  obtain ⟨r, pv, hp⟩ := (ha.arr (rep_std s Prop)).exists_rep p
  obtain ⟨t, fv, hf⟩ := ((ha.arrU hb).reidx r).exists_rep f
  obtain ⟨q, gv, hg⟩ := (((ha.arrU hb).reidx r).reidx t).exists_rep g
  have hi := ((ha.reidx r).reidx t).reidx q
  have hj := ((hb.reidx r).reidx t).reidx q
  refine InternalMap.of_rep hi hj
    (fun k u => if pv (t (q k)) u then fv (q k) u else gv k u) ?_
  intro i e iv he
  have hp' := Rep.eval (hi.reidx e) (rep_std e.stage Prop) (((hp.reidx t).reidx q).reidx e) he
  by_cases h : Truth (ieval p i)
  · rw [hl i h]
    refine (Rep.evalU (hi.reidx e) (hj.reidx e) ((hf.reidx q).reidx e) he).trans
      (pay_eq.mpr ?_)
    exact ((rep_truth hp').mp h).mono fun _ hk => (if_pos hk).symm
  · rw [hr i h]
    refine (Rep.evalU (hi.reidx e) (hj.reidx e) (hg.reidx e) he).trans (pay_eq.mpr ?_)
    exact ((Transfer.tr_not _ _ (rep_truth hp')).mp h).mono fun _ hk => (if_neg hk).symm

end Conjectures.Bsd.ShaAvArenaV2.NSA
