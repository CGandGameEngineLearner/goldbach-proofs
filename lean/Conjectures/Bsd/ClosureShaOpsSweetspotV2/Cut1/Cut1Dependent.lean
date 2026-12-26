import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1Box

/- Dependent arrows and their interpretation at a common stage.
   Adapted from openai/math, RankCircuits.NSA.Internal and InternalLaw
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit
universe u v
variable {A : Obj.{u}} {s : Stage} {α : Sample → Type u}
variable {B : ArrU A (fixed (Type v))} {β : ∀ k, α k → Type v}

private def decodeFamily (a : Type u) (b : D.{max u (v+1)}) : a → Type v := by
  classical
  exact if h : b.type = (a → Type v) then cast h b.val else fun _ => PUnit

private theorem decodeFamily_mk {a : Type u} (b : a → Type v) :
    decodeFamily a ⟨_,b⟩ = b := by simp [decodeFamily]

def DArr (B : ArrU A (fixed (Type v))) : Obj.{max u v} :=
  Obj.ofToken (G.map₂ (fun a b => ∀ x : a, decodeFamily.{u,v} a b x) A.token (payload B))

theorem Rep.darr (ha : Rep s A α) (hb : Rep s B β) :
    Rep s (DArr B) (fun k => ∀ a, β k a) := by
  apply rep_obj.mpr
  rw [DArr, Obj.token_ofToken, rep_obj.mp ha, show payload B = pay s β from hb]
  rw [pay, G.map₂_g]
  apply geq.mpr
  apply Filter.Eventually.of_forall
  intro k
  change (∀ a, decodeFamily.{u,v} (α k) ⟨_,β k⟩ a) = (∀ a, β k a)
  exact congrArg (fun F : α k → Type v => ∀ a, F a) (decodeFamily_mk (β k))

private def depD (t : Type u × D.{max u (v+1)}) (p : D.{max u v} × D.{u}) : D.{v} := by
  classical
  let b := decodeFamily.{u,v} t.1 t.2
  exact if hf : p.1.type = (∀ a, b a) then
    if hx : p.2.type = t.1 then ⟨_, (cast hf p.1.val) (cast hx p.2.val)⟩
    else ⟨PUnit, PUnit.unit⟩
  else ⟨PUnit, PUnit.unit⟩

private theorem depD_mk {a : Type u} {b : a → Type v} (f : ∀ i, b i) (x : a) :
    depD.{u,v} (a, ⟨_, b⟩) (⟨_,f⟩,⟨_,x⟩) = ⟨_,f x⟩ := by
  unfold depD
  dsimp only
  rw [decodeFamily_mk b]
  simp

private def depG (f : DArr B) (x : A) : G D.{v} :=
  G.map₂ depD.{u,v} (G.map₂ Prod.mk A.token (payload B))
    (G.map₂ Prod.mk (payload f) (payload x))

private theorem depG_rep {f : DArr B} {x : A} {fv : ∀ k a, β k a} {xv : ∀ k, α k}
    (ha : Rep s A α) (hb : Rep s B β) (hf : Rep s f fv) (hx : Rep s x xv) :
    depG f x = pay s (fun k => fv k (xv k)) := by
  unfold depG
  rw [rep_obj.mp ha, show payload B = pay s β from hb,
      show payload f = pay s fv from hf, show payload x = pay s xv from hx]
  exact geq.mpr (Filter.Eventually.of_forall fun k => depD_mk (fv k) (xv k))

private theorem depG_tok (f : DArr B) (x : A) : tok (depG f x) = Obj.token (evalU B x) := by
  obtain ⟨j, a, ha⟩ := exists_rep_hy A
  obtain ⟨r, b, hb⟩ := (ha.arrU (rep_std j (Type v))).exists_rep B
  obtain ⟨t, fv, hf⟩ := ((ha.reidx r).darr hb).exists_rep f
  obtain ⟨q, xv, hx⟩ := ((ha.reidx r).reidx t).exists_rep x
  have hA := ((ha.reidx r).reidx t).reidx q
  have hB := (hb.reidx t).reidx q
  rw [depG_rep hA hB (hf.reidx q) hx, tok_pay]
  exact (rep_obj.mp (Rep.evalU hA (rep_std q.stage (Type v)) hB hx)).symm

def deval (f : DArr B) (x : A) : evalU B x :=
  fromPayload _ (depG f x) (depG_tok f x)

instance : CoeFun (DArr B).El (fun _ => ∀ a : A, Obj.El (evalU B a)) := ⟨deval⟩

theorem Rep.deval {f : DArr B} {x : A} {fv : ∀ k a, β k a} {xv : ∀ k, α k}
    (ha : Rep s A α) (hb : Rep s B β) (hf : Rep s f fv) (hx : Rep s x xv) :
    Rep s (NSA.deval f x) (fun k => fv k (xv k)) :=
  (payload_fromPayload _ _ _).trans (depG_rep ha hb hf hx)

theorem darr_ext {f g : DArr B} (h : ∀ x : A, deval f x = deval g x) : f = g := by
  obtain ⟨j, a, ha⟩ := exists_rep_hy A
  obtain ⟨r, b, hb⟩ := (ha.arrU (rep_std j (Type v))).exists_rep B
  obtain ⟨t, fv, hf⟩ := ((ha.reidx r).darr hb).exists_rep f
  obtain ⟨q, gv, hg⟩ := (((ha.reidx r).darr hb).reidx t).exists_rep g
  have hA := ((ha.reidx r).reidx t).reidx q
  have hB := (hb.reidx t).reidx q
  have he := Transfer.tr_all A _ (fun x => deval f x = deval g x)
    (fun k x => fv (q k) x = gv k x) hA
    (fun x e xv hx => (Rep.deval (hA.reidx e) (hB.reidx e) ((hf.reidx q).reidx e) hx).eq_iff
      (Rep.deval (hA.reidx e) (hB.reidx e) (hg.reidx e) hx))
  exact ((hf.reidx q).eq_iff hg).mpr ((he.mp h).mono fun _ e => funext e)

theorem exists_darr_of_box {x : ∀ a : A, Obj.El (evalU B a)}
    (h : InternalMap (fun a => ibox (x a))) :
    ∃ g : DArr B, x = deval g := by
  obtain ⟨j, a, ha⟩ := exists_rep_hy A
  obtain ⟨r, b, hb⟩ := (ha.arrU (rep_std j (Type v))).exists_rep B
  obtain ⟨t, fv, hf⟩ := unbox_family (B := evalU B) (x := x) (ha.reidx r) b
    (fun _ e _ he => Rep.evalU ((ha.reidx r).reidx e) (rep_std e.stage (Type v))
      (hb.reidx e) he) h
  have hA := (ha.reidx r).reidx t
  have hB := hb.reidx t
  obtain ⟨g, hg⟩ := (hA.darr hB).exists_represented fv
  refine ⟨g, funext fun y => ?_⟩
  obtain ⟨e, yv, hy⟩ := hA.exists_rep y
  exact (hf y e yv hy).unique (Rep.deval (hA.reidx e) (hB.reidx e) (hg.reidx e) hy)

end Conjectures.Bsd.ShaAvArenaV2.NSA
