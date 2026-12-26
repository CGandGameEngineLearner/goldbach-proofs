import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1Internal

/- Internal subtypes over the existing arena predicates. Adapted from
   openai/math, RankCircuits.NSA.Internal
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit
variable {A : Obj.{0}} {p : IPred A} {j : Stage}
variable {α : Sample → Type} {pv : ∀ k, α k → Prop}

private def predicateD (a : Type) (d : D.{0}) : a → Prop := by
  classical
  exact if h : d.type = (a → Prop) then cast h d.val else fun _ => False

private theorem predicateD_mk {a : Type} (f : a → Prop) :
    predicateD a ⟨_,f⟩ = f := by simp [predicateD]

def ISub (p : IPred A) : Obj.{0} :=
  Obj.ofToken (G.map₂ (fun a d => Subtype (predicateD a d)) A.token (payload p))

theorem Rep.subtype (ha : Rep j A α) (hp : Rep j p pv) :
    Rep j (ISub p) (fun k => Subtype (pv k)) := by
  apply rep_obj.mpr
  rw [ISub, Obj.token_ofToken, rep_obj.mp ha, show payload p = pay j pv from hp, pay, G.map₂_g]
  exact geq.mpr (Filter.Eventually.of_forall fun k => congrArg Subtype (predicateD_mk (pv k)))

instance [h : HFinite A] (p : IPred A) : HFinite (ISub p) := by
  obtain ⟨s, a, ha⟩ := exists_rep_hy A
  obtain ⟨r, f, hf⟩ := (ha.arr (rep_std s Prop)).exists_rep p
  refine ⟨((ha.reidx r).subtype hf).finite.mpr (((ha.reidx r).finite.mp h.out).mono ?_)⟩
  intro k hk
  infer_instance

private def valD (t : Type × D.{0}) (x : D.{0}) : D.{0} := by
  classical
  exact if h : x.type = Subtype (predicateD t.1 t.2) then ⟨t.1, (cast h x.val).val⟩
    else ⟨Unit, ()⟩

private theorem valD_mk {a : Type} (f : a → Prop) (x : Subtype f) :
    valD (a, ⟨_,f⟩) ⟨_,x⟩ = ⟨_,x.val⟩ := by
  unfold valD
  dsimp only
  rw [predicateD_mk f]
  simp

private def valG (x : ISub p) : G D.{0} :=
  G.map₂ valD (G.map₂ Prod.mk A.token (payload p)) (payload x)

private theorem valG_rep {x : ISub p} {xv : ∀ k, Subtype (pv k)}
    (ha : Rep j A α) (hp : Rep j p pv) (hx : Rep j x xv) :
    valG x = pay j (fun k => (xv k).val) := by
  unfold valG
  rw [rep_obj.mp ha, show payload p = pay j pv from hp, show payload x = pay j xv from hx]
  exact geq.mpr (Filter.Eventually.of_forall fun k => valD_mk (pv k) (xv k))

private theorem valG_tok (x : ISub p) : tok (valG x) = A.token := by
  obtain ⟨s,a,ha⟩ := exists_rep_hy A
  obtain ⟨r,f,hf⟩ := (ha.arr (rep_std s Prop)).exists_rep p
  obtain ⟨t,xv,hx⟩ := ((ha.reidx r).subtype hf).exists_rep x
  have hi := (ha.reidx r).reidx t
  rw [valG_rep hi (hf.reidx t) hx, tok_pay, rep_obj.mp hi]

def ival (x : ISub p) : A := fromPayload A (valG x) (valG_tok x)

theorem Rep.ival {x : ISub p} {xv : ∀ k, Subtype (pv k)}
    (ha : Rep j A α) (hp : Rep j p pv) (hx : Rep j x xv) :
    Rep j (NSA.ival x) (fun k => (xv k).val) :=
  (payload_fromPayload _ _ _).trans (valG_rep ha hp hx)

theorem ival_mem (x : ISub p) : ival x ∈ p := by
  obtain ⟨s,a,ha⟩ := exists_rep_hy A
  obtain ⟨r,f,hf⟩ := (ha.arr (rep_std s Prop)).exists_rep p
  obtain ⟨t,xv,hx⟩ := ((ha.reidx r).subtype hf).exists_rep x
  have hi := (ha.reidx r).reidx t
  have hp := hf.reidx t
  exact (rep_truth (Rep.eval hi (rep_std t.stage Prop) hp (hi.ival hp hx))).mpr
    (Filter.Eventually.of_forall fun k => (xv k).property)

theorem ival_inj {x y : ISub p} (e : ival x = ival y) : x = y := by
  obtain ⟨s,a,ha⟩ := exists_rep_hy A
  obtain ⟨r,f,hf⟩ := (ha.arr (rep_std s Prop)).exists_rep p
  obtain ⟨t,xv,hx⟩ := ((ha.reidx r).subtype hf).exists_rep x
  obtain ⟨q,yv,hy⟩ := (((ha.reidx r).subtype hf).reidx t).exists_rep y
  have hi := ((ha.reidx r).reidx t).reidx q
  have hp := (hf.reidx t).reidx q
  have eq := ((hi.ival hp (hx.reidx q)).eq_iff (hi.ival hp hy)).mp e
  exact ((hx.reidx q).eq_iff hy).mpr (eq.mono fun _ h => Subtype.ext h)

theorem exists_ival (x : A) (h : x ∈ p) : ∃ y : ISub p, ival y = x := by
  obtain ⟨s,a,ha⟩ := exists_rep_hy A
  obtain ⟨r,f,hf⟩ := (ha.arr (rep_std s Prop)).exists_rep p
  obtain ⟨t,xv,hx⟩ := (ha.reidx r).exists_rep x
  have hi := (ha.reidx r).reidx t
  have hp := hf.reidx t
  have hev := (rep_truth (Rep.eval hi (rep_std t.stage Prop) hp hx)).mp h
  obtain ⟨q,_,hq⟩ := reindex_of_eventually hev
  obtain ⟨y,hy⟩ := ((hi.subtype hp).reidx q).exists_represented
    (fun k => ⟨xv (q k), hq k⟩)
  exact ⟨y, (Rep.ival (hi.reidx q) (hp.reidx q) hy).unique (hx.reidx q)⟩

def isub (x : A) (h : x ∈ p) : ISub p := (exists_ival x h).choose

@[simp] theorem ival_isub (x : A) (h : x ∈ p) : ival (isub x h) = x :=
  (exists_ival x h).choose_spec

def subEquiv (p : IPred A) : {x : A // x ∈ p} ≃ (ISub p).El where
  toFun x := isub _ x.2
  invFun y := ⟨_, ival_mem y⟩
  left_inv _ := Subtype.ext (ival_isub ..)
  right_inv _ := ival_inj (ival_isub ..)

end Conjectures.Bsd.ShaAvArenaV2.NSA
