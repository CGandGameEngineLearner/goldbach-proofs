import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue

/-!
Wave 2 (part 2/4) of verbatim `OAI` signature port `ClosureShaInitialV2`
(carrier prime 619):
- `NSA.{IsInternal,icomp,underN,Testable,Probe,Space,Law,Plot,Legal,AllLegal}`
- `NSA.{hrealSpace,scaleRSpace,OnKernel,Petit,Boxed,RSpace,RLaw,Richly}`
- `NSA.{TokenRack,Stocked,TokenMint,Minted,Detectable}`
- `NSA.Oracle.{Ticket,World,Reader,Form,Supports,width,precision,ceiling,Low,Thin,Worlds,Read,Menu,Fits,Box,Wins,Observer,Spec,Ready,Eye,has,master,spec,Site,Guarded,Safe,Offers}`
- `NSA.{Reward,Penalty,TwoWay,Global}`

Defeq-anchored directly onto `W1` / `W2a` (`ShaAvArenaV2.NSA`).
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/NSA/{Horizon,Law,Legal,ResidueLaw}.lean
- OAI/NumberTheory/RankCircuits/Rich/{Petit,Space,Tokens}.lean
- OAI/NumberTheory/RankCircuits/Flags/Covered.lean
- OAI/NumberTheory/EllipticRank/Oracle/{Spec,Fallback,Defs}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2

universe u v w

open Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
private abbrev Scale := W1.Scale
private abbrev Grow := @W1.Grow
private abbrev Much := @W1.Much
private abbrev horizonN := W1.horizonN
private abbrev horizonH := W1.horizonH

/-! ## 1. Internal Composition, Testable Indices, and Plot Spaces -/

/-- Representable by an internal function (verbatim `NSA.IsInternal`). -/
def IsInternal {A B : Obj.{0}} (f : A → B) : Prop :=
  ∃ g : Arr A B, f = g

/-- Composition of internal arrows (`NSA.icomp`). -/
def icomp {A B C : Obj.{0}} (g : Arr B C) (f : Arr A B) : Arr A C := by
  classical
  let s1 := obj_pair_tok A B
  let j1 := s1.choose
  let α := s1.choose_spec.choose
  let β := s1.choose_spec.choose_spec.choose
  have hA1 : A.token = GermKit.g j1 α := s1.choose_spec.choose_spec.choose_spec.1
  have hB1 : B.token = GermKit.g j1 β := s1.choose_spec.choose_spec.choose_spec.2
  let s2 := obj_single_tok C
  let j2 := s2.choose
  let γ := s2.choose_spec.choose
  have hC2 : C.token = GermKit.g j2 γ := s2.choose_spec.choose_spec
  let j := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hA : A.token = GermKit.g j (fun k => α (r1 k)) := hA1.trans (GermKit.g_reidx r1 α).symm
  have hB : B.token = GermKit.g j (fun k => β (r1 k)) := hB1.trans (GermKit.g_reidx r1 β).symm
  have hC : C.token = GermKit.g j (fun k => γ (r2 k)) := hC2.trans (GermKit.g_reidx r2 γ).symm
  have hF : (Arr A B).token = GermKit.g j (fun k => α (r1 k) → β (r1 k)) := by
    rw [Arr, obj₂, Obj.token_ofToken, hA, hB]; rfl
  have hG : (Arr B C).token = GermKit.g j (fun k => β (r1 k) → γ (r2 k)) := by
    rw [Arr, obj₂, Obj.token_ofToken, hB, hC]; rfl
  have hAC : (Arr A C).token = GermKit.g j (fun k => α (r1 k) → γ (r2 k)) := by
    rw [Arr, obj₂, Obj.token_ofToken, hA, hC]; rfl
  let pf := GermKit.exists_pay ((tok_payload f).trans hF)
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  let pg := GermKit.exists_pay ((tok_payload g).trans (hG.trans (GermKit.g_reidx rf _).symm))
  let rg := pg.choose
  let gv := pg.choose_spec.choose
  let d := GermKit.pay rg.stage (fun k => (gv k) ∘ (fv (rg k)))
  have hd : GermKit.tok d = (Arr A C).token :=
    (GermKit.tok_pay rg.stage _).trans (by
      change GermKit.g rg.stage (fun k => α (r1 (rf (rg k))) → γ (r2 (rf (rg k)))) = (Arr A C).token
      rw [GermKit.g_reidx rg (fun k => α (r1 (rf k)) → γ (r2 (rf k))),
          GermKit.g_reidx rf (fun k => α (r1 k) → γ (r2 k)), hAC])
  exact fromPayload (Arr A C) d hd

/-- Internal identity arrow (`NSA.iid`). -/
def iid (A : Obj.{0}) : Arr A A := by
  classical
  let s := obj_single_tok A
  let j := s.choose
  let α := s.choose_spec.choose
  have hA : A.token = GermKit.g j α := s.choose_spec.choose_spec
  have hAA : (Arr A A).token = GermKit.g j (fun k => α k → α k) := by
    rw [Arr, obj₂, Obj.token_ofToken, hA]; rfl
  exact fromPayload (Arr A A) (GermKit.pay j (fun k => fun x : α k => x))
    ((GermKit.tok_pay j _).trans hAA.symm)

/-- Internal constant arrow (`NSA.iconst`). -/
def iconst (A : Obj.{0}) {B : Obj.{0}} (b : B) : Arr A B := by
  classical
  let s1 := obj_single_tok A
  let j1 := s1.choose
  let α := s1.choose_spec.choose
  have hA1 : A.token = GermKit.g j1 α := s1.choose_spec.choose_spec
  let s2 := obj_single_tok B
  let j2 := s2.choose
  let β := s2.choose_spec.choose
  have hB2 : B.token = GermKit.g j2 β := s2.choose_spec.choose_spec
  let j := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hA : A.token = GermKit.g j (fun k => α (r1 k)) := hA1.trans (GermKit.g_reidx r1 α).symm
  have hB : B.token = GermKit.g j (fun k => β (r2 k)) := hB2.trans (GermKit.g_reidx r2 β).symm
  have hAB : (Arr A B).token = GermKit.g j (fun k => α (r1 k) → β (r2 k)) := by
    rw [Arr, obj₂, Obj.token_ofToken, hA, hB]; rfl
  let pb := GermKit.exists_pay ((tok_payload b).trans hB)
  let rb := pb.choose
  let bv := pb.choose_spec.choose
  let d := GermKit.pay rb.stage (fun k => fun _ : α (r1 (rb k)) => bv k)
  have hd : GermKit.tok d = (Arr A B).token :=
    (GermKit.tok_pay rb.stage _).trans (by
      change GermKit.g rb.stage (fun k => α (r1 (rb k)) → β (r2 (rb k))) = (Arr A B).token
      rw [GermKit.g_reidx rb (fun k => α (r1 k) → β (r2 k)), hAB])
  exact fromPayload (Arr A B) d hd

/-- Bounded power test against the horizon (verbatim `NSA.underN`). -/
def underN (δ b : Hy ℕ) (n : ℕ) : Prop :=
  b ≤ δ ^ n

/-- Hyperfinite object of cardinality polynomial in `horizonN` (verbatim `NSA.Testable`). -/
class Testable (A : Obj.{0}) : Prop where
  finite : IsHFinite A
  card : ∃ n : ℕ, underN horizonN (hcard A) n

/-- Plot index: testable internal type (verbatim `NSA.Probe`). -/
structure Probe where
  obj : Obj.{0}
  test : Testable obj

instance : Coe Probe Obj.{0} := ⟨Probe.obj⟩
instance : CoeSort Probe Type := ⟨fun I => I.obj.El⟩

/-- Plot space (verbatim `NSA.Space`). -/
structure Space where
  Carrier : Type u
  plot {I : Probe} : (I → Carrier) → Prop
  empty {I : Probe} (h : ¬ Nonempty I) (x : I → Carrier) : plot x
  reindex {I J : Probe} {x : I → Carrier} (h : plot x)
    (r : Arr J.obj I.obj) : plot (fun j => x (ieval r j))
  patch {I : Probe} (p : IPred I.obj) {x y z : I → Carrier}
    (hx : plot x) (hy : plot y)
    (hl : ∀ i, Truth (ieval p i) → z i = x i)
    (hr : ∀ i, ¬ Truth (ieval p i) → z i = y i) : plot z

instance : CoeSort Space.{u} (Type u) := ⟨Space.Carrier⟩

/-- Plot semantics on `α` via map into a space (verbatim `NSA.Law`). -/
class Law (α : Sort u) (S : outParam Space.{v}) where
  code : α → S

def Plot {I : Probe} {α : I → Sort u} {S : Space.{v}} [∀ i, Law (α i) S]
    (x : ∀ i, α i) : Prop := S.plot (fun i => Law.code (x i))

def Legal {α : Sort u} {S : Space.{v}} [Law α S] (x : α) : Prop :=
  ∀ (I : Probe), Plot (fun _ : I => x)

class AllLegal (α : Sort u) {S : Space.{v}} [Law α S] : Prop where
  legal_all : ∀ x : α, Legal x

private theorem payload_fromPayload {I : Obj.{0}} (d : GermKit.G GermKit.D.{0})
    (hd : GermKit.tok d = I.token) :
    payload (fromPayload I d hd) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, hd⟩)

private theorem reidx_mono {j : Stage} (r : Reidx j) {p : Sample → Prop}
    (hp : ∀ᶠ k in base j, p k) : ∀ᶠ k in base r.stage, p (r k) := by
  change ∀ᶠ w in full, p (trim j w) at hp
  change ∀ᶠ w in full, p (r (trim r.stage w))
  refine (hp.and r.eqv).mono fun w ⟨hw, he⟩ => ?_
  have he' : r (trim r.stage w) = trim j w := he
  rw [he']; exact hw

private theorem reidx_agree {j : Stage} (r1 r2 : Reidx j) {m : Stage}
    (q1 : Reidx r1.stage) (q2 : Reidx r2.stage)
    (h1 : q1.stage = m) (h2 : q2.stage = m) :
    ∀ᶠ k in base m, r1 (q1 k) = r2 (q2 k) := by
  let c1 : Reidx j := ⟨m, fun k => r1 (q1 k), r1.le.trans (h1 ▸ q1.le),
    by cases h1; exact (r1.comp q1).eqv⟩
  let c2 : Reidx j := ⟨m, fun k => r2 (q2 k), r2.le.trans (h2 ▸ q2.le),
    by cases h2; exact (r2.comp q2).eqv⟩
  change ∀ᶠ w in full, c1.run (trim m w) = c2.run (trim m w)
  exact (c1.eqv.and c2.eqv).mono fun w ⟨hw1, hw2⟩ => hw1.trans hw2.symm

private theorem reidx_stage_agree {j k : Stage} (r1 : Reidx j) (r2 : Reidx k)
    (heq : r1.stage = r2.stage) {m : Stage} (q1 : Reidx r1.stage) (q2 : Reidx r2.stage)
    (h1 : q1.stage = m) (h2 : q2.stage = m) :
    ∀ᶠ s in base m, q1 s = q2 s := by
  change ∀ᶠ w in full, q1 (trim m w) = q2 (trim m w)
  have e1 : (q1.run ∘ trim m) =ᶠ[full] trim r1.stage := by cases h1; exact q1.eqv
  have e2 : (q2.run ∘ trim m) =ᶠ[full] trim r1.stage := by
    have hq2 : (q2.run ∘ trim m) =ᶠ[full] trim r2.stage := by cases h2; exact q2.eqv
    rw [heq]; exact hq2
  exact (e1.and e2).mono fun w ⟨hw1, hw2⟩ => hw1.trans hw2.symm

private theorem ieval_spec {A B : Obj.{0}} (f : Arr A B) (x : A)
    {j : Stage} {α β : Sample → Type}
    (hA : A.token = GermKit.g j α) (hB : B.token = GermKit.g j β)
    {rf : Reidx j} {fv : ∀ k, α (rf k) → β (rf k)}
    (hf : payload f = GermKit.pay rf.stage fv)
    {rx : Reidx rf.stage} {xv : ∀ k, α (rf (rx k))}
    (hx : payload x = GermKit.pay rx.stage xv) :
    payload (ieval f x) = GermKit.pay rx.stage (fun k => fv (rx k) (xv k)) := by
  classical
  dsimp only [ieval]
  rw [payload_fromPayload]
  let pt := obj_pair_tok A B
  let j0 := pt.choose
  let α0 := pt.choose_spec.choose
  let β0 := pt.choose_spec.choose_spec.choose
  have hA0 : A.token = GermKit.g j0 α0 := pt.choose_spec.choose_spec.choose_spec.1
  have hB0 : B.token = GermKit.g j0 β0 := pt.choose_spec.choose_spec.choose_spec.2
  have hF0 : (Arr A B).token = GermKit.g j0 (fun i => α0 i → β0 i) := by
    rw [Arr, obj₂, Obj.token_ofToken, hA0, hB0]; rfl
  let pf := GermKit.exists_pay ((tok_payload f).trans hF0)
  let rf0 := pf.choose
  let fv0 := pf.choose_spec.choose
  have hf0 : GermKit.pay rf0.stage fv0 = payload f := pf.choose_spec.choose_spec
  let px := GermKit.exists_pay ((tok_payload x).trans (hA0.trans (GermKit.g_reidx rf0 α0).symm))
  let rx0 := px.choose
  let xv0 := px.choose_spec.choose
  have hx0 : GermKit.pay rx0.stage xv0 = payload x := px.choose_spec.choose_spec
  let m := rx0.stage.joint rx.stage
  let q0 : Reidx rx0.stage := Reidx.grow (Stage.le_joint_left rx0.stage rx.stage)
  let q : Reidx rx.stage := Reidx.grow (Stage.le_joint_right rx0.stage rx.stage)
  have hα_eq : (fun k => α0 (rf0 (rx0 (q0 k)))) =ᶠ[base m] (fun k => α (rf (rx (q k)))) := by
    have ht : GermKit.g m (fun k => α0 (rf0 (rx0 (q0 k)))) = GermKit.g m (fun k => α (rf (rx (q k)))) := by
      calc GermKit.g m (fun k => α0 (rf0 (rx0 (q0 k))))
          = GermKit.g q0.stage (fun k => α0 (rf0 (rx0 (q0 k)))) := rfl
        _ = GermKit.g rx0.stage (fun k => α0 (rf0 (rx0 k))) :=
            GermKit.g_reidx q0 (fun k => α0 (rf0 (rx0 k)))
        _ = GermKit.g rf0.stage (fun k => α0 (rf0 k)) :=
            GermKit.g_reidx rx0 (fun k => α0 (rf0 k))
        _ = GermKit.g j0 α0 := GermKit.g_reidx rf0 α0
        _ = A.token := hA0.symm
        _ = GermKit.g j α := hA
        _ = GermKit.g rf.stage (fun k => α (rf k)) := (GermKit.g_reidx rf α).symm
        _ = GermKit.g rx.stage (fun k => α (rf (rx k))) :=
            (GermKit.g_reidx rx (fun k => α (rf k))).symm
        _ = GermKit.g q.stage (fun k => α (rf (rx (q k)))) :=
            (GermKit.g_reidx q (fun k => α (rf (rx k)))).symm
        _ = GermKit.g m (fun k => α (rf (rx (q k)))) := rfl
    exact GermKit.geq.mp ht
  have hβ_eq : (fun k => β0 (rf0 (rx0 (q0 k)))) =ᶠ[base m] (fun k => β (rf (rx (q k)))) := by
    have ht : GermKit.g m (fun k => β0 (rf0 (rx0 (q0 k)))) = GermKit.g m (fun k => β (rf (rx (q k)))) := by
      calc GermKit.g m (fun k => β0 (rf0 (rx0 (q0 k))))
          = GermKit.g q0.stage (fun k => β0 (rf0 (rx0 (q0 k)))) := rfl
        _ = GermKit.g rx0.stage (fun k => β0 (rf0 (rx0 k))) :=
            GermKit.g_reidx q0 (fun k => β0 (rf0 (rx0 k)))
        _ = GermKit.g rf0.stage (fun k => β0 (rf0 k)) :=
            GermKit.g_reidx rx0 (fun k => β0 (rf0 k))
        _ = GermKit.g j0 β0 := GermKit.g_reidx rf0 β0
        _ = B.token := hB0.symm
        _ = GermKit.g j β := hB
        _ = GermKit.g rf.stage (fun k => β (rf k)) := (GermKit.g_reidx rf β).symm
        _ = GermKit.g rx.stage (fun k => β (rf (rx k))) :=
            (GermKit.g_reidx rx (fun k => β (rf k))).symm
        _ = GermKit.g q.stage (fun k => β (rf (rx (q k)))) :=
            (GermKit.g_reidx q (fun k => β (rf (rx k)))).symm
        _ = GermKit.g m (fun k => β (rf (rx (q k)))) := rfl
    exact GermKit.geq.mp ht
  have hf_eq : (fun k => (⟨α0 (rf0 (rx0 (q0 k))) → β0 (rf0 (rx0 (q0 k))), fv0 (rx0 (q0 k))⟩ : GermKit.D))
      =ᶠ[base m] (fun k => ⟨α (rf (rx (q k))) → β (rf (rx (q k))), fv (rx (q k))⟩) := by
    have ht : GermKit.pay m (fun k => fv0 (rx0 (q0 k))) = GermKit.pay m (fun k => fv (rx (q k))) := by
      calc GermKit.pay m (fun k => fv0 (rx0 (q0 k)))
          = GermKit.pay q0.stage (fun k => fv0 (rx0 (q0 k))) := rfl
        _ = GermKit.pay rx0.stage (fun k => fv0 (rx0 k)) :=
            GermKit.pay_reidx q0 (fun k => fv0 (rx0 k))
        _ = GermKit.pay rf0.stage fv0 := GermKit.pay_reidx rx0 fv0
        _ = payload f := hf0
        _ = GermKit.pay rf.stage fv := hf
        _ = GermKit.pay rx.stage (fun k => fv (rx k)) := (GermKit.pay_reidx rx fv).symm
        _ = GermKit.pay q.stage (fun k => fv (rx (q k))) :=
            (GermKit.pay_reidx q (fun k => fv (rx k))).symm
        _ = GermKit.pay m (fun k => fv (rx (q k))) := rfl
    exact GermKit.geq.mp ht
  have hx_eq : (fun k => (⟨α0 (rf0 (rx0 (q0 k))), xv0 (q0 k)⟩ : GermKit.D))
      =ᶠ[base m] (fun k => ⟨α (rf (rx (q k))), xv (q k)⟩) := by
    have ht : GermKit.pay m (fun k => xv0 (q0 k)) = GermKit.pay m (fun k => xv (q k)) := by
      calc GermKit.pay m (fun k => xv0 (q0 k))
          = GermKit.pay q0.stage (fun k => xv0 (q0 k)) := rfl
        _ = GermKit.pay rx0.stage xv0 := GermKit.pay_reidx q0 xv0
        _ = payload x := hx0
        _ = GermKit.pay rx.stage xv := hx
        _ = GermKit.pay q.stage (fun k => xv (q k)) := (GermKit.pay_reidx q xv).symm
        _ = GermKit.pay m (fun k => xv (q k)) := rfl
    exact GermKit.geq.mp ht
  change GermKit.pay rx0.stage (fun k => fv0 (rx0 k) (xv0 k)) = _
  rw [← GermKit.pay_reidx q0, ← GermKit.pay_reidx q]
  apply GermKit.geq.mpr
  refine ((hα_eq.and hβ_eq).and (hf_eq.and hx_eq)).mono fun k ⟨⟨hαk, hβk⟩, hfk, hxk⟩ => ?_
  have hd_app : ∀ {A1 B1 A2 B2 : Type} {f1 : A1 → B1} {f2 : A2 → B2} {a1 : A1} {a2 : A2},
      A1 = A2 → B1 = B2 →
      (⟨A1 → B1, f1⟩ : GermKit.D) = ⟨A2 → B2, f2⟩ →
      (⟨A1, a1⟩ : GermKit.D) = ⟨A2, a2⟩ →
      (⟨B1, f1 a1⟩ : GermKit.D) = ⟨B2, f2 a2⟩ := by
    rintro A1 B1 _ _ f1 f2 a1 a2 rfl rfl h1 h2
    have hf' : f1 = f2 := GermKit.dyn_inj h1
    have ha' : a1 = a2 := GermKit.dyn_inj h2
    rw [hf', ha']
  exact hd_app hαk hβk hfk hxk

private theorem hreal_payload_eq {x y : HReal} :
    payload x = payload y ↔ x = y :=
  ⟨fun h => payload_inj h, fun h => congrArg payload h⟩

private theorem ieval_icomp {A B C : Obj.{0}} (g : Arr B C) (f : Arr A B) (a : A) :
    ieval (icomp g f) a = ieval g (ieval f a) := by
  classical
  let s1 := obj_pair_tok A B
  let j1 := s1.choose
  let α := s1.choose_spec.choose
  let β := s1.choose_spec.choose_spec.choose
  have hA1 : A.token = GermKit.g j1 α := s1.choose_spec.choose_spec.choose_spec.1
  have hB1 : B.token = GermKit.g j1 β := s1.choose_spec.choose_spec.choose_spec.2
  let s2 := obj_single_tok C
  let j2 := s2.choose
  let γ := s2.choose_spec.choose
  have hC2 : C.token = GermKit.g j2 γ := s2.choose_spec.choose_spec
  let j := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hA : A.token = GermKit.g j (fun k => α (r1 k)) := hA1.trans (GermKit.g_reidx r1 α).symm
  have hB : B.token = GermKit.g j (fun k => β (r1 k)) := hB1.trans (GermKit.g_reidx r1 β).symm
  have hC : C.token = GermKit.g j (fun k => γ (r2 k)) := hC2.trans (GermKit.g_reidx r2 γ).symm
  have hF : (Arr A B).token = GermKit.g j (fun k => α (r1 k) → β (r1 k)) := by
    rw [Arr, obj₂, Obj.token_ofToken, hA, hB]; rfl
  have hG : (Arr B C).token = GermKit.g j (fun k => β (r1 k) → γ (r2 k)) := by
    rw [Arr, obj₂, Obj.token_ofToken, hB, hC]; rfl
  let pf := GermKit.exists_pay ((tok_payload f).trans hF)
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  have hf : payload f = GermKit.pay rf.stage fv := pf.choose_spec.choose_spec.symm
  let pg := GermKit.exists_pay ((tok_payload g).trans (hG.trans (GermKit.g_reidx rf _).symm))
  let rg := pg.choose
  let gv := pg.choose_spec.choose
  have hg : payload g = GermKit.pay rg.stage gv := pg.choose_spec.choose_spec.symm
  have hfg : payload (icomp g f) = GermKit.pay rg.stage (fun k => (gv k) ∘ (fv (rg k))) := by
    dsimp only [icomp]; exact payload_fromPayload _ _
  let pa := GermKit.exists_pay ((tok_payload a).trans
    (hA.trans (GermKit.g_reidx (rf.comp rg) _).symm))
  let ra := pa.choose
  let av := pa.choose_spec.choose
  have ha : payload a = GermKit.pay ra.stage av := pa.choose_spec.choose_spec.symm
  apply payload_inj
  have h1 := ieval_spec (icomp g f) a hA hC hfg (rx := ra) ha
  have h2 := ieval_spec f a hA hB hf (rx := rg.comp ra) ha
  have h3 := ieval_spec g (ieval f a)
    (hB.trans (GermKit.g_reidx rf _).symm)
    (hC.trans (GermKit.g_reidx rf _).symm)
    hg (rx := ra) h2
  exact h1.trans h3.symm

private theorem truth_iff_eventually {j : Stage} (fp : Sample → Prop) :
    Truth (germ j fp) ↔ ∀ᶠ k in base j, fp k := by
  have he : germEquiv Prop (germ j fp) = GermKit.g j fp := (germEquiv Prop).apply_symm_apply _
  have h1 : (Truth (germ j fp)) ↔ GermKit.g j fp = GermKit.gc Prop True := by
    constructor
    · intro h; exact Subtype.ext (by rwa [← he])
    · intro h; change (germEquiv Prop (germ j fp)).1 = _; rw [he, h]
  have hconst : GermKit.gc Prop True = GermKit.g j (fun _ => True) := by
    have hgc : germEquiv Prop (std True) = GermKit.gc Prop True := rfl
    rw [← hgc, ← germ_const j True]
    exact (germEquiv Prop).apply_symm_apply _
  rw [h1, hconst]
  exact GermKit.geq.trans ⟨fun h => h.mono fun _ hk => Eq.mp hk.symm trivial,
    fun h => h.mono fun _ hk => propext ⟨fun _ => trivial, fun _ => hk⟩⟩

private theorem not_truth_iff_eventually {j : Stage} (fp : Sample → Prop) :
    ¬ Truth (germ j fp) ↔ ∀ᶠ k in base j, ¬ fp k := by
  rw [truth_iff_eventually]
  constructor
  · intro hn
    exact ((Ultrafilter.eventually_or (f := uf.map (trim j))).mp
      (Eventually.of_forall fun k => Classical.em (fp k))).resolve_left hn
  · intro hne hp
    exact (Filter.Eventually.exists (hp.and hne)).elim fun _ ⟨h1, h2⟩ => h2 h1

private theorem germ_eq_of_pay_fixed {α : Type} {x : fixed α} {j : Stage}
    {xv : Sample → α} (hx : payload x = GermKit.pay j xv) :
    (x : Hy α) = germ j xv := by
  apply (germEquiv α).injective
  rw [show germEquiv α (germ j xv) = GermKit.g j xv from (germEquiv α).apply_symm_apply _]
  apply (GermKit.payCEquiv α).injective
  apply Subtype.ext
  exact hx

private theorem pay_of_germ_fixed {α : Type} (x : fixed α) {j : Stage} {xv : Sample → α}
    (hx : (x : Hy α) = germ j xv) : payload x = GermKit.pay j xv := by
  change (GermKit.payCEquiv α (germEquiv α x)).1 = GermKit.pay j xv
  rw [hx, show germEquiv α (germ j xv) = GermKit.g j xv from (germEquiv α).apply_symm_apply _]
  rfl

private theorem first_le_stage (j : Stage) : Stage.first ≤ j :=
  ⟨fun x => ⟨Plane.trim .first x.head, 0⟩,
    Filter.Eventually.of_forall fun _ => by
      simp [trim, Stage.first, Stage.bare, Plane.trim, Plane.Stage.at, Plane.Stage.first]⟩

private theorem fixed_token (α : Type) (j : Stage) :
    (fixed α).token = GermKit.g j (fun _ => α) := by
  have h1 : (fixed α).token = GermKit.gc Type α := rfl
  rw [h1]
  have h2 : germEquiv Type (std α) = GermKit.gc Type α := rfl
  rw [← h2, ← germ_const j α]
  exact (germEquiv Type).apply_symm_apply _

/-- Internal plot space for `HReal` (`Hy ℝ`). -/
def hrealSpace : Space.{0} where
  Carrier := Hy ℝ
  plot {I} x := IsInternal (A := I.obj) (B := HReal) x
  empty {I} h x := by
    classical
    let s := obj_single_tok I.obj
    let j := s.choose
    let α := s.choose_spec.choose
    have hI : I.obj.token = GermKit.g j α := s.choose_spec.choose_spec
    have hR : HReal.token = GermKit.g j (fun _ => ℝ) := fixed_token ℝ j
    have hF : (Arr I.obj HReal).token = GermKit.g j (fun k => α k → ℝ) := by
      rw [Arr, obj₂, Obj.token_ofToken, hI, hR]; rfl
    refine ⟨fromPayload (Arr I.obj HReal) (GermKit.pay j (fun _ _ => (0 : ℝ)))
      ((GermKit.tok_pay j _).trans hF.symm), funext fun i => (h ⟨i⟩).elim⟩
  reindex {I J} {x} hx r := by
    obtain ⟨g, rfl⟩ := hx
    exact ⟨icomp g r, funext fun j => (ieval_icomp g r j).symm⟩
  patch {I} p {x y z} hx hy hl hr := by
    classical
    obtain ⟨gx, rfl⟩ := hx
    obtain ⟨gy, rfl⟩ := hy
    let s := obj_single_tok I.obj
    let j := s.choose
    let α := s.choose_spec.choose
    have hI : I.obj.token = GermKit.g j α := s.choose_spec.choose_spec
    have hR : HReal.token = GermKit.g j (fun _ => ℝ) := fixed_token ℝ j
    have hP0 : (fixed Prop).token = GermKit.g j (fun _ => Prop) := fixed_token Prop j
    have hF : (Arr I.obj HReal).token = GermKit.g j (fun k => α k → ℝ) := by
      rw [Arr, obj₂, Obj.token_ofToken, hI, hR]; rfl
    have hPF : (IPred I.obj).token = GermKit.g j (fun k => α k → Prop) := by
      rw [IPred, Arr, obj₂, Obj.token_ofToken, hI, hP0]; rfl
    let px := GermKit.exists_pay ((tok_payload gx).trans hF)
    let rx := px.choose
    let fx := px.choose_spec.choose
    have hgx : payload gx = GermKit.pay rx.stage fx := px.choose_spec.choose_spec.symm
    let py := GermKit.exists_pay ((tok_payload gy).trans hF)
    let ry := py.choose
    let fy := py.choose_spec.choose
    have hgy : payload gy = GermKit.pay ry.stage fy := py.choose_spec.choose_spec.symm
    let pp := GermKit.exists_pay ((tok_payload p).trans hPF)
    let rp := pp.choose
    let fp := pp.choose_spec.choose
    have hp : payload p = GermKit.pay rp.stage fp := pp.choose_spec.choose_spec.symm
    let m := rx.stage.joint (ry.stage.joint rp.stage)
    let qx := Reidx.grow (Stage.le_joint_left rx.stage (ry.stage.joint rp.stage))
    let qy := Reidx.grow ((Stage.le_joint_left ry.stage rp.stage).trans
      (Stage.le_joint_right rx.stage (ry.stage.joint rp.stage)))
    let qp := Reidx.grow ((Stage.le_joint_right ry.stage rp.stage).trans
      (Stage.le_joint_right rx.stage (ry.stage.joint rp.stage)))
    let fz : ∀ k, α (rx (qx k)) → ℝ := fun k a =>
      if (if h1 : α (rx (qx k)) = α (rp (qp k)) then fp (qp k) (cast h1 a) else False)
      then fx (qx k) a
      else if h2 : α (rx (qx k)) = α (ry (qy k)) then fy (qy k) (cast h2 a) else 0
    let gz : Arr I.obj HReal :=
      fromPayload (Arr I.obj HReal) (GermKit.pay m fz)
        ((GermKit.tok_pay m fz).trans (by
          change GermKit.g qx.stage (fun k => α (rx (qx k)) → ℝ) = (Arr I.obj HReal).token
          rw [GermKit.g_reidx qx (fun k => α (rx k) → ℝ),
              GermKit.g_reidx rx (fun k => α k → ℝ), hF]))
    refine ⟨gz, funext fun i => ?_⟩
    have hgz : payload gz = GermKit.pay m fz := payload_fromPayload _ _
    let pi := GermKit.exists_pay ((tok_payload i).trans
      (hI.trans (GermKit.g_reidx (rx.comp qx) α).symm))
    let ri := pi.choose
    let iv := pi.choose_spec.choose
    have hi : payload i = GermKit.pay ri.stage iv := pi.choose_spec.choose_spec.symm
    let piy := GermKit.exists_pay ((tok_payload i).trans
      (hI.trans (GermKit.g_reidx (ry.comp qy) α).symm))
    let riy := piy.choose
    let ivy := piy.choose_spec.choose
    have hiy : payload i = GermKit.pay riy.stage ivy := piy.choose_spec.choose_spec.symm
    let pip := GermKit.exists_pay ((tok_payload i).trans
      (hI.trans (GermKit.g_reidx (rp.comp qp) α).symm))
    let rip := pip.choose
    let ivp := pip.choose_spec.choose
    have hip : payload i = GermKit.pay rip.stage ivp := pip.choose_spec.choose_spec.symm
    let w := ri.stage.joint (riy.stage.joint rip.stage)
    let wi := Reidx.grow (Stage.le_joint_left ri.stage (riy.stage.joint rip.stage))
    let wy := Reidx.grow ((Stage.le_joint_left riy.stage rip.stage).trans
      (Stage.le_joint_right ri.stage (riy.stage.joint rip.stage)))
    let wp := Reidx.grow ((Stage.le_joint_right riy.stage rip.stage).trans
      (Stage.le_joint_right ri.stage (riy.stage.joint rip.stage)))
    have heq_y : (fun k => (⟨α (rx (qx (ri (wi k)))), iv (wi k)⟩ : GermKit.D))
        =ᶠ[base w] (fun k => ⟨α (ry (qy (riy (wy k)))), ivy (wy k)⟩) :=
      GermKit.geq.mp (calc
        GermKit.pay wi.stage (fun k => iv (wi k))
          = GermKit.pay ri.stage iv := GermKit.pay_reidx wi iv
        _ = payload i := hi.symm
        _ = GermKit.pay riy.stage ivy := hiy
        _ = GermKit.pay wy.stage (fun k => ivy (wy k)) := (GermKit.pay_reidx wy ivy).symm)
    have heq_p : (fun k => (⟨α (rx (qx (ri (wi k)))), iv (wi k)⟩ : GermKit.D))
        =ᶠ[base w] (fun k => ⟨α (rp (qp (rip (wp k)))), ivp (wp k)⟩) :=
      GermKit.geq.mp (calc
        GermKit.pay wi.stage (fun k => iv (wi k))
          = GermKit.pay ri.stage iv := GermKit.pay_reidx wi iv
        _ = payload i := hi.symm
        _ = GermKit.pay rip.stage ivp := hip
        _ = GermKit.pay wp.stage (fun k => ivp (wp k)) := (GermKit.pay_reidx wp ivp).symm)
    have hidx_p : ∀ᶠ k in base w, qp (ri (wi k)) = qp (rip (wp k)) :=
      (reidx_agree (m := w) ri rip wi wp rfl rfl).mono fun k hk => congrArg qp hk
    have hidx_y : ∀ᶠ k in base w, qy (ri (wi k)) = qy (riy (wy k)) :=
      (reidx_agree (m := w) ri riy wi wy rfl rfl).mono fun k hk => congrArg qy hk
    have hzi := ieval_spec gz i hI hR (rf := rx.comp qx) hgz (rx := ri) hi
    have hxi := ieval_spec gx i hI hR (rf := rx) hgx (rx := qx.comp ri) hi
    have hyi := ieval_spec gy i hI hR (rf := ry) hgy (rx := qy.comp riy) hiy
    have hpi := ieval_spec p i hI hP0 (rf := rp) hp (rx := qp.comp rip) hip
    have hht : Truth (ieval p i) ↔
        ∀ᶠ k in base w, fp (qp (rip (wp k))) (ivp (wp k)) := by
      have hg : (ieval p i : Hy Prop) = germ w (fun k => fp (qp (rip (wp k))) (ivp (wp k))) :=
        germ_eq_of_pay_fixed (hpi.trans (GermKit.pay_reidx wp _).symm)
      rw [hg, truth_iff_eventually]
    by_cases ht : Truth (ieval p i)
    · rw [hl i ht]
      apply payload_inj; rw [hxi, hzi]
      refine (GermKit.pay_reidx wi (fun k => fx ((qx.comp ri).run k) (iv k))).symm.trans
        (Eq.trans ?_ (GermKit.pay_reidx wi (fun k => fz (ri.run k) (iv k))))
      apply GermKit.geq.mpr
      refine (((hht.mp ht).and heq_p).and hidx_p).mono fun k ⟨⟨hpk, hek⟩, hp_idx⟩ => ?_
      have hek' := (GermKit.D.mk.injEq ..).mp hek
      apply (GermKit.D.mk.injEq ..).mpr
      refine ⟨rfl, ?_⟩
      have ht1 := hek'.1
      have hv1 := hek'.2
      dsimp only [fz]
      have hcond' : (if h1 : α (rx (qx (ri (wi k)))) = α (rp (qp (ri (wi k))))
          then fp (qp (ri (wi k))) (cast h1 (iv (wi k))) else False) := by
        rw [hp_idx, dite_eq_left ht1]
        have : cast ht1 (iv (wi k)) = ivp (wp k) := eq_of_heq ((cast_heq ht1 _).trans hv1)
        rwa [this]
      rw [ite_eq_left hcond']
      exact heq_of_eq rfl
    · rw [hr i ht]
      have hnt : ∀ᶠ k in base w, ¬ fp (qp (rip (wp k))) (ivp (wp k)) :=
        (not_truth_iff_eventually _).mp (fun h0 => ht (hht.mpr ((truth_iff_eventually _).mp h0)))
      apply payload_inj; rw [hyi, hzi]
      refine (GermKit.pay_reidx wy (fun k => fy ((qy.comp riy).run k) (ivy k))).symm.trans
        (Eq.trans ?_ (GermKit.pay_reidx wi (fun k => fz (ri.run k) (iv k))))
      apply GermKit.geq.mpr
      refine (((hnt.and heq_p).and (heq_y.and (hidx_p.and hidx_y)))).mono
        fun k ⟨⟨hnpk, hekp⟩, heky, hp_idx, hy_idx⟩ => ?_
      have hekp' := (GermKit.D.mk.injEq ..).mp hekp
      have heky' := (GermKit.D.mk.injEq ..).mp heky
      apply (GermKit.D.mk.injEq ..).mpr
      refine ⟨rfl, ?_⟩
      have htp := hekp'.1
      have hvp := hekp'.2
      have hty := heky'.1
      have hvy := heky'.2
      dsimp only [fz]
      have hnp : ¬ (if h1 : α (rx (qx (ri (wi k)))) = α (rp (qp (ri (wi k))))
          then fp (qp (ri (wi k))) (cast h1 (iv (wi k))) else False) := by
        rw [hp_idx, dite_eq_left htp]
        have : cast htp (iv (wi k)) = ivp (wp k) := eq_of_heq ((cast_heq htp _).trans hvp)
        rwa [this]
      rw [ite_eq_right hnp, hy_idx, dite_eq_left hty]
      exact heq_of_eq (congrArg (fy (qy (riy (wy k))))
        (eq_of_heq ((cast_heq hty _).trans hvy)).symm)

def Space.witness (S : Space.{u}) : Space.{u} where
  Carrier := S → Prop
  plot {I} c := ∃ w : I → S, S.plot w ∧ ∀ i, c i (w i)
  empty h _ := ⟨fun i => (h ⟨i⟩).elim, S.empty h _, fun i => (h ⟨i⟩).elim⟩
  reindex h r :=
    let ⟨w, hw, hc⟩ := h
    ⟨fun j => w (ieval r j), S.reindex hw r, fun _ => hc _⟩
  patch := by
    classical
    rintro I p x y z ⟨a, ha, hxa⟩ ⟨b, hb, hyb⟩ hl hr
    refine ⟨fun i => if Truth (ieval p i) then a i else b i,
      S.patch p ha hb (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h), fun i => ?_⟩
    dsimp
    split_ifs with h
    · rw [hl _ h]; exact hxa _
    · rw [hr _ h]; exact hyb _

/-- Presentation space for `Scale.R` (verbatim `ResidueLaw.lean:26`). -/
def scaleRSpace : Space.{0} := Space.witness hrealSpace

instance instLawScaleR (G : Scale) : Law G.R scaleRSpace where
  code x := fun r => G.Mod r ∧ x.val = r

/-- Plot legality of a dependent family over an internal index `I`. -/
def LegalFam {I : Obj.{0}} {α : I → Type u} {S : Space.{v}} [∀ i, Law (α i) S]
    (x : ∀ i, α i) : Prop :=
  ∀ (P : Probe) (r : Arr P.obj I), S.plot (fun j => Law.code (x (ieval r j)))

/-- Relation holds whenever the pair agrees on some internal test into a probe (verbatim `NSA.OnKernel`). -/
def OnKernel {I : Obj.{0}} (R : I → I → Prop) : Prop :=
  ∃ P : Probe, ∃ r : Arr I P.obj, ∀ i j, ieval r i = ieval r j → R i j

/-- Family obtained by pullback of a legal family on a probe, up to `HEq` (verbatim `NSA.Petit`). -/
structure Petit {I : Obj.{0}} {α : I → Type u} {S : Space.{v}} [∀ i, Law (α i) S]
    (x : ∀ i, α i) : Prop where
  legal : LegalFam x
  small : OnKernel (fun i j => x i ≍ x j)

/-- Dependent family admitting an internal representation inside a single internal bundle (`NSA.Boxed`). -/
def Boxed {I : Obj.{0}} {A : I → Obj.{0}} (x : ∀ i, A i) : Prop :=
  ∃ (T : Obj.{0}) (p : Arr I T) (e : ∀ i, A i → T),
    (∀ i, Function.Injective (e i)) ∧ ∀ i, e i (x i) = ieval p i

/-! ## 2. Oracle Interface (`EllipticRank/Oracle/{Spec,Fallback,Defs}.lean`) -/

namespace Oracle

/-- A fixed large alphabet (verbatim `Oracle.Ticket`). -/
structure Ticket where
  code : Conjectures.Bsd.ShaAvArenaV2.ShelfModel.Alphabet 32

abbrev World := Finset Ticket
abbrev Reader := World → ℝ
abbrev Form := Reader →ₗ[ℝ] ℝ

/-- Probability functional supported on `P` (verbatim `Oracle.Supports`). -/
structure Supports (σ : Form) (P : World → Prop) : Prop where
  const (x : ℝ) : σ (fun _ => x) = x
  positive (f : Reader) (B : ℝ)
    (hb : ∀ w, |f w| ≤ B)
    (hp : ∀ w, P w → 0 ≤ f w) : 0 ≤ σ f

/-- Ticket budget (verbatim `Oracle.width`). -/
def width : Hy ℝ := hexp (hexp ((17 / 16 : Hy ℝ) * hlog (hlog horizonH)))

/-- Precision threshold (verbatim `Oracle.precision`). -/
def precision : Hy ℝ :=
  let l := hlog (hlog horizonH)
  max 2 (hexp (l / hlog (hlog l)))

/-- Ceiling bound (verbatim `Oracle.ceiling`). -/
def ceiling : Hy ℝ := hexp precision

/-- Low-scale predicate (verbatim `Oracle.Low`). -/
def Low (G : Scale) : Prop := Much G.v 1 precision

/-- Thinness predicate (verbatim `Oracle.Thin`). -/
def Thin (x : Hy ℝ) : Prop := Much x 1 ceiling

abbrev Worlds := fixed World
abbrev Read := Arr Worlds HReal
abbrev Menu := IPred Read

/-- View an internal `Read` as a hyperreal `Reader` (`World → ℝ`). -/
def readAsReader (f : Read) : Hy Reader := by
  classical
  have hW : Worlds.token = GermKit.g Stage.first (fun _ => World) := rfl
  have hR : HReal.token = GermKit.g Stage.first (fun _ => ℝ) := rfl
  have hF : (Arr Worlds HReal).token = GermKit.g Stage.first (fun _ => World → ℝ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hW, hR]; rfl
  let pf := GermKit.exists_pay ((tok_payload f).trans hF)
  exact germ pf.choose.stage pf.choose_spec.choose

/-- View an internal `Worlds` element as a hyperreal `World`. -/
def worldsAsWorld (t : Worlds) : Hy World := by
  classical
  have hW : Worlds.token = GermKit.g Stage.first (fun _ => World) := rfl
  let pt := GermKit.exists_pay ((tok_payload t).trans hW)
  exact germ pt.choose.stage pt.choose_spec.choose

/-- View an internal `Menu` (`IPred Read`) as a hyperreal `Reader → Prop`. -/
def menuAsPred (m : Menu) : Hy (Reader → Prop) := by
  classical
  have hW : Worlds.token = GermKit.g Stage.first (fun _ => World) := rfl
  have hR : HReal.token = GermKit.g Stage.first (fun _ => ℝ) := rfl
  have hF : (Arr Worlds HReal).token = GermKit.g Stage.first (fun _ => World → ℝ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hW, hR]; rfl
  have hP : (fixed Prop).token = GermKit.g Stage.first (fun _ => Prop) := rfl
  have hM : Menu.token = GermKit.g Stage.first (fun _ => Reader → Prop) := by
    rw [Menu, IPred, Arr, obj₂, Obj.token_ofToken, hF, hP]; rfl
  let pm := GermKit.exists_pay ((tok_payload m).trans hM)
  exact germ pm.choose.stage pm.choose_spec.choose

/-- Membership `★(m ∈ s)` for an internal `Menu` in a hyperfinite set of menus. -/
def memMenu (m : Menu) (s : Hy (Finset (Reader → Prop))) : Prop :=
  hyPred₂ (fun (mp : Reader → Prop) (sf : Finset (Reader → Prop)) => mp ∈ sf)
    (menuAsPred m) s

/-- Polynomial in the horizon (verbatim `Oracle.Fits`). -/
def Fits {α : Type} (s : Hy (Finset α)) : Prop :=
  Grow horizonH (hnatToReal (Conjectures.Bsd.ShaAvArenaV2.NSA.hyMap Finset.card s)) 1

/-- Optimization interval (verbatim `Oracle.Box`). -/
def Box (x : Hy ℝ) : Prop := 1 < precision - x ∧ precision - x < ceiling

/-- Winning relation up to tolerance (verbatim `Oracle.Wins`). -/
def Wins (x y : Hy ℝ) : Prop :=
  precision - x ≤ (1 + 1 / precision ^ 2) * (precision - y)

/-- Weak local oracle (verbatim `Oracle.Observer`, with `t ⊆ w` restored). -/
structure Observer (full : Prop) where
  eval : Read → Hy ℝ
  realize (s : Hy (Finset Reader)) (t : Worlds) (hs : Fits s) (ht : Fits t) :
    ∃ σ : Hy Form,
      hyPred (fun f => Supports f (fun _ => True)) σ ∧
      (full → hyPred₂ (fun (f : Form) (p : ℝ × World) =>
        Supports f (fun w => (w.card : ℝ) ≤ p.1 ∧ p.2 ⊆ w))
        σ (hyMap₂ Prod.mk width (worldsAsWorld t))) ∧
      ∀ f : Read, hyPred₂ (fun (r : Reader) (sf : Finset Reader) => r ∈ sf)
        (readAsReader f) s →
        eval f = hyMap₂ (fun (φ : Form) (r : Reader) => φ r) σ (readAsReader f)

/-- Neighborhood filter around an observer (verbatim `Oracle.Observer.around`). -/
def Observer.around {full : Prop} (ω : Observer full) : Filter (Observer full) where
  sets := {p | ∃ s : Hy (Finset Reader), Fits s ∧
    ∀ t : Observer full,
      (∀ f : Read, hyPred₂ (fun (r : Reader) (sf : Finset Reader) => r ∈ sf)
        (readAsReader f) s → t.eval f = ω.eval f) → t ∈ p}
  univ_sets := ⟨Conjectures.Bsd.ShaAvArenaV2.NSA.std ∅,
    ⟨0, by
      change |hnatToReal (Conjectures.Bsd.ShaAvArenaV2.NSA.hyMap Finset.card
        (Conjectures.Bsd.ShaAvArenaV2.NSA.std (∅ : Finset Reader)))| ≤ _
      rw [hyMap_std, Finset.card_empty]
      have h0 : hnatToReal (Conjectures.Bsd.ShaAvArenaV2.NSA.std 0) = 0 := by
        change Conjectures.Bsd.ShaAvArenaV2.NSA.hyMap (fun k : ℕ => (k : ℝ))
          (Conjectures.Bsd.ShaAvArenaV2.NSA.std 0) = 0
        rw [hyMap_std]; rfl
      rw [h0, abs_zero, pow_zero, one_mul, abs_one]; exact zero_le_one⟩,
    fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨s, hs, h⟩ ss
    exact ⟨s, hs, fun t g => ss (h t g)⟩
  inter_sets := by
    classical
    rintro _ _ ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    have hfit : Fits (hyMap₂ (· ∪ ·) s s') := by
      obtain ⟨n, hn⟩ := hs
      obtain ⟨m, hm⟩ := hs'
      refine ⟨max n m + 1, ?_⟩
      change |hnatToReal (hyMap Finset.card (hyMap₂ (· ∪ ·) s s'))| ≤
        max 2 |horizonH| ^ (max n m + 1) * |1|
      change |hnatToReal (hyMap Finset.card s)| ≤ max 2 |horizonH| ^ n * |1| at hn
      change |hnatToReal (hyMap Finset.card s')| ≤ max 2 |horizonH| ^ m * |1| at hm
      rw [abs_one, mul_one] at hn hm ⊢
      have hcard_le : hnatToReal (hyMap Finset.card (hyMap₂ (· ∪ ·) s s')) ≤
          hnatToReal (hyMap Finset.card s) + hnatToReal (hyMap Finset.card s') := by
        obtain ⟨j, a, b, ha, hb⟩ := hy_pair_germ s s'
        rw [← ha, ← hb]
        change hyPred₂ (· ≤ ·)
          (hyMap (fun k : ℕ => (k : ℝ)) (hyMap Finset.card (hyMap₂ (· ∪ ·) (germ j a) (germ j b))))
          (hyMap₂ (· + ·) (hyMap (fun k : ℕ => (k : ℝ)) (hyMap Finset.card (germ j a)))
            (hyMap (fun k : ℕ => (k : ℝ)) (hyMap Finset.card (germ j b))))
        simp only [hyMap_germ, hyMap₂_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => by
          exact_mod_cast Finset.card_union_le (a k) (b k))
      have hnn : 0 ≤ hnatToReal (hyMap Finset.card (hyMap₂ (· ∪ ·) s s')) := by
        obtain ⟨j, a, b, ha, hb⟩ := hy_pair_germ s s'
        rw [← ha, ← hb]
        change hyPred₂ (· ≤ ·) (Conjectures.Bsd.ShaAvArenaV2.NSA.std 0)
          (hyMap (fun k : ℕ => (k : ℝ)) (hyMap Finset.card (hyMap₂ (· ∪ ·) (germ j a) (germ j b))))
        rw [← germ_const j (0 : ℝ)]; simp only [hyMap_germ, hyMap₂_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => Nat.cast_nonneg _)
      have hB1 : (1 : Hy ℝ) ≤ max 2 |horizonH| := le_trans (by norm_num) (le_max_left _ _)
      have hB2 : (2 : Hy ℝ) ≤ max 2 |horizonH| := le_max_left _ _
      rw [abs_of_nonneg hnn]
      calc hnatToReal (hyMap Finset.card (hyMap₂ (· ∪ ·) s s'))
          ≤ hnatToReal (hyMap Finset.card s) + hnatToReal (hyMap Finset.card s') := hcard_le
        _ ≤ |hnatToReal (hyMap Finset.card s)| + |hnatToReal (hyMap Finset.card s')| := by
              linarith [le_abs_self (hnatToReal (hyMap Finset.card s)),
                le_abs_self (hnatToReal (hyMap Finset.card s'))]
        _ ≤ max 2 |horizonH| ^ max n m + max 2 |horizonH| ^ max n m := by
              have h1 := hn.trans (pow_le_pow_right₀ hB1 (le_max_left n m))
              have h2 := hm.trans (pow_le_pow_right₀ hB1 (le_max_right n m))
              linarith
        _ = 2 * max 2 |horizonH| ^ max n m := by ring
        _ ≤ max 2 |horizonH| * max 2 |horizonH| ^ max n m :=
              mul_le_mul_of_nonneg_right hB2 (pow_nonneg (by linarith) _)
        _ = max 2 |horizonH| ^ (max n m + 1) := by rw [pow_succ']
    refine ⟨hyMap₂ (· ∪ ·) s s', hfit, fun t g => ⟨h t ?_, h' t ?_⟩⟩
    · intro f hf
      apply g f
      obtain ⟨j, r0, a0, b0, hr, ha, hb⟩ := hy_triple_germ (readAsReader f) s s'
      rw [← hr, ← ha] at hf
      rw [← hr, ← ha, ← hb, hyMap₂_germ]
      exact (hyPred₂_iff (fun (r : Reader) (sf : Finset Reader) => r ∈ sf)).mpr
        (((hyPred₂_iff (fun (r : Reader) (sf : Finset Reader) => r ∈ sf)).mp hf).mono
          fun _ hk => Finset.mem_union_left _ hk)
    · intro f hf
      apply g f
      obtain ⟨j, r0, a0, b0, hr, ha, hb⟩ := hy_triple_germ (readAsReader f) s s'
      rw [← hr, ← hb] at hf
      rw [← hr, ← ha, ← hb, hyMap₂_germ]
      exact (hyPred₂_iff (fun (r : Reader) (sf : Finset Reader) => r ∈ sf)).mpr
        (((hyPred₂_iff (fun (r : Reader) (sf : Finset Reader) => r ∈ sf)).mp hf).mono
          fun _ hk => Finset.mem_union_right _ hk)

/-- Optimization spec at a single observer (verbatim `Oracle.Spec`, with `★(m ∈ s)` restored). -/
structure Spec {full : Prop} (ω : Observer full) : Prop where
  opt (s : Hy (Finset (Reader → Prop))) (hs : Fits s)
    (h : ∀ᶠ t in ω.around, ∀ m : Menu, memMenu m s →
      (∃ f, Truth (ieval m f)) ∧ ∀ f, Truth (ieval m f) → Box (t.eval f)) :
    ∃ p : Arr Menu Read, ∀ m : Menu, memMenu m s →
      Truth (ieval m (ieval p m)) ∧ ∀ f, Truth (ieval m f) → Wins (ω.eval (ieval p m)) (ω.eval f)

/-- Full oracle readiness (verbatim `Oracle.Ready`). -/
def Ready : Prop := ∃ ω : Observer True, Spec ω

/-- Master observer type (verbatim `Oracle.Eye`). -/
abbrev Eye := Observer Ready

private theorem hy_exists_germ {α : Type} (x : Hy α) :
    ∃ (j : Stage) (v : Sample → α), germ j v = x := by
  obtain ⟨j, v, hv⟩ := GermKit.g_surj α (germEquiv α x)
  exact ⟨j, v, (germEquiv α).injective (by
    rw [show germEquiv α (germ j v) = GermKit.g j v from (germEquiv α).apply_symm_apply _]
    exact hv)⟩

private theorem ieval_const_pay {A B : Obj.{0}} {α β : Type}
    (hA : A.token = GermKit.g Stage.first (fun _ => α))
    (hB : B.token = GermKit.g Stage.first (fun _ => β))
    (f : Arr A B) (x : A) {j : Stage} {fv : Sample → α → β} {xv : Sample → α}
    (hf : payload f = GermKit.pay j fv)
    (hx : payload x = GermKit.pay j xv) :
    payload (ieval f x) = GermKit.pay j (fun k => fv k (xv k)) := by
  let rf : Reidx Stage.first := ⟨j, (Reidx.grow (first_le_stage j)).run,
    first_le_stage j, (Reidx.grow (first_le_stage j)).eqv⟩
  let rx : Reidx j := ⟨j, id, le_rfl, Filter.Eventually.of_forall fun _ => rfl⟩
  exact ieval_spec f x hA hB (rf := rf) hf (rx := rx) hx

private theorem ieval_const_spec {A : Obj.{0}} {α β : Type}
    (hA : A.token = GermKit.g Stage.first (fun _ => α))
    (f : Arr A (fixed β)) (x : A) {j : Stage} {fv : Sample → α → β} {xv : Sample → α}
    (hf : payload f = GermKit.pay j fv)
    (hx : payload x = GermKit.pay j xv) :
    (ieval f x : Hy β) = germ j (fun k => fv k (xv k)) :=
  germ_eq_of_pay_fixed (ieval_const_pay hA (fixed_token β Stage.first) f x hf hx)

/-- Existence of a weak fallback observer when `¬ Ready` (verbatim `Oracle.has`). -/
theorem has : ∃ ω : Eye, Spec ω := by
  by_cases h : Ready
  · rcases h with ⟨ω, hω⟩
    exact ⟨{
      eval := ω.eval
      realize := fun s t hs ht => by
        obtain ⟨σ, h1, h2, h3⟩ := ω.realize s t hs ht
        exact ⟨σ, h1, fun _ => h2 trivial, h3⟩
    }, {
      opt := fun s hs hopt => hω.opt s hs (by
        obtain ⟨s0, hs0, hall⟩ := hopt
        refine ⟨s0, hs0, fun t ht => hall {
          eval := t.eval
          realize := fun s1 t1 hs1 ht1 => by
            obtain ⟨σ, h1, h2, h3⟩ := t.realize s1 t1 hs1 ht1
            exact ⟨σ, h1, fun _ => h2 trivial, h3⟩
        } ht⟩)
    }⟩
  · -- Fallback observer evaluating on the empty world `∅` (verbatim `Fallback.lean`).
    let blank : Worlds := Conjectures.Bsd.ShaAvArenaV2.NSA.std (∅ : World)
    let fb : Eye := {
      eval := fun f => ieval f blank
      realize := fun s _ _ _ => by
        refine ⟨Conjectures.Bsd.ShaAvArenaV2.NSA.std (LinearMap.proj (∅ : World)),
          ?_, fun hr => (h hr).elim, fun f _ => ?_⟩
        · rw [← germ_const Stage.first (LinearMap.proj (∅ : World))]
          exact (hyPred_iff _).mpr (Eventually.of_forall fun _ =>
            ⟨fun _ => rfl, fun _ _ _ hp => hp ∅ trivial⟩)
        · classical
          have hW : Worlds.token = GermKit.g Stage.first (fun _ => World) := rfl
          have hR : HReal.token = GermKit.g Stage.first (fun _ => ℝ) := rfl
          have hF : (Arr Worlds HReal).token = GermKit.g Stage.first (fun _ => World → ℝ) := by
            rw [Arr, obj₂, Obj.token_ofToken, hW, hR]; rfl
          let pf := GermKit.exists_pay ((tok_payload f).trans hF)
          let rf := pf.choose
          let fv := pf.choose_spec.choose
          have hf : payload f = GermKit.pay rf.stage fv := pf.choose_spec.choose_spec.symm
          let rr : Reidx rf.stage := Reidx.grow (le_refl rf.stage)
          have hbl : payload blank = GermKit.pay rr.stage (fun _ => (∅ : World)) :=
            pay_of_germ_fixed blank (germ_const rr.stage (∅ : World)).symm
          have hres := ieval_spec f blank hW hR (rf := rf) hf (rx := rr) hbl
          have hgf : (ieval f blank : Hy ℝ) = germ rr.stage (fun k => fv (rr k) ∅) :=
            germ_eq_of_pay_fixed hres
          have hrf_eq : readAsReader f = germ rf.stage fv := rfl
          rw [hgf, hrf_eq, ← germ_const Stage.first (LinearMap.proj (∅ : World)),
            show germ rf.stage fv = germ rr.stage (fun k => fv (rr k)) from
              (germEquiv Reader).injective (by
                rw [show germEquiv Reader (germ rf.stage fv) = GermKit.g rf.stage fv
                    from (germEquiv Reader).apply_symm_apply _,
                  show germEquiv Reader (germ rr.stage (fun k => fv (rr k))) =
                    GermKit.g rr.stage (fun k => fv (rr k))
                    from (germEquiv Reader).apply_symm_apply _]
                exact (GermKit.g_reidx rr fv).symm),
            show germ Stage.first (fun _ => LinearMap.proj (∅ : World)) =
              germ rr.stage (fun _ => LinearMap.proj (∅ : World)) from by
              rw [germ_const, germ_const],
            hyMap₂_germ]
          rfl
    }
    refine ⟨fb, { opt := fun s _ hopt => ?_ }⟩
    classical
    have hW : Worlds.token = GermKit.g Stage.first (fun _ => World) := rfl
    have hR : HReal.token = GermKit.g Stage.first (fun _ => ℝ) := rfl
    have hF : (Arr Worlds HReal).token = GermKit.g Stage.first (fun _ => World → ℝ) := by
      rw [Arr, obj₂, Obj.token_ofToken, hW, hR]; rfl
    have hP0 : (fixed Prop).token = GermKit.g Stage.first (fun _ => Prop) := rfl
    have hM : Menu.token = GermKit.g Stage.first (fun _ => Reader → Prop) := by
      rw [Menu, IPred, Arr, obj₂, Obj.token_ofToken, hF, hP0]; rfl
    have hMR : (Arr Menu Read).token = GermKit.g Stage.first (fun _ => (Reader → Prop) → Reader) := by
      rw [Arr, obj₂, Obj.token_ofToken, hM, hF]; rfl
    have hprec_gt2 : (2 : Hy ℝ) ≤ precision := le_max_left _ _
    have hprec_pos : (0 : Hy ℝ) < precision := lt_of_lt_of_le (by norm_num) hprec_gt2
    have hε_pos : (0 : Hy ℝ) < 1 / precision ^ 2 := div_pos one_pos (sq_pos_of_pos hprec_pos)
    obtain ⟨jε, εv, hε_eq⟩ := hy_exists_germ (1 / precision ^ 2)
    have hεv_pos : ∀ᶠ k in base jε, 0 < εv k := by
      have h0 : (0 : Hy ℝ) = germ jε (fun _ => (0 : ℝ)) := (germ_const jε 0).symm
      rw [← hε_eq, h0] at hε_pos
      exact (hyPred₂_iff (· < ·)).mp hε_pos
    have hsel : ∀ (k : Sample) (m : Reader → Prop),
        ∃ g : Reader, (0 < εv k) → (∃ f, m f) → (∃ y, ∀ f, m f → f ∅ ≤ y) →
          m g ∧ ∀ f, m f → f ∅ ≤ g ∅ + εv k := by
      intro k m
      by_cases a : 0 < εv k ∧ (∃ f, m f) ∧ (∃ y, ∀ f, m f → f ∅ ≤ y)
      · obtain ⟨hpk, hmne, ⟨y, hy⟩⟩ := a
        let st := {r : ℝ | ∃ f, m f ∧ f ∅ = r}
        have hne : st.Nonempty := let ⟨f, hf⟩ := hmne; ⟨f ∅, f, hf, rfl⟩
        have hbdd : BddAbove st := ⟨y, fun _ ⟨f, hf, hr⟩ => hr ▸ hy f hf⟩
        obtain ⟨r, ⟨g, hg, rfl⟩, hrg⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup st) hpk)
        exact ⟨g, fun _ _ _ => ⟨hg, fun f hf =>
          (le_csSup hbdd ⟨f, hf, rfl⟩).trans (sub_lt_iff_lt_add.mp hrg).le⟩⟩
      · exact ⟨0, fun h1 h2 h3 => (a ⟨h1, h2, h3⟩).elim⟩
    obtain ⟨pv, hpv⟩ := Classical.skolem.mp (fun k => Classical.skolem.mp (hsel k))
    let p : Arr Menu Read :=
      fromPayload (Arr Menu Read) (GermKit.pay jε pv)
        ((GermKit.tok_pay jε pv).trans (by
          change GermKit.g jε (fun _ => (Reader → Prop) → Reader) = (Arr Menu Read).token
          exact (GermKit.g_reidx (Reidx.grow (first_le_stage jε)) _).trans hMR.symm))
    have hp_pay : payload p = GermKit.pay jε pv := payload_fromPayload _ _
    have hfb_mem : ∀ m : Menu, memMenu m s →
        (∃ f, Truth (ieval m f)) ∧ ∀ f, Truth (ieval m f) → Box (fb.eval f) := by
      obtain ⟨s0, _, hall⟩ := hopt
      exact hall fb (fun _ _ => rfl)
    refine ⟨p, fun m hm => ?_⟩
    obtain ⟨⟨f0, hf0⟩, hbox⟩ := hfb_mem m hm
    let pm := GermKit.exists_pay ((tok_payload m).trans hM)
    let rm := pm.choose
    let mv := pm.choose_spec.choose
    have hm_pay : payload m = GermKit.pay rm.stage mv := pm.choose_spec.choose_spec.symm
    let j := jε.joint rm.stage
    let qε : Reidx jε := Reidx.grow (Stage.le_joint_left jε rm.stage)
    let qm : Reidx rm.stage := Reidx.grow (Stage.le_joint_right jε rm.stage)
    have hpm_pay : payload (ieval p m) = GermKit.pay j (fun k => pv (qε k) (mv (qm k))) :=
      ieval_const_pay hM hF p m
        (hf := hp_pay.trans (GermKit.pay_reidx qε pv).symm)
        (hx := hm_pay.trans (GermKit.pay_reidx qm mv).symm)
    have hne_ev : ∀ᶠ k in base j, ∃ f : Reader, mv (qm k) f := by
      let pf0 := GermKit.exists_pay ((tok_payload f0).trans hF)
      let rf0 := pf0.choose
      let f0v := pf0.choose_spec.choose
      have hf0_pay : payload f0 = GermKit.pay rf0.stage f0v := pf0.choose_spec.choose_spec.symm
      let jf := j.joint rf0.stage
      let qj : Reidx j := Reidx.grow (Stage.le_joint_left j rf0.stage)
      let qf : Reidx rf0.stage := Reidx.grow (Stage.le_joint_right j rf0.stage)
      have hmf0 : (ieval m f0 : Hy Prop) = germ jf (fun k => mv (qm (qj k)) (f0v (qf k))) :=
        ieval_const_spec hF m f0
          (hf := hm_pay.trans ((GermKit.pay_reidx qm mv).symm.trans
            (GermKit.pay_reidx qj (fun k => mv (qm k))).symm))
          (hx := hf0_pay.trans (GermKit.pay_reidx qf f0v).symm)
      have htr : ∀ᶠ k in base jf, mv (qm (qj k)) (f0v (qf k)) :=
        (truth_iff_eventually _).mp (by rwa [← hmf0])
      change ∀ᶠ w in full, ∃ f : Reader, mv (qm (trim j w)) f
      change ∀ᶠ w in full, mv (qm (qj (trim jf w))) (f0v (qf (trim jf w))) at htr
      exact (htr.and qj.eqv).mono fun w ⟨hw, he⟩ => by
        have he' : qj (trim jf w) = trim j w := he
        exact ⟨f0v (qf (trim jf w)), by rwa [he'] at hw⟩
    have hbdd_ev : ∀ᶠ k in base j, ∃ y : ℝ, ∀ f : Reader, mv (qm k) f → f ∅ ≤ y := by
      obtain ⟨jp, pr, hpr⟩ := hy_exists_germ precision
      by_contra hnb
      have hall_unb : ∀ᶠ k in base j, ¬ ∃ y : ℝ, ∀ f : Reader, mv (qm k) f → f ∅ ≤ y :=
        ((Ultrafilter.eventually_or (f := uf.map (trim j))).mp
          (Eventually.of_forall fun k => Classical.em _)).resolve_left hnb
      let ju := j.joint jp
      let qu : Reidx j := Reidx.grow (Stage.le_joint_left j jp)
      let qp : Reidx jp := Reidx.grow (Stage.le_joint_right j jp)
      have hbad : ∀ᶠ k in base ju, ∃ f : Reader, mv (qm (qu k)) f ∧ pr (qp k) ≤ f ∅ :=
        (reidx_mono qu hall_unb).mono fun k hk => by
          push Not at hk; obtain ⟨f, hf, hlt⟩ := hk (pr (qp k)); exact ⟨f, hf, hlt.le⟩
      let fv' : Sample → Reader := fun k =>
        if h : ∃ f : Reader, mv (qm (qu k)) f ∧ pr (qp k) ≤ f ∅ then h.choose else 0
      let fbad : Read :=
        fromPayload Read (GermKit.pay ju fv')
          ((GermKit.tok_pay ju fv').trans (by
            change GermKit.g ju (fun _ => World → ℝ) = Read.token
            exact (GermKit.g_reidx (Reidx.grow (first_le_stage ju)) (fun _ => World → ℝ)).trans hF.symm))
      have hfbad_pay : payload fbad = GermKit.pay ju fv' := payload_fromPayload _ _
      have hmfbad : Truth (ieval m fbad) := by
        rw [ieval_const_spec hF m fbad
          (hf := hm_pay.trans ((GermKit.pay_reidx qm mv).symm.trans
            (GermKit.pay_reidx qu (fun k => mv (qm k))).symm))
          (hx := hfbad_pay), truth_iff_eventually]
        exact hbad.mono fun k hk => by simp only [fv', dite_eq_left hk]; exact hk.choose_spec.1
      have hlt_pr : 1 < precision - fb.eval fbad := (hbox fbad hmfbad).1
      have hbl := pay_of_germ_fixed blank (germ_const ju (∅ : World)).symm
      have hev : (fb.eval fbad : Hy ℝ) = germ ju (fun k => fv' k ∅) :=
        ieval_const_spec hW fbad blank hfbad_pay hbl
      have hle_pr : precision ≤ fb.eval fbad := by
        rw [hev, ← hpr, show germ jp pr = germ ju (fun k => pr (qp k)) from
          (germEquiv ℝ).injective (by
            rw [show germEquiv ℝ (germ jp pr) = GermKit.g jp pr from (germEquiv ℝ).apply_symm_apply _,
              show germEquiv ℝ (germ ju (fun k => pr (qp k))) = GermKit.g ju (fun k => pr (qp k))
                from (germEquiv ℝ).apply_symm_apply _]
            exact (GermKit.g_reidx qp pr).symm)]
        exact (hyPred₂_iff (· ≤ ·)).mpr (hbad.mono fun k hk => by
          simp only [fv', dite_eq_left hk]; exact hk.choose_spec.2)
      linarith
    constructor
    · rw [ieval_const_spec hF m (ieval p m)
        (hf := hm_pay.trans (GermKit.pay_reidx qm mv).symm) (hx := hpm_pay),
        truth_iff_eventually]
      exact ((reidx_mono qε hεv_pos).and (hne_ev.and hbdd_ev)).mono
        fun k ⟨hk1, hk2, hk3⟩ => (hpv (qε k) (mv (qm k)) hk1 hk2 hk3).1
    · intro f hf
      have hbx := hbox f hf
      have hle_opt : fb.eval f ≤ fb.eval (ieval p m) + 1 / precision ^ 2 := by
        let pf := GermKit.exists_pay ((tok_payload f).trans hF)
        let rf := pf.choose
        let fv := pf.choose_spec.choose
        have hf_pay : payload f = GermKit.pay rf.stage fv := pf.choose_spec.choose_spec.symm
        let ju := j.joint rf.stage
        let qj : Reidx j := Reidx.grow (Stage.le_joint_left j rf.stage)
        let qf : Reidx rf.stage := Reidx.grow (Stage.le_joint_right j rf.stage)
        have hbl := pay_of_germ_fixed blank (germ_const ju (∅ : World)).symm
        have h1 : (fb.eval f : Hy ℝ) = germ ju (fun k => fv (qf k) ∅) :=
          ieval_const_spec hW f blank (hf_pay.trans (GermKit.pay_reidx qf fv).symm) hbl
        have h2 : (fb.eval (ieval p m) : Hy ℝ) =
            germ ju (fun k => pv (qε (qj k)) (mv (qm (qj k))) ∅) :=
          ieval_const_spec hW (ieval p m) blank
            (hpm_pay.trans (GermKit.pay_reidx qj (fun k => pv (qε k) (mv (qm k)))).symm) hbl
        have hmf : ∀ᶠ k in base ju, mv (qm (qj k)) (fv (qf k)) := by
          have he := ieval_const_spec hF m f
            (hf := hm_pay.trans ((GermKit.pay_reidx qm mv).symm.trans
              (GermKit.pay_reidx qj (fun k => mv (qm k))).symm))
            (hx := hf_pay.trans (GermKit.pay_reidx qf fv).symm)
          exact (truth_iff_eventually _).mp (by rw [he] at hf; exact hf)
        rw [h1, h2, ← hε_eq,
          show germ jε εv = germ ju (fun k => εv (qε (qj k))) from
            (germEquiv ℝ).injective (by
              rw [show germEquiv ℝ (germ jε εv) = GermKit.g jε εv from (germEquiv ℝ).apply_symm_apply _,
                show germEquiv ℝ (germ ju (fun k => εv (qε (qj k)))) =
                  GermKit.g ju (fun k => εv (qε (qj k))) from (germEquiv ℝ).apply_symm_apply _]
              exact ((GermKit.g_reidx qj (fun k => εv (qε k))).trans (GermKit.g_reidx qε εv)).symm)]
        change hyPred₂ (· ≤ ·) _ (hyMap₂ (· + ·) _ _)
        rw [hyMap₂_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr
          (((reidx_mono qj (reidx_mono qε hεv_pos)).and (hmf.and
            (reidx_mono qj (hne_ev.and hbdd_ev)))).mono
            fun k ⟨hk1, hmk, hk2, hk3⟩ => (hpv (qε (qj k)) (mv (qm (qj k))) hk1 hk2 hk3).2 _ hmk)
      unfold Wins
      have hsq : 1 < precision - fb.eval f := hbx.1
      nlinarith [hε_pos]

/-- The fixed master oracle (verbatim `Oracle.master`). -/
def master : Eye := has.choose

/-- Spec of the fixed master oracle (verbatim `Oracle.spec`). -/
theorem spec : Spec master := has.choose_spec

/-- Neighborhood of the master oracle (verbatim `Oracle.Site`). -/
structure Site where
  contains : Eye → Prop
  often : master.around.Eventually contains

instance : Membership Eye Site := ⟨Site.contains⟩

/-- Allowed score window at low scales (verbatim `Oracle.Guarded`). -/
def Guarded (x : Hy ℝ) : Prop :=
  Thin x ∧ Much (max x 0) 1 precision

/-- Safety condition for a read (verbatim `Oracle.Safe`). -/
structure Safe (S : Site) (G : Scale) (f : Read) : Prop where
  guard : Low G → ∀ t, t ∈ S → Guarded (t.eval f)
  const : ¬ Low G → ∀ w, master.eval f = ieval f w

/-- Menu attaining `x` up to scale `G` residue (verbatim `Oracle.Offers`). -/
structure Offers (S : Site) {G : Scale} (m : Menu) (x : G.R) : Prop where
  safe : ∀ f, Truth (ieval m f) → Safe S G f
  le : ∀ f, Truth (ieval m f) → G.LeMod (master.eval f) x.val
  attain : ∃ f, Truth (ieval m f) ∧ G.EqMod (master.eval f) x.val

end Oracle

/-! ## 3. Rich Spaces, Tokens, and Detectability (`Rich/{Petit,Space,Tokens}.lean`) -/

/-- Rich plot space (verbatim `NSA.RSpace`). -/
structure RSpace where
  carrier : Type u
  live {I : Obj.{0}} : (I → carrier) → Prop
  pull {I J : Obj.{0}} {x : I → carrier} (f : J → I) :
    live x → IsInternal f → live (fun j => x (f j))
  split {I : Obj.{0}} (p : IPred I) {x : I → carrier}
    (J1 J2 : Obj.{0}) (u1 : J1 → I) (u2 : J2 → I)
    (h1 : IsInternal u1) (h2 : IsInternal u2)
    (hs : ∀ i : I, (∃ j, u1 j = i) ∨ (∃ j, u2 j = i))
    (hp1 : ∀ j, Truth (ieval p (u1 j))) (hp2 : ∀ j, ¬ Truth (ieval p (u2 j))) :
    live (fun j => x (u1 j)) → live (fun j => x (u2 j)) → live x

/-- Rich law on `α` (verbatim `NSA.RLaw`). -/
class RLaw (α : Type u) (U : outParam RSpace.{v}) where
  mark : α → U.carrier

/-- Family that is legal and passes large plots (verbatim `NSA.Richly`). -/
structure Richly {I : Obj.{0}} {α : I → Type u} {S : Space.{v}} [∀ i, Law (α i) S]
    {U : RSpace.{w}} [∀ i, RLaw (α i) U] (x : ∀ i, α i) : Prop where
  legal : LegalFam x
  live : U.live (fun i => RLaw.mark (x i))

/-- Internal representation of a scalar family (verbatim `NSA.Global`). -/
def Global {I : Obj.{0}} {G : Scale} (f : I → G.R) : Prop :=
  ∃ r : Arr I HReal, ∀ i, G.EqMod (ieval r i) (f i).val

/-- Reward interface at the fixed master oracle (verbatim `NSA.Reward`). -/
def Reward {I : Obj.{0}} {G : Scale} (f : I → G.R) : Prop :=
  ∃ S : Oracle.Site, ∃ m : Arr I Oracle.Menu,
    ∀ i, Oracle.Offers S (ieval m i) (f i)

/-- Penalty interface (verbatim `NSA.Penalty`). -/
def Penalty {I : Obj.{0}} {G : Scale} (f : I → G.R) : Prop :=
  Reward (fun i => -f i)

/-- Two-way reward + penalty interface (verbatim `NSA.TwoWay`). -/
def TwoWay {I : Obj.{0}} {G : Scale} (f : I → G.R) : Prop :=
  Reward f ∧ Penalty f

/-- Richly cover by a fixed nonempty token (verbatim `NSA.TokenRack`). -/
structure TokenRack {I : Obj.{0}} (α : I → Type u) {S : Space.{v}} [∀ i, Law (α i) S]
    {U : RSpace.{w}} [∀ i, RLaw (α i) U] where
  T : Obj.{0}
  ne : Nonempty T
  get : ∀ i, T → α i
  rich {J : Obj.{0}} (f : J → I) (t : J → T) :
    IsInternal f → IsInternal t → Richly (fun j => get (f j) (t j))
  surj (i) : Function.Surjective (get i)

def Stocked {I : Obj.{0}} (α : I → Type u) {S : Space.{v}} [∀ i, Law (α i) S]
    {U : RSpace.{w}} [∀ i, RLaw (α i) U] : Prop := Nonempty (TokenRack α)

structure TokenMint {I : Obj.{0}} (α : I → Type u) {S : Space.{v}} [∀ i, Law (α i) S]
    {U : RSpace.{w}} [∀ i, RLaw (α i) U] extends TokenRack α where
  lift {J : Obj.{0}} (f : J → I) (x : ∀ j, α (f j)) :
    IsInternal f → Richly x → ∃ t : J → T, IsInternal t ∧ x = fun j => get (f j) (t j)

def Minted {I : Obj.{0}} (α : I → Type u) {S : Space.{v}} [∀ i, Law (α i) S]
    {U : RSpace.{w}} [∀ i, RLaw (α i) U] : Prop := Nonempty (TokenMint α)

/-- Legal scalar defect detecting equality (verbatim `NSA.Detectable`, zero `→ True` hole). -/
def Detectable (G : Scale) {I : Obj.{0}} (α : I → Type u) {S : Space.{v}} [∀ i, Law (α i) S] : Prop :=
  ∃ d : ∀ i, α i → α i → G.R,
    (∀ (P : Probe) (r : Arr P.obj I) (x y : ∀ j, α (ieval r j)),
      S.plot (fun j => Law.code (x j)) → S.plot (fun j => Law.code (y j)) →
      scaleRSpace.plot (fun j => Law.code (d (ieval r j) (x j) (y j)))) ∧
    ∀ i x y, d i x y = 0 ↔ x = y

end Conjectures.Bsd.ShaInitialV2.W2
