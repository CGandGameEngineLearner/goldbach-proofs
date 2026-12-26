import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2


/-!
The realization stage is the replete image of a family of additive groups
with separated zero length. A mark records a particular presentation, so
we can use the input group itself as a carrier without any transports.
-/
noncomputable section
namespace ShaRC2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR

structure Realizations where
  Index : Type 1
  point : Index
  carrier : Index → Type 1
  [group : ∀ i, AddCommGroup (carrier i)]
  separated : ∀ i, Subsingleton (carrier i)

namespace Realizations

variable (R : Realizations)

instance (i : R.Index) : AddCommGroup (R.carrier i) := R.group i

structure Presentation (α : Type 1) [AddCommGroup α] : Type 2 where
  model : R.Index
  view : α ≃+ R.carrier model

theorem little {α : Type 1} [AddCommGroup α] (x : R.Presentation α) :
    Subsingleton α :=
  ⟨fun a b => x.view.injective ((R.separated x.model).allEq _ _)⟩

def rebase {α : Type 1} [AddCommGroup α] (h : Subsingleton α) : R.Presentation α where
  model := R.point
  view := {
    toFun := fun _ => 0
    invFun := fun _ => 0
    left_inv := fun _ => h.allEq _ _
    right_inv := fun _ => (R.separated _).allEq _ _
    map_add' := fun _ _ => (R.separated _).allEq _ _ }

def stage (R : Realizations) : Stage where
  Mark := R.Presentation
  adm _ U := U ≤ ⊤
  wt _ _ := 0
  wire _ _ := ⊤
  mp x y := R.rebase ⟨fun _ _ => Prod.ext ((R.little x).allEq _ _) ((R.little y).allEq _ _)⟩
  mPi x := R.rebase ⟨fun _ _ => funext fun i => (R.little (x i)).allEq _ _⟩
  ms x _ _ := R.rebase ⟨fun _ _ => Subtype.ext ((R.little x).allEq _ _)⟩
  mq x U _ := R.rebase (by
    constructor
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro y z
    exact congrArg (QuotientAddGroup.mk (s := U)) ((R.little x).allEq y z))
  mt x e := ⟨x.model, e.symm.trans x.view⟩
  adm_bot _ := le_top
  adm_top _ := le_top
  adm_inf := by intros; exact le_top
  adm_sup := by intros; exact le_top
  wt_bot _ := rfl
  wt_mono := by intros; exact le_rfl
  wt_val := by intros; rfl
  adm_map _ _ := le_top
  adm_comap _ _ := le_top
  wt_map _ _ := zero_add _
  wid _ := trivial
  wcomp _ _ := trivial
  wpair _ _ := trivial
  wfst _ _ := trivial
  wsnd _ _ := trivial
  weval _ _ := trivial
  wincl _ _ _ := trivial
  wproj _ _ _ := trivial
  wtrans _ _ := trivial

def obj (i : R.Index) : R.stage.Obj :=
  ⟨R.carrier i, (⟨i, AddEquiv.refl _⟩ : R.Presentation (R.carrier i))⟩

theorem eq {X : R.stage.Obj} (x y : X) : x = y :=
  (R.little X.mark).allEq x y

theorem cut {X : R.stage.Obj} (U V : X.Cut) : U = V :=
  Stage.Obj.Cut.ext fun x => by
    rw [R.eq x 0]
    exact iff_of_true U.zero_mem V.zero_mem

theorem length {X : R.stage.Obj} (U : X.Cut) : len U = 0 := rfl

theorem strict : R.stage.Strict where
  cuts X := ⟨fun {u v} h => (h.ne (R.cut u v)).elim⟩
theorem full : R.stage.Full where
  toStrict := R.strict
  complete X := by
    letI : R.stage.Strict := R.strict
    apply Metric.complete_of_cauchySeq_tendsto
    intro f hf
    exact ⟨⊥, tendsto_const_nhds.congr fun n => R.cut ⊥ (f n)⟩

theorem bounded : R.stage.Bounded := by
  refine ⟨ULift.{1} Unit, fun _ => R.obj R.point, fun X =>
    ⟨⟨()⟩, ⟨⟨0, ?_, ?_⟩⟩⟩⟩
  · exact fun _ _ _ => R.eq _ _
  · exact fun _ => ⟨0, R.eq _ _⟩

variable {R}

theorem tower_eq {m : R.stage.Motion} {T : Tower m} (x y : T) : x = y := by
  have z (v : T) : v = 0 := by
    obtain ⟨a, ha⟩ := T.cover v
    exact T.sep v fun b => (T.see_eq_zero (b := b) ⟨v, ha⟩).mp (R.eq _ _)
  exact (z x).trans (z y).symm

theorem at_sub {m : R.stage.Motion} {T : Tower m} (U : T.Sub) (x : T) : x ∈ U :=
  (tower_eq 0 x) ▸ U.zero_mem

theorem at_lat {m : R.stage.Motion} {T : Tower m} (U : T.Lat) (x : T) : x ∈ U :=
  (tower_eq 0 x) ▸ U.zero_mem

theorem sub_eq {m : R.stage.Motion} {T : Tower m} (U V : T.Sub) : U = V :=
  Tower.Sub.ext fun x => iff_of_true (at_sub U x) (at_sub V x)

theorem lat_eq {m : R.stage.Motion} {T : Tower m} (U V : T.Lat) : U = V :=
  Tower.Lat.ext fun x => iff_of_true (at_lat U x) (at_lat V x)

theorem hom_eq {m : R.stage.Motion} {T S : Tower m} (f g : Tower.Hom T S) : f = g :=
  Tower.Hom.ext fun _ => tower_eq _ _

theorem idx {m : R.stage.Motion} {T : Tower m} (U : T.Sub) (L K : T.Lat) :
    U.idx L K = 0 := by rw [lat_eq K L, U.idx_self]

theorem rank {m : R.stage.Motion} {T : Tower m} (U : T.Sub) :
    U.rank = 0 := by rw [sub_eq U ⊥, Tower.Sub.rank_bot]

variable (R)

abbrev motion (R : Realizations) := R.stage.trivialMotion 1 one_pos

def tower (i : R.Index) : Tower R.motion where
  α := R.carrier i
  suf _ := ⊤
  run _ := AddMonoidHom.id _
  anti _ _ _ _ _ := trivial
  cover _ := ⟨0, trivial⟩
  sep _ _ := (R.separated i).allEq _ _
  complete _ _ := ⟨0, fun _ => trivial⟩
  run_zero _ := rfl
  run_add _ _ _ := rfl
  run_mem _ := fun _ => trivial
  bar _ _ := R.obj i
  see _ _ := (⊤ : AddSubgroup (R.carrier i)).subtype
  surj _ _ y := ⟨⟨y, trivial⟩, rfl⟩
  see_eq_zero _ := iff_of_true ((R.separated i).allEq _ _) trivial
  trim_ex _ _ := ⟨(R.obj i).id, fun _ => rfl⟩
  slide_ex _ _ _ := ⟨id, (R.obj i).id.isHom, fun _ => rfl⟩

end Realizations
end ShaRC2
end


/-! The degree of a separated object here is its sole cut value, normalized
at the bottom. Labels carry actual object presentations. We check all the
laws of WC.Sound, including the local defect inequality. -/
noncomputable section
namespace ShaRC2
open Filter Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Realizations

variable {V : Type} {wt : V → ℝ}

structure DeckData (wt : V → ℝ) where
  cold : Realizations
  hot : Realizations
  pos : ∀ v, 0 < wt v

namespace DeckData
variable (S : DeckData wt)

def work : WC wt where
  pos := S.pos
  C := S.cold.stage
  H _ := S.hot.stage
  motion _ := S.hot.motion
  unit _ := rfl
  cFull := S.cold.full
  cBounded := S.cold.bounded
  hFull _ := S.hot.full
  hBounded _ := S.hot.bounded
  Label F := S.cold.Presentation F.obj
  d _ U := ↑(len U)
  prodLabel {F J} _ _ := {
    red := fun _ _ => ⊥
    mono := fun _ _ _ _ => le_rfl
    label := (F.obj.prod J.obj).mark }
  piLabel {ι _ F} _ := {
    red := fun _ _ => ⊥
    mono := fun _ _ _ _ => le_rfl
    label := (S.cold.stage.pi fun i => (F i).obj).mark }
  subLabel _ U _ := U.sub.mark
  quotLabel _ U _ := U.quot.mark

def garment (F : S.work.Face) : S.work.Coat F where
  origin := F.base
  near := Eventually.of_forall fun _ => rfl
  label := F.obj.mark

theorem deg (A : S.work.Bundle) (X : A.obj.Cut) : A.deg X = 0 := by
  have h (v : V) : (A.red v X).idx (A.base v) (A.coat.origin v) = 0 :=
    Realizations.idx (R := S.hot) _ _ _
  have hd : S.work.d A.coat.label X = 0 := by
    change (↑(len X) : WithBot ℝ) = 0
    exact WithBot.coe_zero
  simp only [WC.Bundle.deg,hd,h,mul_zero,finsum_zero,WithBot.coe_zero,add_zero]

variable {S}

theorem fee {A B : S.work.Bundle} {f : Stage.Obj.Hom A.obj B.obj} {k : ℝ} :
    A.Fee B f k ↔ 0 ≤ k := by
  erw [WC.Bundle.Fee,S.deg,zero_add,← WithBot.coe_zero,WithBot.coe_le_coe]

theorem integral {A B : S.work.Bundle} {f : Stage.Obj.Hom A.obj B.obj} :
    A.Integral B f := fee.mpr le_rfl

theorem sync {A B : S.work.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    {v} {g : Tower.Hom (A.loc v) (B.loc v)} : A.Sync B f v g :=
  fun x y => iff_of_true (at_sub (R := S.hot) _ _) (tower_eq (R := S.hot) _ _)

theorem spec {A B : S.work.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    {v} {g : Tower.Hom (A.loc v) (B.loc v)} : A.Spec B f v g :=
  ⟨sync, fun _ _ => at_lat (R := S.hot) _ _⟩

theorem defect {A B : S.work.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    {v} {g : Tower.Hom (A.loc v) (B.loc v)} (h : A.Spec B f v g)
    (X : A.obj.Cut) (Y : B.obj.Cut) (d : ℝ) : h.defect X Y d = 0 := by
  unfold WC.Bundle.Spec.defect
  exact sub_self (0 : ℝ)

variable (S)

theorem sound : S.work.Sound where
  rank_red A v X := by
    exact Realizations.rank (R := S.hot) (A.red v X)
  red_top _ _ := sub_eq (R := S.hot) _ _
  red_bot _ _ := sub_eq (R := S.hot) _ _
  deg_bot _ := S.deg _ _
  good_top A := by
    rw [WC.Bundle.Good, S.deg, ← WithBot.coe_zero]
    exact WithBot.coe_ne_bot
  deg_bdd A := ⟨0, fun X => by rw [S.deg, WithBot.coe_zero]⟩
  usc A r := by
    simp_rw [S.deg]
    by_cases h : (↑r : WithBot ℝ) ≤ 0
    · simpa only [h,Set.ofPred_true] using (isClosed_univ : IsClosed (Set.univ : Set A.obj.Cut))
    · simpa only [h,Set.ofPred_false] using (isClosed_empty : IsClosed (∅ : Set A.obj.Cut))
  deg_sub _ _ _ _ := (S.deg _ _).trans (S.deg _ _).symm
  deg_quot A U h X := by
    have h0 : A.price U = 0 := A.price_eq ((S.deg A U).trans WithBot.coe_zero.symm)
    erw [S.deg, h0, neg_zero, WithBot.coe_zero, add_zero]
  deg_prod _ _ _ _ := by erw [S.deg, add_zero]
  red_prod _ _ _ _ _ := sub_eq (R := S.hot) _ _
  rebate {A B f k} h X Y s z hz := by
    have bound : ∑ v ∈ s, wt v * z v ≤ k := by
      apply le_trans _ (fee.mp h)
      refine Finset.sum_nonpos fun v hv => mul_nonpos_of_nonneg_of_nonpos (S.pos v).le ?_
      obtain ⟨g,d,q,t⟩ := hz v hv
      exact t.trans_eq (defect q X Y d)
    simp only [S.deg, add_zero, zero_add]
    exact WithBot.coe_le_coe.mpr bound
  specialize _ _ := spec
  carries := by intro A B f v g h X Y hl x hx; exact at_sub (R := S.hot) (B.red v Y) (g x)
  compFee h h' := fee.mpr (add_nonneg (fee.mp h) (fee.mp h'))
  addFee h h' := fee.mpr (add_nonneg (fee.mp h) (fee.mp h'))
  negFee h := fee.mpr (fee.mp h)
  compSync _ _ := sync
  addSync _ _ := sync
  negSync _ := sync
  transport_ex _ {G} _ := ⟨S.garment G,integral,integral,fun _ => spec⟩
  integral_id _ := integral
  spec_id _ _ := spec
  integral_zero _ _ := integral
  spec_zero _ _ _ := spec
  integral_fst _ _ := integral
  spec_fst _ _ _ := spec
  integral_snd _ _ := integral
  spec_snd _ _ _ := spec
  integral_inl _ _ := integral
  spec_inl _ _ _ := spec
  integral_inr _ _ := integral
  spec_inr _ _ _ := spec
  integral_incl _ _ _ := integral
  spec_incl _ _ _ _ := spec
  integral_proj _ _ _ := integral
  spec_proj _ _ _ _ := spec
  integral_eval _ _ := integral
  spec_eval _ _ _ := spec
  integral_single _ _ := integral
  spec_single _ _ _ := spec

end DeckData
end ShaRC2
end


/-!
The plot requirement for a product of zones in the frozen HX system
only asks that each inner family be legal. Taking a singleton inner
family therefore makes *every* two-valued family of lengths internal.
The standard cut of a hyperfinite interval rules this out for distinct
values. This argument is specific to the formal interface here.

The payload evaluation lemma and its two elementary helpers are from
Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle (Apache-2.0).
They are repeated here because they are private in the source module.
-/

noncomputable section
namespace ShaRcCollapse
open Filter Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W2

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

open GermKit

private def bound (s : Sample) := max s.idx (horizonCount s.idx)
private abbrev Cells (s : Sample) := Fin (bound s)
private def box := Obj.ofToken (g Stage.first Cells)

private lemma boxTok : box.token = g Stage.first Cells :=
  Obj.token_ofToken _

private lemma boxFinite : IsHFinite box := by
  unfold IsHFinite
  rw [boxTok, G.map_g]
  have h : (fun s => Finite (Cells s)) = (fun _ : Sample => True) :=
    funext fun _ => eq_true inferInstance
  rw [h]
  rfl

private lemma boxCard : hcard box = W1.horizonN := by
  unfold hcard
  rw [boxTok, G.map_g]
  have h : (fun s => Nat.card (Cells s)) = bound := by
    funext s
    exact Nat.card_fin _
  rw [h]
  rfl

def test : Probe :=
  ⟨box, ⟨boxFinite, 1, by
    change hcard box ≤ W1.horizonN ^ 1
    rw [boxCard, pow_one]⟩⟩

private def atN (n : ℕ) (s : Sample) : Cells s :=
  ⟨min n (bound s - 1), by
    have h : 0 < bound s := (horizonCount_pos _).trans_le (le_max_right _ _)
    omega⟩

def standard (x : test) : Prop := ∃ n, payload x = pay Stage.first (atN n)

private def point (r : Reidx Stage.first) (v : ∀ s, Cells (r s)) : test :=
  fromPayload box (pay r.stage v) ((tok_pay _ _).trans ((g_reidx r Cells).trans boxTok.symm))

private theorem point_eq (r : Reidx Stage.first) (v : ∀ s, Cells (r s)) :
    payload (point r v) = pay r.stage v :=
  payload_fromPayload _ _

private def ident (j : Stage) : Reidx j := ⟨j, id, le_rfl, EventuallyEq.rfl⟩

/-- An internal equality class cannot be precisely the standard cut.
Take the greatest element in each finite equality class. If this gives
the standard integer n, its successor lies in that same class. -/
theorem noCut (f : Arr test.obj HReal) (h : ∀ x y : test, standard y →
    (ieval f x = ieval f y ↔ standard x)) : False := by
  classical
  have hf0 : (Arr test.obj HReal).token =
      g Stage.first (fun s => Cells s → ℝ) := by
    change (Arr box HReal).token = _
    rw [Arr, obj₂, Obj.token_ofToken, boxTok]
    rfl
  obtain ⟨r, F, hF⟩ := exists_pay ((tok_payload f).trans hf0)
  have ev (x : ∀ s, Cells (r s)) :
      payload (ieval f (point r x)) = pay r.stage (fun s => F s (x s)) :=
    ieval_spec f (point r x) (A := test.obj) (B := HReal)
      (α := Cells) (β := fun _ => ℝ) boxTok rfl
      (rf := r) (fv := F) hF.symm (rx := ident r.stage) (xv := x) (point_eq r x)
  let t (n : ℕ) (s : Sample) := atN n (r s)
  have ht (n : ℕ) : standard (point r (t n)) :=
    ⟨n, (point_eq r _).trans (pay_reidx r (atN n))⟩
  let S (s : Sample) : Finset (Cells (r s)) :=
    Finset.univ.filter fun z => F s z = F s (t 0 s)
  have ne (s : Sample) : (S s).Nonempty :=
    ⟨t 0 s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let m (s : Sample) := (S s).max' (ne s)
  have eq0 : ieval f (point r m) = ieval f (point r (t 0)) := by
    apply payload_inj
    rw [ev, ev]
    apply pay_eq.mpr
    exact Eventually.of_forall fun s => (Finset.mem_filter.mp ((S s).max'_mem (ne s))).2
  obtain ⟨n, hn⟩ := (h _ _ (ht 0)).mp eq0
  rw [point_eq, ← pay_reidx r (atN n)] at hn
  have hm : ∀ᶠ s in base r.stage, m s = t n s := pay_eq.mp hn
  have he := (h _ _ (ht 0)).mpr (ht (n+1))
  have hp := congrArg (payload (I := HReal)) he
  rw [ev, ev] at hp
  have he' : ∀ᶠ s in base r.stage, F s (t (n+1) s) = F s (t 0 s) := pay_eq.mp hp
  have hb : ∀ᶠ s in base Stage.first, n + 2 ≤ s.idx :=
    (idx_ge (fun _ => n + 2)).mono fun _ hw => hw
  obtain ⟨s, hs, hs', hlarge⟩ := (hm.and (he'.and (reidx_mono r hb))).exists
  have hle : t (n+1) s ≤ m s :=
    Finset.le_max' (S s) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'⟩)
  rw [hs] at hle
  change min (n + 1) (bound (r s) - 1) ≤ min n (bound (r s) - 1) at hle
  have : n + 2 ≤ bound (r s) := hlarge.trans (le_max_left _ _)
  omega

end ShaRcCollapse
end

noncomputable section
namespace ShaRcCollapse

open Filter Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaInitialV2.W2.HX
open GermKit

private theorem unitCard : hnatToReal (hcard (fixed Unit)) = 1 := by
  have he : hcard (fixed Unit) = std (Nat.card Unit) :=
    (germEquiv ℕ).symm_apply_apply (std (Nat.card Unit))
  rw [he, hnatToReal, hyMap_std]
  simp only [show Nat.card Unit = 1 from Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩, Nat.cast_one]
  rfl

private theorem unitFinite : IsHFinite (fixed Unit) := by
  change (gc Prop (Finite Unit)).1 = (gc Prop True).1
  rw [eq_true (inferInstance : Finite Unit)]

private theorem unitSmall (G : W1.Scale) : G.Small (fixed Unit) :=
  ⟨unitFinite, by
    change G.Mod (hnatToReal (hcard (fixed Unit)))
    rw [unitCard]
    exact ScaleExt.mod_one G⟩

private lemma allUnit (x y : fixed Unit) : x = y := by
  obtain ⟨j, a, b, ha, hb⟩ := hy_pair_germ (α := Unit) (β := Unit) x y
  rw [← ha, ← hb]
  exact germ_eq.mpr (Eventually.of_forall fun _ => Subsingleton.elim _ _)

section Zones
variable {G : W1.Scale} {κ : Sig G} (C : HXSys G κ) {A : κ.Wire}

/-- The projection of a singleton product is the original zone. -/
private lemma singleImage (U : C.Zone A) :
    C.imageZone (C.piZone (unitSmall G) (fun _ : fixed Unit => U))
      (Knobs.eval (fun _ : fixed Unit => A) (std ())) = U := by
  apply C.ext
  ext y
  let W := fun _ : fixed Unit => A
  let U' : ∀ i, C.Zone (W i) := fun _ => U
  have hG : (⊤ : Obs G).q.Small (fixed Unit) := unitSmall _
  rw [C.repr_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ((C.repr_pi hG (unitSmall G) (A := W) (U := U') x).mp hx) (std ())
  · intro hy
    let t : ∀ i, C.Pin ⊤ (W i) := fun _ => y
    refine ⟨C.tuple hG (A := W) t, ?_, C.tuple_eval hG (A := W) (x := t) (std ())⟩
    refine (C.repr_pi hG (unitSmall G) (A := W) (U := U') _).mpr ?_
    intro i
    rw [C.tuple_eval]
    exact hy

/-- The hypotheses on the inner families in legal_piZone are pointwise
in the outer parameter. The singleton product realizes every family. -/
private lemma zonePlot {P : Probe} (U : P → C.Zone A) :
    C.zoneSpace.plot (I := P) (fun i => Law.code (U i)) := by
  let W := fun _ : fixed Unit => A
  let ev0 := Knobs.eval W (std ())
  let V := fun i : P => C.piZone (unitSmall G) (A := W) (fun _ => U i)
  have hV : C.zoneSpace.plot (I := P) (fun i => Law.code (V i)) := by
    apply C.legal_piZone (P := P) (fun _ => fixed Unit) (fun _ => unitSmall G)
      (fun _ => W) (fun i _ => U i)
    · exact fun _ Q _ => AllLegal.legal_all A Q
    · exact fun i Q _ => AllLegal.legal_all (U i) Q
  have h := C.legal_imageZone (P := P) (fun _ => Knobs.pi W) (fun _ => A) V (fun _ => ev0)
    (AllLegal.legal_all (Knobs.pi W) P) (AllLegal.legal_all A P)
    hV (AllLegal.legal_all ev0 P)
  have he : (fun i : P => C.imageZone (V i) ev0) = U :=
    funext fun i => singleImage C (U i)
  exact he ▸ h

private lemma allEqualLength (U V : C.Zone A) : C.length U = C.length V := by
  classical
  by_contra hne
  let Z : test → C.Zone A := fun i => if standard i then U else V
  have h := C.legal_length (P := test) (fun _ => A) Z
    (AllLegal.legal_all A test) (zonePlot C Z)
  change ∃ w : test → Hy ℝ, IsInternal (A := test.obj) (B := HReal) w ∧
    ∀ i, G.Mod (w i) ∧ (C.length (Z i)).val = w i at h
  obtain ⟨w, ⟨f, he⟩, hw⟩ := h
  have read (i : test) : ieval f i = (C.length (Z i)).val :=
    (congrFun he i).symm.trans (hw i).2.symm
  apply noCut f
  intro x y hy
  rw [read, read, show Z y = U by simp [Z, hy]]
  by_cases hx : standard x
  · simp [Z, hx]
  · rw [show Z x = V by simp [Z, hx]]
    exact iff_of_false (fun h => hne (Subtype.ext h.symm)) hx

theorem zeroDim (V : C.Obj) : V.dim = 0 :=
  sub_eq_zero.mpr (allEqualLength C V.num V.den)

end Zones
end ShaRcCollapse
end


/-! We use the level `RC.here` of the *given* groups for both realizations.
In particular the collapse of a cut is proved from the HX laws, never
assumed as an extra hypothesis on the input curve. -/
noncomputable section
namespace ShaRC2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaInitialV2.W2.HX
open Realizations

variable {G : W1.Scale} {κ : Sig G} {C : HXSys G κ}

theorem quotient_eq (X : C.Obj) : X.num = X.den := by
  apply C.ext
  refine le_antisymm ((C.detect ⊤ X.den X.num (X.le ⊤)).mpr ?_) (X.le ⊤)
  change W1.Much G.v X.dim.val 1
  rw [ShaRcCollapse.zeroDim C X]
  rintro ⟨n,h⟩
  change |(1 : Hy ℝ)| ≤ max 2 |G.v| ^ n * |(0 : Hy ℝ)| at h
  simp at h <;> exact one_pos.not_ge h

theorem one_sub {X : C.Obj} (U V : X.Sub) : U = V := by
  have eq (W : X.Sub) : W.zone = X.den :=
    le_antisymm (W.hi.trans_eq (quotient_eq X)) W.lo
  have z := (eq U).trans (eq V).symm
  cases U
  cases V
  cases z
  rfl

theorem el_zero (X : C.Obj) (s : Obs G) (v : X.El s) : v = 0 := by
  refine Quotient.inductionOn v ?_
  intro x
  exact HXSys.Obj.view_eq_zero_iff.mpr (by rw [← quotient_eq X]; exact x.property)

theorem incl {X : C.Obj} {s : Obs G} (U : X.Sub) (x : X.El s) : U.contains x :=
  ⟨0, (C.repr s U.zone).zero_mem, (el_zero X s x).trans (el_zero X s _).symm⟩

theorem st_zero : HasSt (0 : G.R) 0 := by
  unfold HasSt
  rw [EmbedStd.zero]
  rintro ⟨n,h⟩
  simp at h <;> exact one_pos.not_ge h

def realize (X₀ : C.Obj) : Realizations where
  Index := C.Obj
  point := X₀
  carrier X := X.El (RC.here G)
  separated X := ⟨fun u v =>
    (el_zero X _ u).trans (el_zero X _ v).symm⟩

def cold (X₀ : C.Obj) : RC.Cold C (realize X₀).stage where
  mark X _ := ((realize X₀).obj X).mark
  hom {X Y} _ _ f := by
    refine ⟨⊤, fun p => iff_of_true Stage.Obj.Cut.mem_top ?_⟩
    exact ((realize X₀).separated Y).allEq _ _
  lifts {X} h w := ⟨⊥, fun z =>
    iff_of_true (by rw [el_zero X _ z]; exact w.zero_mem) (incl _ z)⟩
  cuts {X} h U := by
    refine ⟨⊤, ?_, fun z => iff_of_true Stage.Obj.Cut.mem_top (incl U z)⟩
    rw [one_sub U ⊤]
    change HasSt X.dim 0
    rw [ShaRcCollapse.zeroDim C X]
    exact st_zero

variable {κH : Sig G} {H : HXSys G κH} [HXSys.Rolls H]
  {t : Roof G} {R : Square.Curve C H t}
  {K : Type} [Field K] [NumberField K]

theorem leak_zero (V : Venue K R) (v : FinPlace K) (X : H.Obj) (U U' : X.Sub) :
    V.leak v X U U' = 0 := by
  unfold Venue.leak HXSys.Obj.Sub.leak
  rw [one_sub (HXSys.Obj.Sub.inf _ _) (((V.panel v X).image U)), sub_self, mul_zero]

def heat (Y₀ : H.Obj) (V : Venue K R) (v : FinPlace K) :
    RC.Heat H (ScaleExt.res G t.bar) (V.leak v) (realize Y₀).motion where
  loc Y _ := (realize Y₀).tower Y
  lat _ _ := 0
  map _ _ _ := 0
  map_id _ := hom_eq _ _
  map_add _ _ _ _ _ _ := hom_eq _ _
  map_comp _ _ _ _ _ _ _ := hom_eq _ _
  inf _ _ _ _ _ := lat_eq _ _
  sup _ _ _ _ _ := lat_eq _ _
  roll _ _ _ _ _ := lat_eq _ _
  preimage _ _ _ _ _ z :=
    iff_of_true (at_lat _ _) ⟨at_lat _ _,at_lat _ _⟩
  image _ _ _ _ _ _ _ :=
    SetLike.ext fun x => by
      rw [tower_eq (R := realize Y₀) x 0]
      exact iff_of_true (AddSubgroup.zero_mem _) (AddSubgroup.zero_mem _)
  measure _ _ _ _ _ := by
    rw [leak_zero]
    unfold gap
    rw [lat_eq (_ ⊓ _) _, sub_self]
    exact st_zero

end ShaRC2
end


noncomputable section
namespace ShaRC2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaInitialV2.W2.HX
open Realizations

theorem ordinary {x y : ℝ} (h : W1.AlmostLE 2 (std x) (std y)) : x ≤ y := by
  by_contra! hxy
  have hp : 0 < x - y := sub_pos.mpr hxy
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((x - y)⁻¹) (by norm_num : (1 : ℝ) < 2)
  have hn' : 1 ≤ (2 : ℝ)^n * (x - y) := by
    exact (div_le_iff₀ hp).mp (by rw [one_div]; exact hn.le)
  have hs : (1 : Hy ℝ) ≤ (2 : Hy ℝ)^n * (std x - std y) := by
    have hh : ScaleExt.stdHom 1 ≤ ScaleExt.stdHom (2^n * (x - y)) :=
      std_strictMono.monotone hn'
    rw [map_one, map_mul, map_pow, map_ofNat, map_sub] at hh
    exact hh
  apply h
  refine ⟨n, ?_⟩
  have pos := sub_pos.mpr (std_strictMono hxy)
  rw [abs_one, max_eq_left pos.le, abs_of_pos pos, show |(2 : Hy ℝ)| = 2 by norm_num,
    max_eq_left le_rfl]
  exact hs

variable {G : W1.Scale} {κ : Sig G} {C : HXSys G κ}
  {κH : Sig G} {H : HXSys G κH} [HXSys.Rolls H]
  {t : Roof G} {R : Square.Curve C H t}
  {K : Type} [Field K] [NumberField K]

theorem level (deep : W1.Much 2 1 t.bar) :
    W1.Much 2 1 (ScaleExt.res G t.bar).val ∧ 0 < ScaleExt.res G t.bar := by
  have hm : G.Mod t.bar := by
    obtain ⟨n,hn⟩ := ScaleExt.mod_iff.mp t.bar_bounds.2
    obtain ⟨m,hm⟩ := ScaleExt.mod_iff.mp t.r_le_G
    refine ScaleExt.mod_iff.mpr ⟨m*n, ?_⟩
    rw [pow_mul]
    exact hn.trans (pow_le_pow_left₀ (ScaleExt.v_pos _).le ((le_abs_self _).trans hm) _)
  have hclose := ScaleExt.tiny_iff.mp (ScaleExt.res_approx hm) 0
  rw [pow_zero, inv_one] at hclose
  have lower (n : ℕ) : (2 : Hy ℝ)^n < t.bar := by
    by_contra! hn
    apply deep
    refine ⟨n, ?_⟩
    rw [abs_one,mul_one,abs_of_pos t.bar_bounds.1,show |(2 : Hy ℝ)| = 2 by norm_num,
      max_eq_left le_rfl]
    exact hn
  have b : 0 < (ScaleExt.res G t.bar).val := by
    have e := lower 0
    rw [pow_zero] at e
    linarith [(abs_lt.mp hclose).2]
  refine ⟨?_,b⟩
  rintro ⟨n,hn⟩
  rw [abs_of_pos b,abs_one,mul_one,show |(2 : Hy ℝ)| = 2 by norm_num,max_eq_left le_rfl] at hn
  have e := lower (n+1)
  rw [pow_succ] at e
  linarith [(abs_lt.mp hclose).2,one_le_pow₀ (by norm_num : (1 : Hy ℝ) ≤ 2) (n := n)]

theorem dz {X X'} (a : R.Bundle X X') (U : X.Sub) : a.d U = 0 := by
  rw [one_sub U ⊥]
  exact sub_self _

theorem pz {X X' Y Y'} (a : R.Bundle X X') (b : R.Bundle Y Y') (f : HXSys.Obj.Hom X Y) :
    a.pole b f = 0 := by
  unfold Square.Curve.Bundle.pole Square.Curve.Bundle.vol
  rw [dz,dz,sub_zero]


def data (wt : FinPlace K → ℝ) (weight : ∀ v : FinPlace K, wt v = VPlaceWeight v.2)
    (X₀ : C.Obj) (Y₀ : H.Obj) : DeckData wt :=
  ⟨realize X₀, realize Y₀, fun v => (VPlaceWeight_pos v.2).trans_eq (weight v).symm⟩

def panelDeck (V : Venue K R) (deep : W1.Much 2 1 t.bar)
    (pays : ∀ p : Nat.Primes, std p ∈ t.pays) (X₀ : C.Obj) (Y₀ : H.Obj) :
    RCPortal.Deck V (realize X₀).stage (fun _ => (realize Y₀).motion) where
  cold := cold X₀
  hot := heat Y₀ V
  panel _ {_ _} _ := hom_eq (R := realize Y₀) _ _
  deep := (level (t := t) deep).1
  deep_pos := (level (t := t) deep).2
  pays := pays

def portal (V : Venue K R) (wt : FinPlace K → ℝ)
    (weight : ∀ v : FinPlace K, wt v = VPlaceWeight v.2)
    (deep : W1.Much 2 1 t.bar) (pays : ∀ p : Nat.Primes, std p ∈ t.pays)
    (X₀ : C.Obj) (Y₀ : H.Obj) : RCPortal V (data wt weight X₀ Y₀).work where
  toDeck := panelDeck V deep pays X₀ Y₀
  weight := weight
  contourLaw := by
    constructor
    intro X X' a hf obj loc l k
    refine ⟨fun _ _ => ⊥,fun _ _ _ _ => le_rfl,?_⟩
    intro v U I J hI hJ
    apply SetLike.ext
    intro x
    rw [tower_eq (R := realize Y₀) x 0]
    exact iff_of_true (AddSubgroup.zero_mem _) (AddSubgroup.zero_mem _)
  coat := fun {_ _ _ F} _ => (data wt weight X₀ Y₀).garment F
  bias₀ := fun _ => 0
  lower₀ := by
    intro X X' a F s U r h
    rw [dz] at h
    have e : r ≤ 0 := ordinary (x := r) (y := 0) h
    erw [(data wt weight X₀ Y₀).deg,sub_zero,← WithBot.coe_zero]
    exact WithBot.coe_le_coe.mpr e
  attain₀ := by
    intro X X' a F s U r h
    erw [(data wt weight X₀ Y₀).deg,← WithBot.coe_zero] at h
    have er : 0 = r := WithBot.coe_injective h
    refine ⟨⊥, (realize X₀).cut _ _, ?_⟩
    rw [dz, ← er,add_zero]
    exact st_zero
  fee₀ := by
    intro X X' Y Y' F J a b s z f k h
    rw [pz] at h
    exact DeckData.fee.mpr (ordinary (x := 0) (y := k) h)
  sync₀ := by
    intros
    exact DeckData.sync

end ShaRC2

theorem Conjectures.Bsd.ShaV2RcPortal : (Conjectures.Bsd.ShaInitialV2.W2.RCPortalTheory) := by
  constructor
  intro G κ C κH H rolls t R compact graded free K fld nf V wt weight deep pays any
  obtain ⟨X,X',a,_⟩ := any
  let Y := X' (Conjectures.Bsd.ShaAvArenaV2.NSA.std (⟨2, Nat.prime_two⟩ : Nat.Primes))
  exact ⟨_, (ShaRC2.data wt weight X Y).sound, ⟨ShaRC2.portal V wt weight deep pays X Y⟩⟩
end

