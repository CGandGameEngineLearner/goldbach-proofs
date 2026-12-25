import Conjectures.Bsd.ShaAvJetsComplete.M11bMountControl
import Conjectures.Bsd.ShaAvJetsComplete.M10ArchFrame
import Conjectures.Bsd.ShaAvJetsComplete.M06FiniteApi
import Mathlib.Algebra.Polynomial.Taylor

/-!
`WorkshopV` port lemmas, `Translation` matrix, `Sized` bounds for `pJ`/`pK`,
`Raw.Factory` helpers, `wheelV`, `WorkshopV.{bend, raw, term, ride, hub}`,
`TriV` algebra, `shareV`, `clears`, `shift`, `decay`, and `shift_translate`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/SF/Jets/{Pool,Wheel,Mount,Pricing,PShift}.lean
  OAI/NumberTheory/ShaFiniteness/Jets/Translation.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit hiding G
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.Pas Conjectures.Bsd.ShaAvArenaV2.Jets
open Filter Classical Polynomial

/-! ## Local helpers -/

namespace JetsW3

private lemma d_eq_heq {α β : Type} {a : α} {b : β}
    (h : (⟨α, a⟩ : NSA.GermKit.D.{0}) = ⟨β, b⟩) : α = β ∧ HEq a b := by
  cases h; exact ⟨rfl, HEq.rfl⟩

private lemma d_mk_eq_of_heq {α β : Type} {a : α} {b : β}
    (hα : α = β) (hab : HEq a b) : (⟨α, a⟩ : NSA.GermKit.D.{0}) = ⟨β, b⟩ := by
  subst hα; cases eq_of_heq hab; rfl

private lemma payload_fromPayload {I : Obj.{0}} (d : NSA.GermKit.G NSA.GermKit.D.{0})
    (h : tok d = I.token) : payload (fromPayload I d h) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, h⟩)

private lemma germEquiv_hyMap_g {α β : Type} (f : α → β) {n : Hy α} {s : Stage} {nv : Sample → α}
    (hn : GermKit.g s nv = germEquiv α n) :
    germEquiv β (hyMap f n) = GermKit.g s (fun k => f (nv k)) := by
  rw [hyMap, ← hn, G.map_g, Equiv.apply_symm_apply]

private lemma fixed_tok_g (α : Type) (s : Stage) :
    (fixed α).token = GermKit.g s (fun _ => α) := by
  change gc Type α = GermKit.g s (fun _ => α)
  exact Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl))

private lemma port_fst_heq {A₁ A₂ B₁ B₂ : Type} (eA : A₁ = A₂) (eB : B₁ = B₂) :
    HEq (Port.fst : Port (A₁ × B₁) A₁) (Port.fst : Port (A₂ × B₂) A₂) := by
  subst eA; subst eB; exact HEq.rfl

private lemma port_snd_heq {A₁ A₂ B₁ B₂ : Type} (eA : A₁ = A₂) (eB : B₁ = B₂) :
    HEq (Port.snd : Port (A₁ × B₁) B₁) (Port.snd : Port (A₂ × B₂) B₂) := by
  subst eA; subst eB; exact HEq.rfl

private lemma port_sub_heq {S₁ S₂ A₁ A₂ B₁ B₂ : Type}
    {x₁ : Port S₁ A₁} {x₂ : Port S₂ A₂} {y₁ : Port A₁ B₁} {y₂ : Port A₂ B₂}
    (eS : S₁ = S₂) (eA : A₁ = A₂) (eB : B₁ = B₂)
    (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) : HEq (x₁.sub y₁) (x₂.sub y₂) := by
  subst eS; subst eA; subst eB
  cases eq_of_heq hx; cases eq_of_heq hy
  exact HEq.rfl

private lemma port_pair_heq {S₁ S₂ A₁ A₂ B₁ B₂ : Type}
    {x₁ : Port S₁ A₁} {x₂ : Port S₂ A₂} {y₁ : Port S₁ B₁} {y₂ : Port S₂ B₂}
    {h₁ : x₁.Orth y₁} {h₂ : x₂.Orth y₂}
    (eS : S₁ = S₂) (eA : A₁ = A₂) (eB : B₁ = B₂)
    (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) : HEq (x₁.pair y₁ h₁) (x₂.pair y₂ h₂) := by
  subst eS; subst eA; subst eB
  cases eq_of_heq hx; cases eq_of_heq hy
  exact HEq.rfl

theorem hpSub_pay {S A B : Obj.{0}} (x : HP S A) (y : HP A B)
    {s : Stage} {α β γ : Sample → Type}
    (hS : S.token = GermKit.g s α) (hA : A.token = GermKit.g s β)
    (hB : B.token = GermKit.g s γ)
    {xv : ∀ k, Port (α k) (β k)} {yv : ∀ k, Port (β k) (γ k)}
    (hx : payload x = pay s xv) (hy : payload y = pay s yv) :
    ∃ (r : Reidx s) (zv : ∀ k, Port (α (r k)) (γ (r k))),
      payload (hpSub x y) = pay r.stage zv ∧
      ∀ᶠ k in base r.stage, zv k = (xv (r k)).sub (yv (r k)) := by
  let s0 := (support S.token).joint ((support A.token).joint (support B.token))
  let α0 := (support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)).choose
  let β0 := (support_le (d := A.token) (j := s0)
    ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose
  let γ0 := (support_le (d := B.token) (j := s0)
    ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose
  have hS0 : GermKit.g s0 α0 = S.token :=
    (support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)).choose_spec
  have hA0 : GermKit.g s0 β0 = A.token :=
    (support_le (d := A.token) (j := s0)
      ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose_spec
  have hB0 : GermKit.g s0 γ0 = B.token :=
    (support_le (d := B.token) (j := s0)
      ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose_spec
  have hPx0 : (HP S A).token = GermKit.g s0 (fun k => Port (α0 k) (β0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hS0, ← hA0]; rfl
  have hPy0 : (HP A B).token = GermKit.g s0 (fun k => Port (β0 k) (γ0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hA0, ← hB0]; rfl
  let px := exists_pay ((tok_payload x).trans hPx0)
  let rx := px.choose; let xv0 := px.choose_spec.choose
  let py := exists_pay ((tok_payload y).trans (hPy0.trans (g_reidx rx _).symm))
  let ry := py.choose; let yv0 := py.choose_spec.choose
  let w := s.joint ry.stage
  let q1 : Reidx s := Reidx.grow (Stage.le_joint_left s ry.stage)
  let q0 : Reidx ry.stage := Reidx.grow (Stage.le_joint_right s ry.stage)
  have hS_eq : (fun k => α0 (rx (ry (q0 k)))) =ᶠ[base w] (fun k => α (q1 k)) := by
    apply geq.mp
    change GermKit.g q0.stage _ = GermKit.g q1.stage _
    rw [g_reidx q0 (fun k => α0 (rx (ry k))), g_reidx ry (fun k => α0 (rx k)), g_reidx rx α0,
      hS0, hS, g_reidx q1 α]
  have hA_eq : (fun k => β0 (rx (ry (q0 k)))) =ᶠ[base w] (fun k => β (q1 k)) := by
    apply geq.mp
    change GermKit.g q0.stage _ = GermKit.g q1.stage _
    rw [g_reidx q0 (fun k => β0 (rx (ry k))), g_reidx ry (fun k => β0 (rx k)), g_reidx rx β0,
      hA0, hA, g_reidx q1 β]
  have hB_eq : (fun k => γ0 (rx (ry (q0 k)))) =ᶠ[base w] (fun k => γ (q1 k)) := by
    apply geq.mp
    change GermKit.g q0.stage _ = GermKit.g q1.stage _
    rw [g_reidx q0 (fun k => γ0 (rx (ry k))), g_reidx ry (fun k => γ0 (rx k)), g_reidx rx γ0,
      hB0, hB, g_reidx q1 γ]
  have hx_eq : (fun k => (⟨Port (α0 (rx (ry (q0 k)))) (β0 (rx (ry (q0 k)))), xv0 (ry (q0 k))⟩ :
      NSA.GermKit.D.{0})) =ᶠ[base w]
      (fun k => ⟨Port (α (q1 k)) (β (q1 k)), xv (q1 k)⟩) := by
    apply geq.mp
    have e1 := px.choose_spec.choose_spec.trans hx
    rw [← pay_reidx ry xv0, ← pay_reidx q0 (fun k => xv0 (ry k)), ← pay_reidx q1 xv] at e1
    exact e1
  have hy_eq : (fun k => (⟨Port (β0 (rx (ry (q0 k)))) (γ0 (rx (ry (q0 k)))), yv0 (q0 k)⟩ :
      NSA.GermKit.D.{0})) =ᶠ[base w]
      (fun k => ⟨Port (β (q1 k)) (γ (q1 k)), yv (q1 k)⟩) := by
    apply geq.mp
    have e2 := py.choose_spec.choose_spec.trans hy
    rw [← pay_reidx q0 yv0, ← pay_reidx q1 yv] at e2
    exact e2
  have hpay_eq : payload (hpSub x y) =
      pay w (fun k => (xv (q1 k)).sub (yv (q1 k))) := by
    have hraw : payload (hpSub x y) = pay ry.stage (fun k => (xv0 (ry k)).sub (yv0 k)) := by
      unfold hpSub; exact payload_fromPayload _ _
    rw [hraw, ← pay_reidx q0 (fun k => (xv0 (ry k)).sub (yv0 k))]
    change pay w (fun k => (xv0 (ry (q0 k))).sub (yv0 (q0 k))) = pay w _
    apply geq.mpr
    refine (hS_eq.and (hA_eq.and (hB_eq.and (hx_eq.and hy_eq)))).mono
      fun k ⟨eS, eA, eB, ex, ey⟩ => ?_
    dsimp only at eS eA eB ex ey
    exact d_mk_eq_of_heq (congrArg₂ Port eS eB)
      (port_sub_heq eS eA eB (d_eq_heq ex).2 (d_eq_heq ey).2)
  exact ⟨q1, fun k => (xv (q1 k)).sub (yv (q1 k)), hpay_eq, Eventually.of_forall fun _ => rfl⟩

lemma hpFst_pay_at {A B : Obj.{0}} {s : Stage} {α β : Sample → Type}
    (hA : A.token = GermKit.g s α) (hB : B.token = GermKit.g s β) :
    payload (hpFst (A := A) (B := B)) =
      pay s (fun k => (Port.fst : Port (α k × β k) (α k))) := by
  let pt := obj_pair_tok A B
  let spt := pt.choose; let αpt := pt.choose_spec.choose
  let βpt := pt.choose_spec.choose_spec.choose
  have hApt : A.token = GermKit.g spt αpt := pt.choose_spec.choose_spec.choose_spec.1
  have hBpt : B.token = GermKit.g spt βpt := pt.choose_spec.choose_spec.choose_spec.2
  have hraw : payload (hpFst (A := A) (B := B)) =
      pay spt (fun k => (Port.fst : Port (αpt k × βpt k) (αpt k))) := by
    unfold hpFst; exact payload_fromPayload _ _
  let ws := spt.joint s
  let qpt : Reidx spt := Reidx.grow (Stage.le_joint_left spt s)
  let qs : Reidx s := Reidx.grow (Stage.le_joint_right spt s)
  have eA : (fun k => αpt (qpt k)) =ᶠ[base ws] (fun k => α (qs k)) := by
    apply geq.mp
    change GermKit.g qpt.stage _ = GermKit.g qs.stage _
    rw [g_reidx qpt αpt, ← hApt, hA, g_reidx qs α]
  have eB : (fun k => βpt (qpt k)) =ᶠ[base ws] (fun k => β (qs k)) := by
    apply geq.mp
    change GermKit.g qpt.stage _ = GermKit.g qs.stage _
    rw [g_reidx qpt βpt, ← hBpt, hB, g_reidx qs β]
  rw [hraw, ← pay_reidx qpt, ← pay_reidx qs]
  apply geq.mpr
  refine (eA.and eB).mono fun k ⟨ea, eb⟩ => ?_
  dsimp only at ea eb
  exact d_mk_eq_of_heq (congrArg₂ Port (congrArg₂ Prod ea eb) ea) (port_fst_heq ea eb)

lemma hpSnd_pay_at {A B : Obj.{0}} {s : Stage} {α β : Sample → Type}
    (hA : A.token = GermKit.g s α) (hB : B.token = GermKit.g s β) :
    payload (hpSnd (A := A) (B := B)) =
      pay s (fun k => (Port.snd : Port (α k × β k) (β k))) := by
  let pt := obj_pair_tok A B
  let spt := pt.choose; let αpt := pt.choose_spec.choose
  let βpt := pt.choose_spec.choose_spec.choose
  have hApt : A.token = GermKit.g spt αpt := pt.choose_spec.choose_spec.choose_spec.1
  have hBpt : B.token = GermKit.g spt βpt := pt.choose_spec.choose_spec.choose_spec.2
  have hraw : payload (hpSnd (A := A) (B := B)) =
      pay spt (fun k => (Port.snd : Port (αpt k × βpt k) (βpt k))) := by
    unfold hpSnd; exact payload_fromPayload _ _
  let ws := spt.joint s
  let qpt : Reidx spt := Reidx.grow (Stage.le_joint_left spt s)
  let qs : Reidx s := Reidx.grow (Stage.le_joint_right spt s)
  have eA : (fun k => αpt (qpt k)) =ᶠ[base ws] (fun k => α (qs k)) := by
    apply geq.mp
    change GermKit.g qpt.stage _ = GermKit.g qs.stage _
    rw [g_reidx qpt αpt, ← hApt, hA, g_reidx qs α]
  have eB : (fun k => βpt (qpt k)) =ᶠ[base ws] (fun k => β (qs k)) := by
    apply geq.mp
    change GermKit.g qpt.stage _ = GermKit.g qs.stage _
    rw [g_reidx qpt βpt, ← hBpt, hB, g_reidx qs β]
  rw [hraw, ← pay_reidx qpt, ← pay_reidx qs]
  apply geq.mpr
  refine (eA.and eB).mono fun k ⟨ea, eb⟩ => ?_
  dsimp only at ea eb
  exact d_mk_eq_of_heq (congrArg₂ Port (congrArg₂ Prod ea eb) eb) (port_snd_heq ea eb)

private lemma hpOrth_of_pay {S A B : Obj.{0}} {x : HP S A} {y : HP S B}
    {s : Stage} {α β γ : Sample → Type}
    (hS : S.token = GermKit.g s α) (hA : A.token = GermKit.g s β) (hB : B.token = GermKit.g s γ)
    {xv : ∀ k, Port (α k) (β k)} {yv : ∀ k, Port (α k) (γ k)}
    (hx : payload x = pay s xv) (hy : payload y = pay s yv)
    (he : ∀ᶠ k in base s, (xv k).Orth (yv k)) : hpOrth x y :=
  (OpAlg.hpOrth_iff_pay hS hA hB hx hy).mpr he

private lemma hpOrth_destr {S A B : Obj.{0}} {x : HP S A} {y : HP S B} (ho : hpOrth x y) :
    ∃ (s : Stage) (α β γ : Sample → Type)
      (xv : ∀ k, Port (α k) (β k)) (yv : ∀ k, Port (α k) (γ k)),
      (∀ᶠ k in base s, (xv k).Orth (yv k)) ∧
      S.token = GermKit.g s α ∧ A.token = GermKit.g s β ∧ B.token = GermKit.g s γ ∧
      payload x = pay s xv ∧ payload y = pay s yv := by
  let s0 := (support S.token).joint ((support A.token).joint (support B.token))
  let α0 := (support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)).choose
  let β0 := (support_le (d := A.token) (j := s0)
    ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose
  let γ0 := (support_le (d := B.token) (j := s0)
    ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose
  have hS0 : S.token = GermKit.g s0 α0 :=
    (support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)).choose_spec.symm
  have hA0 : A.token = GermKit.g s0 β0 :=
    (support_le (d := A.token) (j := s0)
      ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose_spec.symm
  have hB0 : B.token = GermKit.g s0 γ0 :=
    (support_le (d := B.token) (j := s0)
      ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose_spec.symm
  have hPx0 : (HP S A).token = GermKit.g s0 (fun k => Port (α0 k) (β0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, hS0, hA0]; rfl
  have hPy0 : (HP S B).token = GermKit.g s0 (fun k => Port (α0 k) (γ0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, hS0, hB0]; rfl
  obtain ⟨rx, xv, hx⟩ := exists_pay ((tok_payload x).trans hPx0)
  obtain ⟨ry, yv, hy⟩ := exists_pay ((tok_payload y).trans (hPy0.trans (g_reidx rx _).symm))
  let r := rx.comp ry
  have hS : S.token = GermKit.g ry.stage (fun k => α0 (r k)) := hS0.trans (g_reidx r α0).symm
  have hA : A.token = GermKit.g ry.stage (fun k => β0 (r k)) := hA0.trans (g_reidx r β0).symm
  have hB : B.token = GermKit.g ry.stage (fun k => γ0 (r k)) := hB0.trans (g_reidx r γ0).symm
  have hxr : payload x = pay ry.stage (fun k => xv (ry k)) := hx.symm.trans (pay_reidx ry xv).symm
  have hyr : payload y = pay ry.stage yv := hy.symm
  exact ⟨ry.stage, _, _, _, _, _, (OpAlg.hpOrth_iff_pay hS hA hB hxr hyr).mp ho, hS, hA, hB, hxr, hyr⟩

def ipair {A B : Obj.{0}} (a : A) (b : B) : ProdObj A B :=
  let pt := obj_pair_tok A B
  let spt := pt.choose; let α := pt.choose_spec.choose; let β := pt.choose_spec.choose_spec.choose
  have hA : A.token = GermKit.g spt α := pt.choose_spec.choose_spec.choose_spec.1
  have hB : B.token = GermKit.g spt β := pt.choose_spec.choose_spec.choose_spec.2
  let pa := exists_pay ((tok_payload a).trans hA)
  let ra := pa.choose; let av := pa.choose_spec.choose
  let pb := exists_pay ((tok_payload b).trans (hB.trans (g_reidx ra β).symm))
  let rb := pb.choose; let bv := pb.choose_spec.choose
  fromPayload _ (pay rb.stage (fun k => (av (rb k), bv k)))
    ((tok_pay ..).trans (by
      rw [ProdObj, obj₂, Obj.token_ofToken, hA, hB]
      change GermKit.g rb.stage (fun k => α (ra (rb k)) × β (ra (rb k))) = _
      rw [g_reidx rb (fun k => α (ra k) × β (ra k)), g_reidx ra (fun k => α k × β k)]; rfl))

private lemma port_coord_orth {ι : Type*} [DecidableEq ι] (T : ι → Type*) {i j : ι} (h : i ≠ j) :
    (Port.coord T i).Orth (Port.coord T j) where
  free s a := Function.update_of_ne h.symm a s
  other s b := Function.update_of_ne h b s
  put s a b := (Function.update_comm h.symm b a s).symm

lemma hpPair_pay_at {S A B : Obj.{0}} (x : HP S A) (y : HP S B) (ho : hpOrth x y)
    {s : Stage} {α β γ : Sample → Type}
    (hS : S.token = GermKit.g s α) (hA : A.token = GermKit.g s β)
    (hB : B.token = GermKit.g s γ)
    {xv : ∀ k, Port (α k) (β k)} {yv : ∀ k, Port (α k) (γ k)}
    (hx : payload x = pay s xv) (hy : payload y = pay s yv) :
    ∃ (r : Reidx s) (hv : ∀ k, (xv (r k)).Orth (yv (r k))),
      payload (hpPair x y ho) = pay r.stage (fun k => (xv (r k)).pair (yv (r k)) (hv k)) := by
  have hraw : ∃ (s1 : Stage) (α1 β1 γ1 : Sample → Type)
      (xv1 : ∀ k, Port (α1 k) (β1 k)) (yv1 : ∀ k, Port (α1 k) (γ1 k))
      (hv1 : ∀ k, (xv1 k).Orth (yv1 k)),
      S.token = GermKit.g s1 α1 ∧ A.token = GermKit.g s1 β1 ∧ B.token = GermKit.g s1 γ1 ∧
      payload x = pay s1 xv1 ∧ payload y = pay s1 yv1 ∧
      payload (hpPair x y ho) = pay s1 (fun k => (xv1 k).pair (yv1 k) (hv1 k)) := by
    let s0 := (support S.token).joint ((support A.token).joint (support B.token))
    let α0 := (support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)).choose
    let β0 := (support_le (d := A.token) (j := s0)
      ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose
    let γ0 := (support_le (d := B.token) (j := s0)
      ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose
    have hS0 : GermKit.g s0 α0 = S.token :=
      (support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)).choose_spec
    have hA0 : GermKit.g s0 β0 = A.token :=
      (support_le (d := A.token) (j := s0)
        ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose_spec
    have hB0 : GermKit.g s0 γ0 = B.token :=
      (support_le (d := B.token) (j := s0)
        ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose_spec
    have hPx0 : (HP S A).token = GermKit.g s0 (fun k => Port (α0 k) (β0 k)) := by
      rw [HP, obj₂, Obj.token_ofToken, ← hS0, ← hA0]; rfl
    have hPy0 : (HP S B).token = GermKit.g s0 (fun k => Port (α0 k) (γ0 k)) := by
      rw [HP, obj₂, Obj.token_ofToken, ← hS0, ← hB0]; rfl
    let px := exists_pay ((tok_payload x).trans hPx0)
    let rx := px.choose; let xv0 := px.choose_spec.choose
    let py := exists_pay ((tok_payload y).trans (hPy0.trans (g_reidx rx _).symm))
    let ry := py.choose; let yv0 := py.choose_spec.choose
    let p0 : ∃ r : Reidx ry.stage, r.stage = ry.stage ∧ ∀ k, (xv0 (ry (r k))).Orth (yv0 (r k)) :=
      reindex_of_eventually ho |>.imp fun r hr => ⟨hr.1, hr.2⟩
    let rr := p0.choose; let hrr := p0.choose_spec.2
    let rc := (rx.comp ry).comp rr
    refine ⟨rr.stage, fun k => α0 (rc k), fun k => β0 (rc k), fun k => γ0 (rc k),
      fun k => xv0 (ry (rr k)), fun k => yv0 (rr k), hrr,
      hS0.symm.trans (g_reidx rc α0).symm,
      hA0.symm.trans (g_reidx rc β0).symm,
      hB0.symm.trans (g_reidx rc γ0).symm,
      px.choose_spec.choose_spec.symm.trans (pay_reidx (ry.comp rr) xv0).symm,
      py.choose_spec.choose_spec.symm.trans (pay_reidx rr yv0).symm, ?_⟩
    unfold hpPair; exact payload_fromPayload _ _
  obtain ⟨s1, α1, β1, γ1, xv1, yv1, hv1, hS1, hA1, hB1, hx1, hy1, hpair⟩ := hraw
  let w := s1.joint s
  let q1 : Reidx s1 := Reidx.grow (Stage.le_joint_left s1 s)
  let qs : Reidx s := Reidx.grow (Stage.le_joint_right s1 s)
  have eS : ∀ᶠ k in base w, α1 (q1 k) = α (qs k) :=
    geq.mp ((g_reidx q1 α1).trans (hS1.symm.trans (hS.trans (g_reidx qs α).symm)))
  have eA : ∀ᶠ k in base w, β1 (q1 k) = β (qs k) :=
    geq.mp ((g_reidx q1 β1).trans (hA1.symm.trans (hA.trans (g_reidx qs β).symm)))
  have eB : ∀ᶠ k in base w, γ1 (q1 k) = γ (qs k) :=
    geq.mp ((g_reidx q1 γ1).trans (hB1.symm.trans (hB.trans (g_reidx qs γ).symm)))
  have ex : ∀ᶠ k in base w, HEq (xv1 (q1 k)) (xv (qs k)) :=
    (geq.mp ((pay_reidx q1 xv1).trans (hx1.symm.trans (hx.trans (pay_reidx qs xv).symm)))).mono
      fun _ h => (d_eq_heq h).2
  have ey : ∀ᶠ k in base w, HEq (yv1 (q1 k)) (yv (qs k)) :=
    (geq.mp ((pay_reidx q1 yv1).trans (hy1.symm.trans (hy.trans (pay_reidx qs yv).symm)))).mono
      fun _ h => (d_eq_heq h).2
  have horth_ev : ∀ᶠ k in base w, (xv (qs k)).Orth (yv (qs k)) :=
    (eS.and (eA.and (eB.and (ex.and ey)))).mono fun k ⟨es, ea, eb, hx', hy'⟩ => by
      have aux : ∀ {S₁ S₂ A₁ A₂ B₁ B₂ : Type}
          {x₁ : Port S₁ A₁} {x₂ : Port S₂ A₂} {y₁ : Port S₁ B₁} {y₂ : Port S₂ B₂},
          S₁ = S₂ → A₁ = A₂ → B₁ = B₂ → HEq x₁ x₂ → HEq y₁ y₂ → x₁.Orth y₁ → x₂.Orth y₂ := by
        intro S₁ S₂ A₁ A₂ B₁ B₂ x₁ x₂ y₁ y₂ e1 e2 e3 hx'' hy'' h
        subst e1; subst e2; subst e3; cases eq_of_heq hx''; cases eq_of_heq hy''; exact h
      exact aux es ea eb hx' hy' (hv1 (q1 k))
  obtain ⟨r0, _, hr0⟩ := reindex_of_eventually horth_ev
  refine ⟨qs.comp r0, hr0, ?_⟩
  rw [hpair, ← pay_reidx (q1.comp r0)]
  apply geq.mpr
  refine ((eventually_reidx_iff r0 _).mpr (eS.and (eA.and (eB.and (ex.and ey))))).mono
    fun k ⟨es, ea, eb, hx', hy'⟩ => ?_
  dsimp only at es ea eb hx' hy' ⊢
  exact d_mk_eq_of_heq (congrArg₂ Port es (congrArg₂ Prod ea eb))
    (port_pair_heq es ea eb hx' hy')

private lemma port_eq_of_get_put {S A : Type} {x y : Port S A}
    (hg : x.get = y.get) (hp : x.put = y.put) : x = y := by
  cases x; cases y; congr

private lemma port_pair_sub_fst {S A B : Type} {x : Port S A} {y : Port S B} (h : x.Orth y) :
    (x.pair y h).sub Port.fst = x :=
  port_eq_of_get_put rfl (funext fun s => funext fun a => by
    change x.put (y.put s (y.get s)) a = x.put s a
    rw [y.put_get])

private lemma port_pair_sub_snd {S A B : Type} {x : Port S A} {y : Port S B} (h : x.Orth y) :
    (x.pair y h).sub Port.snd = y :=
  port_eq_of_get_put rfl (funext fun s => funext fun b => by
    change x.put (y.put s b) (x.get s) = y.put s b
    rw [← h.other s b, x.put_get])

private lemma port_orth_pair {S A B C : Type} {x : Port S A} {y : Port S B} {z : Port S C}
    (h1 : x.Orth y) (h2 : x.Orth z) (h3 : y.Orth z) :
    x.Orth (y.pair z h3) where
  free s a := by
    change (y.get (x.put s a), z.get (x.put s a)) = (y.get s, z.get s)
    rw [h1.free, h2.free]
  other s b := by
    change x.get (y.put (z.put s b.2) b.1) = x.get s
    rw [h1.other, h2.other]
  put s a b := by
    change y.put (z.put (x.put s a) b.2) b.1 = x.put (y.put (z.put s b.2) b.1) a
    rw [h2.put, h1.put]

lemma hpPair_fst_eq {S A B : Obj.{0}} (x : HP S A) (y : HP S B) (ho : hpOrth x y) :
    hpSub (hpPair x y ho) hpFst = x := by
  obtain ⟨s, α, β, γ, xv, yv, hv, hS, hA, hB, hx, hy⟩ := hpOrth_destr ho
  obtain ⟨r, hvr, hp⟩ := hpPair_pay_at x y ho hS hA hB hx hy
  have hS' : S.token = GermKit.g r.stage (fun k => α (r k)) := hS.trans (g_reidx r α).symm
  have hA' : A.token = GermKit.g r.stage (fun k => β (r k)) := hA.trans (g_reidx r β).symm
  have hB' : B.token = GermKit.g r.stage (fun k => γ (r k)) := hB.trans (g_reidx r γ).symm
  have hP' : (ProdObj A B).token = GermKit.g r.stage (fun k => β (r k) × γ (r k)) := by
    rw [ProdObj, obj₂, Obj.token_ofToken, hA', hB']; rfl
  obtain ⟨r2, zv, hzv, hzv_eq⟩ := hpSub_pay (hpPair x y ho) hpFst hS' hP' hA' hp (hpFst_pay_at hA' hB')
  apply (Obj.store _).injective; apply Subtype.ext
  change payload (hpSub (hpPair x y ho) hpFst) = payload x
  rw [hzv, hx, ← pay_reidx (r.comp r2) xv]
  apply geq.mpr
  refine hzv_eq.mono fun k hk => ?_
  dsimp only; rw [hk, port_pair_sub_fst]; rfl

lemma hpPair_snd_eq {S A B : Obj.{0}} (x : HP S A) (y : HP S B) (ho : hpOrth x y) :
    hpSub (hpPair x y ho) hpSnd = y := by
  obtain ⟨s, α, β, γ, xv, yv, hv, hS, hA, hB, hx, hy⟩ := hpOrth_destr ho
  obtain ⟨r, hvr, hp⟩ := hpPair_pay_at x y ho hS hA hB hx hy
  have hS' : S.token = GermKit.g r.stage (fun k => α (r k)) := hS.trans (g_reidx r α).symm
  have hA' : A.token = GermKit.g r.stage (fun k => β (r k)) := hA.trans (g_reidx r β).symm
  have hB' : B.token = GermKit.g r.stage (fun k => γ (r k)) := hB.trans (g_reidx r γ).symm
  have hP' : (ProdObj A B).token = GermKit.g r.stage (fun k => β (r k) × γ (r k)) := by
    rw [ProdObj, obj₂, Obj.token_ofToken, hA', hB']; rfl
  obtain ⟨r2, zv, hzv, hzv_eq⟩ := hpSub_pay (hpPair x y ho) hpSnd hS' hP' hB' hp (hpSnd_pay_at hA' hB')
  apply (Obj.store _).injective; apply Subtype.ext
  change payload (hpSub (hpPair x y ho) hpSnd) = payload y
  rw [hzv, hy, ← pay_reidx (r.comp r2) yv]
  apply geq.mpr
  refine hzv_eq.mono fun k hk => ?_
  dsimp only; rw [hk, port_pair_sub_snd]; rfl

lemma hpOrth_inside {S A B C : Obj.{0}} (p : HP S A) {x : HP A B} {y : HP A C}
    (ho : hpOrth x y) : hpOrth (hpSub p x) (hpSub p y) := by
  obtain ⟨s, α, β, γ, xv, yv, hv, hA, hB, hC, hx, hy⟩ := hpOrth_destr ho
  let s1 := s.joint (support S.token)
  let q0 : Reidx s := Reidx.grow (Stage.le_joint_left s (support S.token))
  obtain ⟨σ0, hS0⟩ := support_le (d := S.token) (j := s1) (Stage.le_joint_right s (support S.token))
  have hA1 : A.token = GermKit.g s1 (fun k => α (q0 k)) := hA.trans (g_reidx q0 α).symm
  have hB1 : B.token = GermKit.g s1 (fun k => β (q0 k)) := hB.trans (g_reidx q0 β).symm
  have hC1 : C.token = GermKit.g s1 (fun k => γ (q0 k)) := hC.trans (g_reidx q0 γ).symm
  obtain ⟨rp, pv, hpv⟩ := hp_exists_pay hS0.symm hA1 p
  let r := q0.comp rp
  have hSr : S.token = GermKit.g rp.stage (fun k => σ0 (rp k)) := hS0.symm.trans (g_reidx rp σ0).symm
  have hAr : A.token = GermKit.g rp.stage (fun k => α (r k)) := hA.trans (g_reidx r α).symm
  have hBr : B.token = GermKit.g rp.stage (fun k => β (r k)) := hB.trans (g_reidx r β).symm
  have hCr : C.token = GermKit.g rp.stage (fun k => γ (r k)) := hC.trans (g_reidx r γ).symm
  have hxr : payload x = pay rp.stage (fun k => xv (r k)) := hx.trans (pay_reidx r xv).symm
  have hyr : payload y = pay rp.stage (fun k => yv (r k)) := hy.trans (pay_reidx r yv).symm
  obtain ⟨r1, pxv, hpxv, hpxv_eq⟩ := hpSub_pay p x hSr hAr hBr hpv.symm hxr
  obtain ⟨r2, pyv, hpyv, hpyv_eq⟩ := hpSub_pay p y hSr hAr hCr hpv.symm hyr
  let w := r1.stage.joint r2.stage
  let q1 := Reidx.grow (Stage.le_joint_left r1.stage r2.stage)
  let q2 := Reidx.grow (Stage.le_joint_right r1.stage r2.stage)
  have hidx : ∀ᶠ k in base w, r1 (q1 k) = r2 (q2 k) := by
    change ∀ᶠ u in full, r1 (q1 (trim w u)) = r2 (q2 (trim w u))
    exact (r1.eqv.and (r2.eqv.and (q1.eqv.and q2.eqv))).mono fun u ⟨e1, e2, eq1, eq2⟩ => by
      change r1 (q1 (trim w u)) = r2 (q2 (trim w u))
      rw [show q1 (trim w u) = trim r1.stage u from eq1,
        show q2 (trim w u) = trim r2.stage u from eq2,
        show r1 (trim r1.stage u) = trim rp.stage u from e1,
        show r2 (trim r2.stage u) = trim rp.stage u from e2]
  have hpy_reidx : payload (hpSub p y) =
      pay w (fun k => (pv (r1 (q1 k))).sub (yv (r (r1 (q1 k))))) := by
    rw [hpyv, ← pay_reidx q2 pyv]
    apply geq.mpr
    refine (((eventually_reidx_iff q2 _).mpr hpyv_eq).and hidx).mono fun k ⟨hk, he⟩ => ?_
    dsimp only at hk he ⊢
    rw [hk]; generalize r2 (q2 k) = b at he ⊢; generalize r1 (q1 k) = a at he ⊢; subst he; rfl
  refine hpOrth_of_pay
    (hSr.trans (g_reidx (r1.comp q1) _).symm)
    (hBr.trans (g_reidx (r1.comp q1) _).symm)
    (hCr.trans (g_reidx (r1.comp q1) _).symm)
    (hpxv.trans (pay_reidx q1 pxv).symm)
    hpy_reidx ?_
  have hv_w : ∀ᶠ k in base w, (xv (r (r1 (q1 k)))).Orth (yv (r (r1 (q1 k)))) :=
    (eventually_reidx_iff ((r.comp r1).comp q1) _).mpr hv
  refine (((eventually_reidx_iff q1 _).mpr hpxv_eq).and hv_w).mono fun k ⟨hk, hvk⟩ => ?_
  rw [hk]; exact hvk.inside (pv (r1 (q1 k)))

lemma hpOrth_sub_left {S A B C : Obj.{0}} {x : HP S A} {y : HP S B}
    (ho : hpOrth x y) (z : HP A C) : hpOrth (hpSub x z) y := by
  obtain ⟨s, α, β, γ, xv, yv, hv, hS, hA, hB, hx, hy⟩ := hpOrth_destr ho
  let s1 := s.joint (support C.token)
  let q0 : Reidx s := Reidx.grow (Stage.le_joint_left s (support C.token))
  obtain ⟨δ0, hC0⟩ := support_le (d := C.token) (j := s1) (Stage.le_joint_right s (support C.token))
  have hA1 : A.token = GermKit.g s1 (fun k => β (q0 k)) := hA.trans (g_reidx q0 β).symm
  obtain ⟨rz, zv, hzv⟩ := hp_exists_pay hA1 hC0.symm z
  let r := q0.comp rz
  have hSr : S.token = GermKit.g rz.stage (fun k => α (r k)) := hS.trans (g_reidx r α).symm
  have hAr : A.token = GermKit.g rz.stage (fun k => β (r k)) := hA.trans (g_reidx r β).symm
  have hBr : B.token = GermKit.g rz.stage (fun k => γ (r k)) := hB.trans (g_reidx r γ).symm
  have hCr : C.token = GermKit.g rz.stage (fun k => δ0 (rz k)) := hC0.symm.trans (g_reidx rz δ0).symm
  obtain ⟨r1, xzv, hxzv, hxzv_eq⟩ := hpSub_pay x z hSr hAr hCr (hx.trans (pay_reidx r xv).symm) hzv.symm
  refine hpOrth_of_pay
    (hSr.trans (g_reidx r1 _).symm)
    (hCr.trans (g_reidx r1 _).symm)
    (hBr.trans (g_reidx r1 _).symm)
    hxzv (hy.trans (pay_reidx (r.comp r1) yv).symm) ?_
  have hv_r1 : ∀ᶠ k in base r1.stage, (xv (r (r1 k))).Orth (yv (r (r1 k))) :=
    (eventually_reidx_iff (r.comp r1) _).mpr hv
  refine (hxzv_eq.and hv_r1).mono fun k ⟨hk, hvk⟩ => ?_
  rw [hk]; exact hvk.sub_left (zv (r1 k))

lemma hpOrth_symm {S A B : Obj.{0}} {x : HP S A} {y : HP S B} (ho : hpOrth x y) :
    hpOrth y x := by
  obtain ⟨s, α, β, γ, xv, yv, hv, hS, hA, hB, hx, hy⟩ := hpOrth_destr ho
  exact hpOrth_of_pay hS hB hA hy hx (hv.mono fun _ h =>
    ⟨h.other, h.free, fun s a b => (h.put s b a).symm⟩)

lemma hpOrth_pair {S A B C : Obj.{0}} {x : HP S A} {y : HP S B} {z : HP S C}
    (hxy : hpOrth x y) (hxz : hpOrth x z) (hyz : hpOrth y z) :
    hpOrth x (hpPair y z hyz) := by
  obtain ⟨s, α, β, γ, yv, zv, hvyz, hS, hB, hC, hy, hz⟩ := hpOrth_destr hyz
  obtain ⟨r, hvx, hpyz⟩ := hpPair_pay_at y z hyz hS hB hC hy hz
  let s1 := r.stage.joint (support A.token)
  let q0 : Reidx r.stage := Reidx.grow (Stage.le_joint_left r.stage (support A.token))
  obtain ⟨δ0, hA0⟩ := support_le (d := A.token) (j := s1) (Stage.le_joint_right r.stage (support A.token))
  have hSr : S.token = GermKit.g s1 (fun k => α (r (q0 k))) := hS.trans (g_reidx (r.comp q0) α).symm
  obtain ⟨rx, xv, hxv⟩ := hp_exists_pay hSr hA0.symm x
  let q := (r.comp q0).comp rx
  have hSq : S.token = GermKit.g rx.stage (fun k => α (q k)) := hS.trans (g_reidx q α).symm
  have hAq : A.token = GermKit.g rx.stage (fun k => δ0 (rx k)) := hA0.symm.trans (g_reidx rx δ0).symm
  have hBq : B.token = GermKit.g rx.stage (fun k => β (q k)) := hB.trans (g_reidx q β).symm
  have hCq : C.token = GermKit.g rx.stage (fun k => γ (q k)) := hC.trans (g_reidx q γ).symm
  have hxq : payload x = pay rx.stage xv := hxv.symm
  have hyq : payload y = pay rx.stage (fun k => yv (q k)) := hy.trans (pay_reidx q yv).symm
  have hzq : payload z = pay rx.stage (fun k => zv (q k)) := hz.trans (pay_reidx q zv).symm
  have hxy_ev : ∀ᶠ k in base rx.stage, (xv k).Orth (yv (q k)) :=
    (OpAlg.hpOrth_iff_pay hSq hAq hBq hxq hyq).mp hxy
  have hxz_ev : ∀ᶠ k in base rx.stage, (xv k).Orth (zv (q k)) :=
    (OpAlg.hpOrth_iff_pay hSq hAq hCq hxq hzq).mp hxz
  have hBCq : (ProdObj B C).token = GermKit.g rx.stage (fun k => β (q k) × γ (q k)) := by
    rw [ProdObj, obj₂, Obj.token_ofToken, hBq, hCq]; rfl
  refine hpOrth_of_pay hSq hAq hBCq hxq (hpyz.trans (pay_reidx (q0.comp rx) _).symm) ?_
  refine (hxy_ev.and hxz_ev).mono fun k ⟨h1, h2⟩ => port_orth_pair h1 h2 (hvx _)

lemma hpFst_orth_snd {A B : Obj.{0}} :
    hpOrth (hpFst (A := A) (B := B)) (hpSnd (A := A) (B := B)) := by
  let pt := obj_pair_tok A B
  let s := pt.choose; let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hA : A.token = GermKit.g s α := pt.choose_spec.choose_spec.choose_spec.1
  have hB : B.token = GermKit.g s β := pt.choose_spec.choose_spec.choose_spec.2
  have hP : (ProdObj A B).token = GermKit.g s (fun k => α k × β k) := by
    rw [ProdObj, obj₂, Obj.token_ofToken, hA, hB]; rfl
  exact hpOrth_of_pay hP hA hB (hpFst_pay_at hA hB) (hpSnd_pay_at hA hB)
    (Eventually.of_forall fun _ => Port.fst_orth_snd)

lemma PoolV_port_orth (u : ParamV) (n : Hy ℕ) (s : ℝ) {i j : pIndex u} (h : i ≠ j) :
    hpOrth (PoolV.port u n s i) (PoolV.port u n s j) := by
  let sn := g_surj ℕ (germEquiv ℕ n)
  let s0 := sn.choose; let nv := sn.choose_spec.choose
  have hn : GermKit.g s0 nv = germEquiv ℕ n := sn.choose_spec.choose_spec
  have hPool : (PoolV u n s).token = GermKit.g s0 (fun k => PoolStdV u (nv k) s) := by
    rw [PoolV, Obj.token_ofToken, ← hn]; rfl
  have hSt (l : pIndex u) : (StationV u n s l).token = GermKit.g s0 (fun k => RelayV u (nv k) s l) := by
    rw [StationV, HCoordV, HPadV, ProdObj, ProdObj, obj₂, obj₂, Obj.token_ofToken, Obj.token_ofToken,
      HFin, HFin, Obj.token_ofToken, Obj.token_ofToken, fixed_tok_g (pGrid u (pLvl u l)) s0]
    have h1 := germEquiv_hyMap_g (fun m : ℕ => upDy ((m : ℝ) * pJScale u s l)) hn
    have h2 := germEquiv_hyMap_g (fun m : ℕ => m ^ (u.dim + 1)) h1.symm
    change G.map₂ Prod _ (G.map₂ Prod
      (G.map Fin (germEquiv ℕ (hyMap (fun m => m ^ (u.dim + 1))
        (hyMap (fun m : ℕ => upDy ((m : ℝ) * pJScale u s l)) n))))
      (G.map Fin (germEquiv ℕ (hyMap (fun m : ℕ => upDy ((m : ℝ) * pJScale u s l)) n)))) = _
    rw [h2, h1]; rfl
  have hP (l : pIndex u) : payload (PoolV.port u n s l) =
      pay s0 (fun k => Port.coord (RelayV u (nv k) s) l) := by
    unfold PoolV.port; exact payload_fromPayload _ _
  exact hpOrth_of_pay hPool (hSt i) (hSt j) (hP i) (hP j)
    (Eventually.of_forall fun k => port_coord_orth _ h)

lemma hpPair_apply_eq {S A B : Obj.{0}} (x : HP S A) (y : HP S B) (ho : hpOrth x y) (a : S) :
    hpPair x y ho a = ipair (x a) (y a) := by
  obtain ⟨s, α, β, γ, xv, yv, hv, hS, hA, hB, hx, hy⟩ := hpOrth_destr ho
  obtain ⟨r, hvr, hp⟩ := hpPair_pay_at x y ho hS hA hB hx hy
  have hSr : S.token = GermKit.g r.stage (fun k => α (r k)) := hS.trans (g_reidx r α).symm
  have hAr : A.token = GermKit.g r.stage (fun k => β (r k)) := hA.trans (g_reidx r β).symm
  have hBr : B.token = GermKit.g r.stage (fun k => γ (r k)) := hB.trans (g_reidx r γ).symm
  have hPr : (ProdObj A B).token = GermKit.g r.stage (fun k => β (r k) × γ (r k)) := by
    rw [ProdObj, obj₂, Obj.token_ofToken, hAr, hBr]; rfl
  obtain ⟨ra, av, hav⟩ := exists_pay ((tok_payload a).trans hSr)
  have hSra := hSr.trans (g_reidx ra _).symm
  have hAra := hAr.trans (g_reidx ra _).symm
  have hBra := hBr.trans (g_reidx ra _).symm
  have hPra := hPr.trans (g_reidx ra _).symm
  have h1 := OpAlg.hp_apply_pay hSra hPra (hp.trans (pay_reidx ra _).symm) hav.symm
  have h2 := OpAlg.hp_apply_pay hSra hAra (hx.trans (pay_reidx (r.comp ra) xv).symm) hav.symm
  have h3 := OpAlg.hp_apply_pay hSra hBra (hy.trans (pay_reidx (r.comp ra) yv).symm) hav.symm
  apply (Obj.store _).injective; apply Subtype.ext
  change payload (hpPair x y ho a) = payload (ipair (x a) (y a))
  rw [h1]
  have hip : payload (ipair (x a) (y a)) =
      pay ra.stage (fun k => ((xv (r (ra k))).get (av k), (yv (r (ra k))).get (av k))) := by
    let pt := obj_pair_tok A B
    let spt := pt.choose; let βpt := pt.choose_spec.choose
    let γpt := pt.choose_spec.choose_spec.choose
    have hApt : A.token = GermKit.g spt βpt := pt.choose_spec.choose_spec.choose_spec.1
    have hBpt : B.token = GermKit.g spt γpt := pt.choose_spec.choose_spec.choose_spec.2
    let pa1 := exists_pay ((tok_payload (x a)).trans hApt)
    let rx1 := pa1.choose; let bx := pa1.choose_spec.choose
    have hbx : pay rx1.stage bx = payload (x a) := pa1.choose_spec.choose_spec
    let pb1 := exists_pay ((tok_payload (y a)).trans (hBpt.trans (g_reidx rx1 γpt).symm))
    let ry1 := pb1.choose; let cy := pb1.choose_spec.choose
    have hcy : pay ry1.stage cy = payload (y a) := pb1.choose_spec.choose_spec
    have hraw : payload (ipair (x a) (y a)) = pay ry1.stage (fun k => (bx (ry1 k), cy k)) :=
      payload_fromPayload _ _
    let w := ry1.stage.joint ra.stage
    let q1 := Reidx.grow (Stage.le_joint_left ry1.stage ra.stage)
    let q2 := Reidx.grow (Stage.le_joint_right ry1.stage ra.stage)
    have eb : ∀ᶠ k in base w, HEq (bx (ry1 (q1 k))) ((xv (r (ra (q2 k)))).get (av (q2 k))) :=
      (geq.mp ((pay_reidx (ry1.comp q1) bx).trans
        (hbx.trans (h2.trans (pay_reidx q2 _).symm)))).mono fun _ h => (d_eq_heq h).2
    have ec : ∀ᶠ k in base w, HEq (cy (q1 k)) ((yv (r (ra (q2 k)))).get (av (q2 k))) :=
      (geq.mp ((pay_reidx q1 cy).trans
        (hcy.trans (h3.trans (pay_reidx q2 _).symm)))).mono fun _ h => (d_eq_heq h).2
    have eA : ∀ᶠ k in base w, βpt (rx1 (ry1 (q1 k))) = β (r (ra (q2 k))) :=
      geq.mp ((g_reidx (rx1.comp (ry1.comp q1)) βpt).trans
        (hApt.symm.trans (hAra.trans (g_reidx q2 _).symm)))
    have eB : ∀ᶠ k in base w, γpt (rx1 (ry1 (q1 k))) = γ (r (ra (q2 k))) :=
      geq.mp ((g_reidx (rx1.comp (ry1.comp q1)) γpt).trans
        (hBpt.symm.trans (hBra.trans (g_reidx q2 _).symm)))
    rw [hraw, ← pay_reidx q1, ← pay_reidx q2]
    apply geq.mpr
    refine (eA.and (eB.and (eb.and ec))).mono fun k ⟨ea, ebt, hb', hc'⟩ => ?_
    have aux : ∀ {X₁ X₂ Y₁ Y₂ : Type} {a₁ : X₁} {a₂ : X₂} {b₁ : Y₁} {b₂ : Y₂},
        X₁ = X₂ → Y₁ = Y₂ → HEq a₁ a₂ → HEq b₁ b₂ →
        (⟨X₁ × Y₁, (a₁, b₁)⟩ : NSA.GermKit.D.{0}) = ⟨X₂ × Y₂, (a₂, b₂)⟩ := by
      intro X₁ X₂ Y₁ Y₂ a₁ a₂ b₁ b₂ e1 e2 ha hb
      subst e1; subst e2; cases eq_of_heq ha; cases eq_of_heq hb; rfl
    exact aux ea ebt hb' hc'
  rw [hip]
  exact geq.mpr (Eventually.of_forall fun _ => rfl)

lemma WorkshopV_orth {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s) :
    hpOrth W.pool W.probe :=
  hpOrth_inside W.port hpFst_orth_snd

lemma WorkshopV_orth_station {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)
    {i j : pIndex u} (h : i ≠ j) : hpOrth (W.station i) (W.station j) :=
  hpOrth_inside W.pool (PoolV_port_orth u D.n s h)

lemma WorkshopV_orth_fl {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s) :
    hpOrth W.fl W.probe :=
  hpOrth_sub_left (W.orth_probe none) _

lemma WorkshopV_orth_both {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)
    {i j : pIndex u} (h : i ≠ j) : hpOrth (W.station i) (W.both j) :=
  hpOrth_pair (WorkshopV_orth_station W h) (W.orth_probe i) (W.orth_probe j)

lemma WorkshopV_orth_fl_both {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)
    (i : Fin (pCap u)) : hpOrth W.fl (W.both (some i)) :=
  hpOrth_sub_left (WorkshopV_orth_both W (by simp)) _

lemma WorkshopV_both_fst {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)
    (i : pIndex u) : hpSub (W.both i) hpFst = W.station i :=
  hpPair_fst_eq _ _ _

lemma WorkshopV_both_snd {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)
    (i : pIndex u) : hpSub (W.both i) hpSnd = W.probe :=
  hpPair_snd_eq _ _ _

lemma WorkshopV_both_apply {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)
    (i : pIndex u) (x : D.S) : W.both i x = ipair (W.station i x) (W.probe x) :=
  hpPair_apply_eq _ _ _ x

/-! ## `Translation` matrix (ShaFiniteness.Jets.Translation) -/

section Translation

variable {B : Type*} [Field B] {k : ℕ}

def translateEnd (x : B) (k : ℕ) : Module.End B (Jet k B) :=
  (Jet.trunc k).toLinearMap.comp ((taylor x).comp Jet.rem)

def translate (x : B) (k : ℕ) : Matrix (Fin k) (Fin k) B :=
  Jet.scan (translateEnd x k)

lemma rem_trunc (k : ℕ) (f : B[X]) : Jet.rem (Jet.trunc k f) = f %ₘ X ^ k := by
  rw [show Jet.trunc k f = AdjoinRoot.mk _ f from AdjoinRoot.aeval_eq ..]
  exact AdjoinRoot.modByMonicHom_mk _ _

lemma rem_small {f : B[X]} (h : f.degree < k) : Jet.rem (Jet.trunc k f) = f := by
  rwa [rem_trunc, modByMonic_eq_self_iff (monic_X_pow k), degree_X_pow]

lemma translate_ind (x : B) (i : Fin k) :
    translateEnd x k (Jet.ind ^ i.val) = Jet.trunc k ((X + C x) ^ i.val) := by
  change Jet.trunc k (taylor x (Jet.rem _)) = _
  rw [← Jet.trunc_X, ← map_pow, rem_small (by simp)]
  simp

lemma translate_apply (x : B) (i j : Fin k) :
    translate x k i j = x ^ (j.rev.val - i.rev.val) * (j.rev.val.choose i.rev.val : B) := by
  rw [translate, Jet.scan_apply, translate_ind, Jet.cf_trunc, coeff_X_add_C_pow]

lemma translate_inverse (x : B) (k : ℕ) : translate x k * translate (-x) k = 1 := by
  rw [translate, translate, ← map_mul, ← map_one Jet.scan]
  ext i j
  rw [Jet.scan_apply, Jet.scan_apply, Module.End.mul_apply, Module.End.one_apply, translate_ind]
  congr 1
  change Jet.trunc k (taylor x (Jet.rem _)) = _
  rw [rem_small]
  · simp
  · rw [degree_pow, degree_X_add_C]; simpa using j.rev.isLt

lemma translate_unit (x : B) (k : ℕ) : IsUnit (translate x k) :=
  IsUnit.of_mul_eq_one _ (translate_inverse x k)

lemma translate_integral {x : B} (hx : IsIntegral ℤ x) (i j : Fin k) :
    IsIntegral ℤ (translate x k i j) := by
  rw [translate_apply]
  exact (hx.pow _).mul (isIntegral_natCast _)

lemma translate_arch [NumberField B] (v : Arch B) (p : Nat.Primes) (i j : Fin k) :
    ‖v (translate (p.val : B) k i j)‖ ≤ (p.val * 2 : ℝ) ^ k := by
  rw [translate_apply, map_mul, map_pow, map_natCast, map_natCast, norm_mul, norm_pow, mul_pow]
  simp only [Complex.norm_natCast]
  refine mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast p.prop.one_lt.le)
    ((Nat.sub_le ..).trans j.rev.isLt.le)) ?_ (by positivity) (by positivity)
  exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) j.rev.isLt.le)

lemma translate_small [NumberField B] {p : Nat.Primes} (v : FinEmb B p) (i j : Fin k) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖v (translate (p.val : B) k i j)‖ ≤ ((p.val : ℝ)⁻¹) ^ (i.val - j.val) := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  rw [translate_apply, map_mul, map_pow, map_natCast, map_natCast, norm_mul, norm_pow,
    Pl.cp_norm_p, show j.rev.val - i.rev.val = i.val - j.val by simp; omega]
  exact mul_le_of_le_one_right (by positivity) (by
    rw [← Int.cast_natCast, Pl.cp_norm_int]; exact Padic.norm_int_le_one _)

end Translation

/-! ## `Sized` bounds for `pJ` and `pK`, and `good_of` -/

private lemma hy_large_gt {S : Obj.{0}} {n : Hy ℕ} [Fits S n] (c : ℝ) :
    std c < hnatToReal n := by
  by_contra hle; push Not at hle
  obtain ⟨m, hm⟩ := exists_nat_gt (max c 1)
  have h1 : (max c 1) ≤ (2 : ℝ) ^ m :=
    hm.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le)
  have hnn : 0 ≤ hnatToReal n := by
    obtain ⟨s, nv, hnv⟩ := hy_single_germ n
    rw [← hnv, hnatToReal, hyMap_germ, show (0 : Hy ℝ) = germ s (fun _ => 0) from (germ_const s 0).symm]
    exact germ_le_iff.mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  apply (Fits.large (S := S) (n := n))
  refine ⟨m, ?_⟩
  have h2 : max 2 |(2 : Hy ℝ)| = (2 : Hy ℝ) := by
    have hp : (0 : Hy ℝ) ≤ 2 := by exact_mod_cast (show (0 : ℝ) ≤ 2 by norm_num)
    rw [abs_of_nonneg hp, max_eq_right le_rfl]
  rw [h2, abs_one, mul_one, abs_of_nonneg hnn]
  exact hle.trans (by
    rw [← std_two, ← std_pow]
    exact std_strictMono.monotone ((le_max_left c 1).trans h1))

private lemma hy_large_pos {S : Obj.{0}} {n : Hy ℕ} [Fits S n] : 0 < hnatToReal n := by
  have h := hy_large_gt (S := S) (n := n) 0
  rwa [std_zero] at h

lemma upDy_sized {S : Obj.{0}} {n : Hy ℕ} [Fits S n] {a : ℝ} (ha : 0 < a) :
    Sized n (dyLen n a) (2 * a) := by
  obtain ⟨sn, nv, hnv⟩ := hy_single_germ n
  have hlarge : ∀ᶠ k in base sn, (1 : ℝ) ≤ (nv k : ℝ) * a := by
    have hgt : std (1 / a) < hnatToReal n := hy_large_gt (S := S) (n := n) (1 / a)
    rw [← hnv, hnatToReal, hyMap_germ, show std (1 / a) = germ sn (fun _ => 1 / a) from (germ_const sn _).symm] at hgt
    exact (germ_lt_iff.mp hgt).mono fun k hk => (div_le_iff₀ ha).mp hk.le
  have hjb : hnatToReal (dyLen n a) =
      germ sn (fun k => (upDy ((nv k : ℝ) * a) : ℝ)) := by
    rw [dyLen, ← hnv, hyMap_germ, hnatToReal, hyMap_germ]
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · intro ⟨m, hm⟩
    have hgt : std ((2 : ℝ) ^ m / a) < hnatToReal n :=
      hy_large_gt (S := S) (n := n) ((2 : ℝ) ^ m / a)
    rw [← hnv, hnatToReal, hyMap_germ,
      show std ((2 : ℝ) ^ m / a) = germ sn (fun _ => (2 : ℝ) ^ m / a) from (germ_const sn _).symm] at hgt
    have h2 : max 2 |(2 : Hy ℝ)| = (2 : Hy ℝ) := by
      have hp : (0 : Hy ℝ) ≤ 2 := by exact_mod_cast (show (0 : ℝ) ≤ 2 by norm_num)
      rw [abs_of_nonneg hp, max_eq_right le_rfl]
    rw [h2, abs_one, mul_one, hjb,
      abs_of_nonneg (by
        rw [show (0 : Hy ℝ) = germ sn (fun _ => 0) from (germ_const sn 0).symm]
        exact germ_le_iff.mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)),
      ← std_two, ← std_pow,
      show std ((2 : ℝ) ^ m) = germ sn (fun _ => (2 : ℝ) ^ m) from (germ_const sn _).symm] at hm
    obtain ⟨k, hk1, hk2, hk3⟩ := ((germ_lt_iff.mp hgt).and (hlarge.and (germ_le_iff.mp hm))).exists
    have hup := (upDySpec ((nv k : ℝ) * a)).property.2.1
    have hge : (nv k : ℝ) * a ≤ (upDy ((nv k : ℝ) * a) : ℝ) := by
      simpa [upDy, max_eq_right hk2] using hup
    have hgt' : (2 : ℝ) ^ m < (nv k : ℝ) * a := (div_lt_iff₀ ha).mp hk1
    linarith
  · refine ⟨hyMap (fun m : ℕ => (upDySpec ((m : ℝ) * a)).property.1.choose) n, ?_⟩
    rw [dyLen, ← hnv, hyMap_germ, hyMap_germ, hyMap_germ]
    exact germ_eq_iff.mpr (Eventually.of_forall fun k =>
      (upDySpec ((nv k : ℝ) * a)).property.1.choose_spec)
  · rw [hjb, ← hnv, hnatToReal, hyMap_germ,
      show std (2 * a) = germ sn (fun _ => 2 * a) from (germ_const sn _).symm, germ_mul]
    refine germ_le_iff.mpr (hlarge.mono fun k hk => ?_)
    have hup := (upDySpec ((nv k : ℝ) * a)).property.2.2
    have hle1 : (upDy ((nv k : ℝ) * a) : ℝ) ≤ 2 * ((nv k : ℝ) * a) := by
      simpa [upDy, max_eq_right hk] using hup
    linarith

lemma pD_pos (u : ParamV) : (0 : ℝ) < (u.D : ℝ) := by
  have h1 : 0 < 2 ^ ((100 * Param.B) * u.big.t) := Nat.two_pow_pos _
  exact_mod_cast h1

lemma pCap_pos (u : ParamV) : (0 : ℝ) < (pCap u : ℝ) := by
  have h1 : 0 < 2 ^ ((100 * Param.A) * u.big.t) := Nat.two_pow_pos _
  exact_mod_cast h1

private lemma pos_pow_of_one_le {x : ℝ} (hx : 1 ≤ x) (n : ℕ) : 0 < x ^ n :=
  pow_pos (lt_of_lt_of_le zero_lt_one hx) n

private lemma pJScale_pos (u : ParamV) {s : ℝ} (hs : 0 < s) (i : pIndex u) :
    0 < pJScale u s i := by
  cases i
  · exact mul_pos hs (pos_pow_of_one_le (ArchExt.one_le_L u) 5)
  · have hP1 : (1 : ℝ) ≤ u.P := ArchExt.one_le_P u
    have hD1 : (1 : ℝ) ≤ (u.D : ℝ) := by
      have : 1 ≤ 2 ^ ((100 * Param.B) * u.big.t) := Nat.one_le_two_pow
      exact_mod_cast this
    change 0 < s * u.P ^ Param.C / (u.D : ℝ) ^ 2
    generalize u.P = x at hP1 ⊢
    generalize (u.D : ℝ) = y at hD1 ⊢
    generalize Param.C = c
    exact div_pos (mul_pos hs (pow_pos (lt_of_lt_of_le zero_lt_one hP1) c))
      (pow_pos (lt_of_lt_of_le zero_lt_one hD1) 2)

lemma pJ_sized {u : ParamV} {D : ActDataV u} {s : ℝ} (hs : 0 < s) (i : pIndex u) :
    Sized D.n (pJ u D.n s i) (2 * pJScale u s i) := by
  haveI : Fits D.S D.n := D.fits
  exact upDy_sized (S := D.S) (n := D.n) (pJScale_pos u hs i)

lemma pK_sized {u : ParamV} {D : ActDataV u} {s : ℝ} (hs : 0 < s) :
    Sized D.n (pK u D.n s) (2 * (s * u.L ^ 2)) := by
  haveI : Fits D.S D.n := D.fits
  exact upDy_sized (S := D.S) (n := D.n) (mul_pos hs (pow_pos (ArchExt.L_pos u) _))

lemma good_of_bound {D : Script} {X : D.R} {b : Hy ℝ} {c : ℝ} (hc : 0 ≤ c) (hb_nn : 0 ≤ b)
    (hb : letI := D.field; letI := D.numberField; OpAlg.Bdd X b)
    (hdiv : b / hnatToReal D.n ≤ std c)
    (hi : letI := D.field; X.Integral) (hp : letI := D.field; X.Pure) :
    letI := D.field; letI := D.numberField; letI := D.idx
    X.Good D.n ∧ X.cost D.n ≤ c := by
  letI := D.field; letI := D.numberField; letI := D.ne; letI := D.idx
  haveI : Fits D.S D.n := D.fits
  have hnpos : 0 < hnatToReal D.n := hy_large_pos (S := D.S) (n := D.n)
  have hgr : Grow 2 (b / hnatToReal D.n) 1 := by
    obtain ⟨m, hm⟩ := exists_nat_gt c
    refine ⟨m, ?_⟩
    have h2 : max 2 |(2 : Hy ℝ)| = (2 : Hy ℝ) := by
      have hp2 : (0 : Hy ℝ) ≤ 2 := by exact_mod_cast (show (0 : ℝ) ≤ 2 by norm_num)
      rw [abs_of_nonneg hp2, max_eq_right le_rfl]
    rw [h2, abs_of_nonneg (div_nonneg hb_nn hnpos.le), abs_one, mul_one]
    exact hdiv.trans (by
      rw [← std_two, ← std_pow]
      exact std_strictMono.monotone (hm.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le)))
  have hst : HasSt (b / hnatToReal D.n) (sts (b / hnatToReal D.n)) :=
    HasSt.of_grow (div_nonneg hb_nn hnpos.le) hgr
  have hst_nn : 0 ≤ sts (b / hnatToReal D.n) :=
    (HasSt.le HasSt.zero hst).mpr (by
      intro ⟨m, hm⟩
      rw [max_eq_right (sub_nonpos.mpr (div_nonneg hb_nn hnpos.le)),
        abs_zero, mul_zero, abs_one] at hm
      norm_num at hm)
  have hle : sts (b / hnatToReal D.n) ≤ c :=
    (HasSt.le hst (HasSt.of_std c)).mpr (by
      intro ⟨m, hm⟩
      rw [max_eq_right (sub_nonpos.mpr hdiv), abs_zero, mul_zero, abs_one] at hm
      norm_num at hm)
  exact ⟨(OpAlg.Bdd.good hb (OpAlg.finiteSupport_of_pure hp) hi hst hst_nn).1,
    (OpAlg.Bdd.good hb (OpAlg.finiteSupport_of_pure hp) hi hst hst_nn).2.trans hle⟩

/-! ## `TriV` algebra and `wheelV` -/

lemma TriV_one {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s) :
    TriV W (letI := D.nf; letI := D.idx; (1 : D.script.R)) := by
  letI := D.nf; letI := D.idx
  intro x y g h
  rw [← OpAlg.gate_one, OpAlg.coeff_gate] at h
  split_ifs at h with he
  · rw [he.1]
  · exact (h rfl).elim

lemma TriV_mul {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)
    {X Y : D.script.R} (hx : TriV W X) (hy : TriV W Y) :
    TriV W (letI := D.nf; letI := D.idx; X * Y) := by
  letI := D.nf; letI := D.idx
  intro x y g h
  obtain ⟨z, g₁, g₂, h₁, h₂, _⟩ := OpAlg.coeff_mul_via h
  exact (hx x z g₁ h₁).trans (hy z y g₂ h₂)

lemma TriV_gate {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s) (g : Gate) :
    TriV W (letI := D.nf; letI := D.idx; (Op.gate g : D.script.R)) := by
  letI := D.nf; letI := D.idx
  intro x y a h
  rw [OpAlg.coeff_gate] at h
  split_ifs at h with he
  · rw [he.1]
  · exact (h rfl).elim

def wheelV (u : ParamV) : List (pIndex u) :=
  none :: ((List.finRange (pCap u)).map some)

def shareV (u : ParamV) (s : ℝ) : pIndex u → ℝ
  | none => s * u.X ^ 38
  | some _ => s / (pCap u : ℝ)

private lemma two_mul_L_le_X (u : ParamV) : 2 * u.L ≤ u.X := by
  have hXpos : 0 < u.X := lt_of_lt_of_le zero_lt_one (ArchExt.one_le_X u)
  have ht : (1000000 : ℝ) ≤ (u.t : ℝ) := by
    have h1 := u.base.t_big
    have h2 : (1e100 : ℝ) ≤ Real.exp 1e100 := by linarith [Real.add_one_le_exp (1e100 : ℝ)]
    linarith
  have hh : (500000 : ℝ) ≤ u.h := by
    have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog : u.h = (u.t : ℝ) * Real.log 2 := by
      change Real.log ((2 ^ u.t : ℕ) : ℝ) = _
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    nlinarith
  have hexp : u.h ^ 2 / 2 ≤ Real.exp u.h := by
    have hs := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ u.h) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, div_one, zero_add] at hs
    linarith
  have hXh : Real.exp u.h = u.X := Real.exp_log hXpos
  change 2 * (u.h * 100) ≤ u.X
  rw [← hXh]
  nlinarith

private lemma two_mul_pCap_le_P_200A (u : ParamV) :
    2 * (pCap u : ℝ) ≤ u.P ^ (200 * Param.A) := by
  have hcap : (pCap u : ℝ) = u.big.X ^ (100 * Param.A) := by
    change ((2 ^ ((100 * Param.A) * u.big.t) : ℕ) : ℝ) = ((2 ^ u.big.t : ℕ) : ℝ) ^ (100 * Param.A)
    rw [Nat.mul_comm, pow_mul, Nat.cast_pow]
  have hP : u.P = u.big.X ^ 100 := rfl
  have h2le : (2 : ℝ) ≤ u.big.X := by
    have ht1 : 1 ≤ u.big.t := by
      have h1 := u.big.t_big
      have h2 : (1 : ℝ) ≤ Real.exp 1e100 := by linarith [Real.add_one_le_exp (1e100 : ℝ)]
      exact_mod_cast (h2.trans h1)
    change (2 : ℝ) ≤ ((2 ^ u.big.t : ℕ) : ℝ)
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) ht1)
  have h1 : (2 : ℝ) ≤ u.P := by
    rw [hP]
    exact h2le.trans (le_self_pow₀ (by linarith) (by decide : 100 ≠ 0))
  have hPA : u.P ^ Param.A = u.big.X ^ (100 * Param.A) := by
    rw [hP, ← pow_mul]
  rw [hcap, ← hPA]
  have hpow : 200 * Param.A = Param.A + 199 * Param.A := by decide
  rw [hpow, pow_add]
  have h199_ne : 199 * Param.A ≠ 0 := by decide
  have h199 : (2 : ℝ) ≤ u.P ^ (199 * Param.A) :=
    h1.trans (le_self_pow₀ (by linarith) h199_ne)
  have hPAnn : 0 ≤ u.P ^ Param.A := le_trans zero_le_one (one_le_pow₀ (by linarith))
  calc 2 * u.P ^ Param.A
      = u.P ^ Param.A * 2 := mul_comm _ _
    _ ≤ u.P ^ Param.A * u.P ^ (199 * Param.A) := mul_le_mul_of_nonneg_left h199 hPAnn

lemma charge_limit {u : ParamV} {s : ℝ} (hs : 0 < s)
    (i : pIndex u) {j n : ℝ} (hle : j ≤ 2 * (n * pJScale u s i)) (hn : 0 ≤ n) :
    j * Raw.charge u i ≤ n * shareV u s i := by
  have hL : 0 < u.L := ArchExt.L_pos u
  have hDpos : (0 : ℝ) < (u.D : ℝ) := pD_pos u
  have hcap_pos : (0 : ℝ) < (pCap u : ℝ) := pCap_pos u
  cases i with
  | none =>
    simp only [Raw.charge, shareV, pJScale] at hle ⊢
    have hX5 : 2 * u.L ^ 5 ≤ u.X ^ 5 := by
      have h1 : 2 * u.L ≤ u.X := two_mul_L_le_X u
      have h2 : (2 * u.L) ^ 5 ≤ u.X ^ 5 := pow_le_pow_left₀ (by positivity) h1 5
      have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
      calc 2 * u.L ^ 5 ≤ (2 : ℝ) ^ 5 * u.L ^ 5 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (2 * u.L) ^ 5 := (mul_pow 2 u.L 5).symm
        _ ≤ u.X ^ 5 := h2
    have hXnn : 0 ≤ u.X := lt_of_lt_of_le zero_lt_one (ArchExt.one_le_X u) |>.le
    calc j * u.X ^ 33
        ≤ (2 * (n * (s * u.L ^ 5))) * u.X ^ 33 :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = n * s * (2 * u.L ^ 5) * u.X ^ 33 := by ring
      _ ≤ n * s * u.X ^ 5 * u.X ^ 33 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hX5 (mul_nonneg hn hs.le)) (by positivity)
      _ = n * (s * u.X ^ 38) := by ring
  | some _ =>
    simp only [Raw.charge, shareV, pJScale] at hle ⊢
    have hP1 : (1 : ℝ) ≤ u.P := ArchExt.one_le_P u
    have h2cap : 2 * (pCap u : ℝ) ≤ u.P ^ (200 * Param.A) := two_mul_pCap_le_P_200A u
    generalize u.P = x at hP1 h2cap hle ⊢
    generalize (u.D : ℝ) = y at hDpos hle ⊢
    generalize (pCap u : ℝ) = z at hcap_pos h2cap ⊢
    generalize Param.C = c at hle ⊢
    generalize 200 * Param.A = m at h2cap ⊢
    have hPC : 0 < x ^ c := pow_pos (lt_of_lt_of_le zero_lt_one hP1) c
    have hP200 : 0 < x ^ m := pow_pos (lt_of_lt_of_le zero_lt_one hP1) m
    have hD2 : 0 < y ^ 2 := pow_pos hDpos 2
    have hden : 0 < x ^ (c + m) := by rw [pow_add]; exact mul_pos hPC hP200
    have hc : 2 / x ^ m ≤ 1 / z := by
      rw [div_le_div_iff₀ hP200 hcap_pos, one_mul]
      exact h2cap
    calc j * (y ^ 2 / x ^ (c + m))
        ≤ (2 * (n * (s * x ^ c / y ^ 2))) *
          (y ^ 2 / x ^ (c + m)) :=
          mul_le_mul_of_nonneg_right hle (div_nonneg hD2.le hden.le)
      _ = n * s * (2 / x ^ m) := by
          rw [pow_add]; field_simp [hD2.ne', hPC.ne', hP200.ne']
      _ ≤ n * s * (1 / z) :=
          mul_le_mul_of_nonneg_left hc (mul_nonneg hn hs.le)
      _ = n * (s / z) := by ring

end JetsW3

end Conjectures.Bsd.ShaAvJetsComplete
