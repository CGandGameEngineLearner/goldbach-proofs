import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvImpossibleV1

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Op/{Algebra,Support}.lean`).

Pure-germ operator algebra and gate-support lemmas anchored directly on
`Conjectures.Bsd.ShaAvArenaV2.Op`.
Zero `p283`, zero blacklisted imports, complete proofs.
-/

noncomputable section

namespace Conjectures.Bsd.FsRebuildFixed.OpExt

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvCoarseV1
open scoped Pointwise

/-! ## 1. Pure-Germ Payload Helpers for `Op` -/

theorem payload_fromPayload {I : Obj.{0}} (d : G D.{0}) (hd : tok d = I.token) :
    payload (fromPayload I d hd) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, hd⟩)

theorem elem_tok_rep (S : Obj.{0}) :
    S.token = g (obj_single_tok S).choose (obj_single_tok S).choose_spec.choose :=
  (obj_single_tok S).choose_spec.choose_spec

private theorem map_tok_eq (S : Obj.{0}) (f : Type → Type) :
    G.map f S.token = g (obj_single_tok S).choose (fun k => f ((obj_single_tok S).choose_spec.choose k)) := by
  let ps := obj_single_tok S
  let s := ps.choose
  let α := ps.choose_spec.choose
  have hS : S.token = g s α := ps.choose_spec.choose_spec
  change G.map f S.token = g s (fun k => f (α k))
  rw [hS]; rfl

private theorem map₂_tok_eq (S : Obj.{0}) (f : Type → Type → Type) :
    G.map₂ f S.token S.token =
      g (obj_single_tok S).choose (fun k => f ((obj_single_tok S).choose_spec.choose k) ((obj_single_tok S).choose_spec.choose k)) := by
  let ps := obj_single_tok S
  let s := ps.choose
  let α := ps.choose_spec.choose
  have hS : S.token = g s α := ps.choose_spec.choose_spec
  change G.map₂ f S.token S.token = g s (fun k => f (α k) (α k))
  rw [hS]; rfl

theorem op_tok_eq (S : Obj.{0}) (K G : Type) [Field K] :
    (opObj S K G).token =
      g (obj_single_tok S).choose
        (fun k => Matrix ((obj_single_tok S).choose_spec.choose k)
          ((obj_single_tok S).choose_spec.choose k) (MonoidAlgebra K G)) := by
  rw [opObj, HMatrix, obj₂, Obj.token_ofToken]
  exact map₂_tok_eq S (fun α β => Matrix α β (MonoidAlgebra K G))

theorem hmat_tok_eq (S : Obj.{0}) (R : Type) :
    (HMatrix S S R).token =
      g (obj_single_tok S).choose
        (fun k => Matrix ((obj_single_tok S).choose_spec.choose k)
          ((obj_single_tok S).choose_spec.choose k) R) := by
  rw [HMatrix, obj₂, Obj.token_ofToken]
  exact map₂_tok_eq S (fun α β => Matrix α β R)

theorem fint_tok_eq (S : Obj.{0}) :
    (FintObj S).token =
      g (obj_single_tok S).choose
        (fun k => Fintype ((obj_single_tok S).choose_spec.choose k)) := by
  rw [FintObj, obj₁, Obj.token_ofToken]
  exact map_tok_eq S Fintype

theorem deceq_tok_eq (S : Obj.{0}) :
    (DecEqObj S).token =
      g (obj_single_tok S).choose
        (fun k => DecidableEq ((obj_single_tok S).choose_spec.choose k)) := by
  rw [DecEqObj, obj₁, Obj.token_ofToken]
  exact map_tok_eq S DecidableEq

theorem ipred_tok_eq (S : Obj.{0}) :
    (IPred S).token =
      g (obj_single_tok S).choose
        (fun k => (obj_single_tok S).choose_spec.choose k → Prop) := by
  let ps := obj_single_tok S
  let s := ps.choose
  let α := ps.choose_spec.choose
  have hS : S.token = g s α := ps.choose_spec.choose_spec
  rw [IPred, Arr, obj₂, Obj.token_ofToken]
  change G.map₂ (fun α β => α → β) S.token (gc Type Prop) = g s (fun k => α k → Prop)
  let r1 := Reidx.grow (Stage.le_joint_left s Stage.first)
  let r2 := Reidx.grow (Stage.le_joint_right s Stage.first)
  rw [hS, ← g_reidx r1 α, show gc Type Prop = g (s.joint Stage.first) (fun _ => Prop) from (g_reidx r2 (fun _ => Prop)).symm]
  change g (s.joint Stage.first) (fun k => α (r1 k) → Prop) = g s (fun k => α k → Prop)
  exact g_reidx r1 (fun k => α k → Prop)

private theorem base_ev_or {j : Stage} {p q : Sample → Prop}
    (h : ∀ᶠ k in base j, p k ∨ q k) :
    (∀ᶠ k in base j, p k) ∨ (∀ᶠ k in base j, q k) :=
  Ultrafilter.union_mem_iff.mp (show {k | p k} ∪ {k | q k} ∈ uf.map (trim j) from h)

private theorem base_em_resolve_right {j : Stage} {p : Sample → Prop}
    (h : ¬ ∀ᶠ k in base j, ¬ p k) : ∀ᶠ k in base j, p k := by
  rcases base_ev_or (Filter.Eventually.of_forall fun k => em (p k)) with hp | hnp
  · exact hp
  · exact (h hnp).elim

private theorem base_em_resolve_left {j : Stage} {p : Sample → Prop}
    (h : ¬ ∀ᶠ k in base j, p k) : ∀ᶠ k in base j, ¬ p k := by
  rcases base_ev_or (Filter.Eventually.of_forall fun k => em (p k)) with hp | hnp
  · exact (h hp).elim
  · exact hnp

private theorem std_injective' {α : Type} : Function.Injective (std : α → Hy α) :=
  fun _ _ h => gc_inj α (congrArg (germEquiv α) h)

theorem germEquiv_germ {α : Type} (j : Stage) (x : Sample → α) :
    germEquiv α (germ j x) = g j x :=
  (germEquiv α).apply_symm_apply (g j x)

theorem germ_reidx {α : Type} {j : Stage} (r : Reidx j) (x : Sample → α) :
    germ r.stage (fun k => x (r k)) = germ j x := by
  apply (germEquiv α).injective
  simp only [germEquiv_germ, g_reidx]

theorem germ_of_hy {α : Type} (a : Hy α) :
    ∃ j : Stage, ∃ x : Sample → α, germ j x = a := by
  obtain ⟨j, x, hx⟩ := g_surj α (germEquiv α a)
  exact ⟨j, x, by apply (germEquiv α).injective; rw [germEquiv_germ, hx]⟩

theorem germ_reidx_hy {α : Type} (a : Hy α) (j : Stage) :
    ∃ (r : Reidx j) (x : Sample → α), germ r.stage x = a := by
  obtain ⟨ja, xa, rfl⟩ := germ_of_hy a
  let jt := j.joint ja
  let r1 := Reidx.grow (Stage.le_joint_left j ja)
  let r2 := Reidx.grow (Stage.le_joint_right j ja)
  exact ⟨r1, fun k => xa (r2 k), germ_reidx r2 xa⟩

theorem germ_eq_std {α : Type} {j : Stage} {x : Sample → α} {a : α} :
    germ j x = std a ↔ ∀ᶠ k in base j, x k = a := by
  rw [← germ_const j a, germ_eq]; exact Iff.rfl

theorem std_eq_germ {α : Type} {j : Stage} {x : Sample → α} {a : α} :
    std a = germ j x ↔ ∀ᶠ k in base j, a = x k := by
  rw [← germ_const j a, germ_eq]; exact Iff.rfl

theorem hy_zero_eq {K : Type} [Zero K] : (0 : Hy K) = std (0 : K) := rfl
theorem hy_one_eq {K : Type} [One K] : (1 : Hy K) = std (1 : K) := rfl

theorem germ_add' {K : Type} [Add K] (j : Stage) (x y : Sample → K) :
    germ j x + germ j y = germ j (fun k => x k + y k) :=
  hyMap₂_germ (· + ·) j x y

theorem germ_sub' {K : Type} [Sub K] (j : Stage) (x y : Sample → K) :
    germ j x - germ j y = germ j (fun k => x k - y k) :=
  hyMap₂_germ (· - ·) j x y

theorem germ_mul' {K : Type} [Mul K] (j : Stage) (x y : Sample → K) :
    germ j x * germ j y = germ j (fun k => x k * y k) :=
  hyMap₂_germ (· * ·) j x y

theorem germ_neg' {K : Type} [Neg K] (j : Stage) (x : Sample → K) :
    -germ j x = germ j (fun k => -x k) :=
  hyMap_germ Neg.neg j x

theorem germ_inv' {K : Type} [Inv K] (j : Stage) (x : Sample → K) :
    (germ j x)⁻¹ = germ j (fun k => (x k)⁻¹) :=
  hyMap_germ Inv.inv j x

theorem hy_dyn_eq_of_eq {β₁ β₂ : Type} (hβ : β₁ = β₂)
    {x₁ : β₁} {x₂ : β₂}
    (hx : (⟨β₁, x₁⟩ : D.{0}) = ⟨β₂, x₂⟩) :
    cast hβ x₁ = x₂ := by
  subst hβ
  exact dyn_inj hx

theorem mat_dyn_eq {β₁ β₂ : Type} {R : Type} (hβ : β₁ = β₂)
    (m₁ : Matrix β₁ β₁ R) (m₂ : Matrix β₂ β₂ R)
    (x₁ y₁ : β₁) (x₂ y₂ : β₂)
    (hm : (⟨Matrix β₁ β₁ R, m₁⟩ : D.{0}) = ⟨Matrix β₂ β₂ R, m₂⟩)
    (hx : (⟨β₁, x₁⟩ : D.{0}) = ⟨β₂, x₂⟩)
    (hy : (⟨β₁, y₁⟩ : D.{0}) = ⟨β₂, y₂⟩) :
    m₁ x₁ y₁ = m₂ x₂ y₂ := by
  subst hβ
  have hm' := dyn_inj hm
  have hx' := dyn_inj hx
  have hy' := dyn_inj hy
  subst hm'; subst hx'; subst hy'; rfl

theorem op_exists_pay {S : Obj.{0}} {K G : Type} [Field K] (A : Op S K G) :
    ∃ (r : Reidx (obj_single_tok S).choose)
      (av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
        ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)),
      pay r.stage av = payload A :=
  exists_pay ((tok_payload A).trans (op_tok_eq S K G))

theorem op_reidx_lift {S : Obj.{0}} {K G : Type} [Field K]
    (A : Op S K G) (r : Reidx (obj_single_tok S).choose) :
    ∃ (q : Reidx r.stage)
      (av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r (q k)))
        ((obj_single_tok S).choose_spec.choose (r (q k))) (MonoidAlgebra K G)),
      pay q.stage av = payload A :=
  exists_pay ((tok_payload A).trans ((op_tok_eq S K G).trans (g_reidx r _).symm))

theorem op_exists_pay₂ {S : Obj.{0}} {K G : Type} [Field K] (A B : Op S K G) :
    ∃ (r : Reidx (obj_single_tok S).choose)
      (av bv : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
        ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)),
      pay r.stage av = payload A ∧ pay r.stage bv = payload B := by
  obtain ⟨ra, av, ha⟩ := op_exists_pay A
  obtain ⟨rb, bv, hb⟩ := op_reidx_lift B ra
  exact ⟨ra.comp rb, fun k => av (rb k), bv, (pay_reidx rb av).trans ha, hb⟩

theorem hmat_reidx_lift {S : Obj.{0}} {R : Type}
    (M : HMatrix S S R) (r : Reidx (obj_single_tok S).choose) :
    ∃ (q : Reidx r.stage)
      (mv : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r (q k)))
        ((obj_single_tok S).choose_spec.choose (r (q k))) R),
      pay q.stage mv = payload M :=
  exists_pay ((tok_payload M).trans ((hmat_tok_eq S R).trans (g_reidx r _).symm))

theorem elem_reidx_lift {S : Obj.{0}} (i : S) (r : Reidx (obj_single_tok S).choose) :
    ∃ (q : Reidx r.stage) (iv : ∀ k, (obj_single_tok S).choose_spec.choose (r (q k))),
      pay q.stage iv = payload i :=
  exists_pay ((tok_payload i).trans ((elem_tok_rep S).trans (g_reidx r _).symm))

theorem fint_reidx_lift {S : Obj.{0}} (r : Reidx (obj_single_tok S).choose) [hS : HIdx S] :
    ∃ (q : Reidx r.stage) (fv : ∀ k, Fintype ((obj_single_tok S).choose_spec.choose (r (q k)))),
      pay q.stage fv = payload hS.idxFin :=
  exists_pay ((tok_payload hS.idxFin).trans ((fint_tok_eq S).trans (g_reidx r _).symm))

theorem deceq_reidx_lift {S : Obj.{0}} (r : Reidx (obj_single_tok S).choose) [hS : HIdx S] :
    ∃ (q : Reidx r.stage) (dv : ∀ k, DecidableEq ((obj_single_tok S).choose_spec.choose (r (q k)))),
      pay q.stage dv = payload hS.idxDec :=
  exists_pay ((tok_payload hS.idxDec).trans ((deceq_tok_eq S).trans (g_reidx r _).symm))

theorem ipred_reidx_lift {S : Obj.{0}} (p : IPred S) (r : Reidx (obj_single_tok S).choose) :
    ∃ (q : Reidx r.stage) (pv : ∀ k, (obj_single_tok S).choose_spec.choose (r (q k)) → Prop),
      pay q.stage pv = payload p :=
  exists_pay ((tok_payload p).trans ((ipred_tok_eq S).trans (g_reidx r _).symm))

theorem op_eq_of_pay {S : Obj.{0}} {K G : Type} [Field K] {A B : Op S K G}
    {r : Reidx (obj_single_tok S).choose}
    {av bv : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A) (hb : pay r.stage bv = payload B)
    (he : ∀ᶠ k in base r.stage, av k = bv k) : A = B :=
  payload_inj (ha.symm.trans ((pay_eq.mpr he).trans hb))

theorem op_ev_of_pay_eq {S : Obj.{0}} {K G : Type} [Field K] {A : Op S K G}
    {r : Reidx (obj_single_tok S).choose}
    {av bv : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A) (hb : pay r.stage bv = payload A) :
    ∀ᶠ k in base r.stage, av k = bv k :=
  pay_eq.mp (ha.trans hb.symm)

theorem op_reidx_pay {S : Obj.{0}} {K G : Type} [Field K] {A : Op S K G}
    {r : Reidx (obj_single_tok S).choose}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A) (q : Reidx r.stage) :
    pay q.stage (fun k => av (q k)) = payload A :=
  (pay_reidx q av).trans ha

theorem op_base_all_of_reidx {S : Obj.{0}} {K G : Type} [Field K]
    {A : Op S K G} {p : ∀ {α : Type}, Matrix α α (MonoidAlgebra K G) → Prop}
    {r : Reidx (obj_single_tok S).choose}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A)
    {r' : Reidx (obj_single_tok S).choose}
    {av' : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r' k))
      ((obj_single_tok S).choose_spec.choose (r' k)) (MonoidAlgebra K G)}
    (ha' : pay r'.stage av' = payload A)
    (hp : ∀ᶠ k in base r.stage, p (av k)) :
    ∀ᶠ k in base r'.stage, p (av' k) := by
  let jt := r.stage.joint r'.stage
  let q1 := Reidx.grow (Stage.le_joint_left r.stage r'.stage)
  let q2 := Reidx.grow (Stage.le_joint_right r.stage r'.stage)
  have hα : ∀ᶠ k in base jt,
      (obj_single_tok S).choose_spec.choose (r (q1 k)) =
      (obj_single_tok S).choose_spec.choose (r' (q2 k)) := by
    apply geq.mp
    calc g jt (fun k => (obj_single_tok S).choose_spec.choose (r (q1 k)))
        = g r.stage (fun k => (obj_single_tok S).choose_spec.choose (r k)) := g_reidx q1 (fun k => (obj_single_tok S).choose_spec.choose (r k))
      _ = S.token := (g_reidx r _).trans (elem_tok_rep S).symm
      _ = g r'.stage (fun k => (obj_single_tok S).choose_spec.choose (r' k)) := (elem_tok_rep S).trans (g_reidx r' _).symm
      _ = g jt (fun k => (obj_single_tok S).choose_spec.choose (r' (q2 k))) := (g_reidx q2 _).symm
  have hpay : ∀ᶠ k in base jt,
      (⟨Matrix ((obj_single_tok S).choose_spec.choose (r (q1 k)))
          ((obj_single_tok S).choose_spec.choose (r (q1 k))) (MonoidAlgebra K G), av (q1 k)⟩ : D.{0}) =
      ⟨Matrix ((obj_single_tok S).choose_spec.choose (r' (q2 k)))
          ((obj_single_tok S).choose_spec.choose (r' (q2 k))) (MonoidAlgebra K G), av' (q2 k)⟩ := by
    apply geq.mp
    exact (pay_reidx q1 av).trans (ha.trans (ha'.symm.trans (pay_reidx q2 av').symm))
  have hp1 : ∀ᶠ k in base jt, p (av (q1 k)) := by
    have : (q1.run ∘ trim jt) =ᶠ[full] trim r.stage := q1.eqv
    change ∀ᶠ w in full, p (av (q1 (trim jt w)))
    change ∀ᶠ w in full, p (av (trim r.stage w)) at hp
    exact (this.and hp).mono fun w h => by
      change p (av ((q1.run ∘ trim jt) w)); rw [h.1]; exact h.2
  have hp2 : ∀ᶠ k in base jt, p (av' (q2 k)) := by
    filter_upwards [hα, hpay, hp1] with k hαk hpk h1
    have htrans : ∀ {β₁ β₂ : Type} (hβ : β₁ = β₂)
        (m₁ : Matrix β₁ β₁ (MonoidAlgebra K G)) (m₂ : Matrix β₂ β₂ (MonoidAlgebra K G)),
        (⟨Matrix β₁ β₁ (MonoidAlgebra K G), m₁⟩ : D.{0}) = ⟨Matrix β₂ β₂ (MonoidAlgebra K G), m₂⟩ →
        p m₁ → p m₂ := by
      intro β₁ β₂ hβ m₁ m₂ hm hpm
      subst hβ; rw [← dyn_inj hm]; exact hpm
    exact htrans hαk _ _ hpk h1
  change ∀ᶠ w in full, p (av' (trim r'.stage w))
  have heqv := q2.eqv
  change ∀ᶠ w in full, p (av' (q2 (trim jt w))) at hp2
  exact (heqv.and hp2).mono fun w h => by
    change p (av' (trim r'.stage w)); rw [← h.1]; exact h.2

/-- Pure-germ evaluation of `Op.coeff` on aligned representatives. -/
theorem elem_eq_of_pay {S : Obj.{0}} {i j : S}
    {r : Reidx (obj_single_tok S).choose}
    {iv jv : ∀ k, (obj_single_tok S).choose_spec.choose (r k)}
    (hi : pay r.stage iv = payload i) (hj : pay r.stage jv = payload j) :
    i = j ↔ ∀ᶠ k in base r.stage, iv k = jv k :=
  ⟨fun h => by subst h; exact pay_eq.mp (hi.trans hj.symm),
   fun h => payload_inj (hi.symm.trans ((pay_eq.mpr h).trans hj))⟩

theorem op_coeff_eval {S : Obj.{0}} {K G : Type} [Field K]
    (A : Op S K G) (i j : S) (gp : Hy G)
    {r : Reidx (obj_single_tok S).choose}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    {iv jv : ∀ k, (obj_single_tok S).choose_spec.choose (r k)}
    {gv : Sample → G}
    (ha : pay r.stage av = payload A)
    (hi : pay r.stage iv = payload i)
    (hj : pay r.stage jv = payload j)
    (hg : germ r.stage gv = gp) :
    A.coeff i j gp = germ r.stage (fun k => (av k (iv k) (jv k)).coeff (gv k)) := by
  classical
  let s := (obj_single_tok S).choose
  let α := (obj_single_tok S).choose_spec.choose
  have hS : S.token = g s α := elem_tok_rep S
  have hM : (opObj S K G).token = g s (fun k => Matrix (α k) (α k) (MonoidAlgebra K G)) := op_tok_eq S K G
  let pm := exists_pay ((tok_payload A).trans hM)
  let rm := pm.choose
  let mv := pm.choose_spec.choose
  have hmv : pay rm.stage mv = payload A := pm.choose_spec.choose_spec
  let pi := exists_pay ((tok_payload i).trans (hS.trans (g_reidx rm α).symm))
  let ri := pi.choose
  let iv0 := pi.choose_spec.choose
  have hiv0 : pay ri.stage iv0 = payload i := pi.choose_spec.choose_spec
  let pj := exists_pay ((tok_payload j).trans (hS.trans (g_reidx (rm.comp ri) α).symm))
  let rj := pj.choose
  let jv0 := pj.choose_spec.choose
  have hjv0 : pay rj.stage jv0 = payload j := pj.choose_spec.choose_spec
  let pg := g_surj G (germEquiv G gp)
  let sg := pg.choose
  let gv0 := pg.choose_spec.choose
  have hgv0 : germ sg gv0 = gp := by
    apply (germEquiv G).injective; rw [germEquiv_germ]; exact pg.choose_spec.choose_spec
  let rtot := (rm.comp (ri.comp rj)).stage.joint sg
  let r1 := Reidx.grow (Stage.le_joint_left (rm.comp (ri.comp rj)).stage sg)
  let r2 := Reidx.grow (Stage.le_joint_right (rm.comp (ri.comp rj)).stage sg)
  have hdef : A.coeff i j gp =
      germ rtot (fun k => (mv (ri (rj (r1 k))) (iv0 (rj (r1 k))) (jv0 (r1 k))).coeff (gv0 (r2 k))) := rfl
  rw [hdef]
  let jt := rtot.joint r.stage
  let q1 := Reidx.grow (Stage.le_joint_left rtot r.stage)
  let q2 := Reidx.grow (Stage.le_joint_right rtot r.stage)
  rw [← germ_reidx q1, ← germ_reidx q2]
  have hge : germ jt (fun k => gv0 (r2 (q1 k))) = germ jt (fun k => gv (q2 k)) := by
    calc germ jt (fun k => gv0 (r2 (q1 k)))
        = germ rtot (fun k => gv0 (r2 k)) := germ_reidx q1 (fun k => gv0 (r2 k))
      _ = germ sg gv0 := germ_reidx r2 gv0
      _ = gp := hgv0
      _ = germ r.stage gv := hg.symm
      _ = germ jt (fun k => gv (q2 k)) := (germ_reidx q2 gv).symm
  have hgv_ev : ∀ᶠ k in base jt, gv0 (r2 (q1 k)) = gv (q2 k) := germ_eq.mp hge
  have hα_ev : ∀ᶠ k in base jt, α (rm (ri (rj (r1 (q1 k))))) = α (r (q2 k)) := by
    apply geq.mp
    calc g jt (fun k => α (rm (ri (rj (r1 (q1 k))))))
        = g rtot (fun k => α (rm (ri (rj (r1 k))))) := g_reidx q1 (fun k => α (rm (ri (rj (r1 k)))))
      _ = g rj.stage (fun k => α (rm (ri (rj k)))) := g_reidx r1 (fun k => α (rm (ri (rj k))))
      _ = g ri.stage (fun k => α (rm (ri k))) := g_reidx rj (fun k => α (rm (ri k)))
      _ = g rm.stage (fun k => α (rm k)) := g_reidx ri (fun k => α (rm k))
      _ = g s α := g_reidx rm α
      _ = g r.stage (fun k => α (r k)) := (g_reidx r α).symm
      _ = g jt (fun k => α (r (q2 k))) := (g_reidx q2 (fun k => α (r k))).symm
  have hA_ev := geq.mp (show pay jt (fun k => mv (ri (rj (r1 (q1 k))))) = pay jt (fun k => av (q2 k)) from
    (pay_reidx q1 _).trans ((pay_reidx r1 _).trans ((pay_reidx rj _).trans
      ((pay_reidx ri _).trans (hmv.trans (ha.symm.trans (pay_reidx q2 _).symm))))))
  have hi_ev := geq.mp (show pay jt (fun k => iv0 (rj (r1 (q1 k)))) = pay jt (fun k => iv (q2 k)) from
    (pay_reidx q1 _).trans ((pay_reidx r1 _).trans ((pay_reidx rj _).trans
      (hiv0.trans (hi.symm.trans (pay_reidx q2 _).symm)))))
  have hj_ev := geq.mp (show pay jt (fun k => jv0 (r1 (q1 k))) = pay jt (fun k => jv (q2 k)) from
    (pay_reidx q1 _).trans ((pay_reidx r1 _).trans
      (hjv0.trans (hj.symm.trans (pay_reidx q2 _).symm))))
  apply germ_eq.mpr
  filter_upwards [hA_ev, hi_ev, hj_ev, hgv_ev, hα_ev] with k hAk hik hjk hgk hαk
  rw [mat_dyn_eq hαk _ _ _ _ _ _ hAk hik hjk, hgk]

/-- Pure-germ `Op.ext`. -/
theorem op_ext {S : Obj.{0}} {K G : Type} [Field K] [Nonempty G] {A B : Op S K G}
    (h : ∀ (i j : S) (gp : Hy G), A.coeff i j gp = B.coeff i j gp) : A = B := by
  classical
  obtain ⟨r, av, bv, ha, hb⟩ := op_exists_pay₂ A B
  apply op_eq_of_pay ha hb
  by_contra hne
  have hfreq : ∃ᶠ k in base r.stage, av k ≠ bv k := Filter.not_eventually.mp hne
  have hw : ∀ k, av k ≠ bv k →
      ∃ (x y : (obj_single_tok S).choose_spec.choose (r k)) (g0 : G),
        (av k x y).coeff g0 ≠ (bv k x y).coeff g0 := by
    intro k hk
    by_contra hno
    push_neg at hno
    exact hk (Matrix.ext fun x y => by rw [← MonoidAlgebra.ofCoeff_coeff (av k x y), ← MonoidAlgebra.ofCoeff_coeff (bv k x y)]; exact congrArg MonoidAlgebra.ofCoeff (Finsupp.ext fun g0 => hno x y g0))
  have hne_ev : ∀ᶠ k in base r.stage,
      Nonempty ((obj_single_tok S).choose_spec.choose (r k)) := by
    exact base_em_resolve_right fun hemp =>
      hfreq (hemp.mono fun k hk hne' => let ⟨x, _, _, _⟩ := hw k hne'; hk ⟨x⟩)
  obtain ⟨q, _, hqne⟩ := reindex_of_eventually hne_ev
  let rq := r.comp q
  let iv : ∀ k, (obj_single_tok S).choose_spec.choose (rq k) := fun k =>
    if hk : av (q k) ≠ bv (q k) then (hw (q k) hk).choose else (hqne k).some
  let jv : ∀ k, (obj_single_tok S).choose_spec.choose (rq k) := fun k =>
    if hk : av (q k) ≠ bv (q k) then (hw (q k) hk).choose_spec.choose else (hqne k).some
  let gv : Sample → G := fun k =>
    if hk : av (q k) ≠ bv (q k) then (hw (q k) hk).choose_spec.choose_spec.choose else Classical.arbitrary G
  let i : S := fromPayload S (pay rq.stage iv) ((tok_pay ..).trans ((g_reidx rq _).trans (elem_tok_rep S).symm))
  let j : S := fromPayload S (pay rq.stage jv) ((tok_pay ..).trans ((g_reidx rq _).trans (elem_tok_rep S).symm))
  let gp : Hy G := germ rq.stage gv
  have heq := h i j gp
  rw [op_coeff_eval A i j gp (op_reidx_pay ha q) (payload_fromPayload _ _).symm (payload_fromPayload _ _).symm rfl,
      op_coeff_eval B i j gp (op_reidx_pay hb q) (payload_fromPayload _ _).symm (payload_fromPayload _ _).symm rfl] at heq
  have hev := germ_eq.mp heq
  have hfreq_q : ∃ᶠ k in base rq.stage, av (q k) ≠ bv (q k) := by
    intro hno
    apply hfreq
    change ∀ᶠ w in full, ¬ av (trim r.stage w) ≠ bv (trim r.stage w)
    change ∀ᶠ w in full, ¬ av (q (trim rq.stage w)) ≠ bv (q (trim rq.stage w)) at hno
    exact (q.eqv.and hno).mono fun w hw => by change ¬ av (trim r.stage w) ≠ bv (trim r.stage w); rw [← hw.1]; exact hw.2
  obtain ⟨k, hne_k, heq_k⟩ := (hfreq_q.and_eventually hev).exists
  dsimp only [iv, jv, gv] at heq_k
  have h1 : iv k = (hw (q k) hne_k).choose := dite_eq_left hne_k
  have h2 : jv k = (hw (q k) hne_k).choose_spec.choose := dite_eq_left hne_k
  have h3 : gv k = (hw (q k) hne_k).choose_spec.choose_spec.choose := dite_eq_left hne_k
  change (av (q k) (iv k) (jv k)).coeff (gv k) = (bv (q k) (iv k) (jv k)).coeff (gv k) at heq_k
  rw [h1, h2, h3] at heq_k
  exact (hw (q k) hne_k).choose_spec.choose_spec.choose_spec heq_k

private theorem gmap₂_eq {α β γ : Type 1} (f : α → β → γ)
    {a a' : GermKit.G α} {b b' : GermKit.G β}
    (ha : a = a') (hb : b = b') : GermKit.G.map₂ f a b = GermKit.G.map₂ f a' b' := by
  subst ha; subst hb; rfl

private theorem gmap₃_eq {α β γ δ : Type 1} (f : α → β → γ → δ)
    {a a' : GermKit.G α} {b b' : GermKit.G β} {c c' : GermKit.G γ}
    (ha : a = a') (hb : b = b') (hc : c = c') :
    Conjectures.Bsd.ShaAvArenaV2.NSA.G.map₃ f a b c =
      Conjectures.Bsd.ShaAvArenaV2.NSA.G.map₃ f a' b' c' := by
  subst ha; subst hb; subst hc; rfl

private theorem hmat_entry_eval {S : Obj.{0}} {R : Type}
    (M : HMatrix S S R) (i j : S)
    {r : Reidx (obj_single_tok S).choose}
    {mv : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) R}
    {iv jv : ∀ k, (obj_single_tok S).choose_spec.choose (r k)}
    (hm : pay r.stage mv = payload M)
    (hi : pay r.stage iv = payload i)
    (hj : pay r.stage jv = payload j) :
    M i j = germ r.stage (fun k => mv k (iv k) (jv k)) := by
  classical
  let ps := obj_single_tok S
  let s := ps.choose
  let α := ps.choose_spec.choose
  have hS : S.token = g s α := elem_tok_rep S
  have hH : (HMatrix S S R).token = g s (fun k => Matrix (α k) (α k) R) := hmat_tok_eq S R
  let pm := exists_pay ((tok_payload M).trans hH)
  let rm := pm.choose; let mv0 := pm.choose_spec.choose
  let pi := exists_pay ((tok_payload i).trans (hS.trans (g_reidx rm α).symm))
  let ri := pi.choose; let iv0 := pi.choose_spec.choose
  let pj := exists_pay ((tok_payload j).trans (hS.trans (g_reidx (rm.comp ri) α).symm))
  let rj := pj.choose; let jv0 := pj.choose_spec.choose
  let jt := (rm.comp (ri.comp rj)).stage.joint r.stage
  let a1 := Reidx.grow (Stage.le_joint_left (rm.comp (ri.comp rj)).stage r.stage)
  let a2 := Reidx.grow (Stage.le_joint_right (rm.comp (ri.comp rj)).stage r.stage)
  -- Compare with M.entry directly: HMatrix.entry uses obj_pair_tok S S
  let pt := obj_pair_tok S S
  let sp := pt.choose; let α1 := pt.choose_spec.choose; let α2 := pt.choose_spec.choose_spec.choose
  have hS1 : S.token = g sp α1 := pt.choose_spec.choose_spec.choose_spec.1
  have hS2 : S.token = g sp α2 := pt.choose_spec.choose_spec.choose_spec.2
  have hHp : (HMatrix S S R).token = g sp (fun k => Matrix (α1 k) (α2 k) R) := by
    rw [HMatrix, obj₂, Obj.token_ofToken]
    exact (gmap₂_eq (fun a b => Matrix a b R) hS1 hS2).trans (GermKit.G.map₂_g ..)
  let qm := exists_pay ((tok_payload M).trans hHp)
  let rqm := qm.choose; let qmv := qm.choose_spec.choose
  let qi := exists_pay ((tok_payload i).trans (hS1.trans (g_reidx rqm α1).symm))
  let rqi := qi.choose; let qiv := qi.choose_spec.choose
  let qj := exists_pay ((tok_payload j).trans (hS2.trans (g_reidx (rqm.comp rqi) α2).symm))
  let rqj := qj.choose; let qjv := qj.choose_spec.choose
  have hdef : M i j = germ (rqm.comp (rqi.comp rqj)).stage
      (fun k => qmv (rqi (rqj k)) (qiv (rqj k)) (qjv k)) := rfl
  rw [hdef]
  let jj := (rqm.comp (rqi.comp rqj)).stage.joint r.stage
  let b1 := Reidx.grow (Stage.le_joint_left (rqm.comp (rqi.comp rqj)).stage r.stage)
  let b2 := Reidx.grow (Stage.le_joint_right (rqm.comp (rqi.comp rqj)).stage r.stage)
  rw [← germ_reidx b1, ← germ_reidx b2]
  have hα1 : ∀ᶠ k in base jj, α1 (rqm (rqi (rqj (b1 k)))) = α (r (b2 k)) :=
    geq.mp (by
      calc g jj (fun k => α1 (rqm (rqi (rqj (b1 k)))))
        = g rqj.stage (fun k => α1 (rqm (rqi (rqj k)))) := g_reidx b1 (fun k => α1 (rqm (rqi (rqj k))))
      _ = g rqi.stage (fun k => α1 (rqm (rqi k))) := g_reidx rqj (fun k => α1 (rqm (rqi k)))
      _ = g rqm.stage (fun k => α1 (rqm k)) := g_reidx rqi (fun k => α1 (rqm k))
      _ = g sp α1 := g_reidx rqm α1
      _ = S.token := hS1.symm
      _ = g s α := hS
      _ = g r.stage (fun k => α (r k)) := (g_reidx r _).symm
      _ = g jj (fun k => α (r (b2 k))) := (g_reidx b2 _).symm)
  have hα2 : ∀ᶠ k in base jj, α2 (rqm (rqi (rqj (b1 k)))) = α (r (b2 k)) :=
    geq.mp (by
      calc g jj (fun k => α2 (rqm (rqi (rqj (b1 k)))))
        = g rqj.stage (fun k => α2 (rqm (rqi (rqj k)))) := g_reidx b1 (fun k => α2 (rqm (rqi (rqj k))))
      _ = g rqi.stage (fun k => α2 (rqm (rqi k))) := g_reidx rqj (fun k => α2 (rqm (rqi k)))
      _ = g rqm.stage (fun k => α2 (rqm k)) := g_reidx rqi (fun k => α2 (rqm k))
      _ = g sp α2 := g_reidx rqm α2
      _ = S.token := hS2.symm
      _ = g s α := hS
      _ = g r.stage (fun k => α (r k)) := (g_reidx r _).symm
      _ = g jj (fun k => α (r (b2 k))) := (g_reidx b2 _).symm)
  have hmp := geq.mp (show pay jj (fun k => qmv (rqi (rqj (b1 k)))) = pay jj (fun k => mv (b2 k)) from
    (pay_reidx b1 _).trans ((pay_reidx rqj _).trans ((pay_reidx rqi _).trans
      (qm.choose_spec.choose_spec.trans (hm.symm.trans (pay_reidx b2 _).symm)))))
  have hip := geq.mp (show pay jj (fun k => qiv (rqj (b1 k))) = pay jj (fun k => iv (b2 k)) from
    (pay_reidx b1 _).trans ((pay_reidx rqj _).trans
      (qi.choose_spec.choose_spec.trans (hi.symm.trans (pay_reidx b2 _).symm))))
  have hjp := geq.mp (show pay jj (fun k => qjv (b1 k)) = pay jj (fun k => jv (b2 k)) from
    (pay_reidx b1 _).trans (qj.choose_spec.choose_spec.trans (hj.symm.trans (pay_reidx b2 _).symm)))
  apply germ_eq.mpr
  filter_upwards [hα1, hα2, hmp, hip, hjp] with k h1 h2 hmk hik hjk
  have hfn : ∀ {β₁ β₂ γ : Type} (e1 : β₁ = γ) (e2 : β₂ = γ)
      (m₁ : Matrix β₁ β₂ R) (m₂ : Matrix γ γ R)
      (x₁ : β₁) (y₁ : β₂) (x₂ y₂ : γ),
      (⟨Matrix β₁ β₂ R, m₁⟩ : D.{0}) = ⟨Matrix γ γ R, m₂⟩ →
      (⟨β₁, x₁⟩ : D.{0}) = ⟨γ, x₂⟩ →
      (⟨β₂, y₁⟩ : D.{0}) = ⟨γ, y₂⟩ →
      m₁ x₁ y₁ = m₂ x₂ y₂ := by
    intro β₁ β₂ γ e1 e2 m₁ m₂ x₁ y₁ x₂ y₂ hme hxe hye
    subst e1; subst e2
    rw [dyn_inj hme, dyn_inj hxe, dyn_inj hye]
  exact hfn h1 h2 _ _ _ _ _ _ hmk hik hjk

/-! ## 2. Aligned Pay Lemmas for `Op` Operations -/

theorem op_zero_pay {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    (r : Reidx (obj_single_tok S).choose) :
    pay r.stage (fun k => (0 : Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G))) = payload (0 : Op S K G) := by
  refine Eq.trans ?_ (payload_fromPayload _ _).symm
  let ps := obj_single_tok S
  have hS : S.token = g r.stage (fun k => ps.choose_spec.choose (r k)) :=
    (elem_tok_rep S).trans (g_reidx r _).symm
  symm
  exact (congrArg (GermKit.G.map (fun α : Type => (⟨Matrix α α (MonoidAlgebra K G), 0⟩ : D.{0}))) hS).trans (GermKit.G.map_g ..)

theorem op_add_pay {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    {A B : Op S K G} {r : Reidx (obj_single_tok S).choose}
    {av bv : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A) (hb : pay r.stage bv = payload B) :
    pay r.stage (fun k => av k + bv k) = payload (A + B) := by
  refine Eq.trans ?_ (payload_fromPayload _ _).symm
  have hS : S.token = g r.stage (fun k => (obj_single_tok S).choose_spec.choose (r k)) :=
    (elem_tok_rep S).trans (g_reidx r _).symm
  symm
  refine (gmap₃_eq (fun (α : Type) (a b : D.{0}) =>
      (⟨Matrix α α (MonoidAlgebra K G), dToMat α (MonoidAlgebra K G) a + dToMat α (MonoidAlgebra K G) b⟩ : D.{0}))
      hS (Eq.symm ha) (Eq.symm hb)).trans (Eq.trans (NSA.G.map₃_g ..) ?_)
  apply geq.mpr
  refine Filter.Eventually.of_forall fun k => ?_
  simp only [dToMat_mk]

theorem op_neg_pay {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    {A : Op S K G} {r : Reidx (obj_single_tok S).choose}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A) :
    pay r.stage (fun k => -av k) = payload (-A) := by
  refine Eq.trans ?_ (payload_fromPayload _ _).symm
  have hS : S.token = g r.stage (fun k => (obj_single_tok S).choose_spec.choose (r k)) :=
    (elem_tok_rep S).trans (g_reidx r _).symm
  symm
  refine (gmap₂_eq (fun (α : Type) (a : D.{0}) =>
    (⟨Matrix α α (MonoidAlgebra K G), -dToMat α (MonoidAlgebra K G) a⟩ : D.{0})) hS ha.symm).trans (Eq.trans (GermKit.G.map₂_g ..) ?_)
  apply geq.mpr
  refine Filter.Eventually.of_forall fun k => ?_
  simp only [dToMat_mk]

theorem op_sub_pay {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
    {A B : Op S K G} {r : Reidx (obj_single_tok S).choose}
    {av bv : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A) (hb : pay r.stage bv = payload B) :
    pay r.stage (fun k => av k - bv k) = payload (A - B) := by
  refine Eq.trans ?_ (payload_fromPayload _ _).symm
  have hS : S.token = g r.stage (fun k => (obj_single_tok S).choose_spec.choose (r k)) :=
    (elem_tok_rep S).trans (g_reidx r _).symm
  symm
  have hstep := gmap₃_eq (fun (α : Type) (a b : D.{0}) =>
    (⟨Matrix α α (MonoidAlgebra K G), dToMat α (MonoidAlgebra K G) a - dToMat α (MonoidAlgebra K G) b⟩ : D.{0})) hS ha.symm hb.symm
  refine hstep.trans (Eq.trans (NSA.G.map₃_g ..) ?_)
  apply geq.mpr
  refine Filter.Eventually.of_forall fun k => ?_
  simp only [dToMat_mk]

theorem op_one_pay {S : Obj.{0}} {K G : Type} [Field K] [Group G] [hS : HIdx S]
    {r : Reidx (obj_single_tok S).choose}
    {dv : ∀ k, DecidableEq ((obj_single_tok S).choose_spec.choose (r k))}
    (hd : pay r.stage dv = payload hS.idxDec) :
    pay r.stage (fun k => letI := dv k; (1 : Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G))) = payload (1 : Op S K G) := by
  refine Eq.trans ?_ (payload_fromPayload _ _).symm
  have hS' : S.token = g r.stage (fun k => (obj_single_tok S).choose_spec.choose (r k)) :=
    (elem_tok_rep S).trans (g_reidx r _).symm
  symm
  refine (gmap₂_eq (fun (α : Type) (ed : D.{0}) =>
    letI := Classical.propDecidable (ed.type = DecidableEq α)
    if h : ed.type = DecidableEq α then
      (letI := cast h ed.val; (⟨Matrix α α (MonoidAlgebra K G), (1 : Matrix α α (MonoidAlgebra K G))⟩ : D.{0}))
    else ⟨Matrix α α (MonoidAlgebra K G), 0⟩) hS' hd.symm).trans (Eq.trans (GermKit.G.map₂_g ..) ?_)
  apply geq.mpr
  refine Filter.Eventually.of_forall fun k => ?_
  dsimp only [D.mk]
  rw [dite_eq_left rfl]

theorem op_mul_pay {S : Obj.{0}} {K G : Type} [Field K] [Group G] [hS : HIdx S]
    {A B : Op S K G} {r : Reidx (obj_single_tok S).choose}
    {fv : ∀ k, Fintype ((obj_single_tok S).choose_spec.choose (r k))}
    {dv : ∀ k, DecidableEq ((obj_single_tok S).choose_spec.choose (r k))}
    {av bv : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (hf : pay r.stage fv = payload hS.idxFin)
    (hd : pay r.stage dv = payload hS.idxDec)
    (ha : pay r.stage av = payload A)
    (hb : pay r.stage bv = payload B) :
    pay r.stage (fun k => letI := fv k; letI := dv k; av k * bv k) = payload (A * B) := by
  refine Eq.trans ?_ (payload_fromPayload _ _).symm
  have hS' : S.token = g r.stage (fun k => (obj_single_tok S).choose_spec.choose (r k)) :=
    (elem_tok_rep S).trans (g_reidx r _).symm
  have hidx : hidxTok S hS = g r.stage
      (fun k => (⟨(obj_single_tok S).choose_spec.choose (r k), (fv k, dv k)⟩ :
        Σ α : Type, Fintype α × DecidableEq α)) := by
    dsimp only [hidxTok]
    refine (gmap₃_eq _ hS' hf.symm hd.symm).trans (Eq.trans (NSA.G.map₃_g ..) ?_)
    apply geq.mpr
    refine Filter.Eventually.of_forall fun k => ?_
    dsimp only
    rw [dite_eq_left ⟨rfl, rfl⟩]
    rfl
  symm
  refine (gmap₂_eq (fun (p : Σ α : Type, Fintype α × DecidableEq α) (ab : D.{0} × D.{0}) =>
    letI := p.2.1; letI := p.2.2
    (⟨Matrix p.1 p.1 (MonoidAlgebra K G), dToMat p.1 (MonoidAlgebra K G) ab.1 * dToMat p.1 (MonoidAlgebra K G) ab.2⟩ : D.{0}))
    hidx ((gmap₂_eq Prod.mk ha.symm hb.symm).trans (GermKit.G.map₂_g ..))).trans (Eq.trans (GermKit.G.map₂_g ..) ?_)
  apply geq.mpr
  refine Filter.Eventually.of_forall fun k => ?_
  dsimp only [D.mk]
  simp only [dToMat_mk]

theorem op_scalar_pay {S : Obj.{0}} {K G : Type} [Field K] [Group G] [hS : HIdx S]
    (x : Hy K) :
    ∃ (r : Reidx (obj_single_tok S).choose)
      (dv : ∀ k, DecidableEq ((obj_single_tok S).choose_spec.choose (r k)))
      (xv : Sample → K),
      pay r.stage dv = payload hS.idxDec ∧
      germ r.stage xv = x ∧
      pay r.stage (fun k => letI := dv k;
        Matrix.diagonal (fun _ : (obj_single_tok S).choose_spec.choose (r k) =>
          MonoidAlgebra.single (1 : G) (xv k))) = payload (Op.scalar (S := S) (G := G) x) := by
  classical
  let s := (obj_single_tok S).choose
  let α := (obj_single_tok S).choose_spec.choose
  have hD : (DecEqObj S).token = g s (fun k => DecidableEq (α k)) := deceq_tok_eq S
  let pd := exists_pay ((tok_payload hS.idxDec).trans hD)
  let rd := pd.choose
  let dv := pd.choose_spec.choose
  have hdv : pay rd.stage dv = payload hS.idxDec := pd.choose_spec.choose_spec
  let px := g_surj K (germEquiv K x)
  let sx := px.choose
  let xv := px.choose_spec.choose
  have hxv : germ sx xv = x := by
    apply (germEquiv K).injective; rw [germEquiv_germ]; exact px.choose_spec.choose_spec
  let rtot := rd.stage.joint sx
  let r1 := Reidx.grow (Stage.le_joint_left rd.stage sx)
  let r2 := Reidx.grow (Stage.le_joint_right rd.stage sx)
  refine ⟨rd.comp r1, fun k => dv (r1 k), fun k => xv (r2 k),
    (pay_reidx r1 dv).trans hdv, (germ_reidx r2 xv).trans hxv, ?_⟩
  change pay rtot _ = payload (fromPayload _ _ _)
  rw [payload_fromPayload]
  rfl

theorem op_gate_pay {S : Obj.{0}} {K G : Type} [Field K] [Group G] [hS : HIdx S] (g₀ : G) :
    ∃ (r : Reidx (obj_single_tok S).choose)
      (fv : ∀ k, Fintype ((obj_single_tok S).choose_spec.choose (r k)))
      (dv : ∀ k, DecidableEq ((obj_single_tok S).choose_spec.choose (r k))),
      pay r.stage fv = payload hS.idxFin ∧
      pay r.stage dv = payload hS.idxDec ∧
      pay r.stage (fun k => letI := dv k;
        Matrix.diagonal (fun _ : (obj_single_tok S).choose_spec.choose (r k) =>
          MonoidAlgebra.single g₀ (1 : K))) = payload (Op.gate (S := S) (K := K) g₀) := by
  classical
  let ps := obj_single_tok S
  let s := ps.choose
  let α := ps.choose_spec.choose
  have htok : S.token = g s α := ps.choose_spec.choose_spec
  have hF : (FintObj S).token = g s (fun k => Fintype (α k)) := by
    rw [FintObj, obj₁, Obj.token_ofToken, htok]; rfl
  have hD : (DecEqObj S).token = g s (fun k => DecidableEq (α k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, htok]; rfl
  let pf := exists_pay ((tok_payload hS.idxFin).trans hF)
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  have hfv : pay rf.stage fv = payload hS.idxFin := pf.choose_spec.choose_spec
  let pd := exists_pay ((tok_payload hS.idxDec).trans (hD.trans (g_reidx rf _).symm))
  let rd := pd.choose
  let dv := pd.choose_spec.choose
  have hdv : pay rd.stage dv = payload hS.idxDec := pd.choose_spec.choose_spec
  refine ⟨rf.comp rd, fun k => fv (rd k), dv, (pay_reidx rd fv).trans hfv, hdv, ?_⟩
  refine Eq.trans ?_ (payload_fromPayload _ _).symm
  have h1 : ∀ (β : Type) (d₁ d₂ : DecidableEq β),
      @Matrix.diagonal β (MonoidAlgebra K G) d₁ _ (fun _ => MonoidAlgebra.single g₀ (1 : K)) =
      @Matrix.diagonal β (MonoidAlgebra K G) d₂ _ (fun _ => MonoidAlgebra.single g₀ (1 : K)) := by
    intro β d₁ d₂; cases Subsingleton.elim d₁ d₂; rfl
  apply geq.mpr
  refine Filter.Eventually.of_forall fun k => ?_
  exact congrArg (D.mk _) (h1 _ _ _)

theorem op_mask_pay {S : Obj.{0}} {K G : Type} [Field K] [Group G] [hS : HIdx S] (p : IPred S) :
    ∃ (r : Reidx (obj_single_tok S).choose)
      (dv : ∀ k, DecidableEq ((obj_single_tok S).choose_spec.choose (r k)))
      (pv : ∀ k, (obj_single_tok S).choose_spec.choose (r k) → Prop),
      pay r.stage dv = payload hS.idxDec ∧
      pay r.stage pv = payload p ∧
      pay r.stage (fun k => letI := dv k;
        Matrix.diagonal (fun i : (obj_single_tok S).choose_spec.choose (r k) =>
          letI := Classical.propDecidable (pv k i)
          if pv k i then (1 : MonoidAlgebra K G) else 0)) = payload (Op.mask (S := S) (K := K) (G := G) p) := by
  classical
  let s := (obj_single_tok S).choose
  let α := (obj_single_tok S).choose_spec.choose
  let pd := exists_pay ((tok_payload hS.idxDec).trans (deceq_tok_eq S))
  let rd := pd.choose
  let dv := pd.choose_spec.choose
  have hdv : pay rd.stage dv = payload hS.idxDec := pd.choose_spec.choose_spec
  let pp := exists_pay ((tok_payload p).trans ((ipred_tok_eq S).trans (g_reidx rd _).symm))
  let rp := pp.choose
  let pv := pp.choose_spec.choose
  have hpv : pay rp.stage pv = payload p := pp.choose_spec.choose_spec
  refine ⟨rd.comp rp, fun k => dv (rp k), pv, (pay_reidx rp dv).trans hdv, hpv, ?_⟩
  change pay rp.stage _ = payload (fromPayload _ _ _)
  rw [payload_fromPayload]
  rfl

theorem op_ofMatrix_pay {S : Obj.{0}} {K G : Type} [Field K] [Group G] (M : HMatrix S S K) :
    ∃ (r : Reidx (obj_single_tok S).choose)
      (mv : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
        ((obj_single_tok S).choose_spec.choose (r k)) K),
      pay r.stage mv = payload M ∧
      pay r.stage (fun k => (mv k).map (MonoidAlgebra.single (1 : G))) =
        payload (Op.ofMatrix (G := G) M) := by
  classical
  let pm := exists_pay ((tok_payload M).trans (hmat_tok_eq S K))
  refine ⟨pm.choose, pm.choose_spec.choose, pm.choose_spec.choose_spec, ?_⟩
  change pay pm.choose.stage _ = payload (fromPayload _ _ _)
  exact (payload_fromPayload _ _).symm

/-! ## 3. Matrix Projection & Basic `Op.Algebra` Laws -/

/-- Pure-germ extraction of the constant-term (`1`) matrix of an operator. -/
def opMatrix {S : Obj.{0}} {K G : Type} [Field K] [One G] (A : Op S K G) : HMatrix S S K :=
  let pm := exists_pay ((tok_payload A).trans (op_tok_eq S K G))
  let d := pay pm.choose.stage (fun k => (pm.choose_spec.choose k).map (fun a => a.coeff 1))
  have hd : tok d = (HMatrix S S K).token :=
    (tok_pay ..).trans ((g_reidx pm.choose _).trans (hmat_tok_eq S K).symm)
  fromPayload _ d hd

theorem opMatrix_pay {S : Obj.{0}} {K G : Type} [Field K] [One G]
    {A : Op S K G} {r : Reidx (obj_single_tok S).choose}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A) :
    pay r.stage (fun k => (av k).map (fun a => a.coeff 1)) = payload (opMatrix A) := by
  classical
  let pm := exists_pay ((tok_payload A).trans (op_tok_eq S K G))
  have hdef : payload (opMatrix A) =
      pay pm.choose.stage (fun k => (pm.choose_spec.choose k).map (fun a => a.coeff 1)) :=
    payload_fromPayload _ _
  rw [hdef]
  let jt := r.stage.joint pm.choose.stage
  let q1 := Reidx.grow (Stage.le_joint_left r.stage pm.choose.stage)
  let q2 := Reidx.grow (Stage.le_joint_right r.stage pm.choose.stage)
  rw [← pay_reidx q1, ← pay_reidx q2]
  have hα : ∀ᶠ k in base jt,
      (obj_single_tok S).choose_spec.choose (r (q1 k)) =
      (obj_single_tok S).choose_spec.choose (pm.choose (q2 k)) :=
    geq.mp ((g_reidx q1 _).trans ((g_reidx r _).trans ((g_reidx pm.choose _).symm.trans (g_reidx q2 _).symm)))
  have hp : ∀ᶠ k in base jt,
      (⟨Matrix ((obj_single_tok S).choose_spec.choose (r (q1 k)))
          ((obj_single_tok S).choose_spec.choose (r (q1 k))) (MonoidAlgebra K G), av (q1 k)⟩ : D.{0}) =
      ⟨Matrix ((obj_single_tok S).choose_spec.choose (pm.choose (q2 k)))
          ((obj_single_tok S).choose_spec.choose (pm.choose (q2 k))) (MonoidAlgebra K G),
        pm.choose_spec.choose (q2 k)⟩ :=
    geq.mp ((pay_reidx q1 av).trans (ha.trans (pm.choose_spec.choose_spec.symm.trans (pay_reidx q2 _).symm)))
  apply geq.mpr
  filter_upwards [hα, hp] with k hαk hpk
  have hfn : ∀ {β₁ β₂ : Type} (hβ : β₁ = β₂)
      (m₁ : Matrix β₁ β₁ (MonoidAlgebra K G)) (m₂ : Matrix β₂ β₂ (MonoidAlgebra K G)),
      (⟨Matrix β₁ β₁ (MonoidAlgebra K G), m₁⟩ : D.{0}) = ⟨Matrix β₂ β₂ (MonoidAlgebra K G), m₂⟩ →
      (⟨Matrix β₁ β₁ K, m₁.map (fun a => a.coeff 1)⟩ : D.{0}) =
        ⟨Matrix β₂ β₂ K, m₂.map (fun a => a.coeff 1)⟩ := by
    intro β₁ β₂ hβ m₁ m₂ hm
    subst hβ; rw [dyn_inj hm]
  exact hfn hαk _ _ hpk

section Algebra
variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

@[simp] theorem coeff_zero (i j : S) (gp : Hy G) :
    (0 : Op S K G).coeff i j gp = 0 := by
  obtain ⟨r, iv, hi⟩ := exists_pay ((tok_payload i).trans (elem_tok_rep S))
  obtain ⟨qj, jv, hj⟩ := elem_reidx_lift j r
  obtain ⟨qg, gv, hg⟩ := germ_reidx_hy gp (r.comp qj).stage
  let rt := (r.comp qj).comp qg
  rw [op_coeff_eval 0 i j gp (r := rt) (op_zero_pay rt)
      ((pay_reidx qg _).trans ((pay_reidx qj _).trans hi))
      ((pay_reidx qg _).trans hj) hg]
  exact germ_eq_std.mpr (Filter.Eventually.of_forall fun _ => by change ((0 : Matrix _ _ (MonoidAlgebra K G)) _ _).coeff _ = 0; simp)

@[simp] theorem coeff_add (A B : Op S K G) (i j : S) (gp : Hy G) :
    (A + B).coeff i j gp = A.coeff i j gp + B.coeff i j gp := by
  obtain ⟨r, av, bv, ha, hb⟩ := op_exists_pay₂ A B
  obtain ⟨qi, iv, hi⟩ := elem_reidx_lift i r
  obtain ⟨qj, jv, hj⟩ := elem_reidx_lift j (r.comp qi)
  obtain ⟨qg, gv, hg⟩ := germ_reidx_hy gp ((r.comp qi).comp qj).stage
  let q := (qi.comp qj).comp qg
  have ha' := op_reidx_pay ha q
  have hb' := op_reidx_pay hb q
  have hi' := (pay_reidx qg _).trans ((pay_reidx qj _).trans hi)
  have hj' := (pay_reidx qg _).trans hj
  rw [op_coeff_eval (A + B) i j gp (r := (r.comp q)) (op_add_pay ha' hb') hi' hj' hg,
      op_coeff_eval A i j gp (r := (r.comp q)) ha' hi' hj' hg,
      op_coeff_eval B i j gp (r := (r.comp q)) hb' hi' hj' hg, germ_add']
  exact germ_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)

@[simp] theorem coeff_neg (A : Op S K G) (i j : S) (gp : Hy G) :
    (-A).coeff i j gp = -A.coeff i j gp := by
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  obtain ⟨qi, iv, hi⟩ := elem_reidx_lift i r
  obtain ⟨qj, jv, hj⟩ := elem_reidx_lift j (r.comp qi)
  obtain ⟨qg, gv, hg⟩ := germ_reidx_hy gp ((r.comp qi).comp qj).stage
  let q := (qi.comp qj).comp qg
  have ha' := op_reidx_pay ha q
  have hi' := (pay_reidx qg _).trans ((pay_reidx qj _).trans hi)
  have hj' := (pay_reidx qg _).trans hj
  rw [op_coeff_eval (-A) i j gp (r := (r.comp q)) (op_neg_pay ha') hi' hj' hg,
      op_coeff_eval A i j gp (r := (r.comp q)) ha' hi' hj' hg, germ_neg']
  exact germ_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)

@[simp] theorem coeff_sub (A B : Op S K G) (i j : S) (gp : Hy G) :
    (A - B).coeff i j gp = A.coeff i j gp - B.coeff i j gp := by
  obtain ⟨r, av, bv, ha, hb⟩ := op_exists_pay₂ A B
  obtain ⟨qi, iv, hi⟩ := elem_reidx_lift i r
  obtain ⟨qj, jv, hj⟩ := elem_reidx_lift j (r.comp qi)
  obtain ⟨qg, gv, hg⟩ := germ_reidx_hy gp ((r.comp qi).comp qj).stage
  let q := (qi.comp qj).comp qg
  have ha' := op_reidx_pay ha q
  have hb' := op_reidx_pay hb q
  have hi' := (pay_reidx qg _).trans ((pay_reidx qj _).trans hi)
  have hj' := (pay_reidx qg _).trans hj
  rw [op_coeff_eval (A - B) i j gp (r := (r.comp q)) (op_sub_pay ha' hb') hi' hj' hg,
      op_coeff_eval A i j gp (r := (r.comp q)) ha' hi' hj' hg,
      op_coeff_eval B i j gp (r := (r.comp q)) hb' hi' hj' hg, germ_sub']
  exact germ_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)

@[simp] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Op S K G) (i j : S) (gp : Hy G) :
    (∑ a ∈ s, f a).coeff i j gp = ∑ a ∈ s, (f a).coeff i j gp := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

theorem coeff_scalar (x : Hy K) (i j : S) (gp : Hy G) :
    (Op.scalar (S := S) (G := G) x).coeff i j gp =
      letI := Classical.propDecidable (i = j ∧ 1 = gp)
      if i = j ∧ 1 = gp then x else 0 := by
  classical
  obtain ⟨r, dv, xv, hdv, hxv, hs⟩ := op_scalar_pay (S := S) (G := G) x
  obtain ⟨qi, iv, hi⟩ := elem_reidx_lift i r
  obtain ⟨qj, jv, hj⟩ := elem_reidx_lift j (r.comp qi)
  obtain ⟨qg, gv, hg⟩ := germ_reidx_hy gp ((r.comp qi).comp qj).stage
  let q := (qi.comp qj).comp qg
  have hs' := op_reidx_pay hs q
  have hi' := (pay_reidx qg _).trans ((pay_reidx qj _).trans hi)
  have hj' := (pay_reidx qg _).trans hj
  have hxv' : germ q.stage (fun k => xv (q k)) = x := (germ_reidx q xv).trans hxv
  rw [op_coeff_eval _ i j gp (r := (r.comp q)) hs' hi' hj' hg]
  by_cases hc : i = j ∧ 1 = gp
  · rw [show (letI := Classical.propDecidable (i = j ∧ 1 = gp); if i = j ∧ 1 = gp then x else 0) = x from ite_eq_left hc]
    have hij : ∀ᶠ k in base q.stage, iv (qj (qg k)) = jv (qg k) :=
      (elem_eq_of_pay (r := r.comp q) hi' hj').mp hc.1
    have hg1 : ∀ᶠ k in base q.stage, (1 : G) = gv k := by
      have : germ q.stage (fun _ => (1 : G)) = germ q.stage gv := (germ_const _ _).trans (hc.2.trans hg.symm)
      exact germ_eq.mp this
    rw [← hxv']
    apply germ_eq.mpr
    filter_upwards [hij, hg1] with k hik hgk
    have hdiag : @Matrix.diagonal _ (MonoidAlgebra K G) (dv (q.run k)) _ (fun _ => MonoidAlgebra.single (1 : G) (xv (q.run k))) (iv (qj.run (qg.run k))) (jv (qg.run k)) = MonoidAlgebra.single (1 : G) (xv (q.run k)) := by rw [hik]; exact @Matrix.diagonal_apply_eq _ _ (dv (q.run k)) _ _ _
    exact (congrArg (fun z => z.coeff (gv k)) hdiag).trans (show (MonoidAlgebra.single (1 : G) (xv (q.run k))).coeff (gv k) = xv (q.run k) by rw [← hgk, MonoidAlgebra.coeff_single, Finsupp.single_eq_same])
  · rw [show (letI := Classical.propDecidable (i = j ∧ 1 = gp); if i = j ∧ 1 = gp then x else 0) = 0 from ite_eq_right hc, hy_zero_eq, ← germ_const q.stage (0 : K)]
    apply germ_eq.mpr
    have hnot : ∀ᶠ k in base q.stage, ¬ (iv (qj (qg k)) = jv (qg k) ∧ (1 : G) = gv k) := by
      by_contra hno
      have hfreq : ∃ᶠ k in base q.stage, iv (qj (qg k)) = jv (qg k) ∧ (1 : G) = gv k := by
        simpa using Filter.not_eventually.mp hno
      have h1 : ∀ᶠ k in base q.stage, iv (qj (qg k)) = jv (qg k) :=
        base_em_resolve_right fun hneg => hfreq (hneg.mono fun _ hn hpair => hn hpair.1)
      have h2 : ∀ᶠ k in base q.stage, (1 : G) = gv k :=
        base_em_resolve_right fun hneg => hfreq (hneg.mono fun _ hn hpair => hn hpair.2)
      exact hc ⟨(elem_eq_of_pay (r := r.comp q) hi' hj').mpr h1,
        (germ_const q.stage (1 : G)).symm.trans ((germ_eq.mpr h2).trans hg)⟩
    filter_upwards [hnot] with k hnk
    letI := dv (q k)
    by_cases hij : iv (qj (qg k)) = jv (qg k)
    · have hgk : (1 : G) ≠ gv k := fun h => hnk ⟨hij, h⟩
      have hdiag : @Matrix.diagonal _ (MonoidAlgebra K G) (dv (q.run k)) _ (fun _ => MonoidAlgebra.single (1 : G) (xv (q.run k))) (iv (qj.run (qg.run k))) (jv (qg.run k)) = MonoidAlgebra.single (1 : G) (xv (q.run k)) := by rw [hij]; exact @Matrix.diagonal_apply_eq _ _ (dv (q.run k)) _ _ _
      exact (congrArg (fun z => z.coeff (gv k)) hdiag).trans (show (MonoidAlgebra.single (1 : G) (xv (q.run k))).coeff (gv k) = 0 by rw [MonoidAlgebra.coeff_single]; exact Finsupp.single_eq_of_ne hgk.symm)
    · have hdiag : @Matrix.diagonal _ (MonoidAlgebra K G) (dv (q.run k)) _ (fun _ => MonoidAlgebra.single (1 : G) (xv (q.run k))) (iv (qj.run (qg.run k))) (jv (qg.run k)) = 0 := @Matrix.diagonal_apply_ne _ _ (dv (q.run k)) _ _ _ _ (fun h => hij h)
      exact (congrArg (fun z => z.coeff (gv k)) hdiag).trans (show (0 : MonoidAlgebra K G).coeff (gv k) = 0 by simp)

@[simp] theorem coeff_scalar_mul (x : Hy K) (A : Op S K G) (i j : S) (gp : Hy G) :
    (Op.scalar x * A).coeff i j gp = x * A.coeff i j gp := by
  obtain ⟨r, dv, xv, hdv, hxv, hs⟩ := op_scalar_pay (S := S) (G := G) x
  obtain ⟨qf, fv, hf⟩ := fint_reidx_lift r
  obtain ⟨qa, av, ha⟩ := op_reidx_lift A (r.comp qf)
  obtain ⟨qi, iv, hi⟩ := elem_reidx_lift i ((r.comp qf).comp qa)
  obtain ⟨qj, jv, hj⟩ := elem_reidx_lift j (((r.comp qf).comp qa).comp qi)
  obtain ⟨qg, gv, hg⟩ := germ_reidx_hy gp ((((r.comp qf).comp qa).comp qi).comp qj).stage
  let q1 := qf.comp (qa.comp (qi.comp (qj.comp qg)))
  let q2 := qa.comp (qi.comp (qj.comp qg))
  let q3 := qi.comp (qj.comp qg)
  have hf' := (pay_reidx q2 fv).trans hf
  have hdv' := op_reidx_pay (S := S) (K := K) (G := G)
    (A := 0) (av := fun _ => 0) (by exact op_zero_pay r) q1 |>.symm
  have hdv1 : pay qg.stage (fun k => dv (q1 k)) = payload (inferInstance : HIdx S).idxDec :=
    (pay_reidx q1 dv).trans hdv
  have hs' := op_reidx_pay hs q1
  have ha' := op_reidx_pay ha q3
  have hi' := (pay_reidx qg _).trans ((pay_reidx qj _).trans hi)
  have hj' := (pay_reidx qg _).trans hj
  have hxv' : germ qg.stage (fun k => xv (q1 k)) = x := (germ_reidx q1 xv).trans hxv
  rw [op_coeff_eval (Op.scalar x * A) i j gp (r := (r.comp q1)) (op_mul_pay (r := r.comp q1) hf' hdv1 hs' ha') hi' hj' hg,
      op_coeff_eval A i j gp (r := (r.comp q1)) ha' hi' hj' hg,
      show x * germ (r.comp q1).stage (fun k => (av (q3.run k) (iv (qj.run (qg.run k))) (jv (qg.run k))).coeff (gv k)) = germ (r.comp q1).stage (fun k => xv (q1.run k) * (av (q3.run k) (iv (qj.run (qg.run k))) (jv (qg.run k))).coeff (gv k)) from by rw [← hxv']; exact germ_mul' ..]
  apply germ_eq.mpr
  filter_upwards with k
  have e : (@HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ (fv (q2.run k)) _ _)
      (@Matrix.diagonal _ (MonoidAlgebra K G) (dv (q1.run k)) _ (fun _ => MonoidAlgebra.single (1 : G) (xv (q1.run k))))
      (av (q3.run k))) (iv (qj.run (qg.run k))) (jv (qg.run k)) =
      MonoidAlgebra.single (1 : G) (xv (q1.run k)) * av (q3.run k) (iv (qj.run (qg.run k))) (jv (qg.run k)) :=
    Matrix.diagonal_mul ..
  exact (congrArg (fun z => z.coeff (gv k)) e).trans (MonoidAlgebra.coeff_single_one_mul ..)

@[simp] theorem coeff_mul_scalar (x : Hy K) (A : Op S K G) (i j : S) (gp : Hy G) :
    (A * Op.scalar x).coeff i j gp = A.coeff i j gp * x := by
  obtain ⟨r, dv, xv, hdv, hxv, hs⟩ := op_scalar_pay (S := S) (G := G) x
  obtain ⟨qf, fv, hf⟩ := fint_reidx_lift r
  obtain ⟨qa, av, ha⟩ := op_reidx_lift A (r.comp qf)
  obtain ⟨qi, iv, hi⟩ := elem_reidx_lift i ((r.comp qf).comp qa)
  obtain ⟨qj, jv, hj⟩ := elem_reidx_lift j (((r.comp qf).comp qa).comp qi)
  obtain ⟨qg, gv, hg⟩ := germ_reidx_hy gp ((((r.comp qf).comp qa).comp qi).comp qj).stage
  let q1 := qf.comp (qa.comp (qi.comp (qj.comp qg)))
  let q2 := qa.comp (qi.comp (qj.comp qg))
  let q3 := qi.comp (qj.comp qg)
  have hf' := (pay_reidx q2 fv).trans hf
  have hdv1 : pay qg.stage (fun k => dv (q1 k)) = payload (inferInstance : HIdx S).idxDec :=
    (pay_reidx q1 dv).trans hdv
  have hs' := op_reidx_pay hs q1
  have ha' := op_reidx_pay ha q3
  have hi' := (pay_reidx qg _).trans ((pay_reidx qj _).trans hi)
  have hj' := (pay_reidx qg _).trans hj
  have hxv' : germ qg.stage (fun k => xv (q1 k)) = x := (germ_reidx q1 xv).trans hxv
  rw [op_coeff_eval (A * Op.scalar x) i j gp (r := (r.comp q1)) (op_mul_pay (r := r.comp q1) hf' hdv1 ha' hs') hi' hj' hg,
      op_coeff_eval A i j gp (r := (r.comp q1)) ha' hi' hj' hg,
      show germ (r.comp q1).stage (fun k => (av (q3.run k) (iv (qj.run (qg.run k))) (jv (qg.run k))).coeff (gv k)) * x = germ (r.comp q1).stage (fun k => (av (q3.run k) (iv (qj.run (qg.run k))) (jv (qg.run k))).coeff (gv k) * xv (q1.run k)) from by rw [← hxv']; exact germ_mul' ..]
  apply germ_eq.mpr
  filter_upwards with k
  have hmd : ∀ {α : Type} (hf : Fintype α) (hd : DecidableEq α) (M : Matrix α α (MonoidAlgebra K G)) (c : K) (a b : α),
      ((@HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ hf _ _)
        M (@Matrix.diagonal α (MonoidAlgebra K G) hd _ (fun _ => MonoidAlgebra.single (1 : G) c))) a b).coeff (gv k) =
      (M a b).coeff (gv k) * c := by
    intro α hf hd M c a b
    letI := hf; letI := hd
    exact (congrArg (fun z : MonoidAlgebra K G => z.coeff (gv k)) (Matrix.mul_diagonal (fun _ => MonoidAlgebra.single (1 : G) c) M a b)).trans (MonoidAlgebra.coeff_mul_single_one ..)
  exact hmd (fv (q2.run k)) (dv (q1.run k)) (av (q3.run k)) (xv (q1.run k)) (iv (qj.run (qg.run k))) (jv (qg.run k))

theorem scalar_commute (x : Hy K) (A : Op S K G) :
    Commute (Op.scalar (S := S) (G := G) x) A :=
  op_ext fun _ _ _ => by simp [mul_comm]

@[simp] theorem scalar_zero :
    Op.scalar (S := S) (G := G) (0 : Hy K) = (0 : Op S K G) :=
  op_ext fun _ _ _ => by classical simp [coeff_scalar]

@[simp] theorem scalar_one :
    Op.scalar (S := S) (G := G) (1 : Hy K) = (1 : Op S K G) := by
  obtain ⟨r, dv, xv, hdv, hxv, hs⟩ := op_scalar_pay (S := S) (G := G) (1 : Hy K)
  have h1 : ∀ᶠ k in base r.stage, xv k = 1 := germ_eq_std.mp hxv
  refine op_eq_of_pay hs (op_one_pay hdv) (h1.mono fun k hk => ?_)
  letI := dv k
  apply Matrix.ext; intro i j; by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij, hk, MonoidAlgebra.one_def]

theorem scalar_add (x y : Hy K) :
    Op.scalar (S := S) (G := G) (x + y) = Op.scalar x + Op.scalar y :=
  op_ext fun _ _ _ => by classical simp [coeff_scalar, ite_add_ite]

theorem scalar_mul (x y : Hy K) :
    Op.scalar (S := S) (G := G) (x * y) = Op.scalar x * Op.scalar y :=
  op_ext fun _ _ _ => by classical simp [coeff_scalar]

def scalarHom : Hy K →+* Op S K G where
  toFun := Op.scalar
  map_zero' := scalar_zero
  map_one' := scalar_one
  map_add' := scalar_add
  map_mul' := scalar_mul

theorem scalar_neg (x : Hy K) :
    Op.scalar (S := S) (G := G) (-x) = -Op.scalar x := map_neg scalarHom x

theorem scalar_sub (x y : Hy K) :
    Op.scalar (S := S) (G := G) (x - y) = Op.scalar x - Op.scalar y := map_sub scalarHom x y

theorem scalar_injective [Nonempty S] :
    Function.Injective (Op.scalar (S := S) (K := K) (G := G)) := by
  inhabit S.El
  intro x y h
  have := congrArg (fun A => A.coeff default default 1) h
  classical simpa [coeff_scalar] using this

theorem scalar_ne_zero [Nonempty S] {x : Hy K} (hx : x ≠ 0) :
    (Op.scalar (S := S) (G := G) x) ≠ 0 := by
  rw [← scalar_zero]; exact fun h => hx (scalar_injective h)

theorem coeff_one (i j : S) (gp : Hy G) :
    (1 : Op S K G).coeff i j gp =
      letI := Classical.propDecidable (i = j ∧ 1 = gp)
      if i = j ∧ 1 = gp then 1 else 0 := by
  rw [← scalar_one, coeff_scalar]

theorem coeff_gate_mul (g₀ : G) (A : Op S K G) (i j : S) (gp : Hy G) :
    (Op.gate g₀ * A).coeff i j gp = A.coeff i j ((std g₀ : Hy G)⁻¹ * gp) := by
  obtain ⟨r, fv, dv, hf, hd, hg0⟩ := op_gate_pay (S := S) (K := K) g₀
  obtain ⟨qa, av, ha⟩ := op_reidx_lift A r
  obtain ⟨qi, iv, hi⟩ := elem_reidx_lift i (r.comp qa)
  obtain ⟨qj, jv, hj⟩ := elem_reidx_lift j ((r.comp qa).comp qi)
  obtain ⟨qg, gv, hg⟩ := germ_reidx_hy gp (((r.comp qa).comp qi).comp qj).stage
  let q := qa.comp (qi.comp (qj.comp qg))
  have hg' : germ qg.stage (fun k => g₀⁻¹ * gv k) = (std g₀ : Hy G)⁻¹ * gp := by
    rw [← hg, ← germ_const qg.stage g₀, germ_inv', germ_mul']
  rw [op_coeff_eval (Op.gate g₀ * A) i j gp (r := (r.comp q))
        (op_mul_pay ((pay_reidx q fv).trans hf) ((pay_reidx q dv).trans hd)
          (op_reidx_pay hg0 q) (op_reidx_pay ha (qi.comp (qj.comp qg))))
        ((pay_reidx qg _).trans ((pay_reidx qj _).trans hi))
        ((pay_reidx qg _).trans hj) hg,
      op_coeff_eval A i j _ (r := (r.comp q)) (op_reidx_pay ha (qi.comp (qj.comp qg)))
        ((pay_reidx qg _).trans ((pay_reidx qj _).trans hi))
        ((pay_reidx qg _).trans hj) hg']
  apply germ_eq.mpr
  filter_upwards with k
  have e : (@HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ (fv (q k)) _ _)
      (@Matrix.diagonal _ (MonoidAlgebra K G) (dv (q k)) _ (fun _ => MonoidAlgebra.single g₀ (1 : K)))
      (av (qi.run (qj.run (qg.run k))))) (iv (qj.run (qg.run k))) (jv (qg.run k)) =
      MonoidAlgebra.single g₀ (1 : K) * av (qi.run (qj.run (qg.run k))) (iv (qj.run (qg.run k))) (jv (qg.run k)) :=
    Matrix.diagonal_mul ..
  exact (congrArg (fun z => z.coeff (gv k)) e).trans (by rw [MonoidAlgebra.coeff_single_mul_apply, one_mul])

theorem coeff_mul_gate (g₀ : G) (A : Op S K G) (i j : S) (gp : Hy G) :
    (A * Op.gate g₀).coeff i j gp = A.coeff i j (gp * (std g₀ : Hy G)⁻¹) := by
  obtain ⟨r, fv, dv, hf, hd, hg0⟩ := op_gate_pay (S := S) (K := K) g₀
  obtain ⟨qa, av, ha⟩ := op_reidx_lift A r
  obtain ⟨qi, iv, hi⟩ := elem_reidx_lift i (r.comp qa)
  obtain ⟨qj, jv, hj⟩ := elem_reidx_lift j ((r.comp qa).comp qi)
  obtain ⟨qg, gv, hg⟩ := germ_reidx_hy gp (((r.comp qa).comp qi).comp qj).stage
  let q := qa.comp (qi.comp (qj.comp qg))
  have hg' : germ qg.stage (fun k => gv k * g₀⁻¹) = gp * (std g₀ : Hy G)⁻¹ := by
    rw [← hg, ← germ_const qg.stage g₀, germ_inv', germ_mul']
  rw [op_coeff_eval (A * Op.gate g₀) i j gp (r := (r.comp q))
        (op_mul_pay ((pay_reidx q fv).trans hf) ((pay_reidx q dv).trans hd)
          (op_reidx_pay ha (qi.comp (qj.comp qg))) (op_reidx_pay hg0 q))
        ((pay_reidx qg _).trans ((pay_reidx qj _).trans hi))
        ((pay_reidx qg _).trans hj) hg,
      op_coeff_eval A i j _ (r := (r.comp q)) (op_reidx_pay ha (qi.comp (qj.comp qg)))
        ((pay_reidx qg _).trans ((pay_reidx qj _).trans hi))
        ((pay_reidx qg _).trans hj) hg']
  apply germ_eq.mpr
  filter_upwards with k
  have e : (@HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ (fv (q k)) _ _)
      (av (qi.run (qj.run (qg.run k))))
      (@Matrix.diagonal _ (MonoidAlgebra K G) (dv (q k)) _ (fun _ => MonoidAlgebra.single g₀ (1 : K))))
      (iv (qj.run (qg.run k))) (jv (qg.run k)) =
      av (qi.run (qj.run (qg.run k))) (iv (qj.run (qg.run k))) (jv (qg.run k)) * MonoidAlgebra.single g₀ (1 : K) :=
    Matrix.mul_diagonal ..
  exact (congrArg (fun z => z.coeff (gv k)) e).trans (by rw [MonoidAlgebra.coeff_mul_single_apply, mul_one])

theorem coeff_gate (g₀ : G) (i j : S) (gp : Hy G) :
    (Op.gate (S := S) (K := K) g₀).coeff i j gp =
      letI := Classical.propDecidable (i = j ∧ std g₀ = gp)
      if i = j ∧ std g₀ = gp then 1 else 0 := by
  classical
  rw [← mul_one (Op.gate g₀), coeff_gate_mul, coeff_one]
  have he : (1 : Hy G) = (std g₀ : Hy G)⁻¹ * gp ↔ std g₀ = gp := by
    obtain ⟨j0, gv, rfl⟩ := germ_of_hy gp
    rw [hy_one_eq, ← germ_const j0 (1 : G), ← germ_const j0 g₀, germ_inv', germ_mul', germ_eq, germ_eq]
    exact ⟨fun h => h.mono fun _ hk => by simpa [eq_inv_mul_iff_mul_eq] using hk,
           fun h => h.mono fun _ hk => by simp [hk]⟩
  simp [he]

@[simp] theorem gate_one : Op.gate (S := S) (K := K) (1 : G) = (1 : Op S K G) :=
  op_ext fun _ _ _ => by classical simp [coeff_gate, coeff_one, hy_one_eq]

theorem gate_mul (g h : G) :
    Op.gate (S := S) (K := K) (g * h) = Op.gate g * Op.gate h :=
  op_ext fun i j gp => by
    classical
    rw [coeff_gate_mul, coeff_gate, coeff_gate]
    have he : std h = (std g : Hy G)⁻¹ * gp ↔ std (g * h) = gp := by
      obtain ⟨j0, gv, rfl⟩ := germ_of_hy gp
      rw [← germ_const j0 h, ← germ_const j0 g, ← germ_const j0 (g * h), germ_inv', germ_mul', germ_eq, germ_eq]
      exact ⟨fun h' => h'.mono fun _ hk => by simpa [eq_inv_mul_iff_mul_eq] using hk,
             fun h' => h'.mono fun _ hk => by simp [← hk]⟩
    simp [he]

theorem coeff_ofMatrix (M : HMatrix S S K) (i j : S) (gp : Hy G) :
    (Op.ofMatrix (G := G) M).coeff i j gp =
      letI := Classical.propDecidable (1 = gp)
      if 1 = gp then M i j else 0 := by
  classical
  obtain ⟨r, mv, hm, ho⟩ := op_ofMatrix_pay (G := G) M
  obtain ⟨qi, iv, hi⟩ := elem_reidx_lift i r
  obtain ⟨qj, jv, hj⟩ := elem_reidx_lift j (r.comp qi)
  obtain ⟨qg, gv, hg⟩ := germ_reidx_hy gp ((r.comp qi).comp qj).stage
  let q := qi.comp (qj.comp qg)
  have ho' := op_reidx_pay ho q
  have hi' := (pay_reidx qg _).trans ((pay_reidx qj _).trans hi)
  have hj' := (pay_reidx qg _).trans hj
  rw [op_coeff_eval _ i j gp (r := (r.comp q)) ho' hi' hj' hg]
  have hMij : M i j = germ qg.stage (fun k => mv (q k) (iv (qj (qg k))) (jv (qg k))) :=
    hmat_entry_eval M i j (r := r.comp q) ((pay_reidx q mv).trans hm) hi' hj'
  by_cases hg1 : 1 = gp
  · rw [ite_eq_left hg1, hMij]
    have h1v : ∀ᶠ k in base qg.stage, (1 : G) = gv k :=
      germ_eq.mp ((germ_const qg.stage (1 : G)).trans (hg1.trans hg.symm))
    apply germ_eq.mpr
    filter_upwards [h1v] with k hk
    exact (show ((mv (q.run k)).map (MonoidAlgebra.single (1 : G)) (iv (qj.run (qg.run k))) (jv (qg.run k))).coeff (gv k) =
      (MonoidAlgebra.single (1 : G) (mv (q.run k) (iv (qj.run (qg.run k))) (jv (qg.run k)))).coeff (gv k) from rfl).trans
      (by rw [← hk, MonoidAlgebra.coeff_single]; simp)
  · rw [ite_eq_right hg1, hy_zero_eq, ← germ_const qg.stage (0 : K)]
    have h1v : ∀ᶠ k in base qg.stage, (1 : G) ≠ gv k :=
      base_em_resolve_left fun he => hg1 ((germ_const qg.stage (1 : G)).symm.trans ((germ_eq.mpr he).trans hg))
    apply germ_eq.mpr
    filter_upwards [h1v] with k hk
    exact (show ((mv (q.run k)).map (MonoidAlgebra.single (1 : G)) (iv (qj.run (qg.run k))) (jv (qg.run k))).coeff (gv k) =
      (MonoidAlgebra.single (1 : G) (mv (q.run k) (iv (qj.run (qg.run k))) (jv (qg.run k)))).coeff (gv k) from rfl).trans
      (by rw [MonoidAlgebra.coeff_single]; simp [hk])

theorem ofMatrix_commute (M : HMatrix S S K) (g₀ : G) :
    Commute (Op.ofMatrix (G := G) M) (Op.gate g₀) := by
  apply op_ext
  intro i j gp
  classical
  rw [coeff_mul_gate, coeff_gate_mul, coeff_ofMatrix, coeff_ofMatrix]
  have he : (1 : Hy G) = gp * (std g₀ : Hy G)⁻¹ ↔ (1 : Hy G) = (std g₀ : Hy G)⁻¹ * gp := by
    obtain ⟨j0, gv, rfl⟩ := germ_of_hy gp
    rw [hy_one_eq, ← germ_const j0 (1 : G), ← germ_const j0 g₀, germ_inv', germ_mul', germ_mul', germ_eq, germ_eq]
    exact ⟨fun h => h.mono fun _ hk => by dsimp only at hk ⊢; rw [eq_mul_inv_iff_mul_eq, one_mul] at hk; rw [eq_inv_mul_iff_mul_eq, mul_one, hk],
           fun h => h.mono fun _ hk => by dsimp only at hk ⊢; rw [eq_inv_mul_iff_mul_eq, mul_one] at hk; rw [eq_mul_inv_iff_mul_eq, one_mul, hk]⟩
  simp [he]

theorem opMatrix_apply (A : Op S K G) (i j : S) :
    opMatrix A i j = A.coeff i j 1 := by
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  obtain ⟨qi, iv, hi⟩ := elem_reidx_lift i r
  obtain ⟨qj, jv, hj⟩ := elem_reidx_lift j (r.comp qi)
  let q := qi.comp qj
  have ha' := op_reidx_pay ha q
  have hi' := (pay_reidx qj _).trans hi
  rw [op_coeff_eval A i j 1 (r := (r.comp q)) ha' hi' hj (germ_const q.stage (1 : G))]
  have hM := opMatrix_pay (r := r.comp q) ha'
  rw [hmat_entry_eval (opMatrix A) i j (r := r.comp q) hM hi' hj]
  exact germ_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)

/-! ## 4. Gate Support & Pure Operators (`Op/Support.lean`) -/

theorem supported_iff_pay {A : Op S K G} {t : Set G}
    {r : Reidx (obj_single_tok S).choose}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A) :
    A.Supported t ↔ ∀ᶠ k in base r.stage, ∀ i j g, (av k i j).coeff g ≠ 0 → g ∈ t := by
  classical
  let pm := exists_pay ((tok_payload A).trans (op_tok_eq S K G))
  exact ⟨fun h => op_base_all_of_reidx (p := fun A => ∀ i j g, (A i j).coeff g ≠ 0 → g ∈ t) pm.choose_spec.choose_spec ha h,
         fun h => op_base_all_of_reidx (p := fun A => ∀ i j g, (A i j).coeff g ≠ 0 → g ∈ t) ha pm.choose_spec.choose_spec h⟩

@[simp] theorem supported_zero (t : Set G) : (0 : Op S K G).Supported t := by
  let r : Reidx (obj_single_tok S).choose := Reidx.grow le_rfl
  exact (supported_iff_pay (op_zero_pay r)).mpr (Filter.Eventually.of_forall fun _ _ _ _ => by simp)

theorem Supported.mono {A : Op S K G} {s t : Set G}
    (h : A.Supported s) (k : s ⊆ t) : A.Supported t := by
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  exact (supported_iff_pay ha).mpr (Filter.Eventually.mono ((supported_iff_pay ha).mp h) fun _ hk i j g hne => k (hk i j g hne))

theorem Supported.add {A B : Op S K G} {s : Set G}
    (h : A.Supported s) (k : B.Supported s) : (A + B).Supported s := by
  obtain ⟨r, av, bv, ha, hb⟩ := op_exists_pay₂ A B
  refine (supported_iff_pay (op_add_pay ha hb)).mpr ?_
  filter_upwards [(supported_iff_pay ha).mp h, (supported_iff_pay hb).mp k] with w ha' hb' i j g hne
  by_contra hns
  have h1 : (av w i j).coeff g = 0 := not_imp_comm.mp (ha' i j g) hns
  have h2 : (bv w i j).coeff g = 0 := not_imp_comm.mp (hb' i j g) hns
  exact hne (by simp [h1, h2])

theorem Supported.neg {A : Op S K G} {s : Set G} (h : A.Supported s) : (-A).Supported s := by
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  refine (supported_iff_pay (op_neg_pay ha)).mpr ?_
  filter_upwards [(supported_iff_pay ha).mp h] with w hw i j g hne
  exact hw i j g (by simpa using hne)

theorem Supported.sub {A B : Op S K G} {s : Set G}
    (h : A.Supported s) (k : B.Supported s) : (A - B).Supported s := by
  rw [sub_eq_add_neg]; exact Supported.add h (Supported.neg k)

theorem Supported.scalar_mul {A : Op S K G} {s : Set G}
    (h : A.Supported s) (x : Hy K) : (Op.scalar x * A).Supported s := by
  obtain ⟨r, dv, xv, hdv, _, hs⟩ := op_scalar_pay (S := S) (G := G) x
  obtain ⟨qf, fv, hf⟩ := fint_reidx_lift r
  obtain ⟨qa, av, ha⟩ := op_reidx_lift A (r.comp qf)
  let q := qf.comp qa
  have hmul := op_mul_pay (r := r.comp q) ((pay_reidx qa fv).trans hf) ((pay_reidx q dv).trans hdv) (op_reidx_pay hs q) ha
  refine (supported_iff_pay hmul).mpr ?_
  filter_upwards [(supported_iff_pay ha).mp h] with w hw i j g hne
  have hne' : (xv (q w) * (av w i j).coeff g) ≠ 0 := by
    letI := fv (qa w); letI := dv (q w)
    have e : (@HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ (fv (qa w)) _ _)
        (Matrix.diagonal (fun _ => MonoidAlgebra.single (1 : G) (xv (q w)))) (av w)) i j =
        MonoidAlgebra.single (1 : G) (xv (q w)) * av w i j := Matrix.diagonal_mul ..
    intro h0; apply hne
    exact (congrArg (fun z => z.coeff g) e).trans ((MonoidAlgebra.coeff_single_one_mul ..).trans h0)
  exact hw i j g (right_ne_zero_of_mul hne')

theorem Supported.mul {A B : Op S K G} {s t : Set G}
    (h : A.Supported s) (k : B.Supported t) : (A * B).Supported (s * t) := by
  obtain ⟨r, av, bv, ha, hb⟩ := op_exists_pay₂ A B
  obtain ⟨qf, fv, hf⟩ := fint_reidx_lift r
  obtain ⟨qd, dv, hd⟩ := deceq_reidx_lift (r.comp qf)
  let q := qf.comp qd
  have ha' := op_reidx_pay ha q
  have hb' := op_reidx_pay hb q
  have hmul := op_mul_pay (r := (r.comp qf).comp qd) ((pay_reidx qd fv).trans hf) hd ha' hb'
  refine (supported_iff_pay hmul).mpr ?_
  filter_upwards [(supported_iff_pay ha').mp h, (supported_iff_pay hb').mp k] with w ha'w hb'w i j g hne
  have hne' : (∑ l ∈ (fv (qd w)).elems, av (q.run w) i l * bv (q.run w) l j).coeff g ≠ 0 := by
    intro h0
    apply hne
    letI := fv (qd w); letI := dv w
    change (∑ l ∈ (fv (qd w)).elems, av (q.run w) i l * bv (q.run w) l j).coeff g = 0
    exact h0
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne'
  obtain ⟨l, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum] at hne
  obtain ⟨g', _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨g', ha'w i l g' (left_ne_zero_of_mul hne),
    g'⁻¹ * g, hb'w l j (g'⁻¹ * g) (right_ne_zero_of_mul hne),
    mul_inv_cancel_left g' g⟩

@[simp] theorem supported_gate (g₀ : G) : (Op.gate (S := S) (K := K) g₀).Supported {g₀} := by
  classical
  obtain ⟨r, _, dv, _, _, hg⟩ := op_gate_pay (S := S) (K := K) g₀
  refine (supported_iff_pay hg).mpr (Filter.Eventually.of_forall fun w i j h hne => ?_)
  let := dv w
  by_cases e : i = j
  · subst e
    have h1 : (MonoidAlgebra.single g₀ (1 : K)).coeff h ≠ 0 := by
      simpa [Matrix.diagonal_apply] using hne
    have h2 : g₀ = h := by
      by_contra hgh
      exact h1 (by simp [MonoidAlgebra.coeff_single, hgh])
    exact h2.symm
  · exact (hne (by simp [Matrix.diagonal_apply, e])).elim

theorem pure_iff {A : Op S K G} :
    A.Pure ↔ ∀ (i j : S) (gp : Hy G), gp ≠ 1 → A.coeff i j gp = 0 := by
  constructor
  · intro hp i j gp hne
    obtain ⟨r, av, ha⟩ := op_exists_pay A
    obtain ⟨qi, iv, hi⟩ := elem_reidx_lift i r
    obtain ⟨qj, jv, hj⟩ := elem_reidx_lift j (r.comp qi)
    obtain ⟨qg, gv, hg⟩ := germ_reidx_hy gp ((r.comp qi).comp qj).stage
    let q := qi.comp (qj.comp qg)
    have ha' := op_reidx_pay ha q
    have hi' := (pay_reidx qg _).trans ((pay_reidx qj _).trans hi)
    have hj' := (pay_reidx qg _).trans hj
    rw [op_coeff_eval A i j gp (r := (r.comp q)) ha' hi' hj' hg, hy_zero_eq, ← germ_const qg.stage (0 : K)]
    have hgn : ∀ᶠ k in base qg.stage, gv k ≠ 1 := by
      exact base_em_resolve_left fun h1 => hne (hg.symm.trans ((germ_eq.mpr h1).trans (germ_const _ _)))
    apply germ_eq.mpr
    filter_upwards [(supported_iff_pay ha').mp hp, hgn] with k hk hne_k
    by_contra hc
    exact hne_k (hk _ _ _ hc)
  · intro h
    classical
    obtain ⟨r, av, ha⟩ := op_exists_pay A
    refine (supported_iff_pay ha).mpr ?_
    by_contra hno
    have hfreq : ∃ᶠ k in base r.stage, ∃ i j g, (av k i j).coeff g ≠ 0 ∧ g ≠ 1 := by
      simpa using Filter.not_eventually.mp hno
    have hw : ∀ k, (∃ i j g, (av k i j).coeff g ≠ 0 ∧ g ≠ 1) →
        ∃ (x y : (obj_single_tok S).choose_spec.choose (r k)) (g0 : G),
          (av k x y).coeff g0 ≠ 0 ∧ g0 ≠ 1 := fun _ hk => hk
    have hne_ev : ∀ᶠ k in base r.stage,
        Nonempty ((obj_single_tok S).choose_spec.choose (r k)) := by
      exact base_em_resolve_right fun hemp =>
        hfreq (hemp.mono fun k hk hbad => let ⟨x, _, _, _⟩ := hbad; hk ⟨x⟩)
    obtain ⟨q, _, hqne⟩ := reindex_of_eventually hne_ev
    let rq := r.comp q
    let iv : ∀ k, (obj_single_tok S).choose_spec.choose (rq k) := fun k =>
      if hk : ∃ i j g, (av (q k) i j).coeff g ≠ 0 ∧ g ≠ 1 then hk.choose else (hqne k).some
    let jv : ∀ k, (obj_single_tok S).choose_spec.choose (rq k) := fun k =>
      if hk : ∃ i j g, (av (q k) i j).coeff g ≠ 0 ∧ g ≠ 1 then hk.choose_spec.choose else (hqne k).some
    let gv : Sample → G := fun k =>
      if hk : ∃ i j g, (av (q k) i j).coeff g ≠ 0 ∧ g ≠ 1 then hk.choose_spec.choose_spec.choose else 1
    let i : S := fromPayload S (pay rq.stage iv) ((tok_pay ..).trans ((g_reidx rq _).trans (elem_tok_rep S).symm))
    let j : S := fromPayload S (pay rq.stage jv) ((tok_pay ..).trans ((g_reidx rq _).trans (elem_tok_rep S).symm))
    let gp : Hy G := germ rq.stage gv
    have hfreq_q : ∃ᶠ k in base rq.stage, ∃ i j g, (av (q k) i j).coeff g ≠ 0 ∧ g ≠ 1 := by
      intro hno'
      apply hfreq
      change ∀ᶠ w in full, ¬ ∃ i j g, (av (trim r.stage w) i j).coeff g ≠ 0 ∧ g ≠ 1
      change ∀ᶠ w in full, ¬ ∃ i j g, (av (q (trim rq.stage w)) i j).coeff g ≠ 0 ∧ g ≠ 1 at hno'
      exact (q.eqv.and hno').mono fun w hw => by change ¬ ∃ i j g, (av (trim r.stage w) i j).coeff g ≠ 0 ∧ g ≠ 1; rw [← hw.1]; exact hw.2
    have hgp_ne : gp ≠ 1 := by
      intro he1
      have h1 : ∀ᶠ k in base rq.stage, gv k = 1 := germ_eq_std.mp he1
      obtain ⟨k, hk_bad, hk_one⟩ := (hfreq_q.and_eventually h1).exists
      dsimp only [gv] at hk_one
      rw [dite_eq_left hk_bad] at hk_one
      exact hk_bad.choose_spec.choose_spec.choose_spec.2 hk_one
    have hzero := h i j gp hgp_ne
    rw [op_coeff_eval A i j gp (op_reidx_pay ha q) (payload_fromPayload _ _).symm (payload_fromPayload _ _).symm rfl,
        hy_zero_eq, ← germ_const rq.stage (0 : K)] at hzero
    obtain ⟨k, hk_bad, hk_z⟩ := (hfreq_q.and_eventually (germ_eq.mp hzero)).exists
    dsimp only [iv, jv, gv] at hk_z
    simp only [hk_bad, ↓reduceDIte] at hk_z
    exact hk_bad.choose_spec.choose_spec.choose_spec.1 hk_z

omit [HIdx S] in
theorem Pure.supp {A : Op S K G} (h : A.Pure) : A.FiniteSupport :=
  ⟨{1}, Set.finite_singleton _, h⟩

theorem Pure.ofMatrix_opMatrix {A : Op S K G} (h : A.Pure) :
    Op.ofMatrix (G := G) (opMatrix A) = A :=
  op_ext fun i j gp => by
    classical
    rw [coeff_ofMatrix, opMatrix_apply]
    by_cases e : 1 = gp
    · subst e; simp
    · simp [e, pure_iff.mp h i j gp (Ne.symm e)]

theorem Pure.commute {A : Op S K G} (h : A.Pure) (g₀ : G) :
    Commute A (Op.gate g₀) := by
  rw [← Pure.ofMatrix_opMatrix h]; exact ofMatrix_commute ..

@[simp] theorem pure_zero : (0 : Op S K G).Pure := supported_zero _
@[simp] theorem pure_one : (1 : Op S K G).Pure := by rw [← gate_one]; exact supported_gate _
@[simp] theorem pure_scalar (x : Hy K) : (Op.scalar (S := S) (G := G) x).Pure :=
  pure_iff.mpr fun _ _ _ h => by classical simp [coeff_scalar, Ne.symm h]
@[simp] theorem pure_ofMatrix (M : HMatrix S S K) : (Op.ofMatrix (G := G) M).Pure :=
  pure_iff.mpr fun _ _ _ h => by classical simp [coeff_ofMatrix, Ne.symm h]

theorem Pure.add {A B : Op S K G} (h : A.Pure) (k : B.Pure) : (A + B).Pure := Supported.add h k
theorem Pure.neg {A : Op S K G} (h : A.Pure) : (-A).Pure := Supported.neg h
theorem Pure.sub {A B : Op S K G} (h : A.Pure) (k : B.Pure) : (A - B).Pure := Supported.sub h k
theorem Pure.mul {A B : Op S K G} (h : A.Pure) (k : B.Pure) : (A * B).Pure := by
  simpa [Op.Pure] using Supported.mul h k

theorem FiniteSupport.add {A B : Op S K G} (h : A.FiniteSupport) (k : B.FiniteSupport) :
    (A + B).FiniteSupport := by
  obtain ⟨s, hs, ha⟩ := h; obtain ⟨t, ht, hb⟩ := k
  exact ⟨s ∪ t, hs.union ht, Supported.add (Supported.mono ha (Set.subset_union_left : s ⊆ s ∪ t)) (Supported.mono hb (Set.subset_union_right : t ⊆ s ∪ t))⟩

theorem FiniteSupport.neg {A : Op S K G} (h : A.FiniteSupport) : (-A).FiniteSupport := by
  obtain ⟨s, hs, ha⟩ := h; exact ⟨s, hs, Supported.neg ha⟩

theorem FiniteSupport.sub {A B : Op S K G} (h : A.FiniteSupport) (k : B.FiniteSupport) :
    (A - B).FiniteSupport := by
  rw [sub_eq_add_neg]; exact FiniteSupport.add h (FiniteSupport.neg k)

theorem FiniteSupport.mul {A B : Op S K G} (h : A.FiniteSupport) (k : B.FiniteSupport) :
    (A * B).FiniteSupport := by
  obtain ⟨s, hs, ha⟩ := h; obtain ⟨t, ht, hb⟩ := k
  exact ⟨s * t, hs.mul ht, Supported.mul ha hb⟩

theorem finiteSupport_gate (g₀ : G) : (Op.gate (S := S) (K := K) g₀).FiniteSupport :=
  ⟨{g₀}, Set.finite_singleton _, supported_gate g₀⟩

omit [Group G] [HIdx S] in
theorem FiniteSupport.finset {A : Op S K G} (h : A.FiniteSupport) :
    ∃ s : Finset G, A.Supported (s : Set G) := by
  obtain ⟨_, hs, h⟩ := h
  exact ⟨hs.toFinset, by simpa⟩

/-- Constant-term (`g₀`) pure piece of an operator (verbatim `Op.piece`). -/
def piece (A : Op S K G) (g₀ : G) : Op S K G :=
  let pm := exists_pay ((tok_payload A).trans (op_tok_eq S K G))
  let d := pay pm.choose.stage
    (fun k => (pm.choose_spec.choose k).map (fun a => MonoidAlgebra.single (1 : G) (a.coeff g₀)))
  have hd : tok d = (opObj S K G).token :=
    (tok_pay ..).trans ((g_reidx pm.choose _).trans (op_tok_eq S K G).symm)
  fromPayload _ d hd

omit [HIdx S] in
theorem piece_pay {A : Op S K G} (g₀ : G)
    {r : Reidx (obj_single_tok S).choose}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
      ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A) :
    pay r.stage (fun k => (av k).map (fun a => MonoidAlgebra.single (1 : G) (a.coeff g₀))) =
      payload (piece A g₀) := by
  classical
  let pm := exists_pay ((tok_payload A).trans (op_tok_eq S K G))
  have hdef : payload (piece A g₀) =
      pay pm.choose.stage (fun k => (pm.choose_spec.choose k).map (fun a => MonoidAlgebra.single (1 : G) (a.coeff g₀))) :=
    payload_fromPayload _ _
  rw [hdef]
  let jt := r.stage.joint pm.choose.stage
  let q1 := Reidx.grow (Stage.le_joint_left r.stage pm.choose.stage)
  let q2 := Reidx.grow (Stage.le_joint_right r.stage pm.choose.stage)
  rw [← pay_reidx q1, ← pay_reidx q2]
  have hα : ∀ᶠ k in base jt,
      (obj_single_tok S).choose_spec.choose (r (q1 k)) =
      (obj_single_tok S).choose_spec.choose (pm.choose (q2 k)) :=
    geq.mp ((g_reidx q1 _).trans ((g_reidx r _).trans ((g_reidx pm.choose _).symm.trans (g_reidx q2 _).symm)))
  have hp : ∀ᶠ k in base jt,
      (⟨Matrix ((obj_single_tok S).choose_spec.choose (r (q1 k)))
          ((obj_single_tok S).choose_spec.choose (r (q1 k))) (MonoidAlgebra K G), av (q1 k)⟩ : D.{0}) =
      ⟨Matrix ((obj_single_tok S).choose_spec.choose (pm.choose (q2 k)))
          ((obj_single_tok S).choose_spec.choose (pm.choose (q2 k))) (MonoidAlgebra K G),
        pm.choose_spec.choose (q2 k)⟩ :=
    geq.mp ((pay_reidx q1 av).trans (ha.trans (pm.choose_spec.choose_spec.symm.trans (pay_reidx q2 _).symm)))
  apply geq.mpr
  filter_upwards [hα, hp] with k hαk hpk
  have hfn : ∀ {β₁ β₂ : Type} (hβ : β₁ = β₂)
      (m₁ : Matrix β₁ β₁ (MonoidAlgebra K G)) (m₂ : Matrix β₂ β₂ (MonoidAlgebra K G)),
      (⟨Matrix β₁ β₁ (MonoidAlgebra K G), m₁⟩ : D.{0}) = ⟨Matrix β₂ β₂ (MonoidAlgebra K G), m₂⟩ →
      (⟨Matrix β₁ β₁ (MonoidAlgebra K G), m₁.map (fun a => MonoidAlgebra.single (1 : G) (a.coeff g₀))⟩ : D.{0}) =
        ⟨Matrix β₂ β₂ (MonoidAlgebra K G), m₂.map (fun a => MonoidAlgebra.single (1 : G) (a.coeff g₀))⟩ := by
    intro β₁ β₂ hβ m₁ m₂ hm
    subst hβ; rw [dyn_inj hm]
  exact hfn hαk _ _ hpk

@[simp] theorem pure_piece (A : Op S K G) (g₀ : G) : (piece A g₀).Pure := by
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  refine (supported_iff_pay (piece_pay g₀ ha)).mpr (Filter.Eventually.of_forall fun w i j h hne => ?_)
  have h1 : (MonoidAlgebra.single (1 : G) ((av w i j).coeff g₀)).coeff h ≠ 0 := by simpa [Matrix.map_apply] using hne
  by_contra hgh
  exact h1 (by simp [MonoidAlgebra.coeff_single, Ne.symm hgh])

theorem coeff_piece (A : Op S K G) (g₀ : G) (i j : S) (gp : Hy G) :
    (piece A g₀).coeff i j gp =
      letI := Classical.propDecidable (1 = gp)
      if 1 = gp then A.coeff i j (std g₀) else 0 := by
  classical
  obtain ⟨r, av, ha⟩ := op_exists_pay A
  obtain ⟨qi, iv, hi⟩ := elem_reidx_lift i r
  obtain ⟨qj, jv, hj⟩ := elem_reidx_lift j (r.comp qi)
  obtain ⟨qg, gv, hg⟩ := germ_reidx_hy gp ((r.comp qi).comp qj).stage
  let q := qi.comp (qj.comp qg)
  have ha' := op_reidx_pay ha q
  have hi' := (pay_reidx qg _).trans ((pay_reidx qj _).trans hi)
  have hj' := (pay_reidx qg _).trans hj
  rw [op_coeff_eval (piece A g₀) i j gp (r := (r.comp q)) (piece_pay g₀ ha') hi' hj' hg]
  by_cases hg1 : 1 = gp
  · rw [ite_eq_left hg1, op_coeff_eval A i j (std g₀) (r := (r.comp q)) ha' hi' hj' (germ_const qg.stage g₀)]
    have h1v : ∀ᶠ k in base qg.stage, (1 : G) = gv k :=
      germ_eq.mp ((germ_const qg.stage (1 : G)).trans (hg1.trans hg.symm))
    apply germ_eq.mpr
    filter_upwards [h1v] with k hk
    have e : gv k = 1 := hk.symm
    have hmap : ((av (q.run k)).map (fun a => MonoidAlgebra.single (1 : G) (a.coeff g₀))) (iv (qj.run (qg.run k))) (jv (qg.run k)) =
        MonoidAlgebra.single (1 : G) ((av (q.run k) (iv (qj.run (qg.run k))) (jv (qg.run k))).coeff g₀) := rfl
    exact (congrArg (fun z => z.coeff (gv k)) hmap).trans (by rw [e, MonoidAlgebra.coeff_single, Finsupp.single_eq_same])
  · rw [ite_eq_right hg1, hy_zero_eq, ← germ_const qg.stage (0 : K)]
    have h1v : ∀ᶠ k in base qg.stage, (1 : G) ≠ gv k :=
      base_em_resolve_left fun h1 => hg1 ((germ_const qg.stage (1 : G)).symm.trans ((germ_eq.mpr h1).trans hg))
    apply germ_eq.mpr
    filter_upwards [h1v] with k hk
    have hmap : ((av (q.run k)).map (fun a => MonoidAlgebra.single (1 : G) (a.coeff g₀))) (iv (qj.run (qg.run k))) (jv (qg.run k)) =
        MonoidAlgebra.single (1 : G) ((av (q.run k) (iv (qj.run (qg.run k))) (jv (qg.run k))).coeff g₀) := rfl
    exact (congrArg (fun z => z.coeff (gv k)) hmap).trans (show (MonoidAlgebra.single (1 : G) ((av (q.run k) (iv (qj.run (qg.run k))) (jv (qg.run k))).coeff g₀)).coeff (gv k) = 0 by rw [MonoidAlgebra.coeff_single]; exact Finsupp.single_eq_of_ne hk.symm)

theorem coeff_piece_gate (A : Op S K G) (g₀ : G) (i j : S) (gp : Hy G) :
    (piece A g₀ * Op.gate g₀).coeff i j gp =
      letI := Classical.propDecidable (std g₀ = gp)
      if std g₀ = gp then A.coeff i j gp else 0 := by
  classical
  rw [coeff_mul_gate, coeff_piece]
  have he : (1 : Hy G) = gp * (std g₀ : Hy G)⁻¹ ↔ std g₀ = gp := by
    obtain ⟨j0, gv, rfl⟩ := germ_of_hy gp
    rw [hy_one_eq, ← germ_const j0 (1 : G), ← germ_const j0 g₀, germ_inv', germ_mul', germ_eq, germ_eq]
    exact ⟨fun h => h.mono fun _ hk => by dsimp only at hk ⊢; rw [eq_mul_inv_iff_mul_eq, one_mul] at hk; exact hk,
           fun h => h.mono fun _ hk => by dsimp only at hk ⊢; rw [← hk, mul_inv_cancel]⟩
  simp only [he]
  split
  · next h => rw [h]
  · rfl

theorem Supported.expand {A : Op S K G} {s : Finset G} (h : A.Supported (s : Set G)) :
    A = ∑ g₀ ∈ s, piece A g₀ * Op.gate g₀ := by
  classical
  apply op_ext
  intro i j gp
  rw [coeff_sum]
  by_cases he : A.coeff i j gp = 0
  · rw [he]
    symm
    refine Finset.sum_eq_zero fun g₀ _ => ?_
    rw [coeff_piece_gate]
    split
    · exact he
    · rfl
  · obtain ⟨r, av, ha⟩ := op_exists_pay A
    obtain ⟨qi, iv, hi⟩ := elem_reidx_lift i r
    obtain ⟨qj, jv, hj⟩ := elem_reidx_lift j (r.comp qi)
    obtain ⟨qg, gv, hg⟩ := germ_reidx_hy gp ((r.comp qi).comp qj).stage
    let q := qi.comp (qj.comp qg)
    have ha' := op_reidx_pay ha q
    have hi' := (pay_reidx qg _).trans ((pay_reidx qj _).trans hi)
    have hj' := (pay_reidx qg _).trans hj
    have he_g := op_coeff_eval A i j gp (r := r.comp q) ha' hi' hj' hg
    rw [he_g] at he
    have hgn : ∀ᶠ k in base qg.stage, (av (q k) (iv (qj (qg k))) (jv (qg k))).coeff (gv k) ≠ 0 := by
      exact base_em_resolve_left fun h0 => he ((germ_eq.mpr h0).trans (germ_const _ _))
    have hmem : ∀ᶠ k in base qg.stage, gv k ∈ s := by
      filter_upwards [(supported_iff_pay (r := r.comp q) ha').mp h, hgn] with k hk hnk
      exact Finset.mem_coe.mp (hk _ _ _ hnk)
    have hex_s : ∀ (t : Finset G), (∀ᶠ k in base qg.stage, gv k ∈ t) → ∃ x ∈ t, std x = gp := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro h0
        exfalso
        exact (h0.mono fun _ hk => Finset.notMem_empty _ hk).exists.choose_spec
      | insert a t ha_t ih =>
        intro ht
        have := base_ev_or (ht.mono fun _ hk => by simpa [Finset.mem_insert] using hk)
        rcases this with hea | het
        · exact ⟨a, Finset.mem_insert_self a t, (germ_const qg.stage a).symm.trans ((germ_eq.mpr (hea.mono fun _ h => h.symm)).trans hg)⟩
        · obtain ⟨x, hx, hxg⟩ := ih het
          exact ⟨x, Finset.mem_insert_of_mem hx, hxg⟩
    obtain ⟨x, hx, hxg⟩ := hex_s s hmem
    rw [Finset.sum_eq_single_of_mem x hx, coeff_piece_gate, ite_eq_left hxg]
    intro y _ hne
    rw [coeff_piece_gate, ite_eq_right]
    intro hy
    exact hne (std_injective' (hy.trans hxg.symm))

end Algebra

end Conjectures.Bsd.FsRebuildFixed.OpExt
