import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1Transfer

/- Adapted from openai/math, OAI.NumberTheory.RankCircuits.NSA.{Internal,InternalLaw}
   at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section

namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit
open Conjectures.Bsd.ShaInitialV2.W2

/- The stage comparison and composition arguments are adapted from the
   private proofs in the p619 W2bLawRichOracle source. -/
theorem ieval_spec {A B : Obj.{0}} (f : Arr A B) (x : A)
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


def Reidx.ident (j : Stage) : Reidx j :=
  ⟨j, id, le_rfl, Filter.Eventually.of_forall fun _ => rfl⟩

section
variable {A B : Obj.{0}} {j : Stage} {α β : Sample → Type}

theorem Rep.arr (a : Rep j A α) (b : Rep j B β) :
    Rep j (Arr A B) (fun k => α k → β k) := by
  apply rep_obj.mpr
  rw [Arr, obj₂, Obj.token_ofToken, rep_obj.mp a, rep_obj.mp b]
  rfl

theorem Rep.eval {f : Arr A B} {x : A} {fv : ∀ k, α k → β k} {xv : ∀ k, α k}
    (a : Rep j A α) (b : Rep j B β) (hf : Rep j f fv) (hx : Rep j x xv) :
    Rep j (ieval f x) (fun k => fv k (xv k)) :=
  ieval_spec f x (rep_obj.mp a) (rep_obj.mp b) (rf := .ident j) (fv := fv) hf
    (rx := .ident j) (xv := xv) hx

theorem arr_ext {f g : Arr A B} (h : ∀ x : A, ieval f x = ieval g x) : f = g := by
  obtain ⟨s, a, b, ha, hb⟩ := pair_rep_hy A B
  obtain ⟨r, fv, hf⟩ := (ha.arr hb).exists_rep f
  obtain ⟨t, gv, hg⟩ := ((ha.arr hb).reidx r).exists_rep g
  have hA := (ha.reidx r).reidx t
  have hB := (hb.reidx r).reidx t
  have ht := Transfer.tr_all A _ (fun x => ieval f x = ieval g x)
    (fun k x => fv (t k) x = gv k x) hA
    (fun x q xv hx => (Rep.eval (hA.reidx q) (hB.reidx q) ((hf.reidx t).reidx q) hx).eq_iff
      (Rep.eval (hA.reidx q) (hB.reidx q) (hg.reidx q) hx))
  exact ((hf.reidx t).eq_iff hg).mpr ((ht.mp h).mono fun _ e => funext e)

end

theorem rep_truth {j : Stage} {p : Hy Prop} {q : Sample → Prop} (h : Rep j p q) :
    Transfer.Tr j (Truth p) q := by
  change (germEquiv Prop p).1 = (gc Prop True).1 ↔ _
  rw [rep_hy.mp h]
  change (g j q).1 = (g j (fun _ => True)).1 ↔ _
  constructor
  · intro e
    have t : g j q = g j (fun _ => True) := Subtype.ext e
    exact (geq.mp t).mono fun _ hi => Eq.mp hi.symm trivial
  · intro e
    have t : g j q = g j (fun _ => True) :=
      geq.mpr (e.mono fun _ hi => propext (iff_true_intro hi))
    rw [t]

@[simp] theorem truth_std (p : Prop) : Truth (std p) ↔ p :=
  (rep_truth (rep_std .first p)).trans eventually_const

@[simp] theorem std_truth (p : Hy Prop) : std (Truth p) = p := by
  obtain ⟨j, x, hx⟩ := exists_rep_hy p
  exact (Transfer.rep_truthData _ _ (rep_truth hx)).unique hx

theorem truth_ext {p q : Hy Prop} (h : Truth p ↔ Truth q) : p = q :=
  (std_truth p).symm.trans ((congrArg std (propext h)).trans (std_truth q))

instance {A : Obj.{0}} : Membership A.El (IPred A).El :=
  ⟨fun p x => Truth (ieval p x)⟩

theorem ipred_ext {A : Obj.{0}} {p q : IPred A} (h : ∀ x : A, x ∈ p ↔ x ∈ q) : p = q :=
  arr_ext fun x => truth_ext (h x)

end Conjectures.Bsd.ShaAvArenaV2.NSA

namespace Conjectures.Bsd.ShaInitialV2.W2
universe u
open Filter Conjectures.Bsd.ShaAvArenaV2.NSA Conjectures.Bsd.ShaAvArenaV2.ShelfModel

@[simp] theorem icomp_apply {A B C : Obj.{0}} (g : Arr B C) (f : Arr A B) (a : A) :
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
    dsimp only [icomp]; exact payload_fromPayload _ _ _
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


@[simp] theorem iid_apply {A : Obj.{0}} (x : A) : ieval (iid A) x = x := by
  let s := obj_single_tok A
  let j := s.choose
  let α := s.choose_spec.choose
  have ha : Rep j A α := rep_obj.mpr s.choose_spec.choose_spec
  have hi : Rep j (iid A) (fun k => fun z : α k => z) := by
    dsimp only [iid]
    exact payload_fromPayload _ _ _
  obtain ⟨r, xv, hx⟩ := ha.exists_rep x
  exact (Rep.eval (ha.reidx r) (ha.reidx r) (hi.reidx r) hx).unique hx

@[simp] theorem iconst_apply {A B : Obj.{0}} (b : B) (x : A) :
    ieval (iconst A b) x = b := by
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
  have ha := (rep_obj.mpr hA).reidx rb
  have hb := (rep_obj.mpr hB).reidx rb
  have hbv : Rep rb.stage b bv := pb.choose_spec.choose_spec.symm
  have hc : Rep rb.stage (iconst A b) (fun k => fun _ : α (r1 (rb k)) => bv k) := by
    dsimp only [iconst]
    exact payload_fromPayload _ _ _
  obtain ⟨r, xv, hx⟩ := ha.exists_rep x
  exact (Rep.eval (ha.reidx r) (hb.reidx r) (hc.reidx r) hx).unique (hbv.reidx r)

theorem isInternal_arr {A B : Obj.{0}} (f : Arr A B) :
    IsInternal (fun i => ieval f i) := ⟨f, rfl⟩

theorem IsInternal.comp {A B C : Obj.{0}}
    {f : B → C} (hf : IsInternal f) {g : A → B} (hg : IsInternal g) :
    IsInternal (fun x => f (g x)) := by
  rcases hf with ⟨f, rfl⟩
  rcases hg with ⟨g, rfl⟩
  exact ⟨icomp f g, funext fun _ => (icomp_apply ..).symm⟩

theorem isInternal_const (A : Obj.{0}) {B : Obj.{0}} (y : B) :
    IsInternal (fun _ : A => y) :=
  ⟨iconst A y, funext fun _ => (iconst_apply ..).symm⟩

instance (I : Probe) : Testable I.obj := I.test

theorem Testable.exists_retract {A : Obj.{0}} [h : Testable A] :
    ∃ (I : Probe) (r : Arr I.obj A) (s : Arr A I.obj),
      ∀ a, ieval r (ieval s a) = a :=
  ⟨⟨A, h⟩, iid A, iid A, fun a => by simp⟩

theorem legal_auto {α : Sort u} {S : Space} [Law α S] [AllLegal α] (x : α) :
    Legal x := AllLegal.legal_all x

end Conjectures.Bsd.ShaInitialV2.W2
