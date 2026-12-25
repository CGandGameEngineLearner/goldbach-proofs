import Conjectures.Bsd.ShaAvJetsComplete.M10eHTagMount

/-!
Coefficient rules for `mount`, `Op.mask`, `Op.control`, and `Op.inflate`:
`hp_apply_pay`, `arrApp_pay`, `diag_inflate`, `coeff_mul_mask`, `coeff_mask_mul`,
`coeff_mul_control`, `coeff_control_mul`, `mount_local`, `mount_robust`,
`mount_rank`, and `mount_plain`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Op/{PortCoeff,Block}.lean
  OAI/NumberTheory/ShaFiniteness/Jets/{Mount,Extras}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit hiding G
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.Pas Conjectures.Bsd.ShaAvArenaV2.Jets
open Filter Classical

namespace OpAlg

section MaskControlCoeff

variable {S A B : Obj.{0}} {K G : Type} [Field K]

private lemma d_eq_heq_m {α β : Type} {a : α} {b : β}
    (h : (⟨α, a⟩ : NSA.GermKit.D.{0}) = ⟨β, b⟩) : α = β ∧ HEq a b := by
  cases h; exact ⟨rfl, HEq.rfl⟩

private lemma d_mk_eq_m {α β : Type} {a : α} {b : β} (e : α = β) (h : HEq a b) :
    (⟨α, a⟩ : NSA.GermKit.D.{0}) = ⟨β, b⟩ := by
  subst e; cases eq_of_heq h; rfl

private lemma same_stage_heq_m {j : Stage} {α₁ α₂ : Sample → Type}
    {v₁ : ∀ k, α₁ k} {v₂ : ∀ k, α₂ k} (h : pay j v₁ = pay j v₂) :
    ∀ᶠ k in base j, α₁ k = α₂ k ∧ HEq (v₁ k) (v₂ k) :=
  (geq.mp h).mono fun _ hk => d_eq_heq_m hk

private lemma payload_inj_m {I : Obj.{0}} {x y : I} (h : payload x = payload y) : x = y :=
  I.store.injective (Subtype.ext h)

private lemma port_get_heq_m {A₁ A₂ B₁ B₂ : Type} (eA : A₁ = A₂) (eB : B₁ = B₂)
    {p₁ : Port A₁ B₁} {p₂ : Port A₂ B₂} (hp : HEq p₁ p₂)
    {a₁ : A₁} {a₂ : A₂} (ha : HEq a₁ a₂) : HEq (p₁.get a₁) (p₂.get a₂) := by
  subst eA; subst eB; cases eq_of_heq hp; cases eq_of_heq ha; exact HEq.rfl

private lemma fun_app_heq {X₁ X₂ Y₁ Y₂ : Type} (e1 : X₁ = X₂) (e2 : Y₁ = Y₂)
    {f₁ : X₁ → Y₁} {f₂ : X₂ → Y₂} {u₁ : X₁} {u₂ : X₂}
    (hf : HEq f₁ f₂) (hu : HEq u₁ u₂) : HEq (f₁ u₁) (f₂ u₂) := by
  subst e1; subst e2; cases eq_of_heq hf; cases eq_of_heq hu; exact HEq.rfl

lemma ieval_pay {f : Arr S A} {i : S}
    {s : Stage} {α β : Sample → Type}
    (hS : S.token = GermKit.g s α) (hA : A.token = GermKit.g s β)
    {fv : ∀ k, α k → β k} {iv : ∀ k, α k}
    (hf : payload f = pay s fv) (hi : payload i = pay s iv) :
    payload (f i) = pay s (fun k => fv k (iv k)) := by
  change payload (ieval f i) = _
  unfold ieval; dsimp only
  let pa := obj_pair_tok S A
  let sa := pa.choose; let αa := pa.choose_spec.choose; let βa := pa.choose_spec.choose_spec.choose
  have hSa : S.token = GermKit.g sa αa := pa.choose_spec.choose_spec.choose_spec.1
  have hAa : A.token = GermKit.g sa βa := pa.choose_spec.choose_spec.choose_spec.2
  have hArra : (Arr S A).token = GermKit.g sa (fun k => αa k → βa k) := by
    rw [Arr, obj₂, Obj.token_ofToken, hSa, hAa]; rfl
  let pf := exists_pay ((tok_payload f).trans hArra)
  let rf := pf.choose; let f0 := pf.choose_spec.choose
  let pi := exists_pay ((tok_payload i).trans (hSa.trans (g_reidx rf αa).symm))
  let ri := pi.choose; let i0 := pi.choose_spec.choose
  rw [payload_fromPayload]
  let w := ri.stage.joint s
  let q0 := Reidx.grow (Stage.le_joint_left ri.stage s)
  let q1 := Reidx.grow (Stage.le_joint_right ri.stage s)
  rw [← pay_reidx q0, ← pay_reidx q1]
  have eS : ∀ᶠ k in base w, αa (rf (ri (q0 k))) = α (q1 k) :=
    geq.mp ((g_reidx q0 _).trans ((g_reidx ri _).trans ((g_reidx rf αa).trans
      (hSa.symm.trans (hS.trans (g_reidx q1 α).symm)))))
  have eA : ∀ᶠ k in base w, βa (rf (ri (q0 k))) = β (q1 k) :=
    geq.mp ((g_reidx q0 _).trans ((g_reidx ri _).trans ((g_reidx rf βa).trans
      (hAa.symm.trans (hA.trans (g_reidx q1 β).symm)))))
  have ef : ∀ᶠ k in base w, HEq (f0 (ri (q0 k))) (fv (q1 k)) :=
    (same_stage_heq_m ((pay_reidx q0 _).trans ((pay_reidx ri _).trans
      (pf.choose_spec.choose_spec.trans (hf.trans (pay_reidx q1 fv).symm))))).mono fun _ h => h.2
  have ei : ∀ᶠ k in base w, HEq (i0 (q0 k)) (iv (q1 k)) :=
    (same_stage_heq_m ((pay_reidx q0 _).trans
      (pi.choose_spec.choose_spec.trans (hi.trans (pay_reidx q1 iv).symm)))).mono fun _ h => h.2
  exact geq.mpr ((eS.and (eA.and (ef.and ei))).mono fun k ⟨es, ea, hf', hi'⟩ =>
    d_mk_eq_m ea (fun_app_heq es ea hf' hi'))

lemma hp_apply_pay {x : HP S A} {i : S}
    {s : Stage} {α β : Sample → Type}
    (hS : S.token = GermKit.g s α) (hA : A.token = GermKit.g s β)
    {xv : ∀ k, Port (α k) (β k)} {iv : ∀ k, α k}
    (hx : payload x = pay s xv) (hi : payload i = pay s iv) :
    payload (x i) = pay s (fun k => (xv k).get (iv k)) := by
  change payload (hpGet x i) = _
  let pt := obj_pair_tok S A
  let s0 := pt.choose; let α0 := pt.choose_spec.choose; let β0 := pt.choose_spec.choose_spec.choose
  have hS0 : S.token = GermKit.g s0 α0 := pt.choose_spec.choose_spec.choose_spec.1
  have hA0 : A.token = GermKit.g s0 β0 := pt.choose_spec.choose_spec.choose_spec.2
  have hP0 : (HP S A).token = GermKit.g s0 (fun k => Port (α0 k) (β0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, hS0, hA0]; rfl
  let px := exists_pay ((tok_payload x).trans hP0)
  let rx := px.choose; let x0 := px.choose_spec.choose
  have hget : payload (hpGet x) = pay rx.stage (fun k => (x0 k).get) := by
    unfold hpGet; dsimp only; exact payload_fromPayload _ _
  have hS1 : S.token = GermKit.g rx.stage (fun k => α0 (rx k)) :=
    hS0.trans (g_reidx rx α0).symm
  have hA1 : A.token = GermKit.g rx.stage (fun k => β0 (rx k)) :=
    hA0.trans (g_reidx rx β0).symm
  have hget_s : payload (hpGet x) = pay s (fun k => (xv k).get) := by
    let w := rx.stage.joint s
    let q0 := Reidx.grow (Stage.le_joint_left rx.stage s)
    let q1 := Reidx.grow (Stage.le_joint_right rx.stage s)
    rw [hget, ← pay_reidx q0, ← pay_reidx q1]
    have eS : ∀ᶠ k in base w, α0 (rx (q0 k)) = α (q1 k) :=
      geq.mp ((g_reidx q0 _).trans (hS1.symm.trans (hS.trans (g_reidx q1 α).symm)))
    have eA : ∀ᶠ k in base w, β0 (rx (q0 k)) = β (q1 k) :=
      geq.mp ((g_reidx q0 _).trans (hA1.symm.trans (hA.trans (g_reidx q1 β).symm)))
    have ex : ∀ᶠ k in base w, HEq (x0 (q0 k)) (xv (q1 k)) :=
      (same_stage_heq_m ((pay_reidx q0 _).trans
        (px.choose_spec.choose_spec.trans (hx.trans (pay_reidx q1 xv).symm)))).mono fun _ h => h.2
    refine geq.mpr ((eS.and (eA.and ex)).mono fun k ⟨es, ea, hx'⟩ => ?_)
    have : ∀ {X₁ X₂ Y₁ Y₂ : Type} (e1 : X₁ = X₂) (e2 : Y₁ = Y₂)
        {p₁ : Port X₁ Y₁} {p₂ : Port X₂ Y₂}, HEq p₁ p₂ →
        (⟨X₁ → Y₁, p₁.get⟩ : NSA.GermKit.D.{0}) = ⟨X₂ → Y₂, p₂.get⟩ := by
      intro X₁ X₂ Y₁ Y₂ e1 e2 p₁ p₂ hp'; subst e1; subst e2; cases eq_of_heq hp'; rfl
    exact this es ea hx'
  exact ieval_pay hS hA hget_s hi

lemma truth_ieval_iff {p : IPred S} {i : S}
    {s : Stage} {α : Sample → Type} {pv : ∀ k, α k → Prop} {iv : ∀ k, α k}
    (hS : S.token = GermKit.g s α) (hp : payload p = pay s pv) (hi : payload i = pay s iv) :
    Truth (p i) ↔ ∀ᶠ k in base s, pv k (iv k) := by
  have hF : (fixed Prop).token = GermKit.g s (fun _ => Prop) := rfl
  have happ : payload (p i) = pay s (fun k => pv k (iv k)) := ieval_pay hS hF hp hi
  have hpayC : payload (p i) = payC Prop (germEquiv Prop (p i)) := rfl
  have htrue : payC Prop (gc Prop True) = pay s (fun _ => True) := by
    have h1 : gc Prop True = GermKit.g s (fun _ => True) :=
      (geq.mpr (Eventually.of_forall fun _ => rfl)).symm
    change payC Prop (gc Prop True) = payC Prop (GermKit.g s (fun _ => True))
    exact congrArg (payC Prop) h1
  unfold Truth
  constructor
  · intro ht
    have hg : germEquiv Prop (p i) = gc Prop True := Subtype.ext ht
    have h1 : pay s (fun k => pv k (iv k)) = pay s (fun _ => True) := by
      rw [← happ, hpayC, hg, htrue]
    exact (same_stage_heq_m h1).mono fun k ⟨_, hh⟩ => (eq_of_heq hh).mpr trivial
  · intro he
    have h1 : pay s (fun k => pv k (iv k)) = pay s (fun _ => True) :=
      geq.mpr (he.mono fun k hk => d_mk_eq_m rfl (heq_of_eq (propext ⟨fun _ => trivial, fun _ => hk⟩)))
    have h2 : payC Prop (germEquiv Prop (p i)) = payC Prop (gc Prop True) := by
      rw [← hpayC, happ, h1, ← htrue]
    have h3 : germEquiv Prop (p i) = gc Prop True :=
      (payCEquiv Prop).injective (Subtype.ext h2)
    exact congrArg Subtype.val h3

lemma diag_inflate [HIdx S] [HIdx A] [HIdx B] [Group G]
    {p : HP S A} {q : HP S B} (ho : hpOrth p q) {X : Op A K G}
    {i i' : S} {g₀ : Hy G} (h : Op.coeff (Op.inflate p X) i i' g₀ ≠ 0) :
    q i = q i' := by
  let s0 := (support S.token).joint ((support A.token).joint (support B.token))
  obtain ⟨α0, hS0⟩ := support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)
  obtain ⟨β0, hA0⟩ := support_le (d := A.token) (j := s0)
    ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
  obtain ⟨γ0, hB0⟩ := support_le (d := B.token) (j := s0)
    ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))
  have hPp0 : (HP S A).token = GermKit.g s0 (fun k => Port (α0 k) (β0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hS0, ← hA0]; rfl
  have hPq0 : (HP S B).token = GermKit.g s0 (fun k => Port (α0 k) (γ0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hS0, ← hB0]; rfl
  have hX0 : (opObj A K G).token =
      GermKit.g s0 (fun k => Matrix (β0 k) (β0 k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, ← hA0]; rfl
  obtain ⟨rp, pv, hpv⟩ := exists_pay ((tok_payload p).trans hPp0)
  obtain ⟨rq, qv, hqv⟩ := exists_pay ((tok_payload q).trans (hPq0.trans (g_reidx rp _).symm))
  obtain ⟨rx, xv, hxv⟩ :=
    exists_pay ((tok_payload X).trans (hX0.trans (g_reidx (rp.comp rq) _).symm))
  obtain ⟨ri, iv, hiv⟩ :=
    exists_pay ((tok_payload i).trans (hS0.symm.trans (g_reidx ((rp.comp rq).comp rx) _).symm))
  obtain ⟨rj, jv, hjv⟩ :=
    exists_pay ((tok_payload i').trans (hS0.symm.trans (g_reidx (((rp.comp rq).comp rx).comp ri) _).symm))
  obtain ⟨sg, gv, hgv⟩ := g_surj G (germEquiv G g₀)
  let j := rj.stage.joint sg
  let r1 := Reidx.grow (Stage.le_joint_left rj.stage sg)
  let r2 := Reidx.grow (Stage.le_joint_right rj.stage sg)
  let α : Sample → Type := fun k => α0 (rp (rq (rx (ri (rj (r1 k))))))
  let β : Sample → Type := fun k => β0 (rp (rq (rx (ri (rj (r1 k))))))
  let γ : Sample → Type := fun k => γ0 (rp (rq (rx (ri (rj (r1 k))))))
  let pv' : ∀ k, Port (α k) (β k) := fun k => pv (rq (rx (ri (rj (r1 k)))))
  let qv' : ∀ k, Port (α k) (γ k) := fun k => qv (rx (ri (rj (r1 k))))
  let xv' : ∀ k, Matrix (β k) (β k) (MonoidAlgebra K G) := fun k => xv (ri (rj (r1 k)))
  let iv' : ∀ k, α k := fun k => iv (rj (r1 k))
  let jv' : ∀ k, α k := fun k => jv (r1 k)
  let gv' : Sample → G := fun k => gv (r2 k)
  have hSt : S.token = GermKit.g j α := hS0.symm.trans (g_reidx (((((rp.comp rq).comp rx).comp ri).comp rj).comp r1) α0).symm
  have hAt : A.token = GermKit.g j β := hA0.symm.trans (g_reidx (((((rp.comp rq).comp rx).comp ri).comp rj).comp r1) β0).symm
  have hBt : B.token = GermKit.g j γ := hB0.symm.trans (g_reidx (((((rp.comp rq).comp rx).comp ri).comp rj).comp r1) γ0).symm
  have hP : payload p = pay j pv' :=
    hpv.symm.trans (pay_reidx ((((rq.comp rx).comp ri).comp rj).comp r1) pv).symm
  have hQ : payload q = pay j qv' :=
    hqv.symm.trans (pay_reidx (((rx.comp ri).comp rj).comp r1) qv).symm
  have hX : payload X = pay j xv' :=
    hxv.symm.trans (pay_reidx ((ri.comp rj).comp r1) xv).symm
  have hi : payload i = pay j iv' := hiv.symm.trans (pay_reidx (rj.comp r1) iv).symm
  have hj : payload i' = pay j jv' := hjv.symm.trans (pay_reidx r1 jv).symm
  have hg : germEquiv G g₀ = GermKit.g j gv' := hgv.symm.trans (g_reidx r2 gv).symm
  have hfib : ∀ᶠ k in base j, (pv' k).Fiber (iv' k) (jv' k) := by
    rw [coeff_eq_pay hSt (OpExt.inflate_pay hSt hAt hP hX) hi hj hg] at h
    by_contra hnot
    apply h
    have hnf : ∀ᶠ k in base j, ¬ (pv' k).Fiber (iv' k) (jv' k) :=
      ((Ultrafilter.eventually_or (f := uf.map (trim j))).mp
        (Eventually.of_forall fun k => Classical.em _)).resolve_left hnot
    rw [show (0 : Hy K) = germ j (fun _ => (0 : K)) from (germ_const j 0).symm]
    exact germ_eq_iff.mpr (hnf.mono fun k hk => by simp [Port.infM, Port.vary, hk])
  have horth : ∀ᶠ k in base j, (pv' k).Orth (qv' k) :=
    (hpOrth_iff_pay hSt hAt hBt hP hQ).mp ho
  exact payload_inj_m (by
    rw [hp_apply_pay hSt hBt hQ hi, hp_apply_pay hSt hBt hQ hj]
    exact geq.mpr ((hfib.and horth).mono fun k ⟨hf, hor⟩ =>
      d_mk_eq_m rfl (heq_of_eq (by
        dsimp only
        change (pv' k).put (iv' k) ((pv' k).get (jv' k)) = jv' k at hf
        rw [← hf, hor.free]))))

lemma coeff_mul_mask [HIdx S] [Group G] (M : Op S K G) (p : IPred S) (i i' : S) (g₀ : Hy G) :
    Op.coeff (M * Op.mask p) i i' g₀ =
      if Truth (p i') then Op.coeff M i i' g₀ else 0 := by
  obtain ⟨j0, α0, f0, d0, mv0, hS0, hf0, hd0, hM0⟩ := op_repr1 M
  have hP0 : (IPred S).token = GermKit.g j0 (fun k => α0 k → Prop) := by
    rw [IPred, Arr, obj₂, Obj.token_ofToken, hS0]; rfl
  obtain ⟨rp, pv0, hpv0⟩ := exists_pay ((tok_payload p).trans hP0)
  obtain ⟨ri, iv0, hiv0⟩ := exists_pay ((tok_payload i).trans (hS0.trans (g_reidx rp α0).symm))
  obtain ⟨rj, jv0, hjv0⟩ :=
    exists_pay ((tok_payload i').trans (hS0.trans (g_reidx (rp.comp ri) α0).symm))
  obtain ⟨sg, gv0, hgv0⟩ := g_surj G (germEquiv G g₀)
  let j := rj.stage.joint sg
  let r1 := Reidx.grow (Stage.le_joint_left rj.stage sg)
  let r2 := Reidx.grow (Stage.le_joint_right rj.stage sg)
  let α : Sample → Type := fun k => α0 (rp (ri (rj (r1 k))))
  let fS : ∀ k, Fintype (α k) := fun k => f0 (rp (ri (rj (r1 k))))
  let dS : ∀ k, DecidableEq (α k) := fun k => d0 (rp (ri (rj (r1 k))))
  let mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G) := fun k => mv0 (rp (ri (rj (r1 k))))
  let pv : ∀ k, α k → Prop := fun k => pv0 (ri (rj (r1 k)))
  let iv : ∀ k, α k := fun k => iv0 (rj (r1 k))
  let jv : ∀ k, α k := fun k => jv0 (r1 k)
  let gv : Sample → G := fun k => gv0 (r2 k)
  have hSt : S.token = GermKit.g j α := hS0.trans (g_reidx (((rp.comp ri).comp rj).comp r1) α0).symm
  have hfS : payload (inferInstance : HIdx S).idxFin = pay j fS :=
    hf0.trans (pay_reidx (((rp.comp ri).comp rj).comp r1) f0).symm
  have hdS : payload (inferInstance : HIdx S).idxDec = pay j dS :=
    hd0.trans (pay_reidx (((rp.comp ri).comp rj).comp r1) d0).symm
  have hM : payload M = pay j mv := hM0.trans (pay_reidx (((rp.comp ri).comp rj).comp r1) mv0).symm
  have hP : payload p = pay j pv := hpv0.symm.trans (pay_reidx ((ri.comp rj).comp r1) pv0).symm
  have hi : payload i = pay j iv := hiv0.symm.trans (pay_reidx (rj.comp r1) iv0).symm
  have hj : payload i' = pay j jv := hjv0.symm.trans (pay_reidx r1 jv0).symm
  have hg : germEquiv G g₀ = GermKit.g j gv := hgv0.symm.trans (g_reidx r2 gv0).symm
  rw [coeff_eq_pay hSt (OpExt.mul_pay hSt hfS hdS hM (OpExt.mask_pay hSt hdS hP)) hi hj hg,
      coeff_eq_pay hSt hM hi hj hg]
  by_cases hmem : Truth (p i')
  · rw [if_pos hmem]
    have hpe := (truth_ieval_iff hSt hP hj).mp hmem
    refine germ_eq_iff.mpr (hpe.mono fun k hk => ?_)
    letI := fS k; letI := dS k
    simp [Matrix.mul_diagonal, hk]
  · rw [if_neg hmem, show (0 : Hy K) = germ j (fun _ => (0 : K)) from (germ_const j 0).symm]
    have hnp : ∀ᶠ k in base j, ¬ pv k (jv k) :=
      ((Ultrafilter.eventually_or (f := uf.map (trim j))).mp
        (Eventually.of_forall fun k => Classical.em _)).resolve_left
        (fun h => hmem ((truth_ieval_iff hSt hP hj).mpr h))
    refine germ_eq_iff.mpr (hnp.mono fun k hk => ?_)
    letI := fS k; letI := dS k
    simp [Matrix.mul_diagonal, hk]

lemma coeff_mask_mul [HIdx S] [Group G] (p : IPred S) (M : Op S K G) (i i' : S) (g₀ : Hy G) :
    Op.coeff (Op.mask p * M) i i' g₀ =
      if Truth (p i) then Op.coeff M i i' g₀ else 0 := by
  obtain ⟨j0, α0, f0, d0, mv0, hS0, hf0, hd0, hM0⟩ := op_repr1 M
  have hP0 : (IPred S).token = GermKit.g j0 (fun k => α0 k → Prop) := by
    rw [IPred, Arr, obj₂, Obj.token_ofToken, hS0]; rfl
  obtain ⟨rp, pv0, hpv0⟩ := exists_pay ((tok_payload p).trans hP0)
  obtain ⟨ri, iv0, hiv0⟩ := exists_pay ((tok_payload i).trans (hS0.trans (g_reidx rp α0).symm))
  obtain ⟨rj, jv0, hjv0⟩ :=
    exists_pay ((tok_payload i').trans (hS0.trans (g_reidx (rp.comp ri) α0).symm))
  obtain ⟨sg, gv0, hgv0⟩ := g_surj G (germEquiv G g₀)
  let j := rj.stage.joint sg
  let r1 := Reidx.grow (Stage.le_joint_left rj.stage sg)
  let r2 := Reidx.grow (Stage.le_joint_right rj.stage sg)
  let α : Sample → Type := fun k => α0 (rp (ri (rj (r1 k))))
  let fS : ∀ k, Fintype (α k) := fun k => f0 (rp (ri (rj (r1 k))))
  let dS : ∀ k, DecidableEq (α k) := fun k => d0 (rp (ri (rj (r1 k))))
  let mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G) := fun k => mv0 (rp (ri (rj (r1 k))))
  let pv : ∀ k, α k → Prop := fun k => pv0 (ri (rj (r1 k)))
  let iv : ∀ k, α k := fun k => iv0 (rj (r1 k))
  let jv : ∀ k, α k := fun k => jv0 (r1 k)
  let gv : Sample → G := fun k => gv0 (r2 k)
  have hSt : S.token = GermKit.g j α := hS0.trans (g_reidx (((rp.comp ri).comp rj).comp r1) α0).symm
  have hfS : payload (inferInstance : HIdx S).idxFin = pay j fS :=
    hf0.trans (pay_reidx (((rp.comp ri).comp rj).comp r1) f0).symm
  have hdS : payload (inferInstance : HIdx S).idxDec = pay j dS :=
    hd0.trans (pay_reidx (((rp.comp ri).comp rj).comp r1) d0).symm
  have hM : payload M = pay j mv := hM0.trans (pay_reidx (((rp.comp ri).comp rj).comp r1) mv0).symm
  have hP : payload p = pay j pv := hpv0.symm.trans (pay_reidx ((ri.comp rj).comp r1) pv0).symm
  have hi : payload i = pay j iv := hiv0.symm.trans (pay_reidx (rj.comp r1) iv0).symm
  have hj : payload i' = pay j jv := hjv0.symm.trans (pay_reidx r1 jv0).symm
  have hg : germEquiv G g₀ = GermKit.g j gv := hgv0.symm.trans (g_reidx r2 gv0).symm
  rw [coeff_eq_pay hSt (OpExt.mul_pay hSt hfS hdS (OpExt.mask_pay hSt hdS hP) hM) hi hj hg,
      coeff_eq_pay hSt hM hi hj hg]
  by_cases hmem : Truth (p i)
  · rw [if_pos hmem]
    have hpe := (truth_ieval_iff hSt hP hi).mp hmem
    refine germ_eq_iff.mpr (hpe.mono fun k hk => ?_)
    letI := fS k; letI := dS k
    simp [Matrix.diagonal_mul, hk]
  · rw [if_neg hmem, show (0 : Hy K) = germ j (fun _ => (0 : K)) from (germ_const j 0).symm]
    have hnp : ∀ᶠ k in base j, ¬ pv k (iv k) :=
      ((Ultrafilter.eventually_or (f := uf.map (trim j))).mp
        (Eventually.of_forall fun k => Classical.em _)).resolve_left
        (fun h => hmem ((truth_ieval_iff hSt hP hi).mpr h))
    refine germ_eq_iff.mpr (hnp.mono fun k hk => ?_)
    letI := fS k; letI := dS k
    simp [Matrix.diagonal_mul, hk]

end MaskControlCoeff

end OpAlg

end Conjectures.Bsd.ShaAvJetsComplete
