import Conjectures.Bsd.ShaAvJetsComplete.M09aGrowth

/-!
Pure-germ operator representation and payload lemmas on
`Conjectures.Bsd.ShaAvArenaV2.Op`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Op/{Basic,Integral,Cost,Inverse,Port,PortCoeff,Rat,Support,Block}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.Pas
open Filter Classical

private lemma heq_matrix_map {α β R T : Type} (f : R → T) (e : α = β)
    {a : Matrix α α R} {b : Matrix β β R} (h : HEq a b) :
    (⟨Matrix α α T, a.map f⟩ : D.{0}) = ⟨Matrix β β T, b.map f⟩ := by
  subst e; cases eq_of_heq h; rfl

private lemma heq_matrix_pred {α β R : Type}
    (P : ∀ {γ : Type}, Matrix γ γ R → Prop)
    (e : α = β) {a : Matrix α α R} {b : Matrix β β R} (h : HEq a b) :
    P a ↔ P b := by
  subst e; cases eq_of_heq h; exact Iff.rfl

private lemma heq_matrix_val {α β R U : Type}
    (F : ∀ {γ : Type}, Matrix γ γ R → U)
    (e : α = β) {a : Matrix α α R} {b : Matrix β β R} (h : HEq a b) :
    F a = F b := by
  subst e; cases eq_of_heq h; rfl

private lemma heq_diag_mk {α β R : Type} [Zero R] (e : α = β)
    {d₁ : DecidableEq α} {d₂ : DecidableEq β} (hd : HEq d₁ d₂)
    {f₁ : α → R} {f₂ : β → R} (hf : HEq f₁ f₂) :
    (⟨Matrix α α R, letI := d₁; Matrix.diagonal f₁⟩ : D.{0}) =
    ⟨Matrix β β R, letI := d₂; Matrix.diagonal f₂⟩ := by
  subst e; cases eq_of_heq hd; cases eq_of_heq hf; rfl

private lemma heq_diag_const_mk {α β R : Type} [Zero R] (e : α = β)
    {d₁ : DecidableEq α} {d₂ : DecidableEq β} (hd : HEq d₁ d₂)
    {c₁ c₂ : R} (hc : c₁ = c₂) :
    (⟨Matrix α α R, letI := d₁; Matrix.diagonal (fun _ => c₁)⟩ : D.{0}) =
    ⟨Matrix β β R, letI := d₂; Matrix.diagonal (fun _ => c₂)⟩ := by
  subst e; cases eq_of_heq hd; subst hc; rfl

private lemma heq_infM_mk {α₁ α₂ β₁ β₂ R : Type} [Zero R]
    (eα : α₁ = α₂) (eβ : β₁ = β₂)
    {p₁ : Port α₁ β₁} {p₂ : Port α₂ β₂} (hp : HEq p₁ p₂)
    {m₁ : Matrix β₁ β₁ R} {m₂ : Matrix β₂ β₂ R} (hm : HEq m₁ m₂) :
    (⟨Matrix α₁ α₁ R, p₁.infM m₁⟩ : D.{0}) = ⟨Matrix α₂ α₂ R, p₂.infM m₂⟩ := by
  subst eα; subst eβ; cases eq_of_heq hp; cases eq_of_heq hm; rfl

private lemma heq_rank_eq {α₁ α₂ K G : Type} [Field K] [Group G] (e : α₁ = α₂)
    {f₁ : Fintype α₁} {f₂ : Fintype α₂} (hf : HEq f₁ f₂)
    {m₁ : Matrix α₁ α₁ (MonoidAlgebra K G)} {m₂ : Matrix α₂ α₂ (MonoidAlgebra K G)} (hm : HEq m₁ m₂) :
    (letI := f₁; ((m₁.map (fun a => a.coeff 1)).rank)) =
    (letI := f₂; ((m₂.map (fun a => a.coeff 1)).rank)) := by
  subst e; cases eq_of_heq hf; cases eq_of_heq hm; rfl

private lemma pay_matrix_eq_of_eq {j₁ j₂ : Stage} {α₁ α₂ : Sample → Type} {R : Type}
    {m₁ : ∀ k, Matrix (α₁ k) (α₁ k) R} {m₂ : ∀ k, Matrix (α₂ k) (α₂ k) R}
    (hS : g j₁ α₁ = g j₂ α₂) (hM : pay j₁ m₁ = pay j₂ m₂) :
    let j := j₁.joint j₂
    let r₁ := Reidx.grow (Stage.le_joint_left j₁ j₂)
    let r₂ := Reidx.grow (Stage.le_joint_right j₁ j₂)
    ∀ᶠ k in base j, α₁ (r₁ k) = α₂ (r₂ k) ∧ HEq (m₁ (r₁ k)) (m₂ (r₂ k)) := by
  intro j r₁ r₂
  refine ((g_type_eq hS).and (pay_heq_of_eq hM)).mono fun k ⟨he, _, hh⟩ => ⟨he, hh⟩

private lemma pay_matrix_pred_iff {j₁ j₂ : Stage} {α₁ α₂ : Sample → Type} {R : Type}
    (P : ∀ {γ : Type}, Matrix γ γ R → Prop)
    {m₁ : ∀ k, Matrix (α₁ k) (α₁ k) R} {m₂ : ∀ k, Matrix (α₂ k) (α₂ k) R}
    (hS : g j₁ α₁ = g j₂ α₂) (hM : pay j₁ m₁ = pay j₂ m₂) :
    (∀ᶠ k in base j₁, P (m₁ k)) ↔ ∀ᶠ k in base j₂, P (m₂ k) := by
  let j := j₁.joint j₂
  let r₁ := Reidx.grow (Stage.le_joint_left j₁ j₂)
  let r₂ := Reidx.grow (Stage.le_joint_right j₁ j₂)
  rw [← eventually_reidx_iff r₁ (fun k => P (m₁ k)),
      ← eventually_reidx_iff r₂ (fun k => P (m₂ k))]
  exact Filter.eventually_congr ((pay_matrix_eq_of_eq hS hM).mono fun k ⟨he, hh⟩ =>
    heq_matrix_pred P he hh)

private lemma pay_matrix_germ_eq {j₁ j₂ : Stage} {α₁ α₂ : Sample → Type} {R U : Type}
    (F : ∀ {γ : Type}, Matrix γ γ R → U)
    {m₁ : ∀ k, Matrix (α₁ k) (α₁ k) R} {m₂ : ∀ k, Matrix (α₂ k) (α₂ k) R}
    (hS : g j₁ α₁ = g j₂ α₂) (hM : pay j₁ m₁ = pay j₂ m₂) :
    germ j₁ (fun k => F (m₁ k)) = germ j₂ (fun k => F (m₂ k)) := by
  let j := j₁.joint j₂
  let r₁ := Reidx.grow (Stage.le_joint_left j₁ j₂)
  let r₂ := Reidx.grow (Stage.le_joint_right j₁ j₂)
  rw [← germ_reidx r₁ (fun k => F (m₁ k)), ← germ_reidx r₂ (fun k => F (m₂ k))]
  exact germ_eq_iff.mpr ((pay_matrix_eq_of_eq hS hM).mono fun k ⟨he, hh⟩ =>
    heq_matrix_val F he hh)

/-- Extract a single joint stage representing `S`, `HIdx S`, and any operator `M`. -/
lemma op_repr1 {S : Obj.{0}} {K G : Type} [Field K] [hS : HIdx S] (M : Op S K G) :
    ∃ (j : Stage) (α : Sample → Type)
      (fv : ∀ k, Fintype (α k)) (dv : ∀ k, DecidableEq (α k))
      (mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G)),
      S.token = g j α ∧
      payload hS.idxFin = pay j fv ∧
      payload hS.idxDec = pay j dv ∧
      payload M = pay j mv := by
  obtain ⟨j0, α0, hS0⟩ := obj_single_tok S
  have hF0 : (FintObj S).token = g j0 (fun k => Fintype (α0 k)) := by
    rw [FintObj, obj₁, Obj.token_ofToken, hS0]; rfl
  have hD0 : (DecEqObj S).token = g j0 (fun k => DecidableEq (α0 k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, hS0]; rfl
  have hM0 : (opObj S K G).token = g j0 (fun k => Matrix (α0 k) (α0 k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hS0]; rfl
  obtain ⟨rf, fv, hfv⟩ := exists_pay ((tok_payload hS.idxFin).trans hF0)
  obtain ⟨rd, dv, hdv⟩ := exists_pay ((tok_payload hS.idxDec).trans (hD0.trans (g_reidx rf _).symm))
  obtain ⟨rm, mv, hmv⟩ := exists_pay ((tok_payload M).trans (hM0.trans (g_reidx (rf.comp rd) _).symm))
  let rtot := (rf.comp rd).comp rm
  exact ⟨rm.stage, fun k => α0 (rtot k),
    fun k => fv (rd (rm k)), fun k => dv (rm k), mv,
    hS0.trans (g_reidx rtot α0).symm,
    hfv.symm.trans (pay_reidx (rd.comp rm) fv).symm,
    hdv.symm.trans (pay_reidx rm dv).symm,
    hmv.symm⟩

/-- Extract a single joint stage representing `S`, `HIdx S`, and two operators `M₁, M₂`. -/
lemma op_repr2 {S : Obj.{0}} {K G : Type} [Field K] [hS : HIdx S] (M₁ M₂ : Op S K G) :
    ∃ (j : Stage) (α : Sample → Type)
      (fv : ∀ k, Fintype (α k)) (dv : ∀ k, DecidableEq (α k))
      (mv₁ mv₂ : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G)),
      S.token = g j α ∧
      payload hS.idxFin = pay j fv ∧
      payload hS.idxDec = pay j dv ∧
      payload M₁ = pay j mv₁ ∧
      payload M₂ = pay j mv₂ := by
  obtain ⟨j1, α1, fv1, dv1, mv1, hS1, hF1, hD1, hM1⟩ := op_repr1 M₁
  have hM2_0 : (opObj S K G).token = g j1 (fun k => Matrix (α1 k) (α1 k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hS1]; rfl
  obtain ⟨r, mv2, hmv2⟩ := exists_pay ((tok_payload M₂).trans hM2_0)
  exact ⟨r.stage, fun k => α1 (r k),
    fun k => fv1 (r k), fun k => dv1 (r k),
    fun k => mv1 (r k), mv2,
    hS1.trans (g_reidx r α1).symm,
    hF1.trans (pay_reidx r fv1).symm,
    hD1.trans (pay_reidx r dv1).symm,
    hM1.trans (pay_reidx r mv1).symm,
    hmv2.symm⟩

/-- Extract a single joint stage representing `S`, `HIdx S`, and three operators `M₁, M₂, M₃`. -/
lemma op_repr3 {S : Obj.{0}} {K G : Type} [Field K] [hS : HIdx S] (M₁ M₂ M₃ : Op S K G) :
    ∃ (j : Stage) (α : Sample → Type)
      (fv : ∀ k, Fintype (α k)) (dv : ∀ k, DecidableEq (α k))
      (mv₁ mv₂ mv₃ : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G)),
      S.token = g j α ∧
      payload hS.idxFin = pay j fv ∧
      payload hS.idxDec = pay j dv ∧
      payload M₁ = pay j mv₁ ∧
      payload M₂ = pay j mv₂ ∧
      payload M₃ = pay j mv₃ := by
  obtain ⟨j1, α1, fv1, dv1, mv1, mv2, hS1, hF1, hD1, hM1, hM2⟩ := op_repr2 M₁ M₂
  have hM3_0 : (opObj S K G).token = g j1 (fun k => Matrix (α1 k) (α1 k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hS1]; rfl
  obtain ⟨r, mv3, hmv3⟩ := exists_pay ((tok_payload M₃).trans hM3_0)
  exact ⟨r.stage, fun k => α1 (r k),
    fun k => fv1 (r k), fun k => dv1 (r k),
    fun k => mv1 (r k), fun k => mv2 (r k), mv3,
    hS1.trans (g_reidx r α1).symm,
    hF1.trans (pay_reidx r fv1).symm,
    hD1.trans (pay_reidx r dv1).symm,
    hM1.trans (pay_reidx r mv1).symm,
    hM2.trans (pay_reidx r mv2).symm,
    hmv3.symm⟩

namespace OpExt

variable {S A : Obj.{0}} {K G : Type} [Field K] [Group G]

lemma zero_pay [HIdx S] {j : Stage} {α : Sample → Type} (hSt : S.token = g j α) :
    payload (0 : Op S K G) = pay j (fun k => (0 : Matrix (α k) (α k) (MonoidAlgebra K G))) := by
  rw [show (0 : Op S K G) = (0 : HMatrix S S (MonoidAlgebra K G)) from rfl]
  change payload (fromPayload (HMatrix S S (MonoidAlgebra K G))
    (GermKit.G.map (fun γ : Type => (⟨Matrix γ γ (MonoidAlgebra K G), 0⟩ : D.{0})) S.token) _) = _
  rw [payload_fromPayload, hSt]; rfl

lemma one_pay [hS : HIdx S] {j : Stage} {α : Sample → Type}
    {dv : ∀ k, DecidableEq (α k)} (hSt : S.token = g j α) (hD : payload hS.idxDec = pay j dv) :
    payload (1 : Op S K G) =
      pay j (fun k => letI := dv k; (1 : Matrix (α k) (α k) (MonoidAlgebra K G))) := by
  rw [show (1 : Op S K G) = (1 : HMatrix S S (MonoidAlgebra K G)) from rfl]
  change payload (fromPayload (HMatrix S S (MonoidAlgebra K G))
    (GermKit.G.map₂ _ S.token (payload hS.idxDec)) _) = _
  rw [payload_fromPayload, hSt, hD]
  simp only [pay, GermKit.G.map₂_g]
  apply geq.mpr; refine Eventually.of_forall fun k => ?_
  simp only [dite_true]

lemma add_pay [hS : HIdx S] {j : Stage} {α : Sample → Type}
    {mv₁ mv₂ : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G)}
    {M₁ M₂ : Op S K G} (hSt : S.token = g j α)
    (h1 : payload M₁ = pay j mv₁) (h2 : payload M₂ = pay j mv₂) :
    payload (M₁ + M₂) = pay j (fun k => mv₁ k + mv₂ k) := by
  have hp : payload (M₁ + M₂) =
      NSA.G.map₃ (fun (γ : Type) (a b : D.{0}) =>
        (⟨Matrix γ γ (MonoidAlgebra K G), dToMat γ (MonoidAlgebra K G) a + dToMat γ (MonoidAlgebra K G) b⟩ : D.{0}))
        S.token (payload M₁) (payload M₂) :=
    payload_fromPayload _ _
  rw [hp, hSt, h1, h2]
  simp only [pay, NSA.G.map₃_g, dToMat_mk]

lemma sub_pay [hS : HIdx S] {j : Stage} {α : Sample → Type}
    {mv₁ mv₂ : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G)}
    {M₁ M₂ : Op S K G} (hSt : S.token = g j α)
    (h1 : payload M₁ = pay j mv₁) (h2 : payload M₂ = pay j mv₂) :
    payload (M₁ - M₂) = pay j (fun k => mv₁ k - mv₂ k) := by
  have hp : payload (M₁ - M₂) =
      NSA.G.map₃ (fun (γ : Type) (a b : D.{0}) =>
        (⟨Matrix γ γ (MonoidAlgebra K G), dToMat γ (MonoidAlgebra K G) a - dToMat γ (MonoidAlgebra K G) b⟩ : D.{0}))
        S.token (payload M₁) (payload M₂) :=
    payload_fromPayload _ _
  rw [hp, hSt, h1, h2]
  simp only [pay, NSA.G.map₃_g, dToMat_mk]

lemma neg_pay [hS : HIdx S] {j : Stage} {α : Sample → Type}
    {mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G)}
    {M : Op S K G} (hSt : S.token = g j α) (h1 : payload M = pay j mv) :
    payload (-M) = pay j (fun k => -mv k) := by
  have hp : payload (-M) =
      GermKit.G.map₂ (fun (γ : Type) (a : D.{0}) =>
        (⟨Matrix γ γ (MonoidAlgebra K G), -dToMat γ (MonoidAlgebra K G) a⟩ : D.{0}))
        S.token (payload M) :=
    payload_fromPayload _ _
  rw [hp, hSt, h1]
  simp only [pay, GermKit.G.map₂_g, dToMat_mk]

lemma mul_pay [hS : HIdx S] {j : Stage} {α : Sample → Type}
    {fv : ∀ k, Fintype (α k)} {dv : ∀ k, DecidableEq (α k)}
    {mv₁ mv₂ : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G)}
    {M₁ M₂ : Op S K G} (hSt : S.token = g j α)
    (hF : payload hS.idxFin = pay j fv) (hD : payload hS.idxDec = pay j dv)
    (h1 : payload M₁ = pay j mv₁) (h2 : payload M₂ = pay j mv₂) :
    payload (M₁ * M₂) = pay j (fun k => letI := fv k; letI := dv k; mv₁ k * mv₂ k) := by
  have hp : payload (M₁ * M₂) =
      GermKit.G.map₂ (fun (p : Σ γ : Type, Fintype γ × DecidableEq γ) (ab : D.{0} × D.{0}) =>
        letI := p.2.1; letI := p.2.2
        (⟨Matrix p.1 p.1 (MonoidAlgebra K G),
          dToMat p.1 (MonoidAlgebra K G) ab.1 * dToMat p.1 (MonoidAlgebra K G) ab.2⟩ : D.{0}))
        (hidxTok S hS) (GermKit.G.map₂ Prod.mk (payload M₁) (payload M₂)) :=
    payload_fromPayload _ _
  rw [hp, hidxTok, hSt, hF, hD, h1, h2]
  simp only [pay, GermKit.G.map₂_g, NSA.G.map₃_g, and_self, dite_true, dToMat_mk]

lemma ofMatrix_pay {j : Stage} {α : Sample → Type}
    {mv : ∀ k, Matrix (α k) (α k) K} {M : HMatrix S S K}
    (hSt : S.token = g j α) (hM : payload M = pay j mv) :
    payload (Op.ofMatrix (G := G) M) = pay j (fun k => (mv k).map (MonoidAlgebra.single (1 : G))) := by
  unfold Op.ofMatrix
  rw [payload_fromPayload]
  let s0 := (obj_single_tok S).choose
  let α0 := (obj_single_tok S).choose_spec.choose
  have hS0 : S.token = g s0 α0 := (obj_single_tok S).choose_spec.choose_spec
  have hIn : (HMatrix S S K).token = g s0 (fun k => Matrix (α0 k) (α0 k) K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, hS0]; rfl
  let pm := exists_pay ((tok_payload M).trans hIn)
  let r := pm.choose
  let m0 := pm.choose_spec.choose
  have hm0 : pay r.stage m0 = payload M := pm.choose_spec.choose_spec
  change pay r.stage (fun k => (m0 k).map (MonoidAlgebra.single (1 : G))) = _
  let r1 := Reidx.grow (Stage.le_joint_left r.stage j)
  let r2 := Reidx.grow (Stage.le_joint_right r.stage j)
  rw [← pay_reidx r1, ← pay_reidx r2]
  have hSeq : g r.stage (fun k => α0 (r k)) = g j α := (g_reidx r α0).trans (hS0.symm.trans hSt)
  exact geq.mpr ((pay_matrix_eq_of_eq hSeq (hm0.trans hM)).mono fun k ⟨he, hh⟩ =>
    heq_matrix_map (MonoidAlgebra.single (1 : G)) he hh)

lemma gate_pay [hS : HIdx S] {j : Stage} {α : Sample → Type}
    {dv : ∀ k, DecidableEq (α k)} (hSt : S.token = g j α) (hD : payload hS.idxDec = pay j dv)
    (g₀ : G) :
    payload (Op.gate (S := S) (K := K) g₀) =
      pay j (fun k => letI := dv k; Matrix.diagonal (fun _ : α k => MonoidAlgebra.single g₀ (1 : K))) := by
  let s0 := (obj_single_tok S).choose
  let α0 := (obj_single_tok S).choose_spec.choose
  have hS0 : S.token = g s0 α0 := (obj_single_tok S).choose_spec.choose_spec
  have hF0 : (FintObj S).token = g s0 (fun k => Fintype (α0 k)) := by
    rw [FintObj, obj₁, Obj.token_ofToken, hS0]; rfl
  have hD0 : (DecEqObj S).token = g s0 (fun k => DecidableEq (α0 k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, hS0]; rfl
  let pf := exists_pay ((tok_payload hS.idxFin).trans hF0)
  let rf := pf.choose
  let pd := exists_pay ((tok_payload hS.idxDec).trans (hD0.trans (g_reidx rf _).symm))
  let rd := pd.choose
  let d0 := pd.choose_spec.choose
  have hd0 : pay rd.stage d0 = payload hS.idxDec := pd.choose_spec.choose_spec
  have heq_gate : payload (Op.gate (S := S) (K := K) g₀) =
      pay rd.stage (fun k => letI := d0 k;
        Matrix.diagonal (fun _ : α0 (rf (rd k)) => MonoidAlgebra.single g₀ (1 : K))) := by
    have h1 : Op.gate (S := S) (K := K) g₀ =
        fromPayload (opObj S K G) (pay rd.stage (fun k => letI := d0 k;
          Matrix.diagonal (fun _ : α0 (rf (rd k)) => MonoidAlgebra.single g₀ (1 : K))))
          ((tok_pay ..).trans (by
            change g (rf.comp rd).stage (fun k => Matrix (α0 ((rf.comp rd) k)) (α0 ((rf.comp rd) k)) (MonoidAlgebra K G)) = _
            rw [g_reidx (rf.comp rd) (fun k => Matrix (α0 k) (α0 k) (MonoidAlgebra K G)),
              opObj, HMatrix, obj₂, Obj.token_ofToken, hS0]; rfl)) := by
      rw [Op.gate]
      change fromPayload _ _ _ = fromPayload _ _ _
      congr 1
      apply geq.mpr
      refine Eventually.of_forall fun k => ?_
      exact heq_diag_const_mk rfl (by
        have h : ∀ {γ : Type} (a b : DecidableEq γ), HEq a b := fun a b => heq_of_eq (Subsingleton.elim a b)
        exact h _ _) rfl
    rw [h1, payload_fromPayload]
  rw [heq_gate]
  let r1 := Reidx.grow (Stage.le_joint_left rd.stage j)
  let r2 := Reidx.grow (Stage.le_joint_right rd.stage j)
  rw [← pay_reidx r1, ← pay_reidx r2]
  have hSeq : g rd.stage (fun k => α0 (rf (rd k))) = g j α :=
    (g_reidx (rf.comp rd) α0).trans (hS0.symm.trans hSt)
  exact geq.mpr (((g_type_eq hSeq).and (pay_heq_of_eq (hd0.trans hD))).mono fun k ⟨he, _, hh⟩ =>
    heq_diag_const_mk he hh rfl)

lemma scalar_pay [hS : HIdx S] {j : Stage} {α : Sample → Type}
    {dv : ∀ k, DecidableEq (α k)} {xv : Sample → K} {x : Hy K}
    (hSt : S.token = g j α) (hD : payload hS.idxDec = pay j dv)
    (hx : germEquiv K x = g j xv) :
    payload (Op.scalar (S := S) (G := G) x) =
      pay j (fun k => letI := dv k;
        Matrix.diagonal (fun _ : α k => MonoidAlgebra.single (1 : G) (xv k))) := by
  unfold Op.scalar
  rw [payload_fromPayload]
  let s0 := (obj_single_tok S).choose
  let α0 := (obj_single_tok S).choose_spec.choose
  have hS0 : S.token = g s0 α0 := (obj_single_tok S).choose_spec.choose_spec
  have hD0 : (DecEqObj S).token = g s0 (fun k => DecidableEq (α0 k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, hS0]; rfl
  let pd := exists_pay ((tok_payload hS.idxDec).trans hD0)
  let rd := pd.choose
  let d0 := pd.choose_spec.choose
  have hd0 : pay rd.stage d0 = payload hS.idxDec := pd.choose_spec.choose_spec
  let px := g_surj K (germEquiv K x)
  let sx := px.choose
  let x0 := px.choose_spec.choose
  have hx0 : g sx x0 = germEquiv K x := px.choose_spec.choose_spec
  let rtot := rd.stage.joint sx
  let ra := Reidx.grow (Stage.le_joint_left rd.stage sx)
  let rb := Reidx.grow (Stage.le_joint_right rd.stage sx)
  change pay rtot (fun k => letI := d0 (ra k);
    Matrix.diagonal (fun _ : α0 (rd (ra k)) => MonoidAlgebra.single (1 : G) (x0 (rb k)))) = _
  let r1 := Reidx.grow (Stage.le_joint_left rtot j)
  let r2 := Reidx.grow (Stage.le_joint_right rtot j)
  rw [← pay_reidx r1, ← pay_reidx r2]
  have hSeq : g rtot (fun k => α0 (rd (ra k))) = g j α :=
    (g_reidx (rd.comp ra) α0).trans (hS0.symm.trans hSt)
  have hDeq : pay rtot (fun k => d0 (ra k)) = pay j dv :=
    (pay_reidx ra d0).trans (hd0.trans hD)
  have hXeq : g rtot (fun k => x0 (rb k)) = g j xv :=
    (g_reidx rb x0).trans (hx0.trans hx)
  exact geq.mpr (((g_type_eq hSeq).and ((pay_heq_of_eq hDeq).and (g_val_eq hXeq))).mono
    fun k ⟨he, ⟨_, hh⟩, hxe⟩ => heq_diag_const_mk he hh (congrArg (MonoidAlgebra.single (1 : G)) hxe))

lemma mask_pay [hS : HIdx S] {j : Stage} {α : Sample → Type}
    {dv : ∀ k, DecidableEq (α k)} {pv : ∀ k, α k → Prop} {p : IPred S}
    (hSt : S.token = g j α) (hD : payload hS.idxDec = pay j dv)
    (hp : payload p = pay j pv) :
    payload (Op.mask (K := K) (G := G) p) =
      pay j (fun k => letI := dv k;
        Matrix.diagonal (fun i : α k => if pv k i then (1 : MonoidAlgebra K G) else 0)) := by
  unfold Op.mask
  rw [payload_fromPayload]
  let s0 := (obj_single_tok S).choose
  let α0 := (obj_single_tok S).choose_spec.choose
  have hS0 : S.token = g s0 α0 := (obj_single_tok S).choose_spec.choose_spec
  have hD0 : (DecEqObj S).token = g s0 (fun k => DecidableEq (α0 k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, hS0]; rfl
  have hP0 : (IPred S).token = g s0 (fun k => α0 k → Prop) := by
    rw [IPred, Arr, obj₂, Obj.token_ofToken, hS0]; rfl
  let pd := exists_pay ((tok_payload hS.idxDec).trans hD0)
  let rd := pd.choose
  let d0 := pd.choose_spec.choose
  have hd0 : pay rd.stage d0 = payload hS.idxDec := pd.choose_spec.choose_spec
  let pp := exists_pay ((tok_payload p).trans (hP0.trans (g_reidx rd _).symm))
  let rp := pp.choose
  let p0 := pp.choose_spec.choose
  have hp0 : pay rp.stage p0 = payload p := pp.choose_spec.choose_spec
  change pay rp.stage (fun k => letI := d0 (rp k);
    Matrix.diagonal (fun i : α0 (rd (rp k)) => if p0 k i then (1 : MonoidAlgebra K G) else 0)) = _
  let r1 := Reidx.grow (Stage.le_joint_left rp.stage j)
  let r2 := Reidx.grow (Stage.le_joint_right rp.stage j)
  rw [← pay_reidx r1, ← pay_reidx r2]
  have hSeq : g rp.stage (fun k => α0 (rd (rp k))) = g j α :=
    (g_reidx (rd.comp rp) α0).trans (hS0.symm.trans hSt)
  have hDeq : pay rp.stage (fun k => d0 (rp k)) = pay j dv :=
    (pay_reidx rp d0).trans (hd0.trans hD)
  exact geq.mpr (((g_type_eq hSeq).and ((pay_heq_of_eq hDeq).and (pay_heq_of_eq (hp0.trans hp)))).mono
    fun k ⟨he, ⟨_, hhd⟩, ⟨_, hhp⟩⟩ =>
      heq_diag_mk he hhd (by
        have he' : α0 (rd (rp (r1 k))) = α (r2 k) := he
        have : ∀ {γ δ : Type} (e : γ = δ) {p₁ : γ → Prop} {p₂ : δ → Prop}, HEq p₁ p₂ →
            HEq (fun i : γ => if p₁ i then (1 : MonoidAlgebra K G) else 0)
                (fun i : δ => if p₂ i then (1 : MonoidAlgebra K G) else 0) := by
          intro γ δ e p₁ p₂ hp'; subst e; cases eq_of_heq hp'; rfl
        exact this he' hhp))

lemma control_pay [hS : HIdx S] {j : Stage} {α : Sample → Type}
    {dv : ∀ k, DecidableEq (α k)} {fv : ∀ k, α k → G} {fn : Arr S (fixed G)}
    (hSt : S.token = g j α) (hD : payload hS.idxDec = pay j dv)
    (hf : payload fn = pay j fv) :
    payload (Op.control (K := K) fn) =
      pay j (fun k => letI := dv k;
        Matrix.diagonal (fun i : α k => MonoidAlgebra.single (fv k i) (1 : K))) := by
  unfold Op.control
  rw [payload_fromPayload]
  let s0 := (obj_single_tok S).choose
  let α0 := (obj_single_tok S).choose_spec.choose
  have hS0 : S.token = g s0 α0 := (obj_single_tok S).choose_spec.choose_spec
  have hD0 : (DecEqObj S).token = g s0 (fun k => DecidableEq (α0 k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, hS0]; rfl
  have hF0 : (Arr S (fixed G)).token = g s0 (fun k => α0 k → G) := by
    rw [Arr, obj₂, Obj.token_ofToken, hS0]; rfl
  let pd := exists_pay ((tok_payload hS.idxDec).trans hD0)
  let rd := pd.choose
  let d0 := pd.choose_spec.choose
  have hd0 : pay rd.stage d0 = payload hS.idxDec := pd.choose_spec.choose_spec
  let pf := exists_pay ((tok_payload fn).trans (hF0.trans (g_reidx rd _).symm))
  let rf := pf.choose
  let f0 := pf.choose_spec.choose
  have hf0 : pay rf.stage f0 = payload fn := pf.choose_spec.choose_spec
  change pay rf.stage (fun k => letI := d0 (rf k);
    Matrix.diagonal (fun i : α0 (rd (rf k)) => MonoidAlgebra.single (f0 k i) (1 : K))) = _
  let r1 := Reidx.grow (Stage.le_joint_left rf.stage j)
  let r2 := Reidx.grow (Stage.le_joint_right rf.stage j)
  rw [← pay_reidx r1, ← pay_reidx r2]
  have hSeq : g rf.stage (fun k => α0 (rd (rf k))) = g j α :=
    (g_reidx (rd.comp rf) α0).trans (hS0.symm.trans hSt)
  have hDeq : pay rf.stage (fun k => d0 (rf k)) = pay j dv :=
    (pay_reidx rf d0).trans (hd0.trans hD)
  exact geq.mpr (((g_type_eq hSeq).and ((pay_heq_of_eq hDeq).and (pay_heq_of_eq (hf0.trans hf)))).mono
    fun k ⟨he, ⟨_, hhd⟩, ⟨_, hhf⟩⟩ =>
      heq_diag_mk he hhd (by
        have he' : α0 (rd (rf (r1 k))) = α (r2 k) := he
        have : ∀ {γ δ : Type} (e : γ = δ) {f₁ : γ → G} {f₂ : δ → G}, HEq f₁ f₂ →
            HEq (fun i : γ => MonoidAlgebra.single (f₁ i) (1 : K))
                (fun i : δ => MonoidAlgebra.single (f₂ i) (1 : K)) := by
          intro γ δ e f₁ f₂ hf'; subst e; cases eq_of_heq hf'; rfl
        exact this he' hhf))

lemma inflate_pay {j : Stage} {α β : Sample → Type}
    {pv : ∀ k, Port (α k) (β k)} {mv : ∀ k, Matrix (β k) (β k) (MonoidAlgebra K G)}
    {x : HP S A} {M : Op A K G}
    (hSt : S.token = g j α) (hAt : A.token = g j β)
    (hx : payload x = pay j pv) (hM : payload M = pay j mv) :
    payload (Op.inflate x M) = pay j (fun k => (pv k).infM (mv k)) := by
  unfold Op.inflate
  rw [payload_fromPayload]
  let pt := obj_pair_tok S A
  let s0 := pt.choose
  let α0 := pt.choose_spec.choose
  let β0 := pt.choose_spec.choose_spec.choose
  have hS0 : S.token = g s0 α0 := pt.choose_spec.choose_spec.choose_spec.1
  have hA0 : A.token = g s0 β0 := pt.choose_spec.choose_spec.choose_spec.2
  have hP0 : (HP S A).token = g s0 (fun k => Port (α0 k) (β0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, hS0, hA0]; rfl
  have hMa0 : (opObj A K G).token = g s0 (fun k => Matrix (β0 k) (β0 k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hA0]; rfl
  let px := exists_pay ((tok_payload x).trans hP0)
  let rx := px.choose
  let p0 := px.choose_spec.choose
  have hp0 : pay rx.stage p0 = payload x := px.choose_spec.choose_spec
  let pm := exists_pay ((tok_payload M).trans (hMa0.trans (g_reidx rx _).symm))
  let rm := pm.choose
  let m0 := pm.choose_spec.choose
  have hm0 : pay rm.stage m0 = payload M := pm.choose_spec.choose_spec
  change pay rm.stage (fun k => (p0 (rm k)).infM (m0 k)) = _
  let r1 := Reidx.grow (Stage.le_joint_left rm.stage j)
  let r2 := Reidx.grow (Stage.le_joint_right rm.stage j)
  rw [← pay_reidx r1, ← pay_reidx r2]
  have hSeq : g rm.stage (fun k => α0 (rx (rm k))) = g j α :=
    (g_reidx (rx.comp rm) α0).trans (hS0.symm.trans hSt)
  have hAeq : g rm.stage (fun k => β0 (rx (rm k))) = g j β :=
    (g_reidx (rx.comp rm) β0).trans (hA0.symm.trans hAt)
  have hPeq : pay rm.stage (fun k => p0 (rm k)) = pay j pv :=
    (pay_reidx rm p0).trans (hp0.trans hx)
  exact geq.mpr (((g_type_eq hSeq).and ((g_type_eq hAeq).and
    ((pay_heq_of_eq hPeq).and (pay_heq_of_eq (hm0.trans hM))))).mono
    fun k ⟨hα, hβ, ⟨_, hhp⟩, ⟨_, hhm⟩⟩ => heq_infM_mk hα hβ hhp hhm)

/-! ## Exact predicate and invariant characterizations -/

lemma integral_iff_pay {j : Stage} {α : Sample → Type}
    {mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G)} {M : Op S K G}
    (hSt : S.token = g j α) (hM : payload M = pay j mv) :
    M.Integral ↔ ∀ᶠ k in base j, ∀ i j' g', IsIntegral ℤ ((mv k i j').coeff g') := by
  dsimp [Op.Integral]
  let s0 := (obj_single_tok S).choose
  let α0 := (obj_single_tok S).choose_spec.choose
  have hS0 : S.token = g s0 α0 := (obj_single_tok S).choose_spec.choose_spec
  have hM0 : (opObj S K G).token = g s0 (fun k => Matrix (α0 k) (α0 k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hS0]; rfl
  let pm := exists_pay ((tok_payload M).trans hM0)
  have hm0 : pay pm.choose.stage pm.choose_spec.choose = payload M := pm.choose_spec.choose_spec
  exact pay_matrix_pred_iff
    (fun A => ∀ i j' g', IsIntegral ℤ ((A i j').coeff g'))
    ((g_reidx pm.choose α0).trans (hS0.symm.trans hSt)) (hm0.trans hM)

lemma integralAt_iff_pay {p : Nat.Primes} (v : FinEmb K p) {j : Stage} {α : Sample → Type}
    {mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G)} {M : Op S K G}
    (hSt : S.token = g j α) (hM : payload M = pay j mv) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    M.IntegralAt v ↔ ∀ᶠ k in base j, ∀ i j' g', ‖v ((mv k i j').coeff g')‖ ≤ 1 := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  dsimp [Op.IntegralAt]
  let s0 := (obj_single_tok S).choose
  let α0 := (obj_single_tok S).choose_spec.choose
  have hS0 : S.token = g s0 α0 := (obj_single_tok S).choose_spec.choose_spec
  have hM0 : (opObj S K G).token = g s0 (fun k => Matrix (α0 k) (α0 k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hS0]; rfl
  let pm := exists_pay ((tok_payload M).trans hM0)
  have hm0 : pay pm.choose.stage pm.choose_spec.choose = payload M := pm.choose_spec.choose_spec
  exact pay_matrix_pred_iff
    (fun A => ∀ i j' g', ‖v ((A i j').coeff g')‖ ≤ 1)
    ((g_reidx pm.choose α0).trans (hS0.symm.trans hSt)) (hm0.trans hM)

lemma supported_iff_pay (t : Set G) {j : Stage} {α : Sample → Type}
    {mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G)} {M : Op S K G}
    (hSt : S.token = g j α) (hM : payload M = pay j mv) :
    M.Supported t ↔ ∀ᶠ k in base j, ∀ i j' g', (mv k i j').coeff g' ≠ 0 → g' ∈ t := by
  dsimp [Op.Supported]
  let s0 := (obj_single_tok S).choose
  let α0 := (obj_single_tok S).choose_spec.choose
  have hS0 : S.token = g s0 α0 := (obj_single_tok S).choose_spec.choose_spec
  have hM0 : (opObj S K G).token = g s0 (fun k => Matrix (α0 k) (α0 k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hS0]; rfl
  let pm := exists_pay ((tok_payload M).trans hM0)
  have hm0 : pay pm.choose.stage pm.choose_spec.choose = payload M := pm.choose_spec.choose_spec
  exact pay_matrix_pred_iff
    (fun A => ∀ i j' g', (A i j').coeff g' ≠ 0 → g' ∈ t)
    ((g_reidx pm.choose α0).trans (hS0.symm.trans hSt)) (hm0.trans hM)

lemma logHouse_eq_pay [NumberField K] {j : Stage} {α : Sample → Type}
    {mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G)} {M : Op S K G}
    (hSt : S.token = g j α) (hM : payload M = pay j mv) :
    M.logHouse = germ j (fun k =>
      sInf {c : ℝ | 0 ≤ c ∧ ∀ i j' g' (v : Arch K), ‖v ((mv k i j').coeff g')‖ ≤ Real.exp c}) := by
  dsimp [Op.logHouse]
  let s0 := (obj_single_tok S).choose
  let α0 := (obj_single_tok S).choose_spec.choose
  have hS0 : S.token = g s0 α0 := (obj_single_tok S).choose_spec.choose_spec
  have hM0 : (opObj S K G).token = g s0 (fun k => Matrix (α0 k) (α0 k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hS0]; rfl
  let pm := exists_pay ((tok_payload M).trans hM0)
  have hm0 : pay pm.choose.stage pm.choose_spec.choose = payload M := pm.choose_spec.choose_spec
  exact pay_matrix_germ_eq
    (fun A => sInf {c : ℝ | 0 ≤ c ∧ ∀ i j' g' (v : Arch K), ‖v ((A i j').coeff g')‖ ≤ Real.exp c})
    ((g_reidx pm.choose α0).trans (hS0.symm.trans hSt)) (hm0.trans hM)

lemma rawRank_eq_pay [hS : HIdx S] {j : Stage} {α : Sample → Type}
    {fv : ∀ k, Fintype (α k)} {mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G)} {M : Op S K G}
    (hSt : S.token = g j α) (hF : payload hS.idxFin = pay j fv) (hM : payload M = pay j mv) :
    M.rawRank = germ j (fun k => letI := fv k; ((mv k).map (fun a => a.coeff 1)).rank) := by
  dsimp [Op.rawRank]
  let s0 := (obj_single_tok S).choose
  let α0 := (obj_single_tok S).choose_spec.choose
  have hS0 : S.token = g s0 α0 := (obj_single_tok S).choose_spec.choose_spec
  have hF0 : (FintObj S).token = g s0 (fun k => Fintype (α0 k)) := by
    rw [FintObj, obj₁, Obj.token_ofToken, hS0]; rfl
  have hM0 : (opObj S K G).token = g s0 (fun k => Matrix (α0 k) (α0 k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hS0]; rfl
  let pf := exists_pay ((tok_payload hS.idxFin).trans hF0)
  let rf := pf.choose
  let f0 := pf.choose_spec.choose
  have hf0 : pay rf.stage f0 = payload hS.idxFin := pf.choose_spec.choose_spec
  let pm := exists_pay ((tok_payload M).trans (hM0.trans (g_reidx rf _).symm))
  let rm := pm.choose
  let m0 := pm.choose_spec.choose
  have hm0 : pay rm.stage m0 = payload M := pm.choose_spec.choose_spec
  let r1 := Reidx.grow (Stage.le_joint_left rm.stage j)
  let r2 := Reidx.grow (Stage.le_joint_right rm.stage j)
  rw [← germ_reidx r1, ← germ_reidx r2]
  have hSeq : g rm.stage (fun k => α0 (rf (rm k))) = g j α :=
    (g_reidx (rf.comp rm) α0).trans (hS0.symm.trans hSt)
  have hFeq : pay rm.stage (fun k => f0 (rm k)) = pay j fv :=
    (pay_reidx rm f0).trans (hf0.trans hF)
  exact germ_eq_iff.mpr (((g_type_eq hSeq).and ((pay_heq_of_eq hFeq).and
    (pay_heq_of_eq (hm0.trans hM)))).mono fun k ⟨he, ⟨_, hhf⟩, ⟨_, hhm⟩⟩ =>
      heq_rank_eq he hhf hhm)

end OpExt

end Conjectures.Bsd.ShaAvJetsComplete
