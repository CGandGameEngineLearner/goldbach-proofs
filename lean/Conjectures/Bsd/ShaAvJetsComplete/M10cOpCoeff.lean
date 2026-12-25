import Conjectures.Bsd.ShaAvJetsComplete.M10bOpRankDiv

/-!
Coefficient-level laws for `Conjectures.Bsd.ShaAvArenaV2.Op.coeff`:
`op_ext`, `coeff_{zero, add, sub, neg, gate, scalar_mul, ofMatrix, mul_via}`,
`hpOrth_iff_pay`, `hp_apply_pay`, and `diag_inflate`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Op/{Basic,PortCoeff,Block,House,Integral}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit hiding G
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.Pas
open Filter Classical

namespace OpAlg

section Coeff

variable {S A : Obj.{0}} {K G : Type} [Field K]

private lemma d_eq_heq {α β : Type} {a : α} {b : β}
    (h : (⟨α, a⟩ : NSA.GermKit.D.{0}) = ⟨β, b⟩) : α = β ∧ HEq a b := by
  cases h; exact ⟨rfl, HEq.rfl⟩

private lemma d_mk_eq {α β : Type} {a : α} {b : β} (e : α = β) (h : HEq a b) :
    (⟨α, a⟩ : NSA.GermKit.D.{0}) = ⟨β, b⟩ := by
  subst e; cases eq_of_heq h; rfl

private lemma same_stage_heq {j : Stage} {α₁ α₂ : Sample → Type}
    {v₁ : ∀ k, α₁ k} {v₂ : ∀ k, α₂ k} (h : pay j v₁ = pay j v₂) :
    ∀ᶠ k in base j, α₁ k = α₂ k ∧ HEq (v₁ k) (v₂ k) :=
  (geq.mp h).mono fun _ hk => d_eq_heq hk

private lemma same_stage_val {j : Stage} {α : Type} {f₁ f₂ : Sample → α}
    (h : GermKit.g j f₁ = GermKit.g j f₂) : ∀ᶠ k in base j, f₁ k = f₂ k :=
  geq.mp h

private lemma same_stage_type {j : Stage} {α₁ α₂ : Sample → Type}
    (h : GermKit.g j α₁ = GermKit.g j α₂) : ∀ᶠ k in base j, α₁ k = α₂ k :=
  geq.mp h

private lemma heq_coeff_eq {α₁ α₂ : Type} (e : α₁ = α₂)
    {m₁ : Matrix α₁ α₁ (MonoidAlgebra K G)} {m₂ : Matrix α₂ α₂ (MonoidAlgebra K G)}
    (hm : HEq m₁ m₂)
    {i₁ j₁ : α₁} {i₁' j₁' : α₂}
    (hi : HEq i₁ i₁') (hj : HEq j₁ j₁') {g₁ g₂ : G} (hg : g₁ = g₂) :
    (m₁ i₁ j₁).coeff g₁ = (m₂ i₁' j₁').coeff g₂ := by
  subst e; cases eq_of_heq hm; cases eq_of_heq hi; cases eq_of_heq hj; subst hg; rfl

private lemma payload_inj {I : Obj.{0}} {x y : I} (h : payload x = payload y) : x = y :=
  I.store.injective (Subtype.ext h)

private lemma germEquiv_germ {α : Type} (j : Stage) (f : Sample → α) :
    germEquiv α (germ j f) = GermKit.g j f :=
  (germEquiv α).apply_symm_apply _

lemma coeff_eq_pay {j : Stage} {α : Sample → Type}
    {M : Op S K G} {i i' : S} {g₀ : Hy G}
    {mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G)}
    {iv jv : ∀ k, α k} {gv : Sample → G}
    (hSt : S.token = GermKit.g j α)
    (hM : payload M = pay j mv)
    (hi : payload i = pay j iv)
    (hj : payload i' = pay j jv)
    (hg : germEquiv G g₀ = GermKit.g j gv) :
    Op.coeff M i i' g₀ = germ j (fun k => (mv k (iv k) (jv k)).coeff (gv k)) := by
  unfold Op.coeff
  dsimp only
  let ps := obj_single_tok S
  let s0 := ps.choose; let α0 := ps.choose_spec.choose
  have hS0 : S.token = GermKit.g s0 α0 := ps.choose_spec.choose_spec
  have hM0 : (opObj S K G).token =
      GermKit.g s0 (fun k => Matrix (α0 k) (α0 k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hS0]; rfl
  let pm := exists_pay ((tok_payload M).trans hM0)
  let rm := pm.choose; let m0 := pm.choose_spec.choose
  let pi := exists_pay ((tok_payload i).trans (hS0.trans (g_reidx rm α0).symm))
  let ri := pi.choose; let i0 := pi.choose_spec.choose
  let pj := exists_pay ((tok_payload i').trans (hS0.trans (g_reidx (rm.comp ri) α0).symm))
  let rj := pj.choose; let j0 := pj.choose_spec.choose
  let pg := g_surj G (germEquiv G g₀)
  let sg := pg.choose; let g1 := pg.choose_spec.choose
  let rtot := (rm.comp (ri.comp rj)).stage.joint sg
  let r1 := Reidx.grow (Stage.le_joint_left (rm.comp (ri.comp rj)).stage sg)
  let r2 := Reidx.grow (Stage.le_joint_right (rm.comp (ri.comp rj)).stage sg)
  let w := rtot.joint j
  let qa := Reidx.grow (Stage.le_joint_left rtot j)
  let qb := Reidx.grow (Stage.le_joint_right rtot j)
  rw [← germ_reidx qa, ← germ_reidx qb]
  have hSe : ∀ᶠ k in base w, α0 (rm (ri (rj (r1 (qa k))))) = α (qb k) :=
    same_stage_type ((g_reidx qa _).trans ((g_reidx r1 _).trans
      ((g_reidx (rm.comp (ri.comp rj)) α0).trans
        (hS0.symm.trans (hSt.trans (g_reidx qb α).symm)))))
  have hMe : ∀ᶠ k in base w, HEq (m0 (ri (rj (r1 (qa k))))) (mv (qb k)) :=
    (same_stage_heq ((pay_reidx qa _).trans ((pay_reidx r1 _).trans ((pay_reidx rj _).trans
      ((pay_reidx ri _).trans (pm.choose_spec.choose_spec.trans
        (hM.trans (pay_reidx qb mv).symm))))))).mono fun _ h => h.2
  have hIe : ∀ᶠ k in base w, HEq (i0 (rj (r1 (qa k)))) (iv (qb k)) :=
    (same_stage_heq ((pay_reidx qa _).trans ((pay_reidx r1 _).trans ((pay_reidx rj _).trans
      (pi.choose_spec.choose_spec.trans (hi.trans (pay_reidx qb iv).symm)))))).mono fun _ h => h.2
  have hJe : ∀ᶠ k in base w, HEq (j0 (r1 (qa k))) (jv (qb k)) :=
    (same_stage_heq ((pay_reidx qa _).trans ((pay_reidx r1 _).trans
      (pj.choose_spec.choose_spec.trans (hj.trans (pay_reidx qb jv).symm))))).mono fun _ h => h.2
  have hGe : ∀ᶠ k in base w, g1 (r2 (qa k)) = gv (qb k) :=
    same_stage_val ((g_reidx qa _).trans ((g_reidx r2 g1).trans
      (pg.choose_spec.choose_spec.trans (hg.trans (g_reidx qb gv).symm))))
  refine germ_eq_iff.mpr ((hSe.and (hMe.and (hIe.and (hJe.and hGe)))).mono
    fun k ⟨eS, eM, eI, eJ, eG⟩ => heq_coeff_eq eS eM eI eJ eG)

/-- Align two operators, two elements, and one group element on a single stage. -/
private lemma align_op2 [HIdx S] [Group G] (M N : Op S K G) (i i' : S) (g₀ : Hy G) :
    ∃ (j : Stage) (α : Sample → Type)
      (fS : ∀ k, Fintype (α k)) (dS : ∀ k, DecidableEq (α k))
      (mv nv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G))
      (iv jv : ∀ k, α k) (gv : Sample → G),
      S.token = GermKit.g j α ∧
      payload (inferInstance : HIdx S).idxFin = pay j fS ∧
      payload (inferInstance : HIdx S).idxDec = pay j dS ∧
      payload M = pay j mv ∧
      payload N = pay j nv ∧
      payload i = pay j iv ∧
      payload i' = pay j jv ∧
      germEquiv G g₀ = GermKit.g j gv := by
  obtain ⟨j0, α0, f0, d0, mv0, nv0, hS0, hf0, hd0, hM0, hN0⟩ := op_repr2 M N
  obtain ⟨ri, iv0, hiv0⟩ := exists_pay ((tok_payload i).trans hS0)
  obtain ⟨rj, jv0, hjv0⟩ := exists_pay ((tok_payload i').trans (hS0.trans (g_reidx ri α0).symm))
  obtain ⟨sg, gv0, hgv0⟩ := g_surj G (germEquiv G g₀)
  let j := rj.stage.joint sg
  let r1 := Reidx.grow (Stage.le_joint_left rj.stage sg)
  let r2 := Reidx.grow (Stage.le_joint_right rj.stage sg)
  let rt := (ri.comp rj).comp r1
  refine ⟨j, fun k => α0 (rt k), fun k => f0 (rt k), fun k => d0 (rt k),
    fun k => mv0 (rt k), fun k => nv0 (rt k),
    fun k => iv0 (rj (r1 k)), fun k => jv0 (r1 k), fun k => gv0 (r2 k),
    hS0.trans (g_reidx rt α0).symm,
    hf0.trans (pay_reidx rt f0).symm,
    hd0.trans (pay_reidx rt d0).symm,
    hM0.trans (pay_reidx rt mv0).symm,
    hN0.trans (pay_reidx rt nv0).symm,
    hiv0.symm.trans ((pay_reidx rj iv0).symm.trans (pay_reidx r1 _).symm),
    hjv0.symm.trans (pay_reidx r1 jv0).symm,
    hgv0.symm.trans (g_reidx r2 gv0).symm⟩

lemma op_ext [HIdx S] [Group G] [Nonempty S] {M N : Op S K G}
    (h : ∀ (i i' : S) (g₀ : Hy G), Op.coeff M i i' g₀ = Op.coeff N i i' g₀) : M = N := by
  obtain ⟨j0, α0, _, _, mv0, nv0, hS0, _, _, hM0, hN0⟩ := op_repr2 M N
  obtain ⟨s0⟩ := ‹Nonempty S›
  obtain ⟨rs, sv0, _⟩ := exists_pay ((tok_payload s0).trans hS0)
  let j := rs.stage
  let α := fun k => α0 (rs k)
  let mv := fun k => mv0 (rs k)
  let nv := fun k => nv0 (rs k)
  have hSt : S.token = GermKit.g j α := hS0.trans (g_reidx rs α0).symm
  have hM : payload M = pay j mv := hM0.trans (pay_reidx rs mv0).symm
  have hN : payload N = pay j nv := hN0.trans (pay_reidx rs nv0).symm
  refine op_eq_of_pay hM hN ?_
  by_contra hnot
  have hbad : ∀ᶠ k in base j, ∃ (i i' : α k) (g₀ : G),
      (mv k i i').coeff g₀ ≠ (nv k i i').coeff g₀ :=
    ((Ultrafilter.eventually_or (f := uf.map (trim j))).mp
      (Eventually.of_forall fun k => by
        by_cases he : mv k = nv k
        · exact .inl he
        · right
          by_contra hall; push Not at hall
          apply he; ext i i' g₀; exact hall i i' g₀)).resolve_left hnot
  let P (k : Sample) := ∃ (i i' : α k) (g₀ : G), (mv k i i').coeff g₀ ≠ (nv k i i').coeff g₀
  let iv : ∀ k, α k := fun k => if hk : P k then hk.choose else sv0 k
  let jv : ∀ k, α k := fun k => if hk : P k then hk.choose_spec.choose else sv0 k
  let gv : Sample → G := fun k => if hk : P k then hk.choose_spec.choose_spec.choose else 1
  let i : S := fromPayload S (pay j iv) ((tok_pay ..).trans hSt.symm)
  let i' : S := fromPayload S (pay j jv) ((tok_pay ..).trans hSt.symm)
  let g₀ : Hy G := germ j gv
  have hcoeff := h i i' g₀
  have hgi : germEquiv G g₀ = GermKit.g j gv := germEquiv_germ j gv
  rw [coeff_eq_pay hSt hM (payload_fromPayload _ _) (payload_fromPayload _ _) hgi,
      coeff_eq_pay hSt hN (payload_fromPayload _ _) (payload_fromPayload _ _) hgi]
      at hcoeff
  obtain ⟨k, hpk, hke⟩ := (hbad.and (germ_eq_iff.mp hcoeff)).exists
  dsimp only [iv, jv, gv] at hke
  rw [dif_pos hpk, dif_pos hpk, dif_pos hpk] at hke
  exact hpk.choose_spec.choose_spec.choose_spec hke

lemma coeff_add [HIdx S] [Group G] (M N : Op S K G) (i i' : S) (g₀ : Hy G) :
    Op.coeff (M + N) i i' g₀ = Op.coeff M i i' g₀ + Op.coeff N i i' g₀ := by
  obtain ⟨j, α, _, _, mv, nv, iv, jv, gv, hSt, _, _, hM, hN, hi, hj, hg⟩ := align_op2 M N i i' g₀
  rw [coeff_eq_pay hSt (OpExt.add_pay hSt hM hN) hi hj hg,
      coeff_eq_pay hSt hM hi hj hg, coeff_eq_pay hSt hN hi hj hg, germ_add]
  exact germ_eq_iff.mpr (Eventually.of_forall fun _ => by simp)

lemma coeff_sub [HIdx S] [Group G] (M N : Op S K G) (i i' : S) (g₀ : Hy G) :
    Op.coeff (M - N) i i' g₀ = Op.coeff M i i' g₀ - Op.coeff N i i' g₀ := by
  obtain ⟨j, α, _, _, mv, nv, iv, jv, gv, hSt, _, _, hM, hN, hi, hj, hg⟩ := align_op2 M N i i' g₀
  rw [coeff_eq_pay hSt (OpExt.sub_pay hSt hM hN) hi hj hg,
      coeff_eq_pay hSt hM hi hj hg, coeff_eq_pay hSt hN hi hj hg, germ_sub]
  exact germ_eq_iff.mpr (Eventually.of_forall fun _ => by simp)

lemma coeff_zero [HIdx S] [Group G] (i i' : S) (g₀ : Hy G) :
    Op.coeff (0 : Op S K G) i i' g₀ = 0 := by
  obtain ⟨j, α, _, _, _, _, iv, jv, gv, hSt, _, _, _, _, hi, hj, hg⟩ :=
    align_op2 (0 : Op S K G) 0 i i' g₀
  rw [coeff_eq_pay hSt (OpExt.zero_pay hSt) hi hj hg]
  exact germ_const j 0

lemma coeff_gate [HIdx S] [Group G] (g₁ : G) (i i' : S) (g₀ : Hy G) :
    Op.coeff (Op.gate g₁ : Op S K G) i i' g₀ =
      if i = i' ∧ g₀ = std g₁ then 1 else 0 := by
  obtain ⟨j, α, _, dS, _, _, iv, jv, gv, hSt, _, hdS, _, _, hi, hj, hg⟩ :=
    align_op2 (0 : Op S K G) 0 i i' g₀
  rw [coeff_eq_pay hSt (OpExt.gate_pay hSt hdS g₁) hi hj hg]
  by_cases hcond : i = i' ∧ g₀ = std g₁
  · rw [if_pos hcond]
    have hie : ∀ᶠ k in base j, iv k = jv k :=
      (same_stage_heq (by rw [← hi, ← hj, hcond.1])).mono fun _ h => eq_of_heq h.2
    have hge : ∀ᶠ k in base j, gv k = g₁ :=
      same_stage_val (by
        rw [← hg, hcond.2, ← germ_const j g₁]
        exact germEquiv_germ j (fun _ => g₁))
    rw [show (1 : Hy K) = germ j (fun _ => (1 : K)) from (germ_const j 1).symm]
    refine germ_eq_iff.mpr ((hie.and hge).mono fun k ⟨he, hgk⟩ => ?_)
    letI := dS k
    simp [Matrix.diagonal_apply, he, hgk, MonoidAlgebra.coeff_single]
  · rw [if_neg hcond, show (0 : Hy K) = germ j (fun _ => (0 : K)) from (germ_const j 0).symm]
    have hnot : ∀ᶠ k in base j, ¬ (iv k = jv k ∧ gv k = g₁) := by
      by_contra hn
      have hy : ∀ᶠ k in base j, iv k = jv k ∧ gv k = g₁ :=
        ((Ultrafilter.eventually_or (f := uf.map (trim j))).mp
          (Eventually.of_forall fun k => Classical.em _)).resolve_right hn
      apply hcond; constructor
      · exact payload_inj (by
          rw [hi, hj]
          exact geq.mpr (hy.mono fun k hk => d_mk_eq rfl (heq_of_eq hk.1)))
      · exact (germEquiv G).injective (by
          rw [hg, ← germ_const j g₁]
          exact (geq.mpr (hy.mono fun k hk => hk.2)).trans (germEquiv_germ j (fun _ => g₁)).symm)
    refine germ_eq_iff.mpr (hnot.mono fun k hk => ?_)
    letI := dS k
    rw [Matrix.diagonal_apply]
    split_ifs with he
    · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with hgk
      · exact (hk ⟨he, hgk.symm⟩).elim
      · rfl
    · simp

lemma coeff_scalar_mul [HIdx S] [Group G] (x : Hy K) (M : Op S K G) (i i' : S) (g₀ : Hy G) :
    Op.coeff (Op.scalar x * M) i i' g₀ = x * Op.coeff M i i' g₀ := by
  obtain ⟨j0, α0, f0, d0, mv0, _, iv0, jv0, gv0, hS0, hf0, hd0, hM0, _, hi0, hj0, hg0⟩ :=
    align_op2 M 0 i i' g₀
  obtain ⟨jx, xv0, hxv0⟩ := g_surj K (germEquiv K x)
  let j := j0.joint jx
  let r0 := Reidx.grow (Stage.le_joint_left j0 jx)
  let rx := Reidx.grow (Stage.le_joint_right j0 jx)
  have hSt : S.token = GermKit.g j (fun k => α0 (r0 k)) := hS0.trans (g_reidx r0 α0).symm
  have hfS : payload (inferInstance : HIdx S).idxFin = pay j (fun k => f0 (r0 k)) :=
    hf0.trans (pay_reidx r0 f0).symm
  have hdS : payload (inferInstance : HIdx S).idxDec = pay j (fun k => d0 (r0 k)) :=
    hd0.trans (pay_reidx r0 d0).symm
  have hM : payload M = pay j (fun k => mv0 (r0 k)) := hM0.trans (pay_reidx r0 mv0).symm
  have hi : payload i = pay j (fun k => iv0 (r0 k)) := hi0.trans (pay_reidx r0 iv0).symm
  have hj : payload i' = pay j (fun k => jv0 (r0 k)) := hj0.trans (pay_reidx r0 jv0).symm
  have hg : germEquiv G g₀ = GermKit.g j (fun k => gv0 (r0 k)) := hg0.trans (g_reidx r0 gv0).symm
  have hx : germEquiv K x = GermKit.g j (fun k => xv0 (rx k)) :=
    hxv0.symm.trans (g_reidx rx xv0).symm
  have hxe : x = germ j (fun k => xv0 (rx k)) :=
    (germEquiv K).injective (hx.trans (germEquiv_germ j (fun k => xv0 (rx k))).symm)
  rw [coeff_eq_pay hSt (OpExt.mul_pay hSt hfS hdS (OpExt.scalar_pay hSt hdS hx) hM) hi hj hg,
      coeff_eq_pay hSt hM hi hj hg, hxe, germ_mul]
  refine germ_eq_iff.mpr (Eventually.of_forall fun k => ?_)
  letI := f0 (r0 k); letI := d0 (r0 k)
  rw [Matrix.diagonal_mul]
  have hsm : ∀ (c : K) (a : MonoidAlgebra K G) (g₁ : G),
      (MonoidAlgebra.single (1 : G) c * a).coeff g₁ = c * a.coeff g₁ := fun c a g₁ => by
    rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp)]
    simp [Finsupp.sum_eq_single g₁]
    exact fun h => Or.inr h
  exact hsm (xv0 (rx k)) (mv0 (r0 k) (iv0 (r0 k)) (jv0 (r0 k))) (gv0 (r0 k))

lemma coeff_ofMatrix_ne_one [HIdx S] [Group G] (M : HMatrix S S K) (i i' : S) {g₀ : Hy G}
    (hg1 : g₀ ≠ 1) : Op.coeff (Op.ofMatrix M) i i' g₀ = 0 := by
  have hp := pure_ofMatrix (G := G) M
  obtain ⟨j0, α0, _, _, mv0, _, iv0, jv0, gv0, hS0, _, _, hM0, _, hi0, hj0, hg0⟩ :=
    align_op2 (Op.ofMatrix (G := G) M) 0 i i' g₀
  have hsup := (OpExt.supported_iff_pay {1} hS0 hM0).mp hp
  have hne : ∀ᶠ k in base j0, gv0 k ≠ 1 := by
    by_contra hnot
    have h1 : ∀ᶠ k in base j0, gv0 k = 1 :=
      ((Ultrafilter.eventually_or (f := uf.map (trim j0))).mp
        (Eventually.of_forall fun k => Classical.em _)).resolve_right hnot
    apply hg1
    exact (germEquiv G).injective (by
      rw [hg0, show (1 : Hy G) = germ j0 (fun _ => (1 : G)) from (germ_const j0 1).symm]
      exact (geq.mpr h1).trans (germEquiv_germ j0 (fun _ => (1 : G))).symm)
  rw [coeff_eq_pay hS0 hM0 hi0 hj0 hg0,
    show (0 : Hy K) = germ j0 (fun _ => (0 : K)) from (germ_const j0 0).symm]
  refine germ_eq_iff.mpr ((hsup.and hne).mono fun k ⟨hs, hgk⟩ => ?_)
  by_contra hnz
  exact hgk (Set.mem_singleton_iff.mp (hs _ _ _ hnz))

private lemma port_orth_congr {A₁ A₂ B₁ B₂ C₁ C₂ : Type}
    (eA : A₁ = A₂) (eB : B₁ = B₂) (eC : C₁ = C₂)
    {x₁ : Port A₁ B₁} {x₂ : Port A₂ B₂} {y₁ : Port A₁ C₁} {y₂ : Port A₂ C₂}
    (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) (h : x₂.Orth y₂) : x₁.Orth y₁ := by
  subst eA; subst eB; subst eC
  cases eq_of_heq hx; cases eq_of_heq hy
  exact h

lemma hpOrth_iff_pay {B : Obj.{0}} {x : HP S A} {y : HP S B}
    {s : Stage} {α β γ : Sample → Type}
    (hS : S.token = GermKit.g s α) (hA : A.token = GermKit.g s β) (hB : B.token = GermKit.g s γ)
    {xv : ∀ k, Port (α k) (β k)} {yv : ∀ k, Port (α k) (γ k)}
    (hx : payload x = pay s xv) (hy : payload y = pay s yv) :
    hpOrth x y ↔ ∀ᶠ k in base s, (xv k).Orth (yv k) := by
  constructor
  · intro ho
    unfold hpOrth at ho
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
    dsimp only at ho
    let w := ry.stage.joint s
    let q0 := Reidx.grow (Stage.le_joint_left ry.stage s)
    let q1 := Reidx.grow (Stage.le_joint_right ry.stage s)
    have hSe : ∀ᶠ k in base w, α (q1 k) = α0 (rx (ry (q0 k))) :=
      same_stage_type ((g_reidx q1 α).trans (hS.symm.trans (hS0.symm.trans
        ((g_reidx rx α0).symm.trans ((g_reidx ry _).symm.trans (g_reidx q0 _).symm)))))
    have hAe : ∀ᶠ k in base w, β (q1 k) = β0 (rx (ry (q0 k))) :=
      same_stage_type ((g_reidx q1 β).trans (hA.symm.trans (hA0.symm.trans
        ((g_reidx rx β0).symm.trans ((g_reidx ry _).symm.trans (g_reidx q0 _).symm)))))
    have hBe : ∀ᶠ k in base w, γ (q1 k) = γ0 (rx (ry (q0 k))) :=
      same_stage_type ((g_reidx q1 γ).trans (hB.symm.trans (hB0.symm.trans
        ((g_reidx rx γ0).symm.trans ((g_reidx ry _).symm.trans (g_reidx q0 _).symm)))))
    have hxe : ∀ᶠ k in base w, HEq (xv (q1 k)) (xv0 (ry (q0 k))) :=
      (same_stage_heq ((pay_reidx q1 xv).trans (hx.symm.trans
        (px.choose_spec.choose_spec.symm.trans ((pay_reidx ry xv0).symm.trans
          (pay_reidx q0 _).symm))))).mono fun _ h => h.2
    have hye : ∀ᶠ k in base w, HEq (yv (q1 k)) (yv0 (q0 k)) :=
      (same_stage_heq ((pay_reidx q1 yv).trans (hy.symm.trans
        (py.choose_spec.choose_spec.symm.trans (pay_reidx q0 yv0).symm)))).mono fun _ h => h.2
    have ho' : ∀ᶠ k in base w, (xv0 (ry (q0 k))).Orth (yv0 (q0 k)) :=
      (eventually_reidx_iff q0 (fun k => (xv0 (ry k)).Orth (yv0 k))).mpr ho
    rw [← eventually_reidx_iff q1 (fun k => (xv k).Orth (yv k))]
    exact (hSe.and (hAe.and (hBe.and (hxe.and (hye.and ho'))))).mono
      fun k ⟨eS, eA, eB, ex, ey, hk⟩ => port_orth_congr eS eA eB ex ey hk
  · exact hpOrth_of_pay hS hA hB hx hy

end Coeff

end OpAlg

end Conjectures.Bsd.ShaAvJetsComplete
