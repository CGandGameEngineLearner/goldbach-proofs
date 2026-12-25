import Conjectures.Bsd.ShaAvJetsComplete.M10cOpCoeff
import Conjectures.Bsd.ShaAvJetsComplete.M09fRowCertRecord

/-!
Port and mask/control-level coefficient laws on `Conjectures.Bsd.ShaAvArenaV2.Op`:
`hpInflate`, `coeff_mul_via`, `inflate_ofMatrix`, `pure_commute_inflate`,
`run` list-product helpers, `inverseL` / `inverseR`, and `snd_separate`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Op/{PortCoeff,Block,Inverse}.lean
  OAI/NumberTheory/ShaFiniteness/Jets/{Wheel,Mount}.lean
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

section PortCoeff

variable {S A B : Obj.{0}} {K G : Type} [Field K] [Group G]

private lemma d_eq_heq' {α β : Type} {a : α} {b : β}
    (h : (⟨α, a⟩ : NSA.GermKit.D.{0}) = ⟨β, b⟩) : α = β ∧ HEq a b := by
  cases h; exact ⟨rfl, HEq.rfl⟩

private lemma same_stage_heq' {j : Stage} {α₁ α₂ : Sample → Type}
    {v₁ : ∀ k, α₁ k} {v₂ : ∀ k, α₂ k} (h : pay j v₁ = pay j v₂) :
    ∀ᶠ k in base j, α₁ k = α₂ k ∧ HEq (v₁ k) (v₂ k) :=
  (geq.mp h).mono fun _ hk => d_eq_heq' hk

private lemma germEquiv_germ' {α : Type} (j : Stage) (f : Sample → α) :
    germEquiv α (germ j f) = GermKit.g j f :=
  (germEquiv α).apply_symm_apply _

private lemma heq_port_map_single {β₁ β₂ : Type} (e : β₁ = β₂)
    {m₁ : Matrix β₁ β₁ K} {m₂ : Matrix β₂ β₂ K} (hm : HEq m₁ m₂) :
    (⟨Matrix β₁ β₁ (MonoidAlgebra K G), m₁.map (MonoidAlgebra.single (1 : G))⟩ : NSA.GermKit.D.{0}) =
    ⟨Matrix β₂ β₂ (MonoidAlgebra K G), m₂.map (MonoidAlgebra.single (1 : G))⟩ := by
  subst e; cases eq_of_heq hm; rfl

def hpInflate (x : HP S A) (M : HMatrix A A K) : HMatrix S S K := by
  classical
  let pt := obj_pair_tok S A
  let s := pt.choose
  let α := pt.choose_spec.choose
  let β := pt.choose_spec.choose_spec.choose
  have hS : S.token = GermKit.g s α := pt.choose_spec.choose_spec.choose_spec.1
  have hA : A.token = GermKit.g s β := pt.choose_spec.choose_spec.choose_spec.2
  have hP : (HP S A).token = GermKit.g s (fun k => Port (α k) (β k)) := by
    rw [HP, obj₂, Obj.token_ofToken, hS, hA]; rfl
  have hMa : (HMatrix A A K).token = GermKit.g s (fun k => Matrix (β k) (β k) K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, hA]; rfl
  have hMs : (HMatrix S S K).token = GermKit.g s (fun k => Matrix (α k) (α k) K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, hS]; rfl
  let px := exists_pay ((tok_payload x).trans hP)
  let rx := px.choose; let xv := px.choose_spec.choose
  let pm := exists_pay ((tok_payload M).trans (hMa.trans (g_reidx rx _).symm))
  let rm := pm.choose; let mv := pm.choose_spec.choose
  let d := pay rm.stage (fun k => (xv (rm k)).infM (mv k))
  have hd : tok d = (HMatrix S S K).token := (tok_pay ..).trans (by
    have e := g_reidx (rx.comp rm) (fun k => Matrix (α k) (α k) K)
    exact e.trans hMs.symm)
  exact fromPayload _ d hd

lemma port_vary_map_single {α β : Type} (p : Port α β) (M : Matrix β β K) :
    p.infM (M.map (MonoidAlgebra.single (1 : G))) =
    (p.infM M).map (MonoidAlgebra.single (1 : G)) := by
  ext s t
  simp only [Port.infM, Port.vary, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

lemma inflate_ofMatrix [HIdx S] (p : HP S A) (M : HMatrix A A K) :
    Op.inflate p (Op.ofMatrix (G := G) M) = Op.ofMatrix (hpInflate p M) := by
  let pt := obj_pair_tok S A
  let s0 := pt.choose; let α0 := pt.choose_spec.choose; let β0 := pt.choose_spec.choose_spec.choose
  have hS0 : S.token = GermKit.g s0 α0 := pt.choose_spec.choose_spec.choose_spec.1
  have hA0 : A.token = GermKit.g s0 β0 := pt.choose_spec.choose_spec.choose_spec.2
  have hP0 : (HP S A).token = GermKit.g s0 (fun k => Port (α0 k) (β0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, hS0, hA0]; rfl
  have hM0 : (HMatrix A A K).token = GermKit.g s0 (fun k => Matrix (β0 k) (β0 k) K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, hA0]; rfl
  obtain ⟨rp, pv, hpv⟩ := exists_pay ((tok_payload p).trans hP0)
  obtain ⟨rm, mv, hmv⟩ := exists_pay ((tok_payload M).trans (hM0.trans (g_reidx rp _).symm))
  have hS : S.token = GermKit.g rm.stage (fun k => α0 (rp (rm k))) :=
    hS0.trans (g_reidx (rp.comp rm) α0).symm
  have hA : A.token = GermKit.g rm.stage (fun k => β0 (rp (rm k))) :=
    hA0.trans (g_reidx (rp.comp rm) β0).symm
  have hP : payload p = pay rm.stage (fun k => pv (rm k)) :=
    hpv.symm.trans (pay_reidx rm pv).symm
  have hM : payload M = pay rm.stage mv := hmv.symm
  have hinf : payload (hpInflate p M) = pay rm.stage (fun k => (pv (rm k)).infM (mv k)) := by
    unfold hpInflate
    dsimp only
    rw [payload_fromPayload]
    let p0 := obj_pair_tok S A
    let s1 := p0.choose; let α1 := p0.choose_spec.choose; let β1 := p0.choose_spec.choose_spec.choose
    have hS1 : S.token = GermKit.g s1 α1 := p0.choose_spec.choose_spec.choose_spec.1
    have hA1 : A.token = GermKit.g s1 β1 := p0.choose_spec.choose_spec.choose_spec.2
    have hP1 : (HP S A).token = GermKit.g s1 (fun k => Port (α1 k) (β1 k)) := by
      rw [HP, obj₂, Obj.token_ofToken, hS1, hA1]; rfl
    have hM1 : (HMatrix A A K).token = GermKit.g s1 (fun k => Matrix (β1 k) (β1 k) K) := by
      rw [HMatrix, obj₂, Obj.token_ofToken, hA1]; rfl
    let px := exists_pay ((tok_payload p).trans hP1)
    let rx := px.choose; let xv := px.choose_spec.choose
    let pm := exists_pay ((tok_payload M).trans (hM1.trans (g_reidx rx _).symm))
    let rr := pm.choose; let mv1 := pm.choose_spec.choose
    let w := rr.stage.joint rm.stage
    let q0 := Reidx.grow (Stage.le_joint_left rr.stage rm.stage)
    let q1 := Reidx.grow (Stage.le_joint_right rr.stage rm.stage)
    rw [← pay_reidx q0, ← pay_reidx q1]
    have eS : ∀ᶠ k in base w, α1 (rx (rr (q0 k))) = α0 (rp (rm (q1 k))) :=
      geq.mp ((g_reidx q0 _).trans ((g_reidx rr _).trans ((g_reidx rx α1).trans
        (hS1.symm.trans (hS.trans (g_reidx q1 _).symm)))))
    have eA : ∀ᶠ k in base w, β1 (rx (rr (q0 k))) = β0 (rp (rm (q1 k))) :=
      geq.mp ((g_reidx q0 _).trans ((g_reidx rr _).trans ((g_reidx rx β1).trans
        (hA1.symm.trans (hA.trans (g_reidx q1 _).symm)))))
    have ex : ∀ᶠ k in base w, HEq (xv (rr (q0 k))) (pv (rm (q1 k))) :=
      (same_stage_heq' ((pay_reidx q0 _).trans ((pay_reidx rr _).trans
        (px.choose_spec.choose_spec.trans (hP.trans (pay_reidx q1 _).symm))))).mono fun _ h => h.2
    have em : ∀ᶠ k in base w, HEq (mv1 (q0 k)) (mv (q1 k)) :=
      (same_stage_heq' ((pay_reidx q0 _).trans
        (pm.choose_spec.choose_spec.trans (hM.trans (pay_reidx q1 _).symm)))).mono fun _ h => h.2
    have hinf_heq : ∀ {S₁ S₂ A₁ A₂ : Type} (es : S₁ = S₂) (ea : A₁ = A₂)
        {p₁ : Port S₁ A₁} {p₂ : Port S₂ A₂} {m₁ : Matrix A₁ A₁ K} {m₂ : Matrix A₂ A₂ K},
        HEq p₁ p₂ → HEq m₁ m₂ →
        (⟨Matrix S₁ S₁ K, p₁.infM m₁⟩ : NSA.GermKit.D.{0}) = ⟨Matrix S₂ S₂ K, p₂.infM m₂⟩ := by
      intro S₁ S₂ A₁ A₂ es ea p₁ p₂ m₁ m₂ hp hm
      subst es; subst ea; cases eq_of_heq hp; cases eq_of_heq hm; rfl
    refine geq.mpr ((eS.and (eA.and (ex.and em))).mono fun k ⟨es, ea, hx', hm'⟩ =>
      hinf_heq es ea hx' hm')
  refine op_eq_of_pay (OpExt.inflate_pay hS hA hP (OpExt.ofMatrix_pay hA hM))
    (OpExt.ofMatrix_pay hS hinf) ?_
  exact Eventually.of_forall fun k => port_vary_map_single (pv (rm k)) (mv k)

lemma coeff_mul_via [HIdx S] {M N : Op S K G} {i i' : S} {g₀ : Hy G}
    (h : Op.coeff (M * N) i i' g₀ ≠ 0) :
    ∃ (z : S) (a b : Hy G),
      Op.coeff M i z a ≠ 0 ∧ Op.coeff N z i' b ≠ 0 ∧ a * b = g₀ := by
  obtain ⟨j0, α0, f0, d0, mv0, nv0, hS0, hf0, hd0, hM0, hN0⟩ := op_repr2 M N
  obtain ⟨ri, iv0, hiv0⟩ := exists_pay ((tok_payload i).trans hS0)
  obtain ⟨rj, jv0, hjv0⟩ := exists_pay ((tok_payload i').trans (hS0.trans (g_reidx ri α0).symm))
  obtain ⟨sg, gv0, hgv0⟩ := g_surj G (germEquiv G g₀)
  let j := rj.stage.joint sg
  let r1 := Reidx.grow (Stage.le_joint_left rj.stage sg)
  let r2 := Reidx.grow (Stage.le_joint_right rj.stage sg)
  let rt := (ri.comp rj).comp r1
  let α : Sample → Type := fun k => α0 (ri (rj (r1 k)))
  let fS : ∀ k, Fintype (α k) := fun k => f0 (ri (rj (r1 k)))
  let dS : ∀ k, DecidableEq (α k) := fun k => d0 (ri (rj (r1 k)))
  let mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G) := fun k => mv0 (ri (rj (r1 k)))
  let nv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G) := fun k => nv0 (ri (rj (r1 k)))
  let iv : ∀ k, α k := fun k => iv0 (rj (r1 k))
  let jv : ∀ k, α k := fun k => jv0 (r1 k)
  let gv := fun k => gv0 (r2 k)
  have hSt : S.token = GermKit.g j α := hS0.trans (g_reidx rt α0).symm
  have hfS : payload (inferInstance : HIdx S).idxFin = pay j fS := hf0.trans (pay_reidx rt f0).symm
  have hdS : payload (inferInstance : HIdx S).idxDec = pay j dS := hd0.trans (pay_reidx rt d0).symm
  have hM : payload M = pay j mv := hM0.trans (pay_reidx rt mv0).symm
  have hN : payload N = pay j nv := hN0.trans (pay_reidx rt nv0).symm
  have hi : payload i = pay j iv := hiv0.symm.trans ((pay_reidx rj iv0).symm.trans (pay_reidx r1 _).symm)
  have hj : payload i' = pay j jv := hjv0.symm.trans (pay_reidx r1 jv0).symm
  have hg : germEquiv G g₀ = GermKit.g j gv := hgv0.symm.trans (g_reidx r2 gv0).symm
  rw [coeff_eq_pay hSt (OpExt.mul_pay hSt hfS hdS hM hN) hi hj hg] at h
  have hex : ∀ᶠ k in base j, ∃ (z : α k) (a b : G),
      (mv k (iv k) z).coeff a ≠ 0 ∧ (nv k z (jv k)).coeff b ≠ 0 ∧ a * b = gv k := by
    by_contra hnot
    apply h
    have h0 : ∀ᶠ k in base j,
        (letI := fS k; letI := dS k; ((mv k * nv k) (iv k) (jv k)).coeff (gv k)) = 0 := by
      refine (((Ultrafilter.eventually_or (f := uf.map (trim j))).mp
        (Eventually.of_forall fun k => Classical.em _)).resolve_left hnot).mono fun k hk => ?_
      letI := fS k; letI := dS k
      rw [Matrix.mul_apply]
      have hcsum : ∀ (t : Finset (α k)) (f : α k → MonoidAlgebra K G),
          (∑ z ∈ t, f z).coeff (gv k) = ∑ z ∈ t, (f z).coeff (gv k) := fun t f => by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha, ih, MonoidAlgebra.coeff_add]
      rw [hcsum]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hab
      · by_contra hne
        exact hk ⟨z, a, b, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, hab⟩
      · rfl
    rw [show (0 : Hy K) = germ j (fun _ => (0 : K)) from (germ_const j 0).symm]
    exact germ_eq_iff.mpr h0
  let P (k : Sample) := ∃ (z : α k) (a b : G),
    (mv k (iv k) z).coeff a ≠ 0 ∧ (nv k z (jv k)).coeff b ≠ 0 ∧ a * b = gv k
  let zv : ∀ k, α k := fun k => if hk : P k then hk.choose else iv k
  let av : Sample → G := fun k => if hk : P k then hk.choose_spec.choose else 1
  let bv : Sample → G := fun k => if hk : P k then hk.choose_spec.choose_spec.choose else 1
  let z : S := fromPayload S (pay j zv) ((tok_pay ..).trans hSt.symm)
  let a : Hy G := germ j av
  let b : Hy G := germ j bv
  refine ⟨z, a, b, ?_, ?_, ?_⟩
  · rw [coeff_eq_pay hSt hM hi (payload_fromPayload _ _) (germEquiv_germ' j av)]
    intro h0
    rw [show (0 : Hy K) = germ j (fun _ => (0 : K)) from (germ_const j 0).symm] at h0
    obtain ⟨k, hpk, he⟩ := (hex.and (germ_eq_iff.mp h0)).exists
    have he1 : (mv k (iv k) (zv k)).coeff (av k) = 0 := he
    have hz1 : zv k = hpk.choose := dif_pos hpk
    have ha1 : av k = hpk.choose_spec.choose := dif_pos hpk
    rw [hz1, ha1] at he1
    exact hpk.choose_spec.choose_spec.choose_spec.1 he1
  · rw [coeff_eq_pay hSt hN (payload_fromPayload _ _) hj (germEquiv_germ' j bv)]
    intro h0
    rw [show (0 : Hy K) = germ j (fun _ => (0 : K)) from (germ_const j 0).symm] at h0
    obtain ⟨k, hpk, he⟩ := (hex.and (germ_eq_iff.mp h0)).exists
    have he2 : (nv k (zv k) (jv k)).coeff (bv k) = 0 := he
    have hz2 : zv k = hpk.choose := dif_pos hpk
    have hb2 : bv k = hpk.choose_spec.choose_spec.choose := dif_pos hpk
    rw [hz2, hb2] at he2
    exact hpk.choose_spec.choose_spec.choose_spec.2.1 he2
  · rw [germ_mul]
    exact (germEquiv G).injective (by
      rw [hg, germEquiv_germ']
      refine geq.mpr (hex.mono fun k hpk => ?_)
      have ha1 : av k = hpk.choose_spec.choose := dif_pos hpk
      have hb2 : bv k = hpk.choose_spec.choose_spec.choose := dif_pos hpk
      dsimp only
      rw [ha1, hb2]
      exact hpk.choose_spec.choose_spec.choose_spec.2.2)

private lemma port_orth_commute {α β γ R : Type} [CommSemiring R] [Fintype α] [DecidableEq α]
    (p : Port α β) (q : Port α γ) (ho : p.Orth q)
    (X : Matrix β β R) (Y : Matrix γ γ R) :
    Commute (p.infM X) (q.infM Y) := by
  change p.infM X * q.infM Y = q.infM Y * p.infM X
  ext s t
  simp only [Matrix.mul_apply, Port.infM, Port.vary, Matrix.of_apply]
  have lhs_eq : ∑ u : α, (if p.Fiber s u then X (p.get s) (p.get u) else 0) *
      (if q.Fiber u t then Y (q.get u) (q.get t) else 0) =
      X (p.get s) (p.get t) * Y (q.get s) (q.get t) *
        (if q.put (p.put s (p.get t)) (q.get t) = t then 1 else 0) := by
    let u0 := p.put s (p.get t)
    rw [Finset.sum_eq_single u0]
    · have hp0 : p.Fiber s u0 := by simp [Port.Fiber, u0, p.get_put]
      have hg1 : p.get u0 = p.get t := p.get_put s _
      have hg2 : q.get u0 = q.get s := ho.free s _
      rw [if_pos hp0, hg1, hg2]
      by_cases hq : q.Fiber u0 t
      · rw [if_pos hq]
        have hq' : q.put (p.put s (p.get t)) (q.get t) = t := hq
        rw [if_pos hq', mul_one]
      · rw [if_neg hq]
        have hq' : q.put (p.put s (p.get t)) (q.get t) ≠ t := hq
        rw [if_neg hq', mul_zero, mul_zero]
    · intro u _ hne
      by_cases hq : q.Fiber u t
      · have hnp : ¬ p.Fiber s u := by
          intro hp
          apply hne
          have h1 : p.get u = p.get t := by
            change q.put u (q.get t) = t at hq
            rw [← hq, ho.other]
          change p.put s (p.get u) = u at hp
          rw [h1] at hp; exact hp.symm
        rw [if_neg hnp, zero_mul]
      · rw [if_neg hq, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have rhs_eq : ∑ u : α, (if q.Fiber s u then Y (q.get s) (q.get u) else 0) *
      (if p.Fiber u t then X (p.get u) (p.get t) else 0) =
      X (p.get s) (p.get t) * Y (q.get s) (q.get t) *
        (if p.put (q.put s (q.get t)) (p.get t) = t then 1 else 0) := by
    let u0 := q.put s (q.get t)
    rw [Finset.sum_eq_single u0]
    · have hq0 : q.Fiber s u0 := by simp [Port.Fiber, u0, q.get_put]
      have hg1 : q.get u0 = q.get t := q.get_put s _
      have hg2 : p.get u0 = p.get s := ho.other s _
      rw [if_pos hq0, hg1, hg2]
      by_cases hp : p.Fiber u0 t
      · rw [if_pos hp]
        have hp' : p.put (q.put s (q.get t)) (p.get t) = t := hp
        rw [if_pos hp', mul_one, mul_comm]
      · rw [if_neg hp]
        have hp' : p.put (q.put s (q.get t)) (p.get t) ≠ t := hp
        rw [if_neg hp', mul_zero, mul_zero]
    · intro u _ hne
      by_cases hp : p.Fiber u t
      · have hnq : ¬ q.Fiber s u := by
          intro hq
          apply hne
          have h1 : q.get u = q.get t := by
            change p.put u (p.get t) = t at hp
            rw [← hp, ho.free]
          change q.put s (q.get u) = u at hq
          rw [h1] at hq; exact hq.symm
        rw [if_neg hnq, zero_mul]
      · rw [if_neg hp, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [lhs_eq, rhs_eq, ho.put s (p.get t) (q.get t)]

lemma pure_commute_inflate [HIdx S] [HIdx A] [HIdx B]
    {p : HP S A} {q : HP S B} (ho : hpOrth p q)
    {X : Op A K G} (hX : X.Pure) (Y : Op B K G) :
    Commute (Op.inflate p X) (Op.inflate q Y) := by
  let s0 := (support S.token).joint ((support A.token).joint (support B.token))
  obtain ⟨α0, hS0⟩ := support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)
  obtain ⟨β0, hA0⟩ := support_le (d := A.token) (j := s0)
    ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
  obtain ⟨γ0, hB0⟩ := support_le (d := B.token) (j := s0)
    ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))
  have hF0 : (FintObj S).token = GermKit.g s0 (fun k => Fintype (α0 k)) := by
    rw [FintObj, obj₁, Obj.token_ofToken, ← hS0]; rfl
  have hD0 : (DecEqObj S).token = GermKit.g s0 (fun k => DecidableEq (α0 k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, ← hS0]; rfl
  have hPp0 : (HP S A).token = GermKit.g s0 (fun k => Port (α0 k) (β0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hS0, ← hA0]; rfl
  have hPq0 : (HP S B).token = GermKit.g s0 (fun k => Port (α0 k) (γ0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hS0, ← hB0]; rfl
  have hX0 : (opObj A K G).token =
      GermKit.g s0 (fun k => Matrix (β0 k) (β0 k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, ← hA0]; rfl
  have hY0 : (opObj B K G).token =
      GermKit.g s0 (fun k => Matrix (γ0 k) (γ0 k) (MonoidAlgebra K G)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, ← hB0]; rfl
  obtain ⟨rf, fv, hfv⟩ := exists_pay ((tok_payload (inferInstance : HIdx S).idxFin).trans hF0)
  obtain ⟨rd, dv, hdv⟩ :=
    exists_pay ((tok_payload (inferInstance : HIdx S).idxDec).trans (hD0.trans (g_reidx rf _).symm))
  obtain ⟨rp, pv, hpv⟩ :=
    exists_pay ((tok_payload p).trans (hPp0.trans (g_reidx (rf.comp rd) _).symm))
  obtain ⟨rq, qv, hqv⟩ :=
    exists_pay ((tok_payload q).trans (hPq0.trans (g_reidx ((rf.comp rd).comp rp) _).symm))
  obtain ⟨rx, xv, hxv⟩ :=
    exists_pay ((tok_payload X).trans (hX0.trans (g_reidx (((rf.comp rd).comp rp).comp rq) _).symm))
  obtain ⟨ry, yv, hyv⟩ :=
    exists_pay ((tok_payload Y).trans
      (hY0.trans (g_reidx ((((rf.comp rd).comp rp).comp rq).comp rx) _).symm))
  let j := ry.stage
  let rt := ((((rf.comp rd).comp rp).comp rq).comp rx).comp ry
  let α := fun k => α0 (rf (rd (rp (rq (rx (ry k))))))
  let β := fun k => β0 (rf (rd (rp (rq (rx (ry k))))))
  let γ := fun k => γ0 (rf (rd (rp (rq (rx (ry k))))))
  let fS : ∀ k, Fintype (α k) := fun k => fv (rd (rp (rq (rx (ry k)))))
  let dS : ∀ k, DecidableEq (α k) := fun k => dv (rp (rq (rx (ry k))))
  let pv' := fun k => pv (rq (rx (ry k)))
  let qv' := fun k => qv (rx (ry k))
  let xv' := fun k => xv (ry k)
  have hSt : S.token = GermKit.g j α := hS0.symm.trans (g_reidx rt α0).symm
  have hAt : A.token = GermKit.g j β := hA0.symm.trans (g_reidx rt β0).symm
  have hBt : B.token = GermKit.g j γ := hB0.symm.trans (g_reidx rt γ0).symm
  have hfS : payload (inferInstance : HIdx S).idxFin = pay j fS :=
    hfv.symm.trans (pay_reidx ((((rd.comp rp).comp rq).comp rx).comp ry) fv).symm
  have hdS : payload (inferInstance : HIdx S).idxDec = pay j dS :=
    hdv.symm.trans (pay_reidx (((rp.comp rq).comp rx).comp ry) dv).symm
  have hP : payload p = pay j pv' :=
    hpv.symm.trans (pay_reidx ((rq.comp rx).comp ry) pv).symm
  have hQ : payload q = pay j qv' :=
    hqv.symm.trans (pay_reidx (rx.comp ry) qv).symm
  have hXp : payload X = pay j xv' := hxv.symm.trans (pay_reidx ry xv).symm
  let yv' : ∀ k, Matrix (γ k) (γ k) (MonoidAlgebra K G) := yv
  have hYp : payload Y = pay j yv' := hyv.symm
  have hxp : ∀ᶠ k in base j, ∀ i i' (g₀ : G), g₀ ≠ 1 → (xv' k i i').coeff g₀ = 0 :=
    ((OpExt.supported_iff_pay {1} hAt hXp).mp hX).mono fun k hk i i' g₀ hg => by
      by_contra hnz; exact hg (Set.mem_singleton_iff.mp (hk i i' g₀ hnz))
  have horth := (hpOrth_iff_pay hSt hAt hBt hP hQ).mp ho
  change Op.inflate p X * Op.inflate q Y = Op.inflate q Y * Op.inflate p X
  refine op_eq_of_pay
    (OpExt.mul_pay hSt hfS hdS (OpExt.inflate_pay hSt hAt hP hXp) (OpExt.inflate_pay hSt hBt hQ hYp))
    (OpExt.mul_pay hSt hfS hdS (OpExt.inflate_pay hSt hBt hQ hYp) (OpExt.inflate_pay hSt hAt hP hXp))
    ?_
  refine (hxp.and horth).mono fun k ⟨hxk, hok⟩ => ?_
  letI := fS k; letI := dS k
  let p_k : Port (α k) (β k) := pv' k
  let q_k : Port (α k) (γ k) := qv' k
  let X_k : Matrix (β k) (β k) K := (xv' k).map (fun a => a.coeff 1)
  have hXeq : xv' k = X_k.map (MonoidAlgebra.single (1 : G)) := by
    ext i i' : 2
    refine Finsupp.ext fun g₀ => ?_
    change (xv' k i i').coeff g₀ = (MonoidAlgebra.single (1 : G) (X_k i i')).coeff g₀
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hg : g₀ = 1
    · subst hg; simp [X_k]
    · simp [Ne.symm hg, hxk i i' g₀ hg]
  ext s t : 2
  refine Finsupp.ext fun g₀ => ?_
  change ((p_k.infM (xv' k) * q_k.infM (yv' k)) s t).coeff g₀ =
    ((q_k.infM (yv' k) * p_k.infM (xv' k)) s t).coeff g₀
  rw [hXeq, port_vary_map_single]
  have hcsum : ∀ (u : Finset (α k)) (f : α k → MonoidAlgebra K G),
      (∑ z ∈ u, f z).coeff g₀ = ∑ z ∈ u, (f z).coeff g₀ := fun u f => by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih, MonoidAlgebra.coeff_add]
  have hsmL : ∀ (c : K) (a : MonoidAlgebra K G),
      (MonoidAlgebra.single (1 : G) c * a).coeff g₀ = c * a.coeff g₀ := fun c a => by
    rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    simp [Finsupp.sum_eq_single g₀]; exact fun h => Or.inr h
  have hsmR : ∀ (a : MonoidAlgebra K G) (c : K),
      (a * MonoidAlgebra.single (1 : G) c).coeff g₀ = a.coeff g₀ * c := fun a c => by
    rw [MonoidAlgebra.coeff_mul]
    simp [MonoidAlgebra.coeff_single, Finsupp.sum_single_index, Finsupp.sum_eq_single g₀]
    exact fun h => Or.inl h
  simp only [Matrix.mul_apply, hcsum, Matrix.map_apply]
  have hmapL : ∀ z, (MonoidAlgebra.single (1 : G) (p_k.infM X_k s z) * q_k.infM (yv' k) z t).coeff g₀ =
      p_k.infM X_k s z * (q_k.infM (yv' k) z t).coeff g₀ := fun z => hsmL _ _
  have hmapR : ∀ z, (q_k.infM (yv' k) s z * MonoidAlgebra.single (1 : G) (p_k.infM X_k z t)).coeff g₀ =
      (q_k.infM (yv' k) s z).coeff g₀ * p_k.infM X_k z t := fun z => hsmR _ _
  simp_rw [hmapL, hmapR]
  have hqmap : (q_k.infM (yv' k)).map (fun a => a.coeff g₀) =
      q_k.infM ((yv' k).map (fun a => a.coeff g₀)) := by
    ext u v; simp only [Matrix.map_apply, Port.infM, Port.vary, Matrix.of_apply]
    split_ifs <;> simp
  have hc := congrFun (congrFun (port_orth_commute p_k q_k hok X_k ((yv' k).map (fun a => a.coeff g₀))) s) t
  simpa only [Matrix.mul_apply, ← hqmap, Matrix.map_apply] using hc

end PortCoeff

/-! ## Generic `run` product and `inverseL` / `inverseR` helpers -/

def run {ι R : Type*} [Monoid R] (L : List ι) (f : ι → R) : R :=
  (L.map f).prod

lemma run_nil {ι R : Type*} [Monoid R] (f : ι → R) : run ([] : List ι) f = 1 := rfl

lemma run_cons {ι R : Type*} [Monoid R] (i : ι) (L : List ι) (f : ι → R) :
    run (i :: L) f = f i * run L f := by
  simp [run]

lemma run_append {ι R : Type*} [Monoid R] (A B : List ι) (f : ι → R) :
    run (A ++ B) f = run A f * run B f := by
  simp [run, List.map_append, List.prod_append]

lemma run_congr {ι R : Type*} [Monoid R] {L : List ι} {f g : ι → R}
    (h : ∀ i ∈ L, f i = g i) : run L f = run L g := by
  simp [run, List.map_congr_left h]

lemma run_closed {ι R : Type*} [Monoid R] {p : R → Prop} {L : List ι} {f : ι → R}
    (h1 : p 1) (hm : ∀ {a b}, p a → p b → p (a * b)) (hf : ∀ i, p (f i)) :
    p (run L f) := by
  induction L with
  | nil => exact h1
  | cons i L ih => rw [run_cons]; exact hm (hf i) ih

lemma run_commute {ι R : Type*} [Monoid R] {L : List ι} {f : ι → R} {x : R}
    (h : ∀ i ∈ L, Commute x (f i)) : Commute x (run L f) := by
  induction L with
  | nil => simp [run]
  | cons i L ih =>
    rw [run_cons]
    exact (h i (by simp)).mul_right (ih fun j hj => h j (by simp [hj]))

lemma run_mul {ι R : Type*} [Monoid R] {L : List ι} (nd : L.Nodup) {f g : ι → R}
    (hc : ∀ i j, i ≠ j → Commute (f i) (g j)) :
    run L (fun i => f i * g i) = run L f * run L g := by
  induction L with
  | nil => simp [run]
  | cons i L ih =>
    rw [List.nodup_cons] at nd
    rw [run_cons, run_cons, run_cons, ih nd.2]
    have hcomm : Commute (g i) (run L f) :=
      run_commute fun j hj => (hc j i (fun h => nd.1 (h ▸ hj))).symm
    calc f i * g i * (run L f * run L g)
        = f i * (g i * run L f) * run L g := by simp [mul_assoc]
      _ = f i * (run L f * g i) * run L g := by rw [hcomm.eq]
      _ = f i * run L f * (g i * run L g) := by simp [mul_assoc]

lemma inverseL {R : Type*} [Ring R] {a b : R} (h : Commute a b) :
    Commute (Ring.inverse a) b := by
  by_cases hu : IsUnit a
  · obtain ⟨u, rfl⟩ := hu
    have h' : Commute (u⁻¹ : Rˣ).val b := by
      have e : (u : R) * b = b * (u : R) := h.eq
      calc (u⁻¹ : Rˣ).val * b
          = (u⁻¹ : Rˣ).val * (b * ((u : R) * (u⁻¹ : Rˣ).val)) := by simp
        _ = (u⁻¹ : Rˣ).val * ((b * (u : R)) * (u⁻¹ : Rˣ).val) := by rw [mul_assoc]
        _ = (u⁻¹ : Rˣ).val * (((u : R) * b) * (u⁻¹ : Rˣ).val) := by rw [← e]
        _ = ((u⁻¹ : Rˣ).val * (u : R)) * (b * (u⁻¹ : Rˣ).val) := by simp [mul_assoc]
        _ = b * (u⁻¹ : Rˣ).val := by simp
    simpa [Ring.inverse_unit] using h'
  · rw [Ring.inverse_non_unit a hu]; exact Commute.zero_left b

lemma inverseR {R : Type*} [Ring R] {a b : R} (h : Commute a b) :
    Commute a (Ring.inverse b) := (inverseL h.symm).symm

lemma snd_separate {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Ring R] (X : Matrix κ κ R) :
    (Port.snd : Port (ι × κ) κ).infM X =
      Matrix.of (fun (a b : ι × κ) => if a.1 = b.1 then X a.2 b.2 else 0) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp [Port.infM, Port.vary, Port.snd, Port.Fiber]

end OpAlg

end Conjectures.Bsd.ShaAvJetsComplete
