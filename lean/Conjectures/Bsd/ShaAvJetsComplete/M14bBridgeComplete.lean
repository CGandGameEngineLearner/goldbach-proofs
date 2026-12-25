import Conjectures.Bsd.ShaAvJetsComplete.M14aDragFinish
import Conjectures.Bsd.ShaAvJetsComplete.M07ClearCalibrate
import Conjectures.Bsd.ShaAvJetsComplete.M08Packing

/-!
The p-adic re-expansion bridge (`PairBridge`), the ramified-place bridge
(`RamBridge`), and the final `Raw.Theory.kit` assembly (`Complete`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/SF/Jets/{PairBridge,RamBridge,Complete}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit hiding G
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.Pas Conjectures.Bsd.ShaAvArenaV2.Jets
open Filter Classical

namespace JetsW3

section BridgeComplete

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}

local instance (D : ActDataV u) : NumberField D.K := D.nf
local instance (D : ActDataV u) : IsGalois ℚ D.K := D.gal
local instance (D : ActDataV u) : HIdx D.S := D.idx
local instance (D : ActDataV u) : Nonempty D.S := D.ne
local instance (D : ActDataV u) : Fits D.S D.n := D.fits
local instance (D : ActDataV u) (s : ℝ) (i : pIndex u) : HIdx (StationV u D.n s i) :=
  hidxStation u D.n s i
local instance (D : ActDataV u) (s : ℝ) : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
local instance (D : ActDataV u) (s : ℝ) (i : pIndex u) : HIdx (WheelIdx D s i) :=
  hidxBoth u D.n s i
local instance (D : ActDataV u) (s : ℝ) : HIdx (PoolV u D.n s) := hidxPool u D.n s
local instance (D : ActDataV u) (s : ℝ) : HIdx (ProdObj (PoolV u D.n s) (ProbeV u D.n s)) :=
  hidxProd (hidxPool u D.n s) (hidxProbe u D.n s)

private def hidxHFin' (n : Hy ℕ) : HIdx (HFin n) := by
  let sn := g_surj ℕ (germEquiv ℕ n)
  let s0 := sn.choose; let nv := sn.choose_spec.choose
  have hn : GermKit.g s0 nv = germEquiv ℕ n := sn.choose_spec.choose_spec
  have hT : (HFin n).token = GermKit.g s0 (fun k => Fin (nv k)) := by
    rw [HFin, Obj.token_ofToken, ← hn]; rfl
  have hF : (FintObj (HFin n)).token = GermKit.g s0 (fun k => Fintype (Fin (nv k))) := by
    rw [FintObj, obj₁, Obj.token_ofToken, hT]; exact G.map_g ..
  have hD : (DecEqObj (HFin n)).token = GermKit.g s0 (fun k => DecidableEq (Fin (nv k))) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, hT]; exact G.map_g ..
  exact ⟨fromPayload _ (pay s0 (fun k => inferInstanceAs (Fintype (Fin (nv k))))) ((tok_pay ..).trans hF.symm),
    fromPayload _ (pay s0 (fun k => inferInstanceAs (DecidableEq (Fin (nv k))))) ((tok_pay ..).trans hD.symm)⟩

private lemma hidx_pay_of_tok'' {A : Obj.{0}} [HIdx A] {st : Stage} {α : Sample → Type}
    (hAt : A.token = GermKit.g st α) :
    ∃ (r : Reidx st) (fA : ∀ k, Fintype (α (r k))) (dA : ∀ k, DecidableEq (α (r k))),
      payload (inferInstance : HIdx A).idxFin = pay r.stage fA ∧
      payload (inferInstance : HIdx A).idxDec = pay r.stage dA := by
  have hF : (FintObj A).token = GermKit.g st (fun k => Fintype (α k)) := by
    rw [FintObj, obj₁, Obj.token_ofToken, hAt]; exact G.map_g ..
  have hD : (DecEqObj A).token = GermKit.g st (fun k => DecidableEq (α k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, hAt]; exact G.map_g ..
  obtain ⟨rf, f0, hf0⟩ := exists_pay ((tok_payload (inferInstance : HIdx A).idxFin).trans hF)
  obtain ⟨rd, d0, hd0⟩ := exists_pay ((tok_payload (inferInstance : HIdx A).idxDec).trans
    (hD.trans (g_reidx rf _).symm))
  exact ⟨rf.comp rd, fun k => f0 (rd k), d0,
    hf0.symm.trans (pay_reidx rd f0).symm, hd0.symm⟩

private lemma hpInflate_pay_at {S A : Obj.{0}} {K : Type} [Field K]
    (p : HP S A) (M : HMatrix A A K)
    {s : Stage} {α β : Sample → Type}
    (hS : S.token = GermKit.g s α) (hA : A.token = GermKit.g s β)
    {pv : ∀ k, Port (α k) (β k)} {mv : ∀ k, Matrix (β k) (β k) K}
    (hp : payload p = pay s pv) (hm : payload M = pay s mv) :
    payload (OpAlg.hpInflate p M) = pay s (fun k => (pv k).infM (mv k)) := by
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
  let rm := pm.choose; let mv1 := pm.choose_spec.choose
  let hinf : payload (OpAlg.hpInflate p M) = pay rm.stage (fun k => (xv (rm k)).infM (mv1 k)) :=
    payload_fromPayload' _ _
  let w := rm.stage.joint s
  let q1 : Reidx rm.stage := Reidx.grow (k := w) (Stage.le_joint_left ..)
  let q2 : Reidx s := Reidx.grow (k := w) (Stage.le_joint_right ..)
  have hS_l : S.token = GermKit.g w (fun k => α1 (rx (rm (q1 k)))) :=
    hS1.trans (g_reidx (rx.comp (rm.comp q1)) α1).symm
  have hA_l : A.token = GermKit.g w (fun k => β1 (rx (rm (q1 k)))) :=
    hA1.trans (g_reidx (rx.comp (rm.comp q1)) β1).symm
  have hα : ∀ᶠ k in base w, α1 (rx (rm (q1 k))) = α (q2 k) :=
    geq.mp (hS_l.symm.trans (hS.trans (g_reidx q2 α).symm))
  have hβ : ∀ᶠ k in base w, β1 (rx (rm (q1 k))) = β (q2 k) :=
    geq.mp (hA_l.symm.trans (hA.trans (g_reidx q2 β).symm))
  have hpx_w : payload p = pay w (fun k => xv (rm (q1 k))) :=
    px.choose_spec.choose_spec.symm.trans (pay_reidx (rm.comp q1) xv).symm
  have hpm_w : payload M = pay w (fun k => mv1 (q1 k)) :=
    pm.choose_spec.choose_spec.symm.trans (pay_reidx q1 mv1).symm
  have hp_eq : ∀ᶠ k in base w,
      (⟨Port (α1 (rx (rm (q1 k)))) (β1 (rx (rm (q1 k)))), xv (rm (q1 k))⟩ : NSA.GermKit.D.{0}) =
      ⟨Port (α (q2 k)) (β (q2 k)), pv (q2 k)⟩ :=
    geq.mp (hpx_w.symm.trans (hp.trans (pay_reidx q2 pv).symm))
  have hm_eq : ∀ᶠ k in base w,
      (⟨Matrix (β1 (rx (rm (q1 k)))) (β1 (rx (rm (q1 k)))) K, mv1 (q1 k)⟩ : NSA.GermKit.D.{0}) =
      ⟨Matrix (β (q2 k)) (β (q2 k)) K, mv (q2 k)⟩ :=
    geq.mp (hpm_w.symm.trans (hm.trans (pay_reidx q2 mv).symm))
  rw [hinf, ← pay_reidx q1, ← pay_reidx q2]
  refine geq.mpr (((hα.and hβ).and (hp_eq.and hm_eq)).mono fun k ⟨⟨eα, eβ⟩, hp', hm'⟩ => ?_)
  dsimp only
  have aux : ∀ (a1 a2 b1 b2 : Type) (ea : a1 = a2) (eb : b1 = b2)
      (p1 : Port a1 b1) (p2 : Port a2 b2) (m1 : Matrix b1 b1 K) (m2 : Matrix b2 b2 K),
      (⟨Port a1 b1, p1⟩ : NSA.GermKit.D.{0}) = ⟨Port a2 b2, p2⟩ →
      (⟨Matrix b1 b1 K, m1⟩ : NSA.GermKit.D.{0}) = ⟨Matrix b2 b2 K, m2⟩ →
      (⟨Matrix a1 a1 K, p1.infM m1⟩ : NSA.GermKit.D.{0}) = ⟨Matrix a2 a2 K, p2.infM m2⟩ := by
    intro _ _ _ _ ea eb _ _ _ _ hep hem
    subst ea; subst eb
    cases eq_of_heq (by simpa using hep)
    cases eq_of_heq (by simpa using hem)
    rfl
  exact aux _ _ _ _ eα eβ _ _ _ _ hp' hm'

private lemma hmat_zero_pay'' {R : Type} [Semiring R] {A : Obj.{0}}
    {j : Stage} {α : Sample → Type} (hSt : A.token = GermKit.g j α) :
    payload (0 : HMatrix A A R) = pay j (fun k => (0 : Matrix (α k) (α k) R)) := by
  have hp : payload (0 : HMatrix A A R) =
      GermKit.G.map (fun (γ : Type) => (⟨Matrix γ γ R, (0 : Matrix γ γ R)⟩ : NSA.GermKit.D.{0}))
        A.token := payload_fromPayload _ _
  rw [hp, hSt]; simp only [pay, GermKit.G.map_g]

private lemma hmat_add_pay'' {R : Type} [Semiring R] {A : Obj.{0}}
    {j : Stage} {α : Sample → Type} {M N : HMatrix A A R}
    {mv nv : ∀ k, Matrix (α k) (α k) R}
    (hSt : A.token = GermKit.g j α)
    (hM : payload M = pay j mv) (hN : payload N = pay j nv) :
    payload (M + N) = pay j (fun k => mv k + nv k) := by
  have hp : payload (M + N) =
      NSA.G.map₃ (fun (γ : Type) (a b : NSA.GermKit.D.{0}) =>
        (⟨Matrix γ γ R, dToMat γ R a + dToMat γ R b⟩ : NSA.GermKit.D.{0}))
        A.token (payload M) (payload N) := payload_fromPayload _ _
  rw [hp, hSt, hM, hN]; simp only [pay, NSA.G.map₃_g, dToMat_mk]

private lemma hmat_sub_pay'' {R : Type} [Ring R] {A : Obj.{0}}
    {j : Stage} {α : Sample → Type} {M N : HMatrix A A R}
    {mv nv : ∀ k, Matrix (α k) (α k) R}
    (hSt : A.token = GermKit.g j α)
    (hM : payload M = pay j mv) (hN : payload N = pay j nv) :
    payload (M - N) = pay j (fun k => mv k - nv k) := by
  have hp : payload (M - N) =
      NSA.G.map₃ (fun (γ : Type) (a b : NSA.GermKit.D.{0}) =>
        (⟨Matrix γ γ R, dToMat γ R a - dToMat γ R b⟩ : NSA.GermKit.D.{0}))
        A.token (payload M) (payload N) := payload_fromPayload _ _
  rw [hp, hSt, hM, hN]; simp only [pay, NSA.G.map₃_g, dToMat_mk]

private lemma hmat_mul_pay'' {R : Type} [Semiring R] {A : Obj.{0}} [hA : HIdx A]
    {j : Stage} {α : Sample → Type} {fv : ∀ k, Fintype (α k)} {dv : ∀ k, DecidableEq (α k)}
    {M N : HMatrix A A R} {mv nv : ∀ k, Matrix (α k) (α k) R}
    (hSt : A.token = GermKit.g j α)
    (hF : payload hA.idxFin = pay j fv) (hD : payload hA.idxDec = pay j dv)
    (hM : payload M = pay j mv) (hN : payload N = pay j nv) :
    payload (M * N) = pay j (fun k => letI := fv k; letI := dv k; mv k * nv k) := by
  change payload (fromPayload _ _ _) = _
  rw [payload_fromPayload]; dsimp only [hidxTok]
  rw [hSt, hF, hD, hM, hN]
  simp only [pay, GermKit.G.map₂_g, NSA.G.map₃_g, and_self, dite_true, dToMat_mk]

private lemma hmat_sum_pay'' {ι : Type} {R : Type} [Ring R] {A : Obj.{0}} [HIdx A]
    {j : Stage} {α : Sample → Type} (hSt : A.token = GermKit.g j α)
    (s : Finset ι) (f : ι → HMatrix A A R) (fv : ι → ∀ k, Matrix (α k) (α k) R)
    (hf : ∀ i ∈ s, payload (f i) = pay j (fv i)) :
    payload (∑ i ∈ s, f i) = pay j (fun k => ∑ i ∈ s, fv i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hmat_zero_pay'' (R := R) hSt
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hmat_add_pay'' hSt (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact h1.trans (geq.mpr (Eventually.of_forall fun k => by
      dsimp only; rw [Finset.sum_insert ha]))

/-! ## `PairBridge`: the p-adic re-expansion bridge -/

private lemma low_mem (W : WorkshopV D s) (x : D.S) :
    Truth (lowRows W.probe (band D.n s) x) ↔ band D.n s ≤ hvalOfPort W.probe x := by
  let s0 := (support D.S.token).joint ((support (germEquiv ℕ (pK u D.n s))).joint (support (germEquiv ℕ (band D.n s))))
  let pα := support_le (d := D.S.token) (j := s0) (Stage.le_joint_left ..)
  let pk := support_le (d := germEquiv ℕ (pK u D.n s)) (j := s0)
    ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
  let ph := support_le (d := germEquiv ℕ (band D.n s)) (j := s0)
    ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))
  let α := pα.choose; have hα := pα.choose_spec
  let kv := pk.choose; have hkv := pk.choose_spec
  let hv := ph.choose; have hhv := ph.choose_spec
  have hP : (HP D.S (HFin (pK u D.n s))).token = GermKit.g s0 (fun r => Port (α r) (Fin (kv r))) := by
    rw [HP, obj₂, Obj.token_ofToken, HFin, Obj.token_ofToken, ← hα, ← hkv]; rfl
  let pp := exists_pay ((tok_payload W.probe).trans hP)
  let rp := pp.choose; let pv := pp.choose_spec.choose
  have hpv : pay rp.stage pv = payload W.probe := pp.choose_spec.choose_spec
  obtain ⟨rx, xv, hxv⟩ := exists_pay ((tok_payload x).trans (hα.symm.trans (g_reidx rp α).symm))
  let rw_r := rp.comp rx
  let w := rw_r.stage
  have hK : pK u D.n s = germ w (fun r => kv (rw_r r)) :=
    (germEquiv ℕ).injective (by simpa [germ] using hkv.symm.trans (g_reidx rw_r kv).symm)
  have hB : band D.n s = germ w (fun r => hv (rw_r r)) :=
    (germEquiv ℕ).injective (by simpa [germ] using hhv.symm.trans (g_reidx rw_r hv).symm)
  have hK_tok : (HFin (pK u D.n s)).token = GermKit.g w (fun r => Fin (kv (rw_r r))) := by
    rw [HFin, Obj.token_ofToken, show germEquiv ℕ (pK u D.n s) = GermKit.g w (fun r => kv (rw_r r)) by
      rw [hK]; exact (germEquiv ℕ).apply_symm_apply _]; rfl
  have hval := OpAlg.hp_apply_pay (hα.symm.trans (g_reidx rw_r α).symm)
    hK_tok (hpv.symm.trans (pay_reidx rx pv).symm) hxv.symm
  have hhv_x : hvalOfPort W.probe x = germ w (fun r => ((pv (rx r)).get (xv r)).val) :=
    hval_pay hK hval
  have hpred_pay : payload (lowRows W.probe (band D.n s)) =
      pay rp.stage (fun r a => hv (rp r) ≤ ((pv r).get a).val) :=
    payload_fromPayload' _ _
  have hlow_ev : payload (lowRows W.probe (band D.n s) x) =
      pay w (fun r => hv (rw_r r) ≤ ((pv (rx r)).get (xv r)).val) := by
    have hα_w : D.S.token = GermKit.g w (fun r => α (rw_r r)) := hα.symm.trans (g_reidx rw_r α).symm
    have hp_w := hpred_pay.trans (pay_reidx rx _).symm
    exact OpAlg.ieval_pay hα_w (fixed_tok_g' Prop w) hp_w hxv.symm
  have hge : germEquiv Prop (lowRows W.probe (band D.n s) x) =
      GermKit.g w (fun r => hv (rw_r r) ≤ ((pv (rx r)).get (xv r)).val) :=
    (payCEquiv Prop).injective (Subtype.ext hlow_ev)
  have hres : Truth (ieval (lowRows W.probe (band D.n s)) x) ↔
      ∀ᶠ k in base w, hv (rw_r k) ≤ ((pv (rx k)).get (xv k)).val := by
    unfold Truth
    rw [hge]
    exact (Subtype.ext_iff.symm.trans geq).trans
      (Filter.eventually_congr (Eventually.of_forall fun _ => eq_iff_iff.trans (Iff.of_eq (iff_true _))))
  have hrhs : band D.n s ≤ hvalOfPort W.probe x ↔
      ∀ᶠ k in base w, hv (rw_r k) ≤ ((pv (rx k)).get (xv k)).val := by
    rw [hhv_x, hB, germ_le_iff]
  exact hres.trans hrhs.symm

private abbrev bottom (W : WorkshopV D s) : D.script.R :=
  Op.mask (lowRows W.probe (band D.n s))

private lemma bottom_absorb (W : WorkshopV D s) {X : D.script.R} (h : TriV W X) :
    bottom W * X * bottom W = bottom W * X := by
  apply OpAlg.op_ext
  intro x y g
  rw [bottom, OpAlg.coeff_mul_mask, OpAlg.coeff_mask_mul]
  simp only [low_mem]
  by_cases hy : band D.n s ≤ hvalOfPort W.probe y
  · rw [if_pos hy]
  · rw [if_neg hy]
    by_cases hx : band D.n s ≤ hvalOfPort W.probe x
    · rw [if_pos hx]
      by_contra hne
      exact hy (hx.trans (h x y g (Ne.symm hne)))
    · rw [if_neg hx]

private structure Aligned (W : WorkshopV D s) (v : FinEmb D.K D.arena.p)
    (Y Z : D.script.R) : Prop where
  left : JetsExt.Robust v Y
  right : JetsExt.Robust v Z
  tri : TriV W Z
  error : Op.DivAt D.n v (10 * s * u.P) (bottom W * (WorkshopV_shift W * Y - Z * WorkshopV_shift W))

private lemma aligned_fixed (W : WorkshopV D s) (v : FinEmb D.K D.arena.p) {X : D.script.R}
    (h : JetsExt.Robust v X) (t : TriV W X) (c : Commute (WorkshopV_shift W) X) :
    Aligned W v X X := by
  have h0 : Op.DivAt D.n v (10 * s * u.P) (0 : D.script.R) := OpAlg.divAt_zero D.n (10 * s * u.P)
  exact ⟨h, h, t, by rw [c.eq, sub_self, mul_zero]; exact h0⟩

private lemma expand {R : Type} [Ring R] (b V Y Y' Z Z' : R) (h : b * Z * b = b * Z) :
    b * (V * (Y * Y') - Z * Z' * V) =
      b * (V * Y - Z * V) * Y' + b * Z * (b * (V * Y' - Z' * V)) := by
  rw [← mul_assoc (b * Z), h]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private lemma Aligned_mul {W : WorkshopV D s} {v : FinEmb D.K D.arena.p} {Y Z Y' Z' : D.script.R}
    (h : Aligned W v Y Z) (k : Aligned W v Y' Z') :
    Aligned W v (Y * Y') (Z * Z') := by
  refine ⟨JetsExt.robust_mul h.left k.left, JetsExt.robust_mul h.right k.right,
    TriV_mul W h.tri k.tri, ?_⟩
  rw [expand (bottom W) (WorkshopV_shift W) Y Y' Z Z' (bottom_absorb W h.tri)]
  exact OpAlg.divAt_add D.n (10 * s * u.P)
    (OpAlg.divAt_mul_right D.n (10 * s * u.P) h.error k.left.2.1.2)
    (OpAlg.divAt_mul_left D.n (10 * s * u.P) k.error
      (OpAlg.local_mul ⟨OpAlg.finiteSupport_of_pure (OpAlg.pure_mask _), OpAlg.integralAt_mask _ _⟩
        h.right.2.1).2)

private lemma aligned_raw (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (S : SwitchV D.arena M) (i : pIndex u) (v : FinEmb D.K D.arena.p)
    (σ : D.script.Br) (t : pIndex u → pΓ u) (ht : S.Hit v σ t) :
    ∃ a b, Aligned W (D.script.emb v σ)
      (WorkshopV_raw W F i (S.z i σ) a) (WorkshopV_raw W F i (FactoryExt.tor F i (t i)) b) := by
  letI : HIdx (WheelIdx D s i) := hidxBoth u D.n s i
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
  have hp := FactoryExt.site_z F S i σ
  have hq := FactoryExt.site_t F i (t i)
  obtain ⟨a, b, ha, hb, h⟩ := Raw.TableExt.pair_path (F.table i) S i rfl ht
  refine ⟨a, b,
    WorkshopV_raw_robust W F hp ha,
    WorkshopV_raw_robust W F hq hb,
    WorkshopV_raw_tri W F i b hq, ?_⟩
  obtain ⟨st0, jv0, kv0, hj0, hk0, hlate⟩ := WorkshopV_late_jk W i h (Eventually.of_forall fun _ : ℕ => trivial)
  obtain ⟨rj, _, hgood⟩ := reindex_of_eventually (p := fun r => _) hlate
  let st := rj.stage
  let jv := fun r => jv0 (rj r)
  let kv := fun r => kv0 (rj r)
  have hj : pJ u D.n s i = germ st jv := hj0.trans (germ_reidx rj jv0).symm
  have hk : pK u D.n s = germ st kv := hk0.trans (germ_reidx rj kv0).symm
  have hAt := wheel_tok_g u D.n s i hj hk
  have hsh := WorkshopV_shiftMat_pay D s hk
  have hA1 := WorkshopV_rawMat_pay (s := s) F i (S.z i σ) a hj hk
  have hA2 := WorkshopV_rawMat_pay (s := s) F i (FactoryExt.tor F i (t i)) b hj hk
  let Vv := fun r =>
    Matrix.of (fun (p q : Raw.LeafV u (pLvl u i) (jv r) (kv r)) =>
      if p.1 = q.1 then translate (D.arena.p.val : D.K) (kv r) p.2 q.2 else 0)
  let Mv := fun r =>
    Vv r * (F.table i).forward (S.z i σ) a (jv r) (kv r) -
    (F.table i).forward (FactoryExt.tor F i (t i)) b (jv r) (kv r) * Vv r
  have hM_tok : (HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K).token =
      GermKit.g st (fun r => Matrix (Raw.LeafV u (pLvl u i) (jv r) (kv r))
        (Raw.LeafV u (pLvl u i) (jv r) (kv r)) D.K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, hAt]; rfl
  let Mdiff : LeafOp D s i := fromPayload _ (pay st Mv) ((tok_pay ..).trans hM_tok.symm)
  have hdiff_eq : WorkshopV_shift W * WorkshopV_raw W F i (S.z i σ) a -
      WorkshopV_raw W F i (FactoryExt.tor F i (t i)) b * WorkshopV_shift W =
      JetsExt.mount (W.both i) Mdiff := by
    rw [WorkshopV_shift, WorkshopV_probe_both W i, WorkshopV_raw, WorkshopV_raw,
      JetsExt.mount_apply, JetsExt.mount_apply, JetsExt.mount_apply,
      ← OpAlg.inflate_mul, ← OpAlg.inflate_mul, ← OpAlg.inflate_sub,
      ← OpAlg.ofMatrix_mul, ← OpAlg.ofMatrix_mul, ← OpAlg.ofMatrix_sub]
    refine congrArg (fun X => Op.inflate (W.both i) (Op.ofMatrix (G := Gate) X)) ?_
    obtain ⟨ru, fA, dA, hfA, hdA⟩ := hidx_pay_of_tok'' hAt
    have hAt' := hAt.trans (g_reidx ru _).symm
    have hV_pay : payload (OpAlg.hpInflate (hpSnd (A := StationV u D.n s i) (B := ProbeV u D.n s))
        (WorkshopV_shiftMat D s)) = pay ru.stage (fun r => Vv (ru r)) := by
      have hst_i := j_tok_g u D.n s i (hj.trans (germ_reidx ru jv).symm)
      have hpr_i := k_tok_g u D.n s (hk.trans (germ_reidx ru kv).symm)
      have hp_snd := hpSnd_pay_at hst_i hpr_i
      have hsh_ru := hsh.trans (pay_reidx ru _).symm
      refine (hpInflate_pay_at hpSnd (WorkshopV_shiftMat D s) hAt' hpr_i hp_snd hsh_ru).trans ?_
      refine geq.mpr (Eventually.of_forall fun r => ?_)
      exact congrArg (fun m => (⟨_, m⟩ : NSA.GermKit.D.{0}))
        (OpAlg.snd_separate (translate (D.arena.p.val : D.K) (kv (ru r))))
    have hA1_ru := hA1.trans (pay_reidx ru _).symm
    have hA2_ru := hA2.trans (pay_reidx ru _).symm
    have hm1 := hmat_mul_pay'' hAt' hfA hdA hV_pay hA1_ru
    have hm2 := hmat_mul_pay'' hAt' hfA hdA hA2_ru hV_pay
    have hs1 := hmat_sub_pay'' hAt' hm1 hm2
    exact (HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K).store.injective
      (Subtype.ext (by
        change payload _ = payload _
        rw [hs1, payload_fromPayload' (pay st Mv) _, ← pay_reidx ru Mv]
        refine geq.mpr (Eventually.of_forall fun r => ?_)
        have hconv : ∀ {α K : Type} [Ring K] (f1 f2 : Fintype α) (d1 d2 : DecidableEq α)
            (A B C : Matrix α α K),
            (letI := f1; letI := d1; A * B - C * A) = (letI := f2; letI := d2; A * B - C * A) := by
          intro _ _ _ f1 f2 d1 d2 _ _ _; cases Subsingleton.elim f1 f2; cases Subsingleton.elim d1 d2; rfl
        exact congrArg (fun m => (⟨_, m⟩ : NSA.GermKit.D.{0}))
          (hconv (fA r)
            (instFintypeProd (CoordV u (pLvl u i) (jv (ru r))) (Fin (kv (ru r))))
            (dA r) (fun a b => instDecidableEqProd a b)
            (Vv (ru r)) ((F.table i).forward (S.z i σ) a (jv (ru r)) (kv (ru r)))
            ((F.table i).forward (FactoryExt.tor F i (t i)) b (jv (ru r)) (kv (ru r))))))
  rw [hdiff_eq]
  have hMdiff_pay : payload Mdiff = pay st Mv := payload_fromPayload' _ _
  have hM_op := OpExt.ofMatrix_pay (K := D.K) (G := Gate) hAt hMdiff_pay
  obtain ⟨sb, tv, htv, hmask_pay⟩ : ∃ (sb : Stage) (tv : Sample → ℕ),
      band D.n s = germ sb tv ∧
      ∃ (α : Sample → Type) (fS : ∀ k, Fintype (α k)) (dS : ∀ k, DecidableEq (α k))
        (mv_bot : ∀ k, Matrix (α k) (α k) (MonoidAlgebra D.K Gate)),
        D.S.token = GermKit.g sb α ∧
        payload (inferInstance : HIdx D.S).idxDec = pay sb dS ∧
        payload (bottom W * JetsExt.mount (W.both i) Mdiff) = pay sb mv_bot ∧
        ∀ᶠ r in base sb, ∀ x y g,
          letI : Fact D.arena.p.val.Prime := ⟨D.arena.p.property⟩
          ‖D.script.emb v σ ((mv_bot r x y).coeff g)‖ ≤ ((D.arena.p.val : ℝ)⁻¹) ^ tv r := by
    let sb0 := (support D.S.token).joint ((support (germEquiv ℕ (pK u D.n s))).joint
      (support (germEquiv ℕ (band D.n s))))
    let pα := support_le (d := D.S.token) (j := sb0) (Stage.le_joint_left ..)
    let pkv := support_le (d := germEquiv ℕ (pK u D.n s)) (j := sb0)
      ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
    let phv := support_le (d := germEquiv ℕ (band D.n s)) (j := sb0)
      ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))
    let α0 := pα.choose; have hα0 := pα.choose_spec
    let kv0 := pkv.choose; have hkv0 := pkv.choose_spec
    let hv0 := phv.choose; have hhv0 := phv.choose_spec
    have hP_tok : (HP D.S (HFin (pK u D.n s))).token = GermKit.g sb0 (fun r => Port (α0 r) (Fin (kv0 r))) := by
      rw [HP, obj₂, Obj.token_ofToken, HFin, Obj.token_ofToken, ← hα0, ← hkv0]; rfl
    let pp := exists_pay ((tok_payload W.probe).trans hP_tok)
    let rp := pp.choose; let pv := pp.choose_spec.choose
    have hpv := pp.choose_spec.choose_spec
    let ww := rp.stage.joint st
    let qp : Reidx rp.stage := Reidx.grow (k := ww) (Stage.le_joint_left ..)
    let qt : Reidx st := Reidx.grow (k := ww) (Stage.le_joint_right ..)
    have hS_w : D.S.token = GermKit.g ww (fun r => α0 (rp (qp r))) :=
      hα0.symm.trans (g_reidx (rp.comp qp) α0).symm
    obtain ⟨ri, fS, dS, hfS, hdS⟩ := hidx_pay_of_tok'' hS_w
    let sf := ri.stage
    let qpw := qp.comp ri
    let qtw := qt.comp ri
    have hS_sf := hS_w.trans (g_reidx ri _).symm
    have hAt_sf := hAt.trans (g_reidx qtw _).symm
    have hP_both_tok : (HP D.S (WheelIdx D s i)).token =
        GermKit.g sf (fun r => Port (α0 (rp (qpw r))) (Raw.LeafV u (pLvl u i) (jv (qtw r)) (kv (qtw r)))) := by
      rw [HP, obj₂, Obj.token_ofToken, hS_sf, hAt_sf]; rfl
    obtain ⟨rb, bv, hbv⟩ := exists_pay ((tok_payload (W.both i)).trans hP_both_tok)
    let s1 := rb.stage
    let qb := qpw.comp rb
    let qt1 := qtw.comp rb
    have hS_1 := hS_sf.trans (g_reidx rb _).symm
    have hAt_1 := hAt_sf.trans (g_reidx rb _).symm
    have hM_1 := hM_op.trans (pay_reidx qt1 _).symm
    have hinf_1 := OpExt.inflate_pay hS_1 hAt_1 hbv.symm hM_1
    have hD_1 := hdS.trans (pay_reidx rb _).symm
    have hF_1 := hfS.trans (pay_reidx rb _).symm
    have hpred_1 : payload (lowRows W.probe (band D.n s)) =
        pay s1 (fun r x => hv0 (rp (qb r)) ≤ ((pv (qb r)).get x).val) :=
      (payload_fromPayload' _ _).trans (pay_reidx qb _).symm
    have hmask_1 := OpExt.mask_pay (K := D.K) (G := Gate) hS_1 hD_1 hpred_1
    have hprod_1 := OpExt.mul_pay hS_1 hF_1 hD_1 hmask_1 hinf_1
    have hk_eq : ∀ᶠ r in base s1, kv0 (rp (qb r)) = kv (qt1 r) :=
      germ_eq_iff.mp ((germ_reidx (rp.comp qb) kv0).trans
        (((germEquiv ℕ).injective (by simpa [germ] using hkv0.symm)).symm.trans
          (hk.trans (germ_reidx qt1 kv).symm)))
    have hprobe_eq : ∀ᶠ r in base s1, ∀ x : α0 (rp (qb r)),
        ((pv (qb r)).get x).val = ((bv r).get x).2.val := by
      have hsnd := WorkshopV_both_snd W i
      have hpr_1 := k_tok_g u D.n s (hk.trans (germ_reidx qt1 kv).symm)
      have hst_1 := j_tok_g u D.n s i (hj.trans (germ_reidx qt1 jv).symm)
      have hbp_pay : payload (hpSub (W.both i) hpSnd) =
          pay s1 (fun r => (bv r).sub Port.snd) :=
        OpAlg.hpSub_pay (W.both i) hpSnd hS_1 hAt_1 hpr_1 hbv.symm (hpSnd_pay_at hst_1 hpr_1)
      have hpp_1 : payload W.probe = pay s1 (fun r => pv (qb r)) :=
        hpv.symm.trans (pay_reidx qb pv).symm
      rw [hsnd] at hbp_pay
      have heq : ∀ᶠ r in base s1,
          (⟨Port (α0 (rp (qb r))) (Fin (kv0 (rp (qb r)))), pv (qb r)⟩ : NSA.GermKit.D.{0}) =
          ⟨Port (α0 (rp (qb r))) (Fin (kv (qt1 r))), (bv r).sub Port.snd⟩ :=
        geq.mp (hpp_1.symm.trans hbp_pay)
      exact (heq.and hk_eq).mono fun r ⟨he, hke⟩ x => by
        have hfx : ∀ (k1 k2 : ℕ) (ek : k1 = k2) (p1 : Port (α0 (rp (qb r))) (Fin k1))
            (p2 : Port (α0 (rp (qb r))) (Fin k2)),
            (⟨Port (α0 (rp (qb r))) (Fin k1), p1⟩ : NSA.GermKit.D.{0}) =
            ⟨Port (α0 (rp (qb r))) (Fin k2), p2⟩ → (p1.get x).val = (p2.get x).val := by
          intro _ _ ek _ _ hp; subst ek; cases eq_of_heq (by simpa using hp); rfl
        exact hfx _ _ hke _ _ he
    have hB_s1 : band D.n s = germ s1 (fun r => hv0 (rp (qb r))) := by
      apply (germEquiv ℕ).injective
      have h1 : germEquiv ℕ (band D.n s) = GermKit.g s1 (fun r => hv0 (rp (qb r))) :=
        hhv0.symm.trans (g_reidx (rp.comp qb) hv0).symm
      exact h1.trans (by simp [germ])
    refine ⟨s1, fun r => hv0 (rp (qb r)), hB_s1,
      _, fun r => fS (rb r), fun r => dS (rb r), _, hS_1, hD_1, hprod_1, ?_⟩
    refine ((Eventually.of_forall fun r => (hgood (qt1 r)).1).and hprobe_eq).mono fun r ⟨hg, hpe⟩ x y g₀ => ?_
    letI : Fact D.arena.p.val.Prime := ⟨D.arena.p.property⟩
    letI := fS (rb r); letI := dS (rb r)
    rw [Matrix.diagonal_mul]
    split_ifs with hlo
    · simp only [one_mul, Port.infM, Port.vary, Matrix.of_apply]
      split_ifs with hfib
      · change ‖D.script.emb v σ ((Finsupp.single (1 : Gate)
            (Mv (qt1 r) ((bv r).get x) ((bv r).get y))) g₀)‖ ≤ _
        rw [Finsupp.single_apply]
        split_ifs
        · change ‖v (σ (Mv (qt1 r) ((bv r).get x) ((bv r).get y)))‖ ≤ _
          exact (hg (kv (qt1 r)) ((bv r).get x) ((bv r).get y)).trans
            (pow_le_pow_of_le_one (by positivity)
              (inv_le_one_of_one_le₀ (by exact_mod_cast D.arena.p.property.one_lt.le))
              (hpe x ▸ hlo))
        · simp
      · simp
    · rw [zero_mul]; simp
  obtain ⟨α, fS, dS, mv_bot, hS_b, hD_b, hM_b, hbd_b⟩ := hmask_pay
  exact WorkshopV_divAt_of_pay W (D.script.emb v σ) hS_b hD_b hM_b htv.le hbd_b

private lemma aligned_ride (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) (v : FinEmb D.K D.arena.p)
    (σ : D.script.Br) {P Q : pIndex u → D.arena.Zone} {a b : FactoryExt.Paths F}
    (h : ∀ i, Aligned W v (WorkshopV_raw W F i (P i) (a i)) (WorkshopV_raw W F i (Q i) (b i))) :
    Aligned W v (WorkshopV_ride W F l S σ P a) (WorkshopV_ride W F l S σ Q b) := by
  unfold WorkshopV_ride
  change Aligned W v (OpAlg.run (wheelV u) _ * _) (OpAlg.run (wheelV u) _ * _)
  induction wheelV u with
  | nil =>
    simp only [OpAlg.run, List.map_nil, List.prod_nil, one_mul]
    exact aligned_fixed W v (JetsExt.robust_gate v _) (TriV_gate W _)
      (by
        letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
        exact JetsExt.mount_comm_gate _ _ _)
  | cons i _ ih =>
    rw [OpAlg.run_cons, OpAlg.run_cons, mul_assoc, mul_assoc (WorkshopV_term W F l S i (Q i) _)]
    refine Aligned_mul ?_ ih
    unfold WorkshopV_term
    refine Aligned_mul (Aligned_mul ?_ (h i)) ?_
    · exact aligned_fixed W v (JetsExt.robust_inverse (WorkshopV_bend_robust W l S i v))
        (WorkshopV_bend_inv_tri W l S i) (WorkshopV_probe_bend_inv W l S i (WorkshopV_shiftMat D s))
    · exact aligned_fixed W v (WorkshopV_bend_robust W l S i v)
        (WorkshopV_bend_tri W l S i) (WorkshopV_probe_bend W l S i (WorkshopV_shiftMat D s))

lemma WorkshopV_bridge (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M)
    (v : FinEmb D.K D.arena.p) (σ : D.script.Br) (t : pIndex u → pΓ u) (ht : S.Hit v σ t) :
    PBridgeV W F.arch l S (WorkshopV_hub W F l S σ) (D.script.emb v σ) σ t := by
  choose a b hab using fun i => aligned_raw W F S i v σ t ht
  have r := aligned_ride W F l S (D.script.emb v σ) σ hab
  have hp i := FactoryExt.site_z F S i σ
  have hq i := FactoryExt.site_t F i (t i)
  exact ⟨_, _, _, _,
    WorkshopV_endpoint W F l S σ t,
    WorkshopV_center_at W F l S σ _ hq _,
    WorkshopV_close W F l S σ _ hp a, r.left.2,
    WorkshopV_close W F l S σ _ hq b, r.right.2,
    WorkshopV_shift_translate W (D.script.emb v σ), r.error⟩

/-! ## `RamBridge`: the ramified-place bridge -/

private lemma mount_span {S A : Obj.{0}} [HIdx S] [HIdx A] {K : Type} [Field K]
    {ι : Type} [Fintype ι] (p : HP S A)
    (C B : ι → HMatrix A A K) (x y : HMatrix A A K)
    (h : (∑ i : ι, C i * B i) * x = y) :
    (∑ i : ι, JetsExt.mount p (C i) * JetsExt.mount p (B i)) * JetsExt.mount p x =
      JetsExt.mount p y := by
  have h1 : ∀ i : ι, JetsExt.mount p (C i) * JetsExt.mount p (B i) =
      Op.inflate p (Op.ofMatrix (G := Gate) (C i * B i)) := fun i => by
    change Op.inflate p (Op.ofMatrix (C i)) * Op.inflate p (Op.ofMatrix (B i)) = _
    rw [← OpAlg.inflate_mul, ← OpAlg.ofMatrix_mul]
  simp_rw [h1]
  rw [← OpAlg.inflate_sum, ← OpAlg.ofMatrix_sum]
  change Op.inflate p (Op.ofMatrix (∑ i : ι, C i * B i)) * Op.inflate p (Op.ofMatrix x) =
    Op.inflate p (Op.ofMatrix y)
  rw [← OpAlg.inflate_mul, ← OpAlg.ofMatrix_mul, h]

private def gaugeMat (D : ActDataV u) (s : ℝ) (σ : D.script.Br) (r : ℕ) :
    letI := D.nf; HMatrix (ProbeV u D.n s) (ProbeV u D.n s) D.K :=
  letI := D.nf; letI := D.gal
  let sk := support (germEquiv ℕ (pK u D.n s))
  let pkv := support_le (d := germEquiv ℕ (pK u D.n s)) (j := sk) le_rfl
  let kv := pkv.choose
  have hkv := pkv.choose_spec
  have hM : (HMatrix (ProbeV u D.n s) (ProbeV u D.n s) D.K).token =
      GermKit.g sk (fun t => Matrix (Fin (kv t)) (Fin (kv t)) D.K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, ProbeV, HFin, Obj.token_ofToken, ← hkv]; rfl
  fromPayload _ (pay sk (fun t => Gauge.rows (D.arena.h σ) (kv t) r))
    ((tok_pay ..).trans hM.symm)

private lemma gmat_pay' {K : Type} [Field K] (J : Hy ℕ) (x : K) (r : ℕ) :
    ∃ (j : Stage) (jv : Sample → ℕ),
      (HFin J).token = GermKit.g j (fun k => Fin (jv k)) ∧
      payload (Gauge.Gmat J (std x) (std r)) =
        pay j (fun k => (Gauge.rows x (jv k) r).map (MonoidAlgebra.single (1 : Gate))) := by
  let s := (support (germEquiv ℕ J)).joint ((support (germEquiv K (std x))).joint (support (germEquiv ℕ (std r))))
  let pj := support_le (d := germEquiv ℕ J) (j := s) (Stage.le_joint_left ..)
  let jv := pj.choose; have hjv := pj.choose_spec
  let px := support_le (d := germEquiv K (std x)) (j := s)
    ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
  let xv := px.choose; have hxv := px.choose_spec
  let pr := support_le (d := germEquiv ℕ (std r)) (j := s)
    ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))
  let rv := pr.choose; have hrv := pr.choose_spec
  have hJ : (HFin J).token = GermKit.g s (fun k => Fin (jv k)) := by
    rw [HFin, Obj.token_ofToken, ← hjv]; rfl
  have ex : ∀ᶠ k in base s, xv k = x :=
    germ_eq_iff.mp (((germEquiv K).injective (by simpa [germ] using hxv.symm)).symm.trans
      (germ_const s x).symm)
  have er : ∀ᶠ k in base s, rv k = r :=
    germ_eq_iff.mp (((germEquiv ℕ).injective (by simpa [germ] using hrv.symm)).symm.trans
      (germ_const s r).symm)
  refine ⟨s, jv, hJ, ?_⟩
  change payload (fromPayload _ _ _) = _
  rw [payload_fromPayload']
  exact geq.mpr ((ex.and er).mono fun k ⟨hx, hr⟩ => by
    change (⟨Matrix (Fin (jv k)) (Fin (jv k)) (MonoidAlgebra K Gate),
      (Gauge.rows (xv k) (jv k) (rv k)).map (MonoidAlgebra.single (1 : Gate))⟩ : NSA.GermKit.D.{0}) = _
    rw [hx, hr])

private lemma gauge_mount (W : WorkshopV D s) (σ : D.script.Br) (r : ℕ) :
    letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
    W.gauge.G r σ = JetsExt.mount W.probe (gaugeMat D s σ r) := by
  letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
  letI : HIdx (HFin W.gauge.J) := hidxHFin' W.gauge.J
  rw [JetsExt.mount_apply]
  refine congrArg (Op.inflate W.probe) ?_
  obtain ⟨j1, jv1, hJ1, hG1⟩ := gmat_pay' (pK u D.n s) (D.arena.h σ) r
  let sk := support (germEquiv ℕ (pK u D.n s))
  let pkv := support_le (d := germEquiv ℕ (pK u D.n s)) (j := sk) le_rfl
  let kv := pkv.choose; have hkv := pkv.choose_spec
  have hk : pK u D.n s = germ sk kv :=
    (germEquiv ℕ).injective (by simpa [germ] using hkv.symm)
  have hAt : (ProbeV u D.n s).token = GermKit.g sk (fun t => Fin (kv t)) := k_tok_g u D.n s hk
  let jj := j1.joint sk
  let q1 : Reidx j1 := Reidx.grow (k := jj) (Stage.le_joint_left ..)
  let q2 : Reidx sk := Reidx.grow (k := jj) (Stage.le_joint_right ..)
  have hj_eq : ∀ᶠ t in base jj, jv1 (q1 t) = kv (q2 t) := by
    have ht : ∀ᶠ t in base jj, Fin (jv1 (q1 t)) = Fin (kv (q2 t)) :=
      geq.mp ((hJ1.trans (g_reidx q1 _).symm).symm.trans (hAt.trans (g_reidx q2 _).symm))
    exact ht.mono fun t et => by
      have : Fintype.card (Fin (jv1 (q1 t))) = Fintype.card (Fin (kv (q2 t))) :=
        Nat.card_eq_fintype_card.symm.trans ((congrArg Nat.card et).trans Nat.card_eq_fintype_card)
      simpa using this
  have hG_jj : payload (Gauge.Gmat W.gauge.J (std (W.gauge.h σ)) (std r)) =
      pay jj (fun t => (Gauge.rows (D.arena.h σ) (kv (q2 t)) r).map (MonoidAlgebra.single (1 : Gate))) :=
    (hG1.trans (pay_reidx q1 _).symm).trans
      (geq.mpr (hj_eq.mono fun t et => by
        dsimp only; generalize jv1 (q1 t) = k1 at et ⊢; generalize kv (q2 t) = k2 at et ⊢; subst et; rfl))
  exact OpAlg.op_eq_of_pay hG_jj
    ((OpExt.ofMatrix_pay hAt (payload_fromPayload' _ _)).trans (pay_reidx q2 _).symm)
    (Eventually.of_forall fun _ => rfl)

private def bands (D : ActDataV u) (s : ℝ) (i : pIndex u) (σ : D.script.Br)
    (r : GaugeExt.Band D.script) : LeafOp D s i :=
  letI := D.nf; letI := D.gal
  let sj := (support (germEquiv ℕ (pJ u D.n s i))).joint (support (germEquiv ℕ (pK u D.n s)))
  let pjv := support_le (d := germEquiv ℕ (pJ u D.n s i)) (j := sj) (Stage.le_joint_left ..)
  let pkv := support_le (d := germEquiv ℕ (pK u D.n s)) (j := sj) (Stage.le_joint_right ..)
  let jv := pjv.choose; let kv := pkv.choose
  have hj' : pJ u D.n s i = germ sj jv :=
    (germEquiv ℕ).injective (by simpa [germ] using pjv.choose_spec.symm)
  have hk' : pK u D.n s = germ sj kv :=
    (germEquiv ℕ).injective (by simpa [germ] using pkv.choose_spec.symm)
  have hM : (HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K).token =
      GermKit.g sj (fun t => Matrix (Raw.LeafV u (pLvl u i) (jv t) (kv t))
        (Raw.LeafV u (pLvl u i) (jv t) (kv t)) D.K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, wheel_tok_g u D.n s i hj' hk']; rfl
  fromPayload _ (pay sj (fun t => Jets.separate
    (fun _ : CoordV u (pLvl u i) (jv t) => Gauge.rows (D.arena.h σ) (kv t) r.val)))
    ((tok_pay ..).trans hM.symm)

private lemma gauge_bands (W : WorkshopV D s) (i : pIndex u) (σ : D.script.Br)
    (r : GaugeExt.Band D.script) :
    letI : HIdx (WheelIdx D s i) := hidxBoth u D.n s i
    W.gauge.G r.val σ = JetsExt.mount (W.both i) (bands D s i σ r) := by
  letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
  letI : HIdx (WheelIdx D s i) := hidxBoth u D.n s i
  rw [gauge_mount, WorkshopV_probe_both W i]
  refine congrArg (Op.inflate (W.both i)) (congrArg (Op.ofMatrix (G := Gate)) ?_)
  exact (HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K).store.injective
    (Subtype.ext (by
      change payload _ = payload _
      let sj := (support (germEquiv ℕ (pJ u D.n s i))).joint (support (germEquiv ℕ (pK u D.n s)))
      let pjv := support_le (d := germEquiv ℕ (pJ u D.n s i)) (j := sj) (Stage.le_joint_left ..)
      let pkv := support_le (d := germEquiv ℕ (pK u D.n s)) (j := sj) (Stage.le_joint_right ..)
      let jv := pjv.choose; let kv := pkv.choose
      have hj' : pJ u D.n s i = germ sj jv :=
        (germEquiv ℕ).injective (by simpa [germ] using pjv.choose_spec.symm)
      have hk' : pK u D.n s = germ sj kv :=
        (germEquiv ℕ).injective (by simpa [germ] using pkv.choose_spec.symm)
      have hst_i := j_tok_g u D.n s i hj'
      have hpr_i := k_tok_g u D.n s hk'
      have hAt_i := wheel_tok_g u D.n s i hj' hk'
      have hg_pay : payload (gaugeMat D s σ r.val) =
          pay sj (fun t => Gauge.rows (D.arena.h σ) (kv t) r.val) := by
        let sk := support (germEquiv ℕ (pK u D.n s))
        let qk : Reidx sk := Reidx.grow (k := sj) (Stage.le_joint_right ..)
        let psk := support_le (d := germEquiv ℕ (pK u D.n s)) (j := sk) le_rfl
        let ksk := psk.choose
        have hraw : payload (gaugeMat D s σ r.val) =
            pay sj (fun t => Gauge.rows (D.arena.h σ) (ksk (qk t)) r.val) :=
          (payload_fromPayload' _ _).trans (pay_reidx qk _).symm
        have ek : ∀ᶠ t in base sj, ksk (qk t) = kv t :=
          germ_eq_iff.mp ((germ_reidx qk ksk).trans
            (((germEquiv ℕ).injective (by simpa [germ] using psk.choose_spec.symm)).symm.trans hk'))
        rw [hraw]
        exact geq.mpr (ek.mono fun t et => by
          dsimp only
          generalize ksk (qk t) = k1 at et ⊢; generalize kv t = k2 at et ⊢; subst et; rfl)
      rw [hpInflate_pay_at hpSnd (gaugeMat D s σ r.val) hAt_i hpr_i (hpSnd_pay_at hst_i hpr_i) hg_pay,
        show payload (bands D s i σ r) = _ from payload_fromPayload' _ _]
      exact geq.mpr (Eventually.of_forall fun t =>
        congrArg (fun m => (⟨_, m⟩ : NSA.GermKit.D.{0}))
          (OpAlg.snd_separate (Gauge.rows (D.arena.h σ) (kv t) r.val)))))

private lemma bands_pay (D : ActDataV u) (s : ℝ) (i : pIndex u) (σ : D.script.Br)
    {st : Stage} {jv kv : Sample → ℕ}
    (hj : pJ u D.n s i = germ st jv) (hk : pK u D.n s = germ st kv)
    (b : GaugeExt.Band D.script) :
    letI := D.nf; letI := D.gal
    payload (bands D s i σ b) =
      pay st (fun t => Jets.separate
        (fun _ : CoordV u (pLvl u i) (jv t) => Gauge.rows (D.arena.h σ) (kv t) b.val)) := by
  letI := D.nf; letI := D.gal
  let sj := (support (germEquiv ℕ (pJ u D.n s i))).joint (support (germEquiv ℕ (pK u D.n s)))
  let pjv := support_le (d := germEquiv ℕ (pJ u D.n s i)) (j := sj) (Stage.le_joint_left ..)
  let pkv := support_le (d := germEquiv ℕ (pK u D.n s)) (j := sj) (Stage.le_joint_right ..)
  let jv1 := pjv.choose; let kv1 := pkv.choose
  have hj1 : pJ u D.n s i = germ sj jv1 :=
    (germEquiv ℕ).injective (by simpa [germ] using pjv.choose_spec.symm)
  have hk1 : pK u D.n s = germ sj kv1 :=
    (germEquiv ℕ).injective (by simpa [germ] using pkv.choose_spec.symm)
  let jj := sj.joint st
  let q1 : Reidx sj := Reidx.grow (k := jj) (Stage.le_joint_left ..)
  let q2 : Reidx st := Reidx.grow (k := jj) (Stage.le_joint_right ..)
  have ej := germ_eq_iff.mp ((germ_reidx q1 jv1).trans (hj1.symm.trans (hj.trans (germ_reidx q2 jv).symm)))
  have ek := germ_eq_iff.mp ((germ_reidx q1 kv1).trans (hk1.symm.trans (hk.trans (germ_reidx q2 kv).symm)))
  have hraw : payload (bands D s i σ b) =
      pay jj (fun t => Jets.separate
        (fun _ : CoordV u (pLvl u i) (jv1 (q1 t)) => Gauge.rows (D.arena.h σ) (kv1 (q1 t)) b.val)) :=
    (payload_fromPayload' _ _).trans (pay_reidx q1 _).symm
  rw [hraw, ← pay_reidx q2]
  refine geq.mpr ((ej.and ek).mono fun t ⟨ejt, ekt⟩ => ?_)
  dsimp only
  have hsep : ∀ (j1 j2 k1 k2 : ℕ), j1 = j2 → k1 = k2 →
      (⟨Matrix (CoordV u (pLvl u i) j1 × Fin k1) (CoordV u (pLvl u i) j1 × Fin k1) D.K,
        Jets.separate (fun _ : CoordV u (pLvl u i) j1 => Gauge.rows (D.arena.h σ) k1 b.val)⟩ :
        NSA.GermKit.D.{0}) =
      ⟨Matrix (CoordV u (pLvl u i) j2 × Fin k2) (CoordV u (pLvl u i) j2 × Fin k2) D.K,
        Jets.separate (fun _ : CoordV u (pLvl u i) j2 => Gauge.rows (D.arena.h σ) k2 b.val)⟩ := by
    intro _ _ _ _ hj' hk'; subst hj'; subst hk'; rfl
  exact hsep _ _ _ _ ejt ekt

private lemma mat_sum_mul_eq_indep {α K ι : Type} [Semiring K] [Fintype ι]
    (f1 f2 : Fintype α) (d1 d2 : DecidableEq α)
    (c g : ι → Matrix α α K) (w : Matrix α α K) :
    (letI := f1; letI := d1; (∑ x : ι, c x * g x) * w) =
    (letI := f2; letI := d2; (∑ x : ι, c x * g x) * w) := by
  cases Subsingleton.elim f1 f2; cases Subsingleton.elim d1 d2; rfl

lemma WorkshopV_raw_rows (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (S : SwitchV D.arena M) (i : pIndex u) {q : Nat.Primes} (w : FinEmb D.K q)
    (τ : D.script.Br) (hot : D.arena.Hot q) :
    ∃ a : Circle w τ → FactoryExt.Path F i,
      (¬ S.Involved w → ∀ σ, a σ = FactoryExt.quiet F i) ∧
      (∀ σ, Raw.TableExt.LocalPath (F.table i) (w.comp σ.val) (S.z i σ.val) (a σ)) ∧
      GaugeExt.RowCert W.gauge w τ (fun σ => WorkshopV_raw W F i (S.z i σ.val) (a σ)) := by
  letI : HIdx (WheelIdx D s i) := hidxBoth u D.n s i
  obtain ⟨a, ha, hlocal, h⟩ := Raw.TableExt.ram_path (F.table i) S i rfl hot w τ
  refine ⟨a, fun hn => ha (fun σ => by_contra fun hne => hn ⟨i, σ.val, τ, σ.property, hne⟩),
    hlocal, fun r => ?_⟩
  obtain ⟨st0, jv0, kv0, hj0, hk0, hlate⟩ :=
    WorkshopV_late_jk W i h (Eventually.of_forall fun _ : ℕ => trivial)
  obtain ⟨rj, _, hgood⟩ := reindex_of_eventually (p := fun t => _) hlate
  let st := rj.stage
  let jv := fun t => jv0 (rj t)
  let kv := fun t => kv0 (rj t)
  have hj : pJ u D.n s i = germ st jv := hj0.trans (germ_reidx rj jv0).symm
  have hk : pK u D.n s = germ st kv := hk0.trans (germ_reidx rj kv0).symm
  have hAt := wheel_tok_g u D.n s i hj hk
  have hM : (HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K).token =
      GermKit.g st (fun t => Matrix (Raw.LeafV u (pLvl u i) (jv t) (kv t))
        (Raw.LeafV u (pLvl u i) (jv t) (kv t)) D.K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, hAt]; rfl
  choose Cv hCv using fun t => (hgood t).1 (kv t) r.val
  let C : GaugeExt.Band D.script → LeafOp D s i := fun b =>
    fromPayload _ (pay st (fun t => Cv t b)) ((tok_pay ..).trans hM.symm)
  refine ⟨fun b => JetsExt.mount (W.both i) (C b), fun σ => ⟨fun b => ?_, ?_⟩⟩
  · exact JetsExt.mount_local ⟨st, _, fun t => Cv t b, hAt, payload_fromPayload' _ _,
      Eventually.of_forall fun t => (hCv t σ).1 b⟩
  · dsimp only
    simp_rw [WorkshopV_raw, gauge_bands W i]
    refine mount_span (W.both i) C (fun b => bands D s i σ.val b)
      (WorkshopV_rawMat (s := s) F i (S.z i σ.val) (a σ))
      (bands D s i σ.val r) ?_
    obtain ⟨ru, fA, dA, hfA, hdA⟩ := hidx_pay_of_tok'' hAt
    have hAt' := hAt.trans (g_reidx ru _).symm
    have hband_pay (b : GaugeExt.Band D.script) :=
      bands_pay D s i σ.val (hj.trans (germ_reidx ru jv).symm) (hk.trans (germ_reidx ru kv).symm) b
    have hsum_p := hmat_sum_pay'' hAt' Finset.univ (fun b => C b * bands D s i σ.val b)
      (fun b t => letI := fA t; letI := dA t; Cv (ru t) b *
        Jets.separate (fun _ : CoordV u (pLvl u i) (jv (ru t)) => Gauge.rows (D.arena.h σ.val) (kv (ru t)) b.val))
      (fun b _ => hmat_mul_pay'' hAt' hfA hdA
        ((payload_fromPayload' _ _).trans (pay_reidx ru _).symm) (hband_pay b))
    have hW_p := (WorkshopV_rawMat_pay (s := s) F i (S.z i σ.val) (a σ) hj hk).trans (pay_reidx ru _).symm
    have hlhs_p := hmat_mul_pay'' hAt' hfA hdA hsum_p hW_p
    exact (HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K).store.injective
      (Subtype.ext (by
        change payload _ = payload _
        rw [hlhs_p, hband_pay r]
        refine geq.mpr (Eventually.of_forall fun t => ?_)
        refine congrArg (fun m => (⟨_, m⟩ : NSA.GermKit.D.{0})) ?_
        have hconv := mat_sum_mul_eq_indep (fA t)
          (instFintypeProd (CoordV u (pLvl u i) (jv (ru t))) (Fin (kv (ru t))))
          (dA t) (fun x y => instDecidableEqProd x y)
          (fun b => Cv (ru t) b)
          (fun b => Jets.separate (fun _ : CoordV u (pLvl u i) (jv (ru t)) =>
            Gauge.rows (D.arena.h σ.val) (kv (ru t)) b.val))
          ((F.table i).forward (S.z i σ.val) (a σ) (jv (ru t)) (kv (ru t)))
        exact hconv.trans (hCv (ru t) σ).2))

private lemma rows_fixed (W : WorkshopV D s) {q : Nat.Primes} (w : FinEmb D.K q)
    (τ : D.script.Br) (A : D.script.R) {X : GaugeExt.Cell D.script w τ → D.script.R}
    (e : ∀ σ, X σ = A) (h : ∀ v : FinEmb D.K q, JetsExt.Robust v A)
    (hc : letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
      ∀ B, Commute (JetsExt.mount W.probe B) A) :
    GaugeExt.RowCert W.gauge w τ X := by
  letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
  exact GaugeExt.rowCert_fixed A e (h w).1 (fun _ => (h _).2.2) (fun r σ => by
    rw [gauge_mount]; exact hc _)

private lemma rows_ride (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) {q : Nat.Primes} (w : FinEmb D.K q)
    (τ : D.script.Br) (hot : D.arena.Hot q)
    {P : GaugeExt.Cell D.script w τ → pIndex u → D.arena.Zone}
    {a : GaugeExt.Cell D.script w τ → FactoryExt.Paths F}
    (h : ∀ i, GaugeExt.RowCert W.gauge w τ (fun σ => WorkshopV_raw W F i (P σ i) (a σ i))) :
    GaugeExt.RowCert W.gauge w τ (fun σ => WorkshopV_ride W F l S σ.val (P σ) (a σ)) := by
  have hrun : ∀ L : List (pIndex u),
      GaugeExt.RowCert W.gauge w τ (fun σ => OpAlg.run L (fun i => WorkshopV_term W F l S i (P σ i) (a σ i))) := by
    intro L
    induction L with
    | nil =>
      simp only [OpAlg.run, List.map_nil, List.prod_nil]
      exact rows_fixed W w τ 1 (fun _ => rfl)
        (fun v => ⟨isUnit_one, OpAlg.local_one _, by rw [Ring.inverse_one]; exact OpAlg.local_one _⟩)
        (fun _ => Commute.one_right _)
    | cons i L ih =>
      simp only [OpAlg.run_cons]
      refine GaugeExt.rowCert_mul ?_ ih
      unfold WorkshopV_term
      refine GaugeExt.rowCert_mul (GaugeExt.rowCert_mul ?_ (h i)) ?_
      · exact rows_fixed W w τ _ (fun _ => rfl)
          (fun v => JetsExt.robust_inverse (WorkshopV_bend_robust W l S i v))
          (WorkshopV_probe_bend_inv W l S i)
      · exact rows_fixed W w τ _ (fun _ => rfl)
          (WorkshopV_bend_robust W l S i) (WorkshopV_probe_bend W l S i)
  unfold WorkshopV_ride
  refine GaugeExt.rowCert_mul (hrun (wheelV u)) ?_
  refine rows_fixed W w τ (Op.gate ((permV D l τ)⁻¹)) (fun σ => ?_)
    (fun v => JetsExt.robust_gate v _) (fun _ => JetsExt.mount_comm_gate _ _ _)
  have e := D.arena.active_inertia _ hot.1 _ _ _ σ.property
  rw [permV, permV, D.arena.action_inertia _ hot.1 _ _ _ σ.property]
  split
  next hs => rw [if_pos (e.mp hs)]
  next hs => rw [if_neg (e.not.mp hs)]

lemma WorkshopV_ram (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) {q : Nat.Primes}
    (w : FinEmb D.K q) (hot : D.arena.Hot q) :
    GaugeBridgeV W F.arch l S (WorkshopV_hub W F l S) w := by
  let P (σ : D.script.Br) (X : D.script.R) :=
    CloseV W F.arch l S (WorkshopV_hub W F l S σ) X ∧ At (D.script.emb w σ) X ∧
    (¬ S.Involved w → X = WorkshopV_hub W F l S σ)
  have key (τ : D.script.Br) :
      ∃ X, (∀ σ, P σ.val (X σ)) ∧ GaugeExt.RowCert W.gauge w τ X := by
    choose a ha hm hb using fun i => WorkshopV_raw_rows W F S i w τ hot
    refine ⟨fun σ => WorkshopV_ride W F l S σ.val (fun i => S.z i σ.val) (fun i => a i σ),
      fun σ => ?_, rows_ride W F l S w τ hot hb⟩
    have site := fun i => FactoryExt.site_z F S i σ.val
    exact ⟨WorkshopV_close W F l S σ.val _ site _,
      WorkshopV_ride_at W F l S _ _ _ site (fun i => hm i σ),
      fun hn => congrArg _ (funext fun i => ha i hn σ)⟩
  obtain ⟨X, hX, c⟩ := GaugeExt.of_cells key
  exact ⟨X, fun σ => (hX σ).1, fun σ => (hX σ).2.1,
    fun hn => funext fun σ => (hX σ).2.2 hn, c⟩

/-! ## `Complete`: from finite packets to `MatrixKitV` -/

private lemma specs (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) :
    SpecsV W F.arch l S (WorkshopV_hub W F l S) where
  eligible σ := WorkshopV_eligible W F l S (fun i => FactoryExt.site_z F S i σ) σ _
  onPool σ := WorkshopV_onPool W F l S (fun i => FactoryExt.site_z F S i σ) σ
  clears := WorkshopV_clears W F l S
  idle h σ := WorkshopV_idle W F l S σ (by simp [h])
  inactive σ h := WorkshopV_idle W F l S σ (fun i => S.z_off i σ h)
  ram _ hot w := WorkshopV_ram W F l S w hot
  atP σ := WorkshopV_center_at W F l S σ _ (fun i => FactoryExt.site_z F S i σ)
  bridge := WorkshopV_bridge W F l S

end BridgeComplete

end JetsW3

/-- Verbatim `Raw.Theory.kit`: from finite packets to all matrices for simultaneous switches. -/
theorem Raw_Theory_kit {u : ParamV} (D : ActDataV u)
    (h : letI := D.nf; letI := D.gal; Raw.Theory D.arena)
    (idle : letI := D.nf; letI := D.gal;
      ∀ M : Type, ∃ S : SwitchV D.arena M, S.z = fun _ _ => D.arena.zero.zero) :
    Nonempty (MatrixKitV D) := by
  letI := D.nf; letI := D.gal
  obtain ⟨B⟩ := Raw.Theory.directory h
  obtain ⟨J, hJ⟩ := B.calibration
  exact ⟨J, idle, fun W _ l S => ⟨_, JetsW3.specs W (B.factory J hJ) l S⟩⟩

end Conjectures.Bsd.ShaAvJetsComplete
