import Conjectures.Bsd.ShaAvJetsComplete.M13CompareLegs

/-!
Torsion endpoint at the distinguished station (`Drag`), torsion endpoint at
an ordinary station (`Protect`), and endpoint assembly (`Finish`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/SF/Jets/{Drag,Protect,Finish}.lean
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

section DragFinish

private lemma scaling_unit_indep {α : Type} {K : Amb} {b : ℝ}
    {f1 f2 : Fintype α} {d1 d2 : DecidableEq α} {X : Matrix α α K}
    (h : letI := f1; letI := d1; Raw.Scaling b X) :
    letI := f2; letI := d2; IsUnit X := by
  cases Subsingleton.elim f1 f2; cases Subsingleton.elim d1 d2; exact h.unit

private lemma mat_mul3_eq_indep' {α K : Type} [Semiring K]
    (f1 f2 : Fintype α) (d1 d2 : DecidableEq α) (X1 X2 X3 : Matrix α α K) :
    (letI := f1; letI := d1; X1 * X2 * X3) = (letI := f2; letI := d2; X1 * X2 * X3) := by
  cases Subsingleton.elim f1 f2; cases Subsingleton.elim d1 d2; rfl

private lemma tinyV_div_pos (u : ParamV) : 0 < tinyV u / (pCap u : ℝ) := by
  have hP1 : (1 : ℝ) ≤ u.P := ArchExt.one_le_P u
  have hcap : (0 : ℝ) < (pCap u : ℝ) := pCap_pos u
  unfold tinyV
  generalize u.P = Pv at hP1 ⊢
  generalize 20 * Param.A = n
  exact div_pos (div_pos one_pos (pow_pos (lt_of_lt_of_le zero_lt_one hP1) n)) hcap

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

/-! ## `Drag`: torsion endpoint at the distinguished station -/

def WorkshopV_drag (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) (i : pIndex u) (t : pΓ u) : D.script.R :=
  WorkshopV_term W F l S i (FactoryExt.tor F i t) (FactoryExt.quiet F i) *
    Op.gate (l.shift (fun m => -(S.β i m • t)))

lemma WorkshopV_shift_term (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) (i : pIndex u) (P : D.arena.Zone)
    (a : FactoryExt.Path F i) (f : M → pΓ u) :
    Commute (Op.gate (l.shift f) : D.script.R) (WorkshopV_term W F l S i P a) :=
  let h := WorkshopV_shift_bend W l S i f
  ((OpAlg.inverseR h).mul_right (OpAlg.pure_commute_gate (WorkshopV_raw_pure W F i P a) _).symm).mul_right h

private lemma shift_sum (l : LayoutV u M) (f : pIndex u → M → pΓ u) :
    (Op.gate (l.shift (fun m => -(∑ i, f i m))) : D.script.R) =
      OpAlg.run (wheelV u) (fun i => (Op.gate (l.shift (fun m => -(f i m))) : D.script.R)) := by
  have h : (wheelV u).toFinset = Finset.univ := by ext i; cases i <;> simp [wheelV]
  rw [← h]
  clear h
  have nd := wheel_ndV u
  generalize wheelV u = L at nd ⊢
  induction L with
  | nil =>
    simp only [List.toFinset_nil, Finset.sum_empty, neg_zero, OpAlg.run]
    simp only [List.map_nil, List.prod_nil]
    rw [show (fun _ : M => (0 : pΓ u)) = 0 from rfl, LayoutV_shift_zero (K := D.K) l, OpAlg.gate_one]
  | cons i L ih =>
    rw [List.nodup_cons] at nd
    rw [List.toFinset_cons, OpAlg.run_cons, ← ih nd.2, ← OpAlg.gate_mul, ← LayoutV_shift_add (K := D.K)]
    refine congrArg (fun g => (Op.gate (l.shift g) : D.script.R)) (funext fun m => ?_)
    rw [Finset.sum_insert (by simpa using nd.1), neg_add]; rfl

lemma WorkshopV_final_drag (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) (σ : D.script.Br) (t : pIndex u → pΓ u) :
    WorkshopV_ride W F l S σ (fun i => FactoryExt.tor F i (t i)) (FactoryExt.quiet F) *
      Op.gate (permV D l σ) *
      Op.gate (l.shift (fun m => -(∑ i, S.β i m • t i))) =
        OpAlg.run (wheelV u) (fun i => WorkshopV_drag W F l S i (t i)) := by
  unfold WorkshopV_ride WorkshopV_drag
  rw [mul_assoc _ (Op.gate ((permV D l σ)⁻¹)), ← OpAlg.gate_mul, inv_mul_cancel,
    OpAlg.gate_one, mul_one, shift_sum (D := D) l (fun i m => S.β i m • t i)]
  exact (OpAlg.run_mul (wheel_ndV u)
    (fun i j _ => (WorkshopV_shift_term W F l S i (FactoryExt.tor F i (t i))
      (FactoryExt.quiet F i) (fun m => -(S.β j m • t j))).symm)).symm

private abbrev FOp (D : ActDataV u) (s : ℝ) :=
  letI := D.nf; HMatrix (StationV u D.n s none) (StationV u D.n s none) D.K

private def FM (c : ℝ) (B : FOp D s) : Prop :=
  ∃ (st : Stage) (jv : Sample → ℕ),
    pJ u D.n s none = germ st jv ∧
    ∃ mv : ∀ r, Matrix (CoordV u (pLvl u none) (jv r)) (CoordV u (pLvl u none) (jv r)) D.K,
      payload B = pay st mv ∧
      ∀ᶠ r in base st, Raw.Scaling ((jv r : ℝ) * c) (mv r)

private lemma station_tok_g (u : ParamV) (n : Hy ℕ) (s : ℝ) (i : pIndex u)
    {st : Stage} {jv : Sample → ℕ} (hj : pJ u n s i = germ st jv) :
    (StationV u n s i).token = GermKit.g st (fun r => CoordV u (pLvl u i) (jv r)) :=
  j_tok_g u n s i hj

private lemma fixed_val_germ' {G : Type} {st : Stage} {xv : Sample → G} {a : Hy G}
    (h : payload a = pay st xv) : a = germ st xv := by
  have hpayC : payload a = payC G (germEquiv G a) := rfl
  have hge : germEquiv G a = GermKit.g st xv :=
    (payCEquiv G).injective (Subtype.ext (hpayC.symm.trans h))
  exact (germEquiv G).injective (hge.trans (by simp [germ]))

private lemma station_fst_germ (i : pIndex u) {w : Stage} {jv : Sample → ℕ}
    (hjw : pJ u D.n s i = germ w jv)
    {x : StationV u D.n s i} {ax : ∀ r, CoordV u (pLvl u i) (jv r)}
    (hax : payload x = pay w ax) :
    hpFst x = germ w (fun r => (ax r).1) := by
  have hjg : GermKit.g w jv = germEquiv ℕ (pJ u D.n s i) := by
    rw [hjw]; exact ((germEquiv ℕ).apply_symm_apply _).symm
  have hJ1 : (HFin (hyMap (fun m => m ^ (u.dim + 1)) (pJ u D.n s i))).token =
      GermKit.g w (fun r => Fin (jv r ^ (u.dim + 1))) := by
    rw [HFin, Obj.token_ofToken, germEquiv_hyMap_g' (fun m => m ^ (u.dim + 1)) hjg]; rfl
  have hJ2 : (HFin (pJ u D.n s i)).token = GermKit.g w (fun r => Fin (jv r)) := by
    rw [HFin, Obj.token_ofToken, ← hjg]; rfl
  have hPad : (HPadV u.dim (pJ u D.n s i)).token =
      GermKit.g w (fun r => Fin (jv r ^ (u.dim + 1)) × Fin (jv r)) := by
    rw [HPadV, ProdObj, obj₂, Obj.token_ofToken, hJ1, hJ2]; rfl
  have hStw := j_tok_g u D.n s i hjw
  exact fixed_val_germ' (OpAlg.hp_apply_pay hStw (fixed_tok_g' (pGrid u (pLvl u i)) w)
    (hpFst_pay_at (fixed_tok_g' (pGrid u (pLvl u i)) w) hPad) hax)

private lemma hidx_pay_of_tok' {A : Obj.{0}} [HIdx A] {st : Stage} {α : Sample → Type}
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

private lemma hmat_one_pay {R : Type} [Semiring R] {A : Obj.{0}} [hA : HIdx A]
    {j : Stage} {α : Sample → Type} {dv : ∀ k, DecidableEq (α k)}
    (hSt : A.token = GermKit.g j α) (hD : payload hA.idxDec = pay j dv) :
    payload (1 : HMatrix A A R) =
      pay j (fun k => letI := dv k; (1 : Matrix (α k) (α k) R)) := by
  change payload (fromPayload (HMatrix A A R)
    (GermKit.G.map₂ _ A.token (payload hA.idxDec)) _) = _
  rw [payload_fromPayload, hSt, hD]
  simp only [pay, GermKit.G.map₂_g]
  apply geq.mpr; refine Eventually.of_forall fun k => ?_; simp only [dite_true]

private lemma hmat_sub_pay {R : Type} [Ring R] {A : Obj.{0}}
    {j : Stage} {α : Sample → Type} {M N : HMatrix A A R}
    {mv nv : ∀ k, Matrix (α k) (α k) R}
    (hSt : A.token = GermKit.g j α)
    (hM : payload M = pay j mv) (hN : payload N = pay j nv) :
    payload (M - N) = pay j (fun k => mv k - nv k) := by
  have hp : payload (M - N) =
      NSA.G.map₃ (fun (γ : Type) (a b : D.{0}) =>
        (⟨Matrix γ γ R, dToMat γ R a - dToMat γ R b⟩ : D.{0}))
        A.token (payload M) (payload N) :=
    payload_fromPayload _ _
  rw [hp, hSt, hM, hN]
  simp only [pay, NSA.G.map₃_g, dToMat_mk]

private lemma hmat_mul_pay' {R : Type} [Semiring R] {A : Obj.{0}} [hA : HIdx A]
    {j : Stage} {α : Sample → Type} {fv : ∀ k, Fintype (α k)} {dv : ∀ k, DecidableEq (α k)}
    {M N : HMatrix A A R} {mv nv : ∀ k, Matrix (α k) (α k) R}
    (hSt : A.token = GermKit.g j α)
    (hF : payload hA.idxFin = pay j fv) (hD : payload hA.idxDec = pay j dv)
    (hM : payload M = pay j mv) (hN : payload N = pay j nv) :
    payload (M * N) = pay j (fun k => letI := fv k; letI := dv k; mv k * nv k) := by
  change payload (fromPayload _ _ _) = _
  rw [payload_fromPayload]
  dsimp only [hidxTok]
  rw [hSt, hF, hD, hM, hN]
  simp only [pay, GermKit.G.map₂_g, NSA.G.map₃_g, and_self, dite_true, dToMat_mk]

private lemma station_on_pool (W : WorkshopV D s) (i : pIndex u)
    (B : letI := D.nf; HMatrix (StationV u D.n s i) (StationV u D.n s i) D.K) :
    OnPort W.pool (JetsExt.mount (W.station i) B) := by
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  exact JetsExt.onPort_larger (JetsExt.mount_on (W.station i) B)

private lemma fm_side (W : WorkshopV D s) (l : LayoutV u M)
    (S : SwitchV D.arena M) {c : ℝ} {B : FOp D s} (hb : FM (D := D) (s := s) c B) :
    Plain D.n W.pool (JetsExt.mount (W.station none) B) ∧
      WorkshopV_turn W l S none (JetsExt.mount (W.station none) B) =
        JetsExt.mount (W.station none) B := by
  letI : HIdx (StationV u D.n s none) := hidxStation u D.n s none
  obtain ⟨st, jv, hj, mv, hB, hsc⟩ := hb
  have hAt := station_tok_g u D.n s none hj
  have ha_eq : hnatToReal (pJ u D.n s none) * std c = germ st (fun r => (jv r : ℝ) * c) := by
    rw [hj, hnatToReal, hyMap_germ, show std c = germ st (fun _ => c) from (germ_const st c).symm,
      germ_mul]
  have htag : JetsExt.HTag B (hnatToReal (pJ u D.n s none) * std c) := by
    refine ⟨st, _, mv, fun r => (jv r : ℝ) * c, hAt, hB, ha_eq, hsc.mono fun r hr => hr.tag⟩
  have hsz : Grow 2 (hnatToReal (pJ u D.n s none) * std c) (hnatToReal D.n) := by
    have h0 := (pJ_sized (D := D) W.pos none).2.2.2
    have hnn : 0 ≤ hnatToReal (pJ u D.n s none) := by
      rw [hj, hnatToReal, hyMap_germ,
        show (0 : Hy ℝ) = germ st (fun _ => (0 : ℝ)) from (germ_const st 0).symm]
      exact germ_le_iff.mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    have hnp := cast_pos (Fits.large (S := D.S) (n := D.n))
    obtain ⟨mc, hmc⟩ := exists_nat_gt (2 * pJScale u s none * |c|)
    refine ⟨mc, ?_⟩
    have h2 : max (2 : Hy ℝ) |(2 : Hy ℝ)| = 2 := by
      have hp : (0 : Hy ℝ) ≤ 2 := by exact_mod_cast (show (0 : ℝ) ≤ 2 by norm_num)
      rw [abs_of_nonneg hp, max_eq_right le_rfl]
    rw [h2, abs_mul, abs_of_nonneg hnn, abs_of_pos hnp]
    have habs : |std c| = std |c| := by
      rcases le_total 0 c with hc | hc
      · rw [abs_of_nonneg hc, abs_of_nonneg (std_zero ▸ std_strictMono.monotone hc)]
      · rw [abs_of_nonpos hc, abs_of_nonpos (std_zero ▸ std_strictMono.monotone hc), std_neg]
    have hscale : std (2 * pJScale u s none) * |std c| ≤ (2 : Hy ℝ) ^ mc := by
      rw [habs, ← std_mul, ← std_two, ← std_pow]
      exact std_strictMono.monotone (hmc.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := mc)).le))
    calc hnatToReal (pJ u D.n s none) * |std c|
        ≤ (hnatToReal D.n * std (2 * pJScale u s none)) * |std c| :=
          mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
      _ = (std (2 * pJScale u s none) * |std c|) * hnatToReal D.n := by ring
      _ ≤ (2 : Hy ℝ) ^ mc * hnatToReal D.n := mul_le_mul_of_nonneg_right hscale hnp.le
  obtain ⟨ru, fA, dA, hfA, hdA⟩ := hidx_pay_of_tok' hAt
  have hunit_ev : ∀ᶠ r in base ru.stage, letI := fA r; letI := dA r; IsUnit (mv (ru r)) :=
    ((eventually_reidx_iff ru _).mpr hsc).mono fun r hr =>
      scaling_unit_indep hr
  have hp := WorkshopV_mount_plain W (W.station none) htag
    ⟨ru.stage, fun r => CoordV u (pLvl u none) (jv (ru r)), fA, dA, fun r => mv (ru r),
      hAt.trans (g_reidx ru _).symm, hfA, hdA, hB.trans (pay_reidx ru _).symm, hunit_ev⟩ hsz
  refine ⟨⟨station_on_pool W none B, hp.pure, hp.rat, hp.unit⟩,
    WorkshopV_turn_fixed W l S none (JetsExt.mount_pure (W.station none) B) fun x y g hne => ?_⟩
  have hBne : B (W.station none x) (W.station none y) ≠ 0 := by
    intro hz; exact hne ((JetsExt.mount_coeff hne).trans hz)
  obtain ⟨rx, ax0, hax0⟩ := exists_pay ((tok_payload (W.station none x)).trans hAt)
  obtain ⟨ry, ay0, hay0⟩ :=
    exists_pay ((tok_payload (W.station none y)).trans (hAt.trans (g_reidx rx _).symm))
  let rw_r := rx.comp ry
  let w := rw_r.stage
  let ax := fun r => ax0 (ry r)
  let ay := fun r => ay0 r
  have hax : payload (W.station none x) = pay w ax := hax0.symm.trans (pay_reidx ry ax0).symm
  have hay : payload (W.station none y) = pay w ay := hay0.symm
  have hval := hmat_entry_pay (hAt.trans (g_reidx rw_r _).symm)
    (hB.trans (pay_reidx rw_r mv).symm) hax hay
  have hne_ev : ∀ᶠ r in base w, mv (rw_r r) (ax r) (ay r) ≠ 0 := by
    by_contra hnot
    have hez : ∀ᶠ r in base w, mv (rw_r r) (ax r) (ay r) = 0 :=
      ((Ultrafilter.eventually_or (f := uf.map (trim w))).mp
        (Eventually.of_forall fun r => Classical.em _)).resolve_right hnot
    exact hBne (hval.trans (by
      rw [show (0 : Hy D.K) = germ w (fun _ => 0) from (germ_const w 0).symm]
      exact germ_eq_iff.mpr hez))
  have heq_ev : ∀ᶠ r in base w, (ax r).1 = (ay r).1 :=
    (((eventually_reidx_iff rw_r _).mpr hsc).and hne_ev).mono fun r ⟨hr, hn⟩ =>
      congrArg Prod.fst (by_contra fun ne => hn (hr.diag ne))
  have hjw := hj.trans (germ_reidx rw_r jv).symm
  rw [station_fst_germ none hjw hax, station_fst_germ none hjw hay]
  exact germ_eq_iff.mpr heq_ev

private lemma dist_shaft_eq (F : Raw.Factory D.arena) (t : pΓ u)
    {st : Stage} {jv : Sample → ℕ}
    (hj : pJ u D.n s none = germ st jv)
    (Lv Rv : ∀ r, Matrix (CoordV u (pLvl u none) (jv r)) (CoordV u (pLvl u none) (jv r)) D.K)
    (heq : ∀ r, (F.table none).stem (FactoryExt.tor F none t) (jv r) =
      Lv r * F.arch.tor (pLvl u none) (jv r) t * Rv r)
    {L T R : FOp D s}
    (hL : payload L = pay st Lv)
    (hT : payload T = pay st (fun r => F.arch.tor (pLvl u none) (jv r) t))
    (hR : payload R = pay st Rv) :
    WorkshopV_shaft F none (FactoryExt.tor F none t) = L * T * R := by
  letI : HIdx (StationV u D.n s none) := hidxStation u D.n s none
  have hAt := station_tok_g u D.n s none hj
  obtain ⟨ru, fA, dA, hfA, hdA⟩ := hidx_pay_of_tok' hAt
  have hAt' := hAt.trans (g_reidx ru _).symm
  have hm1 := hmat_mul_pay' (M := L) (N := T) hAt' hfA hdA
    (hL.trans (pay_reidx ru _).symm) (hT.trans (pay_reidx ru _).symm)
  have hm2 := hmat_mul_pay' (M := L * T) (N := R) hAt' hfA hdA hm1
    (hR.trans (pay_reidx ru _).symm)
  have hp_sh := (WorkshopV_shaft_pay_eq F none (FactoryExt.tor F none t) hj).trans
    (pay_reidx ru _).symm
  exact (HMatrix (StationV u D.n s none) (StationV u D.n s none) D.K).store.injective
    (Subtype.ext (by
      change payload _ = payload _
      rw [hp_sh, hm2]
      refine geq.mpr (Eventually.of_forall fun r => ?_)
      dsimp only
      refine congrArg (fun m => (⟨Matrix (CoordV u (pLvl u none) (jv (ru r)))
        (CoordV u (pLvl u none) (jv (ru r))) D.K, m⟩ : NSA.GermKit.D.{0})) ?_
      have hmul_eq := mat_mul3_eq_indep' (fA r)
        (instFintypeProd (pGrid u (pLvl u none)) (PadV u.dim (jv (ru r))))
        (dA r) inferInstance
        (Lv (ru r)) (F.arch.tor (pLvl u none) (jv (ru r)) t) (Rv (ru r))
      exact (heq (ru r)).trans hmul_eq.symm))

private lemma torOp_eq_mount (W : WorkshopV D s) (J : ArchKitV D.arena) (t : pΓ u)
    {st : Stage} {jv : Sample → ℕ} (hj : pJ u D.n s none = germ st jv)
    {T : FOp D s} (hT : payload T = pay st (fun r => J.tor (pLvl u none) (jv r) t)) :
    Op.inflate (W.station none) (J.torOp (pLvl u none) (pJ u D.n s none) t) =
      JetsExt.mount (W.station none) T := by
  letI : HIdx (StationV u D.n s none) := hidxStation u D.n s none
  rw [JetsExt.mount_apply]
  refine congrArg (Op.inflate (W.station none)) ?_
  let sj := g_surj ℕ (germEquiv ℕ (pJ u D.n s none))
  let s1 := sj.choose; let jv1 := sj.choose_spec.choose
  have hj1 : GermKit.g s1 jv1 = germEquiv ℕ (pJ u D.n s none) := sj.choose_spec.choose_spec
  have hj1' : pJ u D.n s none = germ s1 jv1 :=
    (germEquiv ℕ).injective (hj1.symm.trans (by simp [germ]))
  have hM1 : (HMatrix (StationV u D.n s none) (StationV u D.n s none) D.K).token =
      GermKit.g s1 (fun r => Matrix (CoordV u (pLvl u none) (jv1 r))
        (CoordV u (pLvl u none) (jv1 r)) D.K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, station_tok_g u D.n s none hj1']; rfl
  have hL : payload (fromPayload (HMatrix (HCoordV u (pLvl u none) (pJ u D.n s none))
      (HCoordV u (pLvl u none) (pJ u D.n s none)) D.K)
      (pay s1 (fun r => J.tor (pLvl u none) (jv1 r) t))
      ((tok_pay ..).trans hM1.symm)) =
      pay s1 (fun r => J.tor (pLvl u none) (jv1 r) t) := payload_fromPayload' _ _
  let w := s1.joint st
  let q0 : Reidx s1 := Reidx.grow (k := w) (Stage.le_joint_left ..)
  let q1 : Reidx st := Reidx.grow (k := w) (Stage.le_joint_right ..)
  have ej : ∀ᶠ r in base w, jv1 (q0 r) = jv (q1 r) :=
    germ_eq_iff.mp ((germ_reidx q0 jv1).trans (hj1'.symm.trans (hj.trans (germ_reidx q1 jv).symm)))
  refine congrArg (Op.ofMatrix (G := Gate)) ((HMatrix (StationV u D.n s none)
    (StationV u D.n s none) D.K).store.injective (Subtype.ext ?_))
  change payload _ = payload T
  rw [hL, hT, ← pay_reidx q0, ← pay_reidx q1]
  apply geq.mpr
  refine ej.mono fun r e1 => ?_
  dsimp only
  generalize jv1 (q0 r) = j1 at e1 ⊢; generalize jv (q1 r) = j2 at e1 ⊢
  subst e1; rfl

lemma WorkshopV_drag_distinguished (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) (t : pΓ u) :
    ∃ P Q, Plain D.n W.pool P ∧ Plain D.n W.pool Q ∧
      WorkshopV_drag W F l S none t =
        P * (Op.gate (l.shift (fun m => -(S.β none m • t))) *
          W.testF F.arch l (S.β none) t) * Q := by
  letI : HIdx (StationV u D.n s none) := hidxStation u D.n s none
  have ht_pos : 0 < u.t := by
    by_contra h0; push Not at h0
    have hz : u.base.t = 0 := Nat.eq_zero_of_le_zero h0
    have h1 := u.y_small
    rw [hz, Nat.cast_zero, Real.zero_rpow (by norm_num)] at h1
    linarith [u.y_big, Real.exp_pos (1e100 : ℝ)]
  have hlt : pLvl u none < u.D := by
    change u.r ^ 5 < 2 ^ (100 * Param.B * (u.t * (1 + u.dim)))
    have hr : u.r = 2 ^ u.t := rfl
    rw [hr, ← pow_mul]
    apply Nat.pow_lt_pow_right (by norm_num)
    have h5 : 5 < 100 * Param.B * (1 + u.dim) := by
      change 5 < 100 * 200000000 * (1 + u.dim); omega
    calc u.t * 5 < u.t * (100 * Param.B * (1 + u.dim)) := Nat.mul_lt_mul_of_pos_left h5 ht_pos
      _ = 100 * Param.B * (u.t * (1 + u.dim)) := by ring
  obtain ⟨c, h⟩ := (F.calibrated none).tor hlt
  obtain ⟨sj, jv0, hj0, hlate⟩ := WorkshopV_late W none h
  obtain ⟨rj, _, hgood⟩ := reindex_of_eventually (p := fun k => _) hlate
  let st := rj.stage
  let jv := fun r => jv0 (rj r)
  have hj : pJ u D.n s none = germ st jv := hj0.trans (germ_reidx rj jv0).symm
  choose Lv Rv hL_sc hR_sc heq using fun r => hgood r t
  have hAt := station_tok_g u D.n s none hj
  have hM : (HMatrix (StationV u D.n s none) (StationV u D.n s none) D.K).token =
      GermKit.g st (fun r => Matrix (CoordV u (pLvl u none) (jv r))
        (CoordV u (pLvl u none) (jv r)) D.K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, hAt]; rfl
  let L : FOp D s := fromPayload _ (pay st Lv) ((tok_pay ..).trans hM.symm)
  let R : FOp D s := fromPayload _ (pay st Rv) ((tok_pay ..).trans hM.symm)
  let T : FOp D s := fromPayload _ (pay st (fun r => F.arch.tor (pLvl u none) (jv r) t))
    ((tok_pay ..).trans hM.symm)
  have hL : FM c L := ⟨st, jv, hj, Lv, payload_fromPayload' _ _, Eventually.of_forall hL_sc⟩
  have hR : FM c R := ⟨st, jv, hj, Rv, payload_fromPayload' _ _, Eventually.of_forall hR_sc⟩
  obtain ⟨sl, tl⟩ := fm_side W l S hL
  obtain ⟨sr, tr⟩ := fm_side W l S hR
  refine ⟨JetsExt.mount (W.station none) L, JetsExt.mount (W.station none) R, sl, sr, ?_⟩
  rw [WorkshopV_drag, ← (WorkshopV_shift_term W F l S ..).eq,
    (OpAlg.pure_commute_gate sl.pure _).left_comm, mul_assoc]
  congr 1
  rw [← tl, ← tr, ← WorkshopV_turn_testF W F.arch l S t, ← WorkshopV_turn_raw,
    ← map_mul, ← map_mul]
  have hT_eq := torOp_eq_mount W F.arch t hj (T := T) (payload_fromPayload' _ _)
  rw [hT_eq, WorkshopV_raw_center W F none (FactoryExt.site_t F none t)]
  have hsh := dist_shaft_eq F t hj Lv Rv heq (L := L) (T := T) (R := R)
    (payload_fromPayload' _ _) (payload_fromPayload' _ _) (payload_fromPayload' _ _)
  rw [hsh, JetsExt.mount_apply, JetsExt.mount_apply, JetsExt.mount_apply,
    JetsExt.mount_apply, ← OpAlg.inflate_mul, ← OpAlg.inflate_mul,
    ← OpAlg.ofMatrix_mul, ← OpAlg.ofMatrix_mul]

/-! ## `Protect`: torsion endpoint at an ordinary station -/

def WorkshopV_bare (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (i : Fin (pCap u)) (t : pΓ u) : D.script.R :=
  WorkshopV_raw W F (some i) (FactoryExt.tor F (some i) t) (FactoryExt.quiet F (some i))

private abbrev OOp (D : ActDataV u) (s : ℝ) (i : Fin (pCap u)) :=
  letI := D.nf; HMatrix (StationV u D.n s (some i)) (StationV u D.n s (some i)) D.K

private lemma rank_diag_card_le {α : Type} {K : Amb}
    (f1 f2 : Fintype α) (d1 d2 : DecidableEq α)
    (bad : Finset α) {ε : ℝ}
    (hb : (bad.card : ℝ) ≤ ε * (letI := f1; (Fintype.card α : ℝ))) :
    (letI := f2; letI := d2; ((Matrix.diagonal (fun x => if x ∈ bad then (1 : K) else 0)).rank : ℝ)) ≤
      ε * (letI := f2; (Fintype.card α : ℝ)) := by
  cases Subsingleton.elim f1 f2; cases Subsingleton.elim d1 d2
  letI := f1; letI := d1
  rw [Matrix.rank_diagonal]
  have hcard : Fintype.card {x // (if x ∈ bad then (1 : K) else 0) ≠ 0} = bad.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by
      by_cases hx : x ∈ bad <;> simp [hx])
  rw [hcard]; exact hb

private lemma cleared_exists (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (i : Fin (pCap u)) (t : pΓ u) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : OOp D s i, JetsExt.HTag E 0 ∧ short ε (1 - E) ∧
      ∃ (st : Stage) (jv : Sample → ℕ),
        pJ u D.n s (some i) = germ st jv ∧
        ∃ ev : ∀ r, Matrix (CoordV u (pLvl u (some i)) (jv r))
          (CoordV u (pLvl u (some i)) (jv r)) D.K,
          payload E = pay st ev ∧
          ∀ᶠ r in base st, (ev r).IsDiag ∧
            ∀ x y, ((F.table (some i)).stem (FactoryExt.tor F (some i) t) (jv r) * ev r) x y ≠ 0 →
              y.1.val = x.1.val + (D.arena.iso t).val := by
  letI : HIdx (StationV u D.n s (some i)) := hidxStation u D.n s (some i)
  have hj_ev := WorkshopV_late W (some i) (RawExt.Table_endpoint (F.table (some i)) rfl hε)
  obtain ⟨st, jv, hj, hlate⟩ := hj_ev
  obtain ⟨rj, _, hgood⟩ := reindex_of_eventually (p := fun k => _) hlate
  let st' := rj.stage
  let jv' := fun r => jv (rj r)
  have hj' : pJ u D.n s (some i) = germ st' jv' := hj.trans (germ_reidx rj jv).symm
  let st := st'; let jv := jv'; have hj := hj'
  choose bad hbad hstep using hgood
  let ev : ∀ r, Matrix (CoordV u (pLvl u (some i)) (jv r))
      (CoordV u (pLvl u (some i)) (jv r)) D.K :=
    fun r => Matrix.diagonal (fun x => if x ∈ bad r then 0 else 1)
  have hAt := station_tok_g u D.n s (some i) hj
  have hM : (HMatrix (StationV u D.n s (some i)) (StationV u D.n s (some i)) D.K).token =
      GermKit.g st (fun r => Matrix (CoordV u (pLvl u (some i)) (jv r))
        (CoordV u (pLvl u (some i)) (jv r)) D.K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, hAt]; rfl
  let E : OOp D s i := fromPayload _ (pay st ev) ((tok_pay ..).trans hM.symm)
  have hE_pay : payload E = pay st ev := payload_fromPayload' _ _
  have htag : JetsExt.HTag E 0 :=
    ⟨st, _, ev, fun _ => 0, hAt, hE_pay, (germ_const st 0).symm,
      Eventually.of_forall fun r => ⟨fun _ => 0, Gr.wf_zero, fun _ => le_rfl,
        le_of_eq (map_zero asum), fun w x y => by
        rw [show ev r x y = Matrix.diagonal (fun x => if x ∈ bad r then 0 else 1) x y from rfl,
          Matrix.diagonal_apply]
        split_ifs <;> simp⟩⟩
  have hsh : short ε (1 - E) := by
    obtain ⟨ru, fA, dA, hfA, hdA⟩ := hidx_pay_of_tok' hAt
    have hAt' := hAt.trans (g_reidx ru _).symm
    have h1_pay := hmat_one_pay (R := D.K) hAt' hdA
    have hsub_pay : payload ((1 : OOp D s i) - E) = pay ru.stage (fun r => 1 - ev (ru r)) :=
      (hmat_sub_pay hAt' h1_pay (hE_pay.trans (pay_reidx ru _).symm)).trans
        (geq.mpr (Eventually.of_forall fun r => by dsimp only))
    refine ⟨ru.stage, fun r => CoordV u (pLvl u (some i)) (jv (ru r)), fA, dA,
      fun r => 1 - ev (ru r), hAt', hfA, hdA, hsub_pay, Eventually.of_forall fun r => ?_⟩
    have hdiag : (1 - ev (ru r) : Matrix (CoordV u (pLvl u (some i)) (jv (ru r))) _ D.K) =
        Matrix.diagonal (fun x => if x ∈ bad (ru r) then 1 else 0) := by
      ext x y
      simp only [Matrix.sub_apply, Matrix.one_apply, ev, Matrix.diagonal_apply]
      split_ifs <;> simp
    dsimp only; rw [hdiag]
    exact rank_diag_card_le (instFintypeProd (pGrid u (pLvl u (some i))) (PadV u.dim (jv (ru r))))
      (fA r) inferInstance (dA r) (bad (ru r)) (hbad (ru r))
  refine ⟨E, htag, hsh, st, jv, hj, ev, hE_pay, Eventually.of_forall fun r => ?_⟩
  refine ⟨Matrix.isDiag_diagonal _, fun x y hne => ?_⟩
  rw [Matrix.mul_diagonal] at hne
  split at hne
  · exact (hne (mul_zero _)).elim
  · exact hstep r t x y ‹_› (left_ne_zero_of_mul hne)

lemma WorkshopV_bare_plain (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (i : Fin (pCap u)) (t : pΓ u) :
    Plain D.n (W.station (some i)) (WorkshopV_bare W F i t) :=
  let h := FactoryExt.site_t F (some i) t
  ⟨WorkshopV_raw_station W F (some i) h, WorkshopV_raw_pure W F ..,
    WorkshopV_raw_rat W F (some i) h _, WorkshopV_raw_unit W F (some i) _ h⟩

lemma WorkshopV_drag_rat (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) (j : pIndex u) (t : pΓ u) :
    Op.Rat D.n (WorkshopV_drag W F l S j t) :=
  OpAlg.Rat.mul (WorkshopV_term_rat W F l S j (FactoryExt.site_t F j t) _)
    (OpAlg.Good.rat (OpAlg.good_gate _))

lemma WorkshopV_drag_on (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) (i : Fin (pCap u)) (t : pΓ u) :
    OnPort (W.station (some i)) (WorkshopV_drag W F l S (some i) t) := by
  letI : HIdx (StationV u D.n s (some i)) := hidxStation u D.n s (some i)
  rw [WorkshopV_drag, WorkshopV_term, WorkshopV_bend_inv_eq]
  exact JetsExt.onPort_mul
    (JetsExt.onPort_mul
      (JetsExt.onPort_mul ⟨_, rfl⟩ (WorkshopV_bare_plain W F i t).onPort)
      (WorkshopV_bend_station W l S (some i)))
    (JetsExt.onPort_gate _)

lemma WorkshopV_drag_protected (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) (i : Fin (pCap u)) (t : pΓ u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : D.script.R, OnPort (W.station (some i)) P ∧ P.Pure ∧ P.Rat D.n ∧
      (1 - P).rank ≤ ε ∧
      WorkshopV_drag W F l S (some i) t * P = WorkshopV_bare W F i t * P := by
  letI : HIdx (StationV u D.n s (some i)) := hidxStation u D.n s (some i)
  obtain ⟨E, ht, hs, st, jv, hj, ev, hE_pay, hclr⟩ := cleared_exists W F i t hε
  let P := JetsExt.mount (W.station (some i)) E
  have pure : P.Pure := JetsExt.mount_pure (W.station (some i)) E
  have hAt := station_tok_g u D.n s (some i) hj
  refine ⟨P, JetsExt.mount_on (W.station (some i)) E, pure,
    JetsExt.hTag_rat ht ⟨0, by simp⟩ (W.station (some i)), ?_, ?_⟩
  · have hsub : 1 - P = JetsExt.mount (W.station (some i)) (1 - E) := by
      change 1 - Op.inflate (W.station (some i)) (Op.ofMatrix (G := Gate) E) =
        Op.inflate (W.station (some i)) (Op.ofMatrix (G := Gate) (1 - E))
      rw [OpAlg.ofMatrix_sub, OpAlg.ofMatrix_one, OpAlg.inflate_sub, OpAlg.inflate_one]
    rw [hsub]
    exact WorkshopV_mount_rank W (W.station (some i)) hs hε.le
  have fix : WorkshopV_turn W l S (some i) P = P := by
    refine WorkshopV_turn_fixed W l S (some i) pure fun x y g hne => ?_
    have hEne : E (W.station (some i) x) (W.station (some i) y) ≠ 0 := by
      intro hz; exact hne ((JetsExt.mount_coeff hne).trans hz)
    obtain ⟨rx, ax0, hax0⟩ := exists_pay ((tok_payload (W.station (some i) x)).trans hAt)
    obtain ⟨ry, ay0, hay0⟩ :=
      exists_pay ((tok_payload (W.station (some i) y)).trans (hAt.trans (g_reidx rx _).symm))
    let rw_r := rx.comp ry
    let w := rw_r.stage
    let ax := fun r => ax0 (ry r)
    let ay := fun r => ay0 r
    have hax : payload (W.station (some i) x) = pay w ax := hax0.symm.trans (pay_reidx ry ax0).symm
    have hay : payload (W.station (some i) y) = pay w ay := hay0.symm
    have hval := hmat_entry_pay (hAt.trans (g_reidx rw_r _).symm)
      (hE_pay.trans (pay_reidx rw_r ev).symm) hax hay
    have hne_ev : ∀ᶠ r in base w, ev (rw_r r) (ax r) (ay r) ≠ 0 := by
      by_contra hnot
      have hez : ∀ᶠ r in base w, ev (rw_r r) (ax r) (ay r) = 0 :=
        ((Ultrafilter.eventually_or (f := uf.map (trim w))).mp
          (Eventually.of_forall fun r => Classical.em _)).resolve_right hnot
      exact hEne (hval.trans (by
        rw [show (0 : Hy D.K) = germ w (fun _ => 0) from (germ_const w 0).symm]
        exact germ_eq_iff.mpr hez))
    have heq_ev : ∀ᶠ r in base w, (ax r).1 = (ay r).1 :=
      (((eventually_reidx_iff rw_r _).mpr hclr).and hne_ev).mono fun r ⟨⟨hd, _⟩, hn⟩ =>
        congrArg Prod.fst (by_contra fun h => hn (hd h))
    have hjw := hj.trans (germ_reidx rw_r jv).symm
    rw [station_fst_germ (some i) hjw hax, station_fst_germ (some i) hjw hay]
    exact germ_eq_iff.mpr heq_ev
  let f := fun m => S.β (some i) m • t
  have twist : WorkshopV_turn W l S (some i) (WorkshopV_bare W F i t * P) =
      WorkshopV_bare W F i t * P * Op.gate (l.shift f) := by
    refine WorkshopV_turn_shift W l S (some i)
      (OpAlg.pure_mul (WorkshopV_bare_plain W F i t).pure pure) (l.shift f) fun x y g hne => ?_
    have hBE : WorkshopV_bare W F i t * P =
        JetsExt.mount (W.station (some i))
          (WorkshopV_shaft F (some i) (FactoryExt.tor F (some i) t) * E) := by
      rw [WorkshopV_bare, WorkshopV_raw_center W F (some i) (FactoryExt.site_t F (some i) t)]
      change Op.inflate (W.station (some i))
          (Op.ofMatrix (G := Gate) (WorkshopV_shaft F (some i) (FactoryExt.tor F (some i) t))) *
        Op.inflate (W.station (some i)) (Op.ofMatrix (G := Gate) E) =
        Op.inflate (W.station (some i))
          (Op.ofMatrix (G := Gate) (WorkshopV_shaft F (some i) (FactoryExt.tor F (some i) t) * E))
      rw [← OpAlg.inflate_mul, ← OpAlg.ofMatrix_mul]
    rw [hBE] at hne
    have hBne : ((WorkshopV_shaft F (some i) (FactoryExt.tor F (some i) t) * E) : OOp D s i)
        (W.station (some i) x) (W.station (some i) y) ≠ 0 := by
      intro hz; exact hne ((JetsExt.mount_coeff hne).trans hz)
    have hsh_pay := WorkshopV_shaft_pay_eq F (some i) (FactoryExt.tor F (some i) t) hj
    obtain ⟨ru, fA, dA, hfA, hdA⟩ := hidx_pay_of_tok' hAt
    have hAt' := hAt.trans (g_reidx ru _).symm
    obtain ⟨rx, ax0, hax0⟩ := exists_pay ((tok_payload (W.station (some i) x)).trans hAt')
    obtain ⟨ry, ay0, hay0⟩ :=
      exists_pay ((tok_payload (W.station (some i) y)).trans (hAt'.trans (g_reidx rx _).symm))
    let rw_r := rx.comp ry
    let rr := ru.comp rw_r
    let w := rw_r.stage
    let ax := fun r => ax0 (ry r)
    let ay := fun r => ay0 r
    have hax : payload (W.station (some i) x) = pay w ax := hax0.symm.trans (pay_reidx ry ax0).symm
    have hay : payload (W.station (some i) y) = pay w ay := hay0.symm
    have hjw := hj.trans (germ_reidx rr jv).symm
    have hStw := station_tok_g u D.n s (some i) hjw
    have hmul_p : payload (WorkshopV_shaft F (some i) (FactoryExt.tor F (some i) t) * E) =
        pay w (fun r => (F.table (some i)).stem (FactoryExt.tor F (some i) t) (jv (rr r)) *
          ev (rr r)) := by
      have hm := hmat_mul_pay' hAt' hfA hdA
        (hsh_pay.trans (pay_reidx ru _).symm) (hE_pay.trans (pay_reidx ru _).symm)
      have hms : payload (WorkshopV_shaft F (some i) (FactoryExt.tor F (some i) t) * E) =
          pay ru.stage (fun r =>
            letI := instFintypeProd (pGrid u (pLvl u (some i))) (PadV u.dim (jv (ru r)))
            (F.table (some i)).stem (FactoryExt.tor F (some i) t) (jv (ru r)) * ev (ru r)) :=
        hm.trans (geq.mpr (Eventually.of_forall fun r => by
          dsimp only
          have hconv : ∀ {α K : Type} [Semiring K] (f1 f2 : Fintype α) (X1 X2 : Matrix α α K),
              (letI := f1; X1 * X2) = (letI := f2; X1 * X2) := by
            intro _ _ _ f1 f2 _ _; cases Subsingleton.elim f1 f2; rfl
          exact congrArg (fun m => (⟨_, m⟩ : NSA.GermKit.D.{0}))
            (hconv (fA r) (instFintypeProd (pGrid u (pLvl u (some i))) (PadV u.dim (jv (ru r))))
              ((F.table (some i)).stem (FactoryExt.tor F (some i) t) (jv (ru r))) (ev (ru r)))))
      exact hms.trans (pay_reidx rw_r (fun r =>
        letI := instFintypeProd (pGrid u (pLvl u (some i))) (PadV u.dim (jv (ru r)))
        (F.table (some i)).stem (FactoryExt.tor F (some i) t) (jv (ru r)) * ev (ru r))).symm
    have hval := hmat_entry_pay hStw hmul_p hax hay
    have hne_ev : ∀ᶠ r in base w,
        ((F.table (some i)).stem (FactoryExt.tor F (some i) t) (jv (rr r)) * ev (rr r))
          (ax r) (ay r) ≠ 0 := by
      by_contra hnot
      have hez : ∀ᶠ r in base w,
          ((F.table (some i)).stem (FactoryExt.tor F (some i) t) (jv (rr r)) * ev (rr r))
            (ax r) (ay r) = 0 :=
        ((Ultrafilter.eventually_or (f := uf.map (trim w))).mp
          (Eventually.of_forall fun r => Classical.em _)).resolve_right hnot
      have h0 : (germ w fun k =>
          ((F.table (some i)).stem (FactoryExt.tor F (some i) t) (jv (rr k)) * ev (rr k))
            (ax k) (ay k)) = (0 : Hy D.K) := by
        rw [show (0 : Hy D.K) = germ w (fun _ => (0 : D.K)) from (germ_const w 0).symm]
        exact germ_eq_iff.mpr hez
      exact hBne (hval.trans h0)
    refine ⟨w, fun r => (ax r).1, fun r => (ay r).1,
      station_fst_germ (some i) hjw hax, station_fst_germ (some i) hjw hay, ?_⟩
    exact (((eventually_reidx_iff rr _).mpr hclr).and hne_ev).mono fun r ⟨⟨_, hst⟩, hn⟩ => by
      let k := GridV.inc (dim := u.dim) (pLvl_dvd u (some i))
      have e : k (ay r).1 = k (ax r).1 + D.arena.iso t := Subtype.ext (hst _ _ hn)
      change gatesV D.arena l (pLvl_dvd u (some i)) (S.β (some i)) (ay r).1 =
        gatesV D.arena l (pLvl_dvd u (some i)) (S.β (some i)) (ax r).1 * l.shift f
      rw [gatesV, gatesV, e, ← LayoutV_shift_add (K := D.K)]
      refine congrArg l.shift (funext fun m => ?_)
      rw [map_add, AddEquiv.symm_apply_apply, smul_add]; rfl
  rw [map_mul, WorkshopV_bare, WorkshopV_turn_raw, fix] at twist
  rw [WorkshopV_drag, (OpAlg.pure_commute_gate pure _).symm.right_comm, twist, mul_assoc, ← OpAlg.gate_mul,
    ← LayoutV_shift_add (K := D.K),
    show (fun m => S.β (some i) m • t) + (fun m => -(S.β (some i) m • t)) = 0 from
      funext fun m => add_neg_cancel _,
    LayoutV_shift_zero (K := D.K), OpAlg.gate_one, mul_one]
  rfl

/-! ## `Finish`: torsion endpoint assembly -/

private lemma rank_gap_mul {A : Obj.{0}} [HIdx A] {K : Type} [Field K]
    {X Y : Op A K Gate} (hx : X.Pure) (hy : Y.Pure) :
    (1 - X * Y).rank ≤ (1 - X).rank + (1 - Y).rank := by
  rw [show 1 - X * Y = (1 - X) + X * (1 - Y) by simp [mul_sub]]
  exact (OpAlg.rank_add_le _ _).trans
    (add_le_add le_rfl (OpAlg.pure_rank_mul_le_right hx (OpAlg.pure_sub OpAlg.pure_one hy)))

private lemma rank_gap {A : Obj.{0}} [HIdx A] {K : Type} [Field K]
    {ι : Type} (L : List ι) {f : ι → Op A K Gate} (hp : ∀ i, (f i).Pure)
    {ε : ℝ} (h : ∀ i, (1 - f i).rank ≤ ε) :
    (1 - OpAlg.run L f).rank ≤ (L.length : ℝ) * ε := by
  induction L with
  | nil => simpa [OpAlg.run] using (OpAlg.rank_empty (S := A) (K := K) (G := Gate))
  | cons i L ih =>
    rw [OpAlg.run_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      show ((L.length : ℝ) + 1) * ε = ε + (L.length : ℝ) * ε by ring]
    exact (rank_gap_mul (hp i) (OpAlg.run_closed OpAlg.pure_one OpAlg.pure_mul hp)).trans
      (add_le_add (h i) ih)

private lemma ordinary_core (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) (t : Fin (pCap u) → pΓ u)
    (ε : ℝ) (hε : 0 < ε) (hε_le : (pCap u : ℝ) * ε ≤ tinyV u) :
    ∃ R, Plain D.n W.pool R ∧ Low D.n (tinyV u)
      (OpAlg.run (List.finRange (pCap u)) (fun i => WorkshopV_drag W F l S (some i) (t i)) - R) := by
  let L := List.finRange (pCap u)
  let x i := WorkshopV_drag W F l S (some i) (t i)
  let y i := WorkshopV_bare W F i (t i)
  have hL : L.Nodup := List.nodup_finRange _
  have hy i := WorkshopV_bare_plain W F i (t i)
  have py : Plain D.n W.pool (OpAlg.run L y) :=
    OpAlg.run_closed ⟨JetsExt.onPort_one, OpAlg.pure_one, OpAlg.rat_one, isUnit_one⟩
      (fun h1 h2 => ⟨JetsExt.onPort_mul h1.onPort h2.onPort, OpAlg.pure_mul h1.pure h2.pure,
        OpAlg.Rat.mul h1.rat h2.rat, h1.unit.mul h2.unit⟩)
      (fun i => ⟨JetsExt.onPort_larger (hy i).onPort, (hy i).pure, (hy i).rat, (hy i).unit⟩)
  have hex := fun i : Fin (pCap u) => WorkshopV_drag_protected W F l S i (t i) hε
  let p i := (hex i).choose
  have hon i := (hex i).choose_spec.1
  have hp i := (hex i).choose_spec.2.1
  have hr i := (hex i).choose_spec.2.2.1
  have hk i := (hex i).choose_spec.2.2.2.1
  have eq i := (hex i).choose_spec.2.2.2.2
  have hxp : ∀ i j, i ≠ j → Commute (x i) (p j) := fun i j h => by
    have hne : (some j : pIndex u) ≠ some i := fun he => h (Option.some.inj he.symm)
    exact (JetsExt.onPort_commute (hon j) (hp j) (WorkshopV_drag_on W F l S i (t i))
      (WorkshopV_orth_station W hne)).symm
  have hyp : ∀ i j, i ≠ j → Commute (y i) (p j) := fun i j h => by
    have hne : (some j : pIndex u) ≠ some i := fun he => h (Option.some.inj he.symm)
    exact (JetsExt.onPort_commute (hon j) (hp j) (hy i).onPort
      (WorkshopV_orth_station W hne)).symm
  have e : OpAlg.run L x * OpAlg.run L p = OpAlg.run L y * OpAlg.run L p := by
    rw [← OpAlg.run_mul hL hxp, ← OpAlg.run_mul hL hyp]
    exact OpAlg.run_congr fun i _ => eq i
  have hx : Op.Rat D.n (OpAlg.run L x) :=
    OpAlg.run_closed OpAlg.rat_one OpAlg.Rat.mul (fun i => WorkshopV_drag_rat W F l S (some i) (t i))
  refine ⟨OpAlg.run L y, py, OpAlg.run L x - OpAlg.run L y, 1 - OpAlg.run L p, 1,
    OpAlg.Rat.sub hx py.rat,
    OpAlg.Rat.sub OpAlg.rat_one (OpAlg.run_closed OpAlg.rat_one OpAlg.Rat.mul hr),
    OpAlg.rat_one,
    OpAlg.pure_sub OpAlg.pure_one (OpAlg.run_closed OpAlg.pure_one OpAlg.pure_mul hp), ?_, ?_⟩
  · refine (rank_gap L hp hk).trans ?_
    unfold L
    rw [List.length_finRange]
    exact hε_le
  · rw [mul_one, mul_sub, mul_one, sub_mul, e, sub_self, sub_zero]

private lemma ordinary (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) (t : Fin (pCap u) → pΓ u) :
    ∃ R, Plain D.n W.pool R ∧ Low D.n (tinyV u)
      (OpAlg.run (List.finRange (pCap u)) (fun i => WorkshopV_drag W F l S (some i) (t i)) - R) := by
  have haux : ∀ (a b : ℝ), 0 < a → 0 < b → a = tinyV u → b = (pCap u : ℝ) →
      ∃ R, Plain D.n W.pool R ∧ Low D.n (tinyV u)
        (OpAlg.run (List.finRange (pCap u)) (fun i => WorkshopV_drag W F l S (some i) (t i)) - R) :=
    fun a b ha hb ea eb =>
      ordinary_core W F l S t (a / b) (div_pos ha hb) (by rw [eb, mul_div_cancel₀ _ (eb ▸ hb).ne', ea])
  exact haux (tinyV u) (pCap u : ℝ)
    (by
      have hP1 : (1 : ℝ) ≤ u.P := ArchExt.one_le_P u
      unfold tinyV
      generalize u.P = Pv at hP1 ⊢
      generalize 20 * Param.A = k
      exact one_div_pos.mpr (pow_pos (lt_of_lt_of_le zero_lt_one hP1) k))
    (pCap_pos u) rfl rfl

lemma WorkshopV_endpoint (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) (σ : D.script.Br) (t : pIndex u → pΓ u) :
    EndpointV W F.arch l S σ t
      (WorkshopV_ride W F l S σ (fun i => FactoryExt.tor F i (t i)) (FactoryExt.quiet F)) := by
  have hp i := FactoryExt.site_t F i (t i)
  refine ⟨WorkshopV_eligible W F l S hp σ _, WorkshopV_onPool W F l S hp σ, ?_⟩
  obtain ⟨R, r, h⟩ := ordinary W F l S (fun i => t (some i))
  obtain ⟨P, Q, p, q, e⟩ := WorkshopV_drag_distinguished W F l S (t none)
  refine ⟨P, Q * R, p, ⟨JetsExt.onPort_mul q.onPort r.onPort, OpAlg.pure_mul q.pure r.pure,
    OpAlg.Rat.mul q.rat r.rat, q.unit.mul r.unit⟩, ?_⟩
  rw [WorkshopV_final_drag, wheelV, OpAlg.run_cons, ← mul_assoc _ Q, ← e, ← mul_sub]
  have hmap : OpAlg.run (List.map some (List.finRange (pCap u)))
      (fun i => WorkshopV_drag W F l S i (t i)) =
      OpAlg.run (List.finRange (pCap u)) (fun i => WorkshopV_drag W F l S (some i) (t (some i))) := by
    simp only [OpAlg.run, List.map_map, Function.comp_def]
  rw [hmap]
  exact JetsExt.low_mul_left h (WorkshopV_drag_rat W F l S none (t none))

end DragFinish

end JetsW3

end Conjectures.Bsd.ShaAvJetsComplete
