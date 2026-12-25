import Conjectures.Bsd.ShaAvJetsComplete.M12cWorkshop

/-!
Probe translation in the operator algebra: `shiftMat`, `shift`, `decay`,
`shift_good`, `shift_robust`, `divAt_of_pay`, `narrowMat`, and `shift_translate`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/SF/Jets/PShift.lean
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

private lemma fint_tok_eq_p {A : Obj.{0}} {s : Stage} {α : Sample → Type}
    (h : A.token = GermKit.g s α) : (FintObj A).token = GermKit.g s (fun k => Fintype (α k)) := by
  rw [FintObj, obj₁, Obj.token_ofToken, h]; exact G.map_g ..

private lemma deceq_tok_eq_p {A : Obj.{0}} {s : Stage} {α : Sample → Type}
    (h : A.token = GermKit.g s α) : (DecEqObj A).token = GermKit.g s (fun k => DecidableEq (α k)) := by
  rw [DecEqObj, obj₁, Obj.token_ofToken, h]; exact G.map_g ..

private lemma decay_core {S : Obj.{0}} {n : Hy ℕ} [Fits S n] (p : Nat.Primes) {s P : ℝ}
    (hs : 0 < s) (hP : 0 < P) (hpl : P ≤ Real.log p.val) (t : Hy ℕ) (ht : band n s ≤ t) :
    ∃ (st : Stage) (tv : Sample → ℕ) (ev : Sample → ℝ),
      t = germ st tv ∧
      OpAlg.qLog n p (10 * s * P) = germ st ev ∧
      ∀ᶠ r in base st, ((p.val : ℝ)⁻¹) ^ tv r ≤ Real.exp (-ev r) := by
  have hn : 0 < hnatToReal n := cast_pos (Fits.large (S := S) (n := n))
  have h1 : OpAlg.qLog n p (10 * s * P) / hnatToReal n < std (20 * s * P) := by
    have hst := OpAlg.qLog_hasSt (Fits.large (S := S) (n := n)) p (10 * s * P)
    by_contra hge; push Not at hge
    have hale : AlmostLE 2 (std (20 * s * P)) (OpAlg.qLog n p (10 * s * P) / hnatToReal n) := by
      intro ⟨m, hm⟩
      rw [max_eq_right (sub_nonpos.mpr hge), abs_zero, mul_zero, abs_one] at hm
      norm_num at hm
    have hle : 20 * s * P ≤ 10 * s * P := (HasSt.le (HasSt.of_std _) hst).mpr hale
    nlinarith [mul_pos hs hP]
  rw [div_lt_iff₀ hn] at h1
  obtain ⟨st1, tv1, htv1⟩ := hy_single_germ t
  obtain ⟨st2, ev2, hev2⟩ := hy_single_germ (OpAlg.qLog n p (10 * s * P))
  obtain ⟨st3, nv3, hnv3⟩ := hy_single_germ n
  let st := st1.joint (st2.joint st3)
  let q1 := Reidx.grow (Stage.le_joint_left st1 (st2.joint st3))
  let q2 := Reidx.grow ((Stage.le_joint_left st2 st3).trans (Stage.le_joint_right st1 (st2.joint st3)))
  let q3 := Reidx.grow ((Stage.le_joint_right st2 st3).trans (Stage.le_joint_right st1 (st2.joint st3)))
  let tv := fun r => tv1 (q1 r)
  let ev := fun r => ev2 (q2 r)
  let nv := fun r => nv3 (q3 r)
  have ht_eq : t = germ st tv := htv1.symm.trans (germ_reidx q1 tv1).symm
  have he_eq : OpAlg.qLog n p (10 * s * P) = germ st ev := hev2.symm.trans (germ_reidx q2 ev2).symm
  have hn_eq : n = germ st nv := hnv3.symm.trans (germ_reidx q3 nv3).symm
  have h1_ev : ∀ᶠ r in base st, ev r < (20 * s * P) * (nv r : ℝ) := by
    rw [he_eq, hn_eq, hnatToReal, hyMap_germ,
      show std (20 * s * P) = germ st (fun _ => 20 * s * P) from (germ_const st _).symm,
      germ_mul] at h1
    exact germ_lt_iff.mp h1
  have ht_ev : ∀ᶠ r in base st, 20 * s * (nv r : ℝ) ≤ (tv r : ℝ) := by
    rw [ht_eq, band, hn_eq, hnatToReal, hyMap_germ,
      show std (20 * s) = germ st (fun _ => 20 * s) from (germ_const st _).symm,
      germ_mul, hnceil, hyMap_germ] at ht
    exact (germ_le_iff.mp ht).mono fun r hr =>
      (Nat.le_ceil _).trans (by exact_mod_cast hr)
  refine ⟨st, tv, ev, ht_eq, he_eq, (h1_ev.and ht_ev).mono fun r ⟨he_lt, ht_ge⟩ => ?_⟩
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [Real.exp_neg, inv_pow,
    ← Real.exp_log (show 0 < (p.val : ℝ) ^ tv r by positivity), Real.log_pow]
  apply inv_anti₀ (Real.exp_pos _)
  rw [Real.exp_le_exp]
  refine le_trans he_lt.le (le_trans (le_of_eq ?_)
    (mul_le_mul ht_ge hpl hP.le (Nat.cast_nonneg _)))
  ring

private lemma qScalar_finEmb_germ {K : Amb} [NumberField K] (n : Hy ℕ) (p : Nat.Primes) (d : ℝ)
    (v : FinEmb K p) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ∃ (j : Stage) (xv : Sample → K) (cv : Sample → ℝ),
      Op.qScalar (K := K) n p (-d) = germ j xv ∧
      OpAlg.qLog n p d = germ j cv ∧
      ∀ k, ‖v (xv k)‖ = Real.exp (cv k) := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨j, zv, hzv⟩ := g_surj ℤ (germEquiv ℤ (Op.qExponent n p d))
  have hz : Op.qExponent n p d = germ j zv :=
    (germEquiv ℤ).injective (by simpa [germ] using hzv.symm)
  have hzn : Op.qExponent n p (-d) = germ j (fun k => -zv k) := by
    rw [map_neg, hz, germ_neg]
  refine ⟨j, fun k => (p.val : K) ^ (-zv k), fun k => (zv k : ℝ) * Real.log p.val, ?_, ?_, ?_⟩
  · unfold Op.qScalar
    rw [hzn, show std p.val = germ j (fun _ => p.val) from (germ_const j _).symm, hyMap₂_germ]
  · unfold OpAlg.qLog
    rw [hz, hintToReal, hyMap_germ,
      show std (Real.log p.val) = germ j (fun _ => Real.log p.val) from (germ_const j _).symm,
      germ_mul]
  · intro k
    have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    dsimp only
    rw [map_zpow₀, map_natCast, norm_zpow, Pl.cp_norm_p, inv_zpow, zpow_neg, inv_inv,
      ← Real.log_zpow, Real.exp_log (zpow_pos hp _)]

variable {u : ParamV} {D : ActDataV u} {s : ℝ}

def WorkshopV_shiftMat (D : ActDataV u) (s : ℝ) :
    letI := D.nf; HMatrix (ProbeV u D.n s) (ProbeV u D.n s) D.K :=
  letI := D.nf; letI := D.gal
  let sk := support (germEquiv ℕ (pK u D.n s))
  let pk := support_le (d := germEquiv ℕ (pK u D.n s)) (j := sk) le_rfl
  let kv := pk.choose
  have hk : pK u D.n s = germ sk kv :=
    (germEquiv ℕ).injective (by simpa [germ] using pk.choose_spec.symm)
  have hM : (HMatrix (ProbeV u D.n s) (ProbeV u D.n s) D.K).token =
      GermKit.g sk (fun r => Matrix (Fin (kv r)) (Fin (kv r)) D.K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, k_tok_g u D.n s hk]; rfl
  fromPayload _ (pay sk (fun r => translate (D.arena.p.val : D.K) (kv r)))
    ((tok_pay ..).trans hM.symm)

lemma WorkshopV_shiftMat_pay (D : ActDataV u) (s : ℝ)
    {st : Stage} {kv : Sample → ℕ} (hk : pK u D.n s = germ st kv) :
    letI := D.nf; letI := D.gal
    payload (WorkshopV_shiftMat D s) =
      pay st (fun r => translate (D.arena.p.val : D.K) (kv r)) := by
  letI := D.nf; letI := D.gal
  let sk := support (germEquiv ℕ (pK u D.n s))
  let pk := support_le (d := germEquiv ℕ (pK u D.n s)) (j := sk) le_rfl
  let kv0 := pk.choose
  have hk0 : pK u D.n s = germ sk kv0 :=
    (germEquiv ℕ).injective (by simpa [germ] using pk.choose_spec.symm)
  have hraw : payload (WorkshopV_shiftMat D s) =
      pay sk (fun r => translate (D.arena.p.val : D.K) (kv0 r)) := payload_fromPayload' _ _
  let w := sk.joint st
  let q0 := Reidx.grow (Stage.le_joint_left sk st)
  let q1 := Reidx.grow (Stage.le_joint_right sk st)
  have ek : ∀ᶠ r in base w, kv0 (q0 r) = kv (q1 r) :=
    germ_eq_iff.mp ((germ_reidx q0 kv0).trans (hk0.symm.trans (hk.trans (germ_reidx q1 kv).symm)))
  rw [hraw, ← pay_reidx q0, ← pay_reidx q1]
  apply geq.mpr
  refine ek.mono fun r e => ?_
  dsimp only
  generalize kv0 (q0 r) = k1 at e ⊢; generalize kv (q1 r) = k2 at e ⊢
  subst e; rfl

def WorkshopV_shift (W : WorkshopV D s) : D.script.R :=
  letI := D.nf; letI := D.idx
  letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
  JetsExt.mount W.probe (WorkshopV_shiftMat D s)

lemma WorkshopV_decay (W : WorkshopV D s) (t : Hy ℕ) (ht : band D.n s ≤ t) :
    letI := D.nf; letI := D.gal
    ∃ (st : Stage) (tv : Sample → ℕ) (ev : Sample → ℝ),
      t = germ st tv ∧
      OpAlg.qLog D.n D.arena.p (10 * s * u.P) = germ st ev ∧
      ∀ᶠ r in base st, ((D.arena.p.val : ℝ)⁻¹) ^ tv r ≤ Real.exp (-ev r) := by
  letI := D.nf; letI := D.gal; letI := D.ne
  haveI : Fits D.S D.n := D.fits
  have hP1 : (1 : ℝ) ≤ u.P := ArchExt.one_le_P u
  have hpl : u.P ≤ Real.log D.arena.p.val := D.arena.p_large
  generalize u.P = Pv at hP1 hpl ⊢
  exact decay_core (S := D.S) D.arena.p W.pos (lt_of_lt_of_le zero_lt_one hP1) hpl t ht

lemma WorkshopV_shift_good (W : WorkshopV D s) :
    letI := D.nf; letI := D.idx; (WorkshopV_shift W).Good D.n := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  haveI : Fits D.S D.n := D.fits
  letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
  let c : ℝ := Real.log ((D.arena.p.val : ℝ) * 2)
  have hp1 : (1 : ℝ) ≤ (D.arena.p.val : ℝ) * 2 := by
    have : (1 : ℝ) < D.arena.p.val := by exact_mod_cast D.arena.p.property.one_lt
    linarith
  have hc : 0 ≤ c := Real.log_nonneg hp1
  obtain ⟨st, kv, hk, _⟩ := (pK_sized (D := D) W.pos).dyadic_atTop (P := fun _ => True)
    (Eventually.of_forall fun _ _ => trivial)
  have hkt := k_tok_g u D.n s hk
  have hM := WorkshopV_shiftMat_pay D s hk
  obtain ⟨rf, _, _⟩ := exists_pay ((tok_payload (inferInstance : HIdx (ProbeV u D.n s)).idxFin).trans
    (fint_tok_eq_p hkt))
  obtain ⟨rd, _, _⟩ := exists_pay ((tok_payload (inferInstance : HIdx (ProbeV u D.n s)).idxDec).trans
    (deceq_tok_eq_p (hkt.trans (g_reidx rf _).symm)))
  let r := rf.comp rd
  have hAr := hkt.trans (g_reidx r _).symm
  have hMr := hM.trans (pay_reidx r _).symm
  have hMop := OpExt.ofMatrix_pay (G := Gate) hAr hMr
  obtain ⟨j, α, β, _, _, _, _, pv, cv, hSt, hAt, _, _, _, _, hP, hCp⟩ :=
    OpAlg.inflate_repr W.probe (Op.ofMatrix (G := Gate) (WorkshopV_shiftMat D s))
  let st_m := j.joint r.stage
  let q2 : Reidx j := Reidx.grow (Stage.le_joint_left j r.stage)
  let q1 : Reidx r.stage := Reidx.grow (Stage.le_joint_right j r.stage)
  have hαβ_m : ∀ᶠ t in base st_m, β (q2 t) = Fin (kv (r (q1 t))) :=
    g_type_eq (hAt.symm.trans hAr)
  have heq_m : ∀ᶠ t in base st_m,
      HEq (cv (q2 t))
        ((translate (D.arena.p.val : D.K) (kv (r (q1 t)))).map (MonoidAlgebra.single (1 : Gate))) :=
    (pay_heq_of_eq (hCp.symm.trans hMop)).mono fun _ h => h.2
  have hStw := hSt.trans (g_reidx q2 α).symm
  have hAtw := hAt.trans (g_reidx q2 β).symm
  have hPw := hP.trans (pay_reidx q2 pv).symm
  have hCpw := hCp.trans (pay_reidx q2 cv).symm
  have hinf := OpExt.inflate_pay hStw hAtw hPw hCpw
  have hbdd : OpAlg.Bdd (WorkshopV_shift W) (std c * hnatToReal (pK u D.n s)) := by
    change OpAlg.Bdd (JetsExt.mount W.probe (WorkshopV_shiftMat D s)) _
    rw [JetsExt.mount_apply]
    have hX : std c * hnatToReal (pK u D.n s) = germ st_m (fun t => c * (kv (r (q1 t)) : ℝ)) := by
      rw [hk, hnatToReal, hyMap_germ,
        show std c = germ st (fun _ => c) from (germ_const st c).symm,
        germ_mul, ← germ_reidx r, ← germ_reidx q1]
      rfl
    refine (OpAlg.bdd_iff_pay hStw hinf hX).mpr ((hαβ_m.and heq_m).mono fun t ⟨hαβ, ht⟩ x y g₀ v => ?_)
    change ‖v (((pv (q2 t)).infM (cv (q2 t)) x y).coeff g₀)‖ ≤ Real.exp (c * (kv (r (q1 t)) : ℝ))
    rw [Port.infM, Port.vary, Matrix.of_apply]
    split_ifs with hf
    · have hent : ∀ (B : Type) (e : B = Fin (kv (r (q1 t)))) (p0 : Port (α (q2 t)) B)
          (c0 : Matrix B B (MonoidAlgebra D.K Gate)),
          HEq c0 ((translate (D.arena.p.val : D.K) (kv (r (q1 t)))).map (MonoidAlgebra.single (1 : Gate))) →
          ‖v ((c0 (p0.get x) (p0.get y)).coeff g₀)‖ ≤ Real.exp (c * (kv (r (q1 t)) : ℝ)) := by
        intro B e p0 c0 hc0
        subst e
        cases eq_of_heq hc0
        rw [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs
        · refine (translate_arch v D.arena.p _ _).trans (le_of_eq ?_)
          rw [mul_comm c, Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le zero_lt_one hp1)]
        · simp [Real.exp_nonneg]
      exact hent (β (q2 t)) hαβ (pv (q2 t)) (cv (q2 t)) ht
    · simp [Real.exp_nonneg]
  have hint : (WorkshopV_shift W).Integral := by
    change (JetsExt.mount W.probe (WorkshopV_shiftMat D s)).Integral
    rw [JetsExt.mount_apply]
    refine (OpExt.integral_iff_pay hStw hinf).mpr ((hαβ_m.and heq_m).mono fun t ⟨hαβ, ht⟩ x y g₀ => ?_)
    change IsIntegral ℤ (((pv (q2 t)).infM (cv (q2 t)) x y).coeff g₀)
    rw [Port.infM, Port.vary, Matrix.of_apply]
    split_ifs with hf
    · have hent : ∀ (B : Type) (e : B = Fin (kv (r (q1 t)))) (p0 : Port (α (q2 t)) B)
          (c0 : Matrix B B (MonoidAlgebra D.K Gate)),
          HEq c0 ((translate (D.arena.p.val : D.K) (kv (r (q1 t)))).map (MonoidAlgebra.single (1 : Gate))) →
          IsIntegral ℤ ((c0 (p0.get x) (p0.get y)).coeff g₀) := by
        intro B e p0 c0 hc0
        subst e
        cases eq_of_heq hc0
        rw [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs
        · exact translate_integral (isIntegral_natCast _) _ _
        · exact isIntegral_zero
      exact hent (β (q2 t)) hαβ (pv (q2 t)) (cv (q2 t)) ht
    · simp [isIntegral_zero]
  have hk_nn : 0 ≤ hnatToReal (pK u D.n s) := by
    rw [hk, hnatToReal, hyMap_germ,
      show (0 : Hy ℝ) = germ st (fun _ => 0) from (germ_const st 0).symm]
    exact germ_le_iff.mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  have hsc_nn : 0 ≤ c * (2 * (s * u.L ^ 2)) :=
    mul_nonneg hc (mul_nonneg (by norm_num) (mul_nonneg W.pos.le (sq_nonneg _)))
  have hb_nn : 0 ≤ std c * hnatToReal (pK u D.n s) :=
    mul_nonneg (by rw [← std_zero]; exact std_strictMono.monotone hc) hk_nn
  have hdiv : std c * hnatToReal (pK u D.n s) / hnatToReal D.n ≤ std (c * (2 * (s * u.L ^ 2))) := by
    have hn : 0 < hnatToReal D.n := cast_pos (Fits.large (S := D.S) (n := D.n))
    rw [div_le_iff₀ hn]
    calc std c * hnatToReal (pK u D.n s)
        ≤ std c * (hnatToReal D.n * std (2 * (s * u.L ^ 2))) :=
          mul_le_mul_of_nonneg_left (pK_sized (D := D) W.pos).2.2.2
            (by rw [← std_zero]; exact std_strictMono.monotone hc)
      _ = (std c * std (2 * (s * u.L ^ 2))) * hnatToReal D.n := by ring
      _ = std (c * (2 * (s * u.L ^ 2))) * hnatToReal D.n := by rw [← std_mul]
  exact (good_of_bound (D := D.script) hsc_nn hb_nn hbdd hdiv hint
    (JetsExt.mount_pure W.probe _)).1

lemma WorkshopV_shift_robust (W : WorkshopV D s)
    (v : letI := D.nf; letI := D.gal; FinEmb D.K D.arena.p) :
    letI := D.nf; letI := D.idx; JetsExt.Robust v (WorkshopV_shift W) := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
  obtain ⟨st, kv, hk, _⟩ := (pK_sized (D := D) W.pos).dyadic_atTop (P := fun _ => True)
    (Eventually.of_forall fun _ _ => trivial)
  have hkt := k_tok_g u D.n s hk
  have hM := WorkshopV_shiftMat_pay D s hk
  obtain ⟨rf, fA, hfA⟩ := exists_pay ((tok_payload (inferInstance : HIdx (ProbeV u D.n s)).idxFin).trans
    (fint_tok_eq_p hkt))
  obtain ⟨rd, dA, hdA⟩ := exists_pay ((tok_payload (inferInstance : HIdx (ProbeV u D.n s)).idxDec).trans
    (deceq_tok_eq_p (hkt.trans (g_reidx rf _).symm)))
  let r := rf.comp rd
  refine JetsExt.mount_robust
    ⟨rd.stage, fun t => Fin (kv (r t)), fun t => fA (rd t), dA,
      fun t => translate (D.arena.p.val : D.K) (kv (r t)),
      hkt.trans (g_reidx r _).symm,
      hfA.symm.trans (pay_reidx rd fA).symm, hdA.symm, hM.trans (pay_reidx r _).symm, ?_⟩
  refine Eventually.of_forall fun t => ?_
  let ft₀ : Fintype (Fin (kv (r t))) := inferInstance
  let dt₀ : DecidableEq (Fin (kv (r t))) := inferInstance
  have hfe : fA (rd t) = ft₀ := Subsingleton.elim _ _
  have hde : dA t = dt₀ := Subsingleton.elim _ _
  have hres : IsUnit (translate (D.arena.p.val : D.K) (kv (r t))) ∧
      (∀ i j, ‖v (translate (D.arena.p.val : D.K) (kv (r t)) i j)‖ ≤ 1) ∧
      (∀ i j, ‖v (Ring.inverse (translate (D.arena.p.val : D.K) (kv (r t))) i j)‖ ≤ 1) := by
    refine ⟨translate_unit _ _, fun i j => Pl.finEmb_norm_le_one v
      ⟨_, translate_integral (isIntegral_natCast _) i j⟩, fun i j => ?_⟩
    have e : Ring.inverse (translate (D.arena.p.val : D.K) (kv (r t))) =
        translate (-(D.arena.p.val : D.K)) (kv (r t)) := by
      apply (translate_unit (D.arena.p.val : D.K) (kv (r t))).mul_left_cancel
      rw [Ring.mul_inverse_cancel _ (translate_unit ..), translate_inverse]
    rw [e]
    exact Pl.finEmb_norm_le_one v ⟨_, translate_integral (isIntegral_natCast _).neg i j⟩
  have hinst : ∀ (fi : Fintype (Fin (kv (r t)))) (di : DecidableEq (Fin (kv (r t)))),
      fi = ft₀ → di = dt₀ →
      (letI := fi; letI := di;
        IsUnit (translate (D.arena.p.val : D.K) (kv (r t))) ∧
        (∀ i j, ‖v (translate (D.arena.p.val : D.K) (kv (r t)) i j)‖ ≤ 1) ∧
        (∀ i j, ‖v (Ring.inverse (translate (D.arena.p.val : D.K) (kv (r t))) i j)‖ ≤ 1)) :=
    fun _ _ hf hd => by subst hf; subst hd; exact hres
  exact hinst (fA (rd t)) (dA t) hfe hde

lemma WorkshopV_divAt_of_pay (W : WorkshopV D s)
    (v : letI := D.nf; letI := D.gal; FinEmb D.K D.arena.p)
    {X : D.script.R} {st : Stage} {α : Sample → Type}
    {dS : ∀ k, DecidableEq (α k)}
    {mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra D.K Gate)}
    (hSt : D.S.token = GermKit.g st α)
    (hdS : letI := D.idx; payload (inferInstance : HIdx D.S).idxDec = pay st dS)
    (hM : letI := D.nf; letI := D.idx; payload X = pay st mv)
    {tv : Sample → ℕ} (ht : band D.n s ≤ germ st tv)
    (hbd : letI := D.nf; letI := D.gal
      letI : Fact D.arena.p.val.Prime := ⟨D.arena.p.property⟩
      ∀ᶠ r in base st, ∀ i j g, ‖v ((mv r i j).coeff g)‖ ≤ ((D.arena.p.val : ℝ)⁻¹) ^ tv r) :
    letI := D.nf; letI := D.gal; letI := D.idx
    Op.DivAt D.n v (10 * s * u.P) X := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  letI : Fact D.arena.p.val.Prime := ⟨D.arena.p.property⟩
  obtain ⟨std_d, tvd, evd, ht_eq, he_eq, hdec⟩ := WorkshopV_decay W (germ st tv) ht
  obtain ⟨sq, xv, cv, hxq, hcq, hnv⟩ := qScalar_finEmb_germ (K := D.K) D.n D.arena.p (10 * s * u.P) v
  obtain ⟨rf, fS, hfS⟩ := exists_pay ((tok_payload (inferInstance : HIdx D.S).idxFin).trans
    (fint_tok_eq_p hSt))
  let w := rf.stage.joint (std_d.joint sq)
  let qf : Reidx rf.stage := Reidx.grow (Stage.le_joint_left rf.stage (std_d.joint sq))
  let q1 : Reidx st := rf.comp qf
  let q2 : Reidx std_d := Reidx.grow ((Stage.le_joint_left std_d sq).trans
    (Stage.le_joint_right rf.stage (std_d.joint sq)))
  let q3 : Reidx sq := Reidx.grow ((Stage.le_joint_right std_d sq).trans
    (Stage.le_joint_right rf.stage (std_d.joint sq)))
  have hStw : D.S.token = GermKit.g w (fun r => α (q1 r)) := hSt.trans (g_reidx q1 α).symm
  have hdSw : payload (inferInstance : HIdx D.S).idxDec = pay w (fun r => dS (q1 r)) :=
    hdS.trans (pay_reidx q1 dS).symm
  have hMw : payload X = pay w (fun r => mv (q1 r)) := hM.trans (pay_reidx q1 mv).symm
  have hfSw : payload (inferInstance : HIdx D.S).idxFin = pay w (fun r => fS (qf r)) :=
    hfS.symm.trans (pay_reidx qf fS).symm
  have hqw : germEquiv D.K (Op.qScalar D.n D.arena.p (-(10 * s * u.P))) =
      GermKit.g w (fun r => xv (q3 r)) := by
    have hq1 : Op.qScalar (K := D.K) D.n D.arena.p (-(10 * s * u.P)) = germ w (fun r => xv (q3 r)) :=
      hxq.trans (germ_reidx q3 xv).symm
    rw [hq1]; simp [germ]
  have hsp := OpExt.scalar_pay (G := Gate) hStw hdSw hqw
  have hmp := OpExt.mul_pay hStw hfSw hdSw hsp hMw
  refine (OpExt.integralAt_iff_pay v hStw hmp).mpr ?_
  have het : ∀ᶠ r in base w, tv (q1 r) = tvd (q2 r) :=
    germ_eq_iff.mp ((germ_reidx q1 tv).trans (ht_eq.trans (germ_reidx q2 tvd).symm))
  have hee : ∀ᶠ r in base w, evd (q2 r) = cv (q3 r) :=
    germ_eq_iff.mp ((germ_reidx q2 evd).trans (he_eq.symm.trans (hcq.trans (germ_reidx q3 cv).symm)))
  have h1 := (eventually_reidx_iff q1 _).mpr hbd
  have h2 := (eventually_reidx_iff q2 _).mpr hdec
  refine (h1.and (h2.and (het.and hee))).mono fun r ⟨hbdr, hdecr, htr, her⟩ i j g => ?_
  letI : Fintype (α (q1 r)) := fS (qf r)
  letI : DecidableEq (α (q1 r)) := dS (q1 r)
  have hdiag : (Matrix.diagonal (fun _ : α (q1 r) => MonoidAlgebra.single (1 : Gate) (xv (q3 r))) *
      mv (q1 r)) i j = MonoidAlgebra.single (1 : Gate) (xv (q3 r)) * mv (q1 r) i j :=
    Matrix.diagonal_mul _ _ _ _
  change ‖v ((Matrix.diagonal (fun _ : α (q1 r) => MonoidAlgebra.single (1 : Gate) (xv (q3 r))) *
    mv (q1 r)) i j |>.coeff g)‖ ≤ 1
  rw [hdiag, show MonoidAlgebra.single (1 : Gate) (xv (q3 r)) * mv (q1 r) i j =
      xv (q3 r) • mv (q1 r) i j by
    ext g₀; simp [MonoidAlgebra.mul_apply]; split_ifs with h <;> simp [h]]
  change ‖v ((xv (q3 r) • mv (q1 r) i j).coeff g)‖ ≤ 1
  have hsc : (xv (q3 r) • mv (q1 r) i j).coeff g = xv (q3 r) * (mv (q1 r) i j).coeff g := rfl
  rw [hsc, map_mul, norm_mul, hnv (q3 r), ← her]
  calc Real.exp (evd (q2 r)) * ‖v ((mv (q1 r) i j).coeff g)‖
      ≤ Real.exp (evd (q2 r)) * ((D.arena.p.val : ℝ)⁻¹) ^ tv (q1 r) :=
        mul_le_mul_of_nonneg_left (hbdr i j g) (Real.exp_pos _).le
    _ = Real.exp (evd (q2 r)) * ((D.arena.p.val : ℝ)⁻¹) ^ tvd (q2 r) := by rw [htr]
    _ ≤ Real.exp (evd (q2 r)) * Real.exp (-evd (q2 r)) :=
        mul_le_mul_of_nonneg_left hdecr (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

def WorkshopV_narrowMat (D : ActDataV u) (s : ℝ) :
    letI := D.nf; HMatrix (ProbeV u D.n s) (ProbeV u D.n s) D.K :=
  letI := D.nf; letI := D.gal
  let sk := support (germEquiv ℕ (pK u D.n s))
  let sb := support (germEquiv ℕ (band D.n s))
  let st := sk.joint sb
  let pk := support_le (d := germEquiv ℕ (pK u D.n s)) (j := st) (Stage.le_joint_left sk sb)
  let pb := support_le (d := germEquiv ℕ (band D.n s)) (j := st) (Stage.le_joint_right sk sb)
  let kv := pk.choose
  let bv := pb.choose
  have hk : pK u D.n s = germ st kv :=
    (germEquiv ℕ).injective (by simpa [germ] using pk.choose_spec.symm)
  have hM : (HMatrix (ProbeV u D.n s) (ProbeV u D.n s) D.K).token =
      GermKit.g st (fun r => Matrix (Fin (kv r)) (Fin (kv r)) D.K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, k_tok_g u D.n s hk]; rfl
  fromPayload _ (pay st (fun r => Matrix.of fun i j =>
    if i.val ≤ j.val + bv r then translate (D.arena.p.val : D.K) (kv r) i j else 0))
    ((tok_pay ..).trans hM.symm)

lemma WorkshopV_narrowMat_pay (D : ActDataV u) (s : ℝ)
    {st : Stage} {kv bv : Sample → ℕ}
    (hk : pK u D.n s = germ st kv) (hb : band D.n s = germ st bv) :
    letI := D.nf; letI := D.gal
    payload (WorkshopV_narrowMat D s) = pay st (fun r => Matrix.of fun i j =>
      if i.val ≤ j.val + bv r then translate (D.arena.p.val : D.K) (kv r) i j else 0) := by
  letI := D.nf; letI := D.gal
  let sk := support (germEquiv ℕ (pK u D.n s))
  let sb := support (germEquiv ℕ (band D.n s))
  let s0 := sk.joint sb
  let pk := support_le (d := germEquiv ℕ (pK u D.n s)) (j := s0) (Stage.le_joint_left sk sb)
  let pb := support_le (d := germEquiv ℕ (band D.n s)) (j := s0) (Stage.le_joint_right sk sb)
  let kv0 := pk.choose
  let bv0 := pb.choose
  have hk0 : pK u D.n s = germ s0 kv0 :=
    (germEquiv ℕ).injective (by simpa [germ] using pk.choose_spec.symm)
  have hb0 : band D.n s = germ s0 bv0 :=
    (germEquiv ℕ).injective (by simpa [germ] using pb.choose_spec.symm)
  have hraw : payload (WorkshopV_narrowMat D s) = pay s0 (fun r => Matrix.of fun i j =>
      if i.val ≤ j.val + bv0 r then translate (D.arena.p.val : D.K) (kv0 r) i j else 0) :=
    payload_fromPayload' _ _
  let w := s0.joint st
  let q0 := Reidx.grow (Stage.le_joint_left s0 st)
  let q1 := Reidx.grow (Stage.le_joint_right s0 st)
  have ek : ∀ᶠ r in base w, kv0 (q0 r) = kv (q1 r) :=
    germ_eq_iff.mp ((germ_reidx q0 kv0).trans (hk0.symm.trans (hk.trans (germ_reidx q1 kv).symm)))
  have eb : ∀ᶠ r in base w, bv0 (q0 r) = bv (q1 r) :=
    germ_eq_iff.mp ((germ_reidx q0 bv0).trans (hb0.symm.trans (hb.trans (germ_reidx q1 bv).symm)))
  rw [hraw, ← pay_reidx q0, ← pay_reidx q1]
  apply geq.mpr
  refine (ek.and eb).mono fun r ⟨e1, e2⟩ => ?_
  dsimp only
  generalize kv0 (q0 r) = k1 at e1 ⊢; generalize kv (q1 r) = k2 at e1 ⊢
  generalize bv0 (q0 r) = b1 at e2 ⊢; generalize bv (q1 r) = b2 at e2 ⊢
  subst e1; subst e2; rfl

private lemma shift_translate_core (W : WorkshopV D s)
    (v : letI := D.nf; letI := D.gal; FinEmb D.K D.arena.p)
    {w : Stage} {α : Sample → Type} {dS : ∀ r, DecidableEq (α r)}
    {kv bv : Sample → ℕ} {pv_w : ∀ r, Port (α r) (Fin (kv r))}
    (hSt_w : D.S.token = GermKit.g w α)
    (hdS_w : letI := D.idx; payload (inferInstance : HIdx D.S).idxDec = pay w dS)
    (hk_w : pK u D.n s = germ w kv)
    (hb_w : band D.n s = germ w bv)
    (hpv_w : payload W.probe = pay w pv_w) :
    letI := D.nf; letI := D.gal; letI := D.idx
    letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
    let Q : D.script.R := JetsExt.mount W.probe (WorkshopV_narrowMat D s)
    Op.DivAt D.n v (10 * s * u.P) (WorkshopV_shift W - Q) ∧
    (∀ x y g₀, Op.coeff Q x y g₀ ≠ 0 →
      hvalOfPort W.probe x ≤ hvalOfPort W.probe y + band D.n s) := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  haveI : Fits D.S D.n := D.fits
  letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
  letI : Fact D.arena.p.val.Prime := ⟨D.arena.p.property⟩
  let Q : D.script.R := JetsExt.mount W.probe (WorkshopV_narrowMat D s)
  have hKt_w := k_tok_g u D.n s hk_w
  have hSM_op := OpExt.ofMatrix_pay (G := Gate) hKt_w (WorkshopV_shiftMat_pay D s hk_w)
  have hNM_op := OpExt.ofMatrix_pay (G := Gate) hKt_w (WorkshopV_narrowMat_pay D s hk_w hb_w)
  have hShift_pay : payload (WorkshopV_shift W) =
      pay w (fun r => (pv_w r).infM
        ((translate (D.arena.p.val : D.K) (kv r)).map (MonoidAlgebra.single (1 : Gate)))) :=
    OpExt.inflate_pay hSt_w hKt_w hpv_w hSM_op
  have hQ_pay : payload Q =
      pay w (fun r => (pv_w r).infM
        ((Matrix.of fun i j =>
          if i.val ≤ j.val + bv r then translate (D.arena.p.val : D.K) (kv r) i j else 0).map
          (MonoidAlgebra.single (1 : Gate)))) :=
    OpExt.inflate_pay hSt_w hKt_w hpv_w hNM_op
  have hsub_pay := OpExt.sub_pay hSt_w hShift_pay hQ_pay
  refine ⟨?_, ?_⟩
  · refine WorkshopV_divAt_of_pay W v hSt_w hdS_w hsub_pay (tv := bv) hb_w.le ?_
    refine Eventually.of_forall fun r x y g₀ => ?_
    change ‖v ((((pv_w r).infM ((translate (D.arena.p.val : D.K) (kv r)).map (MonoidAlgebra.single (1 : Gate))) x y) -
      ((pv_w r).infM ((Matrix.of fun i j =>
        if i.val ≤ j.val + bv r then translate (D.arena.p.val : D.K) (kv r) i j else 0).map
          (MonoidAlgebra.single (1 : Gate))) x y)).coeff g₀)‖ ≤ _
    rw [Port.infM, Port.infM, Port.vary, Port.vary, Matrix.of_apply, Matrix.of_apply]
    split_ifs with hf
    · rw [Matrix.map_apply, Matrix.map_apply, Matrix.of_apply]
      split_ifs with hle
      · simp
      · rw [MonoidAlgebra.single_zero, sub_zero, MonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs
        · refine (translate_small v _ _).trans ?_
          have hle_b : bv r ≤ ((pv_w r).get x).val - ((pv_w r).get y).val := by omega
          have hp_pos : (0 : ℝ) < D.arena.p.val := by exact_mod_cast D.arena.p.property.pos
          have hp_gt : (1 : ℝ) ≤ D.arena.p.val := by exact_mod_cast D.arena.p.property.one_lt.le
          exact pow_le_pow_of_le_one (inv_pos.mpr hp_pos).le (inv_le_one_of_one_le₀ hp_gt) hle_b
        · simp
    · simp
  · intro x y g₀ hne
    obtain ⟨rx, xv, hxv⟩ := exists_pay ((tok_payload x).trans hSt_w)
    obtain ⟨ry, yv, hyv⟩ := exists_pay ((tok_payload y).trans (hSt_w.trans (g_reidx rx α).symm))
    obtain ⟨sg, gv, hgv⟩ := g_surj Gate (germEquiv Gate g₀)
    let r1 := rx.comp ry
    let w2 := r1.stage.joint sg
    let qA := Reidx.grow (Stage.le_joint_left r1.stage sg)
    let qg := Reidx.grow (Stage.le_joint_right r1.stage sg)
    let r2 := r1.comp qA
    have hSt2 := hSt_w.trans (g_reidx r2 α).symm
    have hKt2 := hKt_w.trans (g_reidx r2 _).symm
    have hQ2 := hQ_pay.trans (pay_reidx r2 _).symm
    have hx2 : payload x = pay w2 (fun r => xv (ry (qA r))) :=
      hxv.symm.trans (pay_reidx (ry.comp qA) xv).symm
    have hy2 : payload y = pay w2 (fun r => yv (qA r)) :=
      hyv.symm.trans (pay_reidx qA yv).symm
    have hg2 : germEquiv Gate g₀ = GermKit.g w2 (fun r => gv (qg r)) :=
      hgv.symm.trans (g_reidx qg gv).symm
    have hcoeff := OpAlg.coeff_eq_pay hSt2 hQ2 hx2 hy2 hg2
    have hget : ∀ {z : D.S} {zv : ∀ r, α (r2 r)},
        payload z = pay w2 zv →
        hvalOfPort W.probe z = germ w2 (fun r => ((pv_w (r2 r)).get (zv r)).val) :=
      fun {z zv} hz =>
        hval_pay (hk_w.trans (germ_reidx r2 kv).symm)
          (OpAlg.hp_apply_pay hSt2 hKt2 (hpv_w.trans (pay_reidx r2 pv_w).symm) hz)
    have hb2 : band D.n s = germ w2 (fun r => bv (r2 r)) := hb_w.trans (germ_reidx r2 bv).symm
    rw [hget hx2, hget hy2, hb2, germ_add]
    refine germ_le_iff.mpr ?_
    by_contra hnot
    have hlt_ev : ∀ᶠ r in base w2,
        ¬ ((pv_w (r2 r)).get (xv (ry (qA r)))).val ≤ ((pv_w (r2 r)).get (yv (qA r))).val + bv (r2 r) :=
      ((Ultrafilter.eventually_or (f := uf.map (trim w2))).mp
        (Eventually.of_forall fun r => Classical.em _)).resolve_left hnot
    apply hne
    rw [hcoeff, show (0 : Hy D.K) = germ w2 (fun _ => 0) from (germ_const w2 0).symm]
    refine germ_eq_iff.mpr (hlt_ev.mono fun r hr => ?_)
    change (((pv_w (r2 r)).infM ((Matrix.of fun i j =>
        if i.val ≤ j.val + bv (r2 r) then translate (D.arena.p.val : D.K) (kv (r2 r)) i j else 0).map
          (MonoidAlgebra.single (1 : Gate))) (xv (ry (qA r))) (yv (qA r))).coeff (gv (qg r))) = 0
    have hent : (pv_w (r2 r)).infM ((Matrix.of fun i j =>
        if i.val ≤ j.val + bv (r2 r) then translate (D.arena.p.val : D.K) (kv (r2 r)) i j else 0).map
          (MonoidAlgebra.single (1 : Gate))) (xv (ry (qA r))) (yv (qA r)) = 0 := by
      unfold Port.infM Port.vary
      change (if (pv_w (r2 r)).Fiber (xv (ry (qA r))) (yv (qA r)) then _ else 0) = 0
      split_ifs with hf
      · dsimp only
        rw [Matrix.map_apply, Matrix.of_apply, if_neg hr, MonoidAlgebra.single_zero]
      · rfl
    rw [hent]; simp

lemma WorkshopV_shift_translate (W : WorkshopV D s)
    (v : letI := D.nf; letI := D.gal; FinEmb D.K D.arena.p) :
    letI := D.nf; letI := D.gal; letI := D.idx
    TranslateV W v (WorkshopV_shift W) := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  haveI : Fits D.S D.n := D.fits
  letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
  have ph : (WorkshopV_shift W).Pure := JetsExt.mount_pure W.probe _
  obtain ⟨hu, ha⟩ := WorkshopV_shift_robust W v
  let Q : D.script.R := JetsExt.mount W.probe (WorkshopV_narrowMat D s)
  have hQpure : Q.Pure := JetsExt.mount_pure W.probe _
  obtain ⟨sk, kv0, hk0⟩ := hy_single_germ (pK u D.n s)
  obtain ⟨sb, bv0, hb0⟩ := hy_single_germ (band D.n s)
  obtain ⟨jp, αp, _, _, dSp, _, _, _, _, hStp, _, _, hdSp, _, _, _, _⟩ :=
    OpAlg.inflate_repr W.probe (Op.ofMatrix (G := Gate) (WorkshopV_shiftMat D s))
  let s1 := sk.joint sb
  let qk : Reidx sk := Reidx.grow (Stage.le_joint_left sk sb)
  let qb : Reidx sb := Reidx.grow (Stage.le_joint_right sk sb)
  let w0 := s1.joint jp
  let q1 : Reidx s1 := Reidx.grow (Stage.le_joint_left s1 jp)
  let q2 : Reidx jp := Reidx.grow (Stage.le_joint_right s1 jp)
  have hk0' : pK u D.n s = germ w0 (fun r => kv0 (qk (q1 r))) :=
    hk0.symm.trans ((germ_reidx (qk.comp q1) kv0).symm)
  have hb0' : band D.n s = germ w0 (fun r => bv0 (qb (q1 r))) :=
    hb0.symm.trans ((germ_reidx (qb.comp q1) bv0).symm)
  have hSt0 : D.S.token = GermKit.g w0 (fun r => αp (q2 r)) := hStp.trans (g_reidx q2 αp).symm
  have hdS0 : payload (inferInstance : HIdx D.S).idxDec = pay w0 (fun r => dSp (q2 r)) :=
    hdSp.trans (pay_reidx q2 dSp).symm
  have hPtok : (HP D.S (ProbeV u D.n s)).token =
      GermKit.g w0 (fun r => Port (αp (q2 r)) (Fin (kv0 (qk (q1 r))))) := by
    rw [HP, obj₂, Obj.token_ofToken, hSt0, k_tok_g u D.n s hk0']; rfl
  obtain ⟨rβ, pv_w, hpv_w⟩ := exists_pay ((tok_payload W.probe).trans hPtok)
  obtain ⟨hdiv, hband⟩ := shift_translate_core W v
    (hSt0.trans (g_reidx rβ _).symm)
    (hdS0.trans (pay_reidx rβ _).symm)
    (hk0'.trans (germ_reidx rβ _).symm)
    (hb0'.trans (germ_reidx rβ _).symm)
    hpv_w.symm
  have hQ_local : Op.Local v Q := by
    have hP1 : (1 : ℝ) ≤ u.P := ArchExt.one_le_P u
    have hti : Op.IntegralAt v (WorkshopV_shift W - Q) := by
      generalize u.P = Pv at hP1 hdiv ⊢
      exact OpAlg.divAt_integralAt D.n (10 * s * Pv) hdiv
        (mul_nonneg (mul_nonneg (by norm_num) W.pos.le) (lt_of_lt_of_le zero_lt_one hP1).le)
    have heq : Q = WorkshopV_shift W - (WorkshopV_shift W - Q) := by abel
    rw [heq]; exact OpAlg.local_sub ha.1 ⟨OpAlg.finiteSupport_of_pure (OpAlg.pure_sub ph hQpure), hti⟩
  exact ⟨⟨⟨_, rfl⟩, ph, OpAlg.Good.rat (WorkshopV_shift_good W), hu⟩, OpAlg.pure_inverse ph, ha,
    Q, hQ_local, hQpure, hdiv, hband⟩

end JetsW3

end Conjectures.Bsd.ShaAvJetsComplete
