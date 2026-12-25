import Conjectures.Bsd.ShaAvJetsComplete.M09fRowCertRecord

/-!
Archimedean test frame validity (`FrameV`), numerical parameters (`ArchExt`),
and `Sized.dyadic_atTop`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/SF/Arch/{Frame,Params,TestOp}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit hiding G
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.Pas
open Filter Classical

namespace ArchExt

private lemma upDy_facts {x : ℝ} (h : 1 ≤ x) :
    x ≤ (upDy x : ℝ) ∧ (upDy x : ℝ) ≤ 2 * x := by
  simpa [upDy, max_eq_right h] using (upDySpec x).property.2

def pR (u : ParamV) : ℕ := (Param.pow2Aux u.i).val
lemma pR_eq (u : ParamV) : pR u = 2 ^ u.i := (Param.pow2Aux u.i).property
lemma pR_pos (u : ParamV) : 0 < pR u := by rw [pR_eq]; exact Nat.two_pow_pos _

def fogV (u : ParamV) : ℝ := 1 / u.L ^ (1 / 10 : ℝ)
def widthV (u : ParamV) (s : ℝ) : ℝ := s * u.L ^ 2000
def blurV (u : ParamV) : ℝ := 1 / u.P ^ (44 * Param.A)
def rowsV (u : ParamV) : ℕ := upDy (u.P ^ (45 * Param.A))
def cellsV (u : ParamV) : ℕ := upDy ((rowsV u : ℝ) * u.L ^ 70)
def seedGridV (u : ParamV) : ℕ := upDy ((pR u : ℝ) * u.L ^ 5000)
def seedScaleV (u : ParamV) (s : ℝ) : ℝ := s / u.L ^ 1003
def seedErrV (u : ParamV) : ℝ := 1 / u.L ^ (1 / 3 : ℝ)
def seedBitsV (u : ParamV) : ℕ := pStride u * u.t
def torFluxV (u : ParamV) : ℝ := 1 / u.L ^ 30
def torRadiusV (u : ParamV) (b : ℝ) : ℝ := 1 / ((pR u : ℝ) * b * u.L ^ 400)
def fluxV (u : ParamV) : ℝ := 1 / u.P ^ (160 * Param.A)
def radiusV (u : ParamV) : ℝ := 1 / u.P ^ (2000 * Param.A)

def LocFitsV (u : ParamV) (w : ℝ) (d : ℕ) (a R : ℝ) : Prop :=
  d < u.D ∧ 0 ≤ w ∧ u.L ^ 2000 / (d : ℝ) ≤ R ∧ 10 * w ≤ a * u.L ^ 3500

lemma one_le_X (u : ParamV) : 1 ≤ u.X := by
  change (1 : ℝ) ≤ ((2 ^ u.t : ℕ) : ℝ)
  exact_mod_cast Nat.one_le_two_pow

lemma one_le_L (u : ParamV) : 1 ≤ u.L := by
  have h1 : Real.exp 1e100 ≤ (u.t : ℝ) := u.base.t_big
  have h2 : (2 : ℝ) ≤ (u.t : ℝ) := le_trans (by
    have := Real.add_one_le_exp (1e100 : ℝ); linarith) h1
  have ht2 : 2 ≤ u.t := by exact_mod_cast h2
  have hlog : Real.log 2 ≤ u.h := by
    change Real.log 2 ≤ Real.log ((2 ^ u.t : ℕ) : ℝ)
    apply Real.log_le_log (by norm_num)
    have : 2 ≤ 2 ^ u.t := le_trans ht2 (Nat.lt_two_pow_self.le)
    exact_mod_cast this
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  change 1 ≤ u.h * 100
  linarith

lemma L_pos (u : ParamV) : 0 < u.L := lt_of_lt_of_le zero_lt_one (one_le_L u)

lemma one_le_P (u : ParamV) : 1 ≤ u.P := by
  change 1 ≤ u.big.X ^ 100
  apply one_le_pow₀
  change (1 : ℝ) ≤ ((2 ^ (u.t * (1 + u.dim)) : ℕ) : ℝ)
  exact_mod_cast Nat.one_le_two_pow

lemma P_pos (u : ParamV) : 0 < u.P := by
  have hx : 0 < u.big.X := by
    change (0 : ℝ) < ((2 ^ (u.t * (1 + u.dim)) : ℕ) : ℝ)
    exact_mod_cast Nat.two_pow_pos _
  change 0 < u.big.X ^ 100
  have h10 : 0 < u.big.X ^ 10 := pow_pos hx 10
  have heq : (100 : ℕ) = 10 * 10 := by decide
  rw [heq, pow_mul]
  exact pow_pos h10 10

lemma rows_boundsV (u : ParamV) :
    u.P ^ (45 * Param.A) ≤ (rowsV u : ℝ) ∧ (rowsV u : ℝ) ≤ 2 * u.P ^ (45 * Param.A) :=
  upDy_facts (one_le_pow₀ (one_le_P u))

lemma rows_dyadicV (u : ParamV) : ∃ k : ℕ, rowsV u = 2 ^ k := (upDySpec _).property.1

lemma cells_boundsV (u : ParamV) :
    (rowsV u : ℝ) * u.L ^ 70 ≤ (cellsV u : ℝ) ∧
    (cellsV u : ℝ) ≤ 2 * ((rowsV u : ℝ) * u.L ^ 70) := by
  have h1 : 1 ≤ (rowsV u : ℝ) :=
    (one_le_pow₀ (one_le_P u)).trans (rows_boundsV u).1
  exact upDy_facts (one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (one_le_L u)))

lemma seedGrid_boundsV (u : ParamV) :
    (pR u : ℝ) * u.L ^ 5000 ≤ (seedGridV u : ℝ) ∧
    (seedGridV u : ℝ) ≤ 2 * ((pR u : ℝ) * u.L ^ 5000) := by
  have hR : (1 : ℝ) ≤ (pR u : ℝ) := by
    have : 1 ≤ pR u := pR_pos u
    exact_mod_cast this
  exact upDy_facts (one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ (one_le_L u)))

lemma seedGrid_dyadicV (u : ParamV) : ∃ k : ℕ, seedGridV u = 2 ^ k := (upDySpec _).property.1

lemma dyadic_dvd {m n : ℕ} (hm : ∃ k : ℕ, m = 2 ^ k) (hn : ∃ k : ℕ, n = 2 ^ k)
    (h : m ≤ n) : m ∣ n := by
  obtain ⟨_, rfl⟩ := hm; obtain ⟨_, rfl⟩ := hn
  exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp h)

lemma pLvl_dyadic (u : ParamV) (i : pIndex u) : ∃ l : ℕ, pLvl u i = 2 ^ l := by
  cases i
  · exact ⟨5 * u.t, by change (2 ^ u.t) ^ 5 = _; rw [← pow_mul, Nat.mul_comm]⟩
  · exact ⟨100 * Param.B * (u.t * (1 + u.dim)), rfl⟩

/-! ## `FrameV` and operator test validity -/

structure FrameV {u : ParamV} (D : ActDataV u) (d : ℕ) where
  point : Arr D.S (fixed (pGrid u d))
  raw : D.script.R

namespace FrameV

variable {u : ParamV} {D : ActDataV u} {d : ℕ} (F : FrameV D d)

structure Valid (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  unit : letI := D.idx; IsUnit F.raw
  pure : F.raw.Pure
  int : F.raw.Integral
  bdd : letI := D.nf; OpAlg.Bdd F.raw (hnatToReal D.n * std c)

def gates (g : pGrid u d → Gate) : Arr D.S (fixed Gate) := by
  classical
  let ps := obj_single_tok D.S
  let j := ps.choose
  let α := ps.choose_spec.choose
  have hSt : D.S.token = GermKit.g j α := ps.choose_spec.choose_spec
  have hP0 : (Arr D.S (fixed (pGrid u d))).token = GermKit.g j (fun k => α k → pGrid u d) := by
    rw [Arr, obj₂, Obj.token_ofToken, hSt]; rfl
  let pp := exists_pay ((tok_payload F.point).trans hP0)
  let r := pp.choose
  let pv := pp.choose_spec.choose
  have hG0 : (Arr D.S (fixed Gate)).token = GermKit.g r.stage (fun k => α (r k) → Gate) := by
    rw [Arr, obj₂, Obj.token_ofToken, hSt.trans (g_reidx r α).symm]; rfl
  exact fromPayload _ (pay r.stage (fun k s => g (pv k s))) ((tok_pay ..).trans hG0.symm)

def bend (g : pGrid u d → Gate) : D.script.R :=
  letI := D.idx
  Op.control (F.gates g)

def test (g : pGrid u d → Gate) : D.script.R :=
  letI := D.idx
  F.bend g⁻¹ * F.raw * F.bend g

lemma bend_unit (g : pGrid u d → Gate) :
    letI := D.idx; IsUnit (F.bend g) := by
  letI := D.idx
  exact OpAlg.isUnit_control (F.gates g)

lemma bend_cost (g : pGrid u d → Gate) :
    letI := D.nf; letI := D.idx
    (F.bend g).cost D.n = 0 := by
  letI := D.nf; letI := D.idx
  exact OpAlg.cost_control D.n (F.gates g)

lemma bend_commute (g : pGrid u d → Gate) (p : IPred D.S) :
    letI := D.idx
    Commute (F.bend g) (Op.mask p) := by
  letI := D.idx
  exact OpAlg.control_mask_commute (F.gates g) p

lemma valid_good {c : ℝ} (h : F.Valid c) :
    letI := D.nf; letI := D.idx
    F.raw.Good D.n ∧ F.raw.cost D.n ≤ c := by
  letI := D.nf; letI := D.ne; letI := D.idx
  haveI : Fits D.S D.n := D.fits
  refine OpAlg.Bdd.good h.bdd (OpAlg.finiteSupport_of_pure h.pure) h.int ?_ h.nonneg
  rw [mul_comm, mul_div_cancel_right₀ _ (cast_pos (Fits.large (S := D.S) (n := D.n))).ne']
  exact HasSt.of_std c

lemma test_good {c : ℝ} (h : F.Valid c) (g : pGrid u d → Gate)
    (hfs1 : (F.bend g⁻¹).FiniteSupport)
    (hfs2 : (F.bend g).FiniteSupport) :
    letI := D.nf; letI := D.idx
    (F.test g).Good D.n ∧ (F.test g).cost D.n ≤ c := by
  letI := D.nf; letI := D.ne; letI := D.idx
  haveI : Fits D.S D.n := D.fits
  have hb1 : (F.bend g⁻¹).Good D.n := OpAlg.good_control (F.gates g⁻¹) hfs1
  have hb2 : (F.bend g).Good D.n := OpAlg.good_control (F.gates g) hfs2
  have hg := (F.valid_good h).1
  have hc := (F.valid_good h).2
  refine ⟨OpAlg.Good.mul (OpAlg.Good.mul hb1 hg) hb2, ?_⟩
  refine (OpAlg.Good.cost_mul_le (OpAlg.Good.mul hb1 hg) hb2).trans ?_
  rw [F.bend_cost g, add_zero]
  refine (OpAlg.Good.cost_mul_le hb1 hg).trans ?_
  rw [F.bend_cost g⁻¹, zero_add]
  exact hc

end FrameV

end ArchExt

/-! ## `Sized` dyadic helper -/

def Sized (n j : Hy ℕ) (a : ℝ) : Prop :=
  0 < a ∧
  Much 2 (1 : Hy ℝ) (hnatToReal j) ∧
  (∃ k : Hy ℕ, j = hyMap (fun e : ℕ => 2 ^ e) k) ∧
  hnatToReal j ≤ hnatToReal n * std a

lemma Sized.dyadic_atTop {n j : Hy ℕ} {a : ℝ} (hj : Sized n j a) {P : ℕ → Prop}
    (h : ∀ᶠ k in atTop, (∃ l : ℕ, k = 2 ^ l) → P k) :
    ∃ (st : Stage) (jv : Sample → ℕ),
      j = germ st jv ∧ ∀ᶠ k in base st, P (jv k) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp h
  obtain ⟨j1, jv, hjv⟩ := g_surj ℕ (germEquiv ℕ j)
  obtain ⟨e, he⟩ := hj.2.2.1
  obtain ⟨j2, ev, hev0⟩ := g_surj ℕ (germEquiv ℕ e)
  have hev : j = germ j2 (fun k => 2 ^ ev k) := by
    have ee : e = germ j2 ev := (germEquiv ℕ).injective (by simpa [germ] using hev0.symm)
    rw [ee, hyMap_germ] at he; exact he
  let st := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hj_eq : j = germ st (fun k => jv (r1 k)) :=
    ((germEquiv ℕ).injective (by simpa [germ] using hjv.symm)).trans (germ_reidx r1 jv).symm
  have hd_eq : ∀ᶠ k in base st, jv (r1 k) = 2 ^ ev (r2 k) :=
    germ_eq_iff.mp (hj_eq.symm.trans (hev.trans (germ_reidx r2 (fun k => 2 ^ ev k)).symm))
  have hm_le : std (m : ℝ) ≤ hnatToReal j := by
    by_contra hlt; push Not at hlt
    exact hj.2.1 (by
      let K : ℕ := m + 1
      have hK : (m : ℝ) ≤ (2 : ℝ) ^ K := by
        exact_mod_cast (Nat.le_succ m).trans (Nat.lt_two_pow_self (n := K)).le
      refine ⟨K, ?_⟩
      have h2 : max 2 |(2 : Hy ℝ)| = (2 : Hy ℝ) := by
        have hp : (0 : Hy ℝ) ≤ 2 := by exact_mod_cast (show (0 : ℝ) ≤ 2 by norm_num)
        rw [abs_of_nonneg hp, max_eq_right le_rfl]
      rw [h2, abs_one, mul_one]
      have hnn : 0 ≤ hnatToReal j := by
        rw [hj_eq, hnatToReal, hyMap_germ, show (0 : Hy ℝ) = germ st (fun _ => 0) from (germ_const st 0).symm]
        exact germ_le_iff.mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
      rw [abs_of_nonneg hnn]
      exact hlt.le.trans (by rw [← std_two, ← std_pow]; exact std_strictMono.monotone hK))
  have hge : ∀ᶠ k in base st, m ≤ jv (r1 k) := by
    rw [hj_eq, hnatToReal, hyMap_germ, show std (m : ℝ) = germ st (fun _ => (m : ℝ)) from (germ_const st _).symm] at hm_le
    exact (germ_le_iff.mp hm_le).mono fun k hk => by exact_mod_cast hk
  exact ⟨st, fun k => jv (r1 k), hj_eq, (hge.and hd_eq).mono fun k ⟨h1, h2⟩ => hm _ h1 ⟨ev (r2 k), h2⟩⟩

end Conjectures.Bsd.ShaAvJetsComplete
