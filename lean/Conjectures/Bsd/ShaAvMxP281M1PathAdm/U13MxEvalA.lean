import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U02Base
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U09MxPathA
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U10DiscEvalRev
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U11MxConeEvalB
import Mathlib.RingTheory.MvPowerSeries.Rename

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvMxU

local instance instCoeFunSlack_U13A : CoeFun Slack (fun _ => World → ℝ) := ⟨Slack.toFun⟩
local instance instOneSlack_U13A : One Slack := ⟨Sl.one⟩
local instance instMulSlack_U13A : Mul Slack := ⟨Sl.mul⟩
local instance instMaxSlack_U13A : Max Slack := ⟨Sl.sup⟩
local instance instPowSlack_U13A : Pow Slack ℕ := ⟨Sl.pow⟩
private lemma mul_apply' (c d : Slack) (w : World) : (c * d) w = c w * d w := rfl
private lemma sup_apply' (c d : Slack) (w : World) : (c ⊔ d) w = max (c w) (d w) := rfl
private lemma arch_apply' (r : ℝ) (w : World) : (Sl.arch r) w = max 1 (w.loss r) := rfl
private lemma le_alg (K : Amb) [NumberField K] : K ≤ alg := fun c hc => by
  obtain ⟨Q, hQ0, hQx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨c, hc⟩ : K)
  exact mem_algebraicClosure_iff.mpr ⟨Q, hQ0, by have := congrArg K.val hQx; simpa [Polynomial.aeval_def] using this⟩

open OAI.NumberTheory.RankCircuits 

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.Slack

@[simp] lemma sup_apply (c d : Slack) (w : World) : (c ⊔ d) w = max (c w) (d w) := rfl

@[simp] lemma arch_apply (r : ℝ) (w : World) :
    Sl.arch r w = match w with | .inf _ => max 1 r | .fin _ => 1 := by
  cases w <;> rfl

end Conjectures.Bsd.ShaAvCoarseV1.SAV.Slack

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.PeakAux

lemma peak_ne {X : PV} {w : World} {x : X} {i : X.ι} (hi : X.Peak w x i) :
    X.coord x i ≠ 0 := by
  intro hz
  have h : w.v (X.coord x i) = X.size w x := hi
  rw [hz, map_zero] at h
  linarith [PVU.one_le_size X w x]

lemma pv_exists_peak (X : PV) (w : World) (x : X) : ∃ i, X.Peak w x i := by
  classical
  haveI : Nonempty X.ι := ⟨X.lead x⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => w.v (X.coord x j)) Finset.univ_nonempty
  refine ⟨i, le_antisymm (PVU.le_size X w x i) ?_⟩
  change w.sup (X.coord x) ≤ w.v (X.coord x i)
  unfold World.sup
  exact ciSup_le fun j => hi j (Finset.mem_univ j)

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.PeakAux

/-!
# M12MxEvalA — Metric Slack helper and MX.Eval.{Budget,Gauss,Bounded,Add,Iterate,Local}
All former `mist` calls are discharged directly with pure Mathlib tactics.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX

open OAI.NumberTheory.RankCircuits MvPowerSeries

/-! ### Eval/Budget -/

def baseSlack (X : AV) : Slack :=
  Sl.arch (2 * Fintype.card X.ι + 2) * X.slack

structure Budget (X : AV) (b : X.ι → ℂ) (y : X) (w : World) (D : ℝ) : Prop where
  one : 1 ≤ D
  cover : X.size w y ≤ X.slack w * D * w.v (b ⬝ᵥ X.coord y)

def evalRate (s : Slack) (l : ℕ) (w : World) (D : ℝ) : ℝ :=
  s w ^ (l + 1) * D

lemma le_evalRate (s : Slack) (l : ℕ) (w : World) {D : ℝ} (hD : 1 ≤ D) :
    s w ≤ evalRate s l w D :=
  le_trans (le_self_pow₀ (Sl.one_le s w) (Nat.succ_ne_zero l))
    (le_mul_of_one_le_right (pow_nonneg (Sl.nonneg s w) _) hD)

lemma one_le_evalRate (s : Slack) (l : ℕ) (w : World) {D : ℝ} (hD : 1 ≤ D) :
    1 ≤ evalRate s l w D :=
  (Sl.one_le s w).trans (le_evalRate s l w hD)

variable (X : AV)

def proximity (b : X.ι → ℂ) (y : X) (w : World) : ℝ :=
  baseSlack X w ^ 3 / (X.weight w y * w.v (b ⬝ᵥ X.coord y))

lemma slack_le_base (w : World) : X.slack w ≤ baseSlack X w := by
  rw [baseSlack, mul_apply', arch_apply']
  cases w with
  | inf _ => exact le_mul_of_one_le_left (Sl.nonneg X.slack _) (le_max_left 1 _)
  | fin _ => exact le_mul_of_one_le_left (Sl.nonneg X.slack _) (le_max_left 1 _)

lemma loss_le_base (w : World) {r : ℝ} (hr : r ≤ 2 * Fintype.card X.ι + 2) :
    w.loss r * X.slack w ≤ baseSlack X w := by
  rw [baseSlack, mul_apply', arch_apply']
  apply mul_le_mul_of_nonneg_right _ (Sl.nonneg X.slack w)
  cases w with
  | inf _ => exact hr.trans (le_max_right 1 _)
  | fin _ => simp [World.loss]

lemma loss_le_base' (w : World) {r : ℝ} (hr : r ≤ 2 * Fintype.card X.ι + 2) :
    w.loss r ≤ baseSlack X w := by
  cases w with
  | inf _ =>
    simp only [World.loss]
    exact hr.trans ((le_max_right 1 _).trans
      (le_mul_of_one_le_right (by positivity) (Sl.one_le X.slack _)))
  | fin e =>
    simpa [World.loss] using Sl.one_le (baseSlack X) (.fin e)

lemma two_le_base (w : World) : w.loss 2 ≤ baseSlack X w := by
  apply loss_le_base'
  have : (0 : ℝ) ≤ Fintype.card X.ι := Nat.cast_nonneg _
  linarith

lemma card_le_base (w : World) :
    w.loss (Fintype.card X.ι) ≤ baseSlack X w := by
  apply loss_le_base'
  have : (0 : ℝ) ≤ Fintype.card X.ι := Nat.cast_nonneg _
  linarith

variable {X} {K : OAI.NumberTheory.ShaFiniteness.Amb} {b : X.ι → ℂ} {y : X} {w : World} {D : ℝ}

lemma budget_one (h : X.size w y ≤ w.v (b ⬝ᵥ X.coord y)) :
    Budget X b y w 1 := by
  refine ⟨le_rfl, ?_⟩
  rw [mul_one]
  exact h.trans (le_mul_of_one_le_left (w.v.nonneg _) (Sl.one_le X.slack w))

lemma Budget.ne (h : Budget X b y w D) :
    b ⬝ᵥ X.coord y ≠ 0 := by
  intro hz
  have hc := h.cover
  rw [hz, map_zero, mul_zero] at hc
  linarith [PVU.one_le_size X.toPV w y]

lemma Budget.pos (h : Budget X b y w D) : 0 < D :=
  zero_lt_one.trans_le h.one

variable [MetricKit] [X.Standard] [X.Algebraic]

lemma size_zero_le (X : AV) [X.Standard] [X.Algebraic] (w : World) :
    X.size w 0 ≤ X.slack w := by
  simpa only [av_weight_zero X, one_mul] using av_weight_upper X w 0

lemma Conjectures.Bsd.ShaAvArenaV2.MX.Pole.bound_base (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b) (w : World) (i) :
    w.v (b i) ≤ baseSlack X w := by
  have hloss_nn : 0 ≤ w.loss (2 * Fintype.card X.ι) := by cases w <;> simp [World.loss]
  refine (h.bound w i).trans ((mul_le_mul_of_nonneg_left (size_zero_le X w) hloss_nn).trans ?_)
  exact loss_le_base X w (by have : (0 : ℝ) ≤ Fintype.card X.ι := Nat.cast_nonneg _; linarith)

lemma Conjectures.Bsd.ShaAvArenaV2.MX.Pole.bound_dot (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b) (w : World) (y : X) :
    w.v (b ⬝ᵥ X.coord y) ≤ baseSlack X w ^ 2 * X.size w y := by
  refine (W.v_sum w _ _ (r := baseSlack X w * X.size w y)
    (mul_nonneg (Sl.nonneg (baseSlack X) w) (PVU.size_pos X.toPV w y).le) ?_).trans ?_
  · intro i _
    rw [map_mul]
    exact mul_le_mul (pole_bound_base h w i) (PVU.le_size X.toPV w y i) (w.v.nonneg _) (Sl.nonneg (baseSlack X) w)
  · rw [Finset.card_univ]
    have := mul_le_mul_of_nonneg_right (card_le_base X w)
      (mul_nonneg (Sl.nonneg (baseSlack X) w) (PVU.size_pos X.toPV w y).le)
    simpa [pow_two, mul_assoc] using this

lemma Conjectures.Bsd.ShaAvArenaV2.MX.Pole.budget_zero (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b) (w : World) :
    Budget X b 0 w 1 := by
  refine ⟨le_rfl, ?_⟩
  simpa only [h.zero, map_one, mul_one] using size_zero_le X w

lemma Conjectures.Bsd.ShaAvArenaV2.MX.Pole.budget_proximity (h : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b) (hy : b ⬝ᵥ X.coord y ≠ 0) (w : World) :
    Budget X b y w (proximity X b y w) := by
  have hv : 0 < w.v (b ⬝ᵥ X.coord y) := w.v.pos hy
  have hwt : 0 < X.weight w y := av_weight_pos X w y
  have hup : X.weight w y * X.size w y ≤ X.slack w := av_weight_upper X w y
  have hsb : X.slack w ≤ baseSlack X w := slack_le_base X w
  have hbd : w.v (b ⬝ᵥ X.coord y) ≤ baseSlack X w ^ 2 * X.size w y := pole_bound_dot h w y
  constructor
  · rw [proximity, one_le_div (mul_pos hwt hv)]
    calc X.weight w y * w.v (b ⬝ᵥ X.coord y)
        ≤ X.weight w y * (baseSlack X w ^ 2 * X.size w y) :=
          mul_le_mul_of_nonneg_left hbd hwt.le
      _ = baseSlack X w ^ 2 * (X.weight w y * X.size w y) := by ring
      _ ≤ baseSlack X w ^ 2 * X.slack w := mul_le_mul_of_nonneg_left hup (sq_nonneg _)
      _ ≤ baseSlack X w ^ 2 * baseSlack X w := mul_le_mul_of_nonneg_left hsb (sq_nonneg _)
      _ = baseSlack X w ^ 3 := by ring
  · rw [proximity, show X.slack w * (baseSlack X w ^ 3 / (X.weight w y * w.v (b ⬝ᵥ X.coord y))) *
        w.v (b ⬝ᵥ X.coord y) = (X.slack w * baseSlack X w ^ 3) / X.weight w y by field_simp]
    have hspos : 0 < X.slack w := Sl.pos X.slack w
    rw [le_div_iff₀ hwt]
    calc X.size w y * X.weight w y
        = X.weight w y * X.size w y := mul_comm _ _
      _ ≤ X.slack w := hup
      _ ≤ X.slack w * baseSlack X w ^ 3 :=
          le_mul_of_one_le_right hspos.le (one_le_pow₀ (Sl.one_le (baseSlack X) w))

/-! ### Eval/Gauss -/

variable {σ τ : Type*} [Finite σ] {R S B M : ℝ} {F G H : MvPowerSeries σ ℂ}

lemma gauss_homogeneous {ι : Type*} {P : MvPolynomial ι ℂ} {n : ℕ}
    {r : σ → ℝ} {x : ι → MvPowerSeries σ ℂ}
    (hP : P.IsHomogeneous n) (hB : 0 ≤ B)
    (hc : ∀ d, w.v (P.coeff d) ≤ M) (hx : ∀ i, w.Gauss r (x i) B) :
    w.Gauss r (MvPolynomial.aeval x P)
      (w.loss P.support.card * M * B ^ n) :=
  (w.hasSeries_aeval P fun i => (hx i).converges.hasSeries).gauss fun _ hy =>
    W.v_eval_le_of_isHomogeneous w hP hB hc fun i => (hx i).bound _ hy

/-- Sup bound with reciprocal radius parameter. -/
abbrev Control (w : World) (R : ℝ) (F : MvPowerSeries σ ℂ) (B : ℝ) :=
  w.Gauss (fun _ => R⁻¹) F B

namespace Control

omit [Finite σ] in
lemma relax (h : Control w R F B) (hR : 0 < R) (hle : R ≤ S) :
    Control w S F B :=
  h.restrict fun _ => inv_anti₀ hR hle

lemma rename [Finite τ] (h : Control w R F B) (hR : 0 < R) (f : σ → τ) :
    Control w R (rename f F) B := by
  rw [rename_eq_subst]
  exact h.subst (fun i => w.gauss_X _ (f i)) (fun _ => inv_pos.mpr hR) (by simp)

private lemma lower (h : Control w R F B) (hR : 0 < R)
    (hB : 1 ≤ B) (hM : 1 ≤ M) :
    Control w (R * (w.loss 2 * B * M)) (F - C (constantCoeff F)) M⁻¹ := by
  have hc : w.v (constantCoeff F) ≤ B := by
    simpa using h.coeff_uniform (inv_pos.mpr hR) 0
  have hsub := h.sub ((w.gauss_C _ _).mono hc)
  rw [max_self] at hsub
  have hl2 : 1 ≤ w.loss 2 := by cases w <;> norm_num [World.loss]
  have ha : 1 ≤ w.loss 2 * B * M :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hl2 hB) hM
  have hsh := hsub.shrink (by simp) (inv_pos.mpr (one_pos.trans_le ha))
    (inv_le_one_of_one_le₀ ha)
  unfold Control
  rw [mul_inv_rev]
  have hpos_a : 0 < w.loss 2 * B * M := one_pos.trans_le ha
  have hpos_M : 0 < M := one_pos.trans_le hM
  have hle : (w.loss 2 * B * M)⁻¹ * (w.loss 2 * B) = M⁻¹ := by field_simp
  exact hsh.mono (le_of_eq hle)

lemma sharpen (h : Control w R F B) (hR : 0 < R)
    (hB : 1 ≤ B) (hc : w.v (constantCoeff F) ≤ 1) :
    Control w (R * (w.loss 2 * B)) F (w.loss 2) := by
  have h' := h.lower hR hB (le_refl (1 : ℝ))
  rw [mul_one, inv_one] at h'
  simpa only [sub_add_cancel, max_self, mul_one] using
    h'.add ((w.gauss_C _ _).mono hc)

lemma reciprocal (h : Control w R F B) (hR : 0 < R)
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hc : M⁻¹ ≤ w.v (constantCoeff F))
    (hs : R * (w.loss 2 ^ 2 * B * M) ≤ S) :
    Control w S F⁻¹ (w.loss 2 * M) := by
  have hl2 : 1 ≤ w.loss 2 := by cases w <;> norm_num [World.loss]
  have h' := h.lower hR hB (M := w.loss 2 * M) (one_le_mul_of_one_le_of_one_le hl2 hM)
  have h'' := h'.inv_loss (inv_pos.mpr (mul_pos (one_pos.trans_le hl2) (one_pos.trans_le hM))) (by
    have hpos_l : 0 < w.loss 2 := one_pos.trans_le hl2
    have hpos_M : 0 < M := one_pos.trans_le hM
    have hmul : w.loss 2 * (w.loss 2 * M)⁻¹ = M⁻¹ := by field_simp
    rwa [hmul])
  rw [inv_inv] at h''
  have hpos_R : 0 < R * (w.loss 2 * B * (w.loss 2 * M)) := by positivity
  have hs' : R * (w.loss 2 * B * (w.loss 2 * M)) ≤ S := by linarith
  exact relax h'' hpos_R hs'

lemma ratio (hF : Control w R F B) (hG : Control w R G B) (hR : 0 < R)
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hc : M⁻¹ ≤ w.v (constantCoeff G))
    (he : H * G = F) (hh : w.v (constantCoeff H) ≤ 1)
    (hs : R * (w.loss 2 ^ 2 * B * M) ^ 2 ≤ S) :
    Control w S H (w.loss 2) := by
  have hl2 : 1 ≤ w.loss 2 := by cases w <;> norm_num [World.loss]
  have h1 : 1 ≤ w.loss 2 ^ 2 * B * M :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl2) hB) hM
  have hle : R ≤ R * (w.loss 2 ^ 2 * B * M) := le_mul_of_one_le_right hR.le h1
  have h := (hF.relax hR hle).mul (hG.reciprocal hR hB hM hc le_rfl)
  have hn : constantCoeff G ≠ 0 := by
    intro hz; rw [hz, map_zero] at hc
    linarith [inv_pos.mpr (one_pos.trans_le hM)]
  rw [← he, mul_assoc H, MvPowerSeries.mul_inv_cancel G hn, mul_one] at h
  have hBM : 1 ≤ B * (w.loss 2 * M) :=
    one_le_mul_of_one_le_of_one_le hB (one_le_mul_of_one_le_of_one_le hl2 hM)
  have hshar := sharpen h (hR.trans_le hle) hBM hh
  have heq : R * (w.loss 2 ^ 2 * B * M) * (w.loss 2 * (B * (w.loss 2 * M))) =
      R * (w.loss 2 ^ 2 * B * M) ^ 2 := by ring
  exact hshar.relax (mul_pos (hR.trans_le hle) (mul_pos (one_pos.trans_le hl2) (one_pos.trans_le hBM)))
    (by linarith [heq, hs])

end Control

/-! ### Eval/Bounded -/

structure Enough (X : AV) (w : World) (K : ℝ) : Prop where
  base : baseSlack X w ≤ K
  dup (i) : w.loss (X.dup i).support.card ≤ K
  add (i j) : w.loss (X.addPoly i j).support.card ≤ K

lemma enough_exists (X : AV) : ∃ s : Slack, ∀ w, Enough X w (s w) := by
  obtain ⟨d, hd⟩ := Sl.uniform fun i => Sl.arch (X.dup i).support.card
  obtain ⟨a, ha⟩ := Sl.uniform fun p : X.ι × X.ι =>
    Sl.arch (X.addPoly p.1 p.2).support.card
  refine ⟨baseSlack X ⊔ d ⊔ a, fun w => ?_⟩
  rw [sup_apply', sup_apply']
  exact ⟨(le_max_left ..).trans (le_max_left ..),
    fun i => le_max_of_le_left (le_max_of_le_right ((Sl.loss_le_arch ..).trans (hd i w))),
    fun i j => le_max_of_le_right ((Sl.loss_le_arch ..).trans (ha (i, j) w))⟩

namespace Enough

lemma mono {K : ℝ} (h : Enough X w K) (hle : K ≤ S) : Enough X w S :=
  ⟨h.base.trans hle, fun i => (h.dup i).trans hle, fun i j => (h.add i j).trans hle⟩

lemma one {K : ℝ} (h : Enough X w K) : 1 ≤ K := (Sl.one_le ..).trans h.base

lemma pos {K : ℝ} (h : Enough X w K) : 0 < K := one_pos.trans_le h.one

lemma slack {K : ℝ} (h : Enough X w K) : X.slack w ≤ K := (slack_le_base ..).trans h.base

lemma loss {K : ℝ} (h : Enough X w K) : w.loss 2 ≤ K := (two_le_base ..).trans h.base

lemma card {K : ℝ} (h : Enough X w K) : w.loss (Fintype.card X.ι) ≤ K :=
  (card_le_base ..).trans h.base

end Enough

variable {t u : X.Arc σ}

lemma aff_cc_le {i} (hi : X.Peak w t.base i) (j) :
    w.v (MvPowerSeries.constantCoeff (t.aff i j)) ≤ 1 := by
  rw [← Aug.res_series, t.res_aff, PVX.aff, map_div₀, hi]
  have hpos : 0 < X.size w t.base := PVU.size_pos X.toPV w t.base
  rw [div_le_one hpos]
  exact PVU.le_size X.toPV w t.base j

structure PeakBound (w : World) (R : ℝ) (t : X.Arc σ) : Prop where
  one : 1 ≤ R
  bound {i} : X.Peak w t.base i → ∀ j, Control w R (t.aff i j) (w.loss 2)

namespace PeakBound

lemma pos (h : PeakBound w R t) : 0 < R := one_pos.trans_le h.one

lemma relax (h : PeakBound w R t) (hle : R ≤ S) : PeakBound w S t :=
  ⟨h.one.trans hle, fun hi j => (h.bound hi j).relax h.pos hle⟩

lemma lift (w : World) (x : X) (hR : 1 ≤ R) : PeakBound w R (X.lift x : X.Arc σ) := by
  refine ⟨hR, fun {i} hi j => ?_⟩
  have hc := aff_cc_le hi j
  rw [PV.lift, PV.Inf.map_aff] at hc ⊢
  rw [Algebra.ofId_apply, MvPowerSeries.algebraMap_apply] at hc ⊢
  rw [MvPowerSeries.constantCoeff_C] at hc
  have hl2 : 1 ≤ w.loss 2 := by cases w <;> norm_num [World.loss]
  exact (w.gauss_C _ _).mono (hc.trans hl2)

lemma zero (w : World) (hR : 1 ≤ R) : PeakBound w R (0 : X.Arc σ) :=
  lift w 0 hR

lemma rename [Finite τ] (h : PeakBound w R t) (f : σ → τ) :
    PeakBound w R (t.rename f) :=
  ⟨h.one, fun hi j => by rw [t.rename_aff]; exact (h.bound hi j).rename h.pos f⟩

lemma of_coord {K : ℝ} (h : ∀ i, Control w R (t.coord i) K)
    (hR : 1 ≤ R) (hK : Enough X w K) : PeakBound w (R * K ^ 6) t := by
  refine ⟨one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ hK.one), fun {i} hi j => ?_⟩
  refine (h j).ratio (h i) (one_pos.trans_le hR) hK.one (le_refl 1) ?_
    (t.aff_mul_coord (PeakAux.peak_ne hi) j) (aff_cc_le hi j) ?_
  · rw [inv_one, t.constantCoeff_coord, hi]
    exact PVU.one_le_size X.toPV w _
  · have hl2 : w.loss 2 ≤ K := hK.loss
    have hl2_nn : 0 ≤ w.loss 2 := by cases w <;> norm_num [World.loss]
    have hKpos : 0 < K := hK.pos
    have h1 : w.loss 2 ^ 2 * K * 1 ≤ K ^ 3 := by
      calc w.loss 2 ^ 2 * K * 1 ≤ K ^ 2 * K * 1 := by gcongr
        _ = K ^ 3 := by ring
    have h2 : (w.loss 2 ^ 2 * K * 1) ^ 2 ≤ K ^ 6 := by
      calc (w.loss 2 ^ 2 * K * 1) ^ 2 ≤ (K ^ 3) ^ 2 := by gcongr
        _ = K ^ 6 := by ring
    exact mul_le_mul_of_nonneg_left h2 (one_pos.trans_le hR).le

/-! ### Eval/Add -/

private noncomputable def chart (t u : X.Arc σ) (i j k l : X.ι) : MvPowerSeries σ ℂ :=
  MvPolynomial.aeval ((t.pair u).aff (toLex (α := X.ι × X.ι) (i, j))) (X.addPoly k l)

private lemma chart_eq {i j k l : X.ι} :
    chart t u i j k l = Ring.inverse (t.coord i * u.coord j) ^ 2 *
      (t.para u * (t + u).coord k * (t - u).coord l) := by
  exact ((t.pair u).aeval_aff (AVX.addPoly_homogeneous X k l) (toLex (α := X.ι × X.ι) (i, j))).trans (by rw [t.addPoly_eval, t.pair_coord])

private lemma chart_div {i j k l : X.ι} (hk : X.coord (t + u).base k ≠ 0) (k' : X.ι) :
    (t + u).aff k k' * chart t u i j k l = chart t u i j k' l := by
  rw [chart_eq, chart_eq, ← (t + u).aff_mul_coord hk k']
  ring

private lemma chart_lower {K : ℝ} {i j k l : X.ι}
    (hi : X.Peak w t.base i) (hj : X.Peak w u.base j)
    (hk : X.Peak w (t + u).base k) (hl : X.Peak w (t - u).base l)
    (hK : Enough X w K) :
    (K ^ 6)⁻¹ ≤ w.v (MvPowerSeries.constantCoeff (chart t u i j k l)) := by
  rw [PV.Inf.base_add] at hk
  rw [PV.Inf.base_sub] at hl
  rw [← Aug.res_series, chart_eq]
  simp only [map_mul, map_pow, map_inv₀, Aug.res_inverse, PV.Inf.reduce, PV.Inf.res_para,
    PV.Inf.base_add, PV.Inf.base_sub]
  rw [hi, hj, hk, hl]
  have hst : 0 < X.size w t.base := PVU.size_pos X.toPV w t.base
  have hsu : 0 < X.size w u.base := PVU.size_pos X.toPV w u.base
  have hpara : w.v (X.para t.base u.base) * X.weight w t.base ^ 2 * X.weight w u.base ^ 2 =
      X.weight w (t.base + u.base) * X.weight w (t.base - u.base) :=
    av_weight_para X w t.base u.base
  have hut := av_weight_upper X w t.base
  have huu := av_weight_upper X w u.base
  have hlk := av_weight_lower X w (t.base + u.base)
  have hll := av_weight_lower X w (t.base - u.base)
  have hwt_pos : 0 < X.weight w t.base := av_weight_pos X w t.base
  have hwu_pos : 0 < X.weight w u.base := av_weight_pos X w u.base
  have hsK : X.slack w ≤ K := hK.slack
  have hspos : 0 < X.slack w := Sl.pos X.slack w
  have hKpos : 0 < K := hK.pos
  have hprod_eq : (X.size w t.base * X.size w u.base)⁻¹ ^ 2 *
      (w.v (X.para t.base u.base) * X.size w (t.base + u.base) * X.size w (t.base - u.base)) =
      (X.weight w (t.base + u.base) * X.size w (t.base + u.base)) *
      (X.weight w (t.base - u.base) * X.size w (t.base - u.base)) /
      ((X.weight w t.base * X.size w t.base) ^ 2 * (X.weight w u.base * X.size w u.base) ^ 2) := by
    have hpa : w.v (X.para t.base u.base) =
        X.weight w (t.base + u.base) * X.weight w (t.base - u.base) /
        (X.weight w t.base ^ 2 * X.weight w u.base ^ 2) := by
      rw [eq_div_iff (by positivity)]; linarith [hpara]
    rw [hpa]; field_simp
  rw [hprod_eq, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hnum_low : (X.slack w)⁻¹ ^ 2 ≤
      (X.weight w (t.base + u.base) * X.size w (t.base + u.base)) *
      (X.weight w (t.base - u.base) * X.size w (t.base - u.base)) := by
    have hnn : 0 ≤ X.weight w (t.base + u.base) * X.size w (t.base + u.base) :=
      mul_nonneg (av_weight_pos X w _).le (PVU.size_pos X.toPV w _).le
    simpa [pow_two] using mul_le_mul hlk hll (inv_nonneg.mpr hspos.le) hnn
  have hden_up : (X.weight w t.base * X.size w t.base) ^ 2 * (X.weight w u.base * X.size w u.base) ^ 2 ≤
      X.slack w ^ 4 := by
    have h1 := pow_le_pow_left₀ (by positivity) hut 2
    have h2 := pow_le_pow_left₀ (by positivity) huu 2
    calc _ ≤ X.slack w ^ 2 * X.slack w ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = X.slack w ^ 4 := by ring
  calc 1 * ((X.weight w t.base * X.size w t.base) ^ 2 * (X.weight w u.base * X.size w u.base) ^ 2)
      ≤ X.slack w ^ 4 := by linarith [hden_up]
    _ = X.slack w ^ 6 * (X.slack w)⁻¹ ^ 2 := by field_simp
    _ ≤ K ^ 6 * ((X.weight w (t.base + u.base) * X.size w (t.base + u.base)) *
        (X.weight w (t.base - u.base) * X.size w (t.base - u.base))) :=
        mul_le_mul (pow_le_pow_left₀ hspos.le hsK 6) hnum_low (sq_nonneg _) (pow_nonneg hKpos.le 6)
    _ = ((X.weight w (t.base + u.base) * X.size w (t.base + u.base)) *
        (X.weight w (t.base - u.base) * X.size w (t.base - u.base))) * K ^ 6 := mul_comm _ _

private lemma chart_control {K : ℝ} {i j : X.ι} (ht : PeakBound w R t) (hu : PeakBound w R u)
    (hi : X.Peak w t.base i) (hj : X.Peak w u.base j)
    (hK : Enough X w K) (k l : X.ι) :
    Control w R (chart t u i j k l) (K ^ 6) := by
  have ha (ij) : Control w R ((t.pair u).aff (toLex (α := X.ι × X.ι) (i, j)) ij) (K ^ 2) := by
    obtain ⟨⟨i', j'⟩, rfl⟩ := (toLex (α := X.ι × X.ι)).surjective ij
    have he : (t.pair u).aff (toLex (α := X.ι × X.ι) (i, j)) (toLex (α := X.ι × X.ι) (i', j')) =
        t.aff i i' * u.aff j j' := by
      simp only [PV.Inf.aff, PV.Inf.pair_coord, series_inverse, series_inv_mul]
      exact mul_mul_mul_comm ..
    rw [he]
    have hl2 := hK.loss
    have hl2_nn : 0 ≤ w.loss 2 := by cases w <;> norm_num [World.loss]
    exact ((ht.bound hi i').mul (hu.bound hj j')).mono (by nlinarith [hl2, hl2_nn])
  have hg := gauss_homogeneous (AVX.addPoly_homogeneous X k l) (sq_nonneg K)
    (av_addPoly_coeff_le X w k l) ha
  refine hg.mono ?_
  have h1 := hK.add k l
  have h2 := hK.slack
  have h2_nn : 0 ≤ X.slack w := Sl.nonneg X.slack w
  calc w.loss (X.addPoly k l).support.card * X.slack w * (K ^ 2) ^ 2
      ≤ K * K * K ^ 4 := by
        have h12 : w.loss (X.addPoly k l).support.card * X.slack w ≤ K * K :=
          mul_le_mul h1 h2 h2_nn hK.pos.le
        have hpow : (K ^ 2) ^ 2 = K ^ 4 := by ring
        rw [hpow]
        exact mul_le_mul_of_nonneg_right h12 (by positivity)
    _ = K ^ 6 := by ring

lemma add {K : ℝ} (ht : PeakBound w R t) (hu : PeakBound w R u) (hK : Enough X w K) :
    PeakBound w (R * K ^ 28) (t + u) := by
  obtain ⟨i, hi⟩ := PeakAux.pv_exists_peak X.toPV w t.base
  obtain ⟨j, hj⟩ := PeakAux.pv_exists_peak X.toPV w u.base
  obtain ⟨l, hl⟩ := PeakAux.pv_exists_peak X.toPV w (t - u).base
  have hc := chart_control ht hu hi hj hK
  have hp := one_le_pow₀ (n := 6) hK.one
  refine ⟨one_le_mul_of_one_le_of_one_le ht.one (one_le_pow₀ hK.one), fun {k} hk k' => ?_⟩
  refine (hc k' l).ratio (hc k l) ht.pos hp hp (chart_lower hi hj hk hl hK)
    (chart_div (PeakAux.peak_ne hk) k') (aff_cc_le hk k') ?_
  have hl2 : w.loss 2 ≤ K := hK.loss
  have hl2_nn : 0 ≤ w.loss 2 := by cases w <;> norm_num [World.loss]
  have hbase : w.loss 2 ^ 2 * K ^ 6 * K ^ 6 ≤ K ^ 14 := by
    calc w.loss 2 ^ 2 * K ^ 6 * K ^ 6 ≤ K ^ 2 * K ^ 6 * K ^ 6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hl2_nn hl2 2) (by positivity)) (by positivity)
      _ = K ^ 14 := by ring
  have hsq : (w.loss 2 ^ 2 * K ^ 6 * K ^ 6) ^ 2 ≤ K ^ 28 := by
    calc _ ≤ (K ^ 14) ^ 2 := pow_le_pow_left₀ (by positivity) hbase 2
      _ = K ^ 28 := by ring
  exact mul_le_mul_of_nonneg_left hsq ht.pos.le

/-! ### Eval/Iterate -/

private lemma dup_lower {K : ℝ} {i j : X.ι} (hi : X.Peak w t.base i)
    (hj : X.Peak w ((2 : ℕ) • t).base j) (hK : Enough X w K) :
    (K ^ 5)⁻¹ ≤ w.v (MvPowerSeries.constantCoeff (transition t i j 1)) := by
  rw [PV.Inf.base_nsmul] at hj
  rw [transition, pow_one, pow_one, pow_one, ← series_inverse, ← Aug.res_series]
  simp only [map_mul, map_pow, map_inv₀, Aug.res_inverse, PV.Inf.reduce, PV.Inf.res_normer,
    PV.Inf.base_nsmul]
  rw [hi, hj]
  have he := av_weight_normer_nat X w 2 t.base
  norm_num at he
  have hut := av_weight_upper X w t.base
  have hlj := av_weight_lower X w ((2 : ℕ) • t.base)
  have hwt_pos : 0 < X.weight w t.base := av_weight_pos X w t.base
  have hst_pos : 0 < X.size w t.base := PVU.size_pos X.toPV w t.base
  have hspos : 0 < X.slack w := Sl.pos X.slack w
  have hsK : X.slack w ≤ K := hK.slack
  have hKpos : 0 < K := hK.pos
  have hprod_eq : (X.size w t.base)⁻¹ ^ 4 * (w.v (X.normer 2 t.base) * X.size w ((2 : ℕ) • t.base)) =
      (X.weight w ((2 : ℕ) • t.base) * X.size w ((2 : ℕ) • t.base)) /
      (X.weight w t.base * X.size w t.base) ^ 4 := by
    have hn : w.v (X.normer 2 t.base) = X.weight w ((2 : ℕ) • t.base) / X.weight w t.base ^ 4 := by
      rw [eq_div_iff (pow_ne_zero 4 hwt_pos.ne')]; linarith [he]
    rw [hn]; field_simp
  rw [hprod_eq, inv_eq_one_div, div_le_div_iff₀ (pow_pos hKpos 5) (pow_pos (mul_pos hwt_pos hst_pos) 4)]
  have hden : (X.weight w t.base * X.size w t.base) ^ 4 ≤ X.slack w ^ 4 :=
    pow_le_pow_left₀ (mul_nonneg hwt_pos.le hst_pos.le) hut 4
  calc 1 * (X.weight w t.base * X.size w t.base) ^ 4
      ≤ X.slack w ^ 4 := by linarith [hden]
    _ = X.slack w ^ 5 * (X.slack w)⁻¹ := by field_simp
    _ ≤ K ^ 5 * (X.weight w ((2 : ℕ) • t.base) * X.size w ((2 : ℕ) • t.base)) :=
        mul_le_mul (pow_le_pow_left₀ hspos.le hsK 5) hlj (inv_nonneg.mpr hspos.le) (pow_nonneg hKpos.le 5)
    _ = (X.weight w ((2 : ℕ) • t.base) * X.size w ((2 : ℕ) • t.base)) * K ^ 5 := mul_comm _ _

private lemma dup_control {K : ℝ} {i : X.ι} (ht : PeakBound w R t)
    (hi : X.Peak w t.base i) (hK : Enough X w K) (j : X.ι) :
    Control w R (transition t i j 1) (K ^ 6) := by
  rw [transition_one]
  have hl2 : w.loss 2 ≤ K := hK.loss
  have hg := gauss_homogeneous (AVX.mulPoly_homogeneous X 2 j) hK.pos.le (av_dup_coeff_le X w j)
    (fun r => (ht.bound hi r).mono hl2)
  refine hg.mono ?_
  have h1 := hK.dup j
  have h2 := hK.slack
  have h2_nn : 0 ≤ X.slack w := Sl.nonneg X.slack w
  calc w.loss (X.dup j).support.card * X.slack w * K ^ 4
      ≤ K * K * K ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h2_nn hK.pos.le) (by positivity)
    _ = K ^ 6 := by ring

private lemma step {K : ℝ} {i j : X.ι} (ht : PeakBound w R t) (hi : X.Peak w t.base i)
    (hj : X.Peak w ((2 : ℕ) • t).base j) (hK : Enough X w K) :
    Control w (R * K ^ 28) (transition t i j 1)⁻¹ (K ^ 6) := by
  have hl2 : w.loss 2 ≤ K := hK.loss
  have hl2_nn : 0 ≤ w.loss 2 := by cases w <;> norm_num [World.loss]
  have hKpos : 0 < K := hK.pos
  refine ((ht.dup_control hi hK j).reciprocal ht.pos (one_le_pow₀ hK.one)
    (one_le_pow₀ hK.one) (dup_lower hi hj hK) ?_).mono (by
      calc w.loss 2 * K ^ 5 ≤ K * K ^ 5 := by gcongr
        _ = K ^ 6 := by ring)
  have h1 : w.loss 2 ^ 2 * K ^ 6 * K ^ 5 ≤ K ^ 13 := by
    calc w.loss 2 ^ 2 * K ^ 6 * K ^ 5 ≤ K ^ 2 * K ^ 6 * K ^ 5 := by gcongr
      _ = K ^ 13 := by ring
  have h2 : K ^ 13 ≤ K ^ 28 := pow_le_pow_right₀ hK.one (by omega)
  exact mul_le_mul_of_nonneg_left (h1.trans h2) ht.pos.le

lemma iterate {K : ℝ} {i : X.ι} (ht : PeakBound w R t) (hi : X.Peak w t.base i)
    (hK : Enough X w K) (l : ℕ) :
    PeakBound w (R * (K ^ 28) ^ l) ((2 ^ l : ℕ) • t) ∧
      ∃ j, X.Peak w ((2 ^ l : ℕ) • t).base j ∧
        Control w (R * (K ^ 28) ^ l) (transition t i j l)⁻¹ ((K ^ 6) ^ (4 ^ l - 1)) := by
  induction l with
  | zero =>
    simp only [pow_zero, mul_one, one_smul, tsub_self]
    refine ⟨ht, i, hi, ?_⟩
    rw [transition_zero t (PeakAux.peak_ne hi)]
    simpa [Control] using w.gauss_one (fun _ : σ => R⁻¹)
  | succ l ih =>
    rw [pow_succ (K ^ 28), ← mul_assoc, pow_succ' 2, mul_smul]
    obtain ⟨hb, j, hj, hc⟩ := ih
    obtain ⟨k, hk⟩ := PeakAux.pv_exists_peak X.toPV w ((2 : ℕ) • ((2 ^ l : ℕ) • t)).base
    refine ⟨?_, k, hk, ?_⟩
    · rw [two_smul]
      exact hb.add hb hK
    · rw [transition_succ t l (PeakAux.peak_ne hi) (PeakAux.peak_ne hj) k, series_inv_mul, series_inv_pow]
      have hle : R * (K ^ 28) ^ l ≤ R * (K ^ 28) ^ l * K ^ 28 :=
        le_mul_of_one_le_right hb.pos.le (one_le_pow₀ hK.one)
      refine (((hc.relax hb.pos hle).pow 4).mul (hb.step hj hk hK)).mono ?_
      rw [← pow_mul (K ^ 6), ← pow_succ]
      apply pow_le_pow_right₀ (one_le_pow₀ hK.one)
      have : 0 < 4 ^ l := by positivity
      rw [pow_succ]
      omega

/-! ### Eval/Local -/

private lemma pole_lower {K : ℝ} {i : X.ι} (hi : X.Peak w t.base i)
    (hK : Enough X w K) (hb : Budget X b t.base w D) :
    (K * D)⁻¹ ≤ w.v (MvPowerSeries.constantCoeff (affinePole b t i)) := by
  have hcc := congrArg MvPowerSeries.constantCoeff (affinePole_eq b t (PeakAux.peak_ne hi))
  simp only [map_mul, map_sum, PV.Inf.constantCoeff_coord, MvPowerSeries.constantCoeff_C]
    at hcc
  have hc := hb.cover
  rw [dotProduct, ← hcc] at hc
  have hcc' : w.v (MvPowerSeries.constantCoeff (affinePole b t i)) * X.size w t.base =
      w.v (∑ j, b j * X.coord t.base j) := by
    have := congrArg w.v hcc
    rwa [map_mul, hi] at this
  have hspos : 0 < X.size w t.base := PVU.size_pos X.toPV w t.base
  have hKD : 0 < K * D := mul_pos hK.pos hb.pos
  rw [inv_le_iff_one_le_mul₀ hKD]
  have h1 : X.size w t.base ≤ K * D * (w.v (MvPowerSeries.constantCoeff (affinePole b t i)) * X.size w t.base) := by
    rw [hcc', ← hcc]
    exact hc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK.slack hb.pos.le) (w.v.nonneg _))
  have h1' : 1 * X.size w t.base ≤ (w.v (MvPowerSeries.constantCoeff (affinePole b t i)) * (K * D)) * X.size w t.base := by
    linarith [h1]
  exact le_of_mul_le_mul_right h1' hspos

private lemma word {K : ℝ} (ht : PeakBound w R t)
    {i} (hi : X.Peak w t.base i) (hK : Enough X w K)
    {d : ℕ} (a : Fin d → X.ι) :
    Control w R (∏ r, t.aff i (a r)) (K ^ d) := by
  simpa using w.gauss_prod Finset.univ (b := fun _ => K)
    (fun r _ => (ht.bound hi (a r)).mono hK.loss)

private lemma combine {K : ℝ} {e : ℕ} (hK : 1 ≤ K) (hD : 1 ≤ D) (he : e ≠ 0)
    (hs : K ^ 7 * D ≤ S) (m n : ℕ) :
    (K ^ (e * m) * ((K ^ 2 * D) * (K ^ 6) ^ (e - 1)) ^ m) *
      (K ^ n * (K ^ 2 * D) ^ n) ≤ S ^ (e * m + n) := by
  have hp : 0 < K := one_pos.trans_le hK
  have hp' : 0 < D := one_pos.trans_le hD
  have sp : 0 < S := (by positivity : 0 < K ^ 7 * D).trans_le hs
  have hs₁ : K * (K ^ 2 * D) ≤ S := by
    have : K ^ 3 ≤ K ^ 7 := pow_le_pow_right₀ hK (by omega)
    nlinarith [hs, hp', mul_le_mul_of_nonneg_right this hp'.le]
  have hs₂ : K * K ^ 6 ≤ S := by
    have : K ^ 7 * 1 ≤ K ^ 7 * D := mul_le_mul_of_nonneg_left hD (by positivity)
    linarith [hs]
  rw [pow_add, pow_mul, pow_mul, ← mul_pow _ _ m, ← mul_pow _ _ n]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ m)
    (pow_le_pow_left₀ (by positivity) hs₁ n) (by positivity) (by positivity)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  rw [pow_succ' K e, pow_succ' S e, Nat.succ_sub_one,
    mul_mul_mul_comm K, ← mul_pow _ _ e]
  exact mul_le_mul hs₁ (pow_le_pow_left₀ (by positivity) hs₂ e) (by positivity) sp.le

private lemma inv_affinePole {K : ℝ} {L : OAI.NumberTheory.ShaFiniteness.Amb} (ht : PeakBound w R t)
    {i} (hi : X.Peak w t.base i) (hK : Enough X w K)
    (hp : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X L b) (hb : Budget X b t.base w D)
    (hs : R * (K ^ 6 * D) ≤ S) :
    Control w S (affinePole b t i)⁻¹ (K ^ 2 * D) := by
  have hl2 : w.loss 2 ≤ K := hK.loss
  have hl2_nn : 0 ≤ w.loss 2 := by cases w <;> norm_num [World.loss]
  have hKpos : 0 < K := hK.pos
  have hDpos : 0 < D := hb.pos
  have hc : Control w R (affinePole b t i) (K ^ 3) := by
    refine (w.gauss_sum Finset.univ (sq_nonneg K) ?_).mono ?_
    · intro j _
      exact ((w.gauss_C _ _).mul (ht.bound hi j)).mono
        (by
          have hb1 := pole_bound_base hp w j
          have hb2 := hb1.trans hK.base
          calc w.v (b j) * w.loss 2 ≤ K * K := mul_le_mul hb2 hl2 hl2_nn hK.pos.le
            _ = K ^ 2 := by ring)
    · rw [Finset.card_univ]
      calc w.loss (Fintype.card X.ι) * K ^ 2 ≤ K * K ^ 2 :=
            mul_le_mul_of_nonneg_right hK.card (sq_nonneg K)
        _ = K ^ 3 := by ring
  refine (hc.reciprocal ht.pos (one_le_pow₀ hK.one)
    (one_le_mul_of_one_le_of_one_le hK.one hb.one) (pole_lower hi hK hb) ?_).mono
    (by
      calc w.loss 2 * (K * D) ≤ K * (K * D) := by gcongr
        _ = K ^ 2 * D := by ring)
  have h1 : w.loss 2 ^ 2 * K ^ 3 * (K * D) ≤ K ^ 6 * D := by
    calc w.loss 2 ^ 2 * K ^ 3 * (K * D)
        ≤ K ^ 2 * K ^ 3 * (K * D) := by gcongr
      _ = K ^ 6 * D := by ring
  exact (mul_le_mul_of_nonneg_left h1 ht.pos.le).trans hs

lemma frame_atom {K : ℝ} {L : OAI.NumberTheory.ShaFiniteness.Amb} {l m n : ℕ} (ht : PeakBound w R t)
    (hK : Enough X w K) (hp : Conjectures.Bsd.ShaAvArenaV2.MX.Pole X L b)
    (hb : Budget X b ((2 ^ l : ℕ) • t.base) w D)
    (hr : R * (K ^ 28) ^ l * (K ^ 6 * D) ≤ S)
    (hs : K ^ 7 * D ≤ S) (a : Atom X l m n) :
    Control w S (frameEval X b l (m + n) t (atom X l m n a)) (S ^ (4 ^ l * m + n)) := by
  obtain ⟨i, hi⟩ := PeakAux.pv_exists_peak X.toPV w t.base
  obtain ⟨hu, j, hj, hT⟩ := ht.iterate hi hK l
  have hp' := hu.inv_affinePole hj hK hp (by rw [PV.Inf.base_nsmul]; exact hb) hr
  have hle : R * (K ^ 28) ^ l ≤ S :=
    (le_mul_of_one_le_right hu.pos.le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK.one) hb.one)).trans hr
  have hle' : R ≤ S := (le_mul_of_one_le_right ht.pos.le
    (one_le_pow₀ (one_le_pow₀ hK.one))).trans hle
  have hup := ((ht.relax hle').word hi hK a.1).mul
    ((hp'.mul (hT.relax hu.pos hle)).pow m)
  have hdown := ((hu.relax hle).word hj hK a.2).mul (hp'.pow n)
  rw [frameEval_affine b t l m n (PeakAux.peak_ne hi) (PeakAux.peak_ne hj)]
  exact (hup.mul hdown).mono (combine hK.one hb.one (by positivity) hs m n)

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.PeakBound
