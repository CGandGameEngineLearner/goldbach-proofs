import Conjectures.Bsd.ShaAvJetsComplete.M05Schedule
import Conjectures.Bsd.ShaAvJetsComplete.M06FiniteApi

/-!
Graded clearing and calibration of test matrices (`Clear` + `Calibrate`),
replacing `money only [...]` with explicit `ParamV` inequalities derived
directly from `Param.t_big` in `ClosureShaAvCoarseV1`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/SF/Jets/{Clear,Calibrate}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Jets
open Filter Real Matrix Classical

/-! ## Elementary `ParamV` lower bounds (replaces `money only`) -/

private lemma paramV_L_ge_ten (u : ParamV) : (10 : ℝ) ≤ u.L := by
  have ht : (1 : ℝ) ≤ (u.t : ℝ) := by
    have := u.base.t_big
    linarith [Real.one_le_exp (show (0 : ℝ) ≤ 1e100 by norm_num)]
  have hlog : Real.log u.X = (u.t : ℝ) * Real.log 2 := by
    change Real.log ((2 ^ u.t : ℕ) : ℝ) = _
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  change (10 : ℝ) ≤ Real.log u.X * 100
  rw [hlog]
  nlinarith

private lemma paramV_L_pos (u : ParamV) : (0 : ℝ) < u.L := by
  linarith [paramV_L_ge_ten u]

private lemma paramV_P_pos (u : ParamV) : (0 : ℝ) < u.P := by
  change (0 : ℝ) < (((2 ^ (u.t * (1 + u.dim)) : ℕ) : ℝ) ^ 100)
  positivity

private lemma pow_le_pow_factor (a : ℝ) (ha : 1 ≤ a) (m c b : ℕ) (hbc : c ≤ 2 * b) :
    (a ^ (100 * m)) ^ c ≤ (a ^ (100 * b * m)) ^ 2 := by
  rw [← pow_mul, ← pow_mul]
  apply pow_le_pow_right₀ ha
  calc 100 * m * c ≤ 100 * m * (2 * b) := Nat.mul_le_mul_left _ hbc
    _ = 100 * b * m * 2 := by ring

private lemma div_factor_aux (D L P : ℝ) (c : ℕ) (hP : 0 < P)
    (hDP : P ^ c ≤ D ^ 2) (hL : 1 ≤ L) :
    1 ≤ D ^ 2 * L ^ 3000 / P ^ c := by
  rw [le_div_iff₀ (pow_pos hP c), one_mul]
  exact hDP.trans (le_mul_of_one_le_right (sq_nonneg D) (one_le_pow₀ hL))

private lemma paramV_one_le_formalTau_factor (u : ParamV) :
    (1 : ℝ) ≤ (u.D : ℝ) ^ 2 * u.L ^ 3000 / u.P ^ Param.C := by
  have hD_eq : (u.D : ℝ) = (2 : ℝ) ^ (100 * Param.B * (u.t * (1 + u.dim))) := by
    unfold ParamV.D ParamV.big Param.D Param.pow2Aux
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have hP_eq : u.P = (2 : ℝ) ^ (100 * (u.t * (1 + u.dim))) := by
    unfold ParamV.P ParamV.big Param.P Param.X Param.r Param.pow2Aux
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]
  rw [hD_eq, hP_eq]
  exact div_factor_aux _ _ _ _ (pow_pos (by norm_num) _)
    (pow_le_pow_factor 2 (by norm_num) (u.t * (1 + u.dim)) Param.C Param.B (by decide))
    (by linarith [paramV_L_ge_ten u])

namespace Schedule

variable {K : Amb} [NumberField K] {ι : Type} {j k : ℕ}

section DebtScaling
variable (p : ι → Fin k) [DecidableEq ι] (D : Fin k → Divisor K)

lemma debt_scaling [Fintype ι] {E : Divisor K}
    (hn : 0 ≤ E) (h : ∀ i, -E ≤ D i ∧ D i ≤ E)
    {b : ℝ} (hb : 2 * E.deg + k * overhead K ≤ b) :
    Raw.Scaling b (diagDebt p D) := by
  refine ⟨IsUnit.of_mul_eq_one _ (debt_pay p D), ?_, isDiag_diagonal _⟩
  let extra i := twist (D i) - Divisor.prin (pay (D i))
  have he i : 0 ≤ extra i :=
    sub_nonneg.mpr ((Divisor.cost_iff (pay_ne _)).mp (pay_cost _))
  let F := E + Divisor.arch E.deg + ∑ i, extra i
  have hF : 0 ≤ F := add_nonneg (add_nonneg hn
    (by simpa using Divisor.arch_mono (Divisor.deg_mono hn)))
    (Finset.sum_nonneg (fun i _ => he i))
  refine ⟨_, Gr.wf_place F.cofinite, fun _ => hF _, ?_, fun w x y => ?_⟩
  · rw [Gr.asum_spec K _ F.cofinite, ← Divisor.deg_def]
    simpa [F, extra, deg_twist, two_mul] using hb
  rw [← Gr.place_abs, diagDebt, diagonal_apply]
  split
  case isFalse => exact Divisor.cost_zero _ _
  let i := p x
  apply (Divisor.cost_prin _).mono _ _
  rw [Divisor.prin_inv, show -Divisor.prin (pay (D i)) =
    D i + Divisor.arch (-((D i).deg + overhead K)) + extra i by
      unfold extra twist
      rw [map_neg]
      abel]
  refine add_le_add (add_le_add (h i).2 (Divisor.arch_mono ?_))
    (Finset.single_le_sum (fun i _ => he i) (Finset.mem_univ _))
  have hi := Divisor.deg_mono (h i).1
  rw [Divisor.deg_neg] at hi
  linarith only [hi, overhead_nn (K := K)]

end DebtScaling

variable {p : ι → Fin k} {M : Matrix ι ι K} {B H : ℝ}
    [DecidableEq ι] [Fintype ι] (S : Schedule j p M B H)

def clear : Matrix ι ι K := diagPay p S.row * M * diagPay p S.col

lemma clear_apply (x y) :
    S.clear x y = pay (S.row (p x)) * M x y * pay (S.col (p y)) := by
  simp [clear, diagPay]

lemma clear_unit (h : IsUnit M) : IsUnit S.clear :=
  ((diag_unit p S.row).mul h).mul (diag_unit p S.col)

lemma clear_ordered (h : Ordered p M) : Ordered p S.clear := by
  intro x y hne
  apply h
  rintro hz
  simp [S.clear_apply, hz] at hne

lemma scaling {b : ℝ}
    (hb : 2 * (((j : ℝ) + k) * B + H) + k * overhead K ≤ b) :
    ∃ L R, Raw.Scaling b L ∧ Raw.Scaling b R ∧ M = L * S.clear * R := by
  have he : 2 * S.cap.deg + k * overhead K ≤ b := by linarith only [hb, S.cap_deg]
  refine ⟨_, _, debt_scaling p _ S.cap_nonneg S.cap_row he,
    debt_scaling p _ S.cap_nonneg S.cap_col he, ?_⟩
  rw [clear, ← mul_assoc, ← mul_assoc, debt_pay, one_mul, mul_assoc, pay_debt, mul_one]

lemma clear_cost (x y) :
    (Divisor.arch ((S.row (p x) + S.col (p y)).deg + 2 * overhead K)).Cost (S.clear x y) := by
  rw [clear_apply]
  apply (((pay_cost _).mul (S.cost x y)).mul (pay_cost _)).mono
  rw [twist, twist, Divisor.deg_add, two_mul]
  simp only [map_add]
  exact le_of_eq (by abel)

lemma integral (x y) : IsIntegral ℤ (S.clear x y) :=
  (Divisor.cost_arch.mp (S.clear_cost x y)).1

lemma bound (ho : Ordered p M) {b : ℝ} (hb : B ≤ b)
    (h : 2 * H + 2 * overhead K ≤ j * (b - B)) (x y) (v : Arch K) :
    ‖v (S.clear x y)‖ ≤ exp (((j : ℝ) + (p y).val - (p x).val) * b) := by
  rcases eq_or_ne (S.clear x y) 0 with hz | hz
  · simp [hz, exp_nonneg]
  apply ((Divisor.cost_arch.mp (S.clear_cost x y)).2 v).trans
  have hle := S.clear_ordered ho x y hz
  have h₁ : ((p x).val : ℝ) ≤ (p y).val := by exact_mod_cast hle
  rw [exp_le_exp]
  linarith only [h, S.deg _ _ hle, mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hb)]

variable {u : ParamV} [IsGalois ℚ K] {A : ArenaV u K} {d : ℕ}

lemma localizes {N : Matrix ι ι ℂ} (hc : Copy M N)
    {point : ι → pGrid u d} {t ε τ τ' R}
    (hl : Raw.Localized A j (fun x => (p x).val) point t ε τ R N)
    (h : 2 * (((j : ℝ) + k) * B + H) + 2 * overhead K ≤ τ - τ') :
    LocalizesV A point t ε τ' R S.clear := by
  intro v
  obtain ⟨a, ha, hv⟩ := S.rate v
  obtain ⟨e, he, hl⟩ := hl v
  have em x y : e (N x y) = v (M x y) := by rw [← hc x y, he]
  obtain ⟨src, dst, h0, hs, hd, F, hF, hl⟩ := hl a ha (fun x y => by
    rw [em, hv]; exact S.cost x y (.arch v))
  let r x := v (pay (S.row (p x)))
  let c y := v (pay (S.col (p y)))
  refine ⟨src, dst, h0, hs, hd, diagonal r * F * diagonal c, ?_, fun x y => ?_⟩
  · exact (Nat.cast_le.mpr ((rank_mul_le_left ..).trans (rank_mul_le_right ..))).trans hF
  specialize hl x y
  rw [em, hv] at hl
  let err := (if dst (point x) = src (point y) then 0 else v (M x y)) - F x y
  suffices ‖r x * err * c y‖ ≤ exp (-τ') by
    simpa [r, c, err, clear_apply, mul_sub, sub_mul, mul_ite, ite_mul] using this
  rw [norm_mul, norm_mul]
  have hr : ‖r x‖ ≤ exp ((twist (S.row (p x))) (.arch v)) := pay_cost _ (.arch v)
  have hcy : ‖c y‖ ≤ exp ((twist (S.col (p y))) (.arch v)) := pay_cost _ (.arch v)
  apply (mul_le_mul (mul_le_mul hr hl (norm_nonneg _) (exp_nonneg _))
    hcy (norm_nonneg _) (by positivity)).trans
  rw [← exp_add, ← exp_add, exp_le_exp]
  simp only [twist, Divisor.sub_apply, Divisor.add_apply, Divisor.arch_arch]
  linarith only [Divisor.deg_mono (S.cap_row (p x)).2,
    Divisor.deg_mono (S.cap_col (p y)).2, S.cap_deg, h]

end Schedule

namespace Raw

variable {K : Amb} [NumberField K] {ι : Type} {j k : ℕ}

/-! ## Calibrating cleared tests (SF.Jets.Calibrate) -/

section QuoteHelpers
variable {b : ℝ}

lemma Cost.quote [IsGalois ℚ K] {M : Matrix ι ι K} {N : Matrix ι ι ℂ} (h : Cost N (j * b))
    (hc : Copy M N) (hj : (0 : ℝ) < j) :
    (Token.zero K).Quote j (fun _ => (0 : Fin 1)) M b := by
  obtain ⟨f, hf, h0, hb, h⟩ := h.tag hc
  refine ⟨_, Gr.wf_const_mul hf (j : ℝ)⁻¹, fun w => mul_nonneg (by positivity) (h0 w), ?_, ?_⟩
  · rwa [Gr.asum_const_mul, inv_mul_le_iff₀ hj]
  · intro w x y
    simpa [Token.weight, hj.ne'] using h w x y

lemma SlopedCost.quote [DecidableEq ι] [Fintype ι]
    {slope} {M : Matrix (ι × Fin k) (ι × Fin k) K}
    {N : Matrix ι ι (PowerSeries ℂ)}
    (h : SlopedCost j slope N b) (hc : Copy M (Jet.press k N)) {t : Token K}
    (ht : ∀ w, ¬ t.fast (ShaAvCoarseV1.place K w) → slope w = 0) :
    t.Quote j Prod.snd M b := by
  obtain ⟨hs, hs0, f, hf, h0, hb, h⟩ := h
  refine ⟨_, Gr.wf_add hf hs, fun w => add_nonneg (h0 w) (hs0 w), ?_, ?_⟩
  · have ha := Gr.asum_add (f := f) (g := slope)
    linarith [ha]
  intro w x y
  rw [hc x y, Jet.press_coeff]
  split
  next hle =>
    refine (h ..).trans ?_
    rw [Real.exp_le_exp, Token.weight]
    split
    · rw [add_sub_assoc, ← Nat.cast_sub hle]
      linarith only [mul_nonneg (Nat.cast_nonneg (y.2.val - x.2.val)) (h0 w),
        mul_nonneg (Nat.cast_nonneg j) (hs0 w)]
    next hv => simp [ht w hv]
  · simp [Real.exp_nonneg]

end QuoteHelpers

variable {u : ParamV} {d : ℕ}

/-- Sufficiently large scale for a fixed token. -/
structure Late (t : Token K) (j : ℕ) : Prop where
  one : (1 : ℝ) ≤ j
  coin : t.coin.deg ≤ j
  cost : Schedule.overhead K ≤ j

lemma eventually_late (t : Token K) : ∀ᶠ j in atTop, Late t j := by
  have h (a : ℝ) : ∀ᶠ j : ℕ in atTop, a ≤ j :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)
  filter_upwards [h 1, h t.coin.deg, h (Schedule.overhead K)] with j h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

namespace Late

variable {t : Token K} {j : ℕ} (h : Late t j)
include h

lemma pos : (0 : ℝ) < j := one_pos.trans_le h.one

lemma pos' : 0 < j := by exact_mod_cast h.pos

lemma slack {a b : ℝ} (hab : 4 + b ≤ a) :
    2 * t.coin.deg + 2 * Schedule.overhead K ≤ j * (a - b) := by
  have h₀ : 4 ≤ a - b := by linarith only [hab]
  linarith only [h.coin, h.cost, mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg j)]

lemma tor_loc :
    2 * (((j : ℝ) + 1) * u.L ^ 900 + t.coin.deg) + 2 * Schedule.overhead K
      ≤ j * u.L ^ 3505 - j * u.L ^ 3500 := by
  have hL : (10 : ℝ) ≤ u.L := paramV_L_ge_ten u
  have hL900 : (1 : ℝ) ≤ u.L ^ 900 := one_le_pow₀ (by linarith)
  have hstep : 4 * u.L ^ 900 + 4 ≤ u.L ^ 3505 - u.L ^ 3500 := by
    have hpow1 : (10 : ℝ) * u.L ^ 3500 ≤ u.L ^ 3505 := by
      have : (10 : ℝ) ≤ u.L ^ 5 := by
        calc (10 : ℝ) ≤ u.L := hL
          _ = u.L ^ 1 := (pow_one _).symm
          _ ≤ u.L ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc (10 : ℝ) * u.L ^ 3500 ≤ u.L ^ 5 * u.L ^ 3500 :=
            mul_le_mul_of_nonneg_right this (pow_nonneg (by linarith) _)
        _ = u.L ^ 3505 := by rw [← pow_add]
    have hpow2 : u.L ^ 900 ≤ u.L ^ 3500 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg j)
  linarith only [h.one, h.coin, h.cost, hm,
    mul_le_mul_of_nonneg_right h.one (show 0 ≤ u.L ^ 900 by positivity)]

lemma formal_loc {k : ℕ} (hk : (k : ℝ) ≤ formalTauV u j) :
    2 * (((j : ℝ) + k) * (u.L ^ 2 / 4) + t.coin.deg) + 2 * Schedule.overhead K
      ≤ formalTauV u j * u.L ^ 5 - formalTauV u j := by
  have hL : (10 : ℝ) ≤ u.L := paramV_L_ge_ten u
  have hj : (j : ℝ) ≤ formalTauV u j := by
    unfold formalTauV
    have hf := paramV_one_le_formalTau_factor u
    calc (j : ℝ) = j * 1 := (mul_one _).symm
      _ ≤ j * ((u.D : ℝ) ^ 2 * u.L ^ 3000 / u.P ^ Param.C) :=
          mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg j)
      _ = j * (u.D : ℝ) ^ 2 * u.L ^ 3000 / u.P ^ Param.C := by ring
  have hL5 : u.L ^ 2 + 5 ≤ u.L ^ 5 := by
    have : (10 : ℝ) * u.L ^ 2 ≤ u.L ^ 5 := by
      calc (10 : ℝ) * u.L ^ 2 ≤ u.L ^ 3 * u.L ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg u.L)
            nlinarith [sq_nonneg u.L]
        _ = u.L ^ 5 := by rw [← pow_add]
    nlinarith [sq_nonneg u.L]
  have hm := mul_le_mul_of_nonneg_left hL5 (show 0 ≤ formalTauV u j by linarith [h.one, hj])
  have hsum : ((j : ℝ) + k) * (u.L ^ 2 / 4) ≤ formalTauV u j * (u.L ^ 2 / 2) := by
    have hL2 : (0 : ℝ) ≤ u.L ^ 2 / 4 := by positivity
    calc ((j : ℝ) + k) * (u.L ^ 2 / 4)
        ≤ (2 * formalTauV u j) * (u.L ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right (by linarith) hL2
      _ = formalTauV u j * (u.L ^ 2 / 2) := by ring
  linarith only [h.coin, h.cost, hj, hm, hsum]

lemma tor_cost :
    2 * (((j : ℝ) + 1) * u.L ^ 900 + t.coin.deg) + Schedule.overhead K ≤ j * u.L ^ 1000 := by
  have hL : (10 : ℝ) ≤ u.L := paramV_L_ge_ten u
  have hL900 : (1 : ℝ) ≤ u.L ^ 900 := one_le_pow₀ (by linarith)
  have hstep : 4 * u.L ^ 900 + 3 ≤ u.L ^ 1000 := by
    have hpow : (10 : ℝ) * u.L ^ 900 ≤ u.L ^ 1000 := by
      have : (10 : ℝ) ≤ u.L ^ 100 := by
        calc (10 : ℝ) ≤ u.L := hL
          _ = u.L ^ 1 := (pow_one _).symm
          _ ≤ u.L ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc (10 : ℝ) * u.L ^ 900 ≤ u.L ^ 100 * u.L ^ 900 :=
            mul_le_mul_of_nonneg_right this (pow_nonneg (by linarith) _)
        _ = u.L ^ 1000 := by rw [← pow_add]
    linarith
  have hm := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg j)
  linarith only [h.one, h.coin, h.cost, hm,
    mul_le_mul_of_nonneg_right h.one (show 0 ≤ u.L ^ 900 by positivity)]

lemma formal_cost :
    2 * (((j : ℝ) + k) * (u.L ^ 2 / 4) + t.coin.deg) + k * Schedule.overhead K
      ≤ ((j : ℝ) + k) * (u.L ^ 2 + Schedule.overhead K) := by
  have hL : (10 : ℝ) ≤ u.L := paramV_L_ge_ten u
  have hm : 4 ≤ u.L ^ 2 := by nlinarith
  linarith only [h.coin, mul_nonneg (Nat.cast_nonneg j) (Schedule.overhead_nn (K := K)),
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg j),
    mul_nonneg (Nat.cast_nonneg k) (sq_nonneg u.L)]

end Late

def Unscale {ι : Type} [Fintype ι] [DecidableEq ι] (b : ℝ) (M N : Matrix ι ι K) : Prop :=
  ∃ L R, Scaling b L ∧ Scaling b R ∧ M = L * N * R

variable [IsGalois ℚ K] {A : ArenaV u K}

namespace Table
variable [NeZero d] (T : Table A d)

def TorTest (j : ℕ) (v : pΓ u) (N : Matrix (CoordV u d j) (CoordV u d j) K) : Prop :=
  TorGoodV A d j v N ∧ Unscale (j * u.L ^ 1000) (T.stem (T.tor v) j) N

def FormalTest (j k : ℕ) (e : Fin u.dim)
    (N : Matrix (LeafV u d j k) (LeafV u d j k) K) : Prop :=
  FormalGoodV A d j k N ∧
    Unscale (((j : ℝ) + k) * (u.L ^ 2 + Schedule.overhead K)) (T.forward A.zero.zero (T.axis e) j k) N

lemma tor_test (hd : d < u.D) :
    ∀ᶠ j in atTop, ∀ v, ∃ N, T.TorTest j v N := by
  have hL : (10 : ℝ) ≤ u.L := paramV_L_ge_ten u
  have hL_le : u.L ^ 900 ≤ u.L ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL_gap : 4 + u.L ^ 900 ≤ u.L ^ 1000 := by
    have : (10 : ℝ) * u.L ^ 900 ≤ u.L ^ 1000 := by
      calc (10 : ℝ) * u.L ^ 900 ≤ u.L ^ 100 * u.L ^ 900 :=
            mul_le_mul_of_nonneg_right (by
              calc (10 : ℝ) ≤ u.L := hL
                _ = u.L ^ 1 := (pow_one _).symm
                _ ≤ u.L ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num))
              (pow_nonneg (by linarith) _)
        _ = u.L ^ 1000 := by rw [← pow_add]
    have h1 : (1 : ℝ) ≤ u.L ^ 900 := one_le_pow₀ (by linarith)
    linarith
  filter_upwards [T.runs, T.solid.tor hd, T.loc, eventually_late (Token.zero K)]
    with j hj ht hl late v
  have hc := hj.stem_copy (T.site_tor v)
  have ho : Ordered (fun _ => (0 : Fin 1)) (T.stem (T.tor v) j) := fun _ _ _ => le_rfl
  obtain ⟨s⟩ := ((ht v).quote hc late.pos).schedule late.pos' ho
  refine ⟨s.clear, ⟨Matrix.rank_of_isUnit _ (s.clear_unit (hj.stem_unit (T.site_tor v))),
    s.integral, ?_, ?_⟩, ?_⟩
  · simpa using s.bound ho (b := u.L ^ 1000) hL_le (late.slack hL_gap)
  · exact s.localizes hc (hl.tor hd v) (by simpa using late.tor_loc (u := u))
  · exact s.scaling (by simpa using late.tor_cost (u := u))

lemma formal_test (hd : d = u.D) :
    ∀ᶠ j in atTop, ∀ k e, ∃ N, T.FormalTest j k e N := by
  have hL : (10 : ℝ) ≤ u.L := paramV_L_ge_ten u
  have hL_le : u.L ^ 2 / 4 ≤ u.L ^ 2 := by nlinarith
  have hL_gap : 4 + u.L ^ 2 / 4 ≤ u.L ^ 2 := by nlinarith
  obtain ⟨slope, h⟩ := T.solid.formal hd
  have hs : WFinite slope := by
    obtain ⟨_, hj⟩ := h.exists
    exact (hj ⟨0, u.dim_pos⟩).1
  obtain ⟨t, ht⟩ := Token.for_slope (K := K) hs
  filter_upwards [T.runs, h, T.loc, eventually_late t] with j hj h hl late k e
  have hc := hj.forward_copy T.zero (T.axis e) k
  have ho : Ordered Prod.snd (T.forward A.zero.zero (T.axis e) j k) := hj.forward_tri T.zero (T.axis e) k
  obtain ⟨s⟩ := ((h e).quote hc ht).schedule late.pos' ho
  refine ⟨s.clear, ⟨Matrix.rank_of_isUnit _ (s.clear_unit (hj.forward_unit T.zero _ _)),
    s.integral, ?_, ?_, ?_⟩, s.scaling late.formal_cost⟩
  · exact s.bound ho hL_le (late.slack hL_gap)
  · intro x y hxy
    exact not_ne_iff.mp fun hn => hxy.not_ge (s.clear_ordered ho x y hn)
  · exact fun hk => s.localizes hc (hl.formal hd e k hk) (late.formal_loc hk)

end Table

namespace Directory
variable (B : Directory A)

def tor (d j : ℕ) (v : pΓ u) : Matrix (CoordV u d j) (CoordV u d j) K :=
  Classical.epsilon (fun N => ∀ [NeZero d] (hd : d ∣ u.D), (B d hd).TorTest j v N)

def formal (d j k : ℕ) (e : Fin u.dim) : Matrix (LeafV u d j k) (LeafV u d j k) K :=
  Classical.epsilon (fun N => ∀ [NeZero d] (hd : d ∣ u.D), (B d hd).FormalTest j k e N)

lemma tor_spec [NeZero d] (hd : d ∣ u.D) (hlt : d < u.D) :
    ∀ᶠ j in atTop, ∀ v, (B d hd).TorTest j v (B.tor d j v) := by
  filter_upwards [(B d hd).tor_test hlt] with j h v
  obtain ⟨N, hN⟩ := h v
  have hs : ∃ N, ∀ [NeZero d] (hd : d ∣ u.D), (B d hd).TorTest j v N :=
    ⟨N, fun _ => hN⟩
  exact Classical.epsilon_spec hs hd

lemma formal_spec [NeZero d] (hd : d ∣ u.D) (he : d = u.D) :
    ∀ᶠ j in atTop, ∀ k e, (B d hd).FormalTest j k e (B.formal d j k e) := by
  filter_upwards [(B d hd).formal_test he] with j h k e
  obtain ⟨N, hN⟩ := h k e
  have hs : ∃ N, ∀ [NeZero d] (hd : d ∣ u.D), (B d hd).FormalTest j k e N :=
    ⟨N, fun _ => hN⟩
  exact Classical.epsilon_spec hs hd

theorem calibration : ∃ J, B.Matches J := by
  let J : ArchKitV A := {
    tor := B.tor
    formal := B.formal
    tor_good := fun d _ hd hlt => (B.tor_spec hd hlt).mono fun _ h _ v => (h v).1
    formal_good := (B.formal_spec dvd_rfl rfl).mono fun _ h _ k e => (h k e).1
  }
  refine ⟨J, ?_⟩
  intro d _ hd
  exact ⟨fun hlt => ⟨_, (B.tor_spec hd hlt).mono fun _ h v => (h v).2⟩,
    fun he => ⟨_, (B.formal_spec hd he).mono fun _ h k e => (h k e).2⟩⟩

end Directory
end Raw

end Conjectures.Bsd.ShaAvJetsComplete
