import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M01PlaceCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Bertrand

/-!
Faithful pure-Mathlib port of ParamV asymptotic helpers, Timing, Job, Requests,
and Encoding for Conjectures.Bsd.ShaAvArenaV2.BlockBridgeToNoSimpleBad.

Directly reuses ShaAvCoarseV1.SAV.{Param, ParamV, largeV} and
ShaAvArenaV2.{pΓ, pBox, pCap, pIndex, pAllowance, IsEdgeV, tagV, horizV}
with zero duplicate definitions.

Sources (openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Base.lean
  OAI/NumberTheory/ShaAV/SF/Base.lean
  OAI/NumberTheory/ShaAV/Bridge/{Timing, Encoding}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Real Filter

/-! ## Param & ParamV helper lemmas (ShaFiniteness.Base, ShaAV.SF.Base) -/

lemma param_t_pos (u : Param) : 0 < u.t := by
  have : (0 : ℝ) < u.t := (Real.exp_pos _).trans_le u.t_big
  exact_mod_cast this

lemma param_r_eq (u : Param) : u.r = 2 ^ u.t := rfl
lemma param_r_pos (u : Param) : 0 < u.r := Nat.two_pow_pos _
lemma param_X_pos (u : Param) : 0 < u.X := by unfold Param.X; exact_mod_cast param_r_pos u

lemma param_X_ge_two (u : Param) : (2 : ℝ) ≤ u.X := by
  unfold Param.X
  change (2 : ℝ) ≤ ((2 ^ u.t : ℕ) : ℝ)
  exact_mod_cast Nat.le_self_pow (param_t_pos u).ne' 2

def paramLarge : Filter Param := comap Param.t atTop

private lemma real_pow_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < x ^ n := by
  rw [← Real.exp_log hx, ← Real.exp_nat_mul]; exact Real.exp_pos _

private lemma real_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ x ^ n := by
  rcases hx.eq_or_lt with rfl | hpos
  · cases n <;> simp
  · exact (real_pow_pos hpos n).le

private lemma real_pow_le_pow_right {x : ℝ} (hx : 1 ≤ x) {m n : ℕ} (hmn : m ≤ n) :
    x ^ m ≤ x ^ n := by
  have hpos : 0 < x := zero_lt_one.trans_le hx
  rw [← Real.exp_log hpos, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (Real.log_nonneg hx))

set_option maxRecDepth 4096 in
lemma param_P_pos (u : Param) : 0 < u.P := by
  have hx : 0 < u.X := param_X_pos u
  change 0 < u.X ^ (100 : ℕ)
  exact real_pow_pos hx 100
lemma param_h_pos (u : Param) : 0 < u.h := Real.log_pos (by linarith [param_X_ge_two u])
lemma param_L_pos (u : Param) : 0 < u.L := mul_pos (param_h_pos u) (by norm_num)
lemma param_D_dyadic (u : Param) : u.D = 2 ^ ((100 * Param.B) * u.t) := rfl
lemma param_D_eq (u : Param) : u.D = u.r ^ (100 * Param.B) := by
  rw [param_r_eq, ← pow_mul, param_D_dyadic]; exact congrArg _ (Nat.mul_comm ..)
lemma param_D_pos (u : Param) : 0 < u.D := by rw [param_D_dyadic]; exact Nat.two_pow_pos _
lemma param_d_dyadic (u : Param) : u.d = 2 ^ (10000 * u.t) := rfl
lemma param_d_eq (u : Param) : u.d = u.r ^ 10000 := by
  rw [param_r_eq, ← pow_mul, param_d_dyadic]; exact congrArg _ (Nat.mul_comm ..)
lemma param_d_pos (u : Param) : 0 < u.d := by rw [param_d_dyadic]; exact Nat.two_pow_pos _
lemma param_W_dyadic (u : Param) : u.W = 2 ^ (6000100 * u.t) := rfl
lemma param_W_eq (u : Param) : u.W = u.r ^ 6000100 := by
  rw [param_r_eq, ← pow_mul, param_W_dyadic]; exact congrArg _ (Nat.mul_comm ..)
lemma param_W_pos (u : Param) : 0 < u.W := by rw [param_W_dyadic]; exact Nat.two_pow_pos _

lemma param_tendsto_t : Tendsto Param.t paramLarge atTop := tendsto_comap
lemma param_tendsto_r : Tendsto Param.r paramLarge atTop := by
  rw [show Param.r = (fun n : ℕ => 2 ^ n) ∘ Param.t from funext param_r_eq]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp param_tendsto_t
lemma param_tendsto_X : Tendsto Param.X paramLarge atTop := tendsto_natCast_atTop_atTop.comp param_tendsto_r
lemma param_tendsto_h : Tendsto Param.h paramLarge atTop := Real.tendsto_log_atTop.comp param_tendsto_X
lemma param_tendsto_P : Tendsto Param.P paramLarge atTop :=
  (tendsto_pow_atTop (by decide : 100 ≠ 0)).comp param_tendsto_X
lemma param_tendsto_L : Tendsto Param.L paramLarge atTop :=
  param_tendsto_h.atTop_mul_const' (by norm_num)

lemma pv_t_pos (u : ParamV) : 0 < u.t := param_t_pos u.base
lemma pv_r_eq (u : ParamV) : u.r = 2 ^ u.t := rfl
lemma pv_r_pos (u : ParamV) : 0 < u.r := param_r_pos u.base
lemma pv_X_pos (u : ParamV) : 0 < u.X := param_X_pos u.base
set_option maxRecDepth 4096 in
lemma pv_P_pos (u : ParamV) : 0 < u.P := by
  have hx : 0 < u.big.X := param_X_pos u.big
  change 0 < u.big.X ^ (100 : ℕ)
  exact real_pow_pos hx 100
lemma pv_D_pos (u : ParamV) : 0 < u.D := by unfold ParamV.D; exact param_D_pos u.big
lemma pv_d_pos (u : ParamV) : 0 < u.d := by unfold ParamV.d; exact param_d_pos u.big
lemma pv_W_pos (u : ParamV) : 0 < u.W := by unfold ParamV.W; exact param_W_pos u.big
lemma pv_d_dyadic (u : ParamV) : u.d = 2 ^ (10000 * u.big.t) := rfl
lemma pv_W_dyadic (u : ParamV) : u.W = 2 ^ (6000100 * u.big.t) := rfl
lemma pv_D_dyadic (u : ParamV) : u.D = 2 ^ (pStride u * u.t) := by
  have h1 : u.D = 2 ^ (100 * Param.B * (u.t * (1 + u.dim))) := rfl
  rw [h1]
  refine congrArg (2 ^ ·) ?_
  unfold pStride; ring

lemma pv_Y_le_t (u : ParamV) : u.Y ≤ u.t := by
  have ht1 : (1 : ℝ) ≤ (u.t : ℝ) := by exact_mod_cast pv_t_pos u
  have h1 : (u.t : ℝ) ^ (1e-8 : ℝ) ≤ (u.t : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  rw [Real.rpow_one] at h1
  exact_mod_cast u.y_small.trans h1

lemma pv_steps_le_t (u : ParamV) : stepsAux u.dim ≤ u.t :=
  u.steps_bound.trans (pv_Y_le_t u)

lemma pv_big_r (u : ParamV) : u.big.r = u.r ^ (1 + u.dim) := by
  rw [param_r_eq, pv_r_eq, ← pow_mul]; rfl

lemma pv_big_X (u : ParamV) : u.big.X = u.X ^ (1 + u.dim) := by
  rw [Param.X, pv_big_r, Nat.cast_pow]; rfl

lemma pv_P_eq (u : ParamV) : u.P = u.X ^ (100 * (1 + u.dim)) := by
  rw [ParamV.P, Param.P, pv_big_X, ← pow_mul, Nat.mul_comm]

lemma pv_P_ge_two (u : ParamV) : (2 : ℝ) ≤ u.P := by
  rw [pv_P_eq]
  have hX : (2 : ℝ) ≤ u.X := param_X_ge_two u.base
  calc (2 : ℝ) ≤ u.X := hX
    _ = u.X ^ 1 := (pow_one _).symm
    _ ≤ u.X ^ (100 * (1 + u.dim)) := pow_le_pow_right₀ (by linarith) (by omega)

lemma pv_tendsto_Y {g₀ : ℕ} : Tendsto ParamV.Y (largeV g₀) atTop :=
  tendsto_comap.mono_left inf_le_left
lemma pv_tendsto_t {g₀ : ℕ} : Tendsto ParamV.t (largeV g₀) atTop :=
  tendsto_atTop_mono pv_Y_le_t pv_tendsto_Y
lemma pv_tendsto_base {g₀ : ℕ} : Tendsto ParamV.base (largeV g₀) paramLarge :=
  tendsto_comap_iff.mpr pv_tendsto_t
lemma pv_tendsto_big {g₀ : ℕ} : Tendsto ParamV.big (largeV g₀) paramLarge :=
  tendsto_comap_iff.mpr (tendsto_atTop_mono (fun u =>
    show u.t ≤ u.t * (1 + u.dim) from Nat.le_mul_of_pos_right _ (by omega)) pv_tendsto_t)
lemma pv_eventually_dim {g₀ : ℕ} : ∀ᶠ u in largeV g₀, u.dim = g₀ :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
lemma pv_tendsto_L {g₀ : ℕ} : Tendsto ParamV.L (largeV g₀) atTop :=
  param_tendsto_L.comp pv_tendsto_base
lemma pv_tendsto_P {g₀ : ℕ} : Tendsto ParamV.P (largeV g₀) atTop :=
  param_tendsto_P.comp pv_tendsto_big

lemma pv_realize {g₀ : ℕ} {p : ParamV → Prop} (hd : 0 < g₀) (h : ∀ᶠ u in largeV g₀, p u) :
    ∀ᶠ i in atTop, ∃ u : ParamV, u.i = i ∧ u.dim = g₀ ∧ p u := by
  have eY : ∀ᶠ y : ℕ in atTop, Real.exp 1e100 ≤ y :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  rw [largeV, eventually_inf_principal, eventually_comap] at h
  obtain ⟨y, hy, hyb, hyc⟩ :=
    (h.and (eY.and (eventually_ge_atTop (stepsAux g₀)))).exists
  have hbow : ∀ᶠ i : ℕ in atTop,
      Real.exp 1e100 ≤ ((i * g₀ : ℕ) : ℝ) ∧
      (y : ℝ) ≤ ((i * g₀ : ℕ) : ℝ) ^ (1e-8 : ℝ) := by
    filter_upwards [eY, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((y : ℝ) ^ (100000000 : ℕ)))] with i hib hiy
    constructor
    · exact hib.trans (by exact_mod_cast Nat.le_mul_of_pos_right i hd)
    · have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
      have h1 : (y : ℝ) = ((y : ℝ) ^ (100000000 : ℕ)) ^ (1e-8 : ℝ) := by
        rw [← Real.rpow_natCast (y : ℝ) 100000000, ← Real.rpow_mul hy0]
        norm_num
      have h2 : (y : ℝ) ^ (100000000 : ℕ) ≤ ((i * g₀ : ℕ) : ℝ) :=
        hiy.trans (by exact_mod_cast Nat.le_mul_of_pos_right i hd)
      rw [h1]
      exact Real.rpow_le_rpow (pow_nonneg hy0 _) h2 (by norm_num)
  filter_upwards [hbow] with i hi
  let u : ParamV := ⟨⟨_, hi.1⟩, g₀, y, i, hd, rfl, hyb, hi.2, hyc⟩
  exact ⟨u, rfl, rfl, hy u rfl rfl⟩

/-! ## SAV.Bridge.Timing -/

structure Timing (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes) (m : ℕ) : Prop where
  clean : p ∉ S
  low : u.P ≤ log p.val
  high : log p.val ≤ 2 * u.P
  ple : p.val ≤ m
  lo : 2 * u.P ^ 101 ≤ log m
  hi : log m ≤ u.P ^ 103

set_option maxRecDepth 4096 in
private lemma dyadic {g : ℕ} (hg : 0 < g) {P : ParamV → Prop} (h : ∀ᶠ u in largeV g, P u) :
    ∀ᶠ m : ℕ in atTop, ∃ u, P u ∧ 2 * u.P ^ 101 ≤ log m ∧ log m ≤ u.P ^ 103 := by
  let D := 10200 * log 2 * g * (1 + g)
  let f (m : ℕ) := log (log m) / D
  have hlog : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hf : Tendsto f atTop atTop :=
    (tendsto_log_atTop.comp hlog).atTop_div_const (by unfold D; positivity)
  filter_upwards [
    (tendsto_nat_floor_atTop.comp hf).eventually (pv_realize hg h),
    hf.eventually (eventually_ge_atTop 0),
    hlog.eventually (eventually_gt_atTop 0)
  ] with m hm h0 hpos
  obtain ⟨u, hui, hud, hu⟩ := hm
  have hlo : (u.i : ℝ) ≤ f m := hui.symm ▸ Nat.floor_le h0
  have hhi : f m < (u.i : ℝ) + 1 := hui.symm ▸ Nat.lt_floor_add_one _
  have lp : log u.P = (u.i : ℝ) * D / 102 := by
    rw [pv_P_eq, Real.log_pow]
    change _ * log (u.r : ℝ) = _
    rw [pv_r_eq, Nat.cast_pow, Real.log_pow, ParamV.t, u.t_eq', hud]
    unfold D
    push_cast
    ring
  have dp : 0 < D := by unfold D; positivity
  have low : log u.P * 102 ≤ log (log m) := by
    rw [lp, div_mul_cancel₀ _ (by norm_num)]
    exact (le_div_iff₀ dp).mp hlo
  have high : log (log m) ≤ log u.P * 102 + D := by
    rw [lp, div_mul_cancel₀ _ (by norm_num), ← add_one_mul]
    exact (div_le_iff₀ dp).mp hhi.le
  have tiny : D ≤ log u.P := by
    have hst : 102 * g ≤ u.t := by
      calc 102 * g = 102 * u.dim := by rw [hud]
        _ ≤ stepsAux u.dim := by
            unfold stepsAux Param.B
            have hd := u.dim_pos
            nlinarith
        _ ≤ u.t := pv_steps_le_t u
    have hlogP : log u.P = 100 * log 2 * (1 + u.dim : ℝ) * (u.t : ℝ) := by
      rw [pv_P_eq, Real.log_pow]
      change _ * log (u.r : ℝ) = _
      rw [pv_r_eq, Nat.cast_pow, Real.log_pow]
      push_cast; ring
    have hD : D = 100 * log 2 * (1 + u.dim : ℝ) * (102 * g : ℝ) := by
      unfold D; rw [hud]; ring
    rw [hD, hlogP]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hst) (by positivity)
  have hP2 : (2 : ℝ) ≤ u.P := pv_P_ge_two u
  have hP_pos : 0 < u.P := pv_P_pos u
  refine ⟨u, hu, ?_, ?_⟩
  · have h1 : u.P ^ 102 ≤ log m := by
      have : Real.exp (log u.P * 102) ≤ Real.exp (log (log m)) := Real.exp_le_exp.mpr low
      rw [Real.exp_log hpos] at this
      have he : Real.exp (log u.P * 102) = u.P ^ (102 : ℕ) := by
        have hmul : log u.P * 102 = ((102 : ℕ) : ℝ) * log u.P := by ring
        rw [hmul, Real.exp_nat_mul, Real.exp_log hP_pos]
      rwa [he] at this
    calc 2 * u.P ^ 101 ≤ u.P * u.P ^ 101 := mul_le_mul_of_nonneg_right hP2 (real_pow_nonneg hP_pos.le 101)
      _ = u.P ^ 102 := by ring
      _ ≤ log m := h1
  · have hhi' : log (log m) ≤ log u.P * 103 := by linarith
    have : Real.exp (log (log m)) ≤ Real.exp (log u.P * 103) := Real.exp_le_exp.mpr hhi'
    rw [Real.exp_log hpos] at this
    have he : Real.exp (log u.P * 103) = u.P ^ (103 : ℕ) := by
      have hmul : log u.P * 103 = ((103 : ℕ) : ℝ) * log u.P := by ring
      rw [hmul, Real.exp_nat_mul, Real.exp_log hP_pos]
    rwa [he] at this

set_option maxRecDepth 4096 in
private lemma pick_prime (u : ParamV) :
    ∃ p : Nat.Primes, u.P ≤ log p.val ∧ log p.val ≤ 2 * u.P := by
  have hn : ⌈exp u.P⌉₊ ≠ 0 := (Nat.ceil_pos.mpr (exp_pos u.P)).ne'
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈exp u.P⌉₊ hn
  refine ⟨⟨p, hp⟩, ?_, ?_⟩
  · have h1 : exp u.P ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hlo.le)
    calc u.P = log (exp u.P) := (Real.log_exp _).symm
      _ ≤ log p := Real.log_le_log (exp_pos _) h1
  · have hP_pos : 0 < u.P := pv_P_pos u
    have hceil : (⌈exp u.P⌉₊ : ℝ) ≤ 2 * exp u.P := by
      have h1 : (⌈exp u.P⌉₊ : ℝ) < exp u.P + 1 := Nat.ceil_lt_add_one (exp_pos u.P).le
      have h2 : (1 : ℝ) ≤ exp u.P := by
        calc (1 : ℝ) = exp 0 := (Real.exp_zero).symm
          _ ≤ exp u.P := Real.exp_le_exp.mpr hP_pos.le
      linarith
    have hp_le : (p : ℝ) ≤ exp (2 * u.P) := by
      calc (p : ℝ) ≤ 2 * (⌈exp u.P⌉₊ : ℝ) := by exact_mod_cast hhi
        _ ≤ 4 * exp u.P := by linarith
        _ ≤ exp u.P * exp u.P := by
            refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
            have hP4 : (4 : ℝ) ≤ u.P := by
              rw [pv_P_eq]
              have hX : (2 : ℝ) ≤ u.X := param_X_ge_two u.base
              calc (4 : ℝ) = 2 ^ 2 := by norm_num
                _ ≤ u.X ^ 2 := pow_le_pow_left₀ (by norm_num) hX 2
                _ ≤ u.X ^ (100 * (1 + u.dim)) := pow_le_pow_right₀ (by linarith) (by omega)
            have := Real.add_one_le_exp u.P
            linarith
        _ = exp (2 * u.P) := by rw [← Real.exp_add]; ring_nf
    calc log p ≤ log (exp (2 * u.P)) := Real.log_le_log (by exact_mod_cast hp.pos) hp_le
      _ = 2 * u.P := Real.log_exp _

set_option maxRecDepth 4096 in
lemma timing {g : ℕ} (hg : 0 < g) (S : Finset Nat.Primes) {P : ParamV → Prop}
    (h : ∀ᶠ u in largeV g, P u) :
    ∀ᶠ m in atTop, ∃ u, P u ∧ ∃ p, Timing S u p m := by
  have hout : ∀ᶠ u in largeV g, ∀ p ∈ S, log p.val < u.P := by
    rw [eventually_all_finset]
    exact fun _ _ => pv_tendsto_P.eventually (eventually_gt_atTop _)
  filter_upwards [dyadic hg (h.and hout), eventually_gt_atTop 0] with m hm hpos
  obtain ⟨u, ⟨hu, hout⟩, hl, hh⟩ := hm
  obtain ⟨p, hlo, hhi⟩ := pick_prime u
  have hple : p.val ≤ m := by
    have hP1 : (1 : ℝ) ≤ u.P := by linarith [pv_P_ge_two u]
    have hlog_le : log (p.val : ℝ) ≤ log (m : ℝ) := by
      calc log (p.val : ℝ) ≤ 2 * u.P := hhi
        _ = 2 * u.P ^ 1 := by ring
        _ ≤ 2 * u.P ^ 101 := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact real_pow_le_pow_right hP1 (by omega)
        _ ≤ log (m : ℝ) := hl
    exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast p.property.pos) (by exact_mod_cast hpos)).mp hlog_le
  exact ⟨u, hu, p, fun h => (hout p h).not_ge hlo, hlo, hhi, hple, hl, hh⟩

/-! ## Binary cube and scale weights (SAV.Bridge.Timing) -/

structure Job (u : ParamV) where
  edge : Fin u.d → ℤ
  valid : IsEdgeV edge
  τ : pΓ u

def jobFinite (u : ParamV) : Finite (Job u) := by
  let f (j : Job u) : {e // IsEdgeV (u := u) e} × pΓ u := (⟨_, j.valid⟩, j.τ)
  have hs : {e | IsEdgeV (u := u) e}.Finite :=
    (Set.Finite.pi' (fun _ => Set.finite_Icc (-1 : ℤ) 1)).subset fun _ h i => abs_le.mp (h.1 i)
  have : Finite {e // IsEdgeV (u := u) e} := hs.to_subtype
  exact Finite.of_injective f (by rintro ⟨⟩ ⟨⟩; simp [f])

def bitWeight {u : ParamV} (i : Fin u.d) : ℤ := 2 ^ (i : ℕ)
def Job.weight {u : ParamV} (j : Job u) : ℤ := ∑ i, j.edge i * bitWeight i
abbrev Requests (u : ParamV) := Fin u.d ⊕ Job u
def scale {u : ParamV} : Requests u → ℤ := Sum.elim bitWeight Job.weight

private lemma edge_scale {u : ParamV} (e) (he : IsEdgeV (u := u) e) :
    (∑ i, e i * bitWeight i) ≠ 0 ∧ |∑ i, e i * bitWeight i| < 2 ^ u.d := by
  have digits (i) : ∃ a b : Fin 2, e i = (a : ℤ) - b := by
    have := abs_le.mp (he.1 i)
    exact ⟨⟨(e i).toNat, by omega⟩, ⟨(-e i).toNat, by omega⟩, by simp⟩
  choose a b hab using digits
  have ne : a ≠ b := fun h => he.2 (funext fun i => by rw [hab, h, sub_self]; rfl)
  rw [show (∑ i, e i * bitWeight i) =
      (finFunctionFinEquiv a : ℤ) - (finFunctionFinEquiv b : ℤ) by
    rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
    simp [hab, bitWeight, sub_mul, Finset.sum_sub_distrib]]
  have : (↑(2 ^ u.d : ℕ) : ℤ) = 2 ^ u.d := by push_cast; rfl
  have := finFunctionFinEquiv.injective.ne ne
  rw [abs_lt]
  omega

lemma scale_bounds {u : ParamV} (i : Requests u) : scale i ≠ 0 ∧ |scale i| < 2 ^ u.d := by
  cases i with
  | inl i =>
    unfold scale
    rw [Sum.elim_inl, bitWeight, abs_of_pos (by positivity)]
    exact ⟨by positivity, pow_lt_pow_right₀ (by decide) i.isLt⟩
  | inr j => exact edge_scale j.edge j.valid

/-! ## SAV.Bridge.Encoding -/

structure Row (u : ParamV) where
  i : Fin u.d
  c : ℤ
  bound : |c| ≤ u.W
  t : pΓ u

def Encodes {u : ParamV} {I : Type} [Fintype I] (r : I → Row u) : Prop :=
  ∀ x : pBox u, ∀ z : pΓ u, ∃ β : I → ℤ,
    (∀ k, |β k| ≤ u.r) ∧
    (∀ q, ∑ k, β k • (r k).c • q (r k).i = horizV q x) ∧
    (∑ k, β k • (r k).t = z)

structure Encoding (u : ParamV) where
  row : Fin (pCap u) → Row u
  encodes : Encodes row

private lemma pad_encoding {u : ParamV} {I : Type} [Fintype I] (hI : Fintype.card I ≤ pCap u)
    (r : I → Row u) (h : Encodes r) : Nonempty (Encoding u) := by
  letI : NeZero u.d := ⟨(pv_d_pos u).ne'⟩
  let N := Fin (pCap u - Fintype.card I)
  let e : Fin (pCap u) ≃ I ⊕ N := Fintype.equivOfCardEq (by simp [N, Nat.add_sub_of_le hI])
  let R : I ⊕ N → Row u := Sum.elim r (fun _ => ⟨0, 0, by simp, 0⟩)
  refine ⟨R ∘ e, ?_⟩
  intro x z
  obtain ⟨b, hb, hq, hz⟩ := h x z
  let β : I ⊕ N → ℤ := Sum.elim b (fun _ => 0)
  refine ⟨β ∘ e, fun k => ?_, fun q => ?_, ?_⟩
  · rw [Function.comp_apply]
    cases e k
    · exact hb _
    · simp [β]
  · refine (e.sum_comp (fun i => β i • (R i).c • q (R i).i)).trans ?_
    simpa [Fintype.sum_sum_type, R, β] using hq q
  · refine (e.sum_comp (fun i => β i • (R i).t)).trans ?_
    simpa [Fintype.sum_sum_type, R, β] using hz

private lemma binary (u : ParamV) (m n : ℕ) (h : m < 2 ^ n) :
    ∃ b : Fin n → ℤ, (∀ i, |b i| ≤ u.r) ∧ (∑ i, b i * 2 ^ (i : ℕ)) = m := by
  obtain ⟨a, ha⟩ := finFunctionFinEquiv.surjective ⟨m, h⟩
  refine ⟨fun i => a i, fun i => ?_, ?_⟩
  · dsimp only
    rw [abs_le]
    have := pv_r_pos u
    omega
  · dsimp only
    exact_mod_cast (finFunctionFinEquiv_apply a).symm.trans (congrArg Fin.val ha)

lemma encoding (u : ParamV) : Nonempty (Encoding u) := by
  letI : NeZero u.d := ⟨(pv_d_pos u).ne'⟩
  letI : NeZero u.D := ⟨(pv_D_pos u).ne'⟩
  let n := 6000100 * u.big.t
  let m := pStride u * u.t
  let J := Fin (2 * u.dim)
  let I := (Fin u.d × Fin n) ⊕ (J × Fin m)
  have hI : Fintype.card I ≤ pCap u := by
    simp only [I, J, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hcap : pCap u = 2 ^ (100 * Param.A * u.big.t) := rfl
    rw [hcap]
    have hbt_ge : 6000100 ≤ u.big.t := by
      have h1 : (6000100 : ℝ) ≤ Real.exp 1e100 := by
        have := Real.add_one_le_exp (1e100 : ℝ); linarith
      exact_mod_cast h1.trans u.big.t_big
    have h1 : 6000100 * u.big.t ≤ 2 ^ (2 * u.big.t) := by
      calc 6000100 * u.big.t ≤ u.big.t * u.big.t := Nat.mul_le_mul_right _ hbt_ge
        _ ≤ 2 ^ u.big.t * 2 ^ u.big.t := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
        _ = 2 ^ (2 * u.big.t) := by rw [← pow_add]; congr 1; ring
    have h2 : u.d = 2 ^ (10000 * u.big.t) := pv_d_dyadic u
    have hstep : 2 * u.dim * pStride u ≤ u.t := by
      have hst := pv_steps_le_t u
      rw [show stepsAux u.dim = pStride u * (2 * u.dim) from rfl] at hst
      linarith
    have hpart1 : u.d * (6000100 * u.big.t) ≤ 2 ^ (10002 * u.big.t) := by
      calc u.d * (6000100 * u.big.t)
          ≤ 2 ^ (10000 * u.big.t) * 2 ^ (2 * u.big.t) := by rw [h2]; exact Nat.mul_le_mul_left _ h1
        _ = 2 ^ (10002 * u.big.t) := by rw [← pow_add]; congr 1; ring
    have hpart2 : (2 * u.dim) * (pStride u * u.t) ≤ 2 ^ (2 * u.big.t) := by
      have ht_le : u.t ≤ u.big.t := Nat.le_mul_of_pos_right _ (by omega)
      calc (2 * u.dim) * (pStride u * u.t)
          = (2 * u.dim * pStride u) * u.t := by ring
        _ ≤ u.t * u.t := Nat.mul_le_mul_right _ hstep
        _ ≤ u.big.t * u.big.t := Nat.mul_le_mul ht_le ht_le
        _ ≤ 2 ^ u.big.t * 2 ^ u.big.t := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
        _ = 2 ^ (2 * u.big.t) := by rw [← pow_add]; congr 1; ring
    calc u.d * (6000100 * u.big.t) + (2 * u.dim) * (pStride u * u.t)
        ≤ 2 ^ (10002 * u.big.t) + 2 ^ (10002 * u.big.t) :=
          Nat.add_le_add hpart1 (hpart2.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = 2 ^ (10002 * u.big.t + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (100 * Param.A * u.big.t) := by
          apply Nat.pow_le_pow_right (by decide)
          unfold Param.A
          omega
  let xbox (i : Fin u.d × Fin n) : Row u :=
    ⟨i.1, 2 ^ (i.2 : ℕ), by
      rw [abs_of_pos (by positivity)]
      have : 2 ^ (i.2 : ℕ) ≤ u.W := (Nat.pow_le_pow_right (by decide) i.2.isLt.le).trans
        (le_of_eq (pv_W_dyadic u).symm)
      exact_mod_cast this, 0⟩
  let basis (j : J) : pΓ u := Pi.single j 1
  let off (i : J × Fin m) : Row u := ⟨0, 0, by simp, (2 ^ (i.2 : ℕ) : ℤ) • basis i.1⟩
  apply pad_encoding hI (Sum.elim xbox off)
  intro x z
  choose a ha hx using fun i => binary u (x i) n ((x i).isLt.trans_eq (pv_W_dyadic u))
  choose b hb hz using fun j => binary u (z j).val m ((z j).val_lt.trans_eq (pv_D_dyadic u))
  refine ⟨Sum.elim (fun i => a i.1 i.2) (fun i => b i.1 i.2),
    fun | .inl i => ha .. | .inr i => hb .., fun q => ?_, ?_⟩
  · simp only [I, Sum.elim_inl, Sum.elim_inr, zero_smul, mul_zero, Finset.sum_const_zero, add_zero,
      Fintype.sum_sum_type, Fintype.sum_prod_type, xbox, off, ← mul_smul,
      ← Finset.sum_smul, hx, horizV]
  · simp only [I, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
      xbox, off, ← mul_smul, smul_zero, Finset.sum_const_zero, zero_add, ← Finset.sum_smul, hz]
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp [basis, Pi.single_apply]

def Job.shift {u : ParamV} (j : Job u) (ℓ : Bool) : pΓ u := if ℓ then j.τ else 0

namespace Encoding

variable {u : ParamV} (R : Encoding u) (j : Job u)

def hor (q : Fin u.d → pΓ u) (ℓ : Bool) : pIndex u → pΓ u
  | none => j.shift ℓ
  | some k => (R.row k).c • q (R.row k).i

def ver (q : Fin u.d → pΓ u) : pIndex u → pΓ u
  | none => ∑ i, j.edge i • q i
  | some k => (R.row k).c • q (R.row k).i + (R.row k).t

lemma keys {M : Type} (x : M → pBox u) (z : M → pΓ u) (b : M → Fin u.r) :
    ∃ β : pIndex u → M → ℤ,
      (∀ i m, |β i m| ≤ u.r) ∧
      (∀ q ℓ m, horizV q (x m) + (if ℓ = true then (b m : ℕ) • j.τ else 0) =
        ∑ i, β i m • R.hor j q ℓ i) ∧
      (∀ q m, tagV q j.edge (x m) (z m) (b m) = ∑ i, β i m • R.ver j q i) := by
  choose c hc hx hz using fun m => R.encodes (x m) (z m)
  refine ⟨fun i m => Option.elim i (b m) (c m), ?_, ?_, ?_⟩
  · rintro (_ | k) m
    · change |(b m : ℤ)| ≤ _
      rw [abs_le]
      omega
    · exact hc m k
  · intro q ℓ m
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, hor, hx, Job.shift, natCast_zsmul]
    rw [apply_ite (_ • ·), smul_zero, add_comm]
  · intro q m
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, ver, smul_add, Finset.sum_add_distrib, hx, hz]
    simp only [tagV, horizV, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    abel

end Encoding

end Conjectures.Bsd.ShaAvBridgeV1
