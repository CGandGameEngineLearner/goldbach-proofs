import Conjectures.Bsd.ClosureShaAvArenaV2

/-!
Pure-germ Layer-2 scale, growth, legality, finite-sum, and PNT interface
for Conjectures.Bsd.ClosureShaAvInitialL2V1 (carrier prime 283).

Directly reuses Conjectures.Bsd.ShaAvArenaV2.{Growth, ShelfModel, NSA}
and Conjectures.Bsd.ShaAvCoarseV1.{Cp, Arch, Place} with zero shadow structs.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvInitialL2V1

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel

abbrev HR := Hy ℝ
abbrev HN := Hy ℕ
abbrev HZ := Hy ℤ

/-- Transparent ultrapower index parameter (zero hidden boundary). -/
def idx : HN :=
  germ Stage.first (fun s => max 2 s.head.outer)

/-- Horizon count parameter matching ShelfModel.horizonCount. -/
def horizonN : HN :=
  germ Stage.first (fun s => max 2 (horizonCount s.head.outer))

/-- Real-valued sparse horizon parameter. -/
def horizonH : HR := hnatToReal horizonN

/-- Polynomial growth below the sparse horizon. -/
def BelowHorizon (x : HR) : Prop := Much x 1 horizonH

/-- Real-valued lower bound: horizonCount grows faster than every constant. -/
theorem horizonCount_gt_nat (N : ℕ) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → N < horizonCount n := by
  refine ⟨N + 20, fun n hn => ?_⟩
  have h1 : N + 20 ≤ n ^ (510000000 + 1) := hn.trans (Nat.le_self_pow (Nat.succ_ne_zero _) n)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hd_log : Real.log ((2 ^ (2 ^ (n ^ 510000001)) : ℕ) : ℝ) =
      ((2 ^ (n ^ 510000001) : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hstep1 : (57 / 200000 : ℝ) * ((2 ^ (n ^ 510000001) : ℕ) : ℝ) ≤
      Real.exp ((57 / 100000 : ℝ) * Real.log ((2 ^ (2 ^ (n ^ 510000001)) : ℕ) : ℝ)) := by
    have ha : (57 / 200000 : ℝ) * ((2 ^ (n ^ 510000001) : ℕ) : ℝ) ≤
        (57 / 100000 : ℝ) * Real.log ((2 ^ (2 ^ (n ^ 510000001)) : ℕ) : ℝ) := by
      rw [hd_log]; nlinarith [Nat.cast_nonneg (α := ℝ) (2 ^ (n ^ 510000001))]
    exact ha.trans (by linarith [Real.add_one_le_exp ((57 / 100000 : ℝ) * Real.log ((2 ^ (2 ^ (n ^ 510000001)) : ℕ) : ℝ))])
  have hnat2 : (N + 1) * 200000 ≤ 2 ^ (n ^ 510000001) := by
    have ha : N + 1 ≤ 2 ^ (N + 1) := Nat.lt_two_pow_self.le
    have hb : 200000 ≤ 2 ^ 18 := by decide
    have hc : N + 1 + 18 ≤ n ^ (510000000 + 1) := by omega
    calc (N + 1) * 200000 ≤ 2 ^ (N + 1) * 2 ^ 18 := Nat.mul_le_mul ha hb
      _ = 2 ^ (N + 1 + 18) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (n ^ 510000001) := Nat.pow_le_pow_right (by decide) hc
  have hbig : (N : ℝ) < (57 / 200000 : ℝ) * ((2 ^ (n ^ 510000001) : ℕ) : ℝ) := by
    have hr : ((N + 1) * 200000 : ℝ) ≤ ((2 ^ (n ^ 510000001) : ℕ) : ℝ) := by exact_mod_cast hnat2
    linarith
  have hexp2 : (N : ℝ) < Real.exp (Real.exp ((57 / 100000 : ℝ) * Real.log ((2 ^ (2 ^ (n ^ 510000001)) : ℕ) : ℝ))) := by
    have hle := hbig.trans_le hstep1
    linarith [Real.add_one_le_exp (Real.exp ((57 / 100000 : ℝ) * Real.log ((2 ^ (2 ^ (n ^ 510000001)) : ℕ) : ℝ)))]
  exact_mod_cast hexp2.trans_le (Nat.le_ceil _)

/-- Equivalence relation defining polynomial scale classes. -/
def scaleSetoid : Setoid HR where
  r x y := Grow y x 1 ∧ Grow x y 1
  iseqv := by
    refine ⟨fun x => ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩, fun h => ⟨h.2, h.1⟩, ?_⟩
    intro x y z h1 h2
    obtain ⟨n1, hn1⟩ := h1.1
    obtain ⟨m1, hm1⟩ := h1.2
    obtain ⟨n2, hn2⟩ := h2.1
    obtain ⟨m2, hm2⟩ := h2.2
    have hmy : 0 ≤ max 2 |y| := le_trans (by norm_num) (le_max_left _ _)
    have hmx : 0 ≤ max 2 |x| := le_trans (by norm_num) (le_max_left _ _)
    have h1z : (1 : HR) ≤ max 2 |z| := le_trans (by norm_num) (le_max_left _ _)
    have h1x : (1 : HR) ≤ max 2 |x| := le_trans (by norm_num) (le_max_left _ _)
    refine ⟨⟨n2 * n1 + n1, ?_⟩, ⟨m1 * m2 + m2, ?_⟩⟩
    · simp only [abs_one, mul_one] at hn1 hn2 ⊢
      have hy2 : max 2 |y| ≤ max 2 |z| ^ max 1 n2 := by
        apply max_le
        · calc (2 : HR) ≤ max 2 |z| := le_max_left _ _
            _ = max 2 |z| ^ 1 := (pow_one _).symm
            _ ≤ max 2 |z| ^ max 1 n2 := pow_le_pow_right₀ h1z (le_max_left _ _)
        · exact hn2.trans (pow_le_pow_right₀ h1z (le_max_right _ _))
      have hpow : max 2 |y| ^ n1 ≤ max 2 |z| ^ (max 1 n2 * n1) := by
        rw [pow_mul]; exact pow_le_pow_left₀ hmy hy2 n1
      have hle : max 1 n2 * n1 ≤ n2 * n1 + n1 := by
        calc max 1 n2 * n1 ≤ (1 + n2) * n1 :=
              Nat.mul_le_mul_right n1 (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
          _ = n2 * n1 + n1 := by ring
      exact hn1.trans (hpow.trans (pow_le_pow_right₀ h1z hle))
    · simp only [abs_one, mul_one] at hm1 hm2 ⊢
      have hy2 : max 2 |y| ≤ max 2 |x| ^ max 1 m1 := by
        apply max_le
        · calc (2 : HR) ≤ max 2 |x| := le_max_left _ _
            _ = max 2 |x| ^ 1 := (pow_one _).symm
            _ ≤ max 2 |x| ^ max 1 m1 := pow_le_pow_right₀ h1x (le_max_left _ _)
        · exact hm1.trans (pow_le_pow_right₀ h1x (le_max_right _ _))
      have hpow : max 2 |y| ^ m2 ≤ max 2 |x| ^ (max 1 m1 * m2) := by
        rw [pow_mul]; exact pow_le_pow_left₀ hmy hy2 m2
      have hle : max 1 m1 * m2 ≤ m1 * m2 + m2 := by
        calc max 1 m1 * m2 ≤ (1 + m1) * m2 :=
              Nat.mul_le_mul_right m2 (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
          _ = m1 * m2 + m2 := by ring
      exact hm2.trans (hpow.trans (pow_le_pow_right₀ h1x hle))

/-- Polynomial scale below the sparse horizon. -/
structure Scale where
  cls : Quotient scaleSetoid
  bound : BelowHorizon cls.out

namespace Scale

def rep (G : Scale) : HR :=
  max 2 |G.cls.out|

def v (G : Scale) : HR := G.rep

def hnatPow (a b : HN) : HN := hyMap₂ (· ^ ·) a b
def htwoPow (b : HN) : HN := hyMap (fun k : ℕ => 2 ^ k) b

def of (x : HR) (hx : BelowHorizon x) : Scale where
  cls := Quotient.mk scaleSetoid x
  bound := by
    have hrel : scaleSetoid.r (Quotient.mk scaleSetoid x).out x :=
      Quotient.exact (Quotient.out_eq (Quotient.mk scaleSetoid x))
    intro hgrow
    apply hx
    obtain ⟨n1, hn1⟩ := hgrow
    obtain ⟨n2, hn2⟩ := hrel.1
    simp only [abs_one, mul_one] at hn1 hn2 ⊢
    have h1x : (1 : HR) ≤ max 2 |x| := le_trans (by norm_num) (le_max_left _ _)
    have hmo : max 2 |(Quotient.mk scaleSetoid x).out| ≤ max 2 |x| ^ max 1 n2 := by
      apply max_le
      · calc (2 : HR) ≤ max 2 |x| := le_max_left _ _
          _ = max 2 |x| ^ 1 := (pow_one _).symm
          _ ≤ max 2 |x| ^ max 1 n2 := pow_le_pow_right₀ h1x (le_max_left _ _)
      · exact hn2.trans (pow_le_pow_right₀ h1x (le_max_right _ _))
    refine ⟨max 1 n2 * n1, ?_⟩
    simp only [abs_one, mul_one]
    exact hn1.trans (by
      rw [pow_mul]
      exact pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _)) hmo n1)

/-- Moderate growth at scale G. -/
def Mod (G : Scale) (x : HR) : Prop := Grow G.v x 1

/-- Infinitesimally small relative to scale G. -/
def Tiny (G : Scale) (x : HR) : Prop := Much G.v x 1

/-- Hyperfinite residue ring at scale G. -/
structure R (G : Scale) where
  val : HR

def R.of {G : Scale} (x : HR) : G.R := ⟨x⟩

instance (G : Scale) : Zero G.R := ⟨⟨0⟩⟩
instance (G : Scale) : One G.R := ⟨⟨1⟩⟩
instance (G : Scale) : Add G.R := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance (G : Scale) : Sub G.R := ⟨fun a b => ⟨a.val - b.val⟩⟩
instance (G : Scale) : Neg G.R := ⟨fun a => ⟨-a.val⟩⟩
instance (G : Scale) : Mul G.R := ⟨fun a b => ⟨a.val * b.val⟩⟩
instance (G : Scale) : Div G.R := ⟨fun a b => ⟨a.val / b.val⟩⟩
instance (G : Scale) : LE G.R := ⟨fun a b => AlmostLE G.v a.val b.val⟩
instance (G : Scale) : LT G.R := ⟨fun a b => Much G.v (max (b.val - a.val) 0) 1 ∧ ¬ AlmostEq G.v a.val b.val⟩

/-- Internal cardinality bounded by a polynomial in G. -/
class Small (G : Scale) (I : Obj.{0}) : Prop where
  fin : HFinite I
  card_mod : G.Mod (hnatToReal (hcard I))

def leScale (H K : Scale) : Prop := Grow K.v H.v 1
def ltScale (H K : Scale) : Prop := Much H.v 1 K.v

end Scale

private theorem hr_lt_germ {a b : Sample → ℝ} :
    (∀ᶠ w in full, a (trim Stage.first w) < b (trim Stage.first w)) →
    germ Stage.first a < germ Stage.first b := fun h => by
  change hyPred₂ (· < ·) (germ Stage.first a) (germ Stage.first b)
  exact (hyPred₂_iff (· < ·)).mpr h

private theorem hr_le_germ {a b : Sample → ℝ} :
    (∀ᶠ w in full, a (trim Stage.first w) ≤ b (trim Stage.first w)) →
    germ Stage.first a ≤ germ Stage.first b := fun h => by
  change hyPred₂ (· ≤ ·) (germ Stage.first a) (germ Stage.first b)
  exact (hyPred₂_iff (· ≤ ·)).mpr h

private theorem horizonH_eq :
    horizonH = germ Stage.first (fun s => ((max 2 (horizonCount s.head.outer) : ℕ) : ℝ)) := by
  simp only [horizonH, hnatToReal, horizonN, hyMap_germ]

private theorem hpow_idx_eq (r : ℕ) :
    hnatToReal (Scale.htwoPow (idx ^ r)) =
      germ Stage.first (fun s => ((2 ^ ((max 2 s.head.outer) ^ r) : ℕ) : ℝ)) := by
  have h1 : idx ^ r = germ Stage.first (fun s => (max 2 s.head.outer) ^ r) := by
    induction r with
    | zero =>
      rw [pow_zero]
      exact (germ_const Stage.first 1).symm
    | succ k ih =>
      rw [pow_succ, ih, idx]
      change hyMap₂ (· * ·) _ _ = _
      exact hyMap₂_germ (· * ·) Stage.first _ _
  simp only [hnatToReal, Scale.htwoPow, h1, hyMap_germ]

/-- Bottom scale representing bounded and infinitesimal comparisons. -/
def botScale : Scale :=
  Scale.of 2 (by
    intro ⟨m, hm⟩
    simp only [abs_one, mul_one, abs_of_pos (by norm_num : (0 : HR) < 2), max_self] at hm
    obtain ⟨M, hM⟩ := horizonCount_gt_nat (2 ^ m)
    have h2m : (2 : HR) ^ m = germ Stage.first (fun _ => ((2 ^ m : ℕ) : ℝ)) := by
      have : (2 : HR) ^ m = std ((2 ^ m : ℕ) : ℝ) := by norm_cast
      rw [this, ← germ_const Stage.first]
    have hlt : (2 : HR) ^ m < horizonH := by
      rw [h2m, horizonH_eq]
      refine hr_lt_germ ?_
      filter_upwards [plane (Plane.outer_ge M)] with w hw
      exact_mod_cast (hM _ hw).trans_le (le_max_right _ _)
    have hnn : 0 ≤ horizonH := by
      rw [show (0 : HR) = germ Stage.first (fun _ => (0 : ℝ)) from (germ_const Stage.first 0).symm, horizonH_eq]
      exact hr_le_germ (Filter.Eventually.of_forall fun _ => by exact_mod_cast Nat.zero_le _)
    rw [abs_of_nonneg hnn] at hm
    exact hlt.not_ge hm)

/-- Every tower power `2 ^ (idx ^ r)` lies strictly below `horizonH`. -/
theorem belowHorizon_pow_idx (r : ℕ) : BelowHorizon (hnatToReal (Scale.htwoPow (idx ^ r))) := by
  intro ⟨m, hm⟩
  simp only [abs_one, mul_one] at hm
  have hzero : (0 : HR) = germ Stage.first (fun _ => (0 : ℝ)) := (germ_const Stage.first 0).symm
  have htwo : (2 : HR) = germ Stage.first (fun _ => (2 : ℝ)) := (germ_const Stage.first 2).symm
  have hnn : 0 ≤ hnatToReal (Scale.htwoPow (idx ^ r)) := by
    rw [hzero, hpow_idx_eq r]
    exact hr_le_germ (Filter.Eventually.of_forall fun _ => by exact_mod_cast Nat.zero_le _)
  have hge2 : (2 : HR) ≤ hnatToReal (Scale.htwoPow (idx ^ r)) := by
    rw [htwo, hpow_idx_eq r]
    exact hr_le_germ (Filter.Eventually.of_forall fun w => by
      exact_mod_cast Nat.le_self_pow (by positivity) 2)
  have hnnH : 0 ≤ horizonH := by
    rw [hzero, horizonH_eq]
    exact hr_le_germ (Filter.Eventually.of_forall fun _ => by exact_mod_cast Nat.zero_le _)
  rw [abs_of_nonneg hnn, max_eq_right hge2, abs_of_nonneg hnnH] at hm
  have hM : ∃ M : ℕ, ∀ n : ℕ, M ≤ n → 2 ^ (m * (max 2 n) ^ r) < horizonCount n := by
    let c := m + 1
    let K := (r + 1).factorial * c * 200000 * 2 ^ (r + 1)
    refine ⟨max 2 (K + 20), fun n hn => ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hnk : K + 20 ≤ n := le_trans (le_max_right _ _) hn
    have hmax : max 2 n = n := max_eq_right hn2
    rw [hmax]
    have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have ht_ge_n : n ≤ n ^ (510000000 + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) n
    have hpow_half : ((n : ℝ) / 2) ^ (r + 1) / ((r + 1).factorial : ℝ) ≤
        Real.exp ((n : ℝ) * (1 / 2 : ℝ)) := by
      have htmp := Real.pow_div_factorial_le_exp ((n : ℝ) * (1 / 2 : ℝ)) (by linarith) (r + 1)
      simpa only [show (n : ℝ) * (1 / 2 : ℝ) = (n : ℝ) / 2 by ring] using htmp
    have h2pow_ge : Real.exp ((n : ℝ) * (1 / 2 : ℝ)) ≤ ((2 ^ (n ^ (510000000 + 1)) : ℕ) : ℝ) := by
      have h1 : (n : ℝ) * (1 / 2 : ℝ) ≤ ((n ^ (510000000 + 1) : ℕ) : ℝ) * Real.log 2 := by
        have : (n : ℝ) ≤ ((n ^ (510000000 + 1) : ℕ) : ℝ) := by exact_mod_cast ht_ge_n
        nlinarith
      have h2 : Real.exp (((n ^ (510000000 + 1) : ℕ) : ℝ) * Real.log 2) = ((2 ^ (n ^ (510000000 + 1)) : ℕ) : ℝ) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_cast
      exact (Real.exp_le_exp.mpr h1).trans_eq h2
    have hlow : ((n : ℝ) / 2) ^ (r + 1) / ((r + 1).factorial : ℝ) ≤ ((2 ^ (n ^ (510000000 + 1)) : ℕ) : ℝ) :=
      hpow_half.trans h2pow_ge
    have hfac_pos : (0 : ℝ) < ((r + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r + 1)
    have hKr : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : K ≤ n)
    have hlin : ((m * n ^ r : ℕ) : ℝ) < (57 / 200000 : ℝ) * ((2 ^ (n ^ (510000000 + 1)) : ℕ) : ℝ) := by
      have hbig : ((m * n ^ r : ℕ) : ℝ) <
          (57 / 200000 : ℝ) * (((n : ℝ) / 2) ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
        have hm_lt : (m : ℝ) < (c : ℝ) := by exact_mod_cast Nat.lt_succ_self m
        have hK_eq : (K : ℝ) = ((r + 1).factorial : ℝ) * (c : ℝ) * 200000 * (2 : ℝ) ^ (r + 1) := by
          dsimp [K]; push_cast; ring
        have hpow_pos : (0 : ℝ) < (n : ℝ) ^ r := pow_pos hnr_pos r
        have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := by positivity
        push_cast
        rw [div_pow, show (n : ℝ) ^ (r + 1) = (n : ℝ) ^ r * (n : ℝ) by ring]
        field_simp
        nlinarith [hKr, hK_eq, hm_lt, hpow_pos, h2p_pos, hfac_pos]
      exact hbig.trans_le (mul_le_mul_of_nonneg_left hlow (by norm_num))
    have hd_log : Real.log ((2 ^ (2 ^ (n ^ (510000000 + 1))) : ℕ) : ℝ) =
        ((2 ^ (n ^ (510000000 + 1)) : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hstep1 : (57 / 200000 : ℝ) * ((2 ^ (n ^ (510000000 + 1)) : ℕ) : ℝ) ≤
        Real.exp ((57 / 100000 : ℝ) * Real.log ((2 ^ (2 ^ (n ^ (510000000 + 1))) : ℕ) : ℝ)) := by
      have ha : (57 / 200000 : ℝ) * ((2 ^ (n ^ (510000000 + 1)) : ℕ) : ℝ) ≤
          (57 / 100000 : ℝ) * Real.log ((2 ^ (2 ^ (n ^ (510000000 + 1))) : ℕ) : ℝ) := by
        rw [hd_log]; nlinarith [Nat.cast_nonneg (α := ℝ) (2 ^ (n ^ (510000000 + 1)))]
      exact ha.trans (by linarith [Real.add_one_le_exp ((57 / 100000 : ℝ) * Real.log ((2 ^ (2 ^ (n ^ (510000000 + 1))) : ℕ) : ℝ))])
    have hgoal_r : ((2 ^ (m * n ^ r) : ℕ) : ℝ) <
        Real.exp (Real.exp ((57 / 100000 : ℝ) * Real.log ((2 ^ (2 ^ (n ^ (510000000 + 1))) : ℕ) : ℝ))) := by
      have h1 : Real.exp (((m * n ^ r : ℕ) : ℝ) * Real.log 2) = ((2 ^ (m * n ^ r) : ℕ) : ℝ) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_cast
      rw [← h1]
      apply Real.exp_lt_exp.mpr
      have hm1 : ((m * n ^ r : ℕ) : ℝ) * Real.log 2 ≤ ((m * n ^ r : ℕ) : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (m * n ^ r)]
      exact (hm1.trans_lt hlin).trans_le hstep1
    exact_mod_cast hgoal_r.trans_le (Nat.le_ceil _)
  obtain ⟨M, hM⟩ := hM
  have hpow_m : hnatToReal (Scale.htwoPow (idx ^ r)) ^ m =
      germ Stage.first (fun s => ((2 ^ (m * (max 2 s.head.outer) ^ r) : ℕ) : ℝ)) := by
    rw [hpow_idx_eq r]
    have hp : ∀ (f : Sample → ℝ) (k : ℕ), germ Stage.first f ^ k = germ Stage.first (fun s => f s ^ k) := by
      intro f k
      induction k with
      | zero =>
        rw [pow_zero]
        exact (germ_const Stage.first 1).symm
      | succ k ih =>
        rw [pow_succ, ih]
        exact hyMap₂_germ (· * ·) Stage.first _ _
    rw [hp]
    apply germ_eq.mpr
    refine Filter.Eventually.of_forall fun s => ?_
    push_cast; rw [← pow_mul, mul_comm]
  have hlt : hnatToReal (Scale.htwoPow (idx ^ r)) ^ m < horizonH := by
    rw [hpow_m, horizonH_eq]
    refine hr_lt_germ ?_
    filter_upwards [plane (Plane.outer_ge M)] with w hw
    exact_mod_cast (hM _ hw).trans_le (le_max_right _ _)
  exact hlt.not_ge hm

/-- Scale bit length sequence (transparent definition, zero hidden boundary). -/
def Qbits (i : ℕ) : HN := idx ^ (i + 1)

def QN (i : ℕ) : HN := Scale.htwoPow (Qbits i)

def Q (i : ℕ) : HR := hnatToReal (QN i)

def QS (i : ℕ) : Scale :=
  Scale.of (Q i) (belowHorizon_pow_idx (i + 1))

/-- Slack bit length sequence. -/
def Slackbits (i : ℕ) : HN := Qbits 510000000 / idx ^ i

def SlackN (i : ℕ) : HN := Scale.htwoPow (Slackbits i)

def Slack (i : ℕ) : HR := hnatToReal (SlackN i)

/-- Every Slack i is bounded by Q 510000000, hence lies below horizonH. -/
theorem slack_below (i : ℕ) : BelowHorizon (Slack i) := by
  intro ⟨m, hm⟩
  apply belowHorizon_pow_idx 510000001
  refine ⟨m, ?_⟩
  simp only [abs_one, mul_one] at hm ⊢
  have hzero : (0 : HR) = germ Stage.first (fun _ => (0 : ℝ)) := (germ_const Stage.first 0).symm
  have hslack_eq : Slack i =
      germ Stage.first (fun s => ((2 ^ (((max 2 s.head.outer) ^ 510000001) / ((max 2 s.head.outer) ^ i)) : ℕ) : ℝ)) := by
    have hpow : ∀ r : ℕ, idx ^ r = germ Stage.first (fun s => (max 2 s.head.outer) ^ r) := fun r => by
      induction r with
      | zero =>
        rw [pow_zero]
        exact (germ_const Stage.first 1).symm
      | succ k ih =>
        rw [pow_succ, ih, idx]
        exact hyMap₂_germ (· * ·) Stage.first _ _
    have hdiv : Slackbits i = germ Stage.first (fun s => ((max 2 s.head.outer) ^ 510000001) / ((max 2 s.head.outer) ^ i)) := by
      rw [Slackbits, Qbits, hpow 510000001, hpow i]
      exact hyMap₂_germ (· / ·) Stage.first _ _
    simp only [Slack, SlackN, Scale.htwoPow, hnatToReal, hdiv, hyMap_germ]
  have hq_eq : Q 510000000 = hnatToReal (Scale.htwoPow (idx ^ 510000001)) := rfl
  have hle : Slack i ≤ Q 510000000 := by
    rw [hslack_eq, hq_eq, hpow_idx_eq 510000001]
    exact hr_le_germ (Filter.Eventually.of_forall fun _ => by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self _ _))
  have hnnS : 0 ≤ Slack i := by
    rw [hzero, hslack_eq]
    exact hr_le_germ (Filter.Eventually.of_forall fun _ => by exact_mod_cast Nat.zero_le _)
  have hnnQ : 0 ≤ Q 510000000 := hnnS.trans hle
  have hmax : max 2 |Slack i| ≤ max 2 |Q 510000000| := by
    rw [abs_of_nonneg hnnS, abs_of_nonneg hnnQ]
    exact max_le_max_left 2 hle
  exact hm.trans (pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _)) hmax m)

def SlackS (i : ℕ) : Scale :=
  Scale.of (Slack i) (slack_below i)

/-- Exponential jump bit length sequence. -/
def Ejbits (j : ℕ) : HN := Qbits 510000000 ^ (j + 1)

def EjN (j : ℕ) : HN := Scale.htwoPow (Ejbits j)

def Ej (j : ℕ) : HR := hnatToReal (EjN j)

theorem ej_below (j : ℕ) : BelowHorizon (Ej j) := by
  have heq : Ej j = hnatToReal (Scale.htwoPow (idx ^ (510000001 * (j + 1)))) := by
    dsimp [Ej, EjN, Ejbits, Qbits]
    rw [pow_mul]
  rw [heq]
  exact belowHorizon_pow_idx (510000001 * (j + 1))

def EjS (j : ℕ) : Scale :=
  Scale.of (Ej j) (ej_below j)

/-- Cloud parameter for spectator cardinality bounds. -/
def Cloud (i : ℕ) : HR := Q i

/-- Hyperfinite finite subset of an internal object. -/
abbrev HFinset (I : Obj.{0}) : Type :=
  obj₁ Finset I

/-- Membership test for hyperfinite subsets (pure-germ via Obj.ofToken). -/
def HFinset.mem {I : Obj.{0}} (x : I) (s : HFinset I) : Prop :=
  ∃ (j : Stage) (α : Sample → Type) (p : Sample → D.{0}) (q : Sample → D.{0}),
    I.token = g j α ∧ payload x = g j p ∧ payload s = g j q ∧
      ∀ᶠ k in base j, ∃ (h1 : (p k).type = α k) (h2 : (q k).type = Finset (α k)),
        cast h1 (p k).val ∈ cast h2 (q k).val

/-- Cardinality of a hyperfinite finite subset. -/
def HFinset.card {I : Obj.{0}} (s : HFinset I) : HN :=
  letI := Classical.propDecidable
  (germEquiv ℕ).symm (G.map₂ (fun (α : Type) (d : D.{0}) =>
    if h : d.type = Finset α then (cast h d.val).card else 0) I.token (payload s))

/-- Subset relation on HFinset. -/
def HFinset.Subset {I : Obj.{0}} (s t : HFinset I) : Prop :=
  ∀ x : I, HFinset.mem x s → HFinset.mem x t

/-- Lightness: finite set cardinality is bounded at scale G. -/
class ScaleLight (G : Scale) {I : Obj.{0}} (s : HFinset I) : Prop where
  card_mod : G.Mod (hnatToReal s.card)

/-- Ambient legality space descriptor carrying a concrete predicate. -/
structure LegalSpace where
  carrier : Type 2
  valid : carrier → Prop

/-- Law assigning a legality carrier to a type. -/
class HasLaw (α : Type 1) (sp : LegalSpace) : Type 2 where
  encode : α → sp.carrier

/-- Sparse legality predicate backed by a concrete LegalSpace. -/
def Legal {sp : LegalSpace} {α : Type 1} [HasLaw α sp] (x : α) : Prop :=
  sp.valid (HasLaw.encode x)

/-- Observation cutoff at scale G. -/
structure Obs (G : Scale) where
  eps : HR
  eps_nonneg : 0 ≤ eps
  mod : G.Mod (1 / (eps + 1))

def Obs.Vanish {G : Scale} (s : Obs G) (x : G.R) : Prop :=
  |x.val| ≤ s.eps

def Obs.top (G : Scale) : Obs G where
  eps := 0
  eps_nonneg := le_rfl
  mod := ⟨0, by simp⟩

/-- Probe index type for uniform legality / surjectivity conditions. -/
structure Probe where
  I : Obj.{0}
  fin : HFinite I

/-- Testable internal index type (hyperfinite with horizon-bounded cardinality). -/
class Testable (I : Obj.{0}) : Prop where
  finite : HFinite I
  bounded : Grow horizonH (hnatToReal (hcard I)) 1

/-- Internal averaging functional over a hyperfinite index object. -/
def ravg {I : Obj.{0}} [HFinite I] (f : Arr I HReal) : HR := by
  classical
  let s := tokStage I
  let α := tokRep I
  have hI : I.token = g s α := tok_eq I
  have hF : (Arr I HReal).token = g s (fun k => α k → ℝ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hI, HReal, fixed]; rfl
  let pf := exists_pay ((tok_payload f).trans hF)
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  exact germ rf.stage (fun k =>
    if _hfin : Finite (α (rf k)) then
      letI := Fintype.ofFinite (α (rf k))
      (∑ x : α (rf k), fv k x) / (Fintype.card (α (rf k)) : ℝ)
    else 0)

/-- Internal finite summation over a hyperfinite index object at scale G. -/
def ScaleSum {G : Scale} {I : Obj.{0}} [HFinite I] (f : Arr I HReal) : G.R := by
  classical
  let s := tokStage I
  let α := tokRep I
  have hI : I.token = g s α := tok_eq I
  have hF : (Arr I HReal).token = g s (fun k => α k → ℝ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hI, HReal, fixed]; rfl
  let pf := exists_pay ((tok_payload f).trans hF)
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  exact Scale.R.of (germ rf.stage (fun k =>
    if _hfin : Finite (α (rf k)) then
      letI := Fintype.ofFinite (α (rf k))
      ∑ x : α (rf k), fv k x
    else 0))

/-- Exact Mathlib statement of Effective Prime Number Theorem (matches p269 verbatim). -/
def PntLogp (p : Nat.Primes) : ℝ := Real.log p.val

def PntW (x : ℝ) : ℝ := ∑' p : Nat.Primes, if PntLogp p ≤ x then PntLogp p else 0

def PntEffective : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
    |PntW x - Real.exp x| ≤ C * Real.exp (x / 2) * (1 + x) ^ 2

end Conjectures.Bsd.ShaAvInitialL2V1
