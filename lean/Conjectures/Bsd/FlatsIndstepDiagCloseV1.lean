import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepDiagCloseV1.M12DiagTrialDispatch

/-!
Diagonal closure for `L-bsd-flats-indstep-diag-close-v1`:
`Conjectures.Bsd.ShaFlatsIndstepV1.DiagonalAPIProp`.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/HeckeWeil/Flats/Diag/Close.lean` and `OAI/NumberTheory/HeckeWeil/Flats/{Paid,Near}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.FlatsIndstepDiagCloseV1

open scoped Classical
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.PatchUpperFaithfulV3.V3

namespace Diag

/-! ### PaidV3 and NearV3 helpers -/

private lemma paid_mul_left {k : ℕ} {X : Type} [Finite X] {V : EViewV3 (PointV3 k) X}
    {f : X → ℚ} {a : ℝ} (h : PaidV3 V f a) (r : ℚ) :
    PaidV3 V (fun x => r * f x) a :=
  PaidV3.mono (PaidV3.mul (PaidV3.here (0 : PointV3 k) (fun _ _ _ => rfl)) h) (by linarith)

private lemma near_refl (z : ℕ) (x : ℚ) : NearV3 z x x :=
  ⟨0, by simp⟩

private lemma near_add_left {z : ℕ} {x y : ℚ} (h : NearV3 z x y) (a : ℚ) :
    NearV3 z (a + x) (a + y) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, ?_⟩
  simpa [add_sub_add_left_eq_sub] using hd

private lemma near_shift {n m : ℕ} {x y : ℚ} (h : NearV3 n x y) (e : ℤ)
    (he : m + e.natAbs ≤ n) :
    NearV3 m ((2 : ℚ) ^ e * x) ((2 : ℚ) ^ e * y) := by
  obtain ⟨d, hd⟩ := h
  have hge : (0 : ℤ) ≤ (n : ℤ) + e - (m : ℤ) := by omega
  let k : ℕ := ((n : ℤ) + e - (m : ℤ)).toNat
  have hk : (k : ℤ) = (n : ℤ) + e - (m : ℤ) := Int.toNat_of_nonneg hge
  refine ⟨d * (2 : ℤ) ^ k, ?_⟩
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have hpow : (2 : ℚ) ^ m * ((d * (2 : ℤ) ^ k : ℤ) : ℚ) = (2 : ℚ) ^ e * ((2 : ℚ) ^ n * (d : ℚ)) := by
    push_cast
    have h1 : (2 : ℚ) ^ m * (2 : ℚ) ^ k = (2 : ℚ) ^ e * (2 : ℚ) ^ n := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ h2ne, ← zpow_add₀ h2ne]
      congr 1; omega
    calc (2 : ℚ) ^ m * ((d : ℚ) * (2 : ℚ) ^ k) = (2 : ℚ) ^ m * (2 : ℚ) ^ k * (d : ℚ) := by ring
      _ = (2 : ℚ) ^ e * (2 : ℚ) ^ n * (d : ℚ) := by rw [h1]
      _ = (2 : ℚ) ^ e * ((2 : ℚ) ^ n * (d : ℚ)) := by ring
  rw [hpow, show (2 : ℚ) ^ e * x - (2 : ℚ) ^ e * y - (2 : ℚ) ^ e * ((2 : ℚ) ^ n * (d : ℚ)) =
      (2 : ℚ) ^ e * (x - y - (2 : ℚ) ^ n * (d : ℚ)) by ring,
    abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℚ) < 2) e)]
  calc (2 : ℚ) ^ e * |x - y - (2 : ℚ) ^ n * (d : ℚ)|
      ≤ (2 : ℚ) ^ e * (2 : ℚ) ^ (-(n : ℤ)) :=
        mul_le_mul_of_nonneg_left hd (zpow_nonneg (by norm_num) e)
    _ = (2 : ℚ) ^ (e + -(n : ℤ)) := (zpow_add₀ h2ne e (-(n : ℤ))).symm
    _ ≤ (2 : ℚ) ^ (-(m : ℤ)) := zpow_right_mono₀ (by norm_num) (by omega)

private lemma near_sum {ι : Type} [Fintype ι] {n m : ℕ} {f g : ι → ℚ}
    (h : ∀ i, NearV3 n (f i) (g i)) (hm : m + Nat.clog 2 (Nat.card ι) ≤ n) :
    NearV3 m (∑ i, f i) (∑ i, g i) := by
  let d : ι → ℤ := fun i => Classical.choose (h i)
  have hd : ∀ i, |f i - g i - (2 : ℚ) ^ n * (d i : ℚ)| ≤ (2 : ℚ) ^ (-(n : ℤ)) :=
    fun i => Classical.choose_spec (h i)
  have hmn : m ≤ n := by omega
  refine ⟨(∑ i, d i) * (2 : ℤ) ^ (n - m), ?_⟩
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have hpow : (2 : ℚ) ^ m * (((∑ i, d i) * (2 : ℤ) ^ (n - m) : ℤ) : ℚ) =
      ∑ i, (2 : ℚ) ^ n * (d i : ℚ) := by
    push_cast
    rw [← Finset.mul_sum]
    have h1 : (2 : ℚ) ^ m * (2 : ℚ) ^ (n - m) = (2 : ℚ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hmn]
    calc (2 : ℚ) ^ m * ((∑ i, (d i : ℚ)) * (2 : ℚ) ^ (n - m))
        = (2 : ℚ) ^ m * (2 : ℚ) ^ (n - m) * ∑ i, (d i : ℚ) := by ring
      _ = (2 : ℚ) ^ n * ∑ i, (d i : ℚ) := by rw [h1]
  rw [hpow, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hcard : (Fintype.card ι : ℚ) ≤ (2 : ℚ) ^ (Nat.clog 2 (Nat.card ι)) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Nat.card ι)
  calc |∑ i, (f i - g i - (2 : ℚ) ^ n * (d i : ℚ))|
      ≤ ∑ i, |f i - g i - (2 : ℚ) ^ n * (d i : ℚ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, (2 : ℚ) ^ (-(n : ℤ)) := Finset.sum_le_sum (fun i _ => hd i)
    _ = (Fintype.card ι : ℚ) * (2 : ℚ) ^ (-(n : ℤ)) := by simp
    _ ≤ (2 : ℚ) ^ (Nat.clog 2 (Nat.card ι)) * (2 : ℚ) ^ (-(n : ℤ)) :=
        mul_le_mul_of_nonneg_right hcard (zpow_nonneg (by norm_num) _)
    _ = (2 : ℚ) ^ ((Nat.clog 2 (Nat.card ι) : ℤ) + -(n : ℤ)) := by
        rw [← zpow_natCast, ← zpow_add₀ h2ne]
    _ ≤ (2 : ℚ) ^ (-(m : ℤ)) := zpow_right_mono₀ (by norm_num) (by omega)

private lemma near_trans {n m : ℕ} {x y z : ℚ}
    (h1 : NearV3 n x y) (h2 : NearV3 n y z) (hm : m + 1 ≤ n) :
    NearV3 m x z := by
  obtain ⟨d1, hd1⟩ := h1
  obtain ⟨d2, hd2⟩ := h2
  have hmn : m ≤ n := by omega
  refine ⟨(d1 + d2) * (2 : ℤ) ^ (n - m), ?_⟩
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have hpow : (2 : ℚ) ^ m * (((d1 + d2) * (2 : ℤ) ^ (n - m) : ℤ) : ℚ) =
      (2 : ℚ) ^ n * (d1 : ℚ) + (2 : ℚ) ^ n * (d2 : ℚ) := by
    push_cast
    have h1 : (2 : ℚ) ^ m * (2 : ℚ) ^ (n - m) = (2 : ℚ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hmn]
    calc (2 : ℚ) ^ m * (((d1 : ℚ) + (d2 : ℚ)) * (2 : ℚ) ^ (n - m))
        = (2 : ℚ) ^ m * (2 : ℚ) ^ (n - m) * ((d1 : ℚ) + (d2 : ℚ)) := by ring
      _ = (2 : ℚ) ^ n * ((d1 : ℚ) + (d2 : ℚ)) := by rw [h1]
      _ = (2 : ℚ) ^ n * (d1 : ℚ) + (2 : ℚ) ^ n * (d2 : ℚ) := by ring
  rw [hpow, show x - z - ((2 : ℚ) ^ n * (d1 : ℚ) + (2 : ℚ) ^ n * (d2 : ℚ)) =
      (x - y - (2 : ℚ) ^ n * (d1 : ℚ)) + (y - z - (2 : ℚ) ^ n * (d2 : ℚ)) by ring]
  calc |(x - y - (2 : ℚ) ^ n * (d1 : ℚ)) + (y - z - (2 : ℚ) ^ n * (d2 : ℚ))|
      ≤ |x - y - (2 : ℚ) ^ n * (d1 : ℚ)| + |y - z - (2 : ℚ) ^ n * (d2 : ℚ)| := abs_add_le _ _
    _ ≤ (2 : ℚ) ^ (-(n : ℤ)) + (2 : ℚ) ^ (-(n : ℤ)) := add_le_add hd1 hd2
    _ = (2 : ℚ) ^ (1 : ℤ) * (2 : ℚ) ^ (-(n : ℤ)) := by ring
    _ = (2 : ℚ) ^ ((1 : ℤ) + -(n : ℤ)) := (zpow_add₀ h2ne 1 (-(n : ℤ))).symm
    _ ≤ (2 : ℚ) ^ (-(m : ℤ)) := zpow_right_mono₀ (by norm_num) (by omega)

private lemma abs_sum_bits {ι : Type} [Fintype ι] {m M : ℕ} {f : ι → ℚ}
    (h : ∀ i, |f i| ≤ (2 : ℚ) ^ m) (hm : m + Nat.clog 2 (Nat.card ι) ≤ M) :
    |∑ i, f i| ≤ (2 : ℚ) ^ M := by
  have hcard : (Fintype.card ι : ℚ) ≤ (2 : ℚ) ^ (Nat.clog 2 (Nat.card ι)) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Nat.card ι)
  calc |∑ i, f i|
      ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, (2 : ℚ) ^ m := Finset.sum_le_sum (fun i _ => h i)
    _ = (Fintype.card ι : ℚ) * (2 : ℚ) ^ m := by simp
    _ ≤ (2 : ℚ) ^ (Nat.clog 2 (Nat.card ι)) * (2 : ℚ) ^ m :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 : ℚ) ^ (Nat.clog 2 (Nat.card ι) + m) := (pow_add 2 _ _).symm
    _ ≤ (2 : ℚ) ^ M := pow_le_pow_right₀ (by norm_num) (by omega)

/-! ### Diagonal closure (`Diag/Close.lean`) -/

lemma echo_plant {c : Scale} (u : c.Unlane) (a : Software c) (r : TipV3 c.k → Rail c) :
    echoAll u (plant u a r) = returnRailV3 r := by
  simp only [echoAll, echo, rails_plant, returnRailV3]
  congr 1
  exact propext ⟨fun h i => funext fun l => h l i, fun h l i => congrFun (h i) l⟩

lemma rail_radius {c : Scale} (v : PointV3 c.k) (hv : v ∈ (railViewV3 c.k (Rail c)).supp) :
    dist v 0 ≤ 1 := by
  rcases hv with ⟨r, s, h⟩
  change ¬(∀ t : TipV3 c.k, v = poleV3 t → r t = s t) at h
  push_neg at h
  obtain ⟨⟨b, i⟩, rfl, _⟩ := h
  cases b <;> simp [poleV3]

lemma reads {c : Scale} (u : c.Unlane) (a : Software c) (m : c.Cmd) (z : c.Scratch) :
    EViewV3.le ((c.socketView (partition c)).comap (fun r => m.socket (plant u a r) z))
      (railViewV3 c.k (Rail c)) := by
  intro v r s h t i eq
  change Scale.fetch (plant u a r) z i.1 (m.addr t i) =
    Scale.fetch (plant u a s) z i.1 (m.addr t i)
  induction (m.addr t i) using Fin.addCases with
  | left j =>
    simp only [Scale.fetch, Fin.addCases_left]
    exact plant_local u a (i.1, j) (h ((partition c) i.1).1 eq)
  | right j =>
    simp [Scale.fetch]

abbrev Sensor (c : Scale) := (c.Tick → c.Input) → ℚ

abbrev Test {c : Scale} (p : c.Plan) := Bits p.bits × c.Scratch

def piece {c : Scale} (p : c.Plan) (d : Sensor c) (x : c.Exterior) (i : Test p) : ℚ :=
  (p.cmd i.1).elim 0 (fun m => (2 : ℚ) ^ m.exponent.val * d (input m x i.2))

def observe {c : Scale} (p : c.Plan) (d : Sensor c) (x : c.Exterior) : ℚ :=
  ∑ i, piece p d x i

lemma observe_eq {c : Scale} (p : c.Plan) (d : Sensor c) (x : c.Exterior) :
    observe p d x = ∑ b, (p.cmd b).elim 0 (weight d x) := by
  unfold observe Test
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  cases h : p.cmd b <;> simp [piece, h, weight, Finset.mul_sum]

lemma samples {c : Scale} (p : c.Plan) :
    Nat.clog 2 (Nat.card (Test p)) ≤ c.E / c.r ^ shield 1000 := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdH := c.dH_eq
  unfold Test Scale.Scratch
  rw [Nat.card_prod, card_bits, Nat.card_fun, card_bits, ← pow_mul, ← pow_add,
    Nat.clog_pow 2 _ (by decide)]
  have h1 : p.bits ≤ c.E / c.r ^ shield 1000 / 2 := by
    have hpb : p.bits ≤ c.E / c.J ^ 6 := p.small
    rw [E_div_J_pow2 c 6 (by decide)] at hpb
    have hEr2 : c.E / c.r ^ shield 1000 / 2 =
        2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 1000 * c.R - 1) := by
      rw [shield_eq, ScaleAux.E_pow2 c, c.r_eq, ← pow_mul, mul_comm c.R 1000,
        Nat.pow_div (by omega) (by decide)]
      have ha : c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 1000 * c.R =
          (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 1000 * c.R - 1) + 1 := by omega
      conv_lhs => rw [ha, pow_succ]
      exact Nat.mul_div_cancel _ (by decide)
    rw [hEr2]
    exact hpb.trans (ScaleAux.two_pow_le_two_pow_iff (by omega))
  have h2 : Nat.card c.Inner * c.q ≤ c.E / c.r ^ shield 1000 / 2 := by
    simp only [Scale.Inner, Scale.Page, Nat.card_prod, Nat.card_fin]
    have hpc : c.pageCount = 2 * c.k * (c.P / c.q / c.T) := rfl
    have hPqT : c.P / c.q / c.T = 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) - c.dT) := by
      rw [P_div_q_pow2 c, c.T_eq, Nat.pow_div (by omega) (by decide)]
    have hinn : c.innerFill = 2 ^ (2 * c.dT - 2000 * c.R) := by
      unfold Scale.innerFill
      rw [shield_eq, c.T_eq, c.r_eq, ← pow_mul, mul_comm c.dT 2, ← pow_mul, mul_comm c.R 2000,
        Nat.pow_div (by omega) (by decide)]
    have h2k : 2 * c.k ≤ c.r := by
      have hk := c.k_upper
      rw [c.r_eq]
      exact (by omega : 2 * c.k ≤ c.R).trans Nat.lt_two_pow_self.le
    have hEr2 : c.E / c.r ^ shield 1000 / 2 =
        2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 1000 * c.R - 1) := by
      rw [shield_eq, ScaleAux.E_pow2 c, c.r_eq, ← pow_mul, mul_comm c.R 1000,
        Nat.pow_div (by omega) (by decide)]
      have ha : c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 1000 * c.R =
          (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 1000 * c.R - 1) + 1 := by omega
      conv_lhs => rw [ha, pow_succ]
      exact Nat.mul_div_cancel _ (by decide)
    rw [hpc, hPqT, hinn, ScaleAux.q_pow2 c, hEr2]
    calc 2 * c.k * 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) - c.dT) *
          2 ^ (2 * c.dT - 2000 * c.R) * 2 ^ (c.dH - 20 * c.dp)
        ≤ 2 ^ c.R * 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) - c.dT) *
          2 ^ (2 * c.dT - 2000 * c.R) * 2 ^ (c.dH - 20 * c.dp) := by
          rw [← c.r_eq]; gcongr
      _ = 2 ^ (c.R + (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) - c.dT) +
          (2 * c.dT - 2000 * c.R) + (c.dH - 20 * c.dp)) := by simp only [← pow_add]
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  rw [mul_comm c.q (Nat.card c.Inner)]
  omega

lemma observe_price {c : Scale} (p : c.Plan) {d : Sensor c}
    (cheap : ∀ s : c.Tick → c.Setting,
      PaidV3 (c.socketView (partition c)) (fun x => d (fun t => (s t, x t)))
        ((c.fullPrice : ℝ) - c.speedSave))
    (u : c.Unlane) (a : Software c) :
    PaidV3 (railViewV3 c.k (Rail c)) (fun r => observe p d (plant u a r))
      ((c.fullPrice : ℝ) - c.tripSave) := by
  have h (i : Test p) : PaidV3 (railViewV3 c.k (Rail c))
      (fun r => piece p d (plant u a r) i) ((c.fullPrice : ℝ) - c.speedSave) := by
    unfold piece
    cases p.cmd i.1 with
    | none => exact PaidV3.zero
    | some m => exact paid_mul_left ((cheap m.setting).pull _ (reads u a m i.2)) _
  apply PaidV3.mono (PaidV3.mix _ h 0 1 zero_le_one rail_radius)
  rw [mul_one]
  have le : c.tripSave + 8 * c.k * Nat.clog 2 (Nat.card (Test p)) ≤ c.speedSave := by
    have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
    have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
    have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
    have hsp := samples p
    have h8k : 8 * c.k ≤ c.r := by
      have hk := c.k_upper
      rw [c.r_eq]
      exact (by omega : 8 * c.k ≤ c.R).trans Nat.lt_two_pow_self.le
    unfold Scale.tripSave Scale.speedSave
    rw [shield_eq, shield_eq] at *
    have h1 : c.E / c.r ^ 500 ≤ c.E / c.r ^ 100 / 2 := by
      rw [ScaleAux.E_pow2 c, c.r_eq, ← pow_mul, ← pow_mul, mul_comm c.R 500, mul_comm c.R 100,
        Nat.pow_div (by omega) (by decide), Nat.pow_div (by omega) (by decide)]
      have ha : c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 100 * c.R =
          (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 100 * c.R - 1) + 1 := by omega
      conv_rhs => rw [ha, pow_succ, Nat.mul_div_cancel _ (by decide)]
      exact ScaleAux.two_pow_le_two_pow_iff (by omega)
    have h2 : 8 * c.k * Nat.clog 2 (Nat.card (Test p)) ≤ c.E / c.r ^ 100 / 2 := by
      calc 8 * c.k * Nat.clog 2 (Nat.card (Test p))
          ≤ c.r * (c.E / c.r ^ 1000) := Nat.mul_le_mul h8k hsp
        _ = 2 ^ (c.R + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 1000 * c.R)) := by
            rw [ScaleAux.E_pow2 c, c.r_eq, ← pow_mul, mul_comm c.R 1000,
              Nat.pow_div (by omega) (by decide), ← pow_add]
        _ ≤ c.E / c.r ^ 100 / 2 := by
            rw [ScaleAux.E_pow2 c, c.r_eq, ← pow_mul, mul_comm c.R 100,
              Nat.pow_div (by omega) (by decide)]
            have ha : c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 100 * c.R =
                (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 100 * c.R - 1) + 1 := by omega
            conv_rhs => rw [ha, pow_succ, Nat.mul_div_cancel _ (by decide)]
            exact ScaleAux.two_pow_le_two_pow_iff (by omega)
    omega
  have le' := (Nat.cast_le (α := ℝ)).mpr le
  push_cast at le'
  linarith

lemma observe_bound {c : Scale} (p : c.Plan) {d : Sensor c}
    (bound : ∀ v, |d v| ≤ (2 : ℚ) ^ (c.E * c.s ^ shield 400)) (x : c.Exterior) :
    |observe p d x| ≤ (2 : ℚ) ^ (c.E * c.s ^ shield 500) := by
  unfold observe
  have hm : c.shellExp + c.E * c.s ^ shield 400 + Nat.clog 2 (Nat.card (Test p)) ≤
      c.E * c.s ^ shield 500 := by
    have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
    have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
    have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
    have hsp : Nat.clog 2 (Nat.card (Test p)) ≤ c.E :=
      (samples p).trans (Nat.div_le_self _ _)
    have hsh : c.shellExp ≤ c.E * c.s ^ 400 := by
      unfold Scale.shellExp
      rw [mul_comm (c.r ^ 3) c.E]
      apply Nat.mul_le_mul_left
      rw [c.r_eq, c.s_eq, ← pow_mul, ← pow_mul]
      exact ScaleAux.two_pow_le_two_pow_iff (by omega)
    rw [shield_eq, shield_eq]
    have hs1 : 1 ≤ c.s := ScaleAux.s_pos c
    have hs4 : 4 ≤ c.s := by
      rw [c.s_eq]; exact (by decide : 4 = 2 ^ 2).trans_le (ScaleAux.two_pow_le_two_pow_iff (by omega))
    have h1 : 1 ≤ c.s ^ 400 := Nat.one_le_pow _ _ hs1
    have h3 : 3 * c.s ^ 400 ≤ c.s ^ 500 := by
      calc 3 * c.s ^ 400 ≤ c.s * c.s ^ 400 := Nat.mul_le_mul_right _ (by omega)
        _ = c.s ^ 401 := (pow_succ' c.s 400).symm
        _ ≤ c.s ^ 500 := Nat.pow_le_pow_right hs1 (by decide)
    have hE400 : c.E ≤ c.E * c.s ^ 400 := Nat.le_mul_of_pos_right _ (by omega)
    calc c.shellExp + c.E * c.s ^ 400 + Nat.clog 2 (Nat.card (Test p))
        ≤ c.E * c.s ^ 400 + c.E * c.s ^ 400 + c.E * c.s ^ 400 := by omega
      _ = c.E * (3 * c.s ^ 400) := by ring
      _ ≤ c.E * c.s ^ 500 := Nat.mul_le_mul_left _ h3
  apply abs_sum_bits (m := c.shellExp + c.E * c.s ^ shield 400) _ hm
  intro i
  unfold piece
  cases p.cmd i.1 with
  | none => simp
  | some m =>
    rw [Option.elim_some, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℚ) < 2) m.exponent.val),
      pow_add]
    refine mul_le_mul ?_ (bound _) (by positivity) (by positivity)
    rw [← zpow_natCast]
    apply zpow_right_mono₀ (by norm_num)
    have := m.exponent.bound
    omega

lemma observe_two {c : Scale} (p : c.Plan) {w : c.Worker} {f : c.Fast} {d : Sensor c}
    (near : ∀ v, NearV3 (c.r ^ 5 * c.E) (∏ t, w (v t)) (f.eval v + d v)) (x : c.Exterior) :
    NearV3 (10 * c.r * c.E) (p.eval w x) (observe p f.eval x + observe p d x) := by
  let product (v : c.Tick → c.Input) := ∏ t, w (v t)
  have ev : p.eval w x = observe p product x := (observe_eq p product x).symm
  rw [ev]
  unfold observe
  rw [← Finset.sum_add_distrib]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hr100 : 100 ≤ c.r := by
    rw [c.r_eq]; exact (by decide : 100 ≤ 2 ^ 7).trans (ScaleAux.two_pow_le_two_pow_iff (by omega))
  have hE1 : 1 ≤ c.E := ScaleAux.E_pos c
  have hsum : 10 * c.r * c.E + Nat.clog 2 (Nat.card (Test p)) ≤ c.r ^ 2 * c.E := by
    have hsp : Nat.clog 2 (Nat.card (Test p)) ≤ c.E := (samples p).trans (Nat.div_le_self _ _)
    have h1 : 11 * c.r ≤ c.r ^ 2 := by nlinarith
    have h2 : 10 * c.r * c.E + c.E ≤ 11 * c.r * c.E := by nlinarith
    calc 10 * c.r * c.E + Nat.clog 2 (Nat.card (Test p))
        ≤ 11 * c.r * c.E := by omega
      _ ≤ c.r ^ 2 * c.E := Nat.mul_le_mul_right _ h1
  apply near_sum (n := c.r ^ 2 * c.E) _ hsum
  intro i
  unfold piece
  cases p.cmd i.1 with
  | none => simp only [Option.elim_none, add_zero]; exact near_refl _ _
  | some m =>
    simp only [Option.elim_some]
    rw [← mul_add]
    have hsh : c.r ^ 2 * c.E + m.exponent.val.natAbs ≤ c.r ^ 5 * c.E := by
      have hm := m.exponent.bound
      unfold Scale.shellExp at hm
      have h1 : c.r ^ 2 + c.r ^ 3 ≤ c.r ^ 5 := by
        have hr2 : c.r ^ 2 ≤ c.r ^ 3 := Nat.pow_le_pow_right (ScaleAux.r_pos c) (by decide)
        have hr3 : 2 * c.r ^ 3 ≤ c.r ^ 5 := by
          calc 2 * c.r ^ 3 ≤ c.r ^ 2 * c.r ^ 3 := Nat.mul_le_mul_right _ (by nlinarith)
            _ = c.r ^ 5 := by ring
        omega
      calc c.r ^ 2 * c.E + m.exponent.val.natAbs
          ≤ c.r ^ 2 * c.E + c.r ^ 3 * c.E := Nat.add_le_add_left hm _
        _ = (c.r ^ 2 + c.r ^ 3) * c.E := by ring
        _ ≤ c.r ^ 5 * c.E := Nat.mul_le_mul_right _ h1
    exact near_shift (near _) m.exponent.val hsh

theorem diagonal (c : Scale) (fb : c.Feedback) (speed : c.Speed) : c.Trip := by
  obtain ⟨w, tag, u, response⟩ := fb
  obtain ⟨f, d, near, bound, cheap⟩ := speed (partition c) w tag
  obtain ⟨g, hg⟩ := test_graph u f
  obtain ⟨p, hp⟩ := response g
  obtain ⟨a, ha⟩ := load_plan p
  refine ⟨length c, (length_bound c).1, (length_bound c).2, Rail c, inferInstance, rail_card c,
    fun r => observe p d (plant u a r), fun r => ?_,
    fun _ => observe_bound p bound _, observe_price p cheap u a⟩
  specialize hp (plant u a r)
  rw [hg, echo_plant, software_plant, ha, ← observe_eq] at hp
  rw [add_comm (returnRailV3 r)] at hp
  let v := observe p f.eval (plant u a r)
  have htr : c.r * c.E + 1 ≤ 10 * c.r * c.E := by
    have hr := ScaleAux.r_pos c; have hE := ScaleAux.E_pos c; nlinarith
  have h : NearV3 (c.r * c.E) (v + returnRailV3 r) (v + observe p d (plant u a r)) :=
    near_trans hp (observe_two p near _) htr
  simpa using near_add_left h (-v)

end Diag
end Conjectures.Bsd.FlatsIndstepDiagCloseV1

theorem Conjectures.Bsd.FlatsIndstepDiagCloseV1 :
    (Conjectures.Bsd.ShaFlatsIndstepV1.DiagonalAPIProp) := by
  exact ⟨fun _ _ =>
    Filter.Eventually.of_forall fun _ =>
    Filter.Eventually.of_forall fun _ =>
    Filter.Eventually.of_forall fun _ =>
    Filter.Eventually.of_forall fun _ c _ _ _ _ _ =>
      Conjectures.Bsd.FlatsIndstepDiagCloseV1.Diag.diagonal c⟩
