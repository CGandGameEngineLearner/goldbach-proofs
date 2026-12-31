import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.Divisors
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.KummerMap
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelJacobi
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimMove

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Universal Chow-Form & Moving-Family Engine (`DiskElimChowEngine`)

Provides the completely uniform, zero-case-split algebraic engine connecting Chow forms
(`T₂` degree 3, `T₃` degree 4) and tangent residual divisors (`tanRes` degree 2) to
self-cancelling moving families over `PowerSeries ℤ_[7]`:
1. Generic truncated power series `ModSerN N` over `ZMod (7^5)` (`N ≥ 5`) with `divXPow`,
   `invUnit`, and `DiskSpec` coordinate truncation uniqueness.
2. Free rank-`d` quotient algebra `R[w] / (P_w(w))` with companion-matrix determinant,
   adjugate, and `V_3` evaluation.
3. Exact 1-variable Chow differentiation (`chow_prod_diff_eq`) and universal `v_A(w)`
   extraction (`chow_div_le_divHom3`).
4. Shifted Hensel root lifting (`henselRootPSFrom`), shifted integral chain rule
   (`intPS_shifted_compPS_eq`), and shifted composed bidifferential convergent series
   (`pairThirdKindAll_shifted_compPS_series`).
5. Universal moving-cubic theorem (`chow_moving_v3`) and tangent-residual moving-line
   theorems (`tanLine_div_eq_two_pts`, `tanRes_line_trick_div`).
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology
open scoped Classical Matrix Polynomial

private lemma coeff_mul_range' {R : Type*} [CommRing R] (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ a ∈ Finset.range (n + 1), PowerSeries.coeff a f * PowerSeries.coeff (n - a) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

private lemma seven_pow_dvd_scaleDiv7Pow_of_two_mul {k N : ℕ} (hk : 1 ≤ k) (h2N : 2 * N ≤ k)
    (a : ℤ_[7]) : (7 : ℤ_[7]) ^ N ∣ scaleDiv7Pow k hk a := by
  have h1 : 1 + 6 * (k - N) ≤ 7 ^ (k - N) := seven_pow_gt_mul_six (k - N)
  have hle : k ≤ 2 * (k - N) := by omega
  have hmult_lt : multiplicity 7 k < k - N + 1 := by
    by_contra hge
    have hge' : k - N + 1 ≤ multiplicity 7 k := Nat.le_of_not_lt hge
    have hdvd : 7 ^ (k - N + 1) ∣ k := pow_dvd_of_le_multiplicity (by exact_mod_cast hge')
    have h7le : 7 ^ (k - N + 1) ≤ k := seven_pow_le_of_dvd hk hdvd
    have hpow : 7 ^ (k - N + 1) = 7 * 7 ^ (k - N) := by rw [pow_succ']
    omega
  rw [← norm_le_seven_neg_pow_iff_dvd, norm_scaleDiv7Pow k hk a]
  have hna : ‖a‖ ≤ 1 := PadicInt.norm_le_one a
  have hzp : (7 : ℝ) ^ (-((k : ℤ) - (multiplicity 7 k : ℤ))) ≤ (7 : ℝ) ^ (-(N : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 7) (by omega)
  exact (mul_le_of_le_one_left (by positivity) hna).trans hzp

private lemma derivative_finset_prod {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → Polynomial R) :
    Polynomial.derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, Polynomial.derivative (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]; ring

/-! ## Section 1: Generic Truncated Power Series `ModSerN N` over `ZMod (7^5)` -/

/-- Truncated formal power series modulo `T^N` over `ZMod (7^5)`. -/
structure ModSerN (N : ℕ) where
  coeff : Fin N → ZMod (7 ^ 5)
  deriving DecidableEq

theorem ModSerN.ext {N : ℕ} {x y : ModSerN N} (h : x.coeff = y.coeff) : x = y := by
  cases x; cases y; cases h; rfl

namespace ModSerN

/-- Zero truncated series. -/
def zero (N : ℕ) : ModSerN N := ⟨fun _ => 0⟩

/-- Constant truncated series `c`. -/
def ofConst (N : ℕ) (c : ZMod (7 ^ 5)) : ModSerN N :=
  ⟨fun i => if i.1 = 0 then c else 0⟩

/-- Unit truncated series `1`. -/
def one (N : ℕ) : ModSerN N := ofConst N 1

/-- Linear truncated series `a + T`. -/
def lin (N : ℕ) (a : ZMod (7 ^ 5)) : ModSerN N :=
  ⟨fun i => if i.1 = 0 then a else if i.1 = 1 then 1 else 0⟩

/-- Addition of truncated series. -/
def sum {N : ℕ} (a b : ModSerN N) : ModSerN N :=
  ⟨fun i => a.coeff i + b.coeff i⟩

/-- Negation of truncated series. -/
def neg {N : ℕ} (a : ModSerN N) : ModSerN N :=
  ⟨fun i => -a.coeff i⟩

/-- Cauchy product modulo `T^N`. -/
def prod {N : ℕ} (a b : ModSerN N) : ModSerN N :=
  ⟨fun i => ∑ j : Fin (i.1 + 1), a.coeff ⟨j.1, by omega⟩ * b.coeff ⟨i.1 - j.1, by omega⟩⟩

instance (N : ℕ) : Zero (ModSerN N) := ⟨zero N⟩
instance (N : ℕ) : One (ModSerN N) := ⟨one N⟩
instance (N : ℕ) : Add (ModSerN N) := ⟨sum⟩
instance (N : ℕ) : Neg (ModSerN N) := ⟨neg⟩
instance (N : ℕ) : Sub (ModSerN N) := ⟨fun a b => sum a (neg b)⟩
instance (N : ℕ) : Mul (ModSerN N) := ⟨prod⟩

@[simp] lemma zero_coeff {N : ℕ} (i : Fin N) : (0 : ModSerN N).coeff i = 0 := rfl
@[simp] lemma one_coeff {N : ℕ} (i : Fin N) :
    (1 : ModSerN N).coeff i = if i.1 = 0 then 1 else 0 := rfl
@[simp] lemma ofConst_coeff {N : ℕ} (c : ZMod (7 ^ 5)) (i : Fin N) :
    (ofConst N c).coeff i = if i.1 = 0 then c else 0 := rfl
@[simp] lemma lin_coeff {N : ℕ} (a : ZMod (7 ^ 5)) (i : Fin N) :
    (lin N a).coeff i = if i.1 = 0 then a else if i.1 = 1 then 1 else 0 := rfl
@[simp] lemma add_coeff {N : ℕ} (a b : ModSerN N) (i : Fin N) :
    (a + b).coeff i = a.coeff i + b.coeff i := rfl
@[simp] lemma neg_coeff {N : ℕ} (a : ModSerN N) (i : Fin N) :
    (-a).coeff i = -a.coeff i := rfl
@[simp] lemma sub_coeff {N : ℕ} (a b : ModSerN N) (i : Fin N) :
    (a - b).coeff i = a.coeff i - b.coeff i := (sub_eq_add_neg _ _).symm
@[simp] lemma mul_coeff {N : ℕ} (a b : ModSerN N) (i : Fin N) :
    (a * b).coeff i =
      ∑ j : Fin (i.1 + 1), a.coeff ⟨j.1, by omega⟩ * b.coeff ⟨i.1 - j.1, by omega⟩ := rfl

private lemma mul_coeff_range {N : ℕ} (a b : ModSerN N) (i : Fin N) :
    (a * b).coeff i =
      ∑ j ∈ Finset.range (i.1 + 1),
        (if hj : j < N then a.coeff ⟨j, hj⟩ else 0) *
        (if hk : i.1 - j < N then b.coeff ⟨i.1 - j, hk⟩ else 0) := by
  rw [mul_coeff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.1 < N := by omega
  have hk : i.1 - j.1 < N := by omega
  simp [hj, hk]

private def toPS {N : ℕ} (a : ModSerN N) : PowerSeries (ZMod (7 ^ 5)) :=
  PowerSeries.mk fun k => if hk : k < N then a.coeff ⟨k, hk⟩ else 0

private lemma coeff_toPS {N : ℕ} (a : ModSerN N) (i : Fin N) :
    PowerSeries.coeff i.1 (toPS a) = a.coeff i := by
  simp [toPS, i.2]

private lemma coeff_mul_toPS {N : ℕ} (a b : ModSerN N) (i : Fin N) :
    PowerSeries.coeff i.1 (toPS a * toPS b) = (a * b).coeff i := by
  rw [coeff_mul_range', mul_coeff_range]
  refine Finset.sum_congr rfl fun j _ => by simp [toPS]

private lemma coeff_mul_toPS_eq {N : ℕ} (f g : PowerSeries (ZMod (7 ^ 5)))
    (a b : ModSerN N)
    (hf : ∀ i : Fin N, PowerSeries.coeff i.1 f = a.coeff i)
    (hg : ∀ i : Fin N, PowerSeries.coeff i.1 g = b.coeff i) (i : Fin N) :
    PowerSeries.coeff i.1 (f * g) = (a * b).coeff i := by
  rw [coeff_mul_range', mul_coeff_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : j < i.1 + 1 := Finset.mem_range.mp hj
  have hjN : j < N := by omega
  have hkN : i.1 - j < N := by omega
  simp only [hjN, hkN, ↓reduceDIte, ← hf ⟨j, hjN⟩, ← hg ⟨i.1 - j, hkN⟩]

instance (N : ℕ) : CommRing (ModSerN N) := {
  zero_add := fun a => by apply ModSerN.ext; funext i; simp, add_assoc := fun a b c => by apply ModSerN.ext; funext i; simp [add_assoc], add_zero := fun a => by apply ModSerN.ext; funext i; simp,
  nsmul := nsmulRec,
  zsmul := zsmulRec,
  neg_add_cancel := fun a => by apply ModSerN.ext; funext i; simp, add_comm := fun a b => by apply ModSerN.ext; funext i; simp [add_comm],
  mul_assoc := fun a b c => by
    apply ModSerN.ext; funext i
    rw [← coeff_mul_toPS_eq (toPS a * toPS b) (toPS c) (a * b) c (coeff_mul_toPS a b) (coeff_toPS c),
      mul_assoc,
      coeff_mul_toPS_eq (toPS a) (toPS b * toPS c) a (b * c) (coeff_toPS a) (coeff_mul_toPS b c)],
  one_mul := fun a => by
    apply ModSerN.ext; funext i
    have h1 : ∀ j : Fin N, PowerSeries.coeff j.1 (1 : PowerSeries (ZMod (7 ^ 5))) = (1 : ModSerN N).coeff j :=
      fun j => by simp [PowerSeries.coeff_one]
    rw [← coeff_mul_toPS_eq 1 (toPS a) 1 a h1 (coeff_toPS a), one_mul, coeff_toPS],
  mul_one := fun a => by
    apply ModSerN.ext; funext i
    have h1 : ∀ j : Fin N, PowerSeries.coeff j.1 (1 : PowerSeries (ZMod (7 ^ 5))) = (1 : ModSerN N).coeff j :=
      fun j => by simp [PowerSeries.coeff_one]
    rw [← coeff_mul_toPS_eq (toPS a) 1 a 1 (coeff_toPS a) h1, mul_one, coeff_toPS],
  left_distrib := fun a b c => by
    apply ModSerN.ext; funext i
    have hab : ∀ j : Fin N, PowerSeries.coeff j.1 (toPS b + toPS c) = (b + c).coeff j :=
      fun j => by rw [map_add, coeff_toPS, coeff_toPS, add_coeff]
    rw [← coeff_mul_toPS_eq (toPS a) (toPS b + toPS c) a (b + c) (coeff_toPS a) hab,
      mul_add, map_add, coeff_mul_toPS, coeff_mul_toPS, add_coeff],
  right_distrib := fun a b c => by
    apply ModSerN.ext; funext i
    have hab : ∀ j : Fin N, PowerSeries.coeff j.1 (toPS a + toPS b) = (a + b).coeff j :=
      fun j => by rw [map_add, coeff_toPS, coeff_toPS, add_coeff]
    rw [← coeff_mul_toPS_eq (toPS a + toPS b) (toPS c) (a + b) c hab (coeff_toPS c), add_mul, map_add, coeff_mul_toPS, coeff_mul_toPS, add_coeff],
  zero_mul := fun a => by apply ModSerN.ext; funext i; simp,
  mul_zero := fun a => by apply ModSerN.ext; funext i; simp,
  mul_comm := fun a b => by
    apply ModSerN.ext; funext i
    rw [← coeff_mul_toPS a b, mul_comm, coeff_mul_toPS b a] }

/-- Truncate `ModSerN N` down to `ModSer5` (for `5 ≤ N`). -/
def toModSer5 {N : ℕ} (hN : 5 ≤ N) (a : ModSerN N) : ModSer5 :=
  ⟨a.coeff ⟨0, by omega⟩, a.coeff ⟨1, by omega⟩, a.coeff ⟨2, by omega⟩,
   a.coeff ⟨3, by omega⟩, a.coeff ⟨4, by omega⟩⟩

/-- Shift-division by `T^r` from `ModSerN (N + r)` to `ModSerN N`. -/
def divXPow {N : ℕ} (r : ℕ) (a : ModSerN (N + r)) : ModSerN N :=
  ⟨fun i => a.coeff ⟨i.1 + r, by omega⟩⟩

/-- Recursive triangular inverse in `ModSerN N` (valid whenever `mod5To7 (u.coeff 0) ≠ 0`). -/
def invCoeff {N : ℕ} (hN : 0 < N) (u : ModSerN N) : ℕ → ZMod (7 ^ 5) :=
  let i0 := (u.coeff ⟨0, hN⟩)⁻¹
  WellFounded.fix Nat.lt_wfRel.wf fun k ih =>
    match k with
    | 0 => i0
    | m + 1 =>
      -i0 * ∑ j : Fin (m + 1),
        (if h : j.1 + 1 < N then u.coeff ⟨j.1 + 1, h⟩ else 0) *
          ih (m - j.1) (Nat.lt_succ_of_le (Nat.sub_le m j.1))

lemma invCoeff_zero {N : ℕ} (hN : 0 < N) (u : ModSerN N) :
    invCoeff hN u 0 = (u.coeff ⟨0, hN⟩)⁻¹ := by
  unfold invCoeff; rw [WellFounded.fix_eq]

lemma invCoeff_succ {N : ℕ} (hN : 0 < N) (u : ModSerN N) (m : ℕ) :
    invCoeff hN u (m + 1) =
      -(u.coeff ⟨0, hN⟩)⁻¹ * ∑ j : Fin (m + 1),
        (if h : j.1 + 1 < N then u.coeff ⟨j.1 + 1, h⟩ else 0) * invCoeff hN u (m - j.1) := by
  conv_lhs => unfold invCoeff; rw [WellFounded.fix_eq]
  rfl

/-- Inverse in `ModSerN N` of any series with unit constant term. -/
def invUnit {N : ℕ} (hN : 0 < N) (u : ModSerN N) : ModSerN N :=
  ⟨fun i => invCoeff hN u i.1⟩

private lemma zmod5_mul_inv_unit {a : ZMod (7 ^ 5)} (ha : mod5To7 a ≠ 0) : a * a⁻¹ = 1 := by
  have hnot7 : ¬ (7 ∣ a.val) := by
    intro hdvd; apply ha
    have ha_eq : a = (a.val : ZMod (7 ^ 5)) := (ZMod.natCast_zmod_val a).symm
    rw [ha_eq, map_natCast, ZMod.natCast_eq_zero_iff]; exact hdvd
  have hcop : Nat.Coprime a.val (7 ^ 5) :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr hnot7).symm.pow_right 5
  have hu : IsUnit a := by
    have := (ZMod.isUnit_iff_coprime a.val (7 ^ 5)).mpr hcop
    rwa [ZMod.natCast_zmod_val] at this
  exact ZMod.mul_inv_of_unit a hu

theorem mul_invUnit {N : ℕ} (hN : 0 < N) (u : ModSerN N)
    (hu : mod5To7 (u.coeff ⟨0, hN⟩) ≠ 0) :
    u * invUnit hN u = 1 := by
  have h0 : u.coeff ⟨0, hN⟩ * (u.coeff ⟨0, hN⟩)⁻¹ = 1 := zmod5_mul_inv_unit hu
  apply ModSerN.ext; funext i
  rcases i with ⟨i, hiN⟩
  cases i with
  | zero =>
    rw [mul_coeff, one_coeff]
    change ∑ j : Fin 1, u.coeff ⟨j.1, by omega⟩ * (invUnit hN u).coeff ⟨0 - j.1, by omega⟩ = 1
    rw [Fin.sum_univ_one]
    simpa [invUnit, invCoeff_zero] using h0
  | succ m =>
    rw [mul_coeff, one_coeff]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [Fin.sum_univ_succ]
    have htail : ∑ j : Fin (m + 1),
        u.coeff ⟨j.succ.1, by omega⟩ * (invUnit hN u).coeff ⟨m + 1 - j.succ.1, by omega⟩ =
        ∑ j : Fin (m + 1),
          (if h : j.1 + 1 < N then u.coeff ⟨j.1 + 1, h⟩ else 0) * invCoeff hN u (m - j.1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjN : j.1 + 1 < N := by omega
      simp only [Fin.val_succ, hjN, ↓reduceDIte, invUnit, show m + 1 - (j.1 + 1) = m - j.1 by omega]
    rw [htail]
    change u.coeff ⟨0, hN⟩ * invCoeff hN u (m + 1) + _ = 0
    rw [invCoeff_succ]
    set S := ∑ j : Fin (m + 1),
      (if h : j.1 + 1 < N then u.coeff ⟨j.1 + 1, h⟩ else 0) * invCoeff hN u (m - j.1)
    linear_combination -S * h0

theorem eq_of_mul_eq_one {N : ℕ} {a b c : ModSerN N} (hab : a * b = 1) (hcb : c * b = 1) :
    a = c := by
  calc a = a * 1 := (mul_one a).symm
    _ = a * (c * b) := by rw [hcb]
    _ = (a * b) * c := by ring
    _ = c := by rw [hab, one_mul]

end ModSerN

/-- Truncation ring homomorphism `PowerSeries ℤ_[7] →+* ModSerN N`. -/
noncomputable def toModSerN (N : ℕ) : PowerSeries ℤ_[7] →+* ModSerN N where
  toFun f := ⟨fun i => PadicInt.toZModPow 5 (PowerSeries.coeff i.1 f)⟩
  map_one' := by
    apply ModSerN.ext; funext i; simp only [ModSerN.one_coeff]
    by_cases hi : i.1 = 0 <;> simp [hi, PowerSeries.coeff_one]
  map_mul' f g := by
    apply ModSerN.ext; funext i
    change PadicInt.toZModPow 5 (PowerSeries.coeff i.1 (f * g)) =
      ∑ j : Fin (i.1 + 1), PadicInt.toZModPow 5 (PowerSeries.coeff j.1 f) *
        PadicInt.toZModPow 5 (PowerSeries.coeff (i.1 - j.1) g)
    rw [coeff_mul_range', map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => by rw [map_mul]
  map_zero' := by apply ModSerN.ext; funext i; simp
  map_add' f g := by apply ModSerN.ext; funext i; simp

theorem toModSerN_C (N : ℕ) (c : ℤ_[7]) :
    toModSerN N (PowerSeries.C c) = ModSerN.ofConst N (PadicInt.toZModPow 5 c) := by
  apply ModSerN.ext; funext i
  change PadicInt.toZModPow 5 (PowerSeries.coeff i.1 (PowerSeries.C c)) = _
  by_cases hi : i.1 = 0 <;> simp [hi, PowerSeries.coeff_C]

theorem toModSerN_C_add_X (N : ℕ) (c : ℤ_[7]) :
    toModSerN N (PowerSeries.C c + PowerSeries.X) = ModSerN.lin N (PadicInt.toZModPow 5 c) := by
  apply ModSerN.ext; funext i
  change PadicInt.toZModPow 5 (PowerSeries.coeff i.1 (PowerSeries.C c + PowerSeries.X)) = _
  rw [map_add, map_add, ModSerN.lin_coeff]
  by_cases hi0 : i.1 = 0
  · simp [hi0, PowerSeries.coeff_C, PowerSeries.coeff_X]
  · by_cases hi1 : i.1 = 1
    · simp [hi1, PowerSeries.coeff_X]
    · simp [hi0, hi1, PowerSeries.coeff_C, PowerSeries.coeff_X]

theorem toModSer5_eq_toModSerN {N : ℕ} (hN : 5 ≤ N) (f : PowerSeries ℤ_[7]) :
    toModSer5 f = ModSerN.toModSer5 hN (toModSerN N f) := rfl

theorem toModSerN_divXPowPS {N : ℕ} (r : ℕ) (f : PowerSeries ℤ_[7])
    (hf : ∀ j < r, PowerSeries.coeff j f = 0) :
    toModSerN N (divXPowPS r f hf) = ModSerN.divXPow r (toModSerN (N + r) f) := by
  apply ModSerN.ext; funext i
  change PadicInt.toZModPow 5 (PowerSeries.coeff i.1 (divXPowPS r f hf)) =
    PadicInt.toZModPow 5 (PowerSeries.coeff (i.1 + r) f)
  rw [coeff_divXPowPS]

theorem toModSerN_invUnitPS {N : ℕ} (hN : 0 < N) (u : PowerSeries ℤ_[7])
    (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0) :
    toModSerN N (invUnitPS u hu) = ModSerN.invUnit hN (toModSerN N u) := by
  have h1 : toModSerN N (invUnitPS u hu) * toModSerN N u = 1 := by
    rw [← map_mul, invUnitPS_mul, map_one]
  have hu5 : mod5To7 ((toModSerN N u).coeff ⟨0, hN⟩) ≠ 0 := by
    change mod5To7 (PadicInt.toZModPow 5 (PowerSeries.coeff 0 u)) ≠ 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    have hcomp : mod5To7 (PadicInt.toZModPow 5 (PowerSeries.constantCoeff u)) =
        PadicInt.toZMod (PowerSeries.constantCoeff u) :=
      toZMod_comp_toZModPow 5 (by omega) _
    rwa [hcomp]
  have h2 : ModSerN.invUnit hN (toModSerN N u) * toModSerN N u = 1 := by
    rw [mul_comm]; exact ModSerN.mul_invUnit hN (toModSerN N u) hu5
  exact ModSerN.eq_of_mul_eq_one h1 h2

/-- Uniqueness of truncated `ModSerN N` solutions to `Q_f = 0` on any `DiskSpec`. -/
theorem toModSerN_implicitPS_eq {N : ℕ} (hN : 0 < N) (S : DiskSpec) (wN : ModSerN N)
    (hc0 : wN.coeff ⟨0, hN⟩ = PadicInt.toZModPow 5 S.w0)
    (hQN :
      match S.chart with
      | .chartXParamY => qfPoly 1 (ModSerN.lin N (PadicInt.toZModPow 5 S.y0)) wN = 0
      | .chartXParamZ => qfPoly 1 wN (ModSerN.lin N (PadicInt.toZModPow 5 S.z0)) = 0
      | .chartYParamZ => qfPoly wN 1 (ModSerN.lin N (PadicInt.toZModPow 5 S.z0)) = 0) :
    toModSerN N S.implicitPS = wN := by
  set a := toModSerN N S.implicitPS
  have hQa :
      match S.chart with
      | .chartXParamY => qfPoly 1 (ModSerN.lin N (PadicInt.toZModPow 5 S.y0)) a = 0
      | .chartXParamZ => qfPoly 1 a (ModSerN.lin N (PadicInt.toZModPow 5 S.z0)) = 0
      | .chartYParamZ => qfPoly a 1 (ModSerN.lin N (PadicInt.toZModPow 5 S.z0)) = 0 := by
    have h0 := congrArg (toModSerN N) S.qfPoly_PS
    rw [Stage2.map_qfPoly, map_zero] at h0
    cases hc : S.chart <;>
      simpa only [DiskSpec.xPS, DiskSpec.yPS, DiskSpec.zPS, DiskSpec.coordsFromW, hc, map_one,
        toModSerN_C_add_X, a] using h0
  let lift (u : ModSerN N) : PowerSeries (ZMod (7 ^ 5)) :=
    PowerSeries.mk fun k => if hk : k < N then u.coeff ⟨k, hk⟩ else 0
  have hlift_coeff : ∀ (u : ModSerN N) (i : Fin N), PowerSeries.coeff i.1 (lift u) = u.coeff i :=
    fun u i => by simp [lift, i.2]
  have hqf_lift : ∀ (u1 u2 u3 : ModSerN N) (i : Fin N),
      PowerSeries.coeff i.1 (qfPoly (lift u1) (lift u2) (lift u3)) = (qfPoly u1 u2 u3).coeff i := by
    intro u1 u2 u3 i
    let proj : PowerSeries (ZMod (7 ^ 5)) →+* ModSerN N :=
      { toFun := fun f => ⟨fun j => PowerSeries.coeff j.1 f⟩
        map_one' := by apply ModSerN.ext; funext j; by_cases h0 : j.1 = 0 <;> simp [h0, PowerSeries.coeff_one]
        map_mul' := fun f g => by
          apply ModSerN.ext; funext j
          change PowerSeries.coeff j.1 (f * g) =
            ∑ k : Fin (j.1 + 1), PowerSeries.coeff k.1 f * PowerSeries.coeff (j.1 - k.1) g
          rw [coeff_mul_range', ← Fin.sum_univ_eq_sum_range]
        map_zero' := by apply ModSerN.ext; funext j; simp
        map_add' := fun f g => by apply ModSerN.ext; funext j; simp }
    have hpl : ∀ u : ModSerN N, proj (lift u) = u := fun u => by apply ModSerN.ext; funext j; exact hlift_coeff u j
    have h := congrArg (fun x => x.coeff i) (Stage2.map_qfPoly proj (lift u1) (lift u2) (lift u3))
    rw [hpl, hpl, hpl] at h
    exact h
  have hunit : IsUnit (PadicInt.toZModPow 5 (S.dQImp S.x0 S.y0 S.z0)) := by
    refine ⟨⟨PadicInt.toZModPow 5 (S.dQImp S.x0 S.y0 S.z0), PadicInt.toZModPow 5 S.invDQ0, ?_, ?_⟩, rfl⟩
    · rw [← map_mul, S.dQImp_mul_invDQ0, map_one]
    · rw [← map_mul, S.invDQ0_mul_dQImp, map_one]
  have ha0 : a.coeff ⟨0, hN⟩ = wN.coeff ⟨0, hN⟩ := by
    rw [hc0]; change PadicInt.toZModPow 5 (PowerSeries.coeff 0 S.implicitPS) = _
    simp [DiskSpec.implicitPS, DiskSpec.implicitCoeff_zero]
  have hall : ∀ k : ℕ, (hk : k < N) → a.coeff ⟨k, hk⟩ = wN.coeff ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      cases k with
      | zero => exact ha0
      | succ m =>
        have hagree : ∀ j < m + 1, PowerSeries.coeff j (lift a) = PowerSeries.coeff j (lift wN) :=
          fun j hj => by
            have hjN : j < N := by omega
            rw [hlift_coeff a ⟨j, hjN⟩, hlift_coeff wN ⟨j, hjN⟩]
            exact ih j hj hjN
        have hhc := S.hChart
        cases hc : S.chart
        · simp only [hc] at hhc hQa hQN
          have hlin := coeff_qfPoly_sub_Z (X := lift (1 : ModSerN N))
            (Y := lift (ModSerN.lin N (PadicInt.toZModPow 5 S.y0)))
            (Z1 := lift a) (Z2 := lift wN) (Nat.succ_pos m) hagree
          rw [hqf_lift _ _ _ ⟨m + 1, hk⟩, hqf_lift _ _ _ ⟨m + 1, hk⟩, hQa, hQN,
            ModSerN.zero_coeff, sub_self] at hlin
          have hcx : PowerSeries.coeff 0 (lift (1 : ModSerN N)) = PadicInt.toZModPow 5 S.x0 := by
            rw [hlift_coeff _ ⟨0, hN⟩]; simp [hhc]
          have hcy : PowerSeries.coeff 0 (lift (ModSerN.lin N (PadicInt.toZModPow 5 S.y0))) =
              PadicInt.toZModPow 5 S.y0 := by rw [hlift_coeff _ ⟨0, hN⟩]; simp
          have hcz : PowerSeries.coeff 0 (lift a) = PadicInt.toZModPow 5 S.z0 := by
            rw [hlift_coeff a ⟨0, hN⟩, ha0, hc0]; simp only [DiskSpec.w0, hc]
          rw [hcx, hcy, hcz, hlift_coeff a ⟨m + 1, hk⟩, hlift_coeff wN ⟨m + 1, hk⟩] at hlin
          have hdz : qfDz (PadicInt.toZModPow 5 S.x0) (PadicInt.toZModPow 5 S.y0) (PadicInt.toZModPow 5 S.z0) =
              PadicInt.toZModPow 5 (S.dQImp S.x0 S.y0 S.z0) := by
            simp only [DiskSpec.dQImp, hc, qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat]
          rw [hdz] at hlin
          exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hlin.symm)
        · simp only [hc] at hhc hQa hQN
          have hlin := coeff_qfPoly_sub_Y (X := lift (1 : ModSerN N))
            (Y1 := lift a) (Y2 := lift wN)
            (Z := lift (ModSerN.lin N (PadicInt.toZModPow 5 S.z0))) (Nat.succ_pos m) hagree
          rw [hqf_lift _ _ _ ⟨m + 1, hk⟩, hqf_lift _ _ _ ⟨m + 1, hk⟩, hQa, hQN,
            ModSerN.zero_coeff, sub_self] at hlin
          have hcx : PowerSeries.coeff 0 (lift (1 : ModSerN N)) = PadicInt.toZModPow 5 S.x0 := by
            rw [hlift_coeff _ ⟨0, hN⟩]; simp [hhc]
          have hcy : PowerSeries.coeff 0 (lift a) = PadicInt.toZModPow 5 S.y0 := by
            rw [hlift_coeff a ⟨0, hN⟩, ha0, hc0]; simp only [DiskSpec.w0, hc]
          have hcz : PowerSeries.coeff 0 (lift (ModSerN.lin N (PadicInt.toZModPow 5 S.z0))) =
              PadicInt.toZModPow 5 S.z0 := by rw [hlift_coeff _ ⟨0, hN⟩]; simp
          rw [hcx, hcy, hcz, hlift_coeff a ⟨m + 1, hk⟩, hlift_coeff wN ⟨m + 1, hk⟩] at hlin
          have hdy : qfDy (PadicInt.toZModPow 5 S.x0) (PadicInt.toZModPow 5 S.y0) (PadicInt.toZModPow 5 S.z0) =
              PadicInt.toZModPow 5 (S.dQImp S.x0 S.y0 S.z0) := by
            simp only [DiskSpec.dQImp, hc, qfDy, map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg]
          rw [hdy] at hlin
          exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hlin.symm)
        · simp only [hc] at hhc hQa hQN
          have hlin := coeff_qfPoly_sub_X (X1 := lift a) (X2 := lift wN)
            (Y := lift (1 : ModSerN N))
            (Z := lift (ModSerN.lin N (PadicInt.toZModPow 5 S.z0))) (Nat.succ_pos m) hagree
          rw [hqf_lift _ _ _ ⟨m + 1, hk⟩, hqf_lift _ _ _ ⟨m + 1, hk⟩, hQa, hQN,
            ModSerN.zero_coeff, sub_self] at hlin
          have hcx : PowerSeries.coeff 0 (lift a) = PadicInt.toZModPow 5 S.x0 := by
            rw [hlift_coeff a ⟨0, hN⟩, ha0, hc0]; simp only [DiskSpec.w0, hc]
          have hcy : PowerSeries.coeff 0 (lift (1 : ModSerN N)) = PadicInt.toZModPow 5 S.y0 := by
            rw [hlift_coeff _ ⟨0, hN⟩]; simp [hhc]
          have hcz : PowerSeries.coeff 0 (lift (ModSerN.lin N (PadicInt.toZModPow 5 S.z0))) =
              PadicInt.toZModPow 5 S.z0 := by rw [hlift_coeff _ ⟨0, hN⟩]; simp
          rw [hcx, hcy, hcz, hlift_coeff a ⟨m + 1, hk⟩, hlift_coeff wN ⟨m + 1, hk⟩] at hlin
          have hdx : qfDx (PadicInt.toZModPow 5 S.x0) (PadicInt.toZModPow 5 S.y0) (PadicInt.toZModPow 5 S.z0) =
              PadicInt.toZModPow 5 (S.dQImp S.x0 S.y0 S.z0) := by
            simp only [DiskSpec.dQImp, hc, qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat]
          rw [hdx] at hlin
          exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hlin.symm)
  apply ModSerN.ext; funext i; exact hall i.1 i.2

/-! ## Section 2: Free Rank-`d` Quotient Algebra `R[w] / (P_w(w))` -/

/-- Monic polynomial `w^d + ∑_{i : Fin d} p i * w^i` evaluated at `w`. -/
def evalMonic {d : ℕ} {R : Type*} [CommRing R] (p : Fin d → R) (w : R) : R :=
  w ^ d + ∑ i : Fin d, p i * w ^ i.1

/-- Evaluate a reduced polynomial `f : Fin d → R` (representing `∑ f_i w^i`) at `w`. -/
def evalQuot {d : ℕ} {R : Type*} [CommRing R] (f : Fin d → R) (w : R) : R :=
  ∑ i : Fin d, f i * w ^ i.1

/-- Constant `c` in `R[w] / (P_w(w))`. -/
def quotConst {d : ℕ} {R : Type*} [CommRing R] (c : R) : Fin d → R :=
  fun i => if i.1 = 0 then c else 0

/-- Element `1` in `R[w] / (P_w(w))`. -/
def quotOne {d : ℕ} {R : Type*} [CommRing R] : Fin d → R := quotConst 1

/-- Multiply `f : Fin d → R` by `w` modulo `w^d + ∑ p_i w^i`. -/
def quotMulW {d : ℕ} {R : Type*} [CommRing R] (p : Fin d → R) (f : Fin d → R) : Fin d → R :=
  fun i =>
    if hd : 0 < d then
      (if h0 : i.1 = 0 then 0 else f ⟨i.1 - 1, by omega⟩) - f ⟨d - 1, by omega⟩ * p i
    else 0

/-- Iterate multiplication by `w`, `k` times. -/
def quotMulWPow {d : ℕ} {R : Type*} [CommRing R] (p : Fin d → R) : ℕ → (Fin d → R) → (Fin d → R)
  | 0, f => f
  | k + 1, f => quotMulW p (quotMulWPow p k f)

/-- Product `f * g` in `R[w] / (P_w(w))`. -/
def quotMul {d : ℕ} {R : Type*} [CommRing R] (p : Fin d → R) (f g : Fin d → R) : Fin d → R :=
  fun i => ∑ k : Fin d, f k * quotMulWPow p k.1 g i

/-- Formal derivative `P_w'(w) = d * w^{d-1} + ∑_{i ≥ 1} i * p_i * w^{i-1}` in `Fin d → R`. -/
def quotDeriv {d : ℕ} {R : Type*} [CommRing R] (p : Fin d → R) : Fin d → R :=
  fun i =>
    if h : i.1 + 1 < d then ((i.1 + 1 : ℕ) : R) * p ⟨i.1 + 1, h⟩
    else (d : R)

/-- Multiplication matrix `M_f` of `f` acting on `Fin d → R` modulo `P_w`. -/
def quotMulMat {d : ℕ} {R : Type*} [CommRing R] (p : Fin d → R) (f : Fin d → R) :
    Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => quotMul p f (fun k => if k = j then 1 else 0) i

/-- Adjugate action `adj(M_f) *ᵥ g` modulo `P_w`. -/
def quotAdj {d : ℕ} {R : Type*} [CommRing R] (p : Fin d → R) (f g : Fin d → R) : Fin d → R :=
  (quotMulMat p f).adjugate *ᵥ g

/-- Element `w` in `R[w] / (P_w(w))`. -/
def quotW {d : ℕ} {R : Type*} [CommRing R] : Fin d → R :=
  fun i => if i.1 = 1 then 1 else 0

/-- Power `f^k` in `R[w] / (P_w(w))`. -/
def quotPow {d : ℕ} {R : Type*} [CommRing R] (p : Fin d → R) (f : Fin d → R) : ℕ → (Fin d → R)
  | 0 => quotOne
  | k + 1 => quotMul p f (quotPow p f k)

/-- Evaluate `e : Stage2.V 3 R` on a triple `(xQ, yQ, zQ)` in `R[w] / (P_w(w))`. -/
def evalV3_quot {d : ℕ} {R : Type*} [CommRing R] (p : Fin d → R)
    (e : Stage2.V 3 R) (xQ yQ zQ : Fin d → R) : Fin d → R :=
  fun i => ∑ m : Stage2.ReducedMon 3,
    e m * quotMul p (quotMul p (quotPow p xQ m.1.1) (quotPow p yQ m.1.2.1))
            (quotPow p zQ m.1.2.2) i

lemma map_quotConst {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) :
    (fun i : Fin d => φ (quotConst c i)) = quotConst (φ c) := by
  ext i; by_cases h : i.1 = 0 <;> simp [quotConst, h]

lemma map_quotOne {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (fun i : Fin d => φ (quotOne i)) = quotOne := by
  simpa [quotOne] using map_quotConst (d := d) φ 1

lemma map_quotW {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (fun i : Fin d => φ (quotW i)) = quotW := by
  ext i; by_cases h : i.1 = 1 <;> simp [quotW, h]

lemma map_quotMulW {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p f : Fin d → R) :
    (fun i => φ (quotMulW p f i)) = quotMulW (φ ∘ p) (φ ∘ f) := by
  ext i; unfold quotMulW
  split_ifs with hd h0 <;> simp [Function.comp]

lemma map_quotMulWPow {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : Fin d → R) (k : ℕ) (f : Fin d → R) :
    (fun i => φ (quotMulWPow p k f i)) = quotMulWPow (φ ∘ p) k (φ ∘ f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (fun i => φ (quotMulW p (quotMulWPow p k f) i)) = quotMulW (φ ∘ p) (quotMulWPow (φ ∘ p) k (φ ∘ f))
    rw [map_quotMulW]; congr 1

lemma map_quotMul {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p f g : Fin d → R) :
    (fun i => φ (quotMul p f g i)) = quotMul (φ ∘ p) (φ ∘ f) (φ ∘ g) := by
  ext i; simp only [quotMul, map_sum, map_mul, Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := congrFun (map_quotMulWPow φ p k.1 g) i
  exact congrArg (φ (f k) * ·) h

lemma map_quotDeriv {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : Fin d → R) :
    (fun i => φ (quotDeriv p i)) = quotDeriv (φ ∘ p) := by
  ext i; unfold quotDeriv; split_ifs <;> simp

lemma map_quotMulMat {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p f : Fin d → R) :
    (quotMulMat p f).map φ = quotMulMat (φ ∘ p) (φ ∘ f) := by
  ext i j
  simp only [Matrix.map_apply, quotMulMat, Matrix.of_apply]
  have h := congrFun (map_quotMul φ p f (fun k => if k = j then 1 else 0)) i
  rw [h]; congr 1; ext k; by_cases hk : k = j <;> simp [hk]

lemma map_quotPow {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p f : Fin d → R) (k : ℕ) :
    (fun i => φ (quotPow p f k i)) = quotPow (φ ∘ p) (φ ∘ f) k := by
  induction k with
  | zero => exact map_quotOne φ
  | succ k ih =>
    change (fun i => φ (quotMul p f (quotPow p f k) i)) = quotMul (φ ∘ p) (φ ∘ f) (quotPow (φ ∘ p) (φ ∘ f) k)
    rw [map_quotMul]; congr 1

lemma map_evalV3_quot {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : Fin d → R) (e : Stage2.V 3 R) (xQ yQ zQ : Fin d → R) :
    (fun i => φ (evalV3_quot p e xQ yQ zQ i)) =
      evalV3_quot (φ ∘ p) (Stage2.mapV 3 φ e) (φ ∘ xQ) (φ ∘ yQ) (φ ∘ zQ) := by
  ext i
  simp only [evalV3_quot, Stage2.mapV, map_sum, map_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  have h1 := congrFun (map_quotMul φ p (quotMul p (quotPow p xQ m.1.1) (quotPow p yQ m.1.2.1))
    (quotPow p zQ m.1.2.2)) i
  rw [h1]
  have h2 : φ ∘ quotMul p (quotPow p xQ m.1.1) (quotPow p yQ m.1.2.1) =
      quotMul (φ ∘ p) (quotPow (φ ∘ p) (φ ∘ xQ) m.1.1) (quotPow (φ ∘ p) (φ ∘ yQ) m.1.2.1) := by
    rw [show (φ ∘ quotMul p _ _) = fun j => φ (quotMul p _ _ j) from rfl, map_quotMul,
      show (φ ∘ quotPow p xQ m.1.1) = fun j => φ (quotPow p xQ m.1.1 j) from rfl,
      show (φ ∘ quotPow p yQ m.1.2.1) = fun j => φ (quotPow p yQ m.1.2.1 j) from rfl,
      map_quotPow, map_quotPow]
  have h3 : φ ∘ quotPow p zQ m.1.2.2 = quotPow (φ ∘ p) (φ ∘ zQ) m.1.2.2 := map_quotPow φ p zQ m.1.2.2
  rw [h2, h3]

lemma evalQuot_const {d : ℕ} (hd : 0 < d) {R : Type*} [CommRing R] (c w : R) :
    evalQuot (quotConst (d := d) c) w = c := by
  unfold evalQuot quotConst
  rw [Finset.sum_eq_single ⟨0, hd⟩]
  · simp
  · intro i _ hi
    have h0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp [h0]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma evalQuot_one {d : ℕ} (hd : 0 < d) {R : Type*} [CommRing R] (w : R) :
    evalQuot (quotOne (d := d)) w = 1 :=
  evalQuot_const hd 1 w

lemma evalQuot_W {d : ℕ} (hd : 2 ≤ d) {R : Type*} [CommRing R] (w : R) :
    evalQuot (quotW (d := d)) w = w := by
  unfold evalQuot quotW
  rw [Finset.sum_eq_single ⟨1, by omega⟩]
  · simp
  · intro i _ hi
    have h1 : i.1 ≠ 1 := fun h => hi (Fin.ext h)
    simp [h1]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma evalQuot_add {d : ℕ} {R : Type*} [CommRing R] (f g : Fin d → R) (w : R) :
    evalQuot (f + g) w = evalQuot f w + evalQuot g w := by
  simp only [evalQuot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma evalQuot_sub {d : ℕ} {R : Type*} [CommRing R] (f g : Fin d → R) (w : R) :
    evalQuot (f - g) w = evalQuot f w - evalQuot g w := by
  simp only [evalQuot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma evalQuot_smul {d : ℕ} {R : Type*} [CommRing R] (c : R) (f : Fin d → R) (w : R) :
    evalQuot (c • f) w = c * evalQuot f w := by
  simp only [evalQuot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma evalQuot_quotMulW {d : ℕ} (hd : 0 < d) {R : Type*} [CommRing R]
    (p f : Fin d → R) (w : R) (hw : evalMonic p w = 0) :
    evalQuot (quotMulW p f) w = w * evalQuot f w := by
  cases d with
  | zero => omega
  | succ m =>
    unfold evalQuot quotMulW
    simp only [Nat.succ_pos, ↓reduceDIte, sub_mul, Finset.sum_sub_distrib]
    have hp : ∑ i : Fin (m + 1), f ⟨m, Nat.lt_succ_self m⟩ * p i * w ^ i.1 =
        -f ⟨m, Nat.lt_succ_self m⟩ * w ^ (m + 1) := by
      have h1 : ∑ i : Fin (m + 1), p i * w ^ i.1 = -w ^ (m + 1) := by
        unfold evalMonic at hw; linear_combination hw
      calc ∑ i : Fin (m + 1), f ⟨m, Nat.lt_succ_self m⟩ * p i * w ^ i.1
          = f ⟨m, Nat.lt_succ_self m⟩ * ∑ i : Fin (m + 1), p i * w ^ i.1 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = f ⟨m, Nat.lt_succ_self m⟩ * (-w ^ (m + 1)) := by rw [h1]
        _ = -f ⟨m, Nat.lt_succ_self m⟩ * w ^ (m + 1) := by ring
    have hshift : ∑ i : Fin (m + 1),
        (if h0 : i.1 = 0 then (0 : R) else f ⟨i.1 - 1, by omega⟩) * w ^ i.1 +
        f ⟨m, Nat.lt_succ_self m⟩ * w ^ (m + 1) =
        ∑ j : Fin (m + 1), f j * w ^ (j.1 + 1) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [Fin.val_zero, ↓reduceDIte, zero_mul, zero_add, Fin.val_succ, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, Nat.add_sub_cancel, Fin.val_castSucc, Fin.val_last]
      rfl
    have heq_sub : ∑ i : Fin (m + 1), f ⟨m + 1 - 1, by omega⟩ * p i * w ^ i.1 =
        -(f ⟨m, Nat.lt_succ_self m⟩ * w ^ (m + 1)) := by simpa [neg_mul] using hp
    rw [heq_sub, sub_neg_eq_add, hshift, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring

lemma evalQuot_quotMulWPow {d : ℕ} (hd : 0 < d) {R : Type*} [CommRing R]
    (p f : Fin d → R) (k : ℕ) (w : R) (hw : evalMonic p w = 0) :
    evalQuot (quotMulWPow p k f) w = w ^ k * evalQuot f w := by
  induction k with
  | zero => simp [quotMulWPow]
  | succ k ih =>
    rw [quotMulWPow, evalQuot_quotMulW hd p _ w hw, ih, pow_succ']; ring

theorem evalQuot_quotMul {d : ℕ} (hd : 0 < d) {R : Type*} [CommRing R]
    (p f g : Fin d → R) (w : R) (hw : evalMonic p w = 0) :
    evalQuot (quotMul p f g) w = evalQuot f w * evalQuot g w := by
  unfold evalQuot quotMul
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ k : Fin d,
      ∑ i : Fin d, f k * quotMulWPow p k.1 g i * w ^ i.1 = f k * w ^ k.1 * evalQuot g w := fun k => by
    calc ∑ i : Fin d, f k * quotMulWPow p k.1 g i * w ^ i.1
        = f k * evalQuot (quotMulWPow p k.1 g) w := by
            unfold evalQuot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = f k * (w ^ k.1 * evalQuot g w) := by rw [evalQuot_quotMulWPow hd p g k.1 w hw]
      _ = f k * w ^ k.1 * evalQuot g w := by ring
  simp_rw [hinner, ← Finset.sum_mul]; rfl

theorem evalQuot_quotPow {d : ℕ} (hd : 0 < d) {R : Type*} [CommRing R]
    (p f : Fin d → R) (k : ℕ) (w : R) (hw : evalMonic p w = 0) :
    evalQuot (quotPow p f k) w = (evalQuot f w) ^ k := by
  induction k with
  | zero => simp [quotPow, evalQuot_one hd]
  | succ k ih => rw [quotPow, evalQuot_quotMul hd p _ _ w hw, ih, pow_succ']

theorem evalQuot_evalV3_quot {d : ℕ} (hd : 0 < d) {R : Type*} [CommRing R]
    (p : Fin d → R) (e : Stage2.V 3 R) (xQ yQ zQ : Fin d → R) (w : R) (hw : evalMonic p w = 0) :
    evalQuot (evalV3_quot p e xQ yQ zQ) w =
      Stage2.evalV 3 e (evalQuot xQ w) (evalQuot yQ w) (evalQuot zQ w) := by
  unfold evalQuot evalV3_quot Stage2.evalV
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  calc ∑ i : Fin d, e m * quotMul p (quotMul p (quotPow p xQ m.1.1) (quotPow p yQ m.1.2.1))
          (quotPow p zQ m.1.2.2) i * w ^ i.1
      = e m * evalQuot (quotMul p (quotMul p (quotPow p xQ m.1.1) (quotPow p yQ m.1.2.1))
          (quotPow p zQ m.1.2.2)) w := by
          unfold evalQuot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = e m * (evalQuot xQ w ^ m.1.1 * evalQuot yQ w ^ m.1.2.1 * evalQuot zQ w ^ m.1.2.2) := by
          rw [evalQuot_quotMul hd p _ _ w hw, evalQuot_quotMul hd p _ _ w hw,
            evalQuot_quotPow hd p xQ _ w hw, evalQuot_quotPow hd p yQ _ w hw,
            evalQuot_quotPow hd p zQ _ w hw]
    _ = e m * evalQuot xQ w ^ m.1.1 * evalQuot yQ w ^ m.1.2.1 * evalQuot zQ w ^ m.1.2.2 := by ring

lemma quotMulMat_mulVec {d : ℕ} {R : Type*} [CommRing R] (p f g : Fin d → R) :
    quotMulMat p f *ᵥ g = quotMul p f g := by
  have hlin : ∀ (k : ℕ) (a : Fin d → R) (i : Fin d),
      quotMulWPow p k a i = ∑ j : Fin d, quotMulWPow p k (fun r => if r = j then 1 else 0) i * a j := by
    intro k
    induction k with
    | zero =>
      intro a i; simp only [quotMulWPow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    | succ k ih =>
      intro a i
      change quotMulW p (quotMulWPow p k a) i =
        ∑ j : Fin d, quotMulW p (quotMulWPow p k (fun r => if r = j then 1 else 0)) i * a j
      unfold quotMulW
      split_ifs with hd h0
      · simp_rw [zero_sub, neg_mul, Finset.sum_neg_distrib, mul_right_comm _ (p i), ← Finset.sum_mul]
        congr 2; exact ih a ⟨d - 1, by omega⟩
      · simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1
        · exact ih a ⟨i.1 - 1, by omega⟩
        · simp_rw [mul_right_comm _ (p i), ← Finset.sum_mul]
          congr 1; exact ih a ⟨d - 1, by omega⟩
      · simp
  ext i
  simp only [Matrix.mulVec, dotProduct, quotMulMat, Matrix.of_apply, quotMul]
  calc ∑ j : Fin d, (∑ k : Fin d, f k * quotMulWPow p k.1 (fun r => if r = j then 1 else 0) i) * g j
      = ∑ k : Fin d, ∑ j : Fin d, f k * (quotMulWPow p k.1 (fun r => if r = j then 1 else 0) i * g j) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ k : Fin d, f k * ∑ j : Fin d, quotMulWPow p k.1 (fun r => if r = j then 1 else 0) i * g j := by
          refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ k : Fin d, f k * quotMulWPow p k.1 g i := by
          refine Finset.sum_congr rfl fun k _ => by rw [← hlin k.1 g i]

theorem quotMul_quotAdj {d : ℕ} {R : Type*} [CommRing R] (p f g : Fin d → R) :
    quotMul p f (quotAdj p f g) = (quotMulMat p f).det • g := by
  rw [← quotMulMat_mulVec, quotAdj, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec]

lemma evalQuot_quotDeriv {d : ℕ} (hd : 0 < d) {R : Type*} [CommRing R] (p : Fin d → R) (w : R) :
    evalQuot (quotDeriv p) w =
      Polynomial.eval w (Polynomial.derivative
        (Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (p i) * Polynomial.X ^ i.1)) := by
  rw [map_add, Polynomial.derivative_X_pow, map_sum,
    show Polynomial.eval w _ = Polynomial.evalRingHom w _ from rfl, map_add, map_sum]
  simp only [Polynomial.derivative_C_mul_X_pow, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  cases d with
  | zero => omega
  | succ m =>
    unfold evalQuot quotDeriv
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
      Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add, Fin.val_succ, Nat.add_sub_cancel]
    have hsum : ∑ x : Fin m, (if h : x.1 + 1 < m + 1 then ((x.1 + 1 : ℕ) : R) * p ⟨x.1 + 1, h⟩
        else ((m + 1 : ℕ) : R)) * w ^ x.1 =
        ∑ x : Fin m, p x.succ * ((x.1 + 1 : ℕ) : R) * w ^ x.1 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hxlt : x.1 + 1 < m + 1 := by omega
      simp only [hxlt, ↓reduceDIte]
      have hx : (⟨x.1 + 1, hxlt⟩ : Fin (m + 1)) = x.succ := rfl
      rw [hx]; ring
    rw [hsum]; ring

/-! ## Section 3: Exact Chow-Form Differentiation & `v_A(w)` Extraction -/

/-- Decompose any effective divisor `E` of degree `d` over an algebraically closed field `K`
into a sum of `d` (not necessarily distinct) rational point places `∑_{i : Fin d} [Q_i]`. -/
theorem effDiv_eq_sum_ptPlace {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [Fact ((13 : K) ≠ 0)] :
    ∀ (d : ℕ) (E : Stage2.Div K), 0 ≤ E → Stage2.degDiv E = d →
      ∃ Q : Fin d → Stage2.QfPoint K,
        E = ∑ i : Fin d, Finsupp.single (Stage2.ptPlace (Q i)) (1 : ℤ) := by
  intro d
  induction d with
  | zero =>
    intro E hE hdeg
    have h0 : E = 0 := (Stage2.eq_of_le_of_degDiv_eq hE (by rw [map_zero, hdeg]; rfl)).symm
    exact ⟨Fin.elim0, by rw [h0]; simp⟩
  | succ n ih =>
    intro E hE hdeg
    have hne : E ≠ 0 := fun h0 => by rw [h0, map_zero] at hdeg; omega
    have hsupp : E.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    obtain ⟨v, hv⟩ := hsupp
    obtain ⟨P, hP⟩ := Stage3.exists_ptPlace_of_isAlgClosed v
    have hv_pos : 1 ≤ E v := by
      have h1 : 0 ≤ E v := hE v
      have h2 := Finsupp.mem_support_iff.mp hv; omega
    let E' := E - Finsupp.single v (1 : ℤ)
    have hE'_nn : 0 ≤ E' := fun u => by
      simp only [E', Finsupp.sub_apply, Finsupp.single_apply, Finsupp.zero_apply]
      by_cases huv : v = u
      · subst huv; simp; omega
      · simp [huv]; exact hE u
    have hE'_deg : Stage2.degDiv E' = n := by
      have hd : Stage2.degDiv (Finsupp.single v (1 : ℤ)) = 1 := by
        rw [Stage2.degDiv_single, ← hP, Stage2.placeDeg_ptPlace, mul_one]; rfl
      change Stage2.degDiv (E - Finsupp.single v (1 : ℤ)) = (n : ℤ)
      rw [map_sub, hd, hdeg, Nat.cast_succ]; ring
    obtain ⟨Q', hQ'⟩ := ih E' hE'_nn hE'_deg
    refine ⟨Fin.cons P Q', ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero, hP]
    have hcons : ∀ i : Fin n, (Fin.cons P Q' : Fin (n + 1) → Stage2.QfPoint K) i.succ = Q' i :=
      fun i => by simp [Fin.cons_succ]
    simp_rw [hcons, ← hQ']
    simp [E']

/-- **Exact 1-Variable Chow Differentiation Lemma**:
Given `u, v : Fin d → K` (`w_i = u_i + λ v_i`) whose Chow product
`∏ (a + b u_i + c v_i)` matches `P_w` at `c = λ` and `Q_v` in its linear `c`-derivative,
every root `w_k` satisfies `evalMonic P_w (w_k) = 0` AND
`v_k * evalQuot (quotDeriv P_w) (w_k) = evalQuot Q_v (w_k)`. -/
theorem chow_prod_diff_eq {d : ℕ} (hd : 0 < d) {K : Type*} [Field K] [CharZero K]
    (lam : K) (u v : Fin d → K) (Pw Qv : Fin d → K)
    (hPw : ∀ t : K,
      ((-1 : K) ^ d) * ∏ i : Fin d, (-t + u i + lam * v i) = evalMonic Pw t)
    (hQv : ∀ t : K,
      ((-1 : K) ^ (d - 1)) *
        ∑ i : Fin d, v i * ∏ j ∈ Finset.univ.erase i, (-t + u j + lam * v j) =
      evalQuot Qv t) :
    let w : Fin d → K := fun i => u i + lam * v i
    (∀ k : Fin d, evalMonic Pw (w k) = 0) ∧
    (∀ k : Fin d, v k * evalQuot (quotDeriv Pw) (w k) = evalQuot Qv (w k)) ∧
    (Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (Pw i) * Polynomial.X ^ i.1 =
      ∏ i : Fin d, (Polynomial.X - Polynomial.C (w i))) := by
  intro w
  let Ppoly : Polynomial K := Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (Pw i) * Polynomial.X ^ i.1
  let ProdPoly : Polynomial K := ∏ i : Fin d, (Polynomial.X - Polynomial.C (w i))
  have hPpoly_eval : ∀ t : K, Ppoly.eval t = evalMonic Pw t := fun t => by
    change Polynomial.evalRingHom t Ppoly = evalMonic Pw t
    simp only [Ppoly, map_add, map_pow, map_sum, map_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_C, evalMonic]
  have hpoly_eq : Ppoly = ProdPoly := by
    apply Polynomial.funext; intro t
    have hR : ProdPoly.eval t = ((-1 : K) ^ d) * ∏ i : Fin d, (-t + u i + lam * v i) := by
      simp only [ProdPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, w]
      have hfac : ∀ i : Fin d, t - (u i + lam * v i) = (-1 : K) * (-t + u i + lam * v i) :=
        fun i => by ring
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hPpoly_eval t, hR, hPw t]
  refine ⟨?_, ?_, hpoly_eq⟩
  · intro k
    have hk := congrArg (Polynomial.eval (w k)) hpoly_eq
    rw [hPpoly_eval (w k)] at hk; rw [hk]
    simp only [ProdPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
  · intro k
    rw [evalQuot_quotDeriv hd Pw (w k)]
    change v k * (Polynomial.derivative Ppoly).eval (w k) = evalQuot Qv (w k)
    rw [hpoly_eq]
    change v k * Polynomial.evalRingHom (w k) (Polynomial.derivative ProdPoly) = evalQuot Qv (w k)
    rw [show ProdPoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (w i)) from rfl,
      derivative_finset_prod, map_sum]
    rw [Finset.sum_eq_single k]
    · simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [← hQv (w k)]
      rw [Finset.sum_eq_single k]
      · have hprod : (∏ j ∈ Finset.univ.erase k, (w k - w j)) =
            ((-1 : K) ^ (d - 1)) * ∏ j ∈ Finset.univ.erase k, (-w k + u j + lam * v j) := by
          calc ∏ j ∈ Finset.univ.erase k, (w k - w j)
              = ∏ j ∈ Finset.univ.erase k, ((-1 : K) * (-w k + u j + lam * v j)) :=
                  Finset.prod_congr rfl fun j _ => by simp only [w]; ring
            _ = ((-1 : K) ^ (d - 1)) * ∏ j ∈ Finset.univ.erase k, (-w k + u j + lam * v j) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const,
                    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
        have hmul : v k * (((-1 : K) ^ (d - 1)) * ∏ j ∈ Finset.univ.erase k, (-w k + u j + lam * v j)) =
            (-1) ^ (d - 1) * (v k * ∏ j ∈ Finset.univ.erase k, (-w k + u j + lam * v j)) := by ring
        convert hmul using 1
        congr 1; convert hprod
      · intro i _ hik
        have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
        have hzero : ∏ j ∈ Finset.univ.erase i, (-w k + u j + lam * v j) = 0 :=
          Finset.prod_eq_zero hk_mem (by simp only [w]; ring)
        rw [hzero, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    · intro i _ hik
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine mul_eq_zero_of_right _ ?_
      exact Finset.prod_eq_zero (by simp [hik.symm]) (sub_self _)
    · intro hnot; exact absurd (Finset.mem_univ k) hnot

private lemma linFormV1_111_ne_zero_loc {F : Type*} [Field F] :
    Stage2.linFormV1 (1 : F) 1 1 ≠ 0 := fun h0 => by
  have h := Stage2.evalV_linFormV1 (1 : F) 1 1 1 0 0 (by unfold qfPoly; ring)
  rw [h0, Stage2.evalV_zero] at h
  norm_num at h

private lemma finsupp_support_finset_sum_sub {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (s : Finset ι) (f : ι → α →₀ ℤ) :
    (∑ i ∈ s, f i).support ⊆ s.biUnion (fun i => (f i).support) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    exact (Finsupp.support_add).trans (Finset.union_subset_union_right ih)

theorem chow_div_le_divHom3 {d : ℕ} (hd : 2 ≤ d) {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [Fact ((13 : K) ≠ 0)]
    (E : Stage2.Div K) (hE_nn : 0 ≤ E) (hE_deg : Stage2.degDiv E = d)
    (hE_L1 : Disjoint (Stage2.divHom 1 (Stage2.linFormV1 (1 : K) 1 1)
      linFormV1_111_ne_zero_loc).support E.support)
    (lam : K) (Pw Qv vA : Fin d → K)
    (hPw_eval : ∀ (u v : Fin d → K),
      (∀ (a b c : K),
        (∀ i : Fin d, a + b * u i + c * v i ≠ 0) →
        ∀ (hL : Stage2.linFormV1 a (a + b) (a + c) ≠ 0),
          Disjoint (Stage2.divHom 1 (Stage2.linFormV1 a (a + b) (a + c)) hL).support E.support →
          Stage2.evalDiv (Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 a (a + b) (a + c)) hL /
            Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (1 : K) 1 1) linFormV1_111_ne_zero_loc) E =
          ∏ i : Fin d, (a + b * u i + c * v i)) →
      (∀ t : K, ((-1 : K) ^ d) * ∏ i : Fin d, (-t + u i + lam * v i) = evalMonic Pw t) ∧
      (∀ t : K, ((-1 : K) ^ (d - 1)) *
        ∑ i : Fin d, v i * ∏ j ∈ Finset.univ.erase i, (-t + u j + lam * v j) = evalQuot Qv t))
    (hdisc : (quotMulMat Pw (quotDeriv Pw)).det ≠ 0)
    (hvA : quotMul Pw (quotDeriv Pw) vA = Qv)
    (f : Stage2.V 3 K) (hf : f ≠ 0)
    (hf_van : evalV3_quot Pw f
      (quotOne - quotW + (lam - 1) • vA) (quotW - lam • vA) vA = 0) :
    E ≤ Stage2.divHom 3 f hf := by
  obtain ⟨Q, hQ_eq⟩ := effDiv_eq_sum_ptPlace d E hE_nn hE_deg
  have hL1_Q : ∀ i : Fin d,
      Stage2.evalV 1 (Stage2.linFormV1 (1 : K) 1 1) (Quotient.out (Q i)).x
        (Quotient.out (Q i)).y (Quotient.out (Q i)).z ≠ 0 := by
    intro i h0
    have hmemE : Stage2.ptPlace (Q i) ∈ E.support := by
      rw [Finsupp.mem_support_iff, hQ_eq]
      have hpos : (1 : ℤ) ≤ (∑ j : Fin d, Finsupp.single (Stage2.ptPlace (Q j)) (1 : ℤ)) (Stage2.ptPlace (Q i)) := by
        rw [Finset.sum_apply']
        calc (1 : ℤ) = Finsupp.single (Stage2.ptPlace (Q i)) (1 : ℤ) (Stage2.ptPlace (Q i)) := by simp
          _ ≤ ∑ j : Fin d, Finsupp.single (Stage2.ptPlace (Q j)) (1 : ℤ) (Stage2.ptPlace (Q i)) :=
            Finset.single_le_sum (f := fun j => Finsupp.single (Stage2.ptPlace (Q j)) (1 : ℤ) (Stage2.ptPlace (Q i)))
              (fun j _ => by
                by_cases h : Stage2.ptPlace (Q j) = Stage2.ptPlace (Q i) <;> simp [h])
              (Finset.mem_univ i)
      omega
    have hmemL1 : Stage2.ptPlace (Q i) ∈ (Stage2.divHom 1 (Stage2.linFormV1 (1 : K) 1 1)
        linFormV1_111_ne_zero_loc).support := by
      rw [Finsupp.mem_support_iff]
      have hpos : 0 < Stage2.divHom 1 (Stage2.linFormV1 (1 : K) 1 1) linFormV1_111_ne_zero_loc
          (Stage2.ptPlace (Q i)) := by
        have hq : Q i = Stage2.mkPt (Quotient.out (Q i)).x (Quotient.out (Q i)).y (Quotient.out (Q i)).z
            (Quotient.out (Q i)).hne (Quotient.out (Q i)).hQ := (Quotient.out_eq (Q i)).symm
        rw [hq, Stage2.divHom_ptPlace_pos_iff]
        exact h0
      omega
    exact Finset.disjoint_left.mp hE_L1 hmemL1 hmemE
  let Wval : Fin d → K := fun i => (Quotient.out (Q i)).x + (Quotient.out (Q i)).y + (Quotient.out (Q i)).z
  have hW_ne : ∀ i : Fin d, Wval i ≠ 0 := fun i => by
    have h := hL1_Q i
    rw [Stage2.evalV_linFormV1 (1 : K) 1 1 _ _ _ (Quotient.out (Q i)).hQ] at h
    simpa [Wval] using h
  let u : Fin d → K := fun i => (Quotient.out (Q i)).y / Wval i
  let v : Fin d → K := fun i => (Quotient.out (Q i)).z / Wval i
  have hx_eq : ∀ i : Fin d, (Quotient.out (Q i)).x / Wval i = 1 - u i - v i := fun i => by
    have hw := hW_ne i; dsimp only [u, v, Wval] at *; field_simp; ring
  have hQ_norm : ∀ i : Fin d, ∃ (hne : (1 - u i - v i) ≠ 0 ∨ u i ≠ 0 ∨ v i ≠ 0)
      (hQf : qfPoly (1 - u i - v i) (u i) (v i) = 0),
      Q i = Stage2.mkPt (1 - u i - v i) (u i) (v i) hne hQf := fun i => by
    have hw := hW_ne i
    have hne : (1 - u i - v i) ≠ 0 ∨ u i ≠ 0 ∨ v i ≠ 0 := by
      by_contra h; push Not at h
      have : (1 : K) = 0 := by linear_combination h.1 + h.2.1 + h.2.2
      exact one_ne_zero this
    have hQf : qfPoly (1 - u i - v i) (u i) (v i) = 0 := by
      rw [← hx_eq i]
      have hh := Stage2.qfPoly_homog (Wval i)⁻¹ (Quotient.out (Q i)).x (Quotient.out (Q i)).y (Quotient.out (Q i)).z
      rw [(Quotient.out (Q i)).hQ, mul_zero] at hh
      have hx' : (Wval i)⁻¹ * (Quotient.out (Q i)).x = (Quotient.out (Q i)).x / Wval i := by field_simp
      have hy' : (Wval i)⁻¹ * (Quotient.out (Q i)).y = u i := by dsimp only [u]; field_simp
      have hz' : (Wval i)⁻¹ * (Quotient.out (Q i)).z = v i := by dsimp only [v]; field_simp
      rwa [hx', hy', hz'] at hh
    refine ⟨hne, hQf, ?_⟩
    have hq0 : Q i = Stage2.mkPt (Quotient.out (Q i)).x (Quotient.out (Q i)).y (Quotient.out (Q i)).z
        (Quotient.out (Q i)).hne (Quotient.out (Q i)).hQ := (Quotient.out_eq (Q i)).symm
    rw [hq0]
    exact Stage2.mkPt_eq_iff.mpr ⟨Wval i, hw,
      by rw [← hx_eq i]; field_simp, by dsimp only [u]; field_simp, by dsimp only [v]; field_simp⟩
  have hprod_eval : ∀ (a b c : K), (∀ i : Fin d, a + b * u i + c * v i ≠ 0) →
      ∀ (hL : Stage2.linFormV1 a (a + b) (a + c) ≠ 0)
        (hdisj : Disjoint (Stage2.divHom 1 (Stage2.linFormV1 a (a + b) (a + c)) hL).support E.support),
        Stage2.evalDiv (Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 a (a + b) (a + c)) hL /
          Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (1 : K) 1 1) linFormV1_111_ne_zero_loc) E =
        ∏ i : Fin d, (a + b * u i + c * v i) := by
    intro a b c hnz hL hdisj
    let g := Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 a (a + b) (a + c)) hL /
      Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (1 : K) 1 1) linFormV1_111_ne_zero_loc
    have hord0 : ∀ i : Fin d, Stage2.ordAt (Stage2.ptPlace (Q i)) g = 0 := fun i => by
      have hmemE : Stage2.ptPlace (Q i) ∈ E.support := by
        rw [Finsupp.mem_support_iff, hQ_eq]
        have hpos : (1 : ℤ) ≤ (∑ j : Fin d, Finsupp.single (Stage2.ptPlace (Q j)) (1 : ℤ)) (Stage2.ptPlace (Q i)) := by
          rw [Finset.sum_apply']
          calc (1 : ℤ) = Finsupp.single (Stage2.ptPlace (Q i)) (1 : ℤ) (Stage2.ptPlace (Q i)) := by simp
            _ ≤ ∑ j : Fin d, Finsupp.single (Stage2.ptPlace (Q j)) (1 : ℤ) (Stage2.ptPlace (Q i)) :=
              Finset.single_le_sum (f := fun j => Finsupp.single (Stage2.ptPlace (Q j)) (1 : ℤ) (Stage2.ptPlace (Q i)))
                (fun j _ => by
                  by_cases h : Stage2.ptPlace (Q j) = Stage2.ptPlace (Q i) <;> simp [h])
                (Finset.mem_univ i)
        omega
      have h1 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hmemE)
      have h2 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hE_L1 hmemE)
      have hdiv := Stage2.divHomRatio_val 1 (Stage2.linFormV1 a (a + b) (a + c))
        (Stage2.linFormV1 (1 : K) 1 1) hL linFormV1_111_ne_zero_loc
      have hpl := congrFun (congrArg DFunLike.coe hdiv) (Stage2.ptPlace (Q i))
      change Stage2.ordAt (Stage2.ptPlace (Q i)) g = _ at hpl
      rw [hpl, Finsupp.sub_apply, h1, h2, sub_self]
    have hterm : ∀ i : Fin d,
        Stage2.evalDiv g (Finsupp.single (Stage2.ptPlace (Q i)) (1 : ℤ)) = a + b * u i + c * v i := fun i => by
      obtain ⟨hne, hQf, hQi⟩ := hQ_norm i
      have hnum : Stage2.evalV 1 (Stage2.linFormV1 a (a + b) (a + c)) (1 - u i - v i) (u i) (v i) =
          a + b * u i + c * v i := by
        rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ hQf]; ring
      have hden : Stage2.evalV 1 (Stage2.linFormV1 (1 : K) 1 1) (1 - u i - v i) (u i) (v i) = 1 := by
        rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ hQf]; ring
      rw [hQi, Stage2.evalDiv_single, zpow_one]
      have hnr := Stage2.normRes_ptPlace_divHomRatio (Stage2.linFormV1 a (a + b) (a + c))
        (Stage2.linFormV1 (1 : K) 1 1) hne hQf (by rw [hden]; exact one_ne_zero)
      change Stage2.normRes (Stage2.ptPlace (Stage2.mkPt (1 - u i - v i) (u i) (v i) hne hQf))
        (Stage2.toFuncField 1 (Stage2.linFormV1 a (a + b) (a + c)) /
          Stage2.toFuncField 1 (Stage2.linFormV1 (1 : K) 1 1)) = _
      rw [hnr, hnum, hden, div_one]
    have hsum : ∀ (S : Finset (Fin d)),
        Stage2.evalDiv g (∑ i ∈ S, Finsupp.single (Stage2.ptPlace (Q i)) (1 : ℤ)) =
          ∏ i ∈ S, Stage2.evalDiv g (Finsupp.single (Stage2.ptPlace (Q i)) (1 : ℤ)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [Stage2.evalDiv_zero]
      | insert i S hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]
        refine Stage2.evalDiv_add g
          (fun pl hpl => by
            have := Finset.mem_singleton.mp (Finsupp.support_single_subset hpl)
            subst this; exact hord0 i)
          (fun pl hpl => by
            rcases Finset.mem_biUnion.mp (finsupp_support_finset_sum_sub S _ hpl) with ⟨j, _, hj⟩
            have := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
            subst this; exact hord0 j)
    rw [hQ_eq, hsum Finset.univ]
    exact Finset.prod_congr rfl fun i _ => hterm i
  obtain ⟨hPw, hQv⟩ := hPw_eval u v hprod_eval
  obtain ⟨hw_root, hdiff, hpoly_eq⟩ := chow_prod_diff_eq (by omega : 0 < d) lam u v Pw Qv hPw hQv
  let w : Fin d → K := fun i => u i + lam * v i
  have hpwp_nz : ∀ k : Fin d, evalQuot (quotDeriv Pw) (w k) ≠ 0 := by
    intro k h0
    have hmul : evalQuot (quotMul Pw (quotDeriv Pw) (quotAdj Pw (quotDeriv Pw) (quotOne : Fin d → K))) (w k) =
        evalQuot ((quotMulMat Pw (quotDeriv Pw)).det • (quotOne : Fin d → K)) (w k) := by
      rw [quotMul_quotAdj]
    rw [evalQuot_quotMul (by omega) Pw _ _ (w k) (hw_root k), h0, zero_mul,
      evalQuot_smul, evalQuot_one (by omega), mul_one] at hmul
    exact hdisc hmul.symm
  have hv_eq : ∀ k : Fin d, v k = evalQuot vA (w k) := fun k => by
    have h1 := congrArg (fun g => evalQuot g (w k)) hvA
    rw [evalQuot_quotMul (by omega) Pw _ _ (w k) (hw_root k)] at h1
    have h2 := hdiff k
    have h3 : evalQuot (quotDeriv Pw) (w k) * (v k - evalQuot vA (w k)) = 0 := by
      linear_combination h2 - h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (hpwp_nz k))
  have hw_inj : Function.Injective w := by
    intro i j hij
    by_contra hne
    have hder := evalQuot_quotDeriv (by omega : 0 < d) Pw (w i)
    rw [hpoly_eq] at hder
    change evalQuot (quotDeriv Pw) (w i) =
      Polynomial.evalRingHom (w i) (Polynomial.derivative (∏ r : Fin d, (Polynomial.X - Polynomial.C (w r)))) at hder
    rw [derivative_finset_prod, map_sum] at hder
    have hzero : ∑ r : Fin d, Polynomial.evalRingHom (w i)
        (Polynomial.derivative (Polynomial.X - Polynomial.C (w r)) *
          ∏ s ∈ Finset.univ.erase r, (Polynomial.X - Polynomial.C (w s))) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine mul_eq_zero_of_right _ ?_
      by_cases hri : r = i
      · subst hri
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩)
          (by rw [hij, sub_self])
      · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hri, Finset.mem_univ i⟩)
          (sub_self _)
    exact hpwp_nz i (by rw [hder]; convert hzero)
  have hQ_inj : Function.Injective (fun i : Fin d => Stage2.ptPlace (Q i)) := fun i j hij => by
    have hQeq : Q i = Q j := Stage2.ptPlace_injective (F := K) hij
    apply hw_inj
    obtain ⟨hne1, hQf1, h1⟩ := hQ_norm i
    obtain ⟨hne2, hQf2, h2⟩ := hQ_norm j
    rw [h1, h2] at hQeq
    obtain ⟨c, _, hx, hy, hz⟩ := Stage2.mkPt_eq_iff.mp hQeq
    have hc1 : c = 1 := by linear_combination -(hx + hy + hz)
    subst hc1; simp only [one_mul] at hy hz
    simp only [w, hy, hz]
  have hf_van_Q : ∀ k : Fin d,
      0 < Stage2.divHom 3 f hf (Stage2.ptPlace (Q k)) := fun k => by
    obtain ⟨hne, hQf, hQk⟩ := hQ_norm k
    rw [hQk, Stage2.divHom_ptPlace_pos_iff]
    have h0 := congrArg (fun g => evalQuot g (w k)) hf_van
    rw [evalQuot_evalV3_quot (by omega) Pw f _ _ _ (w k) (hw_root k)] at h0
    have h0R : evalQuot (0 : Fin d → K) (w k) = 0 := by simp [evalQuot]
    rw [h0R] at h0
    have hxv : evalQuot (quotOne - quotW + (lam - 1) • vA) (w k) = 1 - u k - v k := by
      rw [evalQuot_add, evalQuot_sub, evalQuot_one (by omega), evalQuot_W hd, evalQuot_smul, ← hv_eq k]
      simp only [w]; ring
    have hyv : evalQuot (quotW - lam • vA) (w k) = u k := by
      rw [evalQuot_sub, evalQuot_W hd, evalQuot_smul, ← hv_eq k]
      simp only [w]; ring
    rw [hxv, hyv, ← hv_eq k] at h0
    exact h0
  rw [hQ_eq]
  intro pl
  rw [Finset.sum_apply']
  by_cases hmem : ∃ k : Fin d, Stage2.ptPlace (Q k) = pl
  · rcases hmem with ⟨k, rfl⟩
    rw [Finset.sum_eq_single k]
    · simp only [Finsupp.single_eq_same]; have := hf_van_Q k; omega
    · intro j _ hjk
      have hne : Stage2.ptPlace (Q j) ≠ Stage2.ptPlace (Q k) := fun h => hjk (hQ_inj h)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  · push Not at hmem
    rw [Finset.sum_eq_zero (fun j _ => by simp [hmem j])]
    exact Stage2.divHom_nonneg 3 f hf pl

/-! ## Section 4: Shifted Hensel Root Lifting & Shifted Composed Pairings -/

private lemma intPS_monomial_shift (c : ℤ_[7]) (k : ℕ) (m0 u : ℤ_[7]) :
    intPS (shiftPS m0 (PowerSeries.C c * PowerSeries.X ^ k)) u =
      intPS (PowerSeries.C c * PowerSeries.X ^ k) (u + m0) -
      intPS (PowerSeries.C c * PowerSeries.X ^ k) m0 := by
  have hmono : ∀ (a : ℤ_[7]) (j : ℕ) (x : ℤ_[7]),
      intPS (PowerSeries.C a * PowerSeries.X ^ j) x =
        scaleDiv7Pow (j + 1) (Nat.succ_pos j) a * x ^ (j + 1) := by
    intro a j x
    unfold intPS
    rw [tsum_eq_single (j + 1)]
    · simp only [intPSCoeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ↓reduceIte, mul_one]
    · intro n hn
      cases n with
      | zero => simp [intPSCoeff_zero]
      | succ r =>
        have hrj : r ≠ j := fun h => hn (congrArg Nat.succ h)
        simp only [intPSCoeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hrj, ↓reduceIte,
          mul_zero, scaleDiv7Pow_zero, zero_mul]
  have hexp : shiftPS m0 (PowerSeries.C c * PowerSeries.X ^ k) =
      ∑ j ∈ Finset.range (k + 1),
        PowerSeries.C (c * ((Nat.choose k j : ℕ) : ℤ_[7]) * (7 * m0) ^ (k - j)) * PowerSeries.X ^ j := by
    rw [map_mul, map_pow, shiftPS_C, shiftPS_X, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_pow, ← map_natCast PowerSeries.C]
    simp only [map_mul]
    ring
  have hint_sum : ∀ (S : Finset ℕ) (g : ℕ → PowerSeries ℤ_[7]) (x : ℤ_[7]),
      intPS (∑ j ∈ S, g j) x = ∑ j ∈ S, intPS (g j) x := by
    intro S g x
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      unfold intPS
      have h0 : ∀ n : ℕ, intPSCoeff 0 n * x ^ n = 0 := fun n => by
        cases n <;> simp [intPSCoeff, scaleDiv7Pow_zero]
      simp_rw [h0]; exact tsum_zero
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, intPS_add, ih]
  rw [hexp, hint_sum]
  simp_rw [hmono]
  apply PadicInt.coe_inj.mp
  have h7coe : ((7 : ℤ_[7]) : ℚ_[7]) = 7 := rfl
  simp only [PadicInt.coe_sub, PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_pow,
    PadicInt.coe_add, PadicInt.coe_natCast, coe_scaleDiv7Pow, h7coe]
  have hk1 : ((k + 1 : ℕ) : ℚ_[7]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  apply mul_left_cancel₀ hk1
  have hL : ((k + 1 : ℕ) : ℚ_[7]) *
      ∑ j ∈ Finset.range (k + 1),
        (c : ℚ_[7]) * (Nat.choose k j : ℚ_[7]) * (7 * (m0 : ℚ_[7])) ^ (k - j) *
          (7 : ℚ_[7]) ^ (j + 1) / ((j + 1 : ℕ) : ℚ_[7]) * (u : ℚ_[7]) ^ (j + 1) =
      (c : ℚ_[7]) * ∑ j ∈ Finset.range (k + 1),
        (Nat.choose (k + 1) (j + 1) : ℚ_[7]) *
          ((7 : ℚ_[7]) * (u : ℚ_[7])) ^ (j + 1) * ((7 : ℚ_[7]) * (m0 : ℚ_[7])) ^ (k - j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hch : (k + 1) * Nat.choose k j = (j + 1) * Nat.choose (k + 1) (j + 1) := by
      have := Nat.add_one_mul_choose_eq k j; linarith
    have hchQ : ((k + 1 : ℕ) : ℚ_[7]) * (Nat.choose k j : ℚ_[7]) =
        ((j + 1 : ℕ) : ℚ_[7]) * (Nat.choose (k + 1) (j + 1) : ℚ_[7]) := by
      exact_mod_cast hch
    have hj1 : ((j + 1 : ℕ) : ℚ_[7]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    simp only [mul_pow]
    field_simp [hj1]
    linear_combination (c : ℚ_[7]) * (m0 : ℚ_[7]) ^ (k - j) * (u : ℚ_[7]) ^ (j + 1) * hchQ
  have hR : ((k + 1 : ℕ) : ℚ_[7]) *
      ((c : ℚ_[7]) * (7 : ℚ_[7]) ^ (k + 1) / ((k + 1 : ℕ) : ℚ_[7]) * ((u : ℚ_[7]) + (m0 : ℚ_[7])) ^ (k + 1) -
       (c : ℚ_[7]) * (7 : ℚ_[7]) ^ (k + 1) / ((k + 1 : ℕ) : ℚ_[7]) * (m0 : ℚ_[7]) ^ (k + 1)) =
      (c : ℚ_[7]) * (((7 : ℚ_[7]) * (u : ℚ_[7]) + (7 : ℚ_[7]) * (m0 : ℚ_[7])) ^ (k + 1) -
        ((7 : ℚ_[7]) * (m0 : ℚ_[7])) ^ (k + 1)) := by
    have hfac : (7 : ℚ_[7]) * (u : ℚ_[7]) + (7 : ℚ_[7]) * (m0 : ℚ_[7]) =
        (7 : ℚ_[7]) * ((u : ℚ_[7]) + (m0 : ℚ_[7])) := by ring
    rw [hfac, mul_pow, mul_pow]
    field_simp [hk1]
  rw [hL, hR]; congr 1
  conv_rhs => rw [add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun j _ => by
    rw [Nat.succ_sub_succ]; ring

private lemma summable_shiftPS_term' (m0 : ℤ_[7]) (g : PowerSeries ℤ_[7]) (k : ℕ) :
    Summable (fun r : ℕ => ((Nat.choose (k + r) k : ℕ) : ℤ_[7]) *
      PowerSeries.coeff (k + r) g * (7 * m0) ^ r) := by
  have hgeom : Summable (fun r : ℕ => ((7 : ℝ)⁻¹) ^ r) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have h7n : ‖(7 : ℤ_[7])‖ = (7 : ℝ)⁻¹ := by
    rw [PadicInt.norm_def, show ((7 : ℤ_[7]) : ℚ_[7]) = (7 : ℚ_[7]) from rfl]
    simpa using padic_norm_seven_pow 1
  refine Summable.of_norm_bounded hgeom fun r => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_mul, h7n]
  have h1 : ‖((Nat.choose (k + r) k : ℕ) : ℤ_[7])‖ ≤ 1 := PadicInt.norm_le_one _
  have h2 : ‖PowerSeries.coeff (k + r) g‖ ≤ 1 := PadicInt.norm_le_one _
  have h3 : ‖m0‖ ≤ 1 := PadicInt.norm_le_one _
  have h7m : ((7 : ℝ)⁻¹ * ‖m0‖) ^ r ≤ ((7 : ℝ)⁻¹) ^ r := by
    refine pow_le_pow_left₀ (by positivity) ?_ r
    exact mul_le_of_le_one_right (by positivity) h3
  calc ‖((Nat.choose (k + r) k : ℕ) : ℤ_[7])‖ * ‖PowerSeries.coeff (k + r) g‖ *
        ((7 : ℝ)⁻¹ * ‖m0‖) ^ r
      ≤ 1 * 1 * ((7 : ℝ)⁻¹) ^ r := by
        exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)) h7m (by positivity) (by norm_num)
    _ = ((7 : ℝ)⁻¹) ^ r := by ring

/-- Exact translation formula for `intPS`:
`intPS (shiftPS m0 f) u = intPS f (u + m0) - intPS f m0`. -/
theorem intPS_shiftPS_eq (f : PowerSeries ℤ_[7]) (m0 u : ℤ_[7]) :
    intPS (shiftPS m0 f) u = intPS f (u + m0) - intPS f m0 := by
  rw [← PadicInt.ext_of_toZModPow]
  intro N
  let M : ℕ := 2 * N + 2
  let M2 : ℕ := M + N
  let p : PowerSeries ℤ_[7] := ∑ k ∈ Finset.range M2, PowerSeries.C (PowerSeries.coeff k f) * PowerSeries.X ^ k
  have hcoeff_p : ∀ k < M2, PowerSeries.coeff k p = PowerSeries.coeff k f := by
    intro k hk
    simp only [p, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  have htail_int : ∀ (g : PowerSeries ℤ_[7]) (x : ℤ_[7]),
      PadicInt.toZModPow N (intPS g x) =
        ∑ k ∈ Finset.range M, PadicInt.toZModPow N (intPSCoeff g (k + 1) * x ^ (k + 1)) := by
    intro g x
    unfold intPS
    rw [← (summable_intPS_term g x).sum_add_tsum_nat_add (M + 1), map_add, map_sum]
    have ht : (7 : ℤ_[7]) ^ N ∣ ∑' n : ℕ, intPSCoeff g (n + (M + 1)) * x ^ (n + (M + 1)) := by
      rw [← norm_le_seven_neg_pow_iff_dvd]
      refine norm_tsum_le_of_forall_norm_le (by positivity)
        ((summable_nat_add_iff (M + 1)).mpr (summable_intPS_term g x)) fun n => ?_
      rw [norm_le_seven_neg_pow_iff_dvd]
      refine dvd_mul_of_dvd_left ?_ _
      change (7 : ℤ_[7]) ^ N ∣ scaleDiv7Pow (n + M + 1) (Nat.succ_pos _) _
      exact seven_pow_dvd_scaleDiv7Pow_of_two_mul (Nat.succ_pos _) (by omega) _
    rw [(toZModPow_eq_zero_iff_dvd_seven_pow N _).mpr ht, add_zero, Finset.sum_range_succ']
    simp [intPSCoeff_zero]
  have hint_p_eq : ∀ x : ℤ_[7],
      PadicInt.toZModPow N (intPS p x) = PadicInt.toZModPow N (intPS f x) := fun x => by
    rw [htail_int p x, htail_int f x]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkM2 : k < M2 := by have := Finset.mem_range.mp hk; omega
    congr 1; simp only [intPSCoeff, hcoeff_p k hkM2]
  have hshift_agree : ∀ k < M,
      PadicInt.toZModPow N (PowerSeries.coeff k (shiftPS m0 p)) =
        PadicInt.toZModPow N (PowerSeries.coeff k (shiftPS m0 f)) := by
    intro k hk
    have hts : ∀ (g : PowerSeries ℤ_[7]),
        PadicInt.toZModPow N (PowerSeries.coeff k (shiftPS m0 g)) =
        ∑ r ∈ Finset.range N, PadicInt.toZModPow N (((Nat.choose (k + r) k : ℕ) : ℤ_[7]) *
          PowerSeries.coeff (k + r) g * (7 * m0) ^ r) := fun g => by
      rw [coeff_shiftPS, ← (summable_shiftPS_term' m0 g k).sum_add_tsum_nat_add N, map_add, map_sum]
      have ht : (7 : ℤ_[7]) ^ N ∣ ∑' r : ℕ, ((Nat.choose (k + (r + N)) k : ℕ) : ℤ_[7]) *
          PowerSeries.coeff (k + (r + N)) g * (7 * m0) ^ (r + N) := by
        rw [← norm_le_seven_neg_pow_iff_dvd]
        refine norm_tsum_le_of_forall_norm_le (by positivity)
          ((summable_nat_add_iff N).mpr (summable_shiftPS_term' m0 g k)) fun r => ?_
        rw [norm_le_seven_neg_pow_iff_dvd, mul_pow, pow_add]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
      rw [(toZModPow_eq_zero_iff_dvd_seven_pow N _).mpr ht, add_zero]
    rw [hts p, hts f]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hkr : k + r < M2 := by have := Finset.mem_range.mp hr; omega
    rw [hcoeff_p (k + r) hkr]
  have hint_shift_p_eq :
      PadicInt.toZModPow N (intPS (shiftPS m0 p) u) =
        PadicInt.toZModPow N (intPS (shiftPS m0 f) u) := by
    rw [htail_int (shiftPS m0 p) u, htail_int (shiftPS m0 f) u]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkM : k < M := Finset.mem_range.mp hk
    have hd : (7 : ℤ_[7]) ^ N ∣ (PowerSeries.coeff k (shiftPS m0 p) - PowerSeries.coeff k (shiftPS m0 f)) := by
      rw [← toZModPow_eq_zero_iff_dvd_seven_pow, map_sub, hshift_agree k hkM, sub_self]
    rcases hd with ⟨q, hq⟩
    have heq : PowerSeries.coeff k (shiftPS m0 p) = PowerSeries.coeff k (shiftPS m0 f) + (7 : ℤ_[7]) ^ N * q := by
      linear_combination hq
    simp only [intPSCoeff, heq, scaleDiv7Pow_add, scaleDiv7Pow_mul_left, add_mul, map_add, map_mul]
    have h7z : PadicInt.toZModPow N ((7 : ℤ_[7]) ^ N) = 0 :=
      (toZModPow_eq_zero_iff_dvd_seven_pow N _).mpr dvd_rfl
    rw [h7z, zero_mul, zero_mul, add_zero]
  have hp_exact : intPS (shiftPS m0 p) u = intPS p (u + m0) - intPS p m0 := by
    have hlin : ∀ (S : Finset ℕ) (g : ℕ → PowerSeries ℤ_[7]),
        (∀ k ∈ S, intPS (shiftPS m0 (g k)) u = intPS (g k) (u + m0) - intPS (g k) m0) →
        intPS (shiftPS m0 (∑ k ∈ S, g k)) u = intPS (∑ k ∈ S, g k) (u + m0) - intPS (∑ k ∈ S, g k) m0 := by
      intro S g hg
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, map_zero]
        have h0 : ∀ x : ℤ_[7], intPS 0 x = 0 := fun x => by
          unfold intPS
          have hz : ∀ n : ℕ, intPSCoeff 0 n * x ^ n = 0 := fun n => by
            cases n <;> simp [intPSCoeff, scaleDiv7Pow_zero]
          simp_rw [hz]; exact tsum_zero
        rw [h0, h0, h0, sub_zero]
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, map_add, intPS_add, intPS_add, intPS_add,
          hg a (Finset.mem_insert_self a S), ih (fun k hk => hg k (Finset.mem_insert_of_mem hk))]
        ring
    exact hlin (Finset.range M2) (fun k => PowerSeries.C (PowerSeries.coeff k f) * PowerSeries.X ^ k)
      (fun k _ => intPS_monomial_shift (PowerSeries.coeff k f) k m0 u)
  rw [← hint_shift_p_eq, hp_exact, map_sub, hint_p_eq (u + m0), hint_p_eq m0, ← map_sub]

/-- Shifted integral chain rule:
`intPS f (m0 + m * sTilde(7m)) - intPS f m0 = intPS (compPS (shiftPS m0 f) s hs * derivPS s) m`. -/
theorem intPS_shifted_compPS_eq (f s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0)
    (m0 m : ℤ_[7]) :
    let sTilde := divXPowPS 1 s (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; rwa [PowerSeries.coeff_zero_eq_constantCoeff])
    intPS f (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) - intPS f m0 =
      intPS (compPS (shiftPS m0 f) s hs * derivPS s) m := by
  intro sTilde
  rw [add_comm m0 _, ← intPS_shiftPS_eq f m0]
  exact intPS_compPS_eq (shiftPS m0 f) s hs m

/-- Shifted bivariate evaluation of `F : V d (PowerSeries ℤ_[7])` around base point `m0` on disk `R`. -/
noncomputable def evalV_BivShiftPS (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (m0 : ℤ_[7]) (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) : PowerSeries ℤ_[7] :=
  Stage2.evalV d F
    (compPS (shiftPS m0 (diskSpec R).xPS) s hs)
    (compPS (shiftPS m0 (diskSpec R).yPS) s hs)
    (compPS (shiftPS m0 (diskSpec R).zPS) s hs)

/-- Recursive degree-by-degree Hensel coefficients around an arbitrary base root `m0 : ℤ_[7]`. -/
noncomputable def henselRootPSFromCoeff (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (m0 : ℤ_[7])
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) ≠ 0) : ℕ → ℤ_[7] :=
  let inv1 := invOfToZModNeZero
    (PowerSeries.coeff 1 (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) h1
  WellFounded.fix Nat.lt_wfRel.wf fun n ih =>
    match n with
    | 0 => 0
    | k + 1 =>
      -inv1 * PowerSeries.coeff (k + 1)
        (evalV_BivGen d F (shiftPS m0 (diskSpec R).xPS) (shiftPS m0 (diskSpec R).yPS)
          (shiftPS m0 (diskSpec R).zPS)
          (PowerSeries.mk fun j => if hj : j < k + 1 then ih j hj else 0))

private lemma henselRootPSFromCoeff_zero (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (m0 : ℤ_[7])
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) ≠ 0) :
    henselRootPSFromCoeff d F R m0 h1 0 = 0 := by
  unfold henselRootPSFromCoeff; rw [WellFounded.fix_eq]

private lemma henselRootPSFromCoeff_succ (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (m0 : ℤ_[7])
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) ≠ 0) (k : ℕ) :
    henselRootPSFromCoeff d F R m0 h1 (k + 1) =
      -invOfToZModNeZero
        (PowerSeries.coeff 1 (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) h1 *
      PowerSeries.coeff (k + 1)
        (evalV_BivGen d F (shiftPS m0 (diskSpec R).xPS) (shiftPS m0 (diskSpec R).yPS)
          (shiftPS m0 (diskSpec R).zPS)
          (PowerSeries.mk fun j => if j < k + 1 then henselRootPSFromCoeff d F R m0 h1 j else 0)) := by
  conv_lhs => unfold henselRootPSFromCoeff; rw [WellFounded.fix_eq]
  rfl

/-- Unique shifted formal power series root `s(T) ∈ T ℤ_[7][[T]]` around `m0 : ℤ_[7]` solving
`F(7m)(diskParam R (m0 + s(7m)/7)) = 0`. -/
noncomputable def henselRootPSFrom (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (m0 : ℤ_[7])
    (_h0 : evalPS (7 * m0) (dvd_mul_right 7 m0)
      (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) = 0)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) ≠ 0) : PowerSeries ℤ_[7] :=
  PowerSeries.mk (henselRootPSFromCoeff d F R m0 h1)

theorem constantCoeff_henselRootPSFrom (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (m0 : ℤ_[7])
    (h0 : evalPS (7 * m0) (dvd_mul_right 7 m0)
      (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) = 0)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) ≠ 0) :
    PowerSeries.constantCoeff (henselRootPSFrom d F R m0 h0 h1) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, henselRootPSFrom, PowerSeries.coeff_mk]
  exact henselRootPSFromCoeff_zero d F R m0 h1

/-- Quotient `sTilde = s / X` for `henselRootPSFrom`. -/
noncomputable def henselRootPSFromTilde (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (m0 : ℤ_[7])
    (h0 : evalPS (7 * m0) (dvd_mul_right 7 m0)
      (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) = 0)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) ≠ 0) : PowerSeries ℤ_[7] :=
  divXPowPS 1 (henselRootPSFrom d F R m0 h0 h1) (fun j hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact constantCoeff_henselRootPSFrom d F R m0 h0 h1)

private lemma shiftPS_evalV_PS_eq (d : ℕ) (g : Stage2.V d ℤ_[7]) (R : Disk11) (m0 : ℤ_[7]) :
    shiftPS m0 (evalV_PS d g R) =
      Stage2.evalV d (Stage2.mapV d PowerSeries.C g)
        (shiftPS m0 (diskSpec R).xPS) (shiftPS m0 (diskSpec R).yPS) (shiftPS m0 (diskSpec R).zPS) := by
  unfold evalV_PS
  rw [Stage2.mapV_evalV d (shiftPS m0)]
  congr 1; ext e; simp [Stage2.mapV, shiftPS_C]

private lemma coeff_pow_eq_of_agree_lt_ge_two' {R : Type*} [CommRing R] {s1 s2 : PowerSeries R}
    (hs1 : PowerSeries.constantCoeff s1 = 0) (hs2 : PowerSeries.constantCoeff s2 = 0)
    {n : ℕ} (hagree : ∀ k < n, PowerSeries.coeff k s1 = PowerSeries.coeff k s2) :
    ∀ j : ℕ, 2 ≤ j → ∀ m ≤ n, PowerSeries.coeff m (s1 ^ j) = PowerSeries.coeff m (s2 ^ j) := by
  intro j hj
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction r with
  | zero =>
    intro m hm
    rw [add_zero, sq, sq, coeff_mul_range', coeff_mul_range']
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases h1 : a = 0
    · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff, hs1, hs2, zero_mul, zero_mul]
    · by_cases h2 : m - a = 0
      · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff, hs1, hs2, mul_zero, mul_zero]
      · rw [hagree a (by omega), hagree (m - a) (by omega)]
  | succ r ih =>
    intro m hm
    rw [show 2 + (r + 1) = (2 + r) + 1 by omega, pow_succ, pow_succ,
      coeff_mul_range', coeff_mul_range']
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases h1 : a = 0
    · rw [h1, coeff_pow_zero_of_lt hs1 (by omega), coeff_pow_zero_of_lt hs2 (by omega),
        zero_mul, zero_mul]
    · rw [ih a (by omega), hagree (m - a) (by omega)]

private lemma coeff_evalV_BivGen_sub' {R : Type*} [CommRing R] (d : ℕ)
    (F : Stage2.V d (PowerSeries R)) (xPS yPS zPS : PowerSeries R)
    {s1 s2 : PowerSeries R}
    (hs1 : PowerSeries.constantCoeff s1 = 0) (hs2 : PowerSeries.constantCoeff s2 = 0)
    {n : ℕ} (hn : 1 ≤ n)
    (hagree : ∀ k < n, PowerSeries.coeff k s1 = PowerSeries.coeff k s2) :
    PowerSeries.coeff n (evalV_BivGen d F xPS yPS zPS s1) -
      PowerSeries.coeff n (evalV_BivGen d F xPS yPS zPS s2) =
    PowerSeries.coeff 1
        (Stage2.evalV d (Stage2.mapV d PowerSeries.C (Stage2.mapV d PowerSeries.constantCoeff F)) xPS yPS zPS) *
      (PowerSeries.coeff n s1 - PowerSeries.coeff n s2) := by
  let monPS : Stage2.ReducedMon d → PowerSeries R := fun e =>
    xPS ^ e.1.1 * yPS ^ e.1.2.1 * zPS ^ e.1.2.2
  have hev_eq : ∀ (s : PowerSeries R) (hs : PowerSeries.constantCoeff s = 0),
      evalV_BivGen d F xPS yPS zPS s = ∑ e : Stage2.ReducedMon d, F e * compPSGen (monPS e) s := by
    intro s hs
    unfold evalV_BivGen Stage2.evalV
    refine Finset.sum_congr rfl fun e _ => ?_
    have hcomp : compPSGen (monPS e) s =
        compPSGen xPS s ^ e.1.1 * compPSGen yPS s ^ e.1.2.1 * compPSGen zPS s ^ e.1.2.2 := by
      change compPSHomGen s hs (xPS ^ e.1.1 * yPS ^ e.1.2.1 * zPS ^ e.1.2.2) = _
      simp only [map_mul, map_pow]; rfl
    rw [hcomp]; ring
  have hcomp_sub : ∀ (M : PowerSeries R),
      (∀ m < n, PowerSeries.coeff m (compPSGen M s1) = PowerSeries.coeff m (compPSGen M s2)) ∧
      PowerSeries.coeff n (compPSGen M s1) - PowerSeries.coeff n (compPSGen M s2) =
        PowerSeries.coeff 1 M * (PowerSeries.coeff n s1 - PowerSeries.coeff n s2) := fun M => by
    constructor
    · intro m hm; rw [coeff_compPSGen, coeff_compPSGen]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; match k with
      | 0 => rfl
      | 1 => simpa only [pow_one] using hagree m hm
      | k + 2 => exact coeff_pow_eq_of_agree_lt_ge_two' hs1 hs2 hagree (k + 2) (by omega) m (le_of_lt hm)
    · rw [coeff_compPSGen, coeff_compPSGen, ← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
      · rw [pow_one, pow_one, ← mul_sub]
      · intro k _ hk1; match k with
        | 0 => simp
        | 1 => exact absurd rfl hk1
        | k + 2 => rw [coeff_pow_eq_of_agree_lt_ge_two' hs1 hs2 hagree (k + 2) (by omega) n le_rfl, sub_self]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hev_eq s1 hs1, hev_eq s2 hs2, map_sum, map_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ e : Stage2.ReducedMon d,
      PowerSeries.coeff n (F e * compPSGen (monPS e) s1) -
        PowerSeries.coeff n (F e * compPSGen (monPS e) s2) =
      PowerSeries.coeff 0 (F e) * PowerSeries.coeff 1 (monPS e) *
        (PowerSeries.coeff n s1 - PowerSeries.coeff n s2) := fun e => by
    have hc := hcomp_sub (monPS e)
    have hm := (coeff_mul_sub_of_agree_lt (C := F e) hc.1).2
    rw [mul_comm (F e), mul_comm (F e), hm, hc.2]; ring
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1; unfold Stage2.evalV Stage2.mapV; rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hrew : PowerSeries.C (PowerSeries.constantCoeff (F e)) *
      xPS ^ e.1.1 * yPS ^ e.1.2.1 * zPS ^ e.1.2.2 =
      PowerSeries.C (PowerSeries.constantCoeff (F e)) * monPS e := by dsimp only [monPS]; ring
  rw [hrew, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff]

/-- Exact formal vanishing `evalV_BivShiftPS d F R m0 (henselRootPSFrom ...) = 0`. -/
theorem evalV_BivShiftPS_henselRootPSFrom (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (m0 : ℤ_[7])
    (h0 : evalPS (7 * m0) (dvd_mul_right 7 m0)
      (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) = 0)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) ≠ 0) :
    evalV_BivShiftPS d F R m0 (henselRootPSFrom d F R m0 h0 h1)
      (constantCoeff_henselRootPSFrom d F R m0 h0 h1) = 0 := by
  let s := henselRootPSFrom d F R m0 h0 h1
  have hs : PowerSeries.constantCoeff s = 0 := constantCoeff_henselRootPSFrom d F R m0 h0 h1
  apply PowerSeries.ext; intro n
  rw [map_zero]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    have hcc : ∀ g : PowerSeries ℤ_[7],
        PowerSeries.constantCoeff (compPS g s hs) = PowerSeries.constantCoeff g := fun g => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, compPS, coeff_compPSGen, Finset.sum_range_one,
        pow_zero, PowerSeries.coeff_one]
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    have hcc_eval : PowerSeries.constantCoeff (evalV_BivShiftPS d F R m0 s hs) =
        PowerSeries.constantCoeff (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) := by
      rw [shiftPS_evalV_PS_eq]
      simp only [evalV_BivShiftPS, Stage2.evalV, Stage2.mapV, map_sum, map_mul, map_pow,
        PowerSeries.constantCoeff_C, hcc]
    rw [hcc_eval, constantCoeff_shiftPS]; exact h0
  | succ k =>
    let sPrev : PowerSeries ℤ_[7] :=
      PowerSeries.mk fun j => if j < k + 1 then henselRootPSFromCoeff d F R m0 h1 j else 0
    have hsPrev : PowerSeries.constantCoeff sPrev = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
      simp [Nat.succ_pos k, henselRootPSFromCoeff_zero]
    have hagree : ∀ j < k + 1, PowerSeries.coeff j s = PowerSeries.coeff j sPrev := fun j hj => by
      dsimp only [s, henselRootPSFrom, sPrev]
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]; simp only [hj, ↓reduceIte]
    have hlin := coeff_evalV_BivGen_sub' d F (shiftPS m0 (diskSpec R).xPS)
      (shiftPS m0 (diskSpec R).yPS) (shiftPS m0 (diskSpec R).zPS)
      hs hsPrev (Nat.succ_pos k) hagree
    rw [← shiftPS_evalV_PS_eq] at hlin
    have hprev_k : PowerSeries.coeff (k + 1) sPrev = 0 := by simp [sPrev]
    have hs_k : PowerSeries.coeff (k + 1) s =
        -invOfToZModNeZero
          (PowerSeries.coeff 1 (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) h1 *
        PowerSeries.coeff (k + 1) (evalV_BivShiftPS d F R m0 sPrev hsPrev) := by
      dsimp only [s, henselRootPSFrom]; rw [PowerSeries.coeff_mk]
      exact henselRootPSFromCoeff_succ d F R m0 h1 k
    rw [hprev_k, sub_zero, hs_k] at hlin
    have hmul := mul_invOfToZModNeZero
      (PowerSeries.coeff 1 (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) h1
    set c1 := PowerSeries.coeff 1 (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))
    set inv1 := invOfToZModNeZero c1 h1
    set qv := PowerSeries.coeff (k + 1) (evalV_BivShiftPS d F R m0 sPrev hsPrev)
    change PowerSeries.coeff (k + 1) (evalV_BivShiftPS d F R m0 s hs) - qv = c1 * (-inv1 * qv) at hlin
    linear_combination hlin - qv * hmul

/-- Pointwise vanishing, uniqueness, and multiplicity-1 of `henselRootPSFrom` on disk `R`. -/
theorem henselRootPSFrom_spec (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (m0 : ℤ_[7])
    (h0 : evalPS (7 * m0) (dvd_mul_right 7 m0)
      (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) = 0)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) ≠ 0)
    (m : ℤ_[7]) :
    let sTilde := henselRootPSFromTilde d F R m0 h0 h1
    let mR := m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde
    let Fm := Stage2.mapV d (evalPS (7 * m) (dvd_mul_right 7 m)) F
    Stage2.evalV d Fm (diskParam R mR).1 (diskParam R mR).2.1 (diskParam R mR).2.2 = 0 ∧
    (∀ m' : ℤ_[7],
      Stage2.evalV d Fm (diskParam R m').1 (diskParam R m').2.1 (diskParam R m').2.2 = 0 →
      m' = mR) ∧
    (∀ hfQ : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) Fm ≠ 0,
      Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) Fm) hfQ
        (Stage2.ptPlace (diskParamPt R mR)) = 1) := by
  intro sTilde mR Fm
  have hvan : Stage2.evalV d Fm (diskParam R mR).1 (diskParam R mR).2.1 (diskParam R mR).2.2 = 0 := by
    have h := congrArg (evalPS (7 * m) (dvd_mul_right 7 m))
      (evalV_BivShiftPS_henselRootPSFrom d F R m0 h0 h1)
    rw [map_zero, evalV_BivShiftPS, Stage2.mapV_evalV,
      evalPS_seven_mul_compPS, evalPS_seven_mul_compPS, evalPS_seven_mul_compPS,
      evalPS_shiftPS, evalPS_shiftPS, evalPS_shiftPS] at h
    have hm_eq : m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde + m0 = mR := by
      rw [add_comm]
    change Stage2.evalV d Fm
      ((diskParam R (m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde + m0)).1)
      ((diskParam R (m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde + m0)).2.1)
      ((diskParam R (m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde + m0)).2.2) = 0 at h
    rw [hm_eq] at h
    exact h
  have hF0_red : Stage2.mapV d PadicInt.toZMod Fm =
      Stage2.mapV d PadicInt.toZMod (Stage2.mapV d PowerSeries.constantCoeff F) := by
    ext e; simp [Fm, Stage2.mapV, toZMod_evalPS]
  have hf_red : PowerSeries.map PadicInt.toZMod (evalV_PS d Fm R) =
      PowerSeries.map PadicInt.toZMod (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) := by
    unfold evalV_PS
    rw [Stage2.mapV_evalV d (PowerSeries.map PadicInt.toZMod),
      Stage2.mapV_evalV d (PowerSeries.map PadicInt.toZMod)]
    congr 1; ext e
    have he := congrFun hF0_red e
    simp only [Stage2.mapV] at he ⊢
    rw [PowerSeries.map_C, PowerSeries.map_C, he]
  have huniq : ∀ m' : ℤ_[7],
      Stage2.evalV d Fm (diskParam R m').1 (diskParam R m').2.1 (diskParam R m').2.2 = 0 →
      m' = mR := by
    intro m' hm'
    have hf0 : (7 : ℤ_[7]) ∣ PowerSeries.coeff 0 (evalV_PS d Fm R) := by
      rw [← toZMod_eq_zero_iff_dvd_seven]
      have hc := congrArg (PowerSeries.coeff 0) hf_red
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hc
      rw [hc]
      have hs0 := congrArg PadicInt.toZMod h0
      rw [toZMod_evalPS, map_zero, ← PowerSeries.coeff_zero_eq_constantCoeff] at hs0
      exact hs0
    have hf1 : PadicInt.toZMod (PowerSeries.coeff 1 (evalV_PS d Fm R)) ≠ 0 := by
      have hc := congrArg (PowerSeries.coeff 1) hf_red
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hc
      rw [hc]
      have hsh := congrArg (PowerSeries.coeff 1)
        (toZMod_shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hsh
      rwa [← hsh]
    exact (powerSeries_hensel_unique_root (evalV_PS d Fm R) hf0 hf1).unique
      (by rw [evalPS_evalV_PS]; exact hm') (by rw [evalPS_evalV_PS]; exact hvan)
  refine ⟨hvan, huniq, fun hfQ => ?_⟩
  have hpos : 0 < Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) Fm) hfQ
      (Stage2.ptPlace (diskParamPt R mR)) := by
    rw [diskParamPt, Stage2.divHom_ptPlace_pos_iff]
    have h := congrArg (algebraMap ℤ_[7] ℚ_[7]) hvan
    rw [map_zero, Stage2.mapV_evalV] at h; exact h
  by_contra hne1
  have hge2 : (1 : ℤ) < Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) Fm) hfQ
      (Stage2.ptPlace (diskParamPt R mR)) := by omega
  have hc1_0 := coeff_shiftPS_evalV_PS_zero_of_lt_divHom d Fm hfQ R mR hge2
  have hmod1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS mR (evalV_PS d Fm R))) =
      PadicInt.toZMod (PowerSeries.coeff 1
        (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) := by
    have h1a := congrArg (PowerSeries.coeff 1) (toZMod_shiftPS mR (evalV_PS d Fm R))
    have h1b := congrArg (PowerSeries.coeff 1)
      (toZMod_shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))
    have h1c := congrArg (PowerSeries.coeff 1) hf_red
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at h1a h1b h1c
    rw [h1a, h1b, h1c]
  rw [hc1_0, map_zero] at hmod1
  exact h1 hmod1.symm

/-- Coefficients of the shifted composed bidifferential pairing
`pairThirdKindAll Q1 (m0 + m * sTilde(7m)) m0 Q2 hne m 0`. -/
noncomputable def compBidiffShiftCoeff (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (m0 : ℤ_[7]) (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) (n : ℕ) : ℤ_[7] :=
  if n < 2 then 0
  else
    ∑ j ∈ Finset.range (n - 1),
      scaleDiv7Pow (j + 1) (Nat.succ_pos j)
        (intPSCoeff (compPS (shiftPS m0 (PowerSeries.coeff j (bidiffBivPS Q₁ Q₂ hne))) s hs *
          derivPS s) (n - 1 - j))

/-- **Shifted Composed Bidifferential Convergent Series**:
`pairThirdKindAll Q₁ (m0 + m * sTilde(7m)) m0 Q₂ hne m 0 = ∑' n, c n * m ^ n`
with `c 0 = c 1 = 0`, `7^2 ∣ c n` (`n ≥ 2`), `7^3 ∣ c n` (`n ≥ 3`), and exact `toZModPow 5`. -/
theorem pairThirdKindAll_shifted_compPS_series (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (m0 : ℤ_[7]) (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    let sTilde := divXPowPS 1 s (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; rwa [PowerSeries.coeff_zero_eq_constantCoeff])
    let c := compBidiffShiftCoeff Q₁ Q₂ hne m0 s hs
    (∀ m : ℤ_[7], Summable (fun n : ℕ => c n * m ^ n)) ∧
    c 0 = 0 ∧ c 1 = 0 ∧
    (∀ n : ℕ, 2 ≤ n → (7 : ℤ_[7]) ^ 2 ∣ c n) ∧
    (∀ n : ℕ, 3 ≤ n → (7 : ℤ_[7]) ^ 3 ∣ c n) ∧
    (∀ m : ℤ_[7],
      pairThirdKindAll Q₁ (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) m0 Q₂ hne m 0 =
        ∑' n : ℕ, c n * m ^ n) ∧
    (∀ m : ℤ_[7],
      let mm := PadicInt.toZModPow 5 m
      let mm0 := PadicInt.toZModPow 5 m0
      PadicInt.toZModPow 5
          (pairThirdKindAll Q₁ (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) m0 Q₂ hne m 0) =
        ModBiv4.evalDoubleInt5 (toModBiv4 (bidiffBivPS Q₁ Q₂ hne))
          (mm0 + mm * evalModSer5AtSevenMul (toModSer5 sTilde) mm) mm0 mm 0) := by
  intro sTilde c
  have hnorm_c : ∀ n : ℕ, ‖c n‖ ≤ ((n : ℝ) ^ 2) * ((7 : ℝ)⁻¹) ^ n := by
    intro n
    dsimp only [c]; unfold compBidiffShiftCoeff
    split_ifs with hn
    · simp only [norm_zero]; positivity
    · refine norm_finset_sum_le_of_forall_norm_le (by positivity) _ fun j hj => ?_
      have hjlt : j < n - 1 := Finset.mem_range.mp hj
      have h1 : ‖scaleDiv7Pow (j + 1) (Nat.succ_pos j)
          (intPSCoeff (compPS (shiftPS m0 (PowerSeries.coeff j (bidiffBivPS Q₁ Q₂ hne))) s hs *
            derivPS s) (n - 1 - j))‖ ≤
          ‖intPSCoeff (compPS (shiftPS m0 (PowerSeries.coeff j (bidiffBivPS Q₁ Q₂ hne))) s hs *
            derivPS s) (n - 1 - j)‖ * (((j + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (j + 1)) := by
        rw [norm_scaleDiv7Pow]
        have hsc := norm_scaleDiv7Pow_le_linear_geom (j + 1) (Nat.succ_pos j) 1
        rw [norm_scaleDiv7Pow, norm_one, one_mul] at hsc
        exact mul_le_mul_of_nonneg_left hsc (norm_nonneg _)
      have h2 : ‖intPSCoeff (compPS (shiftPS m0 (PowerSeries.coeff j (bidiffBivPS Q₁ Q₂ hne))) s hs *
          derivPS s) (n - 1 - j)‖ ≤
          ((n - 1 - j : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (n - 1 - j) := by
        cases hq : n - 1 - j with
        | zero => omega
        | succ r =>
          simpa [intPSCoeff] using norm_scaleDiv7Pow_le_linear_geom (r + 1) (Nat.succ_pos r) _
      have hsum_exp : (j + 1) + (n - 1 - j) = n := by omega
      have hle_j : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show j + 1 ≤ n by omega)
      have hle_q : ((n - 1 - j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n - 1 - j ≤ n by omega)
      calc ‖scaleDiv7Pow (j + 1) (Nat.succ_pos j) _‖
          ≤ (((n - 1 - j : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (n - 1 - j)) *
              (((j + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (j + 1)) :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
        _ = (((j + 1 : ℕ) : ℝ) * ((n - 1 - j : ℕ) : ℝ)) *
              (((7 : ℝ)⁻¹) ^ (j + 1) * ((7 : ℝ)⁻¹) ^ (n - 1 - j)) := by ring
        _ = (((j + 1 : ℕ) : ℝ) * ((n - 1 - j : ℕ) : ℝ)) * ((7 : ℝ)⁻¹) ^ n := by
            rw [← pow_add, hsum_exp]
        _ ≤ ((n : ℝ) * (n : ℝ)) * ((7 : ℝ)⁻¹) ^ n :=
            mul_le_mul_of_nonneg_right (mul_le_mul hle_j hle_q (by positivity) (by positivity)) (by positivity)
        _ = ((n : ℝ) ^ 2) * ((7 : ℝ)⁻¹) ^ n := by rw [sq]
  have hsumm : ∀ m : ℤ_[7], Summable (fun n : ℕ => c n * m ^ n) := fun m => by
    have hmaj : Summable (fun n : ℕ => ((4 : ℝ) / 7) ^ n) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    have hsq_sum : Summable (fun n : ℕ => ((n : ℝ) ^ 2) * ((7 : ℝ)⁻¹) ^ n) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hmaj
      have h2n : (n : ℝ) ≤ 2 ^ n := by
        induction n with
        | zero => norm_num
        | succ k ih =>
          have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          push_cast; rw [pow_succ]; linarith
      have hsq : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := by
        calc (n : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := by nlinarith
          _ = ((2 : ℝ) ^ 2) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
          _ = (4 : ℝ) ^ n := by norm_num
      calc ((n : ℝ) ^ 2) * ((7 : ℝ)⁻¹) ^ n
          ≤ (4 : ℝ) ^ n * ((7 : ℝ)⁻¹) ^ n := mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = ((4 : ℝ) / 7) ^ n := by rw [← mul_pow]; ring_nf
    refine Summable.of_norm_bounded hsq_sum fun n => ?_
    rw [norm_mul, norm_pow]
    calc ‖c n‖ * ‖m‖ ^ n ≤ (((n : ℝ) ^ 2) * ((7 : ℝ)⁻¹) ^ n) * 1 :=
          mul_le_mul (hnorm_c n) (pow_le_one₀ (norm_nonneg m) (PadicInt.norm_le_one m))
            (by positivity) (by positivity)
      _ = ((n : ℝ) ^ 2) * ((7 : ℝ)⁻¹) ^ n := mul_one _
  have hc2 : ∀ n : ℕ, 2 ≤ n → (7 : ℤ_[7]) ^ 2 ∣ c n := by
    intro n hn
    dsimp only [c]; unfold compBidiffShiftCoeff
    simp only [not_lt_of_ge hn, ↓reduceIte]
    refine Finset.dvd_sum fun j hj => ?_
    have hjlt : j < n - 1 := Finset.mem_range.mp hj
    rcases seven_dvd_intPSCoeff _ (n - 1 - j) with ⟨x, hx⟩
    rw [hx, scaleDiv7Pow_mul_left]
    rcases seven_pow_dvd_scaleDiv7Pow (k := j + 1) (N := 1) (Nat.succ_pos j) (by omega)
        (by omega) x with ⟨y, hy⟩
    rw [hy, pow_one]; exact ⟨y, by ring⟩
  have hc3 : ∀ n : ℕ, 3 ≤ n → (7 : ℤ_[7]) ^ 3 ∣ c n := by
    intro n hn
    dsimp only [c]; unfold compBidiffShiftCoeff
    simp only [not_lt_of_ge (show 2 ≤ n by omega), ↓reduceIte]
    refine Finset.dvd_sum fun j hj => ?_
    have hjlt : j < n - 1 := Finset.mem_range.mp hj
    by_cases hj0 : j = 0
    · subst hj0
      rcases seven_sq_dvd_intPSCoeff_ge_two _ (show 2 ≤ n - 1 - 0 by omega) with ⟨x, hx⟩
      rw [hx, scaleDiv7Pow_mul_left]
      rcases seven_pow_dvd_scaleDiv7Pow (k := 1) (N := 1) (by omega) (by omega) (by omega) x with ⟨y, hy⟩
      rw [hy, pow_one]; exact ⟨y, by ring⟩
    · rcases seven_dvd_intPSCoeff _ (n - 1 - j) with ⟨x, hx⟩
      rw [hx, scaleDiv7Pow_mul_left]
      rcases seven_pow_dvd_scaleDiv7Pow (k := j + 1) (N := 2) (Nat.succ_pos j) (by omega)
          (by omega) x with ⟨y, hy⟩
      rw [hy]; exact ⟨y, by ring⟩
  refine ⟨hsumm, by simp [c, compBidiffShiftCoeff], by simp [c, compBidiffShiftCoeff], hc2, hc3, ?_, ?_⟩
  · intro m
    set ms := m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde
    let hRow : ℕ → PowerSeries ℤ_[7] := fun j =>
      compPS (shiftPS m0 (PowerSeries.coeff j (bidiffBivPS Q₁ Q₂ hne))) s hs * derivPS s
    have hL_eq : pairThirdKindAll Q₁ ms m0 Q₂ hne m 0 =
        intPS (PowerSeries.mk fun j => intPS (hRow j) m) m := by
      rw [pairThirdKindAll_eq_doubleIntBidiff, doubleIntBidiff_symm]
      unfold doubleIntBidiff; dsimp only
      rw [intPS_zero, sub_zero]
      congr 1; apply PowerSeries.ext; intro j
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have hrow_eq : (PowerSeries.mk fun i => bidiffCoeff Q₂ Q₁ hne.symm j i) =
          PowerSeries.coeff j (bidiffBivPS Q₁ Q₂ hne) := by
        apply PowerSeries.ext; intro i
        rw [PowerSeries.coeff_mk, bidiffCoeff_symm Q₂ Q₁ hne.symm j i, bidiffCoeff]
      rw [hrow_eq]
      exact intPS_shifted_compPS_eq (PowerSeries.coeff j (bidiffBivPS Q₁ Q₂ hne)) s hs m0 m
    rw [hL_eq, ← PadicInt.ext_of_toZModPow]
    intro N
    set M : ℕ := 2 * N + 2
    let T : ℕ × ℕ → ℤ_[7] := fun p =>
      scaleDiv7Pow (p.1 + 1) (Nat.succ_pos p.1) (intPSCoeff (hRow p.1) (p.2 + 1)) * m ^ (p.1 + p.2 + 2)
    have hT_zero_of_ge : ∀ j a : ℕ, (2 * N ≤ j + 1 ∨ 2 * N ≤ a + 1) →
        (7 : ℤ_[7]) ^ N ∣ T (j, a) := by
      intro j a hja
      rcases hja with hj | ha
      · exact dvd_mul_of_dvd_left (seven_pow_dvd_scaleDiv7Pow_of_two_mul (Nat.succ_pos j) hj _) _
      · rcases seven_pow_dvd_scaleDiv7Pow_of_two_mul (Nat.succ_pos a) ha
          (PowerSeries.coeff a (hRow j)) with ⟨x, hx⟩
        change (7 : ℤ_[7]) ^ N ∣ scaleDiv7Pow (j + 1) (Nat.succ_pos j)
          (scaleDiv7Pow (a + 1) (Nat.succ_pos a) _) * _
        rw [hx, scaleDiv7Pow_mul_left]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hLHS : PadicInt.toZModPow N (intPS (PowerSeries.mk fun j => intPS (hRow j) m) m) =
        ∑ p ∈ Finset.range M ×ˢ Finset.range M, PadicInt.toZModPow N (T p) := by
      let outerPS : PowerSeries ℤ_[7] := PowerSeries.mk fun j => intPS (hRow j) m
      change PadicInt.toZModPow N (intPS outerPS m) = _
      unfold intPS
      rw [← (summable_intPS_term outerPS m).sum_add_tsum_nat_add (M + 1), map_add, map_sum]
      have htailL : (7 : ℤ_[7]) ^ N ∣ ∑' n : ℕ,
          intPSCoeff outerPS (n + (M + 1)) * m ^ (n + (M + 1)) := by
        rw [← norm_le_seven_neg_pow_iff_dvd]
        refine norm_tsum_le_of_forall_norm_le (by positivity)
          ((summable_nat_add_iff (M + 1)).mpr (summable_intPS_term outerPS m)) fun n => ?_
        rw [norm_le_seven_neg_pow_iff_dvd]
        exact dvd_mul_of_dvd_left (seven_pow_dvd_scaleDiv7Pow_of_two_mul (Nat.succ_pos _)
          (show 2 * N ≤ n + (M + 1) by dsimp only [M]; omega) _) _
      rw [(toZModPow_eq_zero_iff_dvd_seven_pow N _).mpr htailL, add_zero, Finset.sum_range_succ']
      simp only [zero_mul, map_zero, add_zero, intPSCoeff, outerPS, PowerSeries.coeff_mk]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hinner : intPS (hRow j) m =
          (∑ a ∈ Finset.range M, intPSCoeff (hRow j) (a + 1) * m ^ (a + 1)) +
          ∑' a : ℕ, intPSCoeff (hRow j) (a + (M + 1)) * m ^ (a + (M + 1)) := by
        unfold intPS
        rw [← (summable_intPS_term (hRow j) m).sum_add_tsum_nat_add (M + 1), Finset.sum_range_succ']
        simp [intPSCoeff_zero]
      have htail_in : (7 : ℤ_[7]) ^ N ∣
          ∑' a : ℕ, intPSCoeff (hRow j) (a + (M + 1)) * m ^ (a + (M + 1)) := by
        rw [← norm_le_seven_neg_pow_iff_dvd]
        refine norm_tsum_le_of_forall_norm_le (by positivity)
          ((summable_nat_add_iff (M + 1)).mpr (summable_intPS_term (hRow j) m)) fun a => ?_
        rw [norm_le_seven_neg_pow_iff_dvd]
        exact dvd_mul_of_dvd_left (seven_pow_dvd_scaleDiv7Pow_of_two_mul (Nat.succ_pos _)
          (show 2 * N ≤ a + (M + 1) by dsimp only [M]; omega) _) _
      rcases htail_in with ⟨q, hq⟩
      rw [hinner, hq, scaleDiv7Pow_add, scaleDiv7Pow_mul_left, add_mul, map_add, map_mul, map_mul,
        map_mul, (toZModPow_eq_zero_iff_dvd_seven_pow N _).mpr dvd_rfl, zero_mul, zero_mul, add_zero]
      have hsc_sum : ∀ (S : Finset ℕ) (g : ℕ → ℤ_[7]),
          scaleDiv7Pow (j + 1) (Nat.succ_pos j) (∑ a ∈ S, g a) =
            ∑ a ∈ S, scaleDiv7Pow (j + 1) (Nat.succ_pos j) (g a) := fun S g => by
        induction S using Finset.cons_induction with
        | empty => simp [scaleDiv7Pow_zero]
        | cons a S ha ih => rw [Finset.sum_cons, Finset.sum_cons, scaleDiv7Pow_add, ih]
      rw [hsc_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← map_mul]; congr 1; dsimp only [T]
      rw [mul_comm (intPSCoeff (hRow j) (a + 1)) (m ^ (a + 1)), scaleDiv7Pow_mul_left,
        show j + a + 2 = (a + 1) + (j + 1) by omega, pow_add]; ring
    have hRHS : PadicInt.toZModPow N (∑' n : ℕ, c n * m ^ n) =
        ∑ p ∈ Finset.range M ×ˢ Finset.range M, PadicInt.toZModPow N (T p) := by
      rw [← (hsumm m).sum_add_tsum_nat_add (2 * M + 1), map_add, map_sum]
      have htailR : (7 : ℤ_[7]) ^ N ∣ ∑' n : ℕ, c (n + (2 * M + 1)) * m ^ (n + (2 * M + 1)) := by
        rw [← norm_le_seven_neg_pow_iff_dvd]
        refine norm_tsum_le_of_forall_norm_le (by positivity)
          ((summable_nat_add_iff (2 * M + 1)).mpr (hsumm m)) fun n => ?_
        rw [norm_le_seven_neg_pow_iff_dvd]
        refine dvd_mul_of_dvd_left ?_ _
        dsimp only [c]; unfold compBidiffShiftCoeff
        simp only [show ¬ n + (2 * M + 1) < 2 by omega, ↓reduceIte]
        refine Finset.dvd_sum fun j hj => ?_
        have hjlt : j < n + (2 * M + 1) - 1 := Finset.mem_range.mp hj
        by_cases hjN : 2 * N ≤ j + 1
        · exact seven_pow_dvd_scaleDiv7Pow_of_two_mul (Nat.succ_pos j) hjN _
        · have hqN : 2 * N ≤ n + (2 * M + 1) - 1 - j := by omega
          cases hq : n + (2 * M + 1) - 1 - j with
          | zero => rw [hq] at hqN; omega
          | succ a =>
            rw [hq] at hqN
            rcases seven_pow_dvd_scaleDiv7Pow_of_two_mul (Nat.succ_pos a) hqN
              (PowerSeries.coeff a (hRow j)) with ⟨x, hx⟩
            change (7 : ℤ_[7]) ^ N ∣ scaleDiv7Pow (j + 1) (Nat.succ_pos j)
              (scaleDiv7Pow (a + 1) (Nat.succ_pos a) _)
            rw [hx, scaleDiv7Pow_mul_left]; exact dvd_mul_right _ _
      rw [(toZModPow_eq_zero_iff_dvd_seven_pow N _).mpr htailR, add_zero]
      have hsum_n : ∑ n ∈ Finset.range (2 * M + 1), PadicInt.toZModPow N (c n * m ^ n) =
          ∑ n ∈ (Finset.range (2 * M + 1)).filter (fun n => 2 ≤ n),
            ∑ j ∈ Finset.range (n - 1), PadicInt.toZModPow N (T (j, n - 2 - j)) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * M + 1)) (fun n => 2 ≤ n)]
        have h0 : ∑ n ∈ (Finset.range (2 * M + 1)).filter (fun n => ¬ 2 ≤ n),
            PadicInt.toZModPow N (c n * m ^ n) = 0 :=
          Finset.sum_eq_zero fun n hn => by
            have hlt : n < 2 := by have := (Finset.mem_filter.mp hn).2; omega
            simp [c, compBidiffShiftCoeff, hlt]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn2 : 2 ≤ n := (Finset.mem_filter.mp hn).2
        simp only [c, compBidiffShiftCoeff, not_lt_of_ge hn2, ↓reduceIte, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < n - 1 := Finset.mem_range.mp hj
        congr 1; dsimp only [T, hRow]
        rw [show n - 2 - j + 1 = n - 1 - j by omega, show j + (n - 2 - j) + 2 = n by omega]
      rw [hsum_n]
      let Sbig : Finset (ℕ × ℕ) :=
        ((Finset.range (2 * M + 1)).filter (fun n => 2 ≤ n)).biUnion fun n =>
          (Finset.range (n - 1)).image fun j => (j, n - 2 - j)
      have hSbig_eq : ∑ n ∈ (Finset.range (2 * M + 1)).filter (fun n => 2 ≤ n),
            ∑ j ∈ Finset.range (n - 1), PadicInt.toZModPow N (T (j, n - 2 - j)) =
          ∑ p ∈ Sbig, PadicInt.toZModPow N (T p) := by
        symm; rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_image (fun x _ y _ hxy => congrArg Prod.fst hxy)]
        · intro n1 hn1 n2 hn2 hne12
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.mem_image] at hp1 hp2
          rcases hp1 with ⟨j1, hj1, rfl⟩; rcases hp2 with ⟨j2, hj2, heq⟩
          have := congrArg Prod.fst heq; have := congrArg Prod.snd heq
          have := (Finset.mem_filter.mp hn1).2; have := (Finset.mem_filter.mp hn2).2
          have := Finset.mem_range.mp hj1; have := Finset.mem_range.mp hj2
          omega
      rw [hSbig_eq]
      have hsub : Finset.range M ×ˢ Finset.range M ⊆ Sbig := by
        intro p hp; rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [Finset.mem_range] at hp1 hp2
        simp only [Sbig, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        exact ⟨p.1 + p.2 + 2, ⟨by omega, by omega⟩, p.1, by omega, Prod.ext rfl (by omega)⟩
      symm
      refine Finset.sum_subset hsub fun p hpS hpnot => ?_
      simp only [Sbig, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hpS
      rcases hpS with ⟨n, ⟨_, _⟩, j, _, rfl⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at hpnot
      exact (toZModPow_eq_zero_iff_dvd_seven_pow N _).mpr (hT_zero_of_ge j (n - 2 - j) (by omega))
    rw [hLHS, hRHS]
  · intro m mm mm0
    rw [pairThirdKindAll_eq_doubleIntBidiff, toZModPow5_doubleIntBidiff, map_add, map_mul, map_zero,
      toZModPow5_evalPS_seven_mul]

/-! ## Section 5: Universal Moving-Cubic (`chow_moving_v3`) & Tangent-Residual Engines -/

private lemma mapV_Q7_ne_zero_of_toZMod_ne_zero' {d : ℕ} {g : Stage2.V d ℤ_[7]}
    (hg7 : Stage2.mapV d PadicInt.toZMod g ≠ 0) :
    Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g ≠ 0 := fun h0 => by
  apply hg7; ext e
  have he := congrFun h0 e
  simp only [Stage2.mapV, Pi.zero_apply] at he ⊢
  rw [PadicInt.coe_eq_zero.mp he, map_zero]

private lemma mapV_sum' {R S : Type*} [CommRing R] [CommRing S] {ι : Type*}
    (d : ℕ) (φ : R →+* S) (s : Finset ι) (f : ι → Stage2.V d R) :
    Stage2.mapV d φ (∑ i ∈ s, f i) = ∑ i ∈ s, Stage2.mapV d φ (f i) := by
  ext m; simp [Stage2.mapV, map_sum]

/-- Extracted `v_A(w) ∈ PowerSeries ℤ_[7][w] / (P_w)` after cancelling `T^r` from `D_disc` and `R_v`. -/
noncomputable def chowVA {d : ℕ} (r : ℕ) (Pw Qv : Fin d → PowerSeries ℤ_[7])
    (hD_lt : ∀ k < r, PowerSeries.coeff k (quotMulMat Pw (quotDeriv Pw)).det = 0)
    (hD_unit : PadicInt.toZMod (PowerSeries.coeff r (quotMulMat Pw (quotDeriv Pw)).det) ≠ 0)
    (hR_lt : ∀ i : Fin d, ∀ k < r, PowerSeries.coeff k (quotAdj Pw (quotDeriv Pw) Qv i) = 0) :
    Fin d → PowerSeries ℤ_[7] :=
  let u_disc := divXPowPS r (quotMulMat Pw (quotDeriv Pw)).det hD_lt
  have hu_cc : PadicInt.toZMod (PowerSeries.constantCoeff u_disc) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact hD_unit
  fun i => invUnitPS u_disc hu_cc * divXPowPS r (quotAdj Pw (quotDeriv Pw) Qv i) (hR_lt i)

/-- The `d × d` evaluation matrix of `b : Fin d → V 3 ℤ_[7]` in `PowerSeries ℤ_[7][w] / (P_w)`. -/
noncomputable def chowEvalMat {d : ℕ} (lam : ℤ) (Pw vA : Fin d → PowerSeries ℤ_[7])
    (b : Fin d → Stage2.V 3 ℤ_[7]) : Matrix (Fin d) (Fin d) (PowerSeries ℤ_[7]) :=
  let xQ := quotOne - quotW + PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) • vA
  let yQ := quotW - PowerSeries.C (lam : ℤ_[7]) • vA
  Matrix.of fun i j => evalV3_quot Pw (Stage2.mapV 3 PowerSeries.C (b j)) xQ yQ vA i

/-- The solved moving cubic family `fA(T) = e0 + ∑ β_s(T) • b_s ∈ V 3 (PowerSeries ℤ_[7])`. -/
noncomputable def chowMovingF {d : ℕ} (lam : ℤ) (Pw vA : Fin d → PowerSeries ℤ_[7])
    (e0 : Stage2.V 3 ℤ_[7]) (b : Fin d → Stage2.V 3 ℤ_[7])
    (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat lam Pw vA b).det) ≠ 0) :
    Stage2.V 3 (PowerSeries ℤ_[7]) :=
  let xQ := quotOne - quotW + PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) • vA
  let yQ := quotW - PowerSeries.C (lam : ℤ_[7]) • vA
  let rhs : Fin d → PowerSeries ℤ_[7] :=
    fun i => -evalV3_quot Pw (Stage2.mapV 3 PowerSeries.C e0) xQ yQ vA i
  let beta := solveMatPS (chowEvalMat lam Pw vA b) hM_det rhs
  Stage2.mapV 3 PowerSeries.C e0 + ∑ s : Fin d, beta s • Stage2.mapV 3 PowerSeries.C (b s)

/-- **Universal Chow-Form Moving-Cubic Theorem (`chow_moving_v3`)**:
For ANY moving effective divisor `D_mov(m)` of degree `d ∈ {2, 3, 4}` whose Chow form gives
`(Pw, Qv)` with `D_disc = T^r * u_disc` (`u_disc(0) ≢ 0 mod 7`) and `T^r ∣ Rv`, and ANY fixed
rational divisor `R_eff` of degree `9 - d` with basis `e0, b_0..b_{d-1} ∈ homSpace 3 R_eff`:
`fA := chowMovingF lam Pw vA e0 b hM_det` satisfies for EVERY `m : ℤ_[7]` (`r = 0 ∨ m ≠ 0`):
`divHom 3 (fA(7m)) = R_eff + D_mov m + ∑_{j : Fin 3} [B3 j (m0 j + m * sTilde_j(7m))]`! -/
theorem chow_moving_v3 {d : ℕ} (_hd9 : d ≤ 9) (r : ℕ) (lam : ℤ)
    (R_eff : Stage2.Div ℚ_[7]) (hR_deg : Stage2.degDiv R_eff = 9 - d)
    (e0 : Stage2.V 3 ℤ_[7]) (b : Fin d → Stage2.V 3 ℤ_[7])
    (he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) e0 ∈ Stage2.homSpace 3 R_eff)
    (hb_R : ∀ s : Fin d, Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (b s) ∈ Stage2.homSpace 3 R_eff)
    (Pw vA : Fin d → PowerSeries ℤ_[7])
    (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat lam Pw vA b).det) ≠ 0)
    (B3 : Fin 3 → Disk11) (hB3_inj : Function.Injective B3) (m0 : Fin 3 → ℤ_[7])
    (hq0_mod7 : Stage2.mapV 3 PadicInt.toZMod
      (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF lam Pw vA e0 b hM_det)) ≠ 0)
    (hB3_van : ∀ j : Fin 3,
      evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j))
        (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF lam Pw vA e0 b hM_det)) (B3 j)) = 0)
    (hB3_simp : ∀ j : Fin 3,
      PadicInt.toZMod (PowerSeries.coeff 1
        (shiftPS (m0 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff
          (chowMovingF lam Pw vA e0 b hM_det)) (B3 j)))) ≠ 0)
    (D_mov : ℤ_[7] → Stage2.Div ℚ_[7])
    (hD_deg : ∀ m : ℤ_[7], (r = 0 ∨ m ≠ 0) → Stage2.degDiv (D_mov m) = d)
    (hD_le : ∀ m : ℤ_[7], (r = 0 ∨ m ≠ 0) →
      let ev := evalPS (7 * m) (dvd_mul_right 7 m)
      let φQ := algebraMap ℤ_[7] ℚ_[7]
      let xQ := quotOne - quotW + PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) • vA
      let yQ := quotW - PowerSeries.C (lam : ℤ_[7]) • vA
      ∀ (f : Stage2.V 3 ℤ_[7]) (hfQ : Stage2.mapV 3 φQ f ≠ 0),
        evalV3_quot (ev ∘ Pw) f (ev ∘ xQ) (ev ∘ yQ) (ev ∘ vA) = 0 →
        D_mov m ≤ Stage2.divHom 3 (Stage2.mapV 3 φQ f) hfQ)
    (hR_disj_D : ∀ m : ℤ_[7], (r = 0 ∨ m ≠ 0) → Disjoint R_eff.support (D_mov m).support)
    (hR_disj_B : ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (B3 j) m') ∉ R_eff.support)
    (hD_disj_B : ∀ m : ℤ_[7], (r = 0 ∨ m ≠ 0) → ∀ (j : Fin 3) (m' : ℤ_[7]),
      Stage2.ptPlace (diskParamPt (B3 j) m') ∉ (D_mov m).support) :
    let fA := chowMovingF lam Pw vA e0 b hM_det
    let sTilde : Fin 3 → PowerSeries ℤ_[7] := fun j =>
      henselRootPSFromTilde 3 fA (B3 j) (m0 j) (hB3_van j) (hB3_simp j)
    ∀ m : ℤ_[7], (r = 0 ∨ m ≠ 0) →
      let fAm := Stage2.mapV 3 (evalPS (7 * m) (dvd_mul_right 7 m)) fA
      let fAmQ := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fAm
      ∃ hfAmQ : fAmQ ≠ 0,
        Stage2.divHom 3 fAmQ hfAmQ =
          R_eff + D_mov m +
            ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j)
              (m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (sTilde j)))) (1 : ℤ) := by
  intro fA sTilde m hm
  let ev := evalPS (7 * m) (dvd_mul_right 7 m)
  let φQ := algebraMap ℤ_[7] ℚ_[7]
  let xQ := quotOne - quotW + PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) • vA
  let yQ := quotW - PowerSeries.C (lam : ℤ_[7]) • vA
  let rhs : Fin d → PowerSeries ℤ_[7] :=
    fun i => -evalV3_quot Pw (Stage2.mapV 3 PowerSeries.C e0) xQ yQ vA i
  let beta := solveMatPS (chowEvalMat lam Pw vA b) hM_det rhs
  let fAm := Stage2.mapV 3 ev fA
  let fAmQ := Stage2.mapV 3 φQ fAm
  have hmod7 : Stage2.mapV 3 PadicInt.toZMod fAm =
      Stage2.mapV 3 PadicInt.toZMod (Stage2.mapV 3 PowerSeries.constantCoeff fA) := by
    ext e; simp [fAm, Stage2.mapV, ev, toZMod_evalPS]
  have hfAmQ : fAmQ ≠ 0 := mapV_Q7_ne_zero_of_toZMod_ne_zero' (by rw [hmod7]; exact hq0_mod7)
  refine ⟨hfAmQ, ?_⟩
  have hR_le : R_eff ≤ Stage2.divHom 3 fAmQ hfAmQ := by
    have hmem : fAmQ ∈ Stage2.homSpace 3 R_eff := by
      have hfAm_eq : fAm = e0 + ∑ s : Fin d, ev (beta s) • b s := by
        ext e; simp [fAm, fA, chowMovingF, beta, rhs, xQ, yQ, Stage2.mapV, ev, map_add, map_sum, evalPS_C]
      change Stage2.mapV 3 φQ fAm ∈ Stage2.homSpace 3 R_eff
      rw [hfAm_eq, Stage2.mapV_add, mapV_sum']
      refine Submodule.add_mem _ he0_R (Submodule.sum_mem _ fun s _ => ?_)
      rw [Stage2.mapV_smul]; exact Submodule.smul_mem _ _ (hb_R s)
    exact hmem hfAmQ
  have hvan_PS : evalV3_quot Pw fA xQ yQ vA = 0 := by
    have hlin : ∀ (u1 u2 : Stage2.V 3 (PowerSeries ℤ_[7])),
        evalV3_quot Pw (u1 + u2) xQ yQ vA =
          evalV3_quot Pw u1 xQ yQ vA + evalV3_quot Pw u2 xQ yQ vA := fun u1 u2 => by
      funext i; simp only [evalV3_quot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hsm : ∀ (c : PowerSeries ℤ_[7]) (u : Stage2.V 3 (PowerSeries ℤ_[7])),
        evalV3_quot Pw (c • u) xQ yQ vA = c • evalV3_quot Pw u xQ yQ vA := fun c u => by
      funext i; simp only [evalV3_quot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    have hsum : ∀ (S : Finset (Fin d)) (g : Fin d → Stage2.V 3 (PowerSeries ℤ_[7])),
        evalV3_quot Pw (∑ s ∈ S, g s) xQ yQ vA = ∑ s ∈ S, evalV3_quot Pw (g s) xQ yQ vA := by
      intro S g
      induction S using Finset.induction_on with
      | empty => funext i; simp [evalV3_quot]
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin, ih]
    rw [show fA = Stage2.mapV 3 PowerSeries.C e0 +
        ∑ s : Fin d, beta s • Stage2.mapV 3 PowerSeries.C (b s) from rfl, hlin, hsum]
    funext i
    have hsol := congrFun (mulVec_solveMatPS (chowEvalMat lam Pw vA b) hM_det rhs) i
    simp only [Matrix.mulVec, dotProduct, chowEvalMat, Matrix.of_apply, rhs, Pi.add_apply,
      Finset.sum_apply, Pi.zero_apply] at hsol ⊢
    simp_rw [hsm, Pi.smul_apply, smul_eq_mul]
    have hswap : ∑ s : Fin d, beta s * evalV3_quot Pw (Stage2.mapV 3 PowerSeries.C (b s)) xQ yQ vA i =
        ∑ s : Fin d, evalV3_quot Pw (Stage2.mapV 3 PowerSeries.C (b s)) xQ yQ vA i * beta s :=
      Finset.sum_congr rfl fun s _ => mul_comm _ _
    rw [hswap]
    dsimp only [beta, xQ, yQ, chowEvalMat, rhs] at hsol ⊢
    linear_combination hsol
  have hD_le' : D_mov m ≤ Stage2.divHom 3 fAmQ hfAmQ := by
    refine hD_le m hm fAm hfAmQ ?_
    have h := congrArg (fun g : Fin d → PowerSeries ℤ_[7] => fun i => ev (g i)) hvan_PS
    rw [map_evalV3_quot ev Pw fA xQ yQ vA] at h
    exact h.trans (by funext i; simp)
  let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * ev (sTilde j)
  have hB_one : ∀ j : Fin 3, Stage2.divHom 3 fAmQ hfAmQ (Stage2.ptPlace (diskParamPt (B3 j) (mB j))) = 1 :=
    fun j => (henselRootPSFrom_spec 3 fA (B3 j) (m0 j) (hB3_van j) (hB3_simp j) m).2.2 hfAmQ
  have hB_inj : Function.Injective (fun j : Fin 3 => Stage2.ptPlace (diskParamPt (B3 j) (mB j))) := by
    intro j1 j2 hij
    exact hB3_inj (ptPlace_diskParamPt_inj hij).1
  let RHS := R_eff + D_mov m +
    ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j) (mB j))) (1 : ℤ)
  have hRHS_le : RHS ≤ Stage2.divHom 3 fAmQ hfAmQ := by
    intro pl
    simp only [RHS, Finsupp.add_apply, Finset.sum_apply']
    by_cases hR : pl ∈ R_eff.support
    · have hD0 : D_mov m pl = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp (hR_disj_D m hm) hR)
      have hB0 : ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j) (mB j))) (1 : ℤ) pl = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hne : Stage2.ptPlace (diskParamPt (B3 j) (mB j)) ≠ pl := fun h => hR_disj_B j (mB j) (h ▸ hR)
          simp [hne]
      rw [hD0, hB0, add_zero, add_zero]; exact hR_le pl
    · have hR0 : R_eff pl = 0 := Finsupp.notMem_support_iff.mp hR
      by_cases hD : pl ∈ (D_mov m).support
      · have hB0 : ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j) (mB j))) (1 : ℤ) pl = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hne : Stage2.ptPlace (diskParamPt (B3 j) (mB j)) ≠ pl :=
              fun h => hD_disj_B m hm j (mB j) (h ▸ hD)
            simp [hne]
        rw [hR0, zero_add, hB0, add_zero]; exact hD_le' pl
      · have hD0 : D_mov m pl = 0 := Finsupp.notMem_support_iff.mp hD
        rw [hR0, hD0, add_zero, zero_add]
        by_cases hB : ∃ j : Fin 3, Stage2.ptPlace (diskParamPt (B3 j) (mB j)) = pl
        · rcases hB with ⟨j, rfl⟩
          rw [Finset.sum_eq_single j]
          · simp only [Finsupp.single_eq_same]; rw [hB_one j]
          · intro k _ hkj
            have hne : Stage2.ptPlace (diskParamPt (B3 k) (mB k)) ≠ Stage2.ptPlace (diskParamPt (B3 j) (mB j)) :=
              fun h => hkj (hB_inj h)
            simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ j) hnot
        · push Not at hB
          rw [Finset.sum_eq_zero fun j _ => by simp [hB j]]
          exact Stage2.divHom_nonneg 3 fAmQ hfAmQ pl
  have hdeg_eq : Stage2.degDiv RHS = Stage2.degDiv (Stage2.divHom 3 fAmQ hfAmQ) := by
    rw [Stage2.degDiv_divHom]
    simp only [RHS, map_add, map_sum, Stage2.degDiv_single, Stage2.placeDeg_ptPlace, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hR_deg, hD_deg m hm]
    omega
  exact (Stage2.eq_of_le_of_degDiv_eq hRHS_le hdeg_eq).symm

/-! ### Tangent Line & Tangent Residual Moving-Line Engine -/

/-- Tangent line `L_tan(x, y, z) = Q_X(x,y,z) X + Q_Y(x,y,z) Y + Q_Z(x,y,z) Z` in `V 1 R`. -/
def tanLineCoordsV1 {R : Type*} [CommRing R] (x y z : R) : Stage2.V 1 R :=
  Stage2.linFormV1 (qfDx x y z) (qfDy x y z) (qfDz x y z)

/-- Exact evaluation `L_tan(P)(P_0) = Q_X(P)` (cancelling `Q_X` in `ψ₁` identically!). -/
theorem evalV_tanLineCoordsV1_P0 {R : Type*} [CommRing R] (x y z : R) :
    Stage2.evalV 1 (tanLineCoordsV1 x y z) 1 0 0 = qfDx x y z := by
  have hQ0 : qfPoly (1 : R) 0 0 = 0 := by unfold qfPoly; ring
  rw [tanLineCoordsV1, Stage2.evalV_linFormV1 _ _ _ 1 0 0 hQ0]; ring

/-- Secant line `L_sec(A, P)` through two points `A = (ax, ay, az)` and `P = (px, py, pz)` via cross product. -/
def secLineV1 {R : Type*} [CommRing R] (ax ay az px py pz : R) : Stage2.V 1 R :=
  Stage2.linFormV1 (ay * pz - az * py) (az * px - ax * pz) (ax * py - ay * px)

lemma evalV_secLineV1_left {R : Type*} [CommRing R] {ax ay az px py pz : R}
    (hQA : qfPoly ax ay az = 0) :
    Stage2.evalV 1 (secLineV1 ax ay az px py pz) ax ay az = 0 := by
  rw [secLineV1, Stage2.evalV_linFormV1 _ _ _ ax ay az hQA]; ring

lemma evalV_secLineV1_right {R : Type*} [CommRing R] {ax ay az px py pz : R}
    (hQP : qfPoly px py pz = 0) :
    Stage2.evalV 1 (secLineV1 ax ay az px py pz) px py pz = 0 := by
  rw [secLineV1, Stage2.evalV_linFormV1 _ _ _ px py pz hQP]; ring

/-- Exact 2-point splitting of the tangent residual divisor (`P2` case):
if `L_tan(P_m)` vanishes simply at `S1(m_1)` and `S2(m_2)` in 2 distinct disks `S1, S2 ≠ Q`,
then `divHom 1 (L_tan(P_m)) = 2 • [P_m] + [S1(m_1)] + [S2(m_2)]`. -/
theorem tanLine_div_eq_two_pts {Q S1 S2 : Disk11} (hS1Q : S1 ≠ Q) (hS2Q : S2 ≠ Q) (hS12 : S1 ≠ S2)
    {m m1 m2 : ℤ_[7]}
    {L : Stage2.V 1 ℚ_[7]} (hL : L ≠ 0)
    (hordQ : (2 : ℤ) ≤ Stage2.divHom 1 L hL (Stage2.ptPlace (diskParamPt Q m)))
    (hord1 : (1 : ℤ) ≤ Stage2.divHom 1 L hL (Stage2.ptPlace (diskParamPt S1 m1)))
    (hord2 : (1 : ℤ) ≤ Stage2.divHom 1 L hL (Stage2.ptPlace (diskParamPt S2 m2))) :
    Stage2.divHom 1 L hL =
      (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) (1 : ℤ) +
      Finsupp.single (Stage2.ptPlace (diskParamPt S1 m1)) (1 : ℤ) +
      Finsupp.single (Stage2.ptPlace (diskParamPt S2 m2)) (1 : ℤ) := by
  have hp1Q : Stage2.ptPlace (diskParamPt S1 m1) ≠ Stage2.ptPlace (diskParamPt Q m) :=
    fun h => hS1Q (ptPlace_diskParamPt_inj h).1
  have hp2Q : Stage2.ptPlace (diskParamPt S2 m2) ≠ Stage2.ptPlace (diskParamPt Q m) :=
    fun h => hS2Q (ptPlace_diskParamPt_inj h).1
  have hp12 : Stage2.ptPlace (diskParamPt S1 m1) ≠ Stage2.ptPlace (diskParamPt S2 m2) :=
    fun h => hS12 (ptPlace_diskParamPt_inj h).1
  let RHS : Stage2.Div ℚ_[7] :=
    (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) (1 : ℤ) +
    Finsupp.single (Stage2.ptPlace (diskParamPt S1 m1)) (1 : ℤ) +
    Finsupp.single (Stage2.ptPlace (diskParamPt S2 m2)) (1 : ℤ)
  have hle : RHS ≤ Stage2.divHom 1 L hL := by
    intro pl
    simp only [RHS, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases hq : Stage2.ptPlace (diskParamPt Q m) = pl
    · subst hq; simp [hp1Q, hp2Q]; exact hordQ
    · by_cases h1 : Stage2.ptPlace (diskParamPt S1 m1) = pl
      · subst h1; simp [hq, hp12.symm]; exact hord1
      · by_cases h2 : Stage2.ptPlace (diskParamPt S2 m2) = pl
        · subst h2; simp [hq, h1]; exact hord2
        · simp [hq, h1, h2]; exact Stage2.divHom_nonneg 1 L hL pl
  have hdeg : Stage2.degDiv RHS = Stage2.degDiv (Stage2.divHom 1 L hL) := by
    rw [Stage2.degDiv_divHom]
    simp [RHS, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
  exact (Stage2.eq_of_le_of_degDiv_eq hle hdeg).symm

/-- Exact 4-point splitting of a secant line `L_A(P_m)` through `A` (`diskParamPt DA mA`), `P_m`,
`S1(m1)`, and `S2(m2)` in 4 distinct disks, yielding the exact tangent-residual line trick:
`div(L_tan * L_1 / L_A^2) = (divHom 1 L_tan - 2•[P_m]) + divHom 1 L_1 - 2•[A] - 2•[S1(m1)] - 2•[S2(m2)]`. -/
theorem tanRes_line_trick_div {Q DA S1 S2 : Disk11}
    (hAQ : DA ≠ Q) (h1Q : S1 ≠ Q) (h2Q : S2 ≠ Q) (h1A : S1 ≠ DA) (h2A : S2 ≠ DA) (h12 : S1 ≠ S2)
    {m mA m1 m2 : ℤ_[7]}
    {Ltan LA L1 : Stage2.V 1 ℚ_[7]} (hLtan : Ltan ≠ 0) (hLA : LA ≠ 0) (hL1 : L1 ≠ 0)
    (hLA_Q : (1 : ℤ) ≤ Stage2.divHom 1 LA hLA (Stage2.ptPlace (diskParamPt Q m)))
    (hLA_A : (1 : ℤ) ≤ Stage2.divHom 1 LA hLA (Stage2.ptPlace (diskParamPt DA mA)))
    (hLA_1 : (1 : ℤ) ≤ Stage2.divHom 1 LA hLA (Stage2.ptPlace (diskParamPt S1 m1)))
    (hLA_2 : (1 : ℤ) ≤ Stage2.divHom 1 LA hLA (Stage2.ptPlace (diskParamPt S2 m2))) :
    let u :=
      Stage2.toFuncFieldUnit 2 (Stage2.mulV 1 1 Ltan L1) (Stage2.mulV_ne_zero hLtan hL1) /
      Stage2.toFuncFieldUnit 2 (Stage2.mulV 1 1 LA LA) (Stage2.mulV_ne_zero hLA hLA)
    Stage2.divFuncRaw u =
      (Stage2.divHom 1 Ltan hLtan - (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) (1 : ℤ)) +
      Stage2.divHom 1 L1 hL1 -
      (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt DA mA)) (1 : ℤ) -
      (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt S1 m1)) (1 : ℤ) -
      (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt S2 m2)) (1 : ℤ) := by
  have hpAQ : Stage2.ptPlace (diskParamPt DA mA) ≠ Stage2.ptPlace (diskParamPt Q m) :=
    fun h => hAQ (ptPlace_diskParamPt_inj h).1
  have hp1Q : Stage2.ptPlace (diskParamPt S1 m1) ≠ Stage2.ptPlace (diskParamPt Q m) :=
    fun h => h1Q (ptPlace_diskParamPt_inj h).1
  have hp2Q : Stage2.ptPlace (diskParamPt S2 m2) ≠ Stage2.ptPlace (diskParamPt Q m) :=
    fun h => h2Q (ptPlace_diskParamPt_inj h).1
  have hp1A : Stage2.ptPlace (diskParamPt S1 m1) ≠ Stage2.ptPlace (diskParamPt DA mA) :=
    fun h => h1A (ptPlace_diskParamPt_inj h).1
  have hp2A : Stage2.ptPlace (diskParamPt S2 m2) ≠ Stage2.ptPlace (diskParamPt DA mA) :=
    fun h => h2A (ptPlace_diskParamPt_inj h).1
  have hp12 : Stage2.ptPlace (diskParamPt S1 m1) ≠ Stage2.ptPlace (diskParamPt S2 m2) :=
    fun h => h12 (ptPlace_diskParamPt_inj h).1
  let RHS_LA : Stage2.Div ℚ_[7] :=
    Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) (1 : ℤ) +
    Finsupp.single (Stage2.ptPlace (diskParamPt DA mA)) (1 : ℤ) +
    Finsupp.single (Stage2.ptPlace (diskParamPt S1 m1)) (1 : ℤ) +
    Finsupp.single (Stage2.ptPlace (diskParamPt S2 m2)) (1 : ℤ)
  have hle_LA : RHS_LA ≤ Stage2.divHom 1 LA hLA := by
    intro pl
    simp only [RHS_LA, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hq : Stage2.ptPlace (diskParamPt Q m) = pl
    · subst hq; simp [hpAQ, hp1Q, hp2Q]; exact hLA_Q
    · by_cases ha : Stage2.ptPlace (diskParamPt DA mA) = pl
      · subst ha; simp [hq, hp1A, hp2A]; exact hLA_A
      · by_cases h1 : Stage2.ptPlace (diskParamPt S1 m1) = pl
        · subst h1; simp [hq, ha, hp12.symm]; exact hLA_1
        · by_cases h2 : Stage2.ptPlace (diskParamPt S2 m2) = pl
          · subst h2; simp [hq, ha, h1]; exact hLA_2
          · simp [hq, ha, h1, h2]; exact Stage2.divHom_nonneg 1 LA hLA pl
  have hLA_eq : Stage2.divHom 1 LA hLA = RHS_LA :=
    (Stage2.eq_of_le_of_degDiv_eq hle_LA (by
      rw [Stage2.degDiv_divHom]; simp [RHS_LA, Stage2.degDiv_single, Stage2.placeDeg_ptPlace])).symm
  intro u
  have hu := Stage2.divHomRatio_val 2 (Stage2.mulV 1 1 Ltan L1) (Stage2.mulV 1 1 LA LA)
    (Stage2.mulV_ne_zero hLtan hL1) (Stage2.mulV_ne_zero hLA hLA)
  change Stage2.divFuncRaw u = _ at hu
  rw [hu, Stage2.divHom_mulV 1 1 Ltan L1 hLtan hL1, Stage2.divHom_mulV 1 1 LA LA hLA hLA, hLA_eq]
  ext pl
  simp only [RHS_LA, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

end BdmtvSplitCartan13.Stage4
