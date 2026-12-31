import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimBridge

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination Bridge Part 2 (`DiskElimBridge2`)

Completes the zero-coupling bridge (ZERO imports from `AwayInter*`) from `DiskElimBridge`
to the 11 residue-disk elimination certificates:
0. Universal computable `bidiffMod4` (`ModBiv4.invUnit`, `toModBiv4_bidiffBivPS_all`,
   `intModSerN4_eq_of_mod5To4`, `pairThirdKindAll_toZModPow5_m4`) for ALL 110 pairs `(Q₁, Q₂)`.
1. Exact 1-variable Hensel root existence + mod-`7^4` determination (`exists_evalPS_eq_zero_and_mod4`),
   the 6 vacant degree-1 lines `L1..L6` with their 10 exact roots mod `7^4`, and the 11
   collision-free combos yielding unified `h7TinyBaseAlt5` / `qcSeries_tiny_baseAlt` /
   `h7BaseDiv0BaseAlt5` for ALL 110 `(Q, B ≠ Q)` and 100 `(Q ≠ P0, B ≠ Q)` pairs!
2. `homSpace` verifiers (`pt_smul_le_divHom_of_ps_van`, `RLineQ7_le_divHom_of_mul_eq`),
   moving tangent cubic (`tanCubic_moving_v3`, `normRes_tanLine_L1Sq_div_tanCubic_XY`),
   exact truncated rational power series (`TruncSerQ`), and the `IsChowWDiv` /
   `chow_le_divHom_v3` / `chow_direct_split_3` bridge!
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Classical Matrix Polynomial

/-! ## Section 0: Universal Computable `bidiffMod4` & `mod5To4` Reduction -/

/-- Closed-form inverse in `ModBiv4` via truncated Neumann series `a0⁻¹ (1+r)(1+r²)(1+r⁴)` (`r⁸ = 0`). -/
def ModBiv4.invUnit (u : ModBiv4) : ModBiv4 :=
  let a0i := u.r0.c0⁻¹
  let r := 1 - ModBiv4.ofConst a0i * u
  ModBiv4.ofConst a0i * ((1 + r) * (1 + r ^ 2) * (1 + r ^ 4))

private lemma modBiv4_pow8_eq_zero {r : ModBiv4} (hr : r.r0.c0 = 0) : r ^ 8 = 0 := by
  set r2 := r * r
  have hr2 : r2.r0.c0 = 0 ∧ r2.r0.c1 = 0 ∧ r2.r1.c0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [r2, ModBiv4.mul_r0, ModBiv4.mul_r1, hr]
  set r4 := r2 * r2
  have hr4_0 : r4.r0 = 0 := by
    apply ModSer4.ext <;> simp [r4, ModBiv4.mul_r0, hr2.1, hr2.2.1]
  have hr4_1 : r4.r1.c0 = 0 ∧ r4.r1.c1 = 0 ∧ r4.r1.c2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [r4, ModBiv4.mul_r1, hr2.1, hr2.2.1, hr2.2.2]
  have hr4_2 : r4.r2.c0 = 0 ∧ r4.r2.c1 = 0 := by
    refine ⟨?_, ?_⟩ <;> simp [r4, ModBiv4.mul_r2, hr2.1, hr2.2.1, hr2.2.2]
  have hr4_3 : r4.r3.c0 = 0 := by
    simp [r4, ModBiv4.mul_r3, hr2.1, hr2.2.2]
  have hr8 : r4 * r4 = 0 := by
    apply ModBiv4.ext <;>
      (apply ModSer4.ext <;> simp [ModBiv4.mul_r0, ModBiv4.mul_r1, ModBiv4.mul_r2, ModBiv4.mul_r3,
        hr4_0, hr4_1.1, hr4_1.2.1, hr4_1.2.2, hr4_2.1, hr4_2.2])
  calc r ^ 8 = r4 * r4 := by dsimp only [r4, r2]; ring
    _ = 0 := hr8

lemma ModBiv4.invUnit_mul (u : ModBiv4) (hu : mod5To7 u.r0.c0 ≠ 0) :
    u * u.invUnit = 1 := by
  set a0i := u.r0.c0⁻¹
  set r := 1 - ModBiv4.ofConst a0i * u
  have ha : u.r0.c0 * a0i = 1 := zmod5_mul_inv_of_mod7 hu
  have hr0 : r.r0.c0 = 0 := by
    simp only [r, ModBiv4.sub_r0, ModBiv4.one_r0, ModBiv4.mul_r0, ModBiv4.ofConst_r0,
      ModSer4.sub_c0, ModSer4.one_c0, ModSer4.mul_c0, ModSer4.ofConst_c0]
    linear_combination -ha
  have hr8 : r ^ 8 = 0 := modBiv4_pow8_eq_zero hr0
  have h1r : ModBiv4.ofConst a0i * u = 1 - r := by dsimp only [r]; ring
  calc u * u.invUnit = (ModBiv4.ofConst a0i * u) * ((1 + r) * (1 + r ^ 2) * (1 + r ^ 4)) := by
        unfold ModBiv4.invUnit; ring
    _ = (1 - r) * ((1 + r) * (1 + r ^ 2) * (1 + r ^ 4)) := by rw [h1r]
    _ = 1 - r ^ 8 := by ring
    _ = 1 := by rw [hr8, sub_zero]

/-- Universal computable `ModBiv4` truncation of `bidiffBivPS Q₁ Q₂ hne` for ALL 110 pairs! -/
def bidiffMod4 (Q₁ Q₂ : Disk11) : ModBiv4 :=
  let x1 := ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁))
  let y1 := ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁))
  let z1 := ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁))
  let x2 := ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂))
  let y2 := ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂))
  let z2 := ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂))
  let m := match minorChartMod7 Q₁ Q₂ with
    | 0 => x1 * y2 - y1 * x2
    | 1 => y1 * z2 - z1 * y2
    | 2 => z1 * x2 - x1 * z2
  let phi0 := match minorChartMod7 Q₁ Q₂ with
    | 0 => phi0XY x1 y1 z1 x2 y2 z2
    | 1 => phi0YZ x1 y1 z1 x2 y2 z2
    | 2 => phi0ZX x1 y1 z1 x2 y2 z2
  let num := phi0 + m ^ 2 * (ModBiv4.ofConst 16616 * bilAWNum x1 y1 z1 x2 y2 z2)
  let s1 := ModBiv4.ofT1 (ModSer4.ofConst (diskSign5 Q₁) * ModSer4.ofModSer5 (diskInvDQ5 Q₁))
  let s2 := ModBiv4.ofT2 (ModSer4.ofConst (diskSign5 Q₂) * ModSer4.ofModSer5 (diskInvDQ5 Q₂))
  num * ModBiv4.invUnit (m ^ 2) * s1 * s2

private lemma toModSer4_diskSign (Q : Disk11) :
    toModSer4 (PowerSeries.C (diskSpec Q).sign) = ModSer4.ofConst (diskSign5 Q) := by
  have h5 : PadicInt.toZModPow 5 (diskSpec Q).sign = diskSign5 Q := by
    cases Q <;> simp [diskSpec, DiskSpec.sign, diskSign5]
  apply ModSer4.ext <;> simp [toModSer4, ModSer4.ofConst, h5]

private lemma map_phi0XY {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x1 y1 z1 x2 y2 z2 : R) :
    f (phi0XY x1 y1 z1 x2 y2 z2) = phi0XY (f x1) (f y1) (f z1) (f x2) (f y2) (f z2) := by
  simp only [phi0XY, map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma map_phi0YZ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x1 y1 z1 x2 y2 z2 : R) :
    f (phi0YZ x1 y1 z1 x2 y2 z2) = phi0YZ (f x1) (f y1) (f z1) (f x2) (f y2) (f z2) := by
  simp only [phi0YZ, map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma map_phi0ZX {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x1 y1 z1 x2 y2 z2 : R) :
    f (phi0ZX x1 y1 z1 x2 y2 z2) = phi0ZX (f x1) (f y1) (f z1) (f x2) (f y2) (f z2) := by
  simp only [phi0ZX, map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- Exact identification `toModBiv4 (bidiffBivPS Q₁ Q₂ hne) = bidiffMod4 Q₁ Q₂` for ALL 110 pairs! -/
theorem toModBiv4_bidiffBivPS_all (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁) :
    toModBiv4 (bidiffBivPS Q₁ Q₂ hne) = bidiffMod4 Q₁ Q₂ := by
  rcases toModSer5_coords Q₁ with ⟨hx1, hy1, hz1⟩
  rcases toModSer5_coords Q₂ with ⟨hx2, hy2, hz2⟩
  have hx1' : toModSer4 (diskSpec Q₁).xPS = ModSer4.ofModSer5 (diskX5 Q₁) := by rw [toModSer4_eq_ofModSer5, hx1]
  have hy1' : toModSer4 (diskSpec Q₁).yPS = ModSer4.ofModSer5 (diskY5 Q₁) := by rw [toModSer4_eq_ofModSer5, hy1]
  have hz1' : toModSer4 (diskSpec Q₁).zPS = ModSer4.ofModSer5 (diskZ5 Q₁) := by rw [toModSer4_eq_ofModSer5, hz1]
  have hx2' : toModSer4 (diskSpec Q₂).xPS = ModSer4.ofModSer5 (diskX5 Q₂) := by rw [toModSer4_eq_ofModSer5, hx2]
  have hy2' : toModSer4 (diskSpec Q₂).yPS = ModSer4.ofModSer5 (diskY5 Q₂) := by rw [toModSer4_eq_ofModSer5, hy2]
  have hz2' : toModSer4 (diskSpec Q₂).zPS = ModSer4.ofModSer5 (diskZ5 Q₂) := by rw [toModSer4_eq_ofModSer5, hz2]
  have hd1 : toModSer4 (diskSpec Q₁).invDQPS = ModSer4.ofModSer5 (diskInvDQ5 Q₁) := by
    rw [toModSer4_eq_ofModSer5, toModSer5_invDQPS]
  have hd2 : toModSer4 (diskSpec Q₂).invDQPS = ModSer4.ofModSer5 (diskInvDQ5 Q₂) := by
    rw [toModSer4_eq_ofModSer5, toModSer5_invDQPS]
  have hmap_C : ∀ c : ℤ_[7], toModBiv4 ((liftT1.comp PowerSeries.C) c) =
      ModBiv4.ofConst (PadicInt.toZModPow 5 c) := fun c => by
    apply ModBiv4.ext <;> (apply ModSer4.ext <;> simp [toModBiv4, liftT1, toModSer4, ModBiv4.ofConst, ModBiv4.ofT1, ModSer4.ofConst])
  let x1 := ModBiv4.ofT1 (ModSer4.ofModSer5 (diskX5 Q₁))
  let y1 := ModBiv4.ofT1 (ModSer4.ofModSer5 (diskY5 Q₁))
  let z1 := ModBiv4.ofT1 (ModSer4.ofModSer5 (diskZ5 Q₁))
  let x2 := ModBiv4.ofT2 (ModSer4.ofModSer5 (diskX5 Q₂))
  let y2 := ModBiv4.ofT2 (ModSer4.ofModSer5 (diskY5 Q₂))
  let z2 := ModBiv4.ofT2 (ModSer4.ofModSer5 (diskZ5 Q₂))
  let mB := match minorChartMod7 Q₁ Q₂ with
    | 0 => x1 * y2 - y1 * x2
    | 1 => y1 * z2 - z1 * y2
    | 2 => z1 * x2 - x1 * z2
  have hm_map : toModBiv4 ((match minorChartMod7 Q₁ Q₂ with
      | 0 => liftT1 (diskSpec Q₁).xPS * liftT2 (diskSpec Q₂).yPS - liftT1 (diskSpec Q₁).yPS * liftT2 (diskSpec Q₂).xPS
      | 1 => liftT1 (diskSpec Q₁).yPS * liftT2 (diskSpec Q₂).zPS - liftT1 (diskSpec Q₁).zPS * liftT2 (diskSpec Q₂).yPS
      | 2 => liftT1 (diskSpec Q₁).zPS * liftT2 (diskSpec Q₂).xPS - liftT1 (diskSpec Q₁).xPS * liftT2 (diskSpec Q₂).zPS) ^ 2) =
      mB ^ 2 := by
    dsimp only [mB]; generalize minorChartMod7 Q₁ Q₂ = c
    fin_cases c <;> simp only [map_pow, map_sub, map_mul, toModBiv4_liftT1, toModBiv4_liftT2,
      hx1', hy1', hz1', hx2', hy2', hz2', x1, y1, z1, x2, y2, z2]
  have hm_u : mod5To7 (mB ^ 2).r0.c0 ≠ 0 := by
    have hmc0 : mod5To7 (mB ^ 2).r0.c0 = (match minorChartMod7 Q₁ Q₂ with
        | 0 => (diskMod7Coords Q₁).1 * (diskMod7Coords Q₂).2.1 - (diskMod7Coords Q₁).2.1 * (diskMod7Coords Q₂).1
        | 1 => (diskMod7Coords Q₁).2.1 * (diskMod7Coords Q₂).2.2 - (diskMod7Coords Q₁).2.2 * (diskMod7Coords Q₂).2.1
        | 2 => (diskMod7Coords Q₁).2.2 * (diskMod7Coords Q₂).1 - (diskMod7Coords Q₁).1 * (diskMod7Coords Q₂).2.2) ^ 2 := by
      have hcoord : ∀ Q : Disk11,
          mod5To7 (diskX5 Q).c0 = (diskMod7Coords Q).1 ∧
          mod5To7 (diskY5 Q).c0 = (diskMod7Coords Q).2.1 ∧
          mod5To7 (diskZ5 Q).c0 = (diskMod7Coords Q).2.2 := fun Q => by
        cases Q <;> decide
      dsimp only [mB]; generalize minorChartMod7 Q₁ Q₂ = c
      fin_cases c <;>
        simp only [sq, ModBiv4.mul_r0, ModBiv4.sub_r0, ModBiv4.ofT1, ModBiv4.ofT2, ModSer4.ofModSer5,
          ModSer4.ofConst, ModSer4.mul_c0, ModSer4.sub_c0, map_mul, map_sub,
          (hcoord Q₁).1, (hcoord Q₁).2.1, (hcoord Q₁).2.2, (hcoord Q₂).1, (hcoord Q₂).2.1, (hcoord Q₂).2.2,
          x1, y1, z1, x2, y2, z2]
    rw [hmc0]
    cases Q₁ <;> cases Q₂ <;> first | exact absurd rfl hne | decide
  have hinv_eq : toModBiv4 (isUnit_selectedMinor_biv Q₁ Q₂ hne).unit⁻¹.1 = ModBiv4.invUnit (mB ^ 2) := by
    have h1 := congrArg toModBiv4 (isUnit_selectedMinor_biv Q₁ Q₂ hne).val_inv_mul
    rw [map_mul, map_one] at h1
    change toModBiv4 (isUnit_selectedMinor_biv Q₁ Q₂ hne).unit⁻¹.1 *
      toModBiv4 ((match minorChartMod7 Q₁ Q₂ with
        | 0 => liftT1 (diskSpec Q₁).xPS * liftT2 (diskSpec Q₂).yPS - liftT1 (diskSpec Q₁).yPS * liftT2 (diskSpec Q₂).xPS
        | 1 => liftT1 (diskSpec Q₁).yPS * liftT2 (diskSpec Q₂).zPS - liftT1 (diskSpec Q₁).zPS * liftT2 (diskSpec Q₂).yPS
        | 2 => liftT1 (diskSpec Q₁).zPS * liftT2 (diskSpec Q₂).xPS - liftT1 (diskSpec Q₁).xPS * liftT2 (diskSpec Q₂).zPS) ^ 2) = 1 at h1
    rw [hm_map] at h1
    have h2 : ModBiv4.invUnit (mB ^ 2) * mB ^ 2 = 1 := by
      rw [mul_comm]; exact ModBiv4.invUnit_mul (mB ^ 2) hm_u
    exact modBiv4_eq_of_mul_eq_one h1 h2
  have hbil : toModBiv4 (bilAWNum (liftT1 (diskSpec Q₁).xPS) (liftT1 (diskSpec Q₁).yPS) (liftT1 (diskSpec Q₁).zPS)
      (liftT2 (diskSpec Q₂).xPS) (liftT2 (diskSpec Q₂).yPS) (liftT2 (diskSpec Q₂).zPS)) = bilAWNum x1 y1 z1 x2 y2 z2 := by
    simp only [bilAWNum, map_add, map_sub, map_mul, map_neg, map_ofNat, toModBiv4_liftT1, toModBiv4_liftT2,
      hx1', hy1', hz1', hx2', hy2', hz2']; rfl
  have hnum : toModBiv4 (match minorChartMod7 Q₁ Q₂ with
      | 0 => phiWXY_hom (liftT1.comp PowerSeries.C) (liftT1 (diskSpec Q₁).xPS) (liftT1 (diskSpec Q₁).yPS) (liftT1 (diskSpec Q₁).zPS)
          (liftT2 (diskSpec Q₂).xPS) (liftT2 (diskSpec Q₂).yPS) (liftT2 (diskSpec Q₂).zPS)
      | 1 => phiWYZ_hom (liftT1.comp PowerSeries.C) (liftT1 (diskSpec Q₁).xPS) (liftT1 (diskSpec Q₁).yPS) (liftT1 (diskSpec Q₁).zPS)
          (liftT2 (diskSpec Q₂).xPS) (liftT2 (diskSpec Q₂).yPS) (liftT2 (diskSpec Q₂).zPS)
      | 2 => phiWZX_hom (liftT1.comp PowerSeries.C) (liftT1 (diskSpec Q₁).xPS) (liftT1 (diskSpec Q₁).yPS) (liftT1 (diskSpec Q₁).zPS)
          (liftT2 (diskSpec Q₂).xPS) (liftT2 (diskSpec Q₂).yPS) (liftT2 (diskSpec Q₂).zPS)) =
      (match minorChartMod7 Q₁ Q₂ with
        | 0 => phi0XY x1 y1 z1 x2 y2 z2
        | 1 => phi0YZ x1 y1 z1 x2 y2 z2
        | 2 => phi0ZX x1 y1 z1 x2 y2 z2) + mB ^ 2 * (ModBiv4.ofConst 16616 * bilAWNum x1 y1 z1 x2 y2 z2) := by
    dsimp only [mB]; generalize minorChartMod7 Q₁ Q₂ = c
    fin_cases c
    · unfold phiWXY_hom
      rw [map_add, map_mul, map_mul, map_pow, map_sub, map_mul, map_mul, hmap_C, DiskSpec.toZModPow5_invEtaDenZ7,
        hbil, map_phi0XY, toModBiv4_liftT1, toModBiv4_liftT1, toModBiv4_liftT1,
        toModBiv4_liftT2, toModBiv4_liftT2, toModBiv4_liftT2, hx1', hy1', hz1', hx2', hy2', hz2']
    · unfold phiWYZ_hom
      rw [map_add, map_mul, map_mul, map_pow, map_sub, map_mul, map_mul, hmap_C, DiskSpec.toZModPow5_invEtaDenZ7,
        hbil, map_phi0YZ, toModBiv4_liftT1, toModBiv4_liftT1, toModBiv4_liftT1,
        toModBiv4_liftT2, toModBiv4_liftT2, toModBiv4_liftT2, hx1', hy1', hz1', hx2', hy2', hz2']
    · unfold phiWZX_hom
      rw [map_add, map_mul, map_mul, map_pow, map_sub, map_mul, map_mul, hmap_C, DiskSpec.toZModPow5_invEtaDenZ7,
        hbil, map_phi0ZX, toModBiv4_liftT1, toModBiv4_liftT1, toModBiv4_liftT1,
        toModBiv4_liftT2, toModBiv4_liftT2, toModBiv4_liftT2, hx1', hy1', hz1', hx2', hy2', hz2']
  unfold bidiffBivPS bidiffMod4; dsimp only
  rw [map_mul, map_mul, map_mul]
  change toModBiv4 (match minorChartMod7 Q₁ Q₂ with
      | 0 => phiWXY_hom (liftT1.comp PowerSeries.C) (liftT1 (diskSpec Q₁).xPS) (liftT1 (diskSpec Q₁).yPS) (liftT1 (diskSpec Q₁).zPS)
          (liftT2 (diskSpec Q₂).xPS) (liftT2 (diskSpec Q₂).yPS) (liftT2 (diskSpec Q₂).zPS)
      | 1 => phiWYZ_hom (liftT1.comp PowerSeries.C) (liftT1 (diskSpec Q₁).xPS) (liftT1 (diskSpec Q₁).yPS) (liftT1 (diskSpec Q₁).zPS)
          (liftT2 (diskSpec Q₂).xPS) (liftT2 (diskSpec Q₂).yPS) (liftT2 (diskSpec Q₂).zPS)
      | 2 => phiWZX_hom (liftT1.comp PowerSeries.C) (liftT1 (diskSpec Q₁).xPS) (liftT1 (diskSpec Q₁).yPS) (liftT1 (diskSpec Q₁).zPS)
          (liftT2 (diskSpec Q₂).xPS) (liftT2 (diskSpec Q₂).yPS) (liftT2 (diskSpec Q₂).zPS)) *
    toModBiv4 (isUnit_selectedMinor_biv Q₁ Q₂ hne).unit⁻¹.1 *
    toModBiv4 (liftT1 (PowerSeries.C (diskSpec Q₁).sign * (diskSpec Q₁).invDQPS)) *
    toModBiv4 (liftT2 (PowerSeries.C (diskSpec Q₂).sign * (diskSpec Q₂).invDQPS)) = _
  rw [hnum, hinv_eq, toModBiv4_liftT1, toModBiv4_liftT2,
    map_mul, map_mul, toModSer4_diskSign, toModSer4_diskSign, hd1, hd2]

lemma seven_mul_eq_of_mod5To4 {a b : ZMod (7 ^ 5)} (h : mod5To4 a = mod5To4 b) :
    (7 : ZMod (7 ^ 5)) * a = (7 : ZMod (7 ^ 5)) * b := by
  have hz : mod5To4 (a - b) = 0 := by rw [map_sub, h, sub_self]
  have hd : (7 ^ 4 : ℕ) ∣ (a - b).val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast mod5To4, ZMod.natCast_zmod_val]; exact hz
  rcases hd with ⟨q, hq⟩
  have h0 : (7 : ZMod (7 ^ 5)) * (a - b) = 0 := by
    rw [← ZMod.natCast_zmod_val (a - b), hq, Nat.cast_mul, ← mul_assoc,
      show (7 : ZMod (7 ^ 5)) * ((7 ^ 4 : ℕ) : ZMod (7 ^ 5)) = 0 by decide +kernel, zero_mul]
  linear_combination h0

lemma intModSerN4_eq_of_mod5To4 (s : ModSerN 4) {m₁ m₂ : ZMod (7 ^ 5)} (h : mod5To4 m₁ = mod5To4 m₂) :
    intModSerN4 s m₁ = intModSerN4 s m₂ := by
  have h1 := seven_mul_eq_of_mod5To4 h
  have h2 := seven_mul_eq_of_mod5To4 (by rw [map_pow, map_pow, h] : mod5To4 (m₁ ^ 2) = mod5To4 (m₂ ^ 2))
  have h3 := seven_mul_eq_of_mod5To4 (by rw [map_pow, map_pow, h] : mod5To4 (m₁ ^ 3) = mod5To4 (m₂ ^ 3))
  have h4 := seven_mul_eq_of_mod5To4 (by rw [map_pow, map_pow, h] : mod5To4 (m₁ ^ 4) = mod5To4 (m₂ ^ 4))
  unfold intModSerN4
  linear_combination s.coeff ⟨0, by omega⟩ * h1 + 1204 * s.coeff ⟨1, by omega⟩ * h2 +
    1617 * s.coeff ⟨2, by omega⟩ * h3 + 686 * s.coeff ⟨3, by omega⟩ * h4

lemma evalInt5_eq_of_mod5To4 (s : ModSer4) {m₁ m₂ : ZMod (7 ^ 5)} (h : mod5To4 m₁ = mod5To4 m₂) :
    ModSer4.evalInt5 s m₁ = ModSer4.evalInt5 s m₂ := by
  have h1 := seven_mul_eq_of_mod5To4 h
  have h2 := seven_mul_eq_of_mod5To4 (by rw [map_pow, map_pow, h] : mod5To4 (m₁ ^ 2) = mod5To4 (m₂ ^ 2))
  have h3 := seven_mul_eq_of_mod5To4 (by rw [map_pow, map_pow, h] : mod5To4 (m₁ ^ 3) = mod5To4 (m₂ ^ 3))
  have h4 := seven_mul_eq_of_mod5To4 (by rw [map_pow, map_pow, h] : mod5To4 (m₁ ^ 4) = mod5To4 (m₂ ^ 4))
  unfold ModSer4.evalInt5
  linear_combination s.c0 * h1 + 1204 * s.c1 * h2 + 1617 * s.c2 * h3 + 686 * s.c3 * h4

lemma evalDoubleInt5_eq_of_mod5To4 (B : ModBiv4)
    {m₁ m₁' m₀ m₀' n₁ n₁' n₀ n₀' : ZMod (7 ^ 5)}
    (hm1 : mod5To4 m₁ = mod5To4 m₁') (hm0 : mod5To4 m₀ = mod5To4 m₀')
    (hn1 : mod5To4 n₁ = mod5To4 n₁') (hn0 : mod5To4 n₀ = mod5To4 n₀') :
    ModBiv4.evalDoubleInt5 B m₁ m₀ n₁ n₀ = ModBiv4.evalDoubleInt5 B m₁' m₀' n₁' n₀' := by
  unfold ModBiv4.evalDoubleInt5; dsimp only
  rw [evalInt5_eq_of_mod5To4 B.r0 hm1, evalInt5_eq_of_mod5To4 B.r0 hm0,
    evalInt5_eq_of_mod5To4 B.r1 hm1, evalInt5_eq_of_mod5To4 B.r1 hm0,
    evalInt5_eq_of_mod5To4 B.r2 hm1, evalInt5_eq_of_mod5To4 B.r2 hm0,
    evalInt5_eq_of_mod5To4 B.r3 hm1, evalInt5_eq_of_mod5To4 B.r3 hm0,
    evalInt5_eq_of_mod5To4 _ hn1, evalInt5_eq_of_mod5To4 _ hn0]

theorem toZModPow5_pairThirdKindAll_eq (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (m₁ m₀ n₁ n₀ : ℤ_[7]) :
    PadicInt.toZModPow 5 (pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₁ n₀) =
      ModBiv4.evalDoubleInt5 (bidiffMod4 Q₁ Q₂)
        (PadicInt.toZModPow 5 m₁) (PadicInt.toZModPow 5 m₀)
        (PadicInt.toZModPow 5 n₁) (PadicInt.toZModPow 5 n₀) := by
  rw [pairThirdKindAll_eq_doubleIntBidiff, toZModPow5_doubleIntBidiff, toModBiv4_bidiffBivPS_all]

theorem pairThirdKindAll_toZModPow5_m4 (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (m₁ m₀ n₁ n₀ : ℤ_[7]) (cm₁ cm₀ cn₁ cn₀ : ZMod (7 ^ 5))
    (hm1 : PadicInt.toZModPow 4 m₁ = mod5To4 cm₁) (hm0 : PadicInt.toZModPow 4 m₀ = mod5To4 cm₀)
    (hn1 : PadicInt.toZModPow 4 n₁ = mod5To4 cn₁) (hn0 : PadicInt.toZModPow 4 n₀ = mod5To4 cn₀) :
    PadicInt.toZModPow 5 (pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₁ n₀) =
      ModBiv4.evalDoubleInt5 (bidiffMod4 Q₁ Q₂) cm₁ cm₀ cn₁ cn₀ := by
  rw [toZModPow5_pairThirdKindAll_eq]
  exact evalDoubleInt5_eq_of_mod5To4 (bidiffMod4 Q₁ Q₂)
    (by rw [mod5To4_toZModPow5, hm1]) (by rw [mod5To4_toZModPow5, hm0])
    (by rw [mod5To4_toZModPow5, hn1]) (by rw [mod5To4_toZModPow5, hn0])

/-! ## Section 1: Hensel Root Mod `7^4`, 6 Vacant Lines `L1..L6`, and Unified `baseAltQ7` for All 11 Disks -/

private lemma evalPS_sub_eq_seven_mul (f : PowerSeries ℤ_[7]) (x y : ℤ_[7]) :
    ∃ R : ℤ_[7], evalPS (7 * x) (dvd_mul_right 7 x) f - evalPS (7 * y) (dvd_mul_right 7 y) f =
      7 * (x - y) * (PowerSeries.coeff 1 f + 7 * R) := by
  let g : ℕ → ℤ_[7] := fun k =>
    PowerSeries.coeff (k + 2) f * (7 : ℤ_[7]) ^ k * ∑ j ∈ Finset.range (k + 2), x ^ j * y ^ (k + 1 - j)
  have h7n : ‖(7 : ℤ_[7])‖ = (7 : ℝ)⁻¹ := by
    rw [PadicInt.norm_def, show ((7 : ℤ_[7]) : ℚ_[7]) = (7 : ℚ_[7]) from rfl]
    simpa using padic_norm_seven_pow 1
  have hg_summ : Summable g := by
    have hgeom : Summable (fun k : ℕ => ((7 : ℝ)⁻¹) ^ k) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    refine Summable.of_norm_bounded hgeom fun k => ?_
    dsimp only [g]; rw [norm_mul, norm_mul, norm_pow, h7n]
    calc ‖PowerSeries.coeff (k + 2) f‖ * ((7 : ℝ)⁻¹) ^ k * ‖∑ j ∈ Finset.range (k + 2), x ^ j * y ^ (k + 1 - j)‖
        ≤ 1 * ((7 : ℝ)⁻¹) ^ k * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (by positivity))
            (PadicInt.norm_le_one _) (norm_nonneg _) (by positivity)
      _ = ((7 : ℝ)⁻¹) ^ k := by ring
  refine ⟨∑' k : ℕ, g k, ?_⟩
  have hsum : ∀ z : ℤ_[7], evalPS (7 * z) (dvd_mul_right 7 z) f =
      PowerSeries.coeff 0 f + PowerSeries.coeff 1 f * (7 * z) +
      ∑' k : ℕ, PowerSeries.coeff (k + 2) f * (7 * z) ^ (k + 2) := fun z => by
    change evalPSFun (7 * z) f = _
    have hs := summable_powerSeries_term f (dvd_mul_right 7 z)
    rw [evalPSFun, ← hs.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  have hs2 : ∀ z : ℤ_[7], Summable (fun k : ℕ => PowerSeries.coeff (k + 2) f * (7 * z) ^ (k + 2)) :=
    fun z => (summable_nat_add_iff 2).mpr (summable_powerSeries_term f (dvd_mul_right 7 z))
  have hpow_sub : ∀ k : ℕ, (7 * x) ^ (k + 2) - (7 * y) ^ (k + 2) =
      7 * (x - y) * (7 * ((7 : ℤ_[7]) ^ k * ∑ j ∈ Finset.range (k + 2), x ^ j * y ^ (k + 1 - j))) := fun k => by
    have hgeom : (x - y) * ∑ j ∈ Finset.range (k + 2), x ^ j * y ^ (k + 1 - j) = x ^ (k + 2) - y ^ (k + 2) := by
      have h := geom_sum₂_mul x y (k + 2)
      rw [mul_comm] at h; exact h
    calc (7 * x) ^ (k + 2) - (7 * y) ^ (k + 2)
        = (7 : ℤ_[7]) ^ (k + 2) * (x ^ (k + 2) - y ^ (k + 2)) := by rw [mul_pow, mul_pow]; ring
      _ = (7 : ℤ_[7]) ^ (k + 2) * ((x - y) * ∑ j ∈ Finset.range (k + 2), x ^ j * y ^ (k + 1 - j)) := by rw [hgeom]
      _ = 7 * (x - y) * (7 * ((7 : ℤ_[7]) ^ k * ∑ j ∈ Finset.range (k + 2), x ^ j * y ^ (k + 1 - j))) := by
          rw [pow_add]; ring
  rw [hsum x, hsum y]
  set Sx := ∑' k : ℕ, PowerSeries.coeff (k + 2) f * (7 * x) ^ (k + 2)
  set Sy := ∑' k : ℕ, PowerSeries.coeff (k + 2) f * (7 * y) ^ (k + 2)
  set Sg := ∑' k : ℕ, g k
  have hsub_split : (PowerSeries.coeff 0 f + PowerSeries.coeff 1 f * (7 * x) + Sx) -
      (PowerSeries.coeff 0 f + PowerSeries.coeff 1 f * (7 * y) + Sy) =
      7 * (x - y) * PowerSeries.coeff 1 f + (Sx - Sy) := by ring
  rw [hsub_split]
  have hts : Sx - Sy = 7 * (x - y) * (7 * Sg) := by
    dsimp only [Sx, Sy, Sg]
    rw [← (hs2 x).tsum_sub (hs2 y)]
    have hmul_out : 7 * (x - y) * (7 * ∑' k : ℕ, g k) = (7 * (x - y) * 7) * ∑' k : ℕ, g k := by ring
    rw [hmul_out, ← (hg_summ.hasSum.mul_left (7 * (x - y) * 7)).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [← mul_sub, hpow_sub k]; dsimp only [g]; ring
  rw [hts]; ring

/-- **Universal 1-Variable Hensel Root Existence & Mod-`7^4` Exactness**:
any `f : PowerSeries ℤ_[7]` with `f(0) ≡ 0 (mod 7)`, `f'(0) ≢ 0 (mod 7)`, and `f(7*m4) ≡ 0 (mod 7^5)`
has a root `m : ℤ_[7]` with `evalPS (7 * m) _ f = 0` and `toZModPow 4 m = m4`. -/
theorem exists_evalPS_eq_zero_and_mod4 (f : PowerSeries ℤ_[7])
    (hf0 : PadicInt.toZMod (PowerSeries.coeff 0 f) = 0)
    (hf1 : PadicInt.toZMod (PowerSeries.coeff 1 f) ≠ 0)
    (m4 : ℕ) (hm4 : evalModSer5AtSevenMul (toModSer5 f) (m4 : ZMod (7 ^ 5)) = 0) :
    ∃ m : ℤ_[7], evalPS (7 * m) (dvd_mul_right 7 m) f = 0 ∧
      PadicInt.toZModPow 4 m = (m4 : ZMod (7 ^ 4)) := by
  have h7ne : (7 : ℤ_[7]) ≠ 0 := fun h => by
    have := congrArg (algebraMap ℤ_[7] ℚ_[7]) h; norm_num at this
  have h7_f0 : (7 : ℤ_[7]) ∣ PowerSeries.coeff 0 f := (toZMod_eq_zero_iff_dvd_seven _).mp hf0
  have h7_ev : ∀ x : ℤ_[7], (7 : ℤ_[7]) ∣ evalPS (7 * x) (dvd_mul_right 7 x) f := fun x => by
    rcases evalPS_sub_eq_seven_mul f x 0 with ⟨R, hR⟩
    have h0 : evalPS (7 * 0) (dvd_mul_right 7 0) f = PowerSeries.coeff 0 f := by
      change evalPSFun (7 * 0) f = _; rw [mul_zero, evalPSFun_zero_arg, PowerSeries.coeff_zero_eq_constantCoeff]
    rw [h0] at hR
    have heq : evalPS (7 * x) (dvd_mul_right 7 x) f =
        PowerSeries.coeff 0 f + 7 * (x - 0) * (PowerSeries.coeff 1 f + 7 * R) := by linear_combination hR
    rw [heq]; exact dvd_add h7_f0 ⟨(x - 0) * (PowerSeries.coeff 1 f + 7 * R), by ring⟩
  let inv1 : ℤ_[7] := invOfToZModNeZero (PowerSeries.coeff 1 f) hf1
  let T : ℤ_[7] → ℤ_[7] := fun x => x - inv1 * divSeven (h7_ev x)
  have h7n : ‖(7 : ℤ_[7])‖ = (7 : ℝ)⁻¹ := by
    rw [PadicInt.norm_def, show ((7 : ℤ_[7]) : ℚ_[7]) = (7 : ℚ_[7]) from rfl]
    simpa using padic_norm_seven_pow 1
  have hcon : ContractingWith ⟨(7 : ℝ)⁻¹, by positivity⟩ T := by
    refine ⟨by change (7 : ℝ)⁻¹ < 1; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    rcases evalPS_sub_eq_seven_mul f x y with ⟨R, hR⟩
    have h7T : 7 * (T x - T y) = 7 * (-(7 * inv1 * R) * (x - y)) := by
      have hm : inv1 * PowerSeries.coeff 1 f = 1 := invOfToZModNeZero_mul _ hf1
      have hsub : 7 * (divSeven (h7_ev x) - divSeven (h7_ev y)) =
          7 * (x - y) * (PowerSeries.coeff 1 f + 7 * R) := by
        rw [mul_sub, seven_mul_divSeven, seven_mul_divSeven]; exact hR
      dsimp only [T]
      linear_combination -inv1 * hsub - 7 * (x - y) * hm
    have hTsub : T x - T y = -(7 * inv1 * R) * (x - y) := mul_left_cancel₀ h7ne h7T
    rw [hTsub, norm_mul, norm_neg, norm_mul, norm_mul, h7n]
    have h1 : ‖inv1‖ ≤ 1 := PadicInt.norm_le_one _
    have h2 : ‖R‖ ≤ 1 := PadicInt.norm_le_one _
    change (7 : ℝ)⁻¹ * ‖inv1‖ * ‖R‖ * ‖x - y‖ ≤ (7 : ℝ)⁻¹ * ‖x - y‖
    have h12 : ‖inv1‖ * ‖R‖ ≤ 1 := by
      calc ‖inv1‖ * ‖R‖ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc (7 : ℝ)⁻¹ * ‖inv1‖ * ‖R‖ * ‖x - y‖
        = (7 : ℝ)⁻¹ * (‖inv1‖ * ‖R‖) * ‖x - y‖ := by ring
      _ ≤ (7 : ℝ)⁻¹ * 1 * ‖x - y‖ := by gcongr
      _ = (7 : ℝ)⁻¹ * ‖x - y‖ := by ring
  let m : ℤ_[7] := hcon.fixedPoint T
  have hm_fix : T m = m := hcon.fixedPoint_isFixedPt
  have hm_zero : evalPS (7 * m) (dvd_mul_right 7 m) f = 0 := by
    have h0 : inv1 * divSeven (h7_ev m) = 0 := by dsimp only [T] at hm_fix; linear_combination -hm_fix
    have h1 := congrArg (fun z => 7 * PowerSeries.coeff 1 f * z) h0
    have hinv : PowerSeries.coeff 1 f * inv1 = 1 := by rw [mul_comm]; exact invOfToZModNeZero_mul _ hf1
    rw [mul_zero] at h1
    have h2 : PowerSeries.coeff 1 f * inv1 * (7 * divSeven (h7_ev m)) = 0 := by linear_combination h1
    rwa [hinv, one_mul, seven_mul_divSeven] at h2
  refine ⟨m, hm_zero, ?_⟩
  rcases evalPS_sub_eq_seven_mul f (m4 : ℤ_[7]) m with ⟨R, hR⟩
  rw [hm_zero, sub_zero] at hR
  have h5 : (7 : ℤ_[7]) ^ 5 ∣ evalPS (7 * (m4 : ℤ_[7])) (dvd_mul_right 7 (m4 : ℤ_[7])) f := by
    rw [← toZModPow_eq_zero_iff_dvd_seven_pow 5, toZModPow5_evalPS_seven_mul, map_natCast]; exact hm4
  rw [hR] at h5
  rcases h5 with ⟨q, hq⟩
  have h4_prod : (7 : ℤ_[7]) ^ 4 ∣ ((m4 : ℤ_[7]) - m) * (PowerSeries.coeff 1 f + 7 * R) := by
    refine ⟨q, mul_left_cancel₀ h7ne ?_⟩
    linear_combination hq
  have hu : PadicInt.toZMod (PowerSeries.coeff 1 f + 7 * R) ≠ 0 := by
    rw [map_add, map_mul, (toZMod_eq_zero_iff_dvd_seven 7).mpr dvd_rfl, zero_mul, add_zero]; exact hf1
  rcases h4_prod with ⟨q', hq'⟩
  have h4_sub : (7 : ℤ_[7]) ^ 4 ∣ ((m4 : ℤ_[7]) - m) := by
    refine ⟨q' * invOfToZModNeZero _ hu, ?_⟩
    have hinv := invOfToZModNeZero_mul (PowerSeries.coeff 1 f + 7 * R) hu
    calc ((m4 : ℤ_[7]) - m) = ((m4 : ℤ_[7]) - m) * (invOfToZModNeZero _ hu * (PowerSeries.coeff 1 f + 7 * R)) := by
          rw [hinv, mul_one]
      _ = (((m4 : ℤ_[7]) - m) * (PowerSeries.coeff 1 f + 7 * R)) * invOfToZModNeZero _ hu := by ring
      _ = (7 : ℤ_[7]) ^ 4 * (q' * invOfToZModNeZero _ hu) := by rw [hq']; ring
  have hz4 : PadicInt.toZModPow 4 ((m4 : ℤ_[7]) - m) = 0 :=
    (toZModPow_eq_zero_iff_dvd_seven_pow 4 _).mpr h4_sub
  rw [map_sub, map_natCast] at hz4
  exact (sub_eq_zero.mp hz4).symm

/-! ### The 6 Vacant Degree-1 Lines `L1..L6` & Their 10 Exact Roots Mod `7^4` -/

/-- The 6 vacant degree-1 numerator forms in `V 1 ℤ_[7]`:
`0: L_tan(V0)`, `1: L_tan(V1)`, `2: L_tan(V2)`, `3: X - 3Y + 2Z`, `4: Y`, `5: Y + Z`. -/
noncomputable def vacLineNumZ (i : Fin 6) : Stage2.V 1 ℤ_[7] :=
  match i with
  | 0 => tanLineCoordsV1 (diskParam .V0 0).1 (diskParam .V0 0).2.1 (diskParam .V0 0).2.2
  | 1 => tanLineCoordsV1 (diskParam .V1 0).1 (diskParam .V1 0).2.1 (diskParam .V1 0).2.2
  | 2 => tanLineCoordsV1 (diskParam .V2 0).1 (diskParam .V2 0).2.1 (diskParam .V2 0).2.2
  | 3 => Stage2.linFormV1 1 (-3) 2
  | 4 => Stage2.linFormV1 0 1 0
  | 5 => Stage2.linFormV1 0 1 1

/-- The 6 denominator forms in `V 1 ℤ_[7]`: `L1 = X + Y + Z` for `0..3`, `L0 = Y + 3Z` for `4..5`. -/
noncomputable def vacLineDenZ (i : Fin 6) : Stage2.V 1 ℤ_[7] :=
  match i with
  | 4 | 5 => goldLine 0
  | _ => L1_V1_b ℤ_[7]

/-- Exact mod-`7^5` linear coefficients `(a, b, c)` of the 6 vacant lines `L1..L6`. -/
def vacLineABC5 (i : Fin 6) : ℕ × ℕ × ℕ :=
  match i with
  | 0 => (7277, 14096, 2910)
  | 1 => (9474, 2765, 13873)
  | 2 => (6182, 1420, 12569)
  | 3 => (1, 16804, 2)
  | 4 => (0, 1, 0)
  | 5 => (0, 1, 1)

/-- Computable `List ℕ` (`ModSerN 9`) pullback of `vacLineNumZ i` on disk `B`. -/
def vacLineNum9L (i : Fin 6) (B : Disk11) : List ℕ :=
  let c := coords9L B; let abc := vacLineABC5 i
  add9L (add9L (scale9L abc.1 c.1) (scale9L abc.2.1 c.2.1)) (scale9L abc.2.2 c.2.2)

/-- Computable `List ℕ` (`ModSerN 9`) pullback of `vacLineDenZ i` on disk `B`. -/
def vacLineDen9L (i : Fin 6) (B : Disk11) : List ℕ :=
  let c := coords9L B
  match i with
  | 4 | 5 => add9L c.2.1 (scale9L 3 c.2.2)
  | _ => add9L (add9L c.1 c.2.1) c.2.2

/-- Exact cancellation order `vacLineOrd i B ∈ {0, 1}` on any avoiding disk `B`. -/
def vacLineOrd (i : Fin 6) (B : Disk11) : ℕ :=
  if B = .P0 ∧ (i = 4 ∨ i = 5) then 1 else 0

lemma vacLineOrd_le_four (i : Fin 6) (B : Disk11) : vacLineOrd i B ≤ 4 := by
  unfold vacLineOrd; split_ifs <;> omega

private lemma toZModPow5_diskParam_zero (Q : Disk11) :
    PadicInt.toZModPow 5 (diskParam Q 0).1 = ((coords9L Q).1.getD 0 0 : ZMod (7 ^ 5)) ∧
    PadicInt.toZModPow 5 (diskParam Q 0).2.1 = ((coords9L Q).2.1.getD 0 0 : ZMod (7 ^ 5)) ∧
    PadicInt.toZModPow 5 (diskParam Q 0).2.2 = ((coords9L Q).2.2.getD 0 0 : ZMod (7 ^ 5)) := by
  have hev0 : ∀ p : PowerSeries ℤ_[7], evalPS (7 * 0) (dvd_mul_right 7 0) p = PowerSeries.coeff 0 p := fun p => by
    change evalPSFun (7 * 0) p = _; rw [mul_zero, evalPSFun_zero_arg, PowerSeries.coeff_zero_eq_constantCoeff]
  rcases toModSerN9_coords Q with ⟨hx, hy, hz⟩; rcases ofList9_coords9L Q with ⟨lx, ly, lz⟩
  rw [← lx] at hx; rw [← ly] at hy; rw [← lz] at hz
  refine ⟨?_, ?_, ?_⟩
  · change PadicInt.toZModPow 5 (evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec Q).xPS) = _
    rw [hev0]; exact congrArg (fun s : ModSerN 9 => s.coeff ⟨0, by omega⟩) hx
  · change PadicInt.toZModPow 5 (evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec Q).yPS) = _
    rw [hev0]; exact congrArg (fun s : ModSerN 9 => s.coeff ⟨0, by omega⟩) hy
  · change PadicInt.toZModPow 5 (evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec Q).zPS) = _
    rw [hev0]; exact congrArg (fun s : ModSerN 9 => s.coeff ⟨0, by omega⟩) hz

lemma toModSerN9_vacLine (i : Fin 6) (B : Disk11) :
    toModSerN 9 (evalV_PS 1 (vacLineNumZ i) B) = ofList9 (vacLineNum9L i B) ∧
    toModSerN 9 (evalV_PS 1 (vacLineDenZ i) B) = ofList9 (vacLineDen9L i B) := by
  rcases toModSerN9_coords B with ⟨hx, hy, hz⟩; rcases ofList9_coords9L B with ⟨lx, ly, lz⟩
  rw [← lx] at hx; rw [← ly] at hy; rw [← lz] at hz
  have hofConst_nat : ∀ n : ℕ, ModSerN.ofConst 9 (n : ZMod (7 ^ 5)) = (n : ModSerN 9) := fun n => by
    induction n with
    | zero => apply ModSerN.ext; funext i; simp [ModSerN.ofConst]
    | succ k ih => apply ModSerN.ext; funext i; rw [Nat.cast_succ, Nat.cast_succ, ← ih]; by_cases h : i = 0 <;> simp [h, ModSerN.ofConst]
  have hlin : ∀ (a b c : ℤ_[7]) (na nb nc : ℕ),
      PadicInt.toZModPow 5 a = (na : ZMod (7 ^ 5)) →
      PadicInt.toZModPow 5 b = (nb : ZMod (7 ^ 5)) →
      PadicInt.toZModPow 5 c = (nc : ZMod (7 ^ 5)) →
      toModSerN 9 (evalV_PS 1 (Stage2.linFormV1 a b c) B) =
        ofList9 (add9L (add9L (scale9L na (coords9L B).1) (scale9L nb (coords9L B).2.1)) (scale9L nc (coords9L B).2.2)) :=
    fun a b c na nb nc ha hb hc => by
      rw [evalV_PS_linFormV1, map_add, map_add, map_mul, map_mul, map_mul, toModSerN_C, toModSerN_C, toModSerN_C,
        ha, hb, hc, hx, hy, hz, ofList9_add, ofList9_add, ofList9_scale, ofList9_scale, ofList9_scale,
        hofConst_nat, hofConst_nat, hofConst_nat]
  have htan5 : ∀ (V : Disk11) (na nb nc : ℕ),
      qfDx ((coords9L V).1.getD 0 0 : ZMod (7 ^ 5)) ((coords9L V).2.1.getD 0 0) ((coords9L V).2.2.getD 0 0) = na →
      qfDy ((coords9L V).1.getD 0 0 : ZMod (7 ^ 5)) ((coords9L V).2.1.getD 0 0) ((coords9L V).2.2.getD 0 0) = nb →
      qfDz ((coords9L V).1.getD 0 0 : ZMod (7 ^ 5)) ((coords9L V).2.1.getD 0 0) ((coords9L V).2.2.getD 0 0) = nc →
      PadicInt.toZModPow 5 (qfDx (diskParam V 0).1 (diskParam V 0).2.1 (diskParam V 0).2.2) = na ∧
      PadicInt.toZModPow 5 (qfDy (diskParam V 0).1 (diskParam V 0).2.1 (diskParam V 0).2.2) = nb ∧
      PadicInt.toZModPow 5 (qfDz (diskParam V 0).1 (diskParam V 0).2.1 (diskParam V 0).2.2) = nc :=
    fun V na nb nc hdx hdy hdz => by
      rcases toZModPow5_diskParam_zero V with ⟨hvx, hvy, hvz⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa only [qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat, hvx, hvy, hvz] using hdx
      · simpa only [qfDy, map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg, hvx, hvy, hvz] using hdy
      · simpa only [qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat, hvx, hvy, hvz] using hdz
  have hL1 : toModSerN 9 (evalV_PS 1 (L1_V1_b ℤ_[7]) B) =
      ofList9 (add9L (add9L (coords9L B).1 (coords9L B).2.1) (coords9L B).2.2) := by
    rw [L1_V1_b, evalV_PS_linFormV1]; simp only [map_one, one_mul, map_add, hx, hy, hz, ofList9_add]
  have hL0 : toModSerN 9 (evalV_PS 1 (goldLine (R := ℤ_[7]) 0) B) =
      ofList9 (add9L (coords9L B).2.1 (scale9L 3 (coords9L B).2.2)) := by
    rw [← goldLinePS_eq_evalV_PS 0 B]; simp only [goldLinePS, map_add, map_mul, map_ofNat, hy, hz, ofList9_add, ofList9_scale, Nat.cast_ofNat]
  fin_cases i
  · have ht := htan5 .V0 7277 14096 2910 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨hlin _ _ _ _ _ _ ht.1 ht.2.1 ht.2.2, hL1⟩
  · have ht := htan5 .V1 9474 2765 13873 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨hlin _ _ _ _ _ _ ht.1 ht.2.1 ht.2.2, hL1⟩
  · have ht := htan5 .V2 6182 1420 12569 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨hlin _ _ _ _ _ _ ht.1 ht.2.1 ht.2.2, hL1⟩
  · exact ⟨hlin 1 (-3) 2 1 16804 2 (by simp) (by rw [map_neg, map_ofNat]; decide) (by rw [map_ofNat]; rfl), hL1⟩
  · exact ⟨hlin 0 1 0 0 1 0 (by simp) (by simp) (by simp), hL0⟩
  · exact ⟨hlin 0 1 1 0 1 1 (by simp) (by simp) (by simp), hL0⟩

private lemma vacLineNumQ7_ne (i : Fin 6) :
    Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ i) ≠ 0 := by
  intro h0
  have hcheck : ∀ B : Disk11, Nat.mod ((vacLineNum9L i B).getD 0 0) 7 ≠ 0 → False := fun B hnz => by
    have hev := congrArg (fun v => Stage2.evalV 1 v (algebraMap ℤ_[7] ℚ_[7] (diskParam B 0).1)
      (algebraMap ℤ_[7] ℚ_[7] (diskParam B 0).2.1) (algebraMap ℤ_[7] ℚ_[7] (diskParam B 0).2.2)) h0
    rw [Stage2.evalV_zero, ← Stage2.mapV_evalV] at hev
    have hz : Stage2.evalV 1 (vacLineNumZ i) (diskParam B 0).1 (diskParam B 0).2.1 (diskParam B 0).2.2 = 0 :=
      PadicInt.coe_eq_zero.mp hev
    have hps : evalPS (7 * 0) (dvd_mul_right 7 0) (evalV_PS 1 (vacLineNumZ i) B) = 0 := by
      rwa [evalPS_evalV_PS]
    have hc0 : PowerSeries.coeff 0 (evalV_PS 1 (vacLineNumZ i) B) = 0 := by
      have : evalPSFun (7 * 0) (evalV_PS 1 (vacLineNumZ i) B) = 0 := hps
      rwa [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff] at this
    have hm5 := congrArg (fun s : ModSerN 9 => s.coeff ⟨0, by omega⟩) (toModSerN9_vacLine i B).1
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 (evalV_PS 1 (vacLineNumZ i) B)) = _ at hm5
    rw [hc0, map_zero] at hm5
    have h7 : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) ((vacLineNum9L i B).getD 0 0 : ZMod (7 ^ 5)) = 0 := by
      change ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) ((ofList9 (vacLineNum9L i B)).coeff ⟨0, by omega⟩) = 0
      rw [← hm5, map_zero]
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at h7
    exact hnz (Nat.mod_eq_zero_of_dvd h7)
  fin_cases i
  · exact hcheck .P3 (by decide +kernel)
  · exact hcheck .P3 (by decide +kernel)
  · exact hcheck .P3 (by decide +kernel)
  · exact hcheck .P3 (by decide +kernel)
  · exact hcheck .P1 (by decide +kernel)
  · exact hcheck .P1 (by decide +kernel)

private lemma vacLineDenQ7_ne (i : Fin 6) :
    Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineDenZ i) ≠ 0 := by
  have hL1 : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (L1_V1_b ℤ_[7]) = L1_V1_b ℚ_[7] := by
    ext t; simp [L1_V1_b, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
  have hL0 : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (goldLine (R := ℤ_[7]) 0) = goldLine (R := ℚ_[7]) 0 := by
    ext t; simp [goldLine, Stage2.mapV]
  fin_cases i
  · exact hL1.symm ▸ L1_V1_Q7_ne
  · exact hL1.symm ▸ L1_V1_Q7_ne
  · exact hL1.symm ▸ L1_V1_Q7_ne
  · exact hL1.symm ▸ L1_V1_Q7_ne
  · exact hL0.symm ▸ goldLine_ne_zero (F := ℚ_[7]) 0
  · exact hL0.symm ▸ goldLine_ne_zero (F := ℚ_[7]) 0

/-- The 6 vacant degree-1 function-field units `uVacLine i = vacLineNumZ i / vacLineDenZ i`. -/
noncomputable def uVacLine (i : Fin 6) : (Stage2.QfFuncField ℚ_[7])ˣ :=
  Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ i)) (vacLineNumQ7_ne i) /
  Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineDenZ i)) (vacLineDenQ7_ne i)

/-- The 10 tiny root disks of `L1..L6`. -/
def vacTinyDisk : Fin 10 → Disk11
  | 0 => .P4 | 1 => .V3 | 2 => .P1 | 3 => .V3 | 4 => .P2
  | 5 => .V3 | 6 => .V1 | 7 => .V2 | 8 => .P5 | 9 => .V2

/-- Exact mod-`7^4` values of the 10 tiny roots of `L1..L6`. -/
def vacTinyM4Nat : Fin 10 → ℕ
  | 0 => 24 | 1 => 1152 | 2 => 129 | 3 => 1474 | 4 => 192
  | 5 => 1520 | 6 => 1630 | 7 => 1838 | 8 => 636 | 9 => 2245

private lemma vacLine_exists_root (i : Fin 6) (B : Disk11) (m4 : ℕ)
    (h0 : Nat.mod ((vacLineNum9L i B).getD 0 0) 7 = 0)
    (h1 : Nat.mod ((vacLineNum9L i B).getD 1 0) 7 ≠ 0)
    (hm4 : evalModSer5AtSevenMul (ModSerN.toModSer5 (by omega) (ofList9 (vacLineNum9L i B))) (m4 : ZMod (7 ^ 5)) = 0) :
    ∃ m : ℤ_[7],
      (1 : ℤ) ≤ Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ i)) (vacLineNumQ7_ne i)
        (Stage2.ptPlace (diskParamPt B m)) ∧
      PadicInt.toZModPow 4 m = (m4 : ZMod (7 ^ 4)) := by
  let f := evalV_PS 1 (vacLineNumZ i) B
  have hf9 : toModSerN 9 f = ofList9 (vacLineNum9L i B) := (toModSerN9_vacLine i B).1
  have hc0 : PadicInt.toZModPow 5 (PowerSeries.coeff 0 f) = ((vacLineNum9L i B).getD 0 0 : ZMod (7 ^ 5)) :=
    congrArg (fun s : ModSerN 9 => s.coeff ⟨0, by omega⟩) hf9
  have hc1 : PadicInt.toZModPow 5 (PowerSeries.coeff 1 f) = ((vacLineNum9L i B).getD 1 0 : ZMod (7 ^ 5)) :=
    congrArg (fun s : ModSerN 9 => s.coeff ⟨1, by omega⟩) hf9
  have hf0 : PadicInt.toZMod (PowerSeries.coeff 0 f) = 0 := by
    rw [← toZMod_comp_toZModPow 5 (by omega), hc0, map_natCast, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero h0
  have hf1 : PadicInt.toZMod (PowerSeries.coeff 1 f) ≠ 0 := by
    rw [← toZMod_comp_toZModPow 5 (by omega), hc1, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun hd => h1 (Nat.mod_eq_zero_of_dvd hd)
  have hf5 : toModSer5 f = ModSerN.toModSer5 (by omega) (ofList9 (vacLineNum9L i B)) := by
    rw [toModSer5_eq_toModSerN (by omega : 5 ≤ 9), hf9]
  obtain ⟨m, hm0, hmod4⟩ := exists_evalPS_eq_zero_and_mod4 f hf0 hf1 m4 (by rwa [hf5])
  refine ⟨m, ?_, hmod4⟩
  have hpos : (0 : ℤ) < Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ i)) (vacLineNumQ7_ne i)
      (Stage2.ptPlace (diskParamPt B m)) := by
    rw [diskParamPt, Stage2.divHom_ptPlace_pos_iff]
    change Stage2.evalV 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ i))
      (algebraMap ℤ_[7] ℚ_[7] (diskParam B m).1) (algebraMap ℤ_[7] ℚ_[7] (diskParam B m).2.1)
      (algebraMap ℤ_[7] ℚ_[7] (diskParam B m).2.2) = 0
    rw [← Stage2.mapV_evalV]; rw [evalPS_evalV_PS] at hm0; rw [hm0, map_zero]
  omega

private lemma vacLine5_P5_root :
    ∃ m : ℤ_[7], m ≠ 0 ∧
      (1 : ℤ) ≤ Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ 5)) (vacLineNumQ7_ne 5)
        (Stage2.ptPlace (diskParamPt .P5 m)) ∧
      PadicInt.toZModPow 4 m = (636 : ZMod (7 ^ 4)) := by
  let f := evalV_PS 1 (vacLineNumZ 5) .P5
  have hf_eq : f = (diskSpec .P5).yPS + (diskSpec .P5).zPS := by
    dsimp only [f, vacLineNumZ]; rw [evalV_PS_linFormV1]; simp
  have hf0 : ∀ j < 1, PowerSeries.coeff j f = 0 := fun j hj => by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [hf_eq, map_add, (diskSpec .P5).coeff0_coords.2.1, (diskSpec .P5).coeff0_coords.2.2]; simp [diskSpec]
  let g := divXPowPS 1 f hf0
  have hg5 : toModSer5 g = ModSerN.toModSer5 (by omega) (modSerN9_shift 1 (by omega) (ofList9 (vacLineNum9L 5 .P5))) := by
    have hf9 := (toModSerN9_vacLine 5 .P5).1
    have h1 : toModSerN 5 g = modSerN9_shift 1 (by omega) (ofList9 (vacLineNum9L 5 .P5)) := by
      apply ModSerN.ext; funext j; change PadicInt.toZModPow 5 (PowerSeries.coeff j.1 (divXPowPS 1 f hf0)) = _
      rw [coeff_divXPowPS]
      exact congrArg (fun s : ModSerN 9 => s.coeff ⟨j.1 + 1, by omega⟩) hf9
    rw [toModSer5_eq_toModSerN (le_refl 5), h1]
  have hc0 : PadicInt.toZMod (PowerSeries.coeff 0 g) = 0 := by
    rw [← toZMod_comp_toZModPow 5 (by omega)]
    have h := congrArg ModSer5.c0 hg5; change PadicInt.toZModPow 5 (PowerSeries.coeff 0 g) = _ at h
    rw [h]; decide +kernel
  have hc1 : PadicInt.toZMod (PowerSeries.coeff 1 g) ≠ 0 := by
    rw [← toZMod_comp_toZModPow 5 (by omega)]
    have h := congrArg ModSer5.c1 hg5; change PadicInt.toZModPow 5 (PowerSeries.coeff 1 g) = _ at h
    rw [h]; decide +kernel
  obtain ⟨m, hm0, hmod4⟩ := exists_evalPS_eq_zero_and_mod4 g hc0 hc1 636 (by rw [hg5]; decide +kernel)
  have hm_ne : m ≠ 0 := fun h => by rw [h, map_zero] at hmod4; exact (by decide : (0 : ZMod (7 ^ 4)) ≠ 636) hmod4
  have hf_m : evalPS (7 * m) (dvd_mul_right 7 m) f = 0 := by
    have hfac := congrArg (evalPS (7 * m) (dvd_mul_right 7 m)) (eq_X_pow_mul_divXPowPS 1 f hf0)
    rw [map_mul, hm0, mul_zero] at hfac; exact hfac
  refine ⟨m, hm_ne, ?_, hmod4⟩
  have hpos : (0 : ℤ) < Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ 5)) (vacLineNumQ7_ne 5)
      (Stage2.ptPlace (diskParamPt .P5 m)) := by
    rw [diskParamPt, Stage2.divHom_ptPlace_pos_iff]
    change Stage2.evalV 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ 5))
      (algebraMap ℤ_[7] ℚ_[7] (diskParam .P5 m).1) (algebraMap ℤ_[7] ℚ_[7] (diskParam .P5 m).2.1)
      (algebraMap ℤ_[7] ℚ_[7] (diskParam .P5 m).2.2) = 0
    rw [← Stage2.mapV_evalV]; rw [evalPS_evalV_PS] at hf_m; rw [hf_m, map_zero]
  omega

/-- The 10 exact `ℤ_[7]` tiny roots of `L1..L6`, packaged cleanly via `Classical.choose`. -/
private noncomputable def vacTinySpec (t : Fin 10) :
    { m : ℤ_[7] // PadicInt.toZModPow 4 m = (vacTinyM4Nat t : ZMod (7 ^ 4)) ∧
      (t = 8 → m ≠ 0) ∧
      (1 : ℤ) ≤ Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7])
        (vacLineNumZ (match t with | 0 | 1 => 0 | 2 | 3 => 1 | 4 | 5 => 2 | 6 | 7 => 3 | 8 | 9 => 5)))
        (vacLineNumQ7_ne _) (Stage2.ptPlace (diskParamPt (vacTinyDisk t) m)) } :=
  match t with
  | 0 => let h := vacLine_exists_root 0 .P4 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
         ⟨h.choose, h.choose_spec.2, (fun he => absurd he (by decide)), h.choose_spec.1⟩
  | 1 => let h := vacLine_exists_root 0 .V3 1152 (by decide +kernel) (by decide +kernel) (by decide +kernel)
         ⟨h.choose, h.choose_spec.2, (fun he => absurd he (by decide)), h.choose_spec.1⟩
  | 2 => let h := vacLine_exists_root 1 .P1 129 (by decide +kernel) (by decide +kernel) (by decide +kernel)
         ⟨h.choose, h.choose_spec.2, (fun he => absurd he (by decide)), h.choose_spec.1⟩
  | 3 => let h := vacLine_exists_root 1 .V3 1474 (by decide +kernel) (by decide +kernel) (by decide +kernel)
         ⟨h.choose, h.choose_spec.2, (fun he => absurd he (by decide)), h.choose_spec.1⟩
  | 4 => let h := vacLine_exists_root 2 .P2 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
         ⟨h.choose, h.choose_spec.2, (fun he => absurd he (by decide)), h.choose_spec.1⟩
  | 5 => let h := vacLine_exists_root 2 .V3 1520 (by decide +kernel) (by decide +kernel) (by decide +kernel)
         ⟨h.choose, h.choose_spec.2, (fun he => absurd he (by decide)), h.choose_spec.1⟩
  | 6 => let h := vacLine_exists_root 3 .V1 1630 (by decide +kernel) (by decide +kernel) (by decide +kernel)
         ⟨h.choose, h.choose_spec.2, (fun he => absurd he (by decide)), h.choose_spec.1⟩
  | 7 => let h := vacLine_exists_root 3 .V2 1838 (by decide +kernel) (by decide +kernel) (by decide +kernel)
         ⟨h.choose, h.choose_spec.2, (fun he => absurd he (by decide)), h.choose_spec.1⟩
  | 8 => let h := vacLine5_P5_root
         ⟨h.choose, h.choose_spec.2.2, (fun _ => h.choose_spec.1), h.choose_spec.2.1⟩
  | 9 => let h := vacLine_exists_root 5 .V2 2245 (by decide +kernel) (by decide +kernel) (by decide +kernel)
         ⟨h.choose, h.choose_spec.2, (fun he => absurd he (by decide)), h.choose_spec.1⟩

noncomputable def vacTinyM (t : Fin 10) : ℤ_[7] := (vacTinySpec t).1

lemma toZModPow4_vacTinyM (t : Fin 10) :
    PadicInt.toZModPow 4 (vacTinyM t) = (vacTinyM4Nat t : ZMod (7 ^ 4)) := (vacTinySpec t).2.1

/-- Degree-0 tiny divisor `[B_t(m_t)] - [B_t(0)]` for each of the 10 roots of `L1..L6`. -/
noncomputable def vacTinyDiv (t : Fin 10) : Stage2.Div0 ℚ_[7] :=
  ⟨tinyDiv [(vacTinyDisk t, vacTinyM t, 0)], degDiv_tinyDiv _⟩

private lemma divHom_four_distinct_pts {L : Stage2.V 1 ℚ_[7]} (hL : L ≠ 0)
    {p1 p2 p3 p4 : Stage2.Place ℚ_[7]}
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : (1 : ℤ) ≤ Stage2.divHom 1 L hL p1) (h2 : (1 : ℤ) ≤ Stage2.divHom 1 L hL p2)
    (h3 : (1 : ℤ) ≤ Stage2.divHom 1 L hL p3) (h4 : (1 : ℤ) ≤ Stage2.divHom 1 L hL p4)
    (hd1 : Stage2.placeDeg p1 = 1) (hd2 : Stage2.placeDeg p2 = 1)
    (hd3 : Stage2.placeDeg p3 = 1) (hd4 : Stage2.placeDeg p4 = 1) :
    Stage2.divHom 1 L hL =
      Finsupp.single p1 (1 : ℤ) + Finsupp.single p2 1 + Finsupp.single p3 1 + Finsupp.single p4 1 := by
  let RHS := Finsupp.single p1 (1 : ℤ) + Finsupp.single p2 1 + Finsupp.single p3 1 + Finsupp.single p4 1
  have hle : RHS ≤ Stage2.divHom 1 L hL := fun pl => by
    simp only [RHS, Finsupp.add_apply, Finsupp.single_apply]
    by_cases e1 : p1 = pl
    · subst e1; simp [h12.symm, h13.symm, h14.symm]; exact h1
    · by_cases e2 : p2 = pl
      · subst e2; simp [e1, h23.symm, h24.symm]; exact h2
      · by_cases e3 : p3 = pl
        · subst e3; simp [e1, e2, h34.symm]; exact h3
        · by_cases e4 : p4 = pl
          · subst e4; simp [e1, e2, e3]; exact h4
          · simp [e1, e2, e3, e4]; exact Stage2.divHom_nonneg 1 L hL pl
  have hdeg : Stage2.degDiv RHS = Stage2.degDiv (Stage2.divHom 1 L hL) := by
    rw [Stage2.degDiv_divHom]; simp [RHS, Stage2.degDiv_single, hd1, hd2, hd3, hd4]
  exact (Stage2.eq_of_le_of_degDiv_eq hle hdeg).symm

/-- Public divisor of `Z = 0` in terms of `P0, P1, P2` (used here and in `DiskElimBridge3`). -/
lemma divHom_Z_V1_pts :
    Stage2.divHom 1 (Z_V1 ℚ_[7]) Z_V1_Q7_ne_zero =
      (2 : ℤ) • Finsupp.single (Stage2.Place.inf .P0) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 := by
  rw [divHom_Z_V1, Stage2.H_Z, ← Stage2.ptPlace_P0, ← Stage2.ptPlace_P1, ← Stage2.ptPlace_P2,
    ← diskParamPt_P1_zero, ← diskParamPt_P2_zero]
  ext v; simp [Stage2.ptPlace_P0]

/-- Exact divisor equations for all 6 vacant lines `uVacLine 0..5`! -/
theorem divFunc_uVacLine :
    (Stage2.divFunc (uVacLine 0) = (2 : ℤ) • baseAltQ7 .V0 + baseAltQ7 .P4 + baseAltQ7 .V3 + baseOffsetQ7 + vacTinyDiv 0 + vacTinyDiv 1) ∧
    (Stage2.divFunc (uVacLine 1) = (2 : ℤ) • baseAltQ7 .V1 + baseAltQ7 .P1 + baseAltQ7 .V3 + baseOffsetQ7 + vacTinyDiv 2 + vacTinyDiv 3) ∧
    (Stage2.divFunc (uVacLine 2) = (2 : ℤ) • baseAltQ7 .V2 + baseAltQ7 .P2 + baseAltQ7 .V3 + baseOffsetQ7 + vacTinyDiv 4 + vacTinyDiv 5) ∧
    (Stage2.divFunc (uVacLine 3) = baseAltQ7 .P4 + baseAltQ7 .P6 + baseAltQ7 .V1 + baseAltQ7 .V2 + baseOffsetQ7 + vacTinyDiv 6 + vacTinyDiv 7) ∧
    (Stage2.divFunc (uVacLine 4) = baseAltQ7 .P3 + baseAltQ7 .V0 + baseAltQ7 .V1 + baseOffsetQ7) ∧
    (Stage2.divFunc (uVacLine 5) = (2 : ℤ) • baseAltQ7 .P5 + baseAltQ7 .V2 + baseOffsetQ7 + vacTinyDiv 8 + vacTinyDiv 9) := by
  have hraw : ∀ i : Fin 6, Stage2.divFuncRaw (uVacLine i) =
      Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ i)) (vacLineNumQ7_ne i) -
      Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineDenZ i)) (vacLineDenQ7_ne i) := fun i => by
    ext v; simp only [uVacLine, Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
  have hL1_den : ∀ i : Fin 6, (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) →
      Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineDenZ i)) (vacLineDenQ7_ne i) =
      D0_altQ7 + RLineF ℚ_[7] 0 := fun i hi => by
    have heq : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineDenZ i) = L1_V1_b ℚ_[7] := by
      rcases hi with rfl | rfl | rfl | rfl <;> (ext t; simp [vacLineDenZ, L1_V1_b, Stage2.linFormV1, Stage2.mapV, Stage2.monToV])
    have hcongr : Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineDenZ i)) (vacLineDenQ7_ne i) =
        Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne := by
      generalize_proofs hp1; revert hp1; rw [heq]; intro _; rfl
    rw [hcongr, D0_altQ7]; abel
  have hL0_den : ∀ i : Fin 6, (i = 4 ∨ i = 5) →
      Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineDenZ i)) (vacLineDenQ7_ne i) =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) 1 + RLineF ℚ_[7] 0 := fun i hi => by
    have heq : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineDenZ i) = goldLine 0 := by
      rcases hi with rfl | rfl <;> (ext t; simp [vacLineDenZ, goldLine, Stage2.mapV])
    have hdiv_congr : ∀ {u v : Stage2.V 1 ℚ_[7]} (h : u = v) (hu : u ≠ 0) (hv : v ≠ 0),
        Stage2.divHom 1 u hu = Stage2.divHom 1 v hv := by rintro _ _ rfl _ _; rfl
    rw [hdiv_congr heq _ (goldLine_ne_zero 0), RLineF, show Stage2.ptPlace (goldBasePt ℚ_[7] 0) = Stage2.ptPlace (diskParamPt .P0 0) by
      change Stage2.ptPlace (Stage2.P0_pt ℚ_[7]) = _; rw [Stage2.ptPlace_P0, ← ptPlace_diskParamPt_inf .P0]; rfl]; abel
  have hvan0 : ∀ (i : Fin 6) (B : Disk11),
      Stage2.evalV 1 (vacLineNumZ i) (diskParam B 0).1 (diskParam B 0).2.1 (diskParam B 0).2.2 = 0 →
      (1 : ℤ) ≤ Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ i)) (vacLineNumQ7_ne i)
        (Stage2.ptPlace (diskParamPt B 0)) := fun i B hv => by
    have hpos : (0 : ℤ) < Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ i)) (vacLineNumQ7_ne i)
        (Stage2.ptPlace (diskParamPt B 0)) := by
      rw [diskParamPt, Stage2.divHom_ptPlace_pos_iff]
      change Stage2.evalV 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ i))
        (algebraMap ℤ_[7] ℚ_[7] (diskParam B 0).1) (algebraMap ℤ_[7] ℚ_[7] (diskParam B 0).2.1)
        (algebraMap ℤ_[7] ℚ_[7] (diskParam B 0).2.2) = 0
      rw [← Stage2.mapV_evalV, hv, map_zero]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext; change Stage2.divFuncRaw (uVacLine 0) = _
    rw [hraw 0, hL1_den 0 (Or.inl rfl),
      tanLine_div_eq_two_pts (by decide) (by decide) (by decide) (vacLineNumQ7_ne 0)
        (tanLine_ord_ge_two_disk .V0 0 (vacLineNumQ7_ne 0)) (vacTinySpec 0).2.2.2 (vacTinySpec 1).2.2.2]
    change _ = (2 : ℤ) • (Finsupp.single _ 1 - D0_altQ7) + (Finsupp.single _ 1 - D0_altQ7) +
      (Finsupp.single _ 1 - D0_altQ7) + ((3 : ℤ) • D0_altQ7 - RLineF ℚ_[7] 0) +
      tinyDiv [(.P4, vacTinyM 0, 0)] + tinyDiv [(.V3, vacTinyM 1, 0)]
    simp only [tinyDiv, add_zero, vacTinyM, vacTinyDisk]; ext v
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  · apply Subtype.ext; change Stage2.divFuncRaw (uVacLine 1) = _
    rw [hraw 1, hL1_den 1 (Or.inr (Or.inl rfl)),
      tanLine_div_eq_two_pts (by decide) (by decide) (by decide) (vacLineNumQ7_ne 1)
        (tanLine_ord_ge_two_disk .V1 0 (vacLineNumQ7_ne 1)) (vacTinySpec 2).2.2.2 (vacTinySpec 3).2.2.2]
    change _ = (2 : ℤ) • (Finsupp.single _ 1 - D0_altQ7) + (Finsupp.single _ 1 - D0_altQ7) +
      (Finsupp.single _ 1 - D0_altQ7) + ((3 : ℤ) • D0_altQ7 - RLineF ℚ_[7] 0) +
      tinyDiv [(.P1, vacTinyM 2, 0)] + tinyDiv [(.V3, vacTinyM 3, 0)]
    simp only [tinyDiv, add_zero, vacTinyM, vacTinyDisk]; ext v
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  · apply Subtype.ext; change Stage2.divFuncRaw (uVacLine 2) = _
    rw [hraw 2, hL1_den 2 (Or.inr (Or.inr (Or.inl rfl))),
      tanLine_div_eq_two_pts (by decide) (by decide) (by decide) (vacLineNumQ7_ne 2)
        (tanLine_ord_ge_two_disk .V2 0 (vacLineNumQ7_ne 2)) (vacTinySpec 4).2.2.2 (vacTinySpec 5).2.2.2]
    change _ = (2 : ℤ) • (Finsupp.single _ 1 - D0_altQ7) + (Finsupp.single _ 1 - D0_altQ7) +
      (Finsupp.single _ 1 - D0_altQ7) + ((3 : ℤ) • D0_altQ7 - RLineF ℚ_[7] 0) +
      tinyDiv [(.P2, vacTinyM 4, 0)] + tinyDiv [(.V3, vacTinyM 5, 0)]
    simp only [tinyDiv, add_zero, vacTinyM, vacTinyDisk]; ext v
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  · apply Subtype.ext; change Stage2.divFuncRaw (uVacLine 3) = _
    have hP4 : (1 : ℤ) ≤ Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ 3)) (vacLineNumQ7_ne 3)
        (Stage2.ptPlace (diskParamPt .P4 0)) := hvan0 3 .P4 (by
      rw [vacLineNumZ, diskParam, Stage2.evalV_linFormV1 _ _ _ _ _ _ ((diskSpec .P4).qfPoly_param 0)]
      have hx : ((diskSpec .P4).param 0).1 = 1 := by
        change evalPSFun (7 * 0) (diskSpec .P4).xPS = 1; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P4).coeff0_coords.1]; rfl
      have hy : ((diskSpec .P4).param 0).2.1 = 1 := by
        change evalPSFun (7 * 0) (diskSpec .P4).yPS = 1; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P4).coeff0_coords.2.1]; rfl
      have hz : ((diskSpec .P4).param 0).2.2 = 1 := by
        change evalPSFun (7 * 0) (diskSpec .P4).zPS = 1; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P4).coeff0_coords.2.2]; rfl
      rw [hx, hy, hz]; ring)
    have hP6 : (1 : ℤ) ≤ Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ 3)) (vacLineNumQ7_ne 3)
        (Stage2.ptPlace (diskParamPt .P6 0)) := hvan0 3 .P6 (by
      rw [vacLineNumZ, diskParam, Stage2.evalV_linFormV1 _ _ _ _ _ _ ((diskSpec .P6).qfPoly_param 0)]
      have hx : ((diskSpec .P6).param 0).1 = 1 := by
        change evalPSFun (7 * 0) (diskSpec .P6).xPS = 1; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P6).coeff0_coords.1]; rfl
      have hy : ((diskSpec .P6).param 0).2.1 = 3 * inv5Z7 := by
        change evalPSFun (7 * 0) (diskSpec .P6).yPS = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P6).coeff0_coords.2.1]; rfl
      have hz : ((diskSpec .P6).param 0).2.2 = 2 * inv5Z7 := by
        change evalPSFun (7 * 0) (diskSpec .P6).zPS = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P6).coeff0_coords.2.2]; rfl
      rw [hx, hy, hz]; linear_combination -five_mul_inv5Z7)
    rw [hraw 3, hL1_den 3 (Or.inr (Or.inr (Or.inr rfl))),
      divHom_four_distinct_pts (vacLineNumQ7_ne 3)
        (fun h => (by decide : Disk11.P4 ≠ .P6) (ptPlace_diskParamPt_inj h).1)
        (fun h => (by decide : Disk11.P4 ≠ .V1) (ptPlace_diskParamPt_inj h).1)
        (fun h => (by decide : Disk11.P4 ≠ .V2) (ptPlace_diskParamPt_inj h).1)
        (fun h => (by decide : Disk11.P6 ≠ .V1) (ptPlace_diskParamPt_inj h).1)
        (fun h => (by decide : Disk11.P6 ≠ .V2) (ptPlace_diskParamPt_inj h).1)
        (fun h => (by decide : Disk11.V1 ≠ .V2) (ptPlace_diskParamPt_inj h).1)
        hP4 hP6 (vacTinySpec 6).2.2.2 (vacTinySpec 7).2.2.2
        (Stage2.placeDeg_ptPlace _) (Stage2.placeDeg_ptPlace _) (Stage2.placeDeg_ptPlace _) (Stage2.placeDeg_ptPlace _)]
    change _ = (Finsupp.single _ 1 - D0_altQ7) + (Finsupp.single _ 1 - D0_altQ7) +
      (Finsupp.single _ 1 - D0_altQ7) + (Finsupp.single _ 1 - D0_altQ7) +
      ((3 : ℤ) • D0_altQ7 - RLineF ℚ_[7] 0) + tinyDiv [(.V1, vacTinyM 6, 0)] + tinyDiv [(.V2, vacTinyM 7, 0)]
    simp only [tinyDiv, add_zero, vacTinyM, vacTinyDisk]; ext v
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  · apply Subtype.ext; change Stage2.divFuncRaw (uVacLine 4) = _
    have hY_eq : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ 4) = Y_V1 ℚ_[7] := by
      ext t; simp [vacLineNumZ, Y_V1, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
    have hdivY : Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ 4)) (vacLineNumQ7_ne 4) =
        Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) 1 + Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 +
        Finsupp.single (Stage2.ptPlace (diskParamPt .V0 0)) 1 + Finsupp.single (Stage2.ptPlace (diskParamPt .V1 0)) 1 := by
      have hdiv_congr : ∀ {u v : Stage2.V 1 ℚ_[7]} (h : u = v) (hu : u ≠ 0) (hv : v ≠ 0),
          Stage2.divHom 1 u hu = Stage2.divHom 1 v hv := by rintro _ _ rfl _ _; rfl
      rw [hdiv_congr hY_eq _ Y_V1_Q7_ne_zero]
      have hv := vacant_V1_relation
      have hsub : Stage2.divFuncRaw (Stage2.toFuncFieldUnit 1 (Y_V1 ℚ_[7]) Y_V1_Q7_ne_zero /
          Stage2.toFuncFieldUnit 1 (Z_V1 ℚ_[7]) Z_V1_Q7_ne_zero) =
          Stage2.divHom 1 (Y_V1 ℚ_[7]) Y_V1_Q7_ne_zero - Stage2.divHom 1 (Z_V1 ℚ_[7]) Z_V1_Q7_ne_zero := by
        ext v; simp [Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div]
      rw [hsub, divHom_Z_V1_pts, ← ptPlace_diskParamPt_inf .P0] at hv
      dsimp only [infPlaceToDisk] at hv
      ext v; have hvv := congrFun (congrArg DFunLike.coe hv) v
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hvv ⊢; linear_combination hvv
    rw [hraw 4, hL0_den 4 (Or.inl rfl), hdivY]
    change _ = (Finsupp.single _ 1 - D0_altQ7) + (Finsupp.single _ 1 - D0_altQ7) +
      (Finsupp.single _ 1 - D0_altQ7) + ((3 : ℤ) • D0_altQ7 - RLineF ℚ_[7] 0)
    ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  · apply Subtype.ext; change Stage2.divFuncRaw (uVacLine 5) = _
    have hP0 : (1 : ℤ) ≤ Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ 5)) (vacLineNumQ7_ne 5)
        (Stage2.ptPlace (diskParamPt .P0 0)) := hvan0 5 .P0 (by
      rw [vacLineNumZ, diskParam, Stage2.evalV_linFormV1 _ _ _ _ _ _ ((diskSpec .P0).qfPoly_param 0)]
      have hy : ((diskSpec .P0).param 0).2.1 = 0 := by
        change evalPSFun (7 * 0) (diskSpec .P0).yPS = 0; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P0).coeff0_coords.2.1]; rfl
      have hz : ((diskSpec .P0).param 0).2.2 = 0 := by
        change evalPSFun (7 * 0) (diskSpec .P0).zPS = 0; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P0).coeff0_coords.2.2]; rfl
      rw [hy, hz]; ring)
    have hP5 : (1 : ℤ) ≤ Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (vacLineNumZ 5)) (vacLineNumQ7_ne 5)
        (Stage2.ptPlace (diskParamPt .P5 0)) := hvan0 5 .P5 (by
      rw [vacLineNumZ, diskParam, Stage2.evalV_linFormV1 _ _ _ _ _ _ ((diskSpec .P5).qfPoly_param 0)]
      have hy : ((diskSpec .P5).param 0).2.1 = -1 := by
        change evalPSFun (7 * 0) (diskSpec .P5).yPS = -1; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P5).coeff0_coords.2.1]; rfl
      have hz : ((diskSpec .P5).param 0).2.2 = 1 := by
        change evalPSFun (7 * 0) (diskSpec .P5).zPS = 1; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P5).coeff0_coords.2.2]; rfl
      rw [hy, hz]; ring)
    have hne5 : Stage2.ptPlace (diskParamPt .P5 0) ≠ Stage2.ptPlace (diskParamPt .P5 (vacTinyM 8)) := fun h =>
      (vacTinySpec 8).2.2.1 rfl (ptPlace_diskParamPt_inj h).2.symm
    rw [hraw 5, hL0_den 5 (Or.inr rfl),
      divHom_four_distinct_pts (vacLineNumQ7_ne 5)
        (fun h => (by decide : Disk11.P0 ≠ .P5) (ptPlace_diskParamPt_inj h).1)
        (fun h => (by decide : Disk11.P0 ≠ .P5) (ptPlace_diskParamPt_inj h).1)
        (fun h => (by decide : Disk11.P0 ≠ .V2) (ptPlace_diskParamPt_inj h).1)
        hne5
        (fun h => (by decide : Disk11.P5 ≠ .V2) (ptPlace_diskParamPt_inj h).1)
        (fun h => (by decide : Disk11.P5 ≠ .V2) (ptPlace_diskParamPt_inj h).1)
        hP0 hP5 (vacTinySpec 8).2.2.2 (vacTinySpec 9).2.2.2
        (Stage2.placeDeg_ptPlace _) (Stage2.placeDeg_ptPlace _) (Stage2.placeDeg_ptPlace _) (Stage2.placeDeg_ptPlace _)]
    change _ = (2 : ℤ) • (Finsupp.single _ 1 - D0_altQ7) + (Finsupp.single _ 1 - D0_altQ7) +
      ((3 : ℤ) • D0_altQ7 - RLineF ℚ_[7] 0) + tinyDiv [(.P5, vacTinyM 8, 0)] + tinyDiv [(.V2, vacTinyM 9, 0)]
    simp only [tinyDiv, add_zero, vacTinyM, vacTinyDisk]; ext v
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring

/-- Avoidance table: `vacLineAvoids i B = true` iff `B` is outside the support of `uVacLine i`. -/
def vacLineAvoids (i : Fin 6) (B : Disk11) : Bool :=
  match i with
  | 0 => B != .V0 && B != .P4 && B != .V3
  | 1 => B != .V1 && B != .P1 && B != .V3
  | 2 => B != .V2 && B != .P2 && B != .V3
  | 3 => B != .P4 && B != .P6 && B != .V1 && B != .V2
  | 4 => B != .P3 && B != .V0 && B != .V1
  | 5 => B != .P5 && B != .V2

lemma vacLine_order_spec (i : Fin 6) (B : Disk11) (hav : vacLineAvoids i B = true) :
    (∀ j < vacLineOrd i B, PowerSeries.coeff j (evalV_PS 1 (vacLineNumZ i) B) = 0) ∧
    (∀ j < vacLineOrd i B, PowerSeries.coeff j (evalV_PS 1 (vacLineDenZ i) B) = 0) ∧
    PadicInt.toZMod (PowerSeries.coeff (vacLineOrd i B) (evalV_PS 1 (vacLineNumZ i) B)) ≠ 0 ∧
    PadicInt.toZMod (PowerSeries.coeff (vacLineOrd i B) (evalV_PS 1 (vacLineDenZ i) B)) ≠ 0 := by
  have hu : PadicInt.toZMod (PowerSeries.coeff (vacLineOrd i B) (evalV_PS 1 (vacLineNumZ i) B)) ≠ 0 ∧
      PadicInt.toZMod (PowerSeries.coeff (vacLineOrd i B) (evalV_PS 1 (vacLineDenZ i) B)) ≠ 0 := by
    have hlt : vacLineOrd i B < 9 := lt_of_le_of_lt (vacLineOrd_le_four i B) (by omega)
    rw [← toZMod_comp_toZModPow 5 (by omega), ← toZMod_comp_toZModPow 5 (by omega)]
    have hN : PadicInt.toZModPow 5 (PowerSeries.coeff (vacLineOrd i B) (evalV_PS 1 (vacLineNumZ i) B)) =
        ((vacLineNum9L i B).getD (vacLineOrd i B) 0 : ZMod (7 ^ 5)) :=
      congrArg (fun s : ModSerN 9 => s.coeff ⟨vacLineOrd i B, hlt⟩) (toModSerN9_vacLine i B).1
    have hD : PadicInt.toZModPow 5 (PowerSeries.coeff (vacLineOrd i B) (evalV_PS 1 (vacLineDenZ i) B)) =
        ((vacLineDen9L i B).getD (vacLineOrd i B) 0 : ZMod (7 ^ 5)) :=
      congrArg (fun s : ModSerN 9 => s.coeff ⟨vacLineOrd i B, hlt⟩) (toModSerN9_vacLine i B).2
    rw [hN, hD]
    have hchk : ∀ n : ℕ, Nat.mod n 7 ≠ 0 → ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (n : ZMod (7 ^ 5)) ≠ 0 :=
      fun n hn h0 => by rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0; exact hn (Nat.mod_eq_zero_of_dvd h0)
    refine ⟨hchk _ ?_, hchk _ ?_⟩
    · fin_cases i <;> cases B <;> first | exact absurd hav (by decide) | decide +kernel
    · fin_cases i <;> cases B <;> first | exact absurd hav (by decide) | decide +kernel
  refine ⟨?_, ?_, hu.1, hu.2⟩
  · intro j hj
    by_cases h45 : B = .P0 ∧ (i = 4 ∨ i = 5)
    · rcases h45 with ⟨rfl, rfl | rfl⟩
      · obtain rfl : j = 0 := by simp [vacLineOrd] at hj; omega
        rw [vacLineNumZ, evalV_PS_linFormV1]; simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero]
        rw [(diskSpec .P0).coeff0_coords.2.1]; rfl
      · obtain rfl : j = 0 := by simp [vacLineOrd] at hj; omega
        rw [vacLineNumZ, evalV_PS_linFormV1]; simp only [map_zero, map_one, zero_mul, one_mul, zero_add, map_add]
        rw [(diskSpec .P0).coeff0_coords.2.1, (diskSpec .P0).coeff0_coords.2.2]; simp [diskSpec]
    · simp [vacLineOrd, h45] at hj
  · intro j hj
    by_cases h45 : B = .P0 ∧ (i = 4 ∨ i = 5)
    · rcases h45 with ⟨rfl, rfl | rfl⟩ <;>
        (obtain rfl : j = 0 := by simp [vacLineOrd] at hj; omega
         rw [vacLineDenZ, ← goldLinePS_eq_evalV_PS 0 .P0]; simp only [goldLinePS, map_add,
           ← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul]
         rw [(diskSpec .P0).coeff0_coords.2.1, (diskSpec .P0).coeff0_coords.2.2]; simp [diskSpec])
    · simp [vacLineOrd, h45] at hj

lemma h7LocQ7_tiny_uVacLine (i : Fin 6) (B : Disk11) (hav : vacLineAvoids i B = true) (m1 m0 : ℤ_[7]) :
    let hspec := vacLine_order_spec i B hav
    let qN := divXPowPS (vacLineOrd i B) (evalV_PS 1 (vacLineNumZ i) B) hspec.1
    let qD := divXPowPS (vacLineOrd i B) (evalV_PS 1 (vacLineDenZ i) B) hspec.2.1
    have hqN : PadicInt.toZMod (PowerSeries.constantCoeff qN) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact hspec.2.2.1
    have hqD : PadicInt.toZMod (PowerSeries.constantCoeff qD) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact hspec.2.2.2
    let dlog := derivPS qN * invUnitPS qN hqN - derivPS qD * invUnitPS qD hqD
    Disjoint (tinyDiv [(B, m1, m0)]).support (Stage2.divFuncRaw (uVacLine i)).support ∧
    h7LocQ7 ⟨tinyDiv [(B, m1, m0)], degDiv_tinyDiv _⟩ (Stage2.divFunc (uVacLine i)) =
      intPS dlog m1 - intPS dlog m0 ∧
    PadicInt.toZModPow 5 (h7LocQ7 ⟨tinyDiv [(B, m1, m0)], degDiv_tinyDiv _⟩ (Stage2.divFunc (uVacLine i))) =
      intModSerN4 (dlogModSerN4_of_N9 (vacLineOrd i B) (vacLineOrd_le_four i B)
        (ofList9 (vacLineNum9L i B)) (ofList9 (vacLineDen9L i B))) (PadicInt.toZModPow 5 m1) -
      intModSerN4 (dlogModSerN4_of_N9 (vacLineOrd i B) (vacLineOrd_le_four i B)
        (ofList9 (vacLineNum9L i B)) (ofList9 (vacLineDen9L i B))) (PadicInt.toZModPow 5 m0) := by
  intro hspec qN qD hqN hqD dlog
  have hdiv := h7LocQ7_divFunc_tinyDiv1_of_divXPowPS B (uVacLine i) (vacLineOrd i B)
    (evalV_PS 1 (vacLineNumZ i) B) (evalV_PS 1 (vacLineDenZ i) B)
    hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2
    (fun m => ptLaurentEmb_toFuncField_div_Z7 B m 1 (vacLineNumZ i) (vacLineDenZ i) (vacLineNumQ7_ne i) (vacLineDenQ7_ne i))
    m1 m0
  have hsym : h7LocQ7 ⟨tinyDiv [(B, m1, m0)], degDiv_tinyDiv _⟩ (Stage2.divFunc (uVacLine i)) =
      intPS dlog m1 - intPS dlog m0 := by
    rw [h7LocQ7_symm _ (Stage2.divFunc (uVacLine i))]; exact hdiv.2
  refine ⟨hdiv.1.symm, hsym, ?_⟩
  have hd4 : toModSerN 4 dlog = dlogModSerN4_of_N9 (vacLineOrd i B) (vacLineOrd_le_four i B)
      (ofList9 (vacLineNum9L i B)) (ofList9 (vacLineDen9L i B)) := by
    have h1 := toModSerN4_dlog_divXPowPS (vacLineOrd i B) (vacLineOrd_le_four i B)
      (evalV_PS 1 (vacLineNumZ i) B) (evalV_PS 1 (vacLineDenZ i) B) hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2
    rw [(toModSerN9_vacLine i B).1, (toModSerN9_vacLine i B).2] at h1; exact h1
  rw [hsym, map_sub, toZModPow5_intPS_eq_intModSerN4, toZModPow5_intPS_eq_intModSerN4, hd4]

lemma h7LocQ7_baseDiv0_uVacLine (i : Fin 6) (B : Disk11) (hav : vacLineAvoids i B = true) :
    Disjoint (baseDiv0Q7 B).1.support (Stage2.divFuncRaw (uVacLine i)).support ∧
    PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 B) (Stage2.divFunc (uVacLine i))) =
      let nB : ZMod (7 ^ 5) := ((vacLineNum9L i B).getD (vacLineOrd i B) 0 : ZMod (7 ^ 5))
      let dB : ZMod (7 ^ 5) := ((vacLineDen9L i B).getD (vacLineOrd i B) 0 : ZMod (7 ^ 5))
      let n0 : ZMod (7 ^ 5) := ((vacLineNum9L i .P0).getD (vacLineOrd i .P0) 0 : ZMod (7 ^ 5))
      let d0 : ZMod (7 ^ 5) := ((vacLineDen9L i .P0).getD (vacLineOrd i .P0) 0 : ZMod (7 ^ 5))
      log7Mod5 (nB * dB⁻¹) - log7Mod5 (n0 * d0⁻¹) := by
  have hav0 : vacLineAvoids i .P0 = true := by fin_cases i <;> decide
  have hspecB := vacLine_order_spec i B hav
  have hspec0 := vacLine_order_spec i .P0 hav0
  have hdiv := h7LocQ7_divFunc_baseDiv0Q7_of_divXPowPS B (uVacLine i)
    (vacLineOrd i B) (vacLineOrd i .P0)
    (evalV_PS 1 (vacLineNumZ i) B) (evalV_PS 1 (vacLineDenZ i) B)
    (evalV_PS 1 (vacLineNumZ i) .P0) (evalV_PS 1 (vacLineDenZ i) .P0)
    hspecB.1 hspecB.2.1 hspecB.2.2.1 hspecB.2.2.2 hspec0.1 hspec0.2.1 hspec0.2.2.1 hspec0.2.2.2
    (ptLaurentEmb_toFuncField_div_Z7 B 0 1 (vacLineNumZ i) (vacLineDenZ i) (vacLineNumQ7_ne i) (vacLineDenQ7_ne i))
    (ptLaurentEmb_toFuncField_div_Z7 .P0 0 1 (vacLineNumZ i) (vacLineDenZ i) (vacLineNumQ7_ne i) (vacLineDenQ7_ne i))
  refine ⟨hdiv.1.symm, ?_⟩
  rw [h7LocQ7_symm _ (Stage2.divFunc (uVacLine i)), hdiv.2, map_sub,
    toZModPow5_log7_div_Z7 _ _ hspecB.2.2.1 hspecB.2.2.2,
    toZModPow5_log7_div_Z7 _ _ hspec0.2.2.1 hspec0.2.2.2]
  have hc : ∀ (D : Disk11),
      PadicInt.toZModPow 5 (PowerSeries.coeff (vacLineOrd i D) (evalV_PS 1 (vacLineNumZ i) D)) =
        ((vacLineNum9L i D).getD (vacLineOrd i D) 0 : ZMod (7 ^ 5)) ∧
      PadicInt.toZModPow 5 (PowerSeries.coeff (vacLineOrd i D) (evalV_PS 1 (vacLineDenZ i) D)) =
        ((vacLineDen9L i D).getD (vacLineOrd i D) 0 : ZMod (7 ^ 5)) := fun D =>
    ⟨congrArg (fun s : ModSerN 9 => s.coeff ⟨vacLineOrd i D, lt_of_le_of_lt (vacLineOrd_le_four i D) (by omega)⟩) (toModSerN9_vacLine i D).1,
     congrArg (fun s : ModSerN 9 => s.coeff ⟨vacLineOrd i D, lt_of_le_of_lt (vacLineOrd_le_four i D) (by omega)⟩) (toModSerN9_vacLine i D).2⟩
  rw [(hc B).1, (hc B).2, (hc .P0).1, (hc .P0).2]

/-! ### The 11 Collision-Free Vacant Combos Covering ALL 40 `(V ∈ {V0..V3}, B ≠ V)` Pairs -/

/-- The 7 rational disks indexed by `Fin 7`. -/
def ratDisk : Fin 7 → Disk11
  | 0 => .P0 | 1 => .P1 | 2 => .P2 | 3 => .P3 | 4 => .P4 | 5 => .P5 | 6 => .P6

lemma isRatDisk_ratDisk (r : Fin 7) : IsRatDisk (ratDisk r) := by
  fin_cases r <;> simp [ratDisk, IsRatDisk]

/-- Target vacant disk for each of the 11 combos. -/
def vacComboTarget : Fin 11 → Disk11
  | 0 | 1 | 2 | 3 => .V0
  | 4 | 5 | 6 => .V1
  | 7 | 8 => .V2
  | 9 | 10 => .V3

/-- Multiplier (`1, 2`, or `4` — all 7-adic units!) for each of the 11 combos. -/
def vacComboMult : Fin 11 → ℤ
  | 0 | 4 | 7 | 9 => 1
  | 1 | 2 | 5 | 10 => 2
  | 3 | 6 | 8 => 4

/-- Inverse of `vacComboMult idx` in `ZMod (7^5)`. -/
def vacComboInv5 (idx : Fin 11) : ZMod (7 ^ 5) :=
  match vacComboMult idx with
  | 1 => 1
  | 2 => 8404
  | _ => 4202

lemma vacComboInv5_mul (idx : Fin 11) :
    vacComboInv5 idx * (vacComboMult idx : ZMod (7 ^ 5)) = 1 := by
  fin_cases idx <;> decide

/-- Inverse of `vacComboMult idx` in `ℤ_[7]`. -/
noncomputable def vacComboInvZ7 (idx : Fin 11) : ℤ_[7] :=
  invOfToZModNeZero (vacComboMult idx : ℤ_[7]) (by
    fin_cases idx <;> (simp only [vacComboMult, Int.cast_one, Int.cast_ofNat, map_one, map_ofNat]; decide))

lemma vacComboInvZ7_mul (idx : Fin 11) :
    vacComboInvZ7 idx * (vacComboMult idx : ℤ_[7]) = 1 :=
  invOfToZModNeZero_mul _ _

/-- Line coefficients `c_0..c_5` on `uVacLine 0..5` for each of the 11 combos. -/
def vacComboLC : Fin 11 → Fin 6 → ℤ
  | 0 => ![0, 0, 0, -1, 1, 1]
  | 1 => ![1, 0, -1, 0, 0, 2]
  | 2 => ![0, -1, 1, 0, 2, -2]
  | 3 => ![1, -1, 0, 0, 2, 0]
  | 4 => ![0, 0, 0, 1, 0, -1]
  | 5 => ![0, 1, -1, 0, 0, 2]
  | 6 => ![-1, 1, 0, 0, 2, 0]
  | 7 => ![0, 0, 0, 0, 0, 1]
  | 8 => ![0, -1, 1, 2, 0, 0]
  | 9 => ![0, 0, 1, 0, 0, -2]
  | 10 => ![1, 1, 0, 0, -2, 0]

/-- Rational `baseAlt` coefficients induced by `vacComboLC`. -/
def vacComboRC (idx : Fin 11) : Fin 7 → ℤ :=
  let c := vacComboLC idx
  ![0, c 1, c 2, c 4, c 0 + c 3, 2 * c 5, c 3]

/-- `baseOffsetQ7` coefficient induced by `vacComboLC`. -/
def vacComboOff (idx : Fin 11) : ℤ := ∑ i : Fin 6, vacComboLC idx i

/-- Tiny shift coefficients on `vacTinyDiv 0..9` induced by `vacComboLC`. -/
def vacComboTC (idx : Fin 11) : Fin 10 → ℤ :=
  let c := vacComboLC idx
  ![c 0, c 0, c 1, c 1, c 2, c 2, c 3, c 3, c 5, c 5]

/-- Decidable check that disk `B` avoids every active line, rational disk, and tiny root in combo `idx`. -/
def vacComboAvoids (idx : Fin 11) (B : Disk11) : Bool :=
  (List.finRange 6).all (fun i => decide (vacComboLC idx i = 0) || vacLineAvoids i B) &&
  (List.finRange 7).all (fun r => decide (vacComboRC idx r = 0) || (B != ratDisk r)) &&
  (List.finRange 10).all (fun t => decide (vacComboTC idx t = 0) || (B != vacTinyDisk t))

/-- Selector picking a valid collision-free combo `Fin 11` for ANY `(V ∈ {V0..V3}, B ≠ V)`. -/
def vacComboFor (V B : Disk11) : Fin 11 :=
  match V with
  | .V0 =>
    match B with
    | .P0 | .P1 | .P2 | .V3 => 0
    | .P3 | .P6 | .V1 => 1
    | .P4 => 2
    | _ => 3
  | .V1 =>
    match B with
    | .P0 | .P1 | .P2 | .P3 | .V0 | .V3 => 4
    | .P4 | .P6 => 5
    | _ => 6
  | .V2 => if B = .P5 then 8 else 7
  | .V3 => match B with | .P2 | .P5 | .V2 => 10 | _ => 9
  | _ => 0

lemma vacComboFor_spec (V B : Disk11) (hV : V = .V0 ∨ V = .V1 ∨ V = .V2 ∨ V = .V3) (hBV : B ≠ V) :
    vacComboTarget (vacComboFor V B) = V ∧ vacComboAvoids (vacComboFor V B) B = true := by
  rcases hV with rfl | rfl | rfl | rfl <;> cases B <;>
    first | exact absurd rfl hBV | exact ⟨rfl, by decide +kernel⟩

theorem vacCombo_div_eq (idx : Fin 11) :
    vacComboMult idx • baseAltQ7 (vacComboTarget idx) =
      (∑ i : Fin 6, vacComboLC idx i • Stage2.divFunc (uVacLine i)) -
      (∑ r : Fin 7, vacComboRC idx r • baseAltQ7 (ratDisk r)) -
      (vacComboOff idx • baseOffsetQ7) -
      (∑ t : Fin 10, vacComboTC idx t • vacTinyDiv t) := by
  rcases divFunc_uVacLine with ⟨h0, h1, h2, h3, h4, h5⟩
  have hsum6 : ∀ f : Fin 6 → Stage2.Div0 ℚ_[7], ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := fun f => by
    simp [Fin.sum_univ_six]
  have hsum7 : ∀ f : Fin 7 → Stage2.Div0 ℚ_[7], ∑ r : Fin 7, f r = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := fun f => by
    simp [Fin.sum_univ_seven]
  have hsum10 : ∀ f : Fin 10 → Stage2.Div0 ℚ_[7],
      ∑ t : Fin 10, f t = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := fun f => by
    simp [Fin.sum_univ_succ]; abel
  rw [hsum6, hsum7, hsum10]
  fin_cases idx <;>
    (simp only [vacComboMult, vacComboTarget, vacComboLC, vacComboRC, vacComboOff, vacComboTC, ratDisk,
      Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, h0, h1, h2, h3, h4, h5]
     norm_num; module)

private lemma h7LocQ7_finSum_right {n : ℕ} (D : Stage2.Div0 ℚ_[7]) (c : Fin n → ℤ) (E : Fin n → Stage2.Div0 ℚ_[7])
    (hdisj : ∀ i : Fin n, c i ≠ 0 → Disjoint D.1.support (E i).1.support) :
    Disjoint D.1.support (∑ i : Fin n, c i • E i).1.support ∧
    h7LocQ7 D (∑ i : Fin n, c i • E i) = ∑ i : Fin n, (c i : ℤ_[7]) * h7LocQ7 D (E i) := by
  have hterm : ∀ i : Fin n, Disjoint D.1.support (c i • E i).1.support ∧
      h7LocQ7 D (c i • E i) = (c i : ℤ_[7]) * h7LocQ7 D (E i) := fun i => by
    by_cases hc : c i = 0
    · rw [hc, zero_smul]; exact ⟨by simp, by rw [h7LocQ7_symm, h7LocQ7_zero_left]; simp⟩
    · exact ⟨Disjoint.mono_right (support_zsmul_subset _ _) (hdisj i hc), h7LocQ7_zsmul_right _ (hdisj i hc)⟩
  have hgen : ∀ S : Finset (Fin n),
      Disjoint D.1.support (∑ i ∈ S, c i • E i).1.support ∧
      h7LocQ7 D (∑ i ∈ S, c i • E i) = ∑ i ∈ S, (c i : ℤ_[7]) * h7LocQ7 D (E i) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨by simp, by rw [Finset.sum_empty, Finset.sum_empty, h7LocQ7_symm, h7LocQ7_zero_left]⟩
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hd : Disjoint D.1.support (c a • E a + ∑ i ∈ S, c i • E i).1.support :=
        Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨(hterm a).1, ih.1⟩)
      exact ⟨hd, by rw [h7LocQ7_add_right (hterm a).1 ih.1, (hterm a).2, ih.2]⟩
  exact hgen Finset.univ

private lemma vacComboAvoids_extract {idx : Fin 11} {B : Disk11} (hav : vacComboAvoids idx B = true) :
    (∀ i : Fin 6, vacComboLC idx i ≠ 0 → vacLineAvoids i B = true) ∧
    (∀ r : Fin 7, vacComboRC idx r ≠ 0 → B ≠ ratDisk r) ∧
    (∀ t : Fin 10, vacComboTC idx t ≠ 0 → B ≠ vacTinyDisk t) := by
  simp only [vacComboAvoids, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne] at hav
  refine ⟨fun i hi => (hav.1.1 i trivial).resolve_left hi,
          fun r hr => (hav.1.2 r trivial).resolve_left hr,
          fun t ht => (hav.2 t trivial).resolve_left ht⟩

/-- Computable mod-`7^5` tiny pairing `h7LocQ7 (tinyDiv [(B, m, 0)]) (baseAltQ7 Q)` for ALL 110 pairs `(Q, B ≠ Q)`! -/
def h7TinyBaseAlt5 (Q B : Disk11) (m : ZMod (7 ^ 5)) : ZMod (7 ^ 5) :=
  match Q with
  | .P0 | .P1 | .P2 | .P3 | .P4 | .P5 | .P6 => h7TinyBaseAltRat5 Q B m
  | .V0 | .V1 | .V2 | .V3 =>
    let idx := vacComboFor Q B
    let sL := ∑ i : Fin 6, if vacComboLC idx i = 0 then 0 else
      (vacComboLC idx i : ZMod (7 ^ 5)) *
        intModSerN4 (dlogModSerN4_of_N9 (vacLineOrd i B) (vacLineOrd_le_four i B)
          (ofList9 (vacLineNum9L i B)) (ofList9 (vacLineDen9L i B))) m
    let sR := ∑ r : Fin 7, if vacComboRC idx r = 0 then 0 else
      (vacComboRC idx r : ZMod (7 ^ 5)) * h7TinyBaseAltRat5 (ratDisk r) B m
    let sO := (vacComboOff idx : ZMod (7 ^ 5)) * h7TinyBaseOffset5 B m
    let sT := ∑ t : Fin 10, if vacComboTC idx t = 0 then 0 else
      (vacComboTC idx t : ZMod (7 ^ 5)) *
        ModBiv4.evalDoubleInt5 (bidiffMod4 B (vacTinyDisk t)) m 0 (vacTinyM4Nat t : ZMod (7 ^ 5)) 0
    vacComboInv5 idx * (sL - sR - sO - sT)

lemma h7TinyBaseAltRat5_zero (Q B : Disk11) : h7TinyBaseAltRat5 Q B 0 = 0 := by
  simp [h7TinyBaseAltRat5, h7TinyW5, intModSerN4, intModSer5]

lemma h7TinyBaseOffset5_zero (B : Disk11) : h7TinyBaseOffset5 B 0 = 0 := by
  cases B <;> simp [h7TinyBaseOffset5, h7TinyBaseAltRat5_zero, intModSerN4]

lemma h7TinyBaseAlt5_zero (Q B : Disk11) : h7TinyBaseAlt5 Q B 0 = 0 := by
  cases Q <;> simp [h7TinyBaseAlt5, h7TinyBaseAltRat5_zero, h7TinyBaseOffset5_zero,
    intModSerN4, ModBiv4.evalDoubleInt5, ModSer4.evalInt5]

private lemma intModSer5_eq_of_mod5To4 (s : ModSer5) {m₁ m₂ : ZMod (7 ^ 5)} (h : mod5To4 m₁ = mod5To4 m₂) :
    intModSer5 s m₁ = intModSer5 s m₂ := by
  have h1 := seven_mul_eq_of_mod5To4 h
  have h2 := seven_mul_eq_of_mod5To4 (by rw [map_pow, map_pow, h] : mod5To4 (m₁ ^ 2) = mod5To4 (m₂ ^ 2))
  have h3 := seven_mul_eq_of_mod5To4 (by rw [map_pow, map_pow, h] : mod5To4 (m₁ ^ 3) = mod5To4 (m₂ ^ 3))
  have h4 := seven_mul_eq_of_mod5To4 (by rw [map_pow, map_pow, h] : mod5To4 (m₁ ^ 4) = mod5To4 (m₂ ^ 4))
  unfold intModSer5
  linear_combination s.c0 * h1 + 1204 * s.c1 * h2 + 1617 * s.c2 * h3 + 686 * s.c3 * h4

lemma h7TinyBaseAltRat5_eq_of_mod5To4 (Q B : Disk11) {m₁ m₂ : ZMod (7 ^ 5)} (h : mod5To4 m₁ = mod5To4 m₂) :
    h7TinyBaseAltRat5 Q B m₁ = h7TinyBaseAltRat5 Q B m₂ := by
  unfold h7TinyBaseAltRat5
  rw [intModSerN4_eq_of_mod5To4 _ h]; congr 1
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  unfold h7TinyW5
  rw [intModSerN4_eq_of_mod5To4 _ h]; congr 1
  refine Finset.sum_congr rfl fun i _ => congrArg _ (intModSer5_eq_of_mod5To4 _ h)

lemma h7TinyBaseOffset5_eq_of_mod5To4 (B : Disk11) {m₁ m₂ : ZMod (7 ^ 5)} (h : mod5To4 m₁ = mod5To4 m₂) :
    h7TinyBaseOffset5 B m₁ = h7TinyBaseOffset5 B m₂ := by
  unfold h7TinyBaseOffset5; dsimp only
  split
  · exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) (intModSerN4_eq_of_mod5To4 _ h)
      (congrArg (2 * ·) (h7TinyBaseAltRat5_eq_of_mod5To4 _ _ h))) (h7TinyBaseAltRat5_eq_of_mod5To4 _ _ h))
      (h7TinyBaseAltRat5_eq_of_mod5To4 _ _ h)
  · exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (intModSerN4_eq_of_mod5To4 _ h)
      (h7TinyBaseAltRat5_eq_of_mod5To4 _ _ h)) (h7TinyBaseAltRat5_eq_of_mod5To4 _ _ h)
  · split_ifs
    · exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) (intModSerN4_eq_of_mod5To4 _ h)
        (congrArg (2 * ·) (h7TinyBaseAltRat5_eq_of_mod5To4 _ _ h))) (h7TinyBaseAltRat5_eq_of_mod5To4 _ _ h))
        (h7TinyBaseAltRat5_eq_of_mod5To4 _ _ h)
    · exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) (intModSerN4_eq_of_mod5To4 _ h)
        (h7TinyBaseAltRat5_eq_of_mod5To4 _ _ h)) (h7TinyBaseAltRat5_eq_of_mod5To4 _ _ h))
        (h7TinyBaseAltRat5_eq_of_mod5To4 _ _ h)) (h7TinyBaseAltRat5_eq_of_mod5To4 _ _ h)

lemma h7TinyBaseAlt5_eq_of_mod5To4 (Q B : Disk11) {m₁ m₂ : ZMod (7 ^ 5)} (h : mod5To4 m₁ = mod5To4 m₂) :
    h7TinyBaseAlt5 Q B m₁ = h7TinyBaseAlt5 Q B m₂ := by
  cases Q with
  | P0 | P1 | P2 | P3 | P4 | P5 | P6 => exact h7TinyBaseAltRat5_eq_of_mod5To4 _ B h
  | V0 | V1 | V2 | V3 =>
    unfold h7TinyBaseAlt5; dsimp only
    refine congrArg (_ * ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_) ?_)
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · rfl
      · exact congrArg (_ * ·) (intModSerN4_eq_of_mod5To4 _ h)
    · refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · rfl
      · exact congrArg (_ * ·) (h7TinyBaseAltRat5_eq_of_mod5To4 _ _ h)
    · exact congrArg (_ * ·) (h7TinyBaseOffset5_eq_of_mod5To4 B h)
    · refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs
      · rfl
      · exact congrArg (_ * ·) (evalDoubleInt5_eq_of_mod5To4 _ h rfl rfl rfl)

/-- **UNIFIED Tiny–`baseAltQ7` Mod-`7^5` Readout for ALL 110 Pairs `(Q, B ≠ Q)`!** -/
theorem toZModPow5_h7LocQ7_tiny_baseAlt (Q B : Disk11) (hBQ : B ≠ Q) (m1 m0 : ℤ_[7]) :
    PadicInt.toZModPow 5 (h7LocQ7 ⟨tinyDiv [(B, m1, m0)], degDiv_tinyDiv _⟩ (baseAltQ7 Q)) =
      h7TinyBaseAlt5 Q B (PadicInt.toZModPow 5 m1) - h7TinyBaseAlt5 Q B (PadicInt.toZModPow 5 m0) := by
  by_cases hrat : IsRatDisk Q
  · have h := (h7LocQ7_tiny_baseAlt_rat Q hrat B hBQ m1 m0).2
    rcases hrat with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
  · have hV : Q = .V0 ∨ Q = .V1 ∨ Q = .V2 ∨ Q = .V3 := by
      cases Q <;> simp [IsRatDisk] at hrat ⊢
    set idx := vacComboFor Q B
    obtain ⟨htarg, hav⟩ := vacComboFor_spec Q B hV hBQ
    rcases vacComboAvoids_extract hav with ⟨hL_av, hR_av, hT_av⟩
    let D : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(B, m1, m0)], degDiv_tinyDiv _⟩
    have hL := h7LocQ7_finSum_right D (vacComboLC idx) (fun i => Stage2.divFunc (uVacLine i))
      (fun i hi => (h7LocQ7_tiny_uVacLine i B (hL_av i hi) m1 m0).1)
    have hR := h7LocQ7_finSum_right D (vacComboRC idx) (fun r => baseAltQ7 (ratDisk r))
      (fun r hr => disjoint_tinyDiv1_baseAltQ7 B (ratDisk r) (hR_av r hr) m1 m0)
    have hO_d : Disjoint D.1.support (vacComboOff idx • baseOffsetQ7).1.support :=
      Disjoint.mono_right (support_zsmul_subset _ _) (disjoint_tinyDiv1_baseOffsetQ7 B m1 m0)
    have hT := h7LocQ7_finSum_right D (vacComboTC idx) vacTinyDiv (fun t ht => by
      have hne := hT_av t ht
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [D, vacTinyDiv, tinyDiv, add_zero] at hv1 hv2
      have s1 : v = Stage2.ptPlace (diskParamPt B m1) ∨ v = Stage2.ptPlace (diskParamPt B m0) := by
        rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with a | b
        · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
        · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))
      have s2 : v = Stage2.ptPlace (diskParamPt (vacTinyDisk t) (vacTinyM t)) ∨
          v = Stage2.ptPlace (diskParamPt (vacTinyDisk t) 0) := by
        rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with a | b
        · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
        · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))
      rcases s1 with rfl | rfl <;> rcases s2 with he | he <;> exact hne (ptPlace_diskParamPt_inj he).1)
    have hLR : Disjoint D.1.support ((∑ i : Fin 6, vacComboLC idx i • Stage2.divFunc (uVacLine i)) -
        (∑ r : Fin 7, vacComboRC idx r • baseAltQ7 (ratDisk r))).1.support :=
      Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨hL.1, hR.1⟩)
    have hLRO : Disjoint D.1.support (((∑ i : Fin 6, vacComboLC idx i • Stage2.divFunc (uVacLine i)) -
        (∑ r : Fin 7, vacComboRC idx r • baseAltQ7 (ratDisk r))) - vacComboOff idx • baseOffsetQ7).1.support :=
      Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨hLR, hO_d⟩)
    have hmult : (vacComboMult idx : ℤ_[7]) * h7LocQ7 D (baseAltQ7 Q) =
        (∑ i : Fin 6, (vacComboLC idx i : ℤ_[7]) * h7LocQ7 D (Stage2.divFunc (uVacLine i))) -
        (∑ r : Fin 7, (vacComboRC idx r : ℤ_[7]) * h7LocQ7 D (baseAltQ7 (ratDisk r))) -
        (vacComboOff idx : ℤ_[7]) * h7LocQ7 D baseOffsetQ7 -
        (∑ t : Fin 10, (vacComboTC idx t : ℤ_[7]) * h7LocQ7 D (vacTinyDiv t)) := by
      rw [← h7LocQ7_zsmul_right (vacComboMult idx) (disjoint_tinyDiv1_baseAltQ7 B Q hBQ m1 m0),
        ← htarg, vacCombo_div_eq idx, h7LocQ7_sub_right hLRO hT.1, h7LocQ7_sub_right hLR hO_d,
        h7LocQ7_sub_right hL.1 hR.1, hL.2, hR.2, hT.2,
        h7LocQ7_zsmul_right _ (disjoint_tinyDiv1_baseOffsetQ7 B m1 m0)]
    have hm5 := congrArg (PadicInt.toZModPow 5) hmult
    rw [map_mul, map_intCast, map_sub, map_sub, map_sub, map_sum, map_sum, map_sum, map_mul, map_intCast,
      toZModPow5_h7LocQ7_tiny_baseOffset] at hm5
    have heq5 : PadicInt.toZModPow 5 (h7LocQ7 D (baseAltQ7 Q)) =
        vacComboInv5 idx * ((vacComboMult idx : ZMod (7 ^ 5)) * PadicInt.toZModPow 5 (h7LocQ7 D (baseAltQ7 Q))) := by
      rw [← mul_assoc, vacComboInv5_mul, one_mul]
    rw [heq5, hm5]
    have hsumL : ∑ i : Fin 6, PadicInt.toZModPow 5 ((vacComboLC idx i : ℤ_[7]) * h7LocQ7 D (Stage2.divFunc (uVacLine i))) =
        (∑ i : Fin 6, if vacComboLC idx i = 0 then 0 else (vacComboLC idx i : ZMod (7 ^ 5)) *
          intModSerN4 (dlogModSerN4_of_N9 (vacLineOrd i B) (vacLineOrd_le_four i B)
            (ofList9 (vacLineNum9L i B)) (ofList9 (vacLineDen9L i B))) (PadicInt.toZModPow 5 m1)) -
        (∑ i : Fin 6, if vacComboLC idx i = 0 then 0 else (vacComboLC idx i : ZMod (7 ^ 5)) *
          intModSerN4 (dlogModSerN4_of_N9 (vacLineOrd i B) (vacLineOrd_le_four i B)
            (ofList9 (vacLineNum9L i B)) (ofList9 (vacLineDen9L i B))) (PadicInt.toZModPow 5 m0)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : vacComboLC idx i = 0
      · simp [hi]
      · dsimp only [D]; simp only [hi, ↓reduceIte, map_mul, map_intCast, (h7LocQ7_tiny_uVacLine i B (hL_av i hi) m1 m0).2.2]; ring
    have hsumR : ∑ r : Fin 7, PadicInt.toZModPow 5 ((vacComboRC idx r : ℤ_[7]) * h7LocQ7 D (baseAltQ7 (ratDisk r))) =
        (∑ r : Fin 7, if vacComboRC idx r = 0 then 0 else (vacComboRC idx r : ZMod (7 ^ 5)) *
          h7TinyBaseAltRat5 (ratDisk r) B (PadicInt.toZModPow 5 m1)) -
        (∑ r : Fin 7, if vacComboRC idx r = 0 then 0 else (vacComboRC idx r : ZMod (7 ^ 5)) *
          h7TinyBaseAltRat5 (ratDisk r) B (PadicInt.toZModPow 5 m0)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : vacComboRC idx r = 0
      · simp [hr]
      · dsimp only [D]; simp only [hr, ↓reduceIte, map_mul, map_intCast,
          (h7LocQ7_tiny_baseAlt_rat (ratDisk r) (isRatDisk_ratDisk r) B (hR_av r hr) m1 m0).2]; ring
    have hsumT : ∑ t : Fin 10, PadicInt.toZModPow 5 ((vacComboTC idx t : ℤ_[7]) * h7LocQ7 D (vacTinyDiv t)) =
        (∑ t : Fin 10, if vacComboTC idx t = 0 then 0 else (vacComboTC idx t : ZMod (7 ^ 5)) *
          ModBiv4.evalDoubleInt5 (bidiffMod4 B (vacTinyDisk t)) (PadicInt.toZModPow 5 m1) 0 (vacTinyM4Nat t : ZMod (7 ^ 5)) 0) -
        (∑ t : Fin 10, if vacComboTC idx t = 0 then 0 else (vacComboTC idx t : ZMod (7 ^ 5)) *
          ModBiv4.evalDoubleInt5 (bidiffMod4 B (vacTinyDisk t)) (PadicInt.toZModPow 5 m0) 0 (vacTinyM4Nat t : ZMod (7 ^ 5)) 0) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : vacComboTC idx t = 0
      · simp [ht]
      · have hne : vacTinyDisk t ≠ B := (hT_av t ht).symm
        have hp : h7LocQ7 D (vacTinyDiv t) = pairThirdKindAll B m1 m0 (vacTinyDisk t) hne (vacTinyM t) 0 :=
          h7LocQ7_tiny_disk B m1 m0 (vacTinyDisk t) hne (vacTinyM t) 0
        have hp5 := pairThirdKindAll_toZModPow5_m4 B (vacTinyDisk t) hne m1 m0 (vacTinyM t) 0
          (PadicInt.toZModPow 5 m1) (PadicInt.toZModPow 5 m0) (vacTinyM4Nat t : ZMod (7 ^ 5)) 0
          (mod5To4_toZModPow5 m1).symm (mod5To4_toZModPow5 m0).symm
          (by rw [toZModPow4_vacTinyM, map_natCast]) (by simp)
        have hlin_biv : ModBiv4.evalDoubleInt5 (bidiffMod4 B (vacTinyDisk t))
            (PadicInt.toZModPow 5 m1) (PadicInt.toZModPow 5 m0) (vacTinyM4Nat t : ZMod (7 ^ 5)) 0 =
            ModBiv4.evalDoubleInt5 (bidiffMod4 B (vacTinyDisk t)) (PadicInt.toZModPow 5 m1) 0 (vacTinyM4Nat t : ZMod (7 ^ 5)) 0 -
            ModBiv4.evalDoubleInt5 (bidiffMod4 B (vacTinyDisk t)) (PadicInt.toZModPow 5 m0) 0 (vacTinyM4Nat t : ZMod (7 ^ 5)) 0 := by
          unfold ModBiv4.evalDoubleInt5 ModSer4.evalInt5; ring
        simp only [ht, ↓reduceIte, map_mul, map_intCast, hp, hp5, hlin_biv]; ring
    rw [hsumL, hsumR, hsumT]
    rcases hV with rfl | rfl | rfl | rfl <;> (unfold h7TinyBaseAlt5; dsimp only [idx]; ring)

/-- **UNIFIED `QcSeries` (with `c 0 = 0`) for ALL 110 Pairs `(Q, B ≠ Q)`!** -/
noncomputable def qcSeries_tiny_baseAlt (Q B : Disk11) (hBQ : B ≠ Q)
    (m0 : ℤ_[7]) (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    let sTilde := divXPowPS 1 s (fun j hj => by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rwa [PowerSeries.coeff_zero_eq_constantCoeff])
    QcSeries (fun m => h7LocQ7 ⟨tinyDiv [(B, m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde, m0)], degDiv_tinyDiv _⟩ (baseAltQ7 Q)) :=
  if hrat : IsRatDisk Q then qcSeries_tiny_baseAlt_rat Q hrat B hBQ m0 s hs
  else
    let sTilde := divXPowPS 1 s (fun j hj => by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rwa [PowerSeries.coeff_zero_eq_constantCoeff])
    have hV : Q = .V0 ∨ Q = .V1 ∨ Q = .V2 ∨ Q = .V3 := by
      cases Q <;> simp [IsRatDisk] at hrat ⊢
    let idx := vacComboFor Q B
    have hspec := vacComboFor_spec Q B hV hBQ
    have hEx := vacComboAvoids_extract hspec.2
    let sL : QcSeries (fun m => ∑ i : Fin 6, (vacComboLC idx i : ℤ_[7]) *
        h7LocQ7 ⟨tinyDiv [(B, m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde, m0)], degDiv_tinyDiv _⟩ (Stage2.divFunc (uVacLine i))) :=
      QcSeries.finSum _ fun i =>
        if hi : vacComboLC idx i = 0 then
          (QcSeries.const 0).cast (by funext m; simp [hi])
        else
          let hsL := vacLine_order_spec i B (hEx.1 i hi)
          let qN := divXPowPS (vacLineOrd i B) (evalV_PS 1 (vacLineNumZ i) B) hsL.1
          let qD := divXPowPS (vacLineOrd i B) (evalV_PS 1 (vacLineDenZ i) B) hsL.2.1
          have hqN : PadicInt.toZMod (PowerSeries.constantCoeff qN) ≠ 0 := by
            rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact hsL.2.2.1
          have hqD : PadicInt.toZMod (PowerSeries.constantCoeff qD) ≠ 0 := by
            rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact hsL.2.2.2
          ((QcSeries.ofIntPSShiftedComp (derivPS qN * invUnitPS qN hqN - derivPS qD * invUnitPS qD hqD) m0 s hs).zsmul
            (vacComboLC idx i)).cast (by
              funext m; rw [(h7LocQ7_tiny_uVacLine i B (hEx.1 i hi) _ m0).2.1])
    let sR : QcSeries (fun m => ∑ r : Fin 7, (vacComboRC idx r : ℤ_[7]) *
        h7LocQ7 ⟨tinyDiv [(B, m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde, m0)], degDiv_tinyDiv _⟩ (baseAltQ7 (ratDisk r))) :=
      QcSeries.finSum _ fun r =>
        if hr : vacComboRC idx r = 0 then
          (QcSeries.const 0).cast (by funext m; simp [hr])
        else
          (qcSeries_tiny_baseAlt_rat (ratDisk r) (isRatDisk_ratDisk r) B (hEx.2.1 r hr) m0 s hs).zsmul (vacComboRC idx r)
    let sO : QcSeries (fun m => (vacComboOff idx : ℤ_[7]) *
        h7LocQ7 ⟨tinyDiv [(B, m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde, m0)], degDiv_tinyDiv _⟩ baseOffsetQ7) :=
      (qcSeries_tiny_baseOffset B m0 s hs).zsmul (vacComboOff idx)
    let sT : QcSeries (fun m => ∑ t : Fin 10, (vacComboTC idx t : ℤ_[7]) *
        h7LocQ7 ⟨tinyDiv [(B, m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde, m0)], degDiv_tinyDiv _⟩ (vacTinyDiv t)) :=
      QcSeries.finSum _ fun t =>
        if ht : vacComboTC idx t = 0 then
          (QcSeries.const 0).cast (by funext m; simp [ht])
        else
          have hne : vacTinyDisk t ≠ B := (hEx.2.2 t ht).symm
          let gRow : PowerSeries ℤ_[7] :=
            PowerSeries.mk fun i =>
              intPS (PowerSeries.mk fun j => bidiffCoeff B (vacTinyDisk t) hne i j) (vacTinyM t) -
              intPS (PowerSeries.mk fun j => bidiffCoeff B (vacTinyDisk t) hne i j) 0
          ((QcSeries.ofIntPSShiftedComp gRow m0 s hs).zsmul (vacComboTC idx t)).cast (by
            funext m; congr 1
            have hp : h7LocQ7 ⟨tinyDiv [(B, m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde, m0)], degDiv_tinyDiv _⟩ (vacTinyDiv t) =
                pairThirdKindAll B (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) m0 (vacTinyDisk t) hne (vacTinyM t) 0 :=
              h7LocQ7_tiny_disk B _ m0 (vacTinyDisk t) hne (vacTinyM t) 0
            rw [hp, pairThirdKindAll_eq_doubleIntBidiff]; rfl)
    ((((sL.sub sR).sub sO).sub sT).smulZ7 (vacComboInvZ7 idx)).cast (by
      funext m
      let D : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(B, m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde, m0)], degDiv_tinyDiv _⟩
      have hL := h7LocQ7_finSum_right D (vacComboLC idx) (fun i => Stage2.divFunc (uVacLine i))
        (fun i hi => (h7LocQ7_tiny_uVacLine i B (hEx.1 i hi) _ m0).1)
      have hR := h7LocQ7_finSum_right D (vacComboRC idx) (fun r => baseAltQ7 (ratDisk r))
        (fun r hr => disjoint_tinyDiv1_baseAltQ7 B (ratDisk r) (hEx.2.1 r hr) _ m0)
      have hO_d : Disjoint D.1.support (vacComboOff idx • baseOffsetQ7).1.support :=
        Disjoint.mono_right (support_zsmul_subset _ _) (disjoint_tinyDiv1_baseOffsetQ7 B _ m0)
      have hT := h7LocQ7_finSum_right D (vacComboTC idx) vacTinyDiv (fun t ht => by
        have hne := hEx.2.2 t ht
        rw [Finset.disjoint_left]; intro v hv1 hv2
        simp only [D, vacTinyDiv, tinyDiv, add_zero] at hv1 hv2
        have s1 : v = Stage2.ptPlace (diskParamPt B (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde)) ∨
            v = Stage2.ptPlace (diskParamPt B m0) := by
          rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with a | b
          · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
          · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))
        have s2 : v = Stage2.ptPlace (diskParamPt (vacTinyDisk t) (vacTinyM t)) ∨
            v = Stage2.ptPlace (diskParamPt (vacTinyDisk t) 0) := by
          rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with a | b
          · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
          · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))
        rcases s1 with rfl | rfl <;> rcases s2 with he | he <;> exact hne (ptPlace_diskParamPt_inj he).1)
      have hLR := Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨hL.1, hR.1⟩)
      have hLRO := Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨hLR, hO_d⟩)
      have hmult : (vacComboMult idx : ℤ_[7]) * h7LocQ7 D (baseAltQ7 Q) =
          (∑ i : Fin 6, (vacComboLC idx i : ℤ_[7]) * h7LocQ7 D (Stage2.divFunc (uVacLine i))) -
          (∑ r : Fin 7, (vacComboRC idx r : ℤ_[7]) * h7LocQ7 D (baseAltQ7 (ratDisk r))) -
          (vacComboOff idx : ℤ_[7]) * h7LocQ7 D baseOffsetQ7 -
          (∑ t : Fin 10, (vacComboTC idx t : ℤ_[7]) * h7LocQ7 D (vacTinyDiv t)) := by
        rw [← h7LocQ7_zsmul_right (vacComboMult idx) (disjoint_tinyDiv1_baseAltQ7 B Q hBQ _ m0),
          ← hspec.1, vacCombo_div_eq idx, h7LocQ7_sub_right hLRO hT.1, h7LocQ7_sub_right hLR hO_d,
          h7LocQ7_sub_right hL.1 hR.1, hL.2, hR.2, hT.2,
          h7LocQ7_zsmul_right _ (disjoint_tinyDiv1_baseOffsetQ7 B _ m0)]
      change vacComboInvZ7 idx * _ = h7LocQ7 D (baseAltQ7 Q)
      rw [← hmult, ← mul_assoc, vacComboInvZ7_mul, one_mul])

theorem qcSeries_tiny_baseAlt_c0 (Q B : Disk11) (hBQ : B ≠ Q)
    (m0 : ℤ_[7]) (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    (qcSeries_tiny_baseAlt Q B hBQ m0 s hs).c 0 = 0 := by
  rw [QcSeries.c0_eq_eval_zero]
  have hz : (⟨tinyDiv [(B, m0 + 0 * evalPS (7 * 0) (dvd_mul_right 7 0)
      (divXPowPS 1 s (fun j hj => by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rwa [PowerSeries.coeff_zero_eq_constantCoeff])), m0)],
      degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 := by
    apply Subtype.ext; change tinyDiv _ = 0; simp [tinyDiv]
  rw [hz, h7LocQ7_zero_left]

/-- Computable mod-`7^5` base–base pairing `h7LocQ7 (baseDiv0Q7 B) (baseAltQ7 Q)` for ALL 100 pairs `(Q ≠ P0, B ≠ Q)`! -/
def h7BaseDiv0BaseAlt5 (Q B : Disk11) : ZMod (7 ^ 5) :=
  if B = .P0 then 0 else
  match Q with
  | .P0 | .P1 | .P2 | .P3 | .P4 | .P5 | .P6 => h7BaseDiv0BaseAltRat5 Q B
  | .V0 | .V1 | .V2 | .V3 =>
    let idx := vacComboFor Q B
    let sL := ∑ i : Fin 6, if vacComboLC idx i = 0 then 0 else
      let nB : ZMod (7 ^ 5) := ((vacLineNum9L i B).getD (vacLineOrd i B) 0 : ZMod (7 ^ 5))
      let dB : ZMod (7 ^ 5) := ((vacLineDen9L i B).getD (vacLineOrd i B) 0 : ZMod (7 ^ 5))
      let n0 : ZMod (7 ^ 5) := ((vacLineNum9L i .P0).getD (vacLineOrd i .P0) 0 : ZMod (7 ^ 5))
      let d0 : ZMod (7 ^ 5) := ((vacLineDen9L i .P0).getD (vacLineOrd i .P0) 0 : ZMod (7 ^ 5))
      (vacComboLC idx i : ZMod (7 ^ 5)) * (log7Mod5 (nB * dB⁻¹) - log7Mod5 (n0 * d0⁻¹))
    let sR := ∑ r : Fin 7, if vacComboRC idx r = 0 then 0 else
      (vacComboRC idx r : ZMod (7 ^ 5)) * h7BaseDiv0BaseAltRat5 (ratDisk r) B
    let sO := (vacComboOff idx : ZMod (7 ^ 5)) * h7BaseDiv0BaseOffset5 B
    let sT := ∑ t : Fin 10, if vacComboTC idx t = 0 then 0 else
      (vacComboTC idx t : ZMod (7 ^ 5)) *
        (h7TinyBaseAlt5 B (vacTinyDisk t) (vacTinyM4Nat t : ZMod (7 ^ 5)) -
         h7TinyBaseAlt5 .P0 (vacTinyDisk t) (vacTinyM4Nat t : ZMod (7 ^ 5)))
    vacComboInv5 idx * (sL - sR - sO - sT)

/-- **UNIFIED Base–Base Mod-`7^5` Readout for ALL 100 Pairs `(Q ≠ P0, B ≠ Q)`!** -/
theorem toZModPow5_h7LocQ7_baseDiv0_baseAlt (Q B : Disk11) (hQ0 : Q ≠ .P0) (hBQ : B ≠ Q) :
    PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 B) (baseAltQ7 Q)) = h7BaseDiv0BaseAlt5 Q B := by
  by_cases hB0 : B = .P0
  · subst hB0
    have hP0 : Stage2.ptPlace (diskParamPt .P0 0) = Stage2.Place.inf .P0 := ptPlace_diskParamPt_inf .P0
    have hz : baseDiv0Q7 .P0 = 0 := Subtype.ext (by
      change Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1 = 0
      rw [hP0, sub_self])
    rw [hz, h7LocQ7_zero_left, map_zero]; simp [h7BaseDiv0BaseAlt5]
  · by_cases hrat : IsRatDisk Q
    · have h := toZModPow5_h7LocQ7_baseDiv0_baseAlt_rat Q hrat hQ0 B hBQ
      rcases hrat with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [h7BaseDiv0BaseAlt5, hB0, ↓reduceIte]; exact h)
    · have hV : Q = .V0 ∨ Q = .V1 ∨ Q = .V2 ∨ Q = .V3 := by
        cases Q <;> simp [IsRatDisk] at hrat ⊢
      set idx := vacComboFor Q B
      obtain ⟨htarg, hav⟩ := vacComboFor_spec Q B hV hBQ
      rcases vacComboAvoids_extract hav with ⟨hL_av, hR_av, hT_av⟩
      have hP0_eq : Stage2.Place.inf .P0 = Stage2.ptPlace (diskParamPt .P0 0) := (ptPlace_diskParamPt_inf .P0).symm
      have hR_ne0 : ∀ r : Fin 7, vacComboRC idx r ≠ 0 → ratDisk r ≠ .P0 := fun r hr => by
        fin_cases r
        · simp [vacComboRC] at hr
        all_goals (dsimp only; decide)
      have hT_ne0 : ∀ t : Fin 10, vacTinyDisk t ≠ .P0 := fun t => by fin_cases t <;> decide
      have hL := h7LocQ7_finSum_right (baseDiv0Q7 B) (vacComboLC idx) (fun i => Stage2.divFunc (uVacLine i))
        (fun i hi => (h7LocQ7_baseDiv0_uVacLine i B (hL_av i hi)).1)
      have hR := h7LocQ7_finSum_right (baseDiv0Q7 B) (vacComboRC idx) (fun r => baseAltQ7 (ratDisk r))
        (fun r hr => disjoint_baseDiv0Q7_baseAltQ7 B (ratDisk r) (hR_av r hr) (hR_ne0 r hr))
      have hO_d := Disjoint.mono_right (support_zsmul_subset (vacComboOff idx) _) (disjoint_baseDiv0Q7_baseOffsetQ7 B)
      have hT := h7LocQ7_finSum_right (baseDiv0Q7 B) (vacComboTC idx) vacTinyDiv (fun t ht => by
        have hneB := hT_av t ht; have hne0 := hT_ne0 t
        rw [Finset.disjoint_left]; intro v hv1 hv2
        have s1 : v = Stage2.ptPlace (diskParamPt B 0) ∨ v = Stage2.ptPlace (diskParamPt .P0 0) := by
          rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with a | b
          · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
          · rw [← hP0_eq]; exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))
        simp only [vacTinyDiv, tinyDiv, add_zero] at hv2
        have s2 : v = Stage2.ptPlace (diskParamPt (vacTinyDisk t) (vacTinyM t)) ∨
            v = Stage2.ptPlace (diskParamPt (vacTinyDisk t) 0) := by
          rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with a | b
          · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
          · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))
        rcases s1 with rfl | rfl <;> rcases s2 with he | he
        · exact hneB (ptPlace_diskParamPt_inj he).1
        · exact hneB (ptPlace_diskParamPt_inj he).1
        · exact hne0 (ptPlace_diskParamPt_inj he).1.symm
        · exact hne0 (ptPlace_diskParamPt_inj he).1.symm)
      have hLR := Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨hL.1, hR.1⟩)
      have hLRO := Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨hLR, hO_d⟩)
      have hmult : (vacComboMult idx : ℤ_[7]) * h7LocQ7 (baseDiv0Q7 B) (baseAltQ7 Q) =
          (∑ i : Fin 6, (vacComboLC idx i : ℤ_[7]) * h7LocQ7 (baseDiv0Q7 B) (Stage2.divFunc (uVacLine i))) -
          (∑ r : Fin 7, (vacComboRC idx r : ℤ_[7]) * h7LocQ7 (baseDiv0Q7 B) (baseAltQ7 (ratDisk r))) -
          (vacComboOff idx : ℤ_[7]) * h7LocQ7 (baseDiv0Q7 B) baseOffsetQ7 -
          (∑ t : Fin 10, (vacComboTC idx t : ℤ_[7]) * h7LocQ7 (baseDiv0Q7 B) (vacTinyDiv t)) := by
        rw [← h7LocQ7_zsmul_right (vacComboMult idx) (disjoint_baseDiv0Q7_baseAltQ7 B Q hBQ hQ0),
          ← htarg, vacCombo_div_eq idx, h7LocQ7_sub_right hLRO hT.1, h7LocQ7_sub_right hLR hO_d,
          h7LocQ7_sub_right hL.1 hR.1, hL.2, hR.2, hT.2,
          h7LocQ7_zsmul_right _ (disjoint_baseDiv0Q7_baseOffsetQ7 B)]
      have hm5 := congrArg (PadicInt.toZModPow 5) hmult
      rw [map_mul, map_intCast, map_sub, map_sub, map_sub, map_sum, map_sum, map_sum, map_mul, map_intCast,
        toZModPow5_h7LocQ7_baseDiv0_baseOffset] at hm5
      have heq5 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 B) (baseAltQ7 Q)) =
          vacComboInv5 idx * ((vacComboMult idx : ZMod (7 ^ 5)) * PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 B) (baseAltQ7 Q))) := by
        rw [← mul_assoc, vacComboInv5_mul, one_mul]
      rw [heq5, hm5]
      have hbase_diff : baseDiv0Q7 B = baseAltQ7 B - baseAltQ7 .P0 := by
        have h := baseAltQ7_sub_baseDiv0Q7 B; rw [divFunc_uL0DivL1_eq] at h
        exact eq_sub_of_add_eq (by rw [← h]; abel)
      have hsumL : ∑ i : Fin 6, PadicInt.toZModPow 5 ((vacComboLC idx i : ℤ_[7]) * h7LocQ7 (baseDiv0Q7 B) (Stage2.divFunc (uVacLine i))) =
          ∑ i : Fin 6, if vacComboLC idx i = 0 then 0 else
            let nB : ZMod (7 ^ 5) := ((vacLineNum9L i B).getD (vacLineOrd i B) 0 : ZMod (7 ^ 5))
            let dB : ZMod (7 ^ 5) := ((vacLineDen9L i B).getD (vacLineOrd i B) 0 : ZMod (7 ^ 5))
            let n0 : ZMod (7 ^ 5) := ((vacLineNum9L i .P0).getD (vacLineOrd i .P0) 0 : ZMod (7 ^ 5))
            let d0 : ZMod (7 ^ 5) := ((vacLineDen9L i .P0).getD (vacLineOrd i .P0) 0 : ZMod (7 ^ 5))
            (vacComboLC idx i : ZMod (7 ^ 5)) * (log7Mod5 (nB * dB⁻¹) - log7Mod5 (n0 * d0⁻¹)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : vacComboLC idx i = 0
        · simp [hi]
        · simp only [hi, ↓reduceIte, map_mul, map_intCast, (h7LocQ7_baseDiv0_uVacLine i B (hL_av i hi)).2]
      have hsumR : ∑ r : Fin 7, PadicInt.toZModPow 5 ((vacComboRC idx r : ℤ_[7]) * h7LocQ7 (baseDiv0Q7 B) (baseAltQ7 (ratDisk r))) =
          ∑ r : Fin 7, if vacComboRC idx r = 0 then 0 else (vacComboRC idx r : ZMod (7 ^ 5)) * h7BaseDiv0BaseAltRat5 (ratDisk r) B := by
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : vacComboRC idx r = 0
        · simp [hr]
        · simp only [hr, ↓reduceIte, map_mul, map_intCast,
            toZModPow5_h7LocQ7_baseDiv0_baseAlt_rat (ratDisk r) (isRatDisk_ratDisk r) (hR_ne0 r hr) B (hR_av r hr)]
      have hsumT : ∑ t : Fin 10, PadicInt.toZModPow 5 ((vacComboTC idx t : ℤ_[7]) * h7LocQ7 (baseDiv0Q7 B) (vacTinyDiv t)) =
          ∑ t : Fin 10, if vacComboTC idx t = 0 then 0 else
            (vacComboTC idx t : ZMod (7 ^ 5)) *
              (h7TinyBaseAlt5 B (vacTinyDisk t) (vacTinyM4Nat t : ZMod (7 ^ 5)) -
               h7TinyBaseAlt5 .P0 (vacTinyDisk t) (vacTinyM4Nat t : ZMod (7 ^ 5))) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : vacComboTC idx t = 0
        · simp [ht]
        · have hneB : vacTinyDisk t ≠ B := (hT_av t ht).symm
          have hne0 : vacTinyDisk t ≠ .P0 := hT_ne0 t
          have hdt : h7LocQ7 (baseDiv0Q7 B) (vacTinyDiv t) =
              h7LocQ7 (vacTinyDiv t) (baseAltQ7 B) - h7LocQ7 (vacTinyDiv t) (baseAltQ7 .P0) := by
            rw [h7LocQ7_symm, hbase_diff,
              h7LocQ7_sub_right (disjoint_tinyDiv1_baseAltQ7 _ B hneB _ 0) (disjoint_tinyDiv1_baseAltQ7 _ .P0 hne0 _ 0)]
          have hm4eq : mod5To4 (PadicInt.toZModPow 5 (vacTinyM t)) = mod5To4 (vacTinyM4Nat t : ZMod (7 ^ 5)) := by
            rw [mod5To4_toZModPow5, toZModPow4_vacTinyM, map_natCast]
          simp only [ht, ↓reduceIte, map_mul, map_intCast, hdt, map_sub]
          dsimp only [vacTinyDiv]
          rw [toZModPow5_h7LocQ7_tiny_baseAlt B (vacTinyDisk t) hneB (vacTinyM t) 0,
            toZModPow5_h7LocQ7_tiny_baseAlt .P0 (vacTinyDisk t) hne0 (vacTinyM t) 0,
            map_zero, h7TinyBaseAlt5_zero, h7TinyBaseAlt5_zero, sub_zero, sub_zero,
            h7TinyBaseAlt5_eq_of_mod5To4 B _ hm4eq, h7TinyBaseAlt5_eq_of_mod5To4 .P0 _ hm4eq]
      rw [hsumL, hsumR, hsumT]
      rcases hV with rfl | rfl | rfl | rfl <;> (simp only [h7BaseDiv0BaseAlt5, hB0, ↓reduceIte]; dsimp only [idx])

end BdmtvSplitCartan13.Stage4
