import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertShared

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Occupied-Disk Shared Infrastructure (`DiskElimCertOccShared`)

Zero-coupling shared machinery (ZERO imports from `AwayInter*`) for the 7 occupied residue disks
`P0..P6` (`DiskElimCertsOcc1`, `DiskElimCertsOcc2`):
1. Fast `ZMod (7^2)` / `ZMod (7^3)` arithmetic, `evalV3_quot_eq_of_mon`, `mod5To7_det_ne_zero_of_inv`,
   and quadratic collapse (`eq_quad343`, `h7TinyBaseAlt343_quad`).
2. Self-disk `baseAltQ7 (basisDisk k)` evaluation (`h7LocQ7_ptDiv0_baseAlt_basis`).
3. General `mem_homSpace_occ` (`rlines.Nodup`, `disjoint_RLineF_of_ne`), `TruncSerQ` disk series
   (`toTruncSerQ7_implicitPS_eq_rat`, `P0_4`, `P1_5`, `P2_5`, `P4_2`, `P5_3`, `P6_2`), `P0` `ModSerN 10`,
   and pure-integer fixed-point vanishing (`P1_k4`, `P4_k2`, `P5_k3`).
4. General `r > 0` Chow certifier (`certify_chowVA_pos`, `toModSerN_t2PwQv`, `toModSerN_t3PwQv`,
   `toTruncSerQ7_t2PwQv`, `toTruncSerQ7_t3PwQv`) and moving-cubic certifier (`moving_chow_cubic_cert_occ`)
   supporting arbitrary `r ≥ 0`, `ordQ ≥ 0`, `ordP0 ≥ 0`, and returning `(fA, m0, s)` for `QcSeries`.
5. Universal secant-line `tanRes` certifier (`secant_tanRes_cert`) for `P1, P3, P4, P5, P6`.
6. Universal `QcSeries` builders (`qcSeries_tiny_WBasis`, `qcSeries_ptDiv0_tinyDiv1_shifted`,
   `qcSeries_tinyP0_tinyDiv1_const`, `qcSeries_trueGlobalQ1_sub_base`, `qcSeries_trueGlobalQ2_sub_base`)
   and direct occupied-disk elimination theorems (`occupied_elim_direct_mod49`, `occupied_elim_direct_mod343`).
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Matrix Polynomial

/-! ## Section 1: Shared Fast `ZMod (7^2)` / `ZMod (7^3)` & Matrix Helpers -/

lemma disjoint_support_sub {A B C : Stage2.Div ℚ_[7]}
    (h1 : Disjoint A.support B.support) (h2 : Disjoint A.support C.support) :
    Disjoint A.support (B - C).support := by
  classical exact Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨h1, h2⟩)

lemma disjoint_support_add {A B C : Stage2.Div ℚ_[7]}
    (h1 : Disjoint A.support B.support) (h2 : Disjoint A.support C.support) :
    Disjoint A.support (B + C).support := by
  classical exact Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨h1, h2⟩)

def modSer5ToZMod7Hom : ModSer5 →+* ZMod 7 where
  toFun s := mod5To7 s.c0
  map_one' := by decide
  map_mul' a b := by simp [ModSer5.mul_c0]
  map_zero' := by decide
  map_add' a b := by simp

lemma mod5To7_det_ne_zero_of_inv {d : ℕ} (M : Matrix (Fin d) (Fin d) ModSer5)
    (inv7 : Matrix (Fin d) (Fin d) (ZMod 7))
    (hinv : ∀ i j : Fin d, (M.map modSer5ToZMod7Hom * inv7) i j = (1 : Matrix (Fin d) (Fin d) (ZMod 7)) i j) :
    mod5To7 M.det.c0 ≠ 0 := by
  have h1 : (M.map modSer5ToZMod7Hom * inv7).det = 1 := by
    rw [show M.map modSer5ToZMod7Hom * inv7 = 1 from Matrix.ext hinv, Matrix.det_one]
  rw [Matrix.det_mul] at h1
  have heq : (M.map modSer5ToZMod7Hom).det = modSer5ToZMod7Hom M.det := (RingHom.map_det modSer5ToZMod7Hom M).symm
  rw [heq] at h1
  intro h0
  change modSer5ToZMod7Hom M.det = 0 at h0
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

lemma evalV3_quot_eq_of_mon {d : ℕ} (Pw : Fin d → ModSer5) (f : Stage2.V 3 ModSer5)
    (xQ yQ zQ : Fin d → ModSer5) (mon : Stage2.ReducedMon 3 → Fin d → ModSer5)
    (hmon : ∀ m i, quotMul Pw (quotMul Pw (quotPow Pw xQ m.1.1) (quotPow Pw yQ m.1.2.1)) (quotPow Pw zQ m.1.2.2) i = mon m i)
    (i : Fin d) :
    evalV3_quot Pw f xQ yQ zQ i = ∑ m : Stage2.ReducedMon 3, f m * mon m i :=
  Finset.sum_congr rfl fun m _ => by rw [hmon m i]

lemma rlineWDiv_one : rlineWDiv 1 = WBasisQ7 0 := by
  change (if (1 : Fin 4) = 0 then 0 else WBasisQ7 ⟨(1 : Fin 4).1 - 1, _⟩) = WBasisQ7 0; rfl

lemma rlineWDiv_two : rlineWDiv 2 = WBasisQ7 1 := by
  change (if (2 : Fin 4) = 0 then 0 else WBasisQ7 ⟨(2 : Fin 4).1 - 1, _⟩) = WBasisQ7 1; rfl

lemma rlineWDiv_three : rlineWDiv 3 = WBasisQ7 2 := by
  change (if (3 : Fin 4) = 0 then 0 else WBasisQ7 ⟨(3 : Fin 4).1 - 1, _⟩) = WBasisQ7 2; rfl

lemma mod5To49_evalModSer5AtSevenMul (s : ModSer5) (x : ZMod (7 ^ 5)) :
    mod5To49 (evalModSer5AtSevenMul s x) = mod5To49 s.c0 + 7 * mod5To49 s.c1 * mod5To49 x := by
  unfold evalModSer5AtSevenMul; simp only [map_add, map_mul, map_pow, map_ofNat]
  have h72 : (7 : ZMod (7 ^ 2)) ^ 2 = 0 := by decide
  have h73 : (7 : ZMod (7 ^ 2)) ^ 3 = 0 := by decide
  have h74 : (7 : ZMod (7 ^ 2)) ^ 4 = 0 := by decide
  rw [mul_pow, mul_pow, mul_pow, h72, h73, h74]; ring

lemma mod5To343_evalModSer5AtSevenMul (s : ModSer5) (x : ZMod (7 ^ 5)) :
    mod5To343 (evalModSer5AtSevenMul s x) =
      mod5To343 s.c0 + 7 * mod5To343 s.c1 * mod5To343 x + 49 * mod5To343 s.c2 * (mod5To343 x) ^ 2 := by
  unfold evalModSer5AtSevenMul; simp only [map_add, map_mul, map_pow, map_ofNat]
  have h73 : (7 : ZMod (7 ^ 3)) ^ 3 = 0 := by decide
  have h74 : (7 : ZMod (7 ^ 3)) ^ 4 = 0 := by decide
  rw [mul_pow, mul_pow, mul_pow, h73, h74]; ring

lemma diskParam_L1_Q7_ne_occ (Q : Disk11) (m : ℤ_[7]) :
    ((diskParam Q m).1 : ℚ_[7]) + (diskParam Q m).2.1 + (diskParam Q m).2.2 ≠ 0 := by
  intro h0
  have hZ : (diskParam Q m).1 + (diskParam Q m).2.1 + (diskParam Q m).2.2 = 0 :=
    PadicInt.coe_eq_zero.mp (by simpa [PadicInt.coe_add] using h0)
  have h7 := congrArg PadicInt.toZMod hZ
  have hrx : PadicInt.toZMod (diskParam Q m).1 = (diskMod7Coords Q).1 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).xPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.1,
      (toZMod_diskSpec_coords Q).1]
  have hry : PadicInt.toZMod (diskParam Q m).2.1 = (diskMod7Coords Q).2.1 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).yPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.2.1,
      (toZMod_diskSpec_coords Q).2.1]
  have hrz : PadicInt.toZMod (diskParam Q m).2.2 = (diskMod7Coords Q).2.2 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).zPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.2.2,
      (toZMod_diskSpec_coords Q).2.2]
  simp only [map_add, map_zero, hrx, hry, hrz] at h7
  cases Q <;> revert h7 <;> decide

lemma h7TinyW343_quad (k : Fin 3) (Q : Disk11) :
    ∃ a b : ZMod (7 ^ 3), ∀ y : ZMod (7 ^ 3), h7TinyW343 k Q y = a * y + b * y ^ 2 := by
  refine ⟨7 * mod5To343 ((nuWBasis4 k Q).coeff 0) +
      ∑ i : Fin 3, mod4To343 (alphaBasis4 k i) * (7 * mod5To343 (diskOmega5 Q i).c0),
    196 * mod5To343 ((nuWBasis4 k Q).coeff 1) +
      ∑ i : Fin 3, mod4To343 (alphaBasis4 k i) * (196 * mod5To343 (diskOmega5 Q i).c1), fun y => ?_⟩
  unfold h7TinyW343; simp only [add_mul, Finset.sum_mul, mul_add, mul_assoc, Finset.sum_add_distrib]; ring

lemma h7TinyBaseAltRat343_quad (Q B : Disk11) :
    ∃ a b : ZMod (7 ^ 3), ∀ y : ZMod (7 ^ 3), h7TinyBaseAltRat343 Q B y = a * y + b * y ^ 2 := by
  have hw := fun k : Fin 3 => h7TinyW343_quad k B
  choose aw bw hwb using hw
  let d := dlogModSerN4_of_N9 (wAltOrd Q B) (wAltOrd_le_four Q B) (ofList9 (wAlt9LNum Q B)) (ofList9 (wAlt9LDen Q B))
  refine ⟨(∑ k : Fin 3, (aRatInt Q k : ZMod (7 ^ 3)) * aw k) + 7 * mod5To343 (d.coeff 0),
    (∑ k : Fin 3, (aRatInt Q k : ZMod (7 ^ 3)) * bw k) + 196 * mod5To343 (d.coeff 1), fun y => ?_⟩
  unfold h7TinyBaseAltRat343; dsimp only [d]
  simp only [hwb, mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_mul, mul_assoc]; ring

lemma h7TinyBaseOffset343_quad (B : Disk11) :
    ∃ a b : ZMod (7 ^ 3), ∀ y : ZMod (7 ^ 3), h7TinyBaseOffset343 B y = a * y + b * y ^ 2 := by
  have hr := fun Q : Disk11 => h7TinyBaseAltRat343_quad Q B
  choose ar br hrb using hr
  let c := coords9L B; let x := c.1; let yL := c.2.1; let z := c.2.2; let l1 := add9L (add9L x yL) z
  cases B with
  | P1 =>
    let d := dlogModSerN4_of_N9 0 (by omega) (ofList9 (sub9L (sub9L x yL) z)) (ofList9 l1)
    exact ⟨7 * mod5To343 (d.coeff 0) - 2 * ar .P2 - ar .P3 - ar .P6,
      196 * mod5To343 (d.coeff 1) - 2 * br .P2 - br .P3 - br .P6,
      fun y => by unfold h7TinyBaseOffset343; dsimp only [c, x, yL, z, l1, d] at *; simp only [hrb]; ring⟩
  | P3 =>
    let l0 := add9L yL (scale9L 3 z)
    let d := dlogModSerN4_of_N9 0 (by omega) (ofList9 (mul9L z l1)) (ofList9 (mul9L l0 l0))
    exact ⟨7 * mod5To343 (d.coeff 0) - ar .P1 - ar .P2,
      196 * mod5To343 (d.coeff 1) - br .P1 - br .P2,
      fun y => by unfold h7TinyBaseOffset343; dsimp only [c, x, yL, z, l1, l0, d] at *; simp only [hrb]; ring⟩
  | P4 | P5 =>
    let d := dlogModSerN4_of_N9 0 (by omega) (ofList9 (sub9L (sub9L x yL) z)) (ofList9 l1)
    exact ⟨7 * mod5To343 (d.coeff 0) - 2 * ar .P2 - ar .P3 - ar .P6,
      196 * mod5To343 (d.coeff 1) - 2 * br .P2 - br .P3 - br .P6,
      fun y => by unfold h7TinyBaseOffset343; dsimp only [c, x, yL, z, l1, d] at *; simp only [hrb, ↓reduceIte, or_true, true_or]; ring⟩
  | P0 | P2 | P6 | V0 | V1 | V2 | V3 =>
    let d := dlogModSerN4_of_N9 0 (by omega) (ofList9 (sub9L x z)) (ofList9 l1)
    exact ⟨7 * mod5To343 (d.coeff 0) - ar .P1 - ar .P3 - ar .P4 - ar .P5,
      196 * mod5To343 (d.coeff 1) - br .P1 - br .P3 - br .P4 - br .P5,
      fun y => by unfold h7TinyBaseOffset343; dsimp only [c, x, yL, z, l1, d] at *; simp only [hrb, reduceCtorEq, or_self, ↓reduceIte]; ring⟩

private lemma h7TinyBaseAlt343_vac_quad (Qv B : Disk11)
    (hV : Qv = .V0 ∨ Qv = .V1 ∨ Qv = .V2 ∨ Qv = .V3) :
    ∃ a b : ZMod (7 ^ 3), ∀ y : ZMod (7 ^ 3), h7TinyBaseAlt343 Qv B y = a * y + b * y ^ 2 := by
  have hr := fun r : Fin 7 => h7TinyBaseAltRat343_quad (ratDisk r) B
  choose ar br hrb using hr
  rcases h7TinyBaseOffset343_quad B with ⟨ao, bo, hob⟩
  let idx := vacComboFor Qv B
  let aL := ∑ i : Fin 6, if vacComboLC idx i = 0 then (0 : ZMod (7 ^ 3)) else
    (vacComboLC idx i : ZMod (7 ^ 3)) * (7 * mod5To343 ((dlogModSerN4_of_N9 (vacLineOrd i B) (vacLineOrd_le_four i B)
      (ofList9 (vacLineNum9L i B)) (ofList9 (vacLineDen9L i B))).coeff 0))
  let bL := ∑ i : Fin 6, if vacComboLC idx i = 0 then (0 : ZMod (7 ^ 3)) else
    (vacComboLC idx i : ZMod (7 ^ 3)) * (196 * mod5To343 ((dlogModSerN4_of_N9 (vacLineOrd i B) (vacLineOrd_le_four i B)
      (ofList9 (vacLineNum9L i B)) (ofList9 (vacLineDen9L i B))).coeff 1))
  let aR := ∑ r : Fin 7, if vacComboRC idx r = 0 then (0 : ZMod (7 ^ 3)) else (vacComboRC idx r : ZMod (7 ^ 3)) * ar r
  let bR := ∑ r : Fin 7, if vacComboRC idx r = 0 then (0 : ZMod (7 ^ 3)) else (vacComboRC idx r : ZMod (7 ^ 3)) * br r
  let aT := ∑ t : Fin 10, if vacComboTC idx t = 0 then (0 : ZMod (7 ^ 3)) else
    (vacComboTC idx t : ZMod (7 ^ 3)) * (49 * mod5To343 (bidiffMod4 B (vacTinyDisk t)).r0.c0 * (vacTinyM4Nat t : ZMod (7 ^ 3)))
  refine ⟨mod5To343 (vacComboInv5 idx) * (aL - aR - (vacComboOff idx : ZMod (7 ^ 3)) * ao - aT),
    mod5To343 (vacComboInv5 idx) * (bL - bR - (vacComboOff idx : ZMod (7 ^ 3)) * bo), fun y => ?_⟩
  have hsL : (∑ i : Fin 6, if vacComboLC idx i = 0 then (0 : ZMod (7 ^ 3)) else
      let d := dlogModSerN4_of_N9 (vacLineOrd i B) (vacLineOrd_le_four i B) (ofList9 (vacLineNum9L i B)) (ofList9 (vacLineDen9L i B))
      (vacComboLC idx i : ZMod (7 ^ 3)) * (7 * mod5To343 (d.coeff 0) * y + 196 * mod5To343 (d.coeff 1) * y ^ 2)) =
      aL * y + bL * y ^ 2 := by
    dsimp only [aL, bL]; rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have hsR : (∑ r : Fin 7, if vacComboRC idx r = 0 then (0 : ZMod (7 ^ 3)) else
      (vacComboRC idx r : ZMod (7 ^ 3)) * h7TinyBaseAltRat343 (ratDisk r) B y) =
      aR * y + bR * y ^ 2 := by
    dsimp only [aR, bR]; rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by
      split_ifs
      · ring
      · rw [hrb]; ring
  have hsT : (∑ t : Fin 10, if vacComboTC idx t = 0 then (0 : ZMod (7 ^ 3)) else
      (vacComboTC idx t : ZMod (7 ^ 3)) * (49 * mod5To343 (bidiffMod4 B (vacTinyDisk t)).r0.c0 * y * (vacTinyM4Nat t : ZMod (7 ^ 3)))) =
      aT * y := by
    dsimp only [aT]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  have hdef : h7TinyBaseAlt343 Qv B y =
      mod5To343 (vacComboInv5 idx) *
        ((∑ i : Fin 6, if vacComboLC idx i = 0 then (0 : ZMod (7 ^ 3)) else
            let d := dlogModSerN4_of_N9 (vacLineOrd i B) (vacLineOrd_le_four i B) (ofList9 (vacLineNum9L i B)) (ofList9 (vacLineDen9L i B))
            (vacComboLC idx i : ZMod (7 ^ 3)) * (7 * mod5To343 (d.coeff 0) * y + 196 * mod5To343 (d.coeff 1) * y ^ 2)) -
         (∑ r : Fin 7, if vacComboRC idx r = 0 then (0 : ZMod (7 ^ 3)) else
            (vacComboRC idx r : ZMod (7 ^ 3)) * h7TinyBaseAltRat343 (ratDisk r) B y) -
         (vacComboOff idx : ZMod (7 ^ 3)) * h7TinyBaseOffset343 B y -
         (∑ t : Fin 10, if vacComboTC idx t = 0 then (0 : ZMod (7 ^ 3)) else
            (vacComboTC idx t : ZMod (7 ^ 3)) * (49 * mod5To343 (bidiffMod4 B (vacTinyDisk t)).r0.c0 * y * (vacTinyM4Nat t : ZMod (7 ^ 3))))) := by
    rcases hV with rfl | rfl | rfl | rfl <;> rfl
  rw [hdef, hsL, hsR, hsT, hob]; ring

lemma h7TinyBaseAlt343_quad (Q B : Disk11) :
    ∃ a b : ZMod (7 ^ 3), ∀ y : ZMod (7 ^ 3), h7TinyBaseAlt343 Q B y = a * y + b * y ^ 2 := by
  cases Q with
  | P0 | P1 | P2 | P3 | P4 | P5 | P6 => exact h7TinyBaseAltRat343_quad _ B
  | V0 => exact h7TinyBaseAlt343_vac_quad .V0 B (Or.inl rfl)
  | V1 => exact h7TinyBaseAlt343_vac_quad .V1 B (Or.inr (Or.inl rfl))
  | V2 => exact h7TinyBaseAlt343_vac_quad .V2 B (Or.inr (Or.inr (Or.inl rfl)))
  | V3 => exact h7TinyBaseAlt343_vac_quad .V3 B (Or.inr (Or.inr (Or.inr rfl)))

lemma eq_quad343 {f : ZMod (7 ^ 3) → ZMod (7 ^ 3)} (hq : ∃ a b, ∀ y, f y = a * y + b * y ^ 2)
    (a0 b0 : ZMod (7 ^ 3)) (h1 : f 1 = a0 + b0) (hm1 : f (-1) = -a0 + b0) (y : ZMod (7 ^ 3)) :
    f y = a0 * y + b0 * y ^ 2 := by
  rcases hq with ⟨a, b, hf⟩
  have h1' := hf 1; have hm1' := hf (-1); rw [h1] at h1'; rw [hm1] at hm1'
  have hinv2 : (172 : ZMod (7 ^ 3)) * 2 = 1 := by decide
  have ha : a = a0 := by linear_combination 172 * (hm1' - h1') - (a - a0) * hinv2
  have hb : b = b0 := by linear_combination -172 * (h1' + hm1') - (b - b0) * hinv2
  rw [hf y, ha, hb]

/-! ## Section 2: Self-Disk `baseAltQ7 (basisDisk k)` Evaluation -/

/-- Exact self-disk (and general-disk) `baseAltQ7 (basisDisk k)` formula via `M_{k+1} / L1`:
whenever `goldLine k.succ (Q(m)) ≠ 0` (in particular for `Q = basisDisk k` and `m ≠ 0`!),
`h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 (basisDisk k)) = log7 (goldLine k.succ (Q(m)) / L1(Q(m))) + h7LocQ7 (ptDiv0Q7 Q m) (WBasisQ7 k)`. -/
theorem h7LocQ7_ptDiv0_baseAlt_basis (k : Fin 3) (Q : Disk11) (m : ℤ_[7])
    (hMk : Stage2.evalV 1 (goldLine (R := ℚ_[7]) k.succ)
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 ≠ 0) :
    Disjoint (ptDiv0Q7 Q m).1.support (baseAltQ7 (basisDisk k)).1.support ∧
    h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 (basisDisk k)) =
      log7 (Stage2.evalV 1 (goldLine (R := ℚ_[7]) k.succ)
        (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 /
        (((diskParam Q m).1 : ℚ_[7]) + (diskParam Q m).2.1 + (diskParam Q m).2.2)) +
      h7LocQ7 (ptDiv0Q7 Q m) (WBasisQ7 k) := by
  classical
  let u := Stage2.toFuncFieldUnit 1 (goldLine (R := ℚ_[7]) k.succ) (goldLine_ne_zero k.succ) /
           Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne
  have hdiv_u : Stage2.divFunc u = baseAltQ7 (basisDisk k) - WBasisQ7 k := by
    apply Subtype.ext; change Stage2.divFuncRaw u = _
    have h1 : Stage2.divFuncRaw u =
        Stage2.divHom 1 (goldLine (R := ℚ_[7]) k.succ) (goldLine_ne_zero k.succ) -
        Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne :=
      Stage2.divHomRatio_val 1 _ _ (goldLine_ne_zero k.succ) L1_V1_Q7_ne
    have hpt : Stage2.ptPlace (goldBasePt ℚ_[7] k.succ) = Stage2.ptPlace (diskParamPt (basisDisk k) 0) := by
      fin_cases k
      · change Stage2.ptPlace (Stage2.P1_pt ℚ_[7]) = Stage2.ptPlace (diskParamPt .P1 0); rw [diskParamPt_P1_zero]
      · change Stage2.ptPlace (Stage2.P2_pt ℚ_[7]) = Stage2.ptPlace (diskParamPt .P2 0); rw [diskParamPt_P2_zero]
      · change Stage2.ptPlace (Stage2.P4_pt ℚ_[7]) = Stage2.ptPlace (diskParamPt .P4 0); rw [diskParamPt_P4_zero]
    rw [h1]
    change _ = (Finsupp.single (Stage2.ptPlace (diskParamPt (basisDisk k) 0)) 1 - D0_altQ7) -
      (RLineF ℚ_[7] 0 - RLineF ℚ_[7] k.succ)
    rw [D0_altQ7, RLineF, RLineF, hpt]; abel
  have hL1p : Stage2.evalV 1 (L1_V1_b ℚ_[7]) (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 =
      ((diskParam Q m).1 : ℚ_[7]) + (diskParam Q m).2.1 + (diskParam Q m).2.2 := by
    unfold L1_V1_b; rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ (diskParam_coe_qfPoly Q m)]; ring
  have hL10 : Stage2.evalV 1 (L1_V1_b ℚ_[7]) (1 : ℚ_[7]) 0 0 = 1 := by
    unfold L1_V1_b; rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; ring
  have hMk0 : Stage2.evalV 1 (goldLine (R := ℚ_[7]) k.succ) (1 : ℚ_[7]) 0 0 = 1 := by
    match k with
    | 0 | 1 | 2 =>
      change Stage2.evalV 1 (Stage2.mapV 1 (Int.castRingHom ℚ_[7]) (Stage2.linFormV1 _ _ _)) 1 0 0 = 1
      rw [mapV_linFormV1]
      simp only [eq_intCast, Int.cast_one, Int.cast_zero, Int.cast_neg, Int.cast_ofNat]
      rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; ring
  rcases h7LocQ7_ptDiv0_divHomRatio_unit Q m (goldLine k.succ) (L1_V1_b ℚ_[7])
    (goldLine_ne_zero k.succ) L1_V1_Q7_ne hMk (hL1p.symm ▸ diskParam_L1_Q7_ne_occ Q m)
    (hMk0.symm ▸ one_ne_zero) (hL10.symm ▸ one_ne_zero) with ⟨hdu, hvu⟩
  have hbase_eq : baseAltQ7 (basisDisk k) = Stage2.divFunc u + WBasisQ7 k :=
    eq_add_of_sub_eq hdiv_u.symm
  have hdW := disjoint_ptDiv0Q7_WBasisQ7 Q m k
  have hdu' : Disjoint (ptDiv0Q7 Q m).1.support (Stage2.divFunc u).1.support := hdu.symm
  rw [hbase_eq]
  refine ⟨disjoint_support_add hdu' hdW, ?_⟩
  rw [h7LocQ7_add_right hdu' hdW, hvu, hL1p, hMk0, hL10, div_one, div_one]

/-! ## Section 3: Generalized `mem_homSpace_occ`, `TruncSerQ`, & Fixed-Point Vanishing -/

private lemma disjoint_divHom_linFormV1_of_cross_ne_zero (a1 b1 c1 a2 b2 c2 : ℚ_[7])
    (h1 : Stage2.linFormV1 a1 b1 c1 ≠ 0) (h2 : Stage2.linFormV1 a2 b2 c2 ≠ 0)
    (hcross : qfPoly (b1 * c2 - c1 * b2) (c1 * a2 - a1 * c2) (a1 * b2 - b1 * a2) ≠ 0) :
    Disjoint (Stage2.divHom 1 (Stage2.linFormV1 a1 b1 c1) h1).support
      (Stage2.divHom 1 (Stage2.linFormV1 a2 b2 c2) h2).support := by
  classical
  let K := AlgebraicClosure ℚ_[7]
  let φ : ℚ_[7] →+* K := algebraMap ℚ_[7] K
  have h13K : (13 : K) ≠ 0 := by rw [← map_ofNat φ 13]; exact (map_ne_zero φ).mpr (by norm_num)
  have : Fact ((13 : K) ≠ 0) := ⟨h13K⟩
  rw [Finset.disjoint_left]; intro v hv1 hv2
  have hL1K : Stage2.mapV 1 φ (Stage2.linFormV1 a1 b1 c1) = Stage2.linFormV1 (φ a1) (φ b1) (φ c1) :=
    mapV_linFormV1 φ a1 b1 c1
  have hL2K : Stage2.mapV 1 φ (Stage2.linFormV1 a2 b2 c2) = Stage2.linFormV1 (φ a2) (φ b2) (φ c2) :=
    mapV_linFormV1 φ a2 b2 c2
  have h1K : Stage2.linFormV1 (φ a1) (φ b1) (φ c1) ≠ 0 := fun h0 => h1 (by
    ext m; apply φ.injective; have := congrFun (hL1K.trans h0) m; simpa [Stage2.mapV] using this)
  have h2K : Stage2.linFormV1 (φ a2) (φ b2) (φ c2) ≠ 0 := fun h0 => h2 (by
    ext m; apply φ.injective; have := congrFun (hL2K.trans h0) m; simpa [Stage2.mapV] using this)
  have hsupp_map : ∀ {D : Stage2.Div ℚ_[7]}, 0 ≤ D → v ∈ D.support →
      ∃ w : Stage2.Place K, w ∈ (Stage2.mapDiv φ D).support ∧
        w ∈ (Stage2.mapDiv φ (Finsupp.single v (1 : ℤ))).support := fun {D} hD hv => by
    have hpos : (0 : ℤ) < D v := lt_of_le_of_ne (hD v) (Ne.symm (Finsupp.mem_support_iff.mp hv))
    have hle : Finsupp.single v (1 : ℤ) ≤ D := fun u => by
      by_cases hu : u = v; · subst hu; simp; omega
      · rw [Finsupp.single_eq_of_ne hu]; exact hD u
    have hmap_le : Stage2.mapDiv φ (Finsupp.single v (1 : ℤ)) ≤ Stage2.mapDiv φ D :=
      sub_nonneg.mp (by rw [← map_sub]; exact mapDiv_nonneg φ (sub_nonneg.mpr hle))
    have hne : Stage2.mapDiv φ (Finsupp.single v (1 : ℤ)) ≠ 0 := fun h0 => by
      have hd := congrArg Stage2.degDiv h0
      rw [Stage2.degDiv_mapDiv, Stage2.degDiv_single, map_zero, mul_one] at hd
      exact absurd hd (by have := Stage2.placeDeg_pos v; omega)
    obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hnn := mapDiv_nonneg φ (Finsupp.single_nonneg.mpr (by norm_num : (0 : ℤ) ≤ 1) : 0 ≤ Finsupp.single v (1 : ℤ))
    have hw_pos : (0 : ℤ) < Stage2.mapDiv φ (Finsupp.single v (1 : ℤ)) w :=
      lt_of_le_of_ne (hnn w) (Ne.symm (Finsupp.mem_support_iff.mp hw))
    exact ⟨w, Finsupp.mem_support_iff.mpr (by have := hmap_le w; omega), hw⟩
  obtain ⟨w, hw1, hws⟩ := hsupp_map (Stage2.divHom_nonneg 1 _ h1) hv1
  have hpos2 : (0 : ℤ) < Stage2.divHom 1 (Stage2.linFormV1 a2 b2 c2) h2 v :=
    lt_of_le_of_ne (Stage2.divHom_nonneg 1 _ h2 v) (Ne.symm (Finsupp.mem_support_iff.mp hv2))
  have hle2 : Finsupp.single v (1 : ℤ) ≤ Stage2.divHom 1 (Stage2.linFormV1 a2 b2 c2) h2 := fun u => by
    by_cases hu : u = v; · subst hu; simp; omega
    · rw [Finsupp.single_eq_of_ne hu]; exact Stage2.divHom_nonneg 1 _ h2 u
  have hmap_le2 : Stage2.mapDiv φ (Finsupp.single v (1 : ℤ)) ≤ Stage2.mapDiv φ (Stage2.divHom 1 _ h2) :=
    sub_nonneg.mp (by rw [← map_sub]; exact mapDiv_nonneg φ (sub_nonneg.mpr hle2))
  have hw2 : w ∈ (Stage2.mapDiv φ (Stage2.divHom 1 (Stage2.linFormV1 a2 b2 c2) h2)).support := by
    have hnn := mapDiv_nonneg φ (Finsupp.single_nonneg.mpr (by norm_num : (0 : ℤ) ≤ 1) : 0 ≤ Finsupp.single v (1 : ℤ))
    have hw_pos : (0 : ℤ) < Stage2.mapDiv φ (Finsupp.single v (1 : ℤ)) w :=
      lt_of_le_of_ne (hnn w) (Ne.symm (Finsupp.mem_support_iff.mp hws))
    exact Finsupp.mem_support_iff.mpr (by have := hmap_le2 w; omega)
  have hdiv1K : Stage2.mapDiv φ (Stage2.divHom 1 (Stage2.linFormV1 a1 b1 c1) h1) =
      Stage2.divHom 1 (Stage2.linFormV1 (φ a1) (φ b1) (φ c1)) h1K := by
    rw [Stage2.mapDiv_divHom]; congr 1
  have hdiv2K : Stage2.mapDiv φ (Stage2.divHom 1 (Stage2.linFormV1 a2 b2 c2) h2) =
      Stage2.divHom 1 (Stage2.linFormV1 (φ a2) (φ b2) (φ c2)) h2K := by
    rw [Stage2.mapDiv_divHom]; congr 1
  rw [hdiv1K] at hw1; rw [hdiv2K] at hw2
  obtain ⟨R, hR⟩ := effDiv_eq_sum_ptPlace 4 (Stage2.divHom 1 _ h1K) (Stage2.divHom_nonneg 1 _ h1K)
    (by rw [Stage2.degDiv_divHom]; norm_num)
  have hw_pt : ∃ P : Stage2.QfPoint K, Stage2.ptPlace P = w := by
    rw [hR] at hw1
    by_contra hall; push Not at hall
    rw [Finsupp.mem_support_iff, Finset.sum_apply'] at hw1
    exact hw1 (Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hall (R i))))
  rcases hw_pt with ⟨P, rfl⟩
  induction P using Quotient.inductionOn with
  | _ rep =>
    have hP1 : φ a1 * rep.x + φ b1 * rep.y + φ c1 * rep.z = 0 := by
      have hp : 0 < Stage2.divHom 1 (Stage2.linFormV1 (φ a1) (φ b1) (φ c1)) h1K (Stage2.ptPlace ⟦rep⟧) :=
        lt_of_le_of_ne (Stage2.divHom_nonneg 1 _ h1K _) (Ne.symm (Finsupp.mem_support_iff.mp hw1))
      have hev := (Stage2.divHom_ptPlace_pos_iff 1 _ h1K rep.x rep.y rep.z rep.hne rep.hQ).mp hp
      rwa [Stage2.evalV_linFormV1 _ _ _ _ _ _ rep.hQ] at hev
    have hP2 : φ a2 * rep.x + φ b2 * rep.y + φ c2 * rep.z = 0 := by
      have hp : 0 < Stage2.divHom 1 (Stage2.linFormV1 (φ a2) (φ b2) (φ c2)) h2K (Stage2.ptPlace ⟦rep⟧) :=
        lt_of_le_of_ne (Stage2.divHom_nonneg 1 _ h2K _) (Ne.symm (Finsupp.mem_support_iff.mp hw2))
      have hev := (Stage2.divHom_ptPlace_pos_iff 1 _ h2K rep.x rep.y rep.z rep.hne rep.hQ).mp hp
      rwa [Stage2.evalV_linFormV1 _ _ _ _ _ _ rep.hQ] at hev
    let px := φ b1 * φ c2 - φ c1 * φ b2
    let py := φ c1 * φ a2 - φ a1 * φ c2
    let pz := φ a1 * φ b2 - φ b1 * φ a2
    have hcrK : qfPoly px py pz ≠ 0 := by
      have hm : φ (qfPoly (b1 * c2 - c1 * b2) (c1 * a2 - a1 * c2) (a1 * b2 - b1 * a2)) = qfPoly px py pz := by
        rw [Stage2.map_qfPoly]; simp [px, py, pz]
      rw [← hm]; exact (map_ne_zero φ).mpr hcross
    have hxy : rep.x * py = px * rep.y := by dsimp only [px, py]; linear_combination -φ c2 * hP1 + φ c1 * hP2
    have hxz : rep.x * pz = px * rep.z := by dsimp only [px, pz]; linear_combination φ b2 * hP1 - φ b1 * hP2
    have hyx : rep.y * px = py * rep.x := by rw [mul_comm, ← hxy, mul_comm]
    have hyz : rep.y * pz = py * rep.z := by dsimp only [py, pz]; linear_combination -φ a2 * hP1 + φ a1 * hP2
    have hzx : rep.z * px = pz * rep.x := by rw [mul_comm, ← hxz, mul_comm]
    have hzy : rep.z * py = pz * rep.y := by rw [mul_comm, ← hyz, mul_comm]
    have hkill : ∀ (t : K), t ^ 4 * qfPoly px py pz = 0 → t = 0 := fun t ht =>
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ht).resolve_right hcrK)
    have hrx : rep.x = 0 := hkill rep.x (by
      have h := Stage2.qfPoly_homog rep.x px py pz
      rw [mul_comm rep.x px, hxy, hxz, Stage2.qfPoly_homog px rep.x rep.y rep.z, rep.hQ, mul_zero] at h
      exact h.symm)
    have hry : rep.y = 0 := hkill rep.y (by
      have h := Stage2.qfPoly_homog rep.y px py pz
      rw [hyx, mul_comm rep.y py, hyz, Stage2.qfPoly_homog py rep.x rep.y rep.z, rep.hQ, mul_zero] at h
      exact h.symm)
    have hrz : rep.z = 0 := hkill rep.z (by
      have h := Stage2.qfPoly_homog rep.z px py pz
      rw [hzx, hzy, mul_comm rep.z pz, Stage2.qfPoly_homog pz rep.x rep.y rep.z, rep.hQ, mul_zero] at h
      exact h.symm)
    rcases rep.hne with h | h | h
    · exact h hrx
    · exact h hry
    · exact h hrz

/-- Distinct golden lines `RLineF ℚ_[7] l1` and `RLineF ℚ_[7] l2` have disjoint supports! -/
theorem disjoint_RLineF_of_ne {l1 l2 : Fin 4} (hne : l1 ≠ l2) :
    Disjoint (RLineF ℚ_[7] l1).support (RLineF ℚ_[7] l2).support := by
  classical
  have hsub : ∀ l : Fin 4, (RLineF ℚ_[7] l).support ⊆
      (Stage2.divHom 1 (goldLine (R := ℚ_[7]) l) (goldLine_ne_zero l)).support := fun l v hv => by
    have hnn := RLineF_nonneg l v
    have hpos : (0 : ℤ) < RLineF ℚ_[7] l v := lt_of_le_of_ne hnn (Ne.symm (Finsupp.mem_support_iff.mp hv))
    have hle : RLineF ℚ_[7] l v ≤ Stage2.divHom 1 (goldLine (R := ℚ_[7]) l) (goldLine_ne_zero l) v := by
      unfold RLineF; rw [Finsupp.sub_apply]
      have : (0 : ℤ) ≤ Finsupp.single (Stage2.ptPlace (goldBasePt ℚ_[7] l)) (1 : ℤ) v :=
        Finsupp.single_nonneg.mpr (by norm_num) v
      omega
    exact Finsupp.mem_support_iff.mpr (by omega)
  refine Disjoint.mono (hsub l1) (hsub l2) ?_
  have hgl : ∀ l : Fin 4, goldLine (R := ℚ_[7]) l =
      match l with
      | 0 => Stage2.linFormV1 0 1 3
      | 1 => Stage2.linFormV1 1 0 (-3)
      | 2 => Stage2.linFormV1 1 (-1) 1
      | 3 => Stage2.linFormV1 1 1 (-2) := fun l => by
    fin_cases l <;>
    · change Stage2.mapV 1 (Int.castRingHom ℚ_[7]) _ = _
      unfold goldLineZ; rw [mapV_linFormV1]; simp
  have hd : ∀ (a1 b1 c1 a2 b2 c2 : ℚ_[7])
      (he1 : goldLine (R := ℚ_[7]) l1 = Stage2.linFormV1 a1 b1 c1)
      (he2 : goldLine (R := ℚ_[7]) l2 = Stage2.linFormV1 a2 b2 c2),
      qfPoly (b1 * c2 - c1 * b2) (c1 * a2 - a1 * c2) (a1 * b2 - b1 * a2) ≠ 0 →
      Disjoint (Stage2.divHom 1 (goldLine (R := ℚ_[7]) l1) (goldLine_ne_zero l1)).support
        (Stage2.divHom 1 (goldLine (R := ℚ_[7]) l2) (goldLine_ne_zero l2)).support := by
    intro a1 b1 c1 a2 b2 c2 he1 he2 hcr
    have h1 : Stage2.linFormV1 a1 b1 c1 ≠ 0 := he1 ▸ goldLine_ne_zero l1
    have h2 : Stage2.linFormV1 a2 b2 c2 ≠ 0 := he2 ▸ goldLine_ne_zero l2
    have hd1 : Stage2.divHom 1 (goldLine (R := ℚ_[7]) l1) (goldLine_ne_zero l1) =
        Stage2.divHom 1 (Stage2.linFormV1 a1 b1 c1) h1 := by congr 1
    have hd2 : Stage2.divHom 1 (goldLine (R := ℚ_[7]) l2) (goldLine_ne_zero l2) =
        Stage2.divHom 1 (Stage2.linFormV1 a2 b2 c2) h2 := by congr 1
    rw [hd1, hd2]; exact disjoint_divHom_linFormV1_of_cross_ne_zero a1 b1 c1 a2 b2 c2 h1 h2 hcr
  fin_cases l1 <;> fin_cases l2 <;>
    first
    | exact absurd rfl hne
    | exact hd _ _ _ _ _ _ (hgl _) (hgl _) (by unfold qfPoly; norm_num)

/-- Generalized `homSpace` membership supporting ANY `rlines.Nodup` (lengths `0, 1, 2, ...`). -/
theorem mem_homSpace_occ (rlines : List (Fin 4)) (hrl_nd : rlines.Nodup)
    (fix : List (Disk11 × ℤ)) (hfix_nd : (fix.map Prod.fst).Nodup)
    (f : Stage2.V 3 ℤ)
    (hrl : ∀ l ∈ rlines, ∃ q : Stage2.V 3 ℚ,
      Stage2.mulV 3 1 (Stage2.mapV 3 (Int.castRingHom ℚ) f) (goldAuxLine l) = Stage2.mulV 1 3 (goldLine l) q)
    (hfix : ∀ bk ∈ fix, ∀ hfQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) ≠ 0,
      bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1 ≤
        Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) hfQ) :
    Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) ∈
      Stage2.homSpace 3 ((rlines.map (RLineF ℚ_[7])).sum +
        (fix.map (fun bk => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  classical
  intro hfQ pl
  have hf_map : Stage2.mapV 3 (algebraMap ℚ ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) f) =
      Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) := by
    ext e; simp [Stage2.mapV]
  have hfQQ : Stage2.mapV 3 (algebraMap ℚ ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) f) ≠ 0 :=
    hf_map.symm ▸ hfQ
  have hrl_le_one : ∀ l ∈ rlines, RLineF ℚ_[7] l ≤ Stage2.divHom 3 _ hfQ := fun l hl p => by
    rcases hrl l hl with ⟨q, hq⟩
    have h1 := RLineQ7_le_divHom_of_mul_eq l (Stage2.mapV 3 (Int.castRingHom ℚ) f) q hfQQ hq p
    have hdiv_eq : Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℚ ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) f)) hfQQ =
        Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) hfQ := by
      congr 1
    simpa [hdiv_eq] using h1
  have hrl_bound : ∀ L : List (Fin 4), L.Nodup → (∀ l ∈ L, RLineF ℚ_[7] l ≤ Stage2.divHom 3 _ hfQ) →
      (L.map (RLineF ℚ_[7])).sum pl ≤ Stage2.divHom 3 _ hfQ pl ∧
      ((∀ l ∈ L, pl ∉ (RLineF ℚ_[7] l).support) → (L.map (RLineF ℚ_[7])).sum pl = 0) := by
    intro L hnd hle
    induction L with
    | nil => exact ⟨by simp; exact Stage2.divHom_nonneg 3 _ hfQ pl, fun _ => by simp⟩
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rcases ih hnd.2 (fun l hl => hle l (List.mem_cons_of_mem a hl)) with ⟨ih_le, ih_zero⟩
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply]
      refine ⟨?_, fun hnot => ?_⟩
      · by_cases ha : pl ∈ (RLineF ℚ_[7] a).support
        · have ht0 : (t.map (RLineF ℚ_[7])).sum pl = 0 := ih_zero fun l hl hpl =>
            Finset.disjoint_left.mp (disjoint_RLineF_of_ne (fun he => hnd.1 (by rwa [he]))) ha hpl
          rw [ht0, add_zero]; exact hle a List.mem_cons_self pl
        · rw [Finsupp.notMem_support_iff.mp ha, zero_add]; exact ih_le
      · rw [Finsupp.notMem_support_iff.mp (hnot a List.mem_cons_self), zero_add]
        exact ih_zero fun l hl => hnot l (List.mem_cons_of_mem a hl)
  have hfix_bound : ∀ L : List (Disk11 × ℤ), (L.map Prod.fst).Nodup →
      (∀ bk ∈ L, bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1 ≤ Stage2.divHom 3 _ hfQ) →
      (L.map (fun bk => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) (1 : ℤ))).sum pl ≤
        Stage2.divHom 3 _ hfQ pl ∧
      ((∀ bk ∈ L, pl ≠ Stage2.ptPlace (diskParamPt bk.1 0)) →
        (L.map (fun bk => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) (1 : ℤ))).sum pl = 0) := by
    intro L hnd hle
    induction L with
    | nil => exact ⟨by simp; exact Stage2.divHom_nonneg 3 _ hfQ pl, fun _ => by simp⟩
    | cons bk t ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases ih hnd.2 (fun x hx => hle x (List.mem_cons_of_mem bk hx)) with ⟨ih_le, ih_zero⟩
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply]
      refine ⟨?_, fun hne => ?_⟩
      · by_cases hp : pl = Stage2.ptPlace (diskParamPt bk.1 0)
        · have ht0 : (t.map (fun x => x.2 • Finsupp.single (Stage2.ptPlace (diskParamPt x.1 0)) (1 : ℤ))).sum pl = 0 :=
            ih_zero fun x hx hpx => hnd.1 (List.mem_map.mpr ⟨x, hx, (ptPlace_diskParamPt_inj (hp.symm.trans hpx)).1.symm⟩)
          rw [ht0, add_zero]; exact hle bk List.mem_cons_self pl
        · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hp, smul_zero, zero_add]; exact ih_le
      · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (hne bk List.mem_cons_self), smul_zero, zero_add]
        exact ih_zero fun x hx => hne x (List.mem_cons_of_mem bk hx)
  rcases hrl_bound rlines hrl_nd hrl_le_one with ⟨hrl_le, hrl_zero⟩
  rcases hfix_bound fix hfix_nd (fun bk hbk => hfix bk hbk hfQ) with ⟨hfl, hfz⟩
  rw [Finsupp.add_apply]
  by_cases hp : ∃ bk ∈ fix, pl = Stage2.ptPlace (diskParamPt bk.1 0)
  · rcases hp with ⟨bk, _, rfl⟩
    rw [hrl_zero (fun l _ => ptPlace_notMem_RLineQ7 bk.1 0 l), zero_add]; exact hfl
  · push Not at hp; rw [hfz hp, add_zero]; exact hrl_le

/-- Computable `DecidableEq` on `TruncSerQ N` for instant kernel `decide +kernel` over exact `ℚ`! -/
instance truncSerQ_decidableEq (N : ℕ) : DecidableEq (TruncSerQ N) :=
  fun a b => decidable_of_iff (a.coeff = b.coeff)
    ⟨fun h => by cases a; cases b; congr, fun h => congrArg TruncSerQ.coeff h⟩

/-- Generalized exact rational Taylor uniqueness in `TruncSerQ N` (works for ANY rational parameter `p0 : ℚ`,
including `P5 (y0 = -1)` and `P6 (z0 = 2/5)`!). -/
theorem toTruncSerQ7_implicitPS_eq_rat {N : ℕ} (hN : 0 < N) (S : DiskSpec) (p0 : ℚ) (wQ : TruncSerQ N)
    (hc0 : (wQ.coeff ⟨0, hN⟩ : ℚ_[7]) = (S.w0 : ℚ_[7]))
    (hQQ :
      match S.chart with
      | .chartXParamY => qfPoly 1 (TruncSerQ.lin N p0) wQ = 0
      | .chartXParamZ => qfPoly 1 wQ (TruncSerQ.lin N p0) = 0
      | .chartYParamZ => qfPoly wQ 1 (TruncSerQ.lin N p0) = 0)
    (hparam :
      match S.chart with
      | .chartXParamY => (p0 : ℚ_[7]) = (S.y0 : ℚ_[7])
      | .chartXParamZ => (p0 : ℚ_[7]) = (S.z0 : ℚ_[7])
      | .chartYParamZ => (p0 : ℚ_[7]) = (S.z0 : ℚ_[7])) :
    toTruncSerQ7Hom N S.implicitPS = truncSerQToQ7 N wQ := by
  classical
  set a := toTruncSerQ7Hom N S.implicitPS
  set b := truncSerQToQ7 N wQ
  have hQa : match S.chart with
      | .chartXParamY => qfPoly 1 (TruncSerQ7.lin N (S.y0 : ℚ_[7])) a = 0
      | .chartXParamZ => qfPoly 1 a (TruncSerQ7.lin N (S.z0 : ℚ_[7])) = 0
      | .chartYParamZ => qfPoly a 1 (TruncSerQ7.lin N (S.z0 : ℚ_[7])) = 0 := by
    have h0 := congrArg (toTruncSerQ7Hom N) S.qfPoly_PS
    rw [Stage2.map_qfPoly, map_zero] at h0
    have hlin : ∀ c : ℤ_[7], toTruncSerQ7Hom N (PowerSeries.C c + PowerSeries.X) = TruncSerQ7.lin N (c : ℚ_[7]) := fun c => by
      apply TruncSerQ7.ext; funext i; change ((PowerSeries.coeff i.1 (PowerSeries.C c + PowerSeries.X) : ℤ_[7]) : ℚ_[7]) = _
      rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
      by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> simp [h0, h1, TruncSerQ7.lin]
    cases hc : S.chart <;>
      simpa only [DiskSpec.xPS, DiskSpec.yPS, DiskSpec.zPS, DiskSpec.coordsFromW, hc, map_one, hlin, a] using h0
  have hQb : match S.chart with
      | .chartXParamY => qfPoly 1 (TruncSerQ7.lin N (S.y0 : ℚ_[7])) b = 0
      | .chartXParamZ => qfPoly 1 b (TruncSerQ7.lin N (S.z0 : ℚ_[7])) = 0
      | .chartYParamZ => qfPoly b 1 (TruncSerQ7.lin N (S.z0 : ℚ_[7])) = 0 := by
    have hlinQ : ∀ r : ℚ, truncSerQToQ7 N (TruncSerQ.lin N r) = TruncSerQ7.lin N (r : ℚ_[7]) := fun r => by
      apply TruncSerQ7.ext; funext i; change ((if i.1 = 0 then r else if i.1 = 1 then 1 else 0 : ℚ) : ℚ_[7]) = _
      by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> simp [h0, h1, TruncSerQ7.lin]
    cases hc : S.chart <;> simp only [hc] at hQQ hparam ⊢ <;>
    · have h := congrArg (truncSerQToQ7 N) hQQ; rw [Stage2.map_qfPoly, map_zero, map_one, hlinQ, hparam] at h; exact h
  have hdQ_ne : ((S.dQImp S.x0 S.y0 S.z0 : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 => by
    have h1 := congrArg (algebraMap ℤ_[7] ℚ_[7]) S.dQImp_mul_invDQ0
    rw [map_mul, map_one] at h1; change ((S.dQImp S.x0 S.y0 S.z0 : ℤ_[7]) : ℚ_[7]) * _ = 1 at h1
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  let lift (u : TruncSerQ7 N) : PowerSeries ℚ_[7] := PowerSeries.mk fun k => if hk : k < N then u.coeff ⟨k, hk⟩ else 0
  have hlift : ∀ (u : TruncSerQ7 N) (i : Fin N), PowerSeries.coeff i.1 (lift u) = u.coeff i := fun u i => by simp [lift, i.2]
  have hqf_lift : ∀ (u1 u2 u3 : TruncSerQ7 N) (i : Fin N),
      PowerSeries.coeff i.1 (qfPoly (lift u1) (lift u2) (lift u3)) = (qfPoly u1 u2 u3).coeff i := by
    intro u1 u2 u3 i
    let proj : PowerSeries ℚ_[7] →+* TruncSerQ7 N :=
      { toFun := fun f => ⟨fun j => PowerSeries.coeff j.1 f⟩
        map_one' := by
          apply TruncSerQ7.ext; funext j; change PowerSeries.coeff j.1 (1 : PowerSeries ℚ_[7]) = (TruncSerQ7.ofConst N 1).coeff j
          by_cases h0 : j.1 = 0 <;> simp [h0, PowerSeries.coeff_one, TruncSerQ7.ofConst]
        map_mul' := fun f g => by
          apply TruncSerQ7.ext; funext j; change PowerSeries.coeff j.1 (f * g) = _
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => PowerSeries.coeff r f * PowerSeries.coeff s g),
            ← Fin.sum_univ_eq_sum_range]; rfl
        map_zero' := by apply TruncSerQ7.ext; funext j; simp; rfl
        map_add' := fun f g => by apply TruncSerQ7.ext; funext j; simp; rfl }
    have hpl : ∀ u : TruncSerQ7 N, proj (lift u) = u := fun u => by apply TruncSerQ7.ext; funext j; exact hlift u j
    have h := congrArg (fun x => x.coeff i) (Stage2.map_qfPoly proj (lift u1) (lift u2) (lift u3))
    rwa [hpl, hpl, hpl] at h
  have ha0 : a.coeff ⟨0, hN⟩ = b.coeff ⟨0, hN⟩ := by
    change ((PowerSeries.coeff 0 S.implicitPS : ℤ_[7]) : ℚ_[7]) = (wQ.coeff ⟨0, hN⟩ : ℚ_[7])
    rw [hc0, DiskSpec.implicitPS, PowerSeries.coeff_mk, DiskSpec.implicitCoeff_zero]
  have hall : ∀ k : ℕ, (hk : k < N) → a.coeff ⟨k, hk⟩ = b.coeff ⟨k, hk⟩ := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk; cases k with
      | zero => exact ha0
      | succ m =>
        have hagree : ∀ j < m + 1, PowerSeries.coeff j (lift a) = PowerSeries.coeff j (lift b) := fun j hj => by
          rw [hlift a ⟨j, by omega⟩, hlift b ⟨j, by omega⟩]; exact ih j hj (by omega)
        have hhc := S.hChart
        cases hc : S.chart
        · simp only [hc] at hhc hQa hQb
          have hlin := coeff_qfPoly_sub_Z (X := lift 1) (Y := lift (TruncSerQ7.lin N (S.y0 : ℚ_[7])))
            (Z1 := lift a) (Z2 := lift b) (Nat.succ_pos m) hagree
          rw [hqf_lift _ _ _ ⟨m + 1, hk⟩, hqf_lift _ _ _ ⟨m + 1, hk⟩, hQa, hQb] at hlin
          have hx0 : PowerSeries.coeff 0 (lift (1 : TruncSerQ7 N)) = (S.x0 : ℚ_[7]) := by
            rw [hlift _ ⟨0, hN⟩]; change (1 : ℚ_[7]) = _; simp [hhc]
          have hy0 : PowerSeries.coeff 0 (lift (TruncSerQ7.lin N (S.y0 : ℚ_[7]))) = (S.y0 : ℚ_[7]) := by
            rw [hlift _ ⟨0, hN⟩]; simp [TruncSerQ7.lin]
          have hz0 : PowerSeries.coeff 0 (lift a) = (S.z0 : ℚ_[7]) := by
            rw [hlift a ⟨0, hN⟩, ha0, show b.coeff ⟨0, hN⟩ = (S.w0 : ℚ_[7]) from hc0]; simp [DiskSpec.w0, hc]
          rw [hx0, hy0, hz0, hlift a ⟨m + 1, hk⟩, hlift b ⟨m + 1, hk⟩] at hlin
          have hdz : qfDz (S.x0 : ℚ_[7]) (S.y0 : ℚ_[7]) (S.z0 : ℚ_[7]) = ((S.dQImp S.x0 S.y0 S.z0 : ℤ_[7]) : ℚ_[7]) := by
            simp [DiskSpec.dQImp, hc, qfDz]; norm_cast
          rw [hdz] at hlin; simp only [show (0 : TruncSerQ7 N).coeff _ = 0 from rfl, sub_self] at hlin
          exact sub_eq_zero.mp ((mul_eq_zero.mp hlin.symm).resolve_left hdQ_ne)
        · simp only [hc] at hhc hQa hQb
          have hlin := coeff_qfPoly_sub_Y (X := lift 1) (Y1 := lift a) (Y2 := lift b)
            (Z := lift (TruncSerQ7.lin N (S.z0 : ℚ_[7]))) (Nat.succ_pos m) hagree
          rw [hqf_lift _ _ _ ⟨m + 1, hk⟩, hqf_lift _ _ _ ⟨m + 1, hk⟩, hQa, hQb] at hlin
          have hx0 : PowerSeries.coeff 0 (lift (1 : TruncSerQ7 N)) = (S.x0 : ℚ_[7]) := by
            rw [hlift _ ⟨0, hN⟩]; change (1 : ℚ_[7]) = _; simp [hhc]
          have hy0 : PowerSeries.coeff 0 (lift a) = (S.y0 : ℚ_[7]) := by
            rw [hlift a ⟨0, hN⟩, ha0, show b.coeff ⟨0, hN⟩ = (S.w0 : ℚ_[7]) from hc0]; simp [DiskSpec.w0, hc]
          have hz0 : PowerSeries.coeff 0 (lift (TruncSerQ7.lin N (S.z0 : ℚ_[7]))) = (S.z0 : ℚ_[7]) := by
            rw [hlift _ ⟨0, hN⟩]; simp [TruncSerQ7.lin]
          rw [hx0, hy0, hz0, hlift a ⟨m + 1, hk⟩, hlift b ⟨m + 1, hk⟩] at hlin
          have hdy : qfDy (S.x0 : ℚ_[7]) (S.y0 : ℚ_[7]) (S.z0 : ℚ_[7]) = ((S.dQImp S.x0 S.y0 S.z0 : ℤ_[7]) : ℚ_[7]) := by
            simp [DiskSpec.dQImp, hc, qfDy]; norm_cast
          rw [hdy] at hlin; simp only [show (0 : TruncSerQ7 N).coeff _ = 0 from rfl, sub_self] at hlin
          exact sub_eq_zero.mp ((mul_eq_zero.mp hlin.symm).resolve_left hdQ_ne)
        · simp only [hc] at hhc hQa hQb
          have hlin := coeff_qfPoly_sub_X (X1 := lift a) (X2 := lift b) (Y := lift 1)
            (Z := lift (TruncSerQ7.lin N (S.z0 : ℚ_[7]))) (Nat.succ_pos m) hagree
          rw [hqf_lift _ _ _ ⟨m + 1, hk⟩, hqf_lift _ _ _ ⟨m + 1, hk⟩, hQa, hQb] at hlin
          have hx0 : PowerSeries.coeff 0 (lift a) = (S.x0 : ℚ_[7]) := by
            rw [hlift a ⟨0, hN⟩, ha0, show b.coeff ⟨0, hN⟩ = (S.w0 : ℚ_[7]) from hc0]; simp [DiskSpec.w0, hc]
          have hy0 : PowerSeries.coeff 0 (lift (1 : TruncSerQ7 N)) = (S.y0 : ℚ_[7]) := by
            rw [hlift _ ⟨0, hN⟩]; change (1 : ℚ_[7]) = _; simp [hhc]
          have hz0 : PowerSeries.coeff 0 (lift (TruncSerQ7.lin N (S.z0 : ℚ_[7]))) = (S.z0 : ℚ_[7]) := by
            rw [hlift _ ⟨0, hN⟩]; simp [TruncSerQ7.lin]
          rw [hx0, hy0, hz0, hlift a ⟨m + 1, hk⟩, hlift b ⟨m + 1, hk⟩] at hlin
          have hdx : qfDx (S.x0 : ℚ_[7]) (S.y0 : ℚ_[7]) (S.z0 : ℚ_[7]) = ((S.dQImp S.x0 S.y0 S.z0 : ℤ_[7]) : ℚ_[7]) := by
            simp [DiskSpec.dQImp, hc, qfDx]; norm_cast
          rw [hdx] at hlin; simp only [show (0 : TruncSerQ7 N).coeff _ = 0 from rfl, sub_self] at hlin
          exact sub_eq_zero.mp ((mul_eq_zero.mp hlin.symm).resolve_left hdQ_ne)
  apply TruncSerQ7.ext; funext i; exact hall i.1 i.2

private lemma toTruncSerQ7_lin_eq {N : ℕ} (c : ℤ_[7]) (p0 : ℚ) (h : (p0 : ℚ_[7]) = (c : ℚ_[7])) :
    toTruncSerQ7Hom N (PowerSeries.C c + PowerSeries.X) = truncSerQToQ7 N (TruncSerQ.lin N p0) := by
  apply TruncSerQ7.ext; funext i; change ((PowerSeries.coeff i.1 (PowerSeries.C c + PowerSeries.X) : ℤ_[7]) : ℚ_[7]) = _
  rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  by_cases h0 : i.1 = 0
  · simp [h0, truncSerQToQ7, TruncSerQ.lin, h]
  · by_cases h1 : i.1 = 1 <;> simp [h0, h1, truncSerQToQ7, TruncSerQ.lin]

def wQ4_P0 : TruncSerQ 4 := ⟨![0, 0, 1, -1]⟩
def wQ5_P1 : TruncSerQ 5 := ⟨![0, 0, -1, 3, 2]⟩
def wQ5_P2 : TruncSerQ 5 := ⟨![0, -1, -2, -7, -33]⟩
def wQ2_P4 : TruncSerQ 2 := ⟨![1, 2]⟩
def wQ3_P5 : TruncSerQ 3 := ⟨![1, (-2 : ℚ) / 9, (25 : ℚ) / 729]⟩
def wQ2_P6 : TruncSerQ 2 := ⟨![(3 : ℚ) / 5, (7 : ℚ) / 5]⟩

lemma toTruncSerQ7_P0_4 :
    toTruncSerQ7Hom 4 (diskSpec .P0).xPS = truncSerQToQ7 4 1 ∧
    toTruncSerQ7Hom 4 (diskSpec .P0).yPS = truncSerQToQ7 4 (TruncSerQ.lin 4 0) ∧
    toTruncSerQ7Hom 4 (diskSpec .P0).zPS = truncSerQToQ7 4 wQ4_P0 :=
  ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW],
   toTruncSerQ7_lin_eq _ 0 (by simp [diskSpec]),
   toTruncSerQ7_implicitPS_eq_rat (by omega : 0 < 4) (diskSpec .P0) 0 wQ4_P0
     (by simp [wQ4_P0, diskSpec, DiskSpec.w0]) (by dsimp only [diskSpec]; decide +kernel) (by simp [diskSpec])⟩

lemma toTruncSerQ7_P1_5 :
    toTruncSerQ7Hom 5 (diskSpec .P1).xPS = truncSerQToQ7 5 wQ5_P1 ∧
    toTruncSerQ7Hom 5 (diskSpec .P1).yPS = truncSerQToQ7 5 1 ∧
    toTruncSerQ7Hom 5 (diskSpec .P1).zPS = truncSerQToQ7 5 (TruncSerQ.lin 5 0) :=
  ⟨toTruncSerQ7_implicitPS_eq_rat (by omega : 0 < 5) (diskSpec .P1) 0 wQ5_P1
     (by simp [wQ5_P1, diskSpec, DiskSpec.w0]) (by dsimp only [diskSpec]; decide +kernel) (by simp [diskSpec]),
   by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW],
   toTruncSerQ7_lin_eq _ 0 (by simp [diskSpec])⟩

lemma toTruncSerQ7_P2_5 :
    toTruncSerQ7Hom 5 (diskSpec .P2).xPS = truncSerQToQ7 5 1 ∧
    toTruncSerQ7Hom 5 (diskSpec .P2).yPS = truncSerQToQ7 5 (TruncSerQ.lin 5 1) ∧
    toTruncSerQ7Hom 5 (diskSpec .P2).zPS = truncSerQToQ7 5 wQ5_P2 :=
  ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW],
   toTruncSerQ7_lin_eq _ 1 (by simp [diskSpec]),
   toTruncSerQ7_implicitPS_eq_rat (by omega : 0 < 5) (diskSpec .P2) 1 wQ5_P2
     (by simp [wQ5_P2, diskSpec, DiskSpec.w0]) (by dsimp only [diskSpec]; decide +kernel) (by simp [diskSpec])⟩

lemma toTruncSerQ7_P4_2 :
    toTruncSerQ7Hom 2 (diskSpec .P4).xPS = truncSerQToQ7 2 1 ∧
    toTruncSerQ7Hom 2 (diskSpec .P4).yPS = truncSerQToQ7 2 (TruncSerQ.lin 2 1) ∧
    toTruncSerQ7Hom 2 (diskSpec .P4).zPS = truncSerQToQ7 2 wQ2_P4 :=
  ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW],
   toTruncSerQ7_lin_eq _ 1 (by simp [diskSpec]),
   toTruncSerQ7_implicitPS_eq_rat (by omega : 0 < 2) (diskSpec .P4) 1 wQ2_P4
     (by simp [wQ2_P4, diskSpec, DiskSpec.w0]) (by dsimp only [diskSpec]; decide +kernel) (by simp [diskSpec])⟩

lemma toTruncSerQ7_P5_3 :
    toTruncSerQ7Hom 3 (diskSpec .P5).xPS = truncSerQToQ7 3 1 ∧
    toTruncSerQ7Hom 3 (diskSpec .P5).yPS = truncSerQToQ7 3 (TruncSerQ.lin 3 (-1)) ∧
    toTruncSerQ7Hom 3 (diskSpec .P5).zPS = truncSerQToQ7 3 wQ3_P5 :=
  ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW],
   toTruncSerQ7_lin_eq _ (-1) (by simp [diskSpec]),
   toTruncSerQ7_implicitPS_eq_rat (by omega : 0 < 3) (diskSpec .P5) (-1) wQ3_P5
     (by simp [wQ3_P5, diskSpec, DiskSpec.w0]) (by dsimp only [diskSpec]; decide +kernel) (by simp [diskSpec])⟩

lemma toTruncSerQ7_P6_2 :
    toTruncSerQ7Hom 2 (diskSpec .P6).xPS = truncSerQToQ7 2 1 ∧
    toTruncSerQ7Hom 2 (diskSpec .P6).yPS = truncSerQToQ7 2 wQ2_P6 ∧
    toTruncSerQ7Hom 2 (diskSpec .P6).zPS = truncSerQToQ7 2 (TruncSerQ.lin 2 ((2 : ℚ) / 5)) :=
  ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW],
   toTruncSerQ7_implicitPS_eq_rat (by omega : 0 < 2) (diskSpec .P6) ((2 : ℚ) / 5) wQ2_P6
     (by simpa [wQ2_P6, DiskSpec.w0, diskSpec] using rat_coords_P6.2.1.symm)
     (by dsimp only [diskSpec]; decide +kernel) (by simpa [diskSpec] using rat_coords_P6.2.2.symm),
   toTruncSerQ7_lin_eq _ ((2 : ℚ) / 5) (by simpa [diskSpec] using rat_coords_P6.2.2.symm)⟩

/-- Exact `ModSerN 10` coordinates for `P0` (needed for `T3 P0`: `r = 4`, `ord_P0 = 4`, mod `49`). -/
def w10_P0 : ModSerN 10 := ⟨![0, 0, 1, 16806, 3, 16799, 23, 16735, 228, 16056]⟩

lemma toModSerN10_coords_P0 :
    toModSerN 10 (diskSpec .P0).xPS = (1 : ModSerN 10) ∧
    toModSerN 10 (diskSpec .P0).yPS = ModSerN.lin 10 0 ∧
    toModSerN 10 (diskSpec .P0).zPS = w10_P0 := by
  refine ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW], ?_, ?_⟩
  · change toModSerN 10 (PowerSeries.C 0 + PowerSeries.X) = _
    rw [toModSerN_C_add_X, map_zero]
  · refine toModSerN_implicitPS_eq (by omega : 0 < 10) (diskSpec .P0) w10_P0
      (by simp [w10_P0, diskSpec, DiskSpec.w0]) ?_
    change qfPoly 1 (ModSerN.lin 10 (PadicInt.toZModPow 5 0)) w10_P0 = 0
    rw [map_zero]; apply ModSerN.ext; funext i; fin_cases i <;> decide +kernel

/-- Universal exact-`TruncSerQ N` fixed-point vanishing lemma (works for `P1 k=4`, `P4 k=2`, `P5 k=3`, etc.)! -/
lemma pt_le_divHom_truncN {N : ℕ} (B : Disk11) (k : ℕ) (hk : k ≤ N) (xQ yQ zQ : TruncSerQ N)
    (hB : toTruncSerQ7Hom N (diskSpec B).xPS = truncSerQToQ7 N xQ ∧
          toTruncSerQ7Hom N (diskSpec B).yPS = truncSerQToQ7 N yQ ∧
          toTruncSerQ7Hom N (diskSpec B).zPS = truncSerQToQ7 N zQ)
    (f : Stage2.V 3 ℤ)
    (hfQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) ≠ 0)
    (hvan : ∀ j : Fin N, j.1 < k →
      (Stage2.evalV 3 (Stage2.mapV 3 (Int.castRingHom (TruncSerQ N)) f) xQ yQ zQ).coeff j = 0) :
    (k : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt B 0)) 1 ≤
      Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) hfQ := by
  refine pt_smul_le_divHom_of_ps_van 3 k B 0 _ hfQ fun j hj => ?_
  rw [shiftPS_zero]
  apply PadicInt.coe_eq_zero.mp
  change (toTruncSerQ7Hom N (evalV_PS 3 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) B)).coeff ⟨j, by omega⟩ = 0
  have heq : toTruncSerQ7Hom N (evalV_PS 3 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) B) =
      truncSerQToQ7 N (Stage2.evalV 3 (Stage2.mapV 3 (Int.castRingHom (TruncSerQ N)) f) xQ yQ zQ) := by
    rw [evalV_PS, Stage2.mapV_evalV, Stage2.mapV_evalV, hB.1, hB.2.1, hB.2.2]
    congr 1; funext e; simp only [Stage2.mapV, eq_intCast]
    change toTruncSerQ7Hom N ((PowerSeries.C (R := ℤ_[7])) ((f e : ℤ) : ℤ_[7])) = _
    rw [map_intCast (PowerSeries.C (R := ℤ_[7])) (f e), map_intCast, map_intCast]
  rw [heq]; change ((_ : ℚ) : ℚ_[7]) = 0; rw [hvan ⟨j, by omega⟩ hj, Rat.cast_zero]

lemma pt_le_divHom_P1_k4 (f : Stage2.V 3 ℤ)
    (hfQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) ≠ 0)
    (hvan : ∀ j : Fin 5, j.1 < 4 →
      (Stage2.evalV 3 (Stage2.mapV 3 (Int.castRingHom (TruncSerQ 5)) f) wQ5_P1 1 (TruncSerQ.lin 5 0)).coeff j = 0) :
    (4 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 ≤
      Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) hfQ :=
  pt_le_divHom_truncN .P1 4 (by omega) wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 f hfQ hvan

lemma pt_le_divHom_P4_k2 (f : Stage2.V 3 ℤ)
    (hfQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) ≠ 0)
    (hvan : Stage2.evalV 3 (Stage2.mapV 3 (Int.castRingHom (TruncSerQ 2)) f) 1 (TruncSerQ.lin 2 1) wQ2_P4 = 0) :
    (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 ≤
      Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) hfQ :=
  pt_le_divHom_truncN .P4 2 (by omega) 1 (TruncSerQ.lin 2 1) wQ2_P4 toTruncSerQ7_P4_2 f hfQ
    fun j _ => by rw [hvan]; rfl

lemma pt_le_divHom_P5_k3 (f : Stage2.V 3 ℤ)
    (hfQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) ≠ 0)
    (hvan : Stage2.evalV 3 (Stage2.mapV 3 (Int.castRingHom (TruncSerQ 3)) f) 1 (TruncSerQ.lin 3 (-1)) wQ3_P5 = 0) :
    (3 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 ≤
      Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) hfQ :=
  pt_le_divHom_truncN .P5 3 (by omega) 1 (TruncSerQ.lin 3 (-1)) wQ3_P5 toTruncSerQ7_P5_3 f hfQ
    fun j _ => by rw [hvan]; rfl

/-! ## Section 4: General `r ≥ 0` `ModSerN` / `TruncSerQ` Chow & Moving-Cubic Certifiers -/

lemma toModSerN_C_int (N : ℕ) (n : ℤ) : toModSerN N (PowerSeries.C (n : ℤ_[7])) = (n : ModSerN N) := by
  rw [map_intCast (PowerSeries.C (R := ℤ_[7])) n, map_intCast]

lemma toModSerN_invUnitPS_of_mul {N : ℕ} (_hN : 0 < N) (u : PowerSeries ℤ_[7])
    (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0)
    (invN : ModSerN N) (hmul : toModSerN N u * invN = 1) :
    toModSerN N (invUnitPS u hu) = invN := by
  have h1 : toModSerN N (invUnitPS u hu) * toModSerN N u = 1 := by rw [← map_mul, invUnitPS_mul, map_one]
  exact ModSerN.eq_of_mul_eq_one h1 (by rw [mul_comm]; exact hmul)

lemma toModSerN_t2PwQv {N : ℕ} (hN : 0 < N) (Q : Disk11) (lam : ℤ)
    (xN yN zN invDN : ModSerN N)
    (hcoords : toModSerN N (diskSpec Q).xPS = xN ∧ toModSerN N (diskSpec Q).yPS = yN ∧ toModSerN N (diskSpec Q).zPS = zN)
    (hinvD : t2DenW xN yN zN * invDN = 1)
    (pwN qvN : Fin 3 → ModSerN N)
    (hpw : ∀ i : Fin 3,
      let L : ModSerN N := (lam : ModSerN N)
      (![-(t2E3yw xN yN zN + L * qcT2M12w xN yN zN + L ^ 2 * qcT2M21w xN yN zN + L ^ 3 * t2E3w xN yN zN) * invDN,
         (t2E2yw xN yN zN + L * qcT2M11w xN yN zN + L ^ 2 * t2E2w xN yN zN) * invDN,
         -(t2E1yw xN yN zN + L * t2E1w xN yN zN) * invDN] : Fin 3 → ModSerN N) i = pwN i)
    (hqv : ∀ i : Fin 3,
      let L : ModSerN N := (lam : ModSerN N)
      (![(qcT2M12w xN yN zN + 2 * L * qcT2M21w xN yN zN + 3 * L ^ 2 * t2E3w xN yN zN) * invDN,
         -(qcT2M11w xN yN zN + 2 * L * t2E2w xN yN zN) * invDN,
         t2E1w xN yN zN * invDN] : Fin 3 → ModSerN N) i = qvN i) :
    (∀ i : Fin 3, toModSerN N (t2PwPS Q lam i) = pwN i) ∧
    (∀ i : Fin 3, toModSerN N (t2QvPS Q lam i) = qvN i) := by
  rcases hcoords with ⟨hx, hy, hz⟩
  have hden : toModSerN N (t2DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = t2DenW xN yN zN := by
    simp only [t2DenW, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  have hi := toModSerN_invUnitPS_of_mul hN _ (t2DenW_toZMod_ne_zero Q) invDN (by rw [hden]; exact hinvD)
  have hL := toModSerN_C_int N lam
  have he1y : toModSerN N (t2E1yw (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = t2E1yw xN yN zN := by
    simp only [t2E1yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have he1z : toModSerN N (t2E1w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = t2E1w xN yN zN := by
    simp only [t2E1w, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  have he2y : toModSerN N (t2E2yw (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = t2E2yw xN yN zN := by
    simp only [t2E2yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have he2z : toModSerN N (t2E2w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = t2E2w xN yN zN := by
    simp only [t2E2w, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  have hm11 : toModSerN N (qcT2M11w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = qcT2M11w xN yN zN := by
    simp only [qcT2M11w, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  have he3y : toModSerN N (t2E3yw (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = t2E3yw xN yN zN := by
    simp only [t2E3yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have hm12 : toModSerN N (qcT2M12w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = qcT2M12w xN yN zN := by
    simp only [qcT2M12w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have hm21 : toModSerN N (qcT2M21w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = qcT2M21w xN yN zN := by
    simp only [qcT2M21w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have he3z : toModSerN N (t2E3w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = t2E3w xN yN zN := by
    simp only [t2E3w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [← hpw i]; fin_cases i
    · change toModSerN N (-(t2E3yw _ _ _ + _ + _ + _) * _) = _
      simp only [map_mul, map_neg, map_add, map_pow, he3y, hm12, hm21, he3z, hL, hi]; rfl
    · change toModSerN N ((t2E2yw _ _ _ + _ + _) * _) = _
      simp only [map_mul, map_add, map_pow, he2y, hm11, he2z, hL, hi]; rfl
    · change toModSerN N (-(t2E1yw _ _ _ + _) * _) = _
      simp only [map_mul, map_neg, map_add, he1y, he1z, hL, hi]; rfl
  · rw [← hqv i]; fin_cases i
    · change toModSerN N ((qcT2M12w _ _ _ + _ + _) * _) = _
      simp only [map_mul, map_add, map_pow, map_ofNat, hm12, hm21, he3z, hL, hi]; rfl
    · change toModSerN N (-(qcT2M11w _ _ _ + _) * _) = _
      simp only [map_mul, map_neg, map_add, map_ofNat, hm11, he2z, hL, hi]; rfl
    · change toModSerN N (t2E1w _ _ _ * _) = _
      simp only [map_mul, he1z, hi]; rfl

lemma toModSerN_t3PwQv {N : ℕ} (hN : 0 < N) (Q : Disk11) (lam : ℤ)
    (xN yN zN invDN : ModSerN N) (gN : Fin 15 → ModSerN N)
    (hcoords : toModSerN N (diskSpec Q).xPS = xN ∧ toModSerN N (diskSpec Q).yPS = yN ∧ toModSerN N (diskSpec Q).zPS = zN)
    (hinvD : qcEvalDeg5 (qcT3CwVec 0) xN yN zN * invDN = 1)
    (hgN : ∀ k : Fin 15, qcEvalDeg5 (qcT3CwVec k) xN yN zN * invDN = gN k)
    (pwN qvN : Fin 4 → ModSerN N)
    (hpw : ∀ i : Fin 4,
      let L : ModSerN N := (lam : ModSerN N)
      (![gN 14 + L * gN 13 + L ^ 2 * gN 11 + L ^ 3 * gN 8 + L ^ 4 * gN 4,
         -(gN 12 + L * gN 10 + L ^ 2 * gN 7 + L ^ 3 * gN 3),
         gN 9 + L * gN 6 + L ^ 2 * gN 2,
         -(gN 5 + L * gN 1)] : Fin 4 → ModSerN N) i = pwN i)
    (hqv : ∀ i : Fin 4,
      let L : ModSerN N := (lam : ModSerN N)
      (![-(gN 13 + 2 * L * gN 11 + 3 * L ^ 2 * gN 8 + 4 * L ^ 3 * gN 4),
         gN 10 + 2 * L * gN 7 + 3 * L ^ 2 * gN 3,
         -(gN 6 + 2 * L * gN 2),
         gN 1] : Fin 4 → ModSerN N) i = qvN i) :
    (∀ i : Fin 4, toModSerN N (t3PwPS Q lam i) = pwN i) ∧
    (∀ i : Fin 4, toModSerN N (t3QvPS Q lam i) = qvN i) := by
  rcases hcoords with ⟨hx, hy, hz⟩
  have hev5 : ∀ cs : Fin 18 → ℤ, toModSerN N (qcEvalDeg5 cs (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) =
      qcEvalDeg5 cs xN yN zN := fun cs => by
    rw [map_qcEvalDeg5_fn (toModSerN N) (map_zero _) (map_add _) (map_mul _) (map_one _) (map_intCast _), hx, hy, hz]
  have hi := toModSerN_invUnitPS_of_mul hN _ (t3DenW_toZMod_ne_zero Q) invDN
    (by unfold qcT3DenW; rw [hev5]; exact hinvD)
  have hL := toModSerN_C_int N lam
  have hg : ∀ k : Fin 15, toModSerN N (qcEvalDeg5 (qcT3CwVec k) (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS *
      invUnitPS (qcT3DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) (t3DenW_toZMod_ne_zero Q)) =
      gN k := fun k => by rw [map_mul, hev5, hi, hgN k]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [← hpw i]; fin_cases i
    · change toModSerN N (_ + _ + _ + _ + _) = _; simp only [map_add, map_mul, map_pow, hL, hg]; rfl
    · change toModSerN N (-(_ + _ + _ + _)) = _; simp only [map_neg, map_add, map_mul, map_pow, hL, hg]; rfl
    · change toModSerN N (_ + _ + _) = _; simp only [map_add, map_mul, map_pow, hL, hg]; rfl
    · change toModSerN N (-(_ + _)) = _; simp only [map_neg, map_add, map_mul, hL, hg]; rfl
  · rw [← hqv i]; fin_cases i
    · change toModSerN N (-(_ + _ + _ + _)) = _; simp only [map_neg, map_add, map_mul, map_pow, map_ofNat, hL, hg]; rfl
    · change toModSerN N (_ + _ + _) = _; simp only [map_add, map_mul, map_pow, map_ofNat, hL, hg]; rfl
    · change toModSerN N (-(_ + _)) = _; simp only [map_neg, map_add, map_mul, map_ofNat, hL, hg]; rfl
    · exact hg 1

private lemma toTruncSerQ7_invUnitPS_of_mul {r : ℕ} (u : PowerSeries ℤ_[7])
    (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0)
    (uQ invQ : TruncSerQ r) (huQ : toTruncSerQ7Hom r u = truncSerQToQ7 r uQ) (hmul : uQ * invQ = 1) :
    toTruncSerQ7Hom r (invUnitPS u hu) = truncSerQToQ7 r invQ := by
  have h1 : toTruncSerQ7Hom r (invUnitPS u hu) * toTruncSerQ7Hom r u = 1 := by rw [← map_mul, invUnitPS_mul, map_one]
  have h2 : toTruncSerQ7Hom r u * truncSerQToQ7 r invQ = 1 := by rw [huQ, ← map_mul, hmul, map_one]
  calc toTruncSerQ7Hom r (invUnitPS u hu) = toTruncSerQ7Hom r (invUnitPS u hu) * 1 := (mul_one _).symm
    _ = toTruncSerQ7Hom r (invUnitPS u hu) * (toTruncSerQ7Hom r u * truncSerQToQ7 r invQ) := by rw [h2]
    _ = (toTruncSerQ7Hom r (invUnitPS u hu) * toTruncSerQ7Hom r u) * truncSerQToQ7 r invQ := by ring
    _ = truncSerQToQ7 r invQ := by rw [h1, one_mul]

lemma toTruncSerQ7_t2PwQv {r : ℕ} (Q : Disk11) (lam : ℤ)
    (xQ yQ zQ invDQ : TruncSerQ r)
    (hcoords : toTruncSerQ7Hom r (diskSpec Q).xPS = truncSerQToQ7 r xQ ∧
               toTruncSerQ7Hom r (diskSpec Q).yPS = truncSerQToQ7 r yQ ∧
               toTruncSerQ7Hom r (diskSpec Q).zPS = truncSerQToQ7 r zQ)
    (hinvD : t2DenW xQ yQ zQ * invDQ = 1)
    (pwQ qvQ : Fin 3 → TruncSerQ r)
    (hpw : ∀ i : Fin 3,
      let L : TruncSerQ r := (lam : TruncSerQ r)
      (![-(t2E3yw xQ yQ zQ + L * qcT2M12w xQ yQ zQ + L ^ 2 * qcT2M21w xQ yQ zQ + L ^ 3 * t2E3w xQ yQ zQ) * invDQ,
         (t2E2yw xQ yQ zQ + L * qcT2M11w xQ yQ zQ + L ^ 2 * t2E2w xQ yQ zQ) * invDQ,
         -(t2E1yw xQ yQ zQ + L * t2E1w xQ yQ zQ) * invDQ] : Fin 3 → TruncSerQ r) i = pwQ i)
    (hqv : ∀ i : Fin 3,
      let L : TruncSerQ r := (lam : TruncSerQ r)
      (![(qcT2M12w xQ yQ zQ + 2 * L * qcT2M21w xQ yQ zQ + 3 * L ^ 2 * t2E3w xQ yQ zQ) * invDQ,
         -(qcT2M11w xQ yQ zQ + 2 * L * t2E2w xQ yQ zQ) * invDQ,
         t2E1w xQ yQ zQ * invDQ] : Fin 3 → TruncSerQ r) i = qvQ i) :
    (∀ i : Fin 3, toTruncSerQ7Hom r (t2PwPS Q lam i) = truncSerQToQ7 r (pwQ i)) ∧
    (∀ i : Fin 3, toTruncSerQ7Hom r (t2QvPS Q lam i) = truncSerQToQ7 r (qvQ i)) := by
  rcases hcoords with ⟨hx, hy, hz⟩
  have hden : toTruncSerQ7Hom r (t2DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) =
      truncSerQToQ7 r (t2DenW xQ yQ zQ) := by
    simp only [t2DenW, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  have hi := toTruncSerQ7_invUnitPS_of_mul _ (t2DenW_toZMod_ne_zero Q) _ invDQ hden hinvD
  have hL : toTruncSerQ7Hom r (PowerSeries.C (lam : ℤ_[7])) = truncSerQToQ7 r (lam : TruncSerQ r) := by
    rw [map_intCast (PowerSeries.C (R := ℤ_[7])) lam, map_intCast, map_intCast]
  have he1y : toTruncSerQ7Hom r (t2E1yw (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (t2E1yw xQ yQ zQ) := by
    simp only [t2E1yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have he1z : toTruncSerQ7Hom r (t2E1w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (t2E1w xQ yQ zQ) := by
    simp only [t2E1w, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  have he2y : toTruncSerQ7Hom r (t2E2yw (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (t2E2yw xQ yQ zQ) := by
    simp only [t2E2yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have he2z : toTruncSerQ7Hom r (t2E2w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (t2E2w xQ yQ zQ) := by
    simp only [t2E2w, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  have hm11 : toTruncSerQ7Hom r (qcT2M11w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (qcT2M11w xQ yQ zQ) := by
    simp only [qcT2M11w, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  have he3y : toTruncSerQ7Hom r (t2E3yw (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (t2E3yw xQ yQ zQ) := by
    simp only [t2E3yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have hm12 : toTruncSerQ7Hom r (qcT2M12w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (qcT2M12w xQ yQ zQ) := by
    simp only [qcT2M12w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have hm21 : toTruncSerQ7Hom r (qcT2M21w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (qcT2M21w xQ yQ zQ) := by
    simp only [qcT2M21w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have he3z : toTruncSerQ7Hom r (t2E3w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (t2E3w xQ yQ zQ) := by
    simp only [t2E3w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [← hpw i]; fin_cases i
    · change toTruncSerQ7Hom r (-(t2E3yw _ _ _ + _ + _ + _) * _) =
        truncSerQToQ7 r (-(t2E3yw xQ yQ zQ + (lam : TruncSerQ r) * qcT2M12w xQ yQ zQ +
          (lam : TruncSerQ r) ^ 2 * qcT2M21w xQ yQ zQ + (lam : TruncSerQ r) ^ 3 * t2E3w xQ yQ zQ) * invDQ)
      simp only [map_mul, map_neg, map_add, map_pow, he3y, hm12, hm21, he3z, hL, hi]
    · change toTruncSerQ7Hom r ((t2E2yw _ _ _ + _ + _) * _) =
        truncSerQToQ7 r ((t2E2yw xQ yQ zQ + (lam : TruncSerQ r) * qcT2M11w xQ yQ zQ +
          (lam : TruncSerQ r) ^ 2 * t2E2w xQ yQ zQ) * invDQ)
      simp only [map_mul, map_add, map_pow, he2y, hm11, he2z, hL, hi]
    · change toTruncSerQ7Hom r (-(t2E1yw _ _ _ + _) * _) =
        truncSerQToQ7 r (-(t2E1yw xQ yQ zQ + (lam : TruncSerQ r) * t2E1w xQ yQ zQ) * invDQ)
      simp only [map_mul, map_neg, map_add, he1y, he1z, hL, hi]
  · rw [← hqv i]; fin_cases i
    · change toTruncSerQ7Hom r ((qcT2M12w _ _ _ + _ + _) * _) =
        truncSerQToQ7 r ((qcT2M12w xQ yQ zQ + 2 * (lam : TruncSerQ r) * qcT2M21w xQ yQ zQ +
          3 * (lam : TruncSerQ r) ^ 2 * t2E3w xQ yQ zQ) * invDQ)
      simp only [map_mul, map_add, map_pow, map_ofNat, hm12, hm21, he3z, hL, hi]
    · change toTruncSerQ7Hom r (-(qcT2M11w _ _ _ + _) * _) =
        truncSerQToQ7 r (-(qcT2M11w xQ yQ zQ + 2 * (lam : TruncSerQ r) * t2E2w xQ yQ zQ) * invDQ)
      simp only [map_mul, map_neg, map_add, map_ofNat, hm11, he2z, hL, hi]
    · change toTruncSerQ7Hom r (t2E1w _ _ _ * _) = truncSerQToQ7 r (t2E1w xQ yQ zQ * invDQ)
      simp only [map_mul, he1z, hi]

lemma toTruncSerQ7_t3PwQv {r : ℕ} (Q : Disk11) (lam : ℤ)
    (xQ yQ zQ invDQ : TruncSerQ r) (gQ : Fin 15 → TruncSerQ r)
    (hcoords : toTruncSerQ7Hom r (diskSpec Q).xPS = truncSerQToQ7 r xQ ∧
               toTruncSerQ7Hom r (diskSpec Q).yPS = truncSerQToQ7 r yQ ∧
               toTruncSerQ7Hom r (diskSpec Q).zPS = truncSerQToQ7 r zQ)
    (hinvD : qcEvalDeg5 (qcT3CwVec 0) xQ yQ zQ * invDQ = 1)
    (hgQ : ∀ k : Fin 15, qcEvalDeg5 (qcT3CwVec k) xQ yQ zQ * invDQ = gQ k)
    (pwQ qvQ : Fin 4 → TruncSerQ r)
    (hpw : ∀ i : Fin 4,
      let L : TruncSerQ r := (lam : TruncSerQ r)
      (![gQ 14 + L * gQ 13 + L ^ 2 * gQ 11 + L ^ 3 * gQ 8 + L ^ 4 * gQ 4,
         -(gQ 12 + L * gQ 10 + L ^ 2 * gQ 7 + L ^ 3 * gQ 3),
         gQ 9 + L * gQ 6 + L ^ 2 * gQ 2,
         -(gQ 5 + L * gQ 1)] : Fin 4 → TruncSerQ r) i = pwQ i)
    (hqv : ∀ i : Fin 4,
      let L : TruncSerQ r := (lam : TruncSerQ r)
      (![-(gQ 13 + 2 * L * gQ 11 + 3 * L ^ 2 * gQ 8 + 4 * L ^ 3 * gQ 4),
         gQ 10 + 2 * L * gQ 7 + 3 * L ^ 2 * gQ 3,
         -(gQ 6 + 2 * L * gQ 2),
         gQ 1] : Fin 4 → TruncSerQ r) i = qvQ i) :
    (∀ i : Fin 4, toTruncSerQ7Hom r (t3PwPS Q lam i) = truncSerQToQ7 r (pwQ i)) ∧
    (∀ i : Fin 4, toTruncSerQ7Hom r (t3QvPS Q lam i) = truncSerQToQ7 r (qvQ i)) := by
  rcases hcoords with ⟨hx, hy, hz⟩
  have hev5 : ∀ cs : Fin 18 → ℤ, toTruncSerQ7Hom r (qcEvalDeg5 cs (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) =
      truncSerQToQ7 r (qcEvalDeg5 cs xQ yQ zQ) := fun cs => by
    rw [map_qcEvalDeg5_fn (toTruncSerQ7Hom r) (map_zero _) (map_add _) (map_mul _) (map_one _) (map_intCast _),
      map_qcEvalDeg5_fn (truncSerQToQ7 r) (map_zero _) (map_add _) (map_mul _) (map_one _) (map_intCast _), hx, hy, hz]
  have hi := toTruncSerQ7_invUnitPS_of_mul _ (t3DenW_toZMod_ne_zero Q) _ invDQ
    (by unfold qcT3DenW; exact hev5 _) hinvD
  have hL : toTruncSerQ7Hom r (PowerSeries.C (lam : ℤ_[7])) = truncSerQToQ7 r (lam : TruncSerQ r) := by
    rw [map_intCast (PowerSeries.C (R := ℤ_[7])) lam, map_intCast, map_intCast]
  have hg : ∀ k : Fin 15, toTruncSerQ7Hom r (qcEvalDeg5 (qcT3CwVec k) (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS *
      invUnitPS (qcT3DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) (t3DenW_toZMod_ne_zero Q)) =
      truncSerQToQ7 r (gQ k) := fun k => by rw [map_mul, hev5, hi, ← map_mul, hgQ k]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [← hpw i]; fin_cases i
    · change toTruncSerQ7Hom r (_ + _ + _ + _ + _) =
        truncSerQToQ7 r (gQ 14 + (lam : TruncSerQ r) * gQ 13 + (lam : TruncSerQ r) ^ 2 * gQ 11 +
          (lam : TruncSerQ r) ^ 3 * gQ 8 + (lam : TruncSerQ r) ^ 4 * gQ 4)
      simp only [map_add, map_mul, map_pow, hL, hg]
    · change toTruncSerQ7Hom r (-(_ + _ + _ + _)) =
        truncSerQToQ7 r (-(gQ 12 + (lam : TruncSerQ r) * gQ 10 + (lam : TruncSerQ r) ^ 2 * gQ 7 +
          (lam : TruncSerQ r) ^ 3 * gQ 3))
      simp only [map_neg, map_add, map_mul, map_pow, hL, hg]
    · change toTruncSerQ7Hom r (_ + _ + _) =
        truncSerQToQ7 r (gQ 9 + (lam : TruncSerQ r) * gQ 6 + (lam : TruncSerQ r) ^ 2 * gQ 2)
      simp only [map_add, map_mul, map_pow, hL, hg]
    · change toTruncSerQ7Hom r (-(_ + _)) =
        truncSerQToQ7 r (-(gQ 5 + (lam : TruncSerQ r) * gQ 1))
      simp only [map_neg, map_add, map_mul, hL, hg]
  · rw [← hqv i]; fin_cases i
    · change toTruncSerQ7Hom r (-(_ + _ + _ + _)) =
        truncSerQToQ7 r (-(gQ 13 + 2 * (lam : TruncSerQ r) * gQ 11 + 3 * (lam : TruncSerQ r) ^ 2 * gQ 8 +
          4 * (lam : TruncSerQ r) ^ 3 * gQ 4))
      simp only [map_neg, map_add, map_mul, map_pow, map_ofNat, hL, hg]
    · change toTruncSerQ7Hom r (_ + _ + _) =
        truncSerQToQ7 r (gQ 10 + 2 * (lam : TruncSerQ r) * gQ 7 + 3 * (lam : TruncSerQ r) ^ 2 * gQ 3)
      simp only [map_add, map_mul, map_pow, map_ofNat, hL, hg]
    · change toTruncSerQ7Hom r (-(_ + _)) =
        truncSerQToQ7 r (-(gQ 6 + 2 * (lam : TruncSerQ r) * gQ 2))
      simp only [map_neg, map_add, map_mul, map_ofNat, hL, hg]
    · exact hg 1

/-- Universal `r > 0` `chowVA` certifier via `TruncSerQ r` (exact vanishing `< r`) and `ModSerN (M + r)`! -/
theorem certify_chowVA_pos {d r M : ℕ} (hM : 0 < M) (Pw Qv : Fin d → PowerSeries ℤ_[7])
    (pwQ qvQ : Fin d → TruncSerQ r)
    (hPwQ : ∀ i, toTruncSerQ7Hom r (Pw i) = truncSerQToQ7 r (pwQ i))
    (hQvQ : ∀ i, toTruncSerQ7Hom r (Qv i) = truncSerQToQ7 r (qvQ i))
    (hD_vanQ : (quotMulMat pwQ (quotDeriv pwQ)).det = 0)
    (hR_vanQ : ∀ i, quotAdj pwQ (quotDeriv pwQ) qvQ i = 0)
    (pwN qvN : Fin d → ModSerN (M + r))
    (hPwN : ∀ i, toModSerN (M + r) (Pw i) = pwN i)
    (hQvN : ∀ i, toModSerN (M + r) (Qv i) = qvN i)
    (invU : ModSerN M) (vaM : Fin d → ModSerN M)
    (hinvU : ModSerN.divXPow r (quotMulMat pwN (quotDeriv pwN)).det * invU = 1)
    (hvaM : ∀ i, invU * ModSerN.divXPow r (quotAdj pwN (quotDeriv pwN) qvN i) = vaM i) :
    ∃ (hD_lt : ∀ k < r, PowerSeries.coeff k (quotMulMat Pw (quotDeriv Pw)).det = 0)
      (hD_unit : PadicInt.toZMod (PowerSeries.coeff r (quotMulMat Pw (quotDeriv Pw)).det) ≠ 0)
      (hR_lt : ∀ i, ∀ k < r, PowerSeries.coeff k (quotAdj Pw (quotDeriv Pw) Qv i) = 0),
      let vA := chowVA r Pw Qv hD_lt hD_unit hR_lt
      (∀ i, toModSerN M (vA i) = vaM i) ∧
      (∀ m : ℤ_[7], m ≠ 0 →
        let ev := evalPS (7 * m) (dvd_mul_right 7 m)
        (quotMulMat (ev ∘ Pw) (quotDeriv (ev ∘ Pw))).det ≠ 0 ∧
        quotMul (ev ∘ Pw) (quotDeriv (ev ∘ Pw)) (ev ∘ vA) = ev ∘ Qv) := by
  have hder_map : ∀ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (p : Fin d → R),
      φ ∘ quotDeriv p = quotDeriv (φ ∘ p) := fun φ p => by
    funext i; simp only [Function.comp, quotDeriv]; split_ifs <;> simp
  have hdet_map : ∀ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (p : Fin d → R),
      φ (quotMulMat p (quotDeriv p)).det = (quotMulMat (φ ∘ p) (quotDeriv (φ ∘ p))).det := fun φ p => by
    rw [RingHom.map_det φ (quotMulMat p (quotDeriv p))]
    have hm := map_quotMulMat φ p (quotDeriv p)
    have hd : (⇑φ ∘ quotDeriv p) = quotDeriv (⇑φ ∘ p) := hder_map φ p
    rw [hd] at hm; exact congrArg Matrix.det hm
  have hadj_map : ∀ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (p q : Fin d → R) (i : Fin d),
      φ (quotAdj p (quotDeriv p) q i) = quotAdj (φ ∘ p) (quotDeriv (φ ∘ p)) (φ ∘ q) i := fun φ p q i => by
    unfold quotAdj
    have hm := map_quotMulMat φ p (quotDeriv p)
    have hd : (⇑φ ∘ quotDeriv p) = quotDeriv (⇑φ ∘ p) := hder_map φ p
    rw [hd] at hm
    change φ ((quotMulMat p (quotDeriv p)).adjugate.mulVec q i) = _
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := congrFun (congrFun (RingHom.map_adjugate φ (quotMulMat p (quotDeriv p))) i) j
    have ha' : φ ((quotMulMat p (quotDeriv p)).adjugate i j) = (quotMulMat (φ ∘ p) (quotDeriv (φ ∘ p))).adjugate i j := by
      simpa [RingHom.mapMatrix_apply, Matrix.map_apply, hm] using ha
    rw [ha']; rfl
  have hD_lt : ∀ k < r, PowerSeries.coeff k (quotMulMat Pw (quotDeriv Pw)).det = 0 := fun k hk => by
    apply PadicInt.coe_eq_zero.mp
    change (toTruncSerQ7Hom r (quotMulMat Pw (quotDeriv Pw)).det).coeff ⟨k, hk⟩ = 0
    rw [hdet_map (toTruncSerQ7Hom r) Pw,
      show toTruncSerQ7Hom r ∘ Pw = truncSerQToQ7 r ∘ pwQ from funext hPwQ,
      ← hdet_map (truncSerQToQ7 r) pwQ, hD_vanQ, map_zero]; rfl
  have hR_lt : ∀ i, ∀ k < r, PowerSeries.coeff k (quotAdj Pw (quotDeriv Pw) Qv i) = 0 := fun i k hk => by
    apply PadicInt.coe_eq_zero.mp
    change (toTruncSerQ7Hom r (quotAdj Pw (quotDeriv Pw) Qv i)).coeff ⟨k, hk⟩ = 0
    rw [hadj_map (toTruncSerQ7Hom r) Pw Qv i,
      show toTruncSerQ7Hom r ∘ Pw = truncSerQToQ7 r ∘ pwQ from funext hPwQ,
      show toTruncSerQ7Hom r ∘ Qv = truncSerQToQ7 r ∘ qvQ from funext hQvQ,
      ← hadj_map (truncSerQToQ7 r) pwQ qvQ i, hR_vanQ i, map_zero]; rfl
  have hD_N : toModSerN (M + r) (quotMulMat Pw (quotDeriv Pw)).det = (quotMulMat pwN (quotDeriv pwN)).det := by
    rw [hdet_map (toModSerN (M + r)) Pw, show toModSerN (M + r) ∘ Pw = pwN from funext hPwN]
  have hR_N : ∀ i, toModSerN (M + r) (quotAdj Pw (quotDeriv Pw) Qv i) = quotAdj pwN (quotDeriv pwN) qvN i := fun i => by
    rw [hadj_map (toModSerN (M + r)) Pw Qv i, show toModSerN (M + r) ∘ Pw = pwN from funext hPwN,
      show toModSerN (M + r) ∘ Qv = qvN from funext hQvN]
  have hu_M : toModSerN M (divXPowPS r (quotMulMat Pw (quotDeriv Pw)).det hD_lt) =
      ModSerN.divXPow r (quotMulMat pwN (quotDeriv pwN)).det := by
    rw [toModSerN_divXPowPS, hD_N]
  have hD_u5 : mod5To7 ((ModSerN.divXPow r (quotMulMat pwN (quotDeriv pwN)).det).coeff ⟨0, hM⟩) ≠ 0 := fun h0 => by
    have h1 := congrArg (fun s : ModSerN M => mod5To7 (s.coeff ⟨0, hM⟩)) hinvU
    rw [ModSerN.mul_coeff, ModSerN.one_coeff] at h1
    change mod5To7 (∑ j : Fin 1, (ModSerN.divXPow r (quotMulMat pwN (quotDeriv pwN)).det).coeff ⟨j.1, by omega⟩ *
      invU.coeff ⟨0 - j.1, by omega⟩) = mod5To7 1 at h1
    rw [Fin.sum_univ_one] at h1
    simp only [Fin.val_zero, Nat.sub_zero, map_mul, map_one, h0, zero_mul] at h1
    exact (by decide : (0 : ZMod 7) ≠ 1) h1
  have hD_unit : PadicInt.toZMod (PowerSeries.coeff r (quotMulMat Pw (quotDeriv Pw)).det) ≠ 0 := by
    rw [← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff r (quotMulMat Pw (quotDeriv Pw)).det) =
        (ModSerN.divXPow r (quotMulMat pwN (quotDeriv pwN)).det).coeff ⟨0, hM⟩ := by
      rw [← hu_M]; change _ = PadicInt.toZModPow 5 (PowerSeries.coeff 0 (divXPowPS r _ hD_lt))
      rw [coeff_divXPowPS, zero_add]
    rw [hc]; exact hD_u5
  let u_disc := divXPowPS r (quotMulMat Pw (quotDeriv Pw)).det hD_lt
  have hu_cc : PadicInt.toZMod (PowerSeries.constantCoeff u_disc) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact hD_unit
  have hinv_M : toModSerN M (invUnitPS u_disc hu_cc) = invU :=
    toModSerN_invUnitPS_of_mul hM u_disc hu_cc invU (by rw [hu_M]; exact hinvU)
  let vA := chowVA r Pw Qv hD_lt hD_unit hR_lt
  have hmul_ps : quotMul Pw (quotDeriv Pw) vA = Qv := by
    have hX : (PowerSeries.X : PowerSeries ℤ_[7]) ^ r • quotMul Pw (quotDeriv Pw) vA =
        (PowerSeries.X : PowerSeries ℤ_[7]) ^ r • Qv := by
      have h1 : ∀ i, ((PowerSeries.X : PowerSeries ℤ_[7]) ^ r * vA i) =
          invUnitPS u_disc hu_cc * quotAdj Pw (quotDeriv Pw) Qv i := fun i => by
        change (PowerSeries.X : PowerSeries ℤ_[7]) ^ r * (invUnitPS u_disc hu_cc * divXPowPS r _ (hR_lt i)) = _
        rw [mul_left_comm, ← eq_X_pow_mul_divXPowPS r _ (hR_lt i)]
      have h2 : (PowerSeries.X : PowerSeries ℤ_[7]) ^ r • vA =
          invUnitPS u_disc hu_cc • quotAdj Pw (quotDeriv Pw) Qv := funext h1
      rw [← quotMulMat_mulVec, ← Matrix.mulVec_smul, h2, Matrix.mulVec_smul, quotMulMat_mulVec, quotMul_quotAdj, smul_smul]
      have hmul_u : invUnitPS u_disc hu_cc * (quotMulMat Pw (quotDeriv Pw)).det = (PowerSeries.X : PowerSeries ℤ_[7]) ^ r := by
        conv_lhs => rw [eq_X_pow_mul_divXPowPS r (quotMulMat Pw (quotDeriv Pw)).det hD_lt]
        rw [mul_left_comm, invUnitPS_mul, mul_one]
      rw [hmul_u]
    funext i
    have hi := congrFun hX i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    have hXne : (PowerSeries.X : PowerSeries ℤ_[7]) ^ r ≠ 0 := pow_ne_zero r PowerSeries.X_ne_zero
    exact mul_left_cancel₀ hXne hi
  refine ⟨hD_lt, hD_unit, hR_lt, fun i => ?_, fun m hm => ?_⟩
  · change toModSerN M (invUnitPS u_disc hu_cc * divXPowPS r (quotAdj Pw (quotDeriv Pw) Qv i) (hR_lt i)) = vaM i
    rw [map_mul, hinv_M, toModSerN_divXPowPS, hR_N, hvaM i]
  · intro ev
    have hdet_eq : (quotMulMat (ev ∘ Pw) (quotDeriv (ev ∘ Pw))).det = ev (quotMulMat Pw (quotDeriv Pw)).det :=
      (hdet_map ev Pw).symm
    have hdet_ne : ev (quotMulMat Pw (quotDeriv Pw)).det ≠ 0 := by
      rw [evalPS_divXPowPS r _ hD_lt]
      refine mul_ne_zero (pow_ne_zero r (mul_ne_zero (by norm_num) hm)) fun h0 => ?_
      have h7 := congrArg PadicInt.toZMod h0
      rw [toZMod_evalPS, map_zero] at h7; exact hu_cc h7
    refine ⟨hdet_eq.symm ▸ hdet_ne, ?_⟩
    have hq := map_quotMul ev Pw (quotDeriv Pw) vA
    have hd : (⇑ev ∘ quotDeriv Pw) = quotDeriv (⇑ev ∘ Pw) := hder_map ev Pw
    rw [hd, hmul_ps] at hq; exact hq.symm

/-- Universal `ModSerN M` (`M ≥ 5`) matrix-solver uniqueness helper (supports `T3 P0` with `M = 6`!). -/
lemma toModSerN_solveMatPS_of_mulVec {d M : ℕ} (hM : 0 < M)
    (A : Matrix (Fin d) (Fin d) (PowerSeries ℤ_[7])) (b : Fin d → PowerSeries ℤ_[7])
    (AN : Matrix (Fin d) (Fin d) (ModSerN M)) (bN xN : Fin d → ModSerN M)
    (hA : ∀ i j, toModSerN M (A i j) = AN i j) (hb : ∀ i, toModSerN M (b i) = bN i)
    (hdet7 : mod5To7 (AN.det.coeff ⟨0, hM⟩) ≠ 0) (hsol : AN *ᵥ xN = bN) :
    ∃ (hdet : PadicInt.toZMod (PowerSeries.constantCoeff A.det) ≠ 0),
      ∀ i, toModSerN M (solveMatPS A hdet b i) = xN i := by
  have hdet_N : toModSerN M A.det = AN.det := by
    rw [RingHom.map_det (toModSerN M) A]; congr 1; apply Matrix.ext; intro i j; exact hA i j
  have hdet : PadicInt.toZMod (PowerSeries.constantCoeff A.det) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 A.det) = AN.det.coeff ⟨0, hM⟩ := by
      rw [← hdet_N]; rfl
    rw [hc]; exact hdet7
  refine ⟨hdet, fun i => ?_⟩
  let x := solveMatPS A hdet b
  have hx_mul : AN *ᵥ (fun j => toModSerN M (x j)) = bN := by
    funext k
    have h1 := congrArg (toModSerN M) (congrFun (mulVec_solveMatPS A hdet b) k)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hA, hb] at h1 ⊢; exact h1
  have hdiff : AN *ᵥ ((fun j => toModSerN M (x j)) - xN) = 0 := by
    rw [Matrix.mulVec_sub, hx_mul, hsol, sub_self]
  have hadj := congrArg (AN.adjugate.mulVec) hdiff
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at hadj
  have hi := congrFun hadj i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  have hmul_inv := ModSerN.mul_invUnit hM AN.det hdet7
  have h0 : ((fun j => toModSerN M (x j)) - xN) i = 0 := by
    calc ((fun j => toModSerN M (x j)) - xN) i
        = (AN.det * ModSerN.invUnit hM AN.det) * ((fun j => toModSerN M (x j)) - xN) i := by rw [hmul_inv, one_mul]
      _ = ModSerN.invUnit hM AN.det * (AN.det * ((fun j => toModSerN M (x j)) - xN) i) := by ring
      _ = 0 := by rw [hi, mul_zero]
  exact sub_eq_zero.mp h0

/-- Universal moving-cubic certifier for OCCUPIED disks (handles `r ≥ 0`, `ordQ ≥ 0`, `ordP0 ≥ 0`,
and returns exact `(fA, m0, h0, h1)` + `divXPowPS` unit factors `qQ_PS, qP0_PS` for BOTH mod-`49`/`343`
AND `QcSeries`!). -/
theorem moving_chow_cubic_cert_occ {d : ℕ} (hd2 : 2 ≤ d) (hd9 : d ≤ 9) (Q : Disk11) (lam : ℤ)
    (Pw vA : Fin d → PowerSeries ℤ_[7])
    (pw5 va5 : Fin d → ModSer5)
    (hPw5 : ∀ i, toModSer5 (Pw i) = pw5 i) (hVA5 : ∀ i, toModSer5 (vA i) = va5 i)
    (hVA_m : ∀ (m : ℤ_[7]), m ≠ 0 →
      let ev := evalPS (7 * m) (dvd_mul_right 7 m)
      (quotMulMat (ev ∘ Pw) (quotDeriv (ev ∘ Pw))).det ≠ 0 ∧
      ∀ Qv : Fin d → PowerSeries ℤ_[7],
        (quotMul (ev ∘ Pw) (quotDeriv (ev ∘ Pw)) (ev ∘ vA) = ev ∘ Qv → True))
    (Qv : Fin d → PowerSeries ℤ_[7])
    (hVA_mul : ∀ m : ℤ_[7], m ≠ 0 →
      let ev := evalPS (7 * m) (dvd_mul_right 7 m)
      quotMul (ev ∘ Pw) (quotDeriv (ev ∘ Pw)) (ev ∘ vA) = ev ∘ Qv)
    (rlines : List (Fin 4)) (fix : List (Disk11 × ℤ)) (B3 : Fin 3 → Disk11)
    (hB3_inj : Function.Injective B3)
    (hfix_Q : ∀ bk ∈ fix, bk.1 ≠ Q) (hfix_0 : ∀ bk ∈ fix, bk.1 ≠ .P0)
    (hB3_Q : ∀ j : Fin 3, B3 j ≠ Q) (hB3_0 : ∀ j : Fin 3, B3 j ≠ .P0)
    (hdeg_sum : (3 : ℤ) * rlines.length + (fix.map Prod.snd).sum + (d : ℤ) = 9)
    (e0Z : Stage2.V 3 ℤ) (bZ : Fin d → Stage2.V 3 ℤ)
    (he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z) ∈
      Stage2.homSpace 3 ((rlines.map (RLineF ℚ_[7])).sum +
        (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum))
    (hb_R : ∀ s : Fin d, Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)) ∈
      Stage2.homSpace 3 ((rlines.map (RLineF ℚ_[7])).sum +
        (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum))
    (M5_lit : Matrix (Fin d) (Fin d) ModSer5) (rhs5_lit beta5 : Fin d → ModSer5) (fA5 : Stage2.V 3 ModSer5)
    (hM5_eq :
      let xQ5 : Fin d → ModSer5 := quotOne - quotW + ((lam - 1 : ℤ) : ModSer5) • va5
      let yQ5 : Fin d → ModSer5 := quotW - ((lam : ℤ) : ModSer5) • va5
      ∀ i j : Fin d, evalV3_quot pw5 (Stage2.mapV 3 (Int.castRingHom ModSer5) (bZ j)) xQ5 yQ5 va5 i = M5_lit i j)
    (hrhs5_eq :
      let xQ5 : Fin d → ModSer5 := quotOne - quotW + ((lam - 1 : ℤ) : ModSer5) • va5
      let yQ5 : Fin d → ModSer5 := quotW - ((lam : ℤ) : ModSer5) • va5
      ∀ i : Fin d, -evalV3_quot pw5 (Stage2.mapV 3 (Int.castRingHom ModSer5) e0Z) xQ5 yQ5 va5 i = rhs5_lit i)
    (hM_det5 : mod5To7 M5_lit.det.c0 ≠ 0)
    (hM_sol5 : M5_lit *ᵥ beta5 = rhs5_lit)
    (hfA5 : ∀ e, (e0Z e : ModSer5) + ∑ s : Fin d, beta5 s * (bZ s e : ModSer5) = fA5 e)
    (hfA_nz7 : ∃ e, mod5To7 (fA5 e).c0 ≠ 0)
    (m4 : Fin 3 → ℕ) (s5 : Fin 3 → ModSer5)
    (hs5_0 : ∀ j, (s5 j).c0 = 0)
    (hg0 : ∀ j, mod5To7 (Stage2.evalV 3 (Stage2.mapV 3 modSer5ConstHom fA5)
      (diskX5 (B3 j)) (diskY5 (B3 j)) (diskZ5 (B3 j))).c0 = 0)
    (hg1 : ∀ j, mod5To7 (Stage2.evalV 3 (Stage2.mapV 3 modSer5ConstHom fA5)
      (diskX5 (B3 j)) (diskY5 (B3 j)) (diskZ5 (B3 j))).c1 ≠ 0)
    (hm4_ev : ∀ j, evalModSer5AtSevenMul (Stage2.evalV 3 (Stage2.mapV 3 modSer5ConstHom fA5)
      (diskX5 (B3 j)) (diskY5 (B3 j)) (diskZ5 (B3 j))) (m4 j : ZMod (7 ^ 5)) = 0)
    (hvan5 : ∀ j, Stage2.evalV 3 fA5 ((shiftModSer9To5 (coordsN9 (B3 j)).1 (m4 j)).comp (s5 j))
      ((shiftModSer9To5 (coordsN9 (B3 j)).2.1 (m4 j)).comp (s5 j))
      ((shiftModSer9To5 (coordsN9 (B3 j)).2.2 (m4 j)).comp (s5 j)) = 0)
    (hR_disj_B : ∀ (j : Fin 3) (m' : ℤ_[7]),
      Stage2.ptPlace (diskParamPt (B3 j) m') ∉ ((rlines.map (RLineF ℚ_[7])).sum +
        (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support) :
    ∃ (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat lam Pw vA
        (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s))).det) ≠ 0)
      (m0 : Fin 3 → ℤ_[7])
      (h0 : ∀ j, evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j))
        (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff
          (chowMovingF lam Pw vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z)
            (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)) hM_det)) (B3 j)) = 0)
      (h1 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0 j)
        (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff
          (chowMovingF lam Pw vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z)
            (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)) hM_det)) (B3 j)))) ≠ 0),
      let fA := chowMovingF lam Pw vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z)
        (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)) hM_det
      (∀ e, toModSer5 (fA e) = fA5 e) ∧
      (∀ j, PadicInt.toZModPow 4 (m0 j) = (m4 j : ZMod (7 ^ 4))) ∧
      (∀ j, toModSer5 (henselRootPSFrom 3 fA (B3 j) (m0 j) (h0 j) (h1 j)) = s5 j) ∧
      ∀ (m : ℤ_[7]), m ≠ 0 →
        ∀ (E : Stage2.Div ℚ_[7]) (denW : ℚ_[7]) (chowW : ℚ_[7] → ℚ_[7] → ℚ_[7] → ℚ_[7])
          (hE : IsChowWDiv d E denW chowW),
          (let φ : ℤ_[7] →+* ℚ_[7] := algebraMap ℤ_[7] ℚ_[7]
           let ev := evalPS (7 * m) (dvd_mul_right 7 m)
           ∃ chowP : Polynomial (Polynomial ℚ_[7]),
             (∀ t c : ℚ_[7], chowW (-t) 1 c = (chowP.eval (Polynomial.C c)).eval t) ∧
             (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ d) * (chowW (-t) 1 (lam : ℚ_[7]) / denW) =
               evalMonic (fun i => φ (ev (Pw i))) t) ∧
             (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ (d - 1)) *
               ((Polynomial.derivative chowP).eval (Polynomial.C (lam : ℚ_[7]))).eval t / denW =
               evalQuot (fun i => φ (ev (Qv i))) t)) →
          Disjoint ((rlines.map (RLineF ℚ_[7])).sum +
            (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support E.support →
          (∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (B3 j) m') ∉ E.support) →
          (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) : ℚ_[7]) ≠ 0 →
          (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7]) ≠ 0 →
          let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m)
            (henselRootPSFromTilde 3 fA (B3 j) (m0 j) (h0 j) (h1 j))
          let fAmQ := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (evalPS (7 * m) (dvd_mul_right 7 m)) fA)
          (∃ hfAmQ : fAmQ ≠ 0, Stage2.divHom 3 fAmQ hfAmQ =
            (rlines.map (RLineF ℚ_[7])).sum +
            (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum +
            E + ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j) (mB j))) 1) ∧
          (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (m4 j) (s5 j) (PadicInt.toZModPow 5 m))) ∧
          Disjoint (ptDiv0Q7 Q m).1.support (subD0Q7 d E hE.deg).1.support ∧
          h7LocQ7 (ptDiv0Q7 Q m) (subD0Q7 d E hE.deg) =
            log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) : ℚ_[7]) /
                   (((diskParam Q m).1 : ℚ_[7]) + (diskParam Q m).2.1 + (diskParam Q m).2.2) ^ 3) /
                  (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7])) +
            ((rlines.length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 Q m) baseOffsetQ7 +
            (rlines.map (fun l => h7LocQ7 (ptDiv0Q7 Q m) (rlineWDiv l))).sum -
            (fix.map (fun bk => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 bk.1))).sum -
            ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 (B3 j)) +
              h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(B3 j, mB j, 0)], degDiv_tinyDiv _⟩) := by
  classical
  let e0 := Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z
  let b : Fin d → Stage2.V 3 ℤ_[7] := fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)
  let xQ := quotOne - quotW + PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) • vA
  let yQ := quotW - PowerSeries.C (lam : ℤ_[7]) • vA
  let xQ5 : Fin d → ModSer5 := quotOne - quotW + ((lam - 1 : ℤ) : ModSer5) • va5
  let yQ5 : Fin d → ModSer5 := quotW - ((lam : ℤ) : ModSer5) • va5
  have hPw_eq : toModSer5 ∘ Pw = pw5 := funext hPw5
  have hVA_eq : toModSer5 ∘ vA = va5 := funext hVA5
  have hqOne : toModSer5 ∘ (quotOne : Fin d → PowerSeries ℤ_[7]) = (quotOne : Fin d → ModSer5) := by
    funext i; simp only [Function.comp, quotOne, quotConst]; split_ifs <;> simp
  have hqW : toModSer5 ∘ (quotW : Fin d → PowerSeries ℤ_[7]) = (quotW : Fin d → ModSer5) := by
    funext i; simp only [Function.comp, quotW]; split_ifs <;> simp
  have hxQ_eq : toModSer5 ∘ xQ = xQ5 := by
    funext i
    change toModSer5 ((quotOne : Fin d → PowerSeries ℤ_[7]) i - (quotW : Fin d → PowerSeries ℤ_[7]) i +
      PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) * vA i) = _
    rw [map_add, map_sub, map_mul, toModSer5_C_int, hVA5 i]
    have h1 := congrFun hqOne i; have h2 := congrFun hqW i
    change toModSer5 ((quotOne : Fin d → PowerSeries ℤ_[7]) i) = _ at h1
    change toModSer5 ((quotW : Fin d → PowerSeries ℤ_[7]) i) = _ at h2
    rw [h1, h2]; rfl
  have hyQ_eq : toModSer5 ∘ yQ = yQ5 := by
    funext i
    change toModSer5 ((quotW : Fin d → PowerSeries ℤ_[7]) i - PowerSeries.C (lam : ℤ_[7]) * vA i) = _
    rw [map_sub, map_mul, toModSer5_C_int, hVA5 i]
    have h2 := congrFun hqW i; change toModSer5 ((quotW : Fin d → PowerSeries ℤ_[7]) i) = _ at h2
    rw [h2]; rfl
  let rhs : Fin d → PowerSeries ℤ_[7] := fun i => -evalV3_quot Pw (Stage2.mapV 3 PowerSeries.C e0) xQ yQ vA i
  have hM_eq : ∀ i j, toModSer5 (chowEvalMat lam Pw vA b i j) = M5_lit i j := fun i j => by
    change toModSer5 (evalV3_quot Pw (Stage2.mapV 3 PowerSeries.C (b j)) xQ yQ vA i) = M5_lit i j
    have h1 := congrFun (map_evalV3_quot toModSer5 Pw (Stage2.mapV 3 PowerSeries.C (b j)) xQ yQ vA) i
    rw [hPw_eq, hxQ_eq, hyQ_eq, hVA_eq, toModSer5_C_eval_v3] at h1; exact h1.trans (hM5_eq i j)
  have hrhs_eq : ∀ i, toModSer5 (rhs i) = rhs5_lit i := fun i => by
    change toModSer5 (-evalV3_quot Pw (Stage2.mapV 3 PowerSeries.C e0) xQ yQ vA i) = rhs5_lit i
    rw [map_neg]
    have h1 := congrFun (map_evalV3_quot toModSer5 Pw (Stage2.mapV 3 PowerSeries.C e0) xQ yQ vA) i
    rw [hPw_eq, hxQ_eq, hyQ_eq, hVA_eq, toModSer5_C_eval_v3] at h1
    exact (congrArg Neg.neg h1).trans (hrhs5_eq i)
  rcases toModSer5_solveMatPS_of_mulVec (chowEvalMat lam Pw vA b) rhs M5_lit rhs5_lit beta5 hM_eq hrhs_eq hM_det5 hM_sol5 with
    ⟨hM_det, hbeta⟩
  let fA := chowMovingF lam Pw vA e0 b hM_det
  have hfA_ms5 : ∀ e, toModSer5 (fA e) = fA5 e := fun e => by
    rw [← hfA5 e]
    change toModSer5 ((Stage2.mapV 3 PowerSeries.C e0 + ∑ s : Fin d, solveMatPS _ hM_det rhs s • Stage2.mapV 3 PowerSeries.C (b s)) e) = _
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum, map_mul,
      Stage2.mapV, e0, b, eq_intCast, toModSer5_C_int, hbeta]
  have hq0_mod7 : Stage2.mapV 3 PadicInt.toZMod (Stage2.mapV 3 PowerSeries.constantCoeff fA) ≠ 0 := by
    intro h0; rcases hfA_nz7 with ⟨e, he⟩
    have h1 := congrFun h0 e; simp only [Stage2.mapV, Pi.zero_apply] at h1
    rw [toZMod_cc_of_ms5 (hfA_ms5 e)] at h1; exact he h1
  have hroots : ∀ j : Fin 3, ∃ (m0 : ℤ_[7])
      (h0 : evalPS (7 * m0) (dvd_mul_right 7 m0) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA) (B3 j)) = 0)
      (h1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0 (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA) (B3 j)))) ≠ 0),
      PadicInt.toZModPow 4 m0 = (m4 j : ZMod (7 ^ 4)) ∧
      toModSer5 (henselRootPSFrom 3 fA (B3 j) m0 h0 h1) = s5 j ∧
      ∀ mm : ℤ_[7], mod5To4 (PadicInt.toZModPow 5 (m0 + mm * evalPS (7 * mm) (dvd_mul_right 7 mm)
        (henselRootPSFromTilde 3 fA (B3 j) m0 h0 h1))) =
        mod5To4 (henselM5 (m4 j) (s5 j) (PadicInt.toZModPow 5 mm)) := fun j =>
    certify_hensel_root fA fA5 hfA_ms5 (B3 j) (m4 j) (s5 j) (hs5_0 j) (hg0 j) (hg1 j) (hm4_ev j) (hvan5 j)
  choose m0 h0 h1 hm4 hs5 hmod4 using hroots
  let R_eff := (rlines.map (RLineF ℚ_[7])).sum +
    (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum
  have hR_deg : Stage2.degDiv R_eff = 9 - (d : ℤ) := by
    have hrl_d : ∀ L : List (Fin 4), Stage2.degDiv (L.map (RLineF ℚ_[7])).sum = 3 * (L.length : ℤ) := fun L => by
      induction L with
      | nil => simp
      | cons a t ih =>
        have h3 : Stage2.degDiv (RLineF ℚ_[7] a) = 3 := by
          simp only [RLineF, map_sub, Stage2.degDiv_divHom, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]; norm_num
        simp only [List.map_cons, List.sum_cons, List.length_cons, map_add, h3, ih, Nat.cast_add, Nat.cast_one]; ring
    have hfx_d : ∀ L : List (Disk11 × ℤ),
        Stage2.degDiv (L.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) (1 : ℤ))).sum =
          (L.map Prod.snd).sum := fun L => by
      induction L with
      | nil => simp
      | cons bk t ih =>
        simp only [List.map_cons, List.sum_cons, map_add, map_zsmul, Stage2.degDiv_single,
          Stage2.placeDeg_ptPlace, zsmul_eq_mul, mul_one, Nat.cast_one, Int.cast_id, ih]
    rw [map_add, hrl_d, hfx_d]; omega
  refine ⟨hM_det, m0, h0, h1, hfA_ms5, hm4, hs5, fun m hm E denW chowW hE hchow_poly hR_disj_E hE_disj_B hfQm_ne hfP0m_ne => ?_⟩
  have hE_le :
      let ev := evalPS (7 * m) (dvd_mul_right 7 m)
      let φQ := algebraMap ℤ_[7] ℚ_[7]
      let xQ' := quotOne - quotW + PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) • vA
      let yQ' := quotW - PowerSeries.C (lam : ℤ_[7]) • vA
      ∀ (f : Stage2.V 3 ℤ_[7]) (hfQ : Stage2.mapV 3 φQ f ≠ 0),
        evalV3_quot (ev ∘ Pw) f (ev ∘ xQ') (ev ∘ yQ') (ev ∘ vA) = 0 →
        E ≤ Stage2.divHom 3 (Stage2.mapV 3 φQ f) hfQ := by
    intro ev φQ xQ' yQ' f hfQ hf_van
    have hdiscQ : (quotMulMat (fun i => φQ (ev (Pw i))) (quotDeriv (fun i => φQ (ev (Pw i))))).det ≠ 0 := by
      have hdetQ : (quotMulMat (fun i => φQ (ev (Pw i))) (quotDeriv (fun i => φQ (ev (Pw i))))).det =
          φQ (quotMulMat (ev ∘ Pw) (quotDeriv (ev ∘ Pw))).det := by
        have hm' := map_quotMulMat φQ (ev ∘ Pw) (quotDeriv (ev ∘ Pw))
        have hder2 : φQ ∘ quotDeriv (ev ∘ Pw) = quotDeriv (fun i => φQ (ev (Pw i))) := by
          funext i; simp only [Function.comp, quotDeriv]; split_ifs <;> simp
        rw [hder2] at hm'
        change (quotMulMat (φQ ∘ ev ∘ Pw) (quotDeriv (fun i => φQ (ev (Pw i))))).det = _
        rw [← hm']; change (φQ.mapMatrix _).det = _; exact (RingHom.map_det φQ _).symm
      rw [hdetQ]; exact fun h0' => (hVA_m m hm).1 (PadicInt.coe_eq_zero.mp h0')
    have hvAQ : quotMul (fun i => φQ (ev (Pw i))) (quotDeriv (fun i => φQ (ev (Pw i)))) (fun i => φQ (ev (vA i))) =
        (fun i => φQ (ev (Qv i))) := by
      have hder2 : φQ ∘ quotDeriv (ev ∘ Pw) = quotDeriv (fun i => φQ (ev (Pw i))) := by
        funext i; simp only [Function.comp, quotDeriv]; split_ifs <;> simp
      have h1' := map_quotMul φQ (ev ∘ Pw) (quotDeriv (ev ∘ Pw)) (ev ∘ vA)
      rw [hder2] at h1'
      exact h1'.symm.trans (by funext i; exact congrArg φQ (congrFun (hVA_mul m hm) i))
    have hf_vanQ : evalV3_quot (fun i => φQ (ev (Pw i))) (Stage2.mapV 3 φQ f)
        (quotOne - quotW + ((lam - 1 : ℤ) : ℚ_[7]) • (fun i => φQ (ev (vA i))))
        (quotW - (lam : ℚ_[7]) • (fun i => φQ (ev (vA i)))) (fun i => φQ (ev (vA i))) = 0 := by
      have hx : φQ ∘ (ev ∘ xQ') = quotOne - quotW + ((lam - 1 : ℤ) : ℚ_[7]) • (fun i => φQ (ev (vA i))) := by
        funext i
        change φQ (ev ((quotOne : Fin d → PowerSeries ℤ_[7]) i - (quotW : Fin d → PowerSeries ℤ_[7]) i +
          PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) * vA i)) = _
        simp only [map_add, map_sub, map_mul, map_intCast, quotOne, quotConst, quotW,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
      have hy : φQ ∘ (ev ∘ yQ') = quotW - (lam : ℚ_[7]) • (fun i => φQ (ev (vA i))) := by
        funext i
        change φQ (ev ((quotW : Fin d → PowerSeries ℤ_[7]) i - PowerSeries.C (lam : ℤ_[7]) * vA i)) = _
        simp only [map_sub, map_mul, map_intCast, quotW, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp
      have h1' := map_evalV3_quot φQ (ev ∘ Pw) f (ev ∘ xQ') (ev ∘ yQ') (ev ∘ vA)
      rw [hx, hy] at h1'
      exact h1'.symm.trans (by funext i; rw [congrFun hf_van i]; simp)
    exact chow_le_divHom_v3 hd2 E denW chowW hE lam _ _ _ hchow_poly hdiscQ hvAQ (Stage2.mapV 3 φQ f) hfQ hf_vanQ
  rcases chow_moving_v3_at hd9 lam R_eff hR_deg e0 b he0_R hb_R Pw vA hM_det B3 hB3_inj m0 hq0_mod7 h0 h1
    m E hE.deg hE_le hR_disj_E hR_disj_B hE_disj_B with ⟨hfAmQ, hdiv_eq⟩
  let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m)
    (henselRootPSFromTilde 3 fA (B3 j) (m0 j) (h0 j) (h1 j))
  let fAmQ := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (evalPS (7 * m) (dvd_mul_right 7 m)) fA)
  have hfQm_eq : Stage2.evalV 3 fAmQ (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 =
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) : ℚ_[7]) := by
    rw [evalV_mapV_Q7_evalPS, evalV_evalPS_disk]
  have hfP0m_eq : Stage2.evalV 3 fAmQ 1 0 0 = (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7]) := by
    have h := evalV_mapV_Q7_evalPS fA m 1 0 0; simp only [PadicInt.coe_one, PadicInt.coe_zero] at h
    rw [h, evalV_evalPS_P0]
  rcases h7LocQ7_ptDiv0_moving_cubic Q m E hE.deg fAmQ hfAmQ rlines fix B3 mB hdeg_sum hdiv_eq
    hfix_Q hfix_0 hB3_Q hB3_0 (hfQm_eq.symm ▸ hfQm_ne) (hfP0m_eq.symm ▸ hfP0m_ne) with ⟨hd, hv⟩
  rw [hfQm_eq, hfP0m_eq] at hv
  exact ⟨⟨hfAmQ, hdiv_eq⟩, fun j => hmod4 j m, hd, hv⟩

/-! ## Section 5: Universal Secant-Line `tanRes` Certifier (`P1, P3, P4, P5, P6`) -/

/-- **Universal Secant-Line `tanRes` Theorem**:
for ANY disk `Q` and rational basepoint `A ≠ Q, P0` (`P1(A=P3)`, `P3(A=P1)`, `P4(A=P1)`, `P5(A=P1)`, `P6(A=P4)`),
splits `L_sec(A, Q(m))` into `[Q(m)] + [A] + [S1(m1)] + [S2(m2)]` and cancels `qcHessPrim` AND `qfDx`
identically via `normRes_tanLine_div_secLine_sq`! -/
theorem secant_tanRes_cert (Q A S1 S2 : Disk11)
    (hAQ : A ≠ Q) (hA0 : A ≠ .P0) (h1Q : S1 ≠ Q) (h2Q : S2 ≠ Q) (h1A : S1 ≠ A) (h2A : S2 ≠ A)
    (h12 : S1 ≠ S2) (h10 : S1 ≠ .P0) (h20 : S2 ≠ .P0)
    (Lsec5 : Stage2.V 1 ModSer5)
    (hLsec5 : ∀ e, toModSer5 (secLineV1 (PowerSeries.C (diskSpec A).x0) (PowerSeries.C (diskSpec A).y0)
      (PowerSeries.C (diskSpec A).z0) (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS e) = Lsec5 e)
    (lsecP0_5 ltanA_5 : ModSer5)
    (hlsecP0_5 : toModSer5 ((PowerSeries.C (diskSpec A).y0) * (diskSpec Q).zPS -
      (PowerSeries.C (diskSpec A).z0) * (diskSpec Q).yPS) = lsecP0_5)
    (hltanA_5 : toModSer5 ((PowerSeries.C (diskSpec A).x0) * qfDx (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS +
      (PowerSeries.C (diskSpec A).y0) * qfDy (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS +
      (PowerSeries.C (diskSpec A).z0) * qfDz (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = ltanA_5)
    (hlsecP0_u : mod5To7 lsecP0_5.c0 ≠ 0) (hltanA_u : mod5To7 ltanA_5.c0 ≠ 0)
    (hch_u : match (diskSpec Q).chart with
      | .chartXParamY => mod5To7 (qfDz (diskX5 Q) (diskY5 Q) (diskZ5 Q)).c0 ≠ 0
      | .chartYParamZ => mod5To7 (qfDx (diskX5 Q) (diskY5 Q) (diskZ5 Q)).c0 ≠ 0
      | .chartXParamZ => mod5To7 (qfDy (diskX5 Q) (diskY5 Q) (diskZ5 Q)).c0 ≠ 0)
    (m4_1 m4_2 : ℕ) (s5_1 s5_2 : ModSer5)
    (hs1_0 : s5_1.c0 = 0) (hs2_0 : s5_2.c0 = 0)
    (hg0_1 : mod5To7 (Stage2.evalV 1 (Stage2.mapV 1 modSer5ConstHom Lsec5) (diskX5 S1) (diskY5 S1) (diskZ5 S1)).c0 = 0)
    (hg1_1 : mod5To7 (Stage2.evalV 1 (Stage2.mapV 1 modSer5ConstHom Lsec5) (diskX5 S1) (diskY5 S1) (diskZ5 S1)).c1 ≠ 0)
    (hm4_1 : evalModSer5AtSevenMul (Stage2.evalV 1 (Stage2.mapV 1 modSer5ConstHom Lsec5) (diskX5 S1) (diskY5 S1) (diskZ5 S1)) (m4_1 : ZMod (7 ^ 5)) = 0)
    (hvan1 : Stage2.evalV 1 Lsec5 ((shiftModSer9To5 (coordsN9 S1).1 m4_1).comp s5_1)
      ((shiftModSer9To5 (coordsN9 S1).2.1 m4_1).comp s5_1) ((shiftModSer9To5 (coordsN9 S1).2.2 m4_1).comp s5_1) = 0)
    (hg0_2 : mod5To7 (Stage2.evalV 1 (Stage2.mapV 1 modSer5ConstHom Lsec5) (diskX5 S2) (diskY5 S2) (diskZ5 S2)).c0 = 0)
    (hg1_2 : mod5To7 (Stage2.evalV 1 (Stage2.mapV 1 modSer5ConstHom Lsec5) (diskX5 S2) (diskY5 S2) (diskZ5 S2)).c1 ≠ 0)
    (hm4_2 : evalModSer5AtSevenMul (Stage2.evalV 1 (Stage2.mapV 1 modSer5ConstHom Lsec5) (diskX5 S2) (diskY5 S2) (diskZ5 S2)) (m4_2 : ZMod (7 ^ 5)) = 0)
    (hvan2 : Stage2.evalV 1 Lsec5 ((shiftModSer9To5 (coordsN9 S2).1 m4_2).comp s5_2)
      ((shiftModSer9To5 (coordsN9 S2).2.1 m4_2).comp s5_2) ((shiftModSer9To5 (coordsN9 S2).2.2 m4_2).comp s5_2) = 0) :
    let LsecPS := secLineV1 (PowerSeries.C (diskSpec A).x0) (PowerSeries.C (diskSpec A).y0)
      (PowerSeries.C (diskSpec A).z0) (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS
    ∃ (m0_1 m0_2 : ℤ_[7])
      (h0_1 : evalPS (7 * m0_1) (dvd_mul_right 7 m0_1) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) S1) = 0)
      (h1_1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_1 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) S1))) ≠ 0)
      (h0_2 : evalPS (7 * m0_2) (dvd_mul_right 7 m0_2) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) S2) = 0)
      (h1_2 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_2 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) S2))) ≠ 0),
      PadicInt.toZModPow 4 m0_1 = (m4_1 : ZMod (7 ^ 4)) ∧
      PadicInt.toZModPow 4 m0_2 = (m4_2 : ZMod (7 ^ 4)) ∧
      toModSer5 (henselRootPSFrom 1 LsecPS S1 m0_1 h0_1 h1_1) = s5_1 ∧
      toModSer5 (henselRootPSFrom 1 LsecPS S2 m0_2 h0_2 h1_2) = s5_2 ∧
      ∀ (m : ℤ_[7]),
        (qcHessPrim (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℚ_[7]) ≠ 0 →
        (qfDx (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 : ℚ_[7]) ≠ 0 →
        let m1 := m0_1 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS S1 m0_1 h0_1 h1_1)
        let m2 := m0_2 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS S2 m0_2 h0_2 h1_2)
        let p := diskParam Q m
        let lsecP0m := (diskSpec A).y0 * p.2.2 - (diskSpec A).z0 * p.2.1
        let ltanAm := (diskSpec A).x0 * qfDx p.1 p.2.1 p.2.2 + (diskSpec A).y0 * qfDy p.1 p.2.1 p.2.2 +
          (diskSpec A).z0 * qfDz p.1 p.2.1 p.2.2
        PadicInt.toZMod lsecP0m ≠ 0 ∧ PadicInt.toZMod ltanAm ≠ 0 ∧
        PadicInt.toZModPow 5 lsecP0m = evalModSer5AtSevenMul lsecP0_5 (PadicInt.toZModPow 5 m) ∧
        PadicInt.toZModPow 5 ltanAm = evalModSer5AtSevenMul ltanA_5 (PadicInt.toZModPow 5 m) ∧
        mod5To4 (PadicInt.toZModPow 5 m1) = mod5To4 (henselM5 m4_1 s5_1 (PadicInt.toZModPow 5 m)) ∧
        mod5To4 (PadicInt.toZModPow 5 m2) = mod5To4 (henselM5 m4_2 s5_2 (PadicInt.toZModPow 5 m)) ∧
        Disjoint (ptDiv0Q7 Q m).1.support (subD0Q7 2 (tanResDivQ7 Q m) (degDiv_tanResDivQ7 Q m)).1.support ∧
        h7LocQ7 (ptDiv0Q7 Q m) (subD0Q7 2 (tanResDivQ7 Q m) (degDiv_tanResDivQ7 Q m)) =
          log7 ((((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) / (ltanAm : ℚ_[7]) ^ 2) /
                (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (lsecP0m : ℚ_[7]) ^ 2)) +
          2 * h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 A) +
          2 * h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 S1) + 2 * h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(S1, m1, 0)], degDiv_tinyDiv _⟩ +
          2 * h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 S2) + 2 * h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(S2, m2, 0)], degDiv_tinyDiv _⟩ +
          h7LocQ7 (ptDiv0Q7 Q m) baseOffsetQ7 := by
  classical
  intro LsecPS
  rcases certify_hensel_root LsecPS Lsec5 hLsec5 S1 m4_1 s5_1 hs1_0 hg0_1 hg1_1 hm4_1 hvan1 with
    ⟨m0_1, h0_1, h1_1, hm4_1', hs5_1', hmod1⟩
  rcases certify_hensel_root LsecPS Lsec5 hLsec5 S2 m4_2 s5_2 hs2_0 hg0_2 hg1_2 hm4_2 hvan2 with
    ⟨m0_2, h0_2, h1_2, hm4_2', hs5_2', hmod2⟩
  refine ⟨m0_1, m0_2, h0_1, h1_1, h0_2, h1_2, hm4_1', hm4_2', hs5_1', hs5_2', fun m hHess_ne hDx_ne => ?_⟩
  let m1 := m0_1 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS S1 m0_1 h0_1 h1_1)
  let m2 := m0_2 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS S2 m0_2 h0_2 h1_2)
  let p := diskParam Q m
  let ax := (diskSpec A).x0; let ay := (diskSpec A).y0; let az := (diskSpec A).z0
  let lsecP0m := ay * p.2.2 - az * p.2.1
  let ltanAm := ax * qfDx p.1 p.2.1 p.2.2 + ay * qfDy p.1 p.2.1 p.2.2 + az * qfDz p.1 p.2.1 p.2.2
  have hlsecP0_ev : lsecP0m = evalPS (7 * m) (dvd_mul_right 7 m)
      (PowerSeries.C ay * (diskSpec Q).zPS - PowerSeries.C az * (diskSpec Q).yPS) := by
    simp only [lsecP0m, p, map_sub, map_mul, evalPS_C]; rfl
  have hltanA_ev : ltanAm = evalPS (7 * m) (dvd_mul_right 7 m)
      (PowerSeries.C ax * qfDx (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS +
       PowerSeries.C ay * qfDy (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS +
       PowerSeries.C az * qfDz (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) := by
    simp only [ltanAm, p, qfDx, qfDy, qfDz, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, evalPS_C]; rfl
  have hlsecP0_u' : PadicInt.toZMod lsecP0m ≠ 0 := by rw [hlsecP0_ev, toZMod_evalPS_of_ms5 hlsecP0_5 m]; exact hlsecP0_u
  have hltanA_u' : PadicInt.toZMod ltanAm ≠ 0 := by rw [hltanA_ev, toZMod_evalPS_of_ms5 hltanA_5 m]; exact hltanA_u
  have hne_u : ∀ a : ℤ_[7], PadicInt.toZMod a ≠ 0 → (a : ℚ_[7]) ≠ 0 := fun a ha h0 => ha (by rw [PadicInt.coe_eq_zero.mp h0, map_zero])
  have hLsec_m_eq : Stage2.mapV 1 (evalPS (7 * m) (dvd_mul_right 7 m)) LsecPS = secLineV1 ax ay az p.1 p.2.1 p.2.2 := by
    dsimp only [LsecPS, secLineV1, Stage2.linFormV1, ax, ay, az, p]
    simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV, map_sub, map_mul, evalPS_C]; rfl
  let LsecQ := Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (secLineV1 ax ay az p.1 p.2.1 p.2.2)
  let LtanQ := Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (tanLineCoordsV1 p.1 p.2.1 p.2.2)
  let L1Q := Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.linFormV1 (1 : ℤ_[7]) 1 1)
  have hL1Q_eq : L1Q = L1_V1_b ℚ_[7] := by
    dsimp only [L1Q, L1_V1_b]; simp [mapV_linFormV1]
  have hL1_ne : L1Q ≠ 0 := hL1Q_eq.symm ▸ L1_V1_Q7_ne
  have hLsec_P0 : Stage2.evalV 1 LsecQ 1 0 0 = (lsecP0m : ℚ_[7]) := by
    dsimp only [LsecQ, secLineV1]; rw [mapV_linFormV1, Stage2.evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]
    simp [lsecP0m, ax, ay, az]
  have hLsec_ne : LsecQ ≠ 0 := fun h0 => hne_u _ hlsecP0_u' (by rw [← hLsec_P0, h0, Stage2.evalV_zero])
  have hLtan_P0 : Stage2.evalV 1 LtanQ 1 0 0 = ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
    dsimp only [LtanQ, tanLineCoordsV1]; rw [mapV_linFormV1, Stage2.evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]
    simp only [mul_one, mul_zero, add_zero]; rfl
  have hL1_P0 : Stage2.evalV 1 L1Q 1 0 0 = 1 := by
    rw [hL1Q_eq]; unfold L1_V1_b; rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; ring
  have hLsec_div : Stage2.divHom 1 LsecQ hLsec_ne =
      Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt A 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt S1 m1)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt S2 m2)) 1 := by
    let pts : Fin 4 → Stage2.QfPoint ℚ_[7] := ![diskParamPt Q m, diskParamPt A 0, diskParamPt S1 m1, diskParamPt S2 m2]
    have hinj : Function.Injective (fun i => Stage2.ptPlace (pts i)) := fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd (ptPlace_diskParamPt_inj hij).1 (by assumption)
              | exact absurd (ptPlace_diskParamPt_inj hij).1.symm (by assumption)
    have hA0_coords : (diskParam A 0).1 = ax ∧ (diskParam A 0).2.1 = ay ∧ (diskParam A 0).2.2 = az := by
      refine ⟨?_, ?_, ?_⟩ <;>
      · change evalPSFun (7 * 0) _ = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
        first | exact (diskSpec A).coeff0_coords.1 | exact (diskSpec A).coeff0_coords.2.1 | exact (diskSpec A).coeff0_coords.2.2
    have hord : ∀ i : Fin 4, (1 : ℤ) ≤ Stage2.divHom 1 LsecQ hLsec_ne (Stage2.ptPlace (pts i)) := fun i => by
      fin_cases i
      · change (1 : ℤ) ≤ Stage2.divHom 1 LsecQ hLsec_ne (Stage2.ptPlace (diskParamPt Q m))
        have hp : (0 : ℤ) < Stage2.divHom 1 LsecQ hLsec_ne (Stage2.ptPlace (diskParamPt Q m)) := by
          unfold diskParamPt; rw [Stage2.divHom_ptPlace_pos_iff]
          change Stage2.evalV 1 LsecQ (algebraMap ℤ_[7] ℚ_[7] p.1) (algebraMap ℤ_[7] ℚ_[7] p.2.1) (algebraMap ℤ_[7] ℚ_[7] p.2.2) = 0
          rw [← Stage2.mapV_evalV, evalV_secLineV1_right (qfPoly_diskParam Q m), map_zero]
        omega
      · change (1 : ℤ) ≤ Stage2.divHom 1 LsecQ hLsec_ne (Stage2.ptPlace (diskParamPt A 0))
        have hp : (0 : ℤ) < Stage2.divHom 1 LsecQ hLsec_ne (Stage2.ptPlace (diskParamPt A 0)) := by
          unfold diskParamPt; rw [Stage2.divHom_ptPlace_pos_iff]
          change Stage2.evalV 1 LsecQ (algebraMap ℤ_[7] ℚ_[7] (diskParam A 0).1)
            (algebraMap ℤ_[7] ℚ_[7] (diskParam A 0).2.1) (algebraMap ℤ_[7] ℚ_[7] (diskParam A 0).2.2) = 0
          rw [← Stage2.mapV_evalV, hA0_coords.1, hA0_coords.2.1, hA0_coords.2.2,
            evalV_secLineV1_left (by rw [← hA0_coords.1, ← hA0_coords.2.1, ← hA0_coords.2.2]; exact qfPoly_diskParam A 0), map_zero]
        omega
      · change (1 : ℤ) ≤ Stage2.divHom 1 LsecQ hLsec_ne (Stage2.ptPlace (diskParamPt S1 m1))
        have h := (henselRootPSFrom_spec 1 LsecPS S1 m0_1 h0_1 h1_1 m).2.2 (hLsec_m_eq.symm ▸ hLsec_ne)
        have hdiv : Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 1 (evalPS (7 * m) (dvd_mul_right 7 m)) LsecPS))
            (hLsec_m_eq.symm ▸ hLsec_ne) = Stage2.divHom 1 LsecQ hLsec_ne := by congr 1; rw [hLsec_m_eq]
        rw [hdiv] at h; exact le_of_eq h.symm
      · change (1 : ℤ) ≤ Stage2.divHom 1 LsecQ hLsec_ne (Stage2.ptPlace (diskParamPt S2 m2))
        have h := (henselRootPSFrom_spec 1 LsecPS S2 m0_2 h0_2 h1_2 m).2.2 (hLsec_m_eq.symm ▸ hLsec_ne)
        have hdiv : Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 1 (evalPS (7 * m) (dvd_mul_right 7 m)) LsecPS))
            (hLsec_m_eq.symm ▸ hLsec_ne) = Stage2.divHom 1 LsecQ hLsec_ne := by congr 1; rw [hLsec_m_eq]
        rw [hdiv] at h; exact le_of_eq h.symm
    have h4 := line_div_eq_four_pts hLsec_ne pts hinj hord
    rw [h4, Fin.sum_univ_four]; simp only [pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  let u := Stage2.toFuncFieldUnit 2 (Stage2.mulV 1 1 LtanQ L1Q) (Stage2.mulV_ne_zero (tanLineCoordsV1_ne_zero Q m) hL1_ne) /
           Stage2.toFuncFieldUnit 2 (Stage2.mulV 1 1 LsecQ LsecQ) (Stage2.mulV_ne_zero hLsec_ne hLsec_ne)
  have hch_ne : match (diskSpec Q).chart with
      | .chartXParamY => qfDz (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) ≠ 0
      | .chartYParamZ => qfDx (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) ≠ 0
      | .chartXParamZ => qfDy (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) ≠ 0 := by
    rcases toModSer5_coords Q with ⟨hx, hy, hz⟩
    have hcoe : ∀ a : ℤ_[7], (a : ℚ_[7]) = algebraMap ℤ_[7] ℚ_[7] a := fun _ => rfl
    cases hc : (diskSpec Q).chart <;> simp only [hc] at hch_u ⊢
    · rw [show qfDz (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) = ((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) by
        simp only [hcoe, qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat]]
      refine hne_u _ ?_
      have hev : qfDz p.1 p.2.1 p.2.2 = evalPS (7 * m) (dvd_mul_right 7 m) (qfDz (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) := by
        simp only [p, qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
      have hms : toModSer5 (qfDz (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = qfDz (diskX5 Q) (diskY5 Q) (diskZ5 Q) := by
        simp only [qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
      rw [hev, toZMod_evalPS_of_ms5 hms m]; exact hch_u
    · rw [show qfDy (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) = ((qfDy p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) by
        simp only [hcoe, qfDy, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]]
      refine hne_u _ ?_
      have hev : qfDy p.1 p.2.1 p.2.2 = evalPS (7 * m) (dvd_mul_right 7 m) (qfDy (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) := by
        simp only [p, qfDy, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]; rfl
      have hms : toModSer5 (qfDy (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = qfDy (diskX5 Q) (diskY5 Q) (diskZ5 Q) := by
        simp only [qfDy, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hx, hy, hz]
      rw [hev, toZMod_evalPS_of_ms5 hms m]; exact hch_u
    · rw [show qfDx (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) = ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) by
        simp only [hcoe, qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat]]
      refine hne_u _ ?_
      have hev : qfDx p.1 p.2.1 p.2.2 = evalPS (7 * m) (dvd_mul_right 7 m) (qfDx (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) := by
        simp only [p, qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
      have hms : toModSer5 (qfDx (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = qfDx (diskX5 Q) (diskY5 Q) (diskZ5 Q) := by
        simp only [qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
      rw [hev, toZMod_evalPS_of_ms5 hms m]; exact hch_u
  rcases normRes_tanLine_div_secLine_sq Q m ax ay az (tanLineCoordsV1_ne_zero Q m) hLsec_ne hL1_ne
    hHess_ne (by simpa [p] using diskParam_L1_Q7_ne_occ Q m) (hne_u _ hltanA_u') hch_ne with ⟨hordQ, hnrQ⟩
  have hQ0 : qfPoly (1 : ℚ_[7]) 0 0 = 0 := by unfold qfPoly; ring
  have hne0 : (1 : ℚ_[7]) ≠ 0 ∨ (0 : ℚ_[7]) ≠ 0 ∨ (0 : ℚ_[7]) ≠ 0 := Or.inl one_ne_zero
  have hP0_eq : Stage2.Place.inf .P0 = Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0) := by rw [← Stage2.ptPlace_P0]; rfl
  have hevN0 : Stage2.evalV 2 (Stage2.mulV 1 1 LtanQ L1Q) (1 : ℚ_[7]) 0 0 = ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
    rw [Stage2.evalV_mulV 1 1 _ _ _ _ _ hQ0, hLtan_P0, hL1_P0, mul_one]
  have hevD0 : Stage2.evalV 2 (Stage2.mulV 1 1 LsecQ LsecQ) (1 : ℚ_[7]) 0 0 = (lsecP0m : ℚ_[7]) ^ 2 := by
    rw [Stage2.evalV_mulV 1 1 _ _ _ _ _ hQ0, hLsec_P0, sq]
  have hord0 : Stage2.ordAt (Stage2.Place.inf .P0) u = 0 := by
    rw [hP0_eq]
    have hdiv := Stage2.divHomRatio_val 2 _ _ (Stage2.mulV_ne_zero (tanLineCoordsV1_ne_zero Q m) hL1_ne) (Stage2.mulV_ne_zero hLsec_ne hLsec_ne)
    have hpl := congrFun (congrArg DFunLike.coe hdiv) (Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0))
    change Stage2.ordAt _ u = _ at hpl
    have hDx_ne' : ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := by
      have hcoe : ∀ a : ℤ_[7], (a : ℚ_[7]) = algebraMap ℤ_[7] ℚ_[7] a := fun _ => rfl
      have heq : qfDx (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) = ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) := by
        simp only [hcoe, qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat]
      rwa [← heq]
    have h0N : Stage2.divHom 2 (Stage2.mulV 1 1 LtanQ L1Q) (Stage2.mulV_ne_zero (tanLineCoordsV1_ne_zero Q m) hL1_ne)
        (Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff 2 _ (Stage2.mulV_ne_zero (tanLineCoordsV1_ne_zero Q m) hL1_ne) 1 0 0 hne0 hQ0).not.mpr
        (hevN0.symm ▸ hDx_ne'))) (Stage2.divHom_nonneg 2 _ _ _)
    have h0D : Stage2.divHom 2 (Stage2.mulV 1 1 LsecQ LsecQ) (Stage2.mulV_ne_zero hLsec_ne hLsec_ne)
        (Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff 2 _ (Stage2.mulV_ne_zero hLsec_ne hLsec_ne) 1 0 0 hne0 hQ0).not.mpr
        (hevD0.symm ▸ pow_ne_zero 2 (hne_u _ hlsecP0_u')))) (Stage2.divHom_nonneg 2 _ _ _)
    rw [hpl, Finsupp.sub_apply, h0N, h0D, sub_self]
  have hnr0 : Stage2.normRes (Stage2.Place.inf .P0) u.val = ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (lsecP0m : ℚ_[7]) ^ 2 := by
    rw [hP0_eq]; change Stage2.normRes _ (Stage2.toFuncField 2 _ / Stage2.toFuncField 2 _) = _
    rw [Stage2.normRes_ptPlace_divHomRatio _ _ hne0 hQ0 (hevD0.symm ▸ pow_ne_zero 2 (hne_u _ hlsecP0_u')), hevN0, hevD0]
  rcases h7LocQ7_ptDiv0_divFunc_of_normRes Q m u hordQ hord0 with ⟨hdu, hvu⟩
  rw [hnrQ, hnr0] at hvu
  have hsub_eq : subD0Q7 2 (tanResDivQ7 Q m) (degDiv_tanResDivQ7 Q m) =
      Stage2.divFunc u + (2 : ℤ) • baseAltQ7 A + (2 : ℤ) • baseAltQ7 S1 +
      (2 : ℤ) • ⟨tinyDiv [(S1, m1, 0)], degDiv_tinyDiv _⟩ +
      (2 : ℤ) • baseAltQ7 S2 + (2 : ℤ) • ⟨tinyDiv [(S2, m2, 0)], degDiv_tinyDiv _⟩ + baseOffsetQ7 := by
    apply Subtype.ext
    have hdiv_u : (Stage2.divFunc u).1 =
        Stage2.divHom 1 LtanQ (tanLineCoordsV1_ne_zero Q m) + Stage2.divHom 1 L1Q hL1_ne -
        (Stage2.divHom 1 LsecQ hLsec_ne + Stage2.divHom 1 LsecQ hLsec_ne) := by
      have h1 : (Stage2.divFunc u).1 =
          Stage2.divHom 2 (Stage2.mulV 1 1 LtanQ L1Q) (Stage2.mulV_ne_zero (tanLineCoordsV1_ne_zero Q m) hL1_ne) -
          Stage2.divHom 2 (Stage2.mulV 1 1 LsecQ LsecQ) (Stage2.mulV_ne_zero hLsec_ne hLsec_ne) :=
        Stage2.divHomRatio_val 2 _ _ (Stage2.mulV_ne_zero (tanLineCoordsV1_ne_zero Q m) hL1_ne) (Stage2.mulV_ne_zero hLsec_ne hLsec_ne)
      rw [Stage2.divHom_mulV 1 1, Stage2.divHom_mulV 1 1] at h1; exact h1
    have hdivL1 : Stage2.divHom 1 L1Q hL1_ne = D0_altQ7 + RLineF ℚ_[7] 0 := by
      have h1 : Stage2.divHom 1 L1Q hL1_ne = Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne := by congr 1
      rw [h1]; unfold D0_altQ7; abel
    change tanResDivQ7 Q m - (2 : ℤ) • D0_altQ7 =
      (Stage2.divFunc u).1 + (2 : ℤ) • (Finsupp.single (Stage2.ptPlace (diskParamPt A 0)) 1 - D0_altQ7) +
      (2 : ℤ) • (Finsupp.single (Stage2.ptPlace (diskParamPt S1 0)) 1 - D0_altQ7) +
      (2 : ℤ) • tinyDiv [(S1, m1, 0)] +
      (2 : ℤ) • (Finsupp.single (Stage2.ptPlace (diskParamPt S2 0)) 1 - D0_altQ7) +
      (2 : ℤ) • tinyDiv [(S2, m2, 0)] + ((3 : ℤ) • D0_altQ7 - RLineF ℚ_[7] 0)
    rw [hdiv_u, hdivL1, hLsec_div]; unfold tanResDivQ7 tinyDiv
    ext pl; dsimp only [LtanQ, p]
    simp only [tinyDiv, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul]; ring
  have hdu' : Disjoint (ptDiv0Q7 Q m).1.support (Stage2.divFunc u).1.support := hdu.symm
  have hdA := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) (disjoint_ptDiv0Q7_baseAltQ7 Q A hAQ.symm hA0 m)
  have hdS1 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) (disjoint_ptDiv0Q7_baseAltQ7 Q S1 h1Q.symm h10 m)
  have hdT1 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) (disjoint_ptDiv0Q7_tinyDiv1 Q S1 h1Q h10 m m1)
  have hdS2 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) (disjoint_ptDiv0Q7_baseAltQ7 Q S2 h2Q.symm h20 m)
  have hdT2 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) (disjoint_ptDiv0Q7_tinyDiv1 Q S2 h2Q h20 m m2)
  have hdO := disjoint_ptDiv0Q7_baseOffsetQ7 Q m
  have d1 := disjoint_support_add hdu' hdA
  have d2 := disjoint_support_add d1 hdS1
  have d3 := disjoint_support_add d2 hdT1
  have d4 := disjoint_support_add d3 hdS2
  have d5 := disjoint_support_add d4 hdT2
  have d6 := disjoint_support_add d5 hdO
  refine ⟨hlsecP0_u', hltanA_u',
    by change PadicInt.toZModPow 5 lsecP0m = _; rw [hlsecP0_ev, toZModPow5_evalPS_seven_mul, hlsecP0_5],
    by change PadicInt.toZModPow 5 ltanAm = _; rw [hltanA_ev, toZModPow5_evalPS_seven_mul, hltanA_5],
    hmod1 m, hmod2 m, hsub_eq.symm ▸ d6, ?_⟩
  rw [hsub_eq, h7LocQ7_add_right d5 hdO, h7LocQ7_add_right d4 hdT2, h7LocQ7_add_right d3 hdS2,
    h7LocQ7_add_right d2 hdT1, h7LocQ7_add_right d1 hdS1, h7LocQ7_add_right hdu' hdA, hvu,
    h7LocQ7_zsmul_right 2 (disjoint_ptDiv0Q7_baseAltQ7 Q A hAQ.symm hA0 m),
    h7LocQ7_zsmul_right 2 (disjoint_ptDiv0Q7_baseAltQ7 Q S1 h1Q.symm h10 m),
    h7LocQ7_zsmul_right 2 (disjoint_ptDiv0Q7_tinyDiv1 Q S1 h1Q h10 m m1),
    h7LocQ7_zsmul_right 2 (disjoint_ptDiv0Q7_baseAltQ7 Q S2 h2Q.symm h20 m),
    h7LocQ7_zsmul_right 2 (disjoint_ptDiv0Q7_tinyDiv1 Q S2 h2Q h20 m m2)]
  simp only [Int.cast_ofNat]; rfl

end BdmtvSplitCartan13.Stage4
