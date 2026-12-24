import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.Nc03.Nc03Lower
import Conjectures.TriangleLogSaving.Nc03.UpperBasic
import Conjectures.TriangleLogSaving.Nc03.UpperC2
import Conjectures.TriangleLogSaving.Nc03.UpperC3
import Conjectures.TriangleLogSaving.Nc03.UpperC4
import Conjectures.TriangleLogSaving.Nc03.UpperUCoefA
import Conjectures.TriangleLogSaving.Nc03.UpperUCoefB

namespace NC03Bridge
open Finset BigOperators NC03Core

private instance : NeZero qmodVal := ⟨by unfold qmodVal; decide⟩

private lemma modAdd_cast (a b : Nat) :
    ((modAdd a b : Nat) : ZMod qmodVal) = (a : ZMod qmodVal) + (b : ZMod qmodVal) := by
  unfold modAdd
  by_cases h : a + b >= qmodVal
  · rw [if_pos h]
    have hq : ((qmodVal : Nat) : ZMod qmodVal) = 0 := ZMod.natCast_self qmodVal
    rw [Nat.cast_sub h, hq, sub_zero, Nat.cast_add]
  · rw [if_neg h, Nat.cast_add]

private lemma modSub_cast (a b : Nat) (hb : b < qmodVal) :
    ((modSub a b : Nat) : ZMod qmodVal) = (a : ZMod qmodVal) - (b : ZMod qmodVal) := by
  unfold modSub
  by_cases h : a >= b
  · rw [if_pos h, Nat.cast_sub h]
  · rw [if_neg h]
    have hle : b ≤ a + qmodVal := by omega
    have hq : ((qmodVal : Nat) : ZMod qmodVal) = 0 := ZMod.natCast_self qmodVal
    rw [Nat.cast_sub hle, Nat.cast_add, hq, add_zero]

private lemma modMul_cast (a b : Nat) :
    ((modMul a b : Nat) : ZMod qmodVal) = (a : ZMod qmodVal) * (b : ZMod qmodVal) := by
  unfold modMul; rw [ZMod.natCast_mod, Nat.cast_mul]

private lemma modNeg_cast (a : Nat) (ha : a < qmodVal) :
    ((modNeg a : Nat) : ZMod qmodVal) = -(a : ZMod qmodVal) := by
  unfold modNeg
  by_cases h : a = 0
  · subst h; simp
  · simp only [h, beq_iff_eq, ite_false]
    have hq : ((qmodVal : Nat) : ZMod qmodVal) = 0 := ZMod.natCast_self qmodVal
    rw [Nat.cast_sub ha.le, hq, zero_sub]

private lemma modNeg_lt (a : Nat) (ha : a < qmodVal) : modNeg a < qmodVal := by
  unfold modNeg; split_ifs with h
  · unfold qmodVal; decide
  · have : a ≠ 0 := by simpa using h
    omega

private lemma mod_lt_of_det (a b : Nat) : (a * b) % qmodVal < qmodVal :=
  Nat.mod_lt _ (by unfold qmodVal; decide)

private lemma modMul_lt (a b : Nat) : modMul a b < qmodVal :=
  Nat.mod_lt _ (by unfold qmodVal; decide)

private lemma modSub_lt (a b : Nat) (ha : a < qmodVal) (hb : b < qmodVal) : modSub a b < qmodVal := by
  unfold modSub; split_ifs <;> omega

private lemma modAdd_lt (a b : Nat) (ha : a < qmodVal) (hb : b < qmodVal) : modAdd a b < qmodVal := by
  unfold modAdd; dsimp only; split_ifs <;> omega

private lemma intToMod_lt (z : Int) : intToMod z < qmodVal := by
  unfold intToMod
  have hqpos : (0 : Int) < (qmodVal : Int) := by unfold qmodVal; norm_num
  have hr_ge : 0 ≤ z % (qmodVal : Int) := Int.emod_nonneg z (ne_of_gt hqpos)
  have hr_lt : z % (qmodVal : Int) < (qmodVal : Int) := Int.emod_lt_of_pos z hqpos
  have hnf : ¬ (z % (qmodVal : Int) < 0) := not_lt.mpr hr_ge
  simp only [hnf, ite_false]; omega

private lemma intToMod_cast (z : Int) :
    ((intToMod z : Nat) : ZMod qmodVal) = (z : ZMod qmodVal) := by
  unfold intToMod
  have hqpos : (0 : Int) < (qmodVal : Int) := by unfold qmodVal; norm_num
  have hr_ge : 0 ≤ z % (qmodVal : Int) := Int.emod_nonneg z (ne_of_gt hqpos)
  have hnf : ¬ (z % (qmodVal : Int) < 0) := not_lt.mpr hr_ge
  simp only [hnf, ite_false]
  rw [← Int.cast_natCast (R := ZMod qmodVal), Int.toNat_of_nonneg hr_ge, ZMod.intCast_mod]

private lemma det2Mod_lt (a b c d : Nat) : det2Mod a b c d < qmodVal :=
  modSub_lt _ _ (mod_lt_of_det a d) (mod_lt_of_det b c)

private lemma det2Mod_cast (a b c d : Nat) :
    ((det2Mod a b c d : Nat) : ZMod qmodVal) =
      (a : ZMod qmodVal) * (d : ZMod qmodVal) - (b : ZMod qmodVal) * (c : ZMod qmodVal) := by
  unfold det2Mod; rw [modSub_cast _ _ (modMul_lt b c), modMul_cast, modMul_cast]

private lemma det3Mod_lt (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat) :
    det3Mod a0 a1 a2 b0 b1 b2 c0 c1 c2 < qmodVal :=
  modAdd_lt _ _ (modSub_lt _ _ (mod_lt_of_det _ _) (mod_lt_of_det _ _)) (mod_lt_of_det _ _)

private lemma det3Mod_cast (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat) :
    ((det3Mod a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat) : ZMod qmodVal) =
      (a0 : ZMod qmodVal) * ((b1 : ZMod qmodVal) * (c2 : ZMod qmodVal) - (b2 : ZMod qmodVal) * (c1 : ZMod qmodVal)) -
      (a1 : ZMod qmodVal) * ((b0 : ZMod qmodVal) * (c2 : ZMod qmodVal) - (b2 : ZMod qmodVal) * (c0 : ZMod qmodVal)) +
      (a2 : ZMod qmodVal) * ((b0 : ZMod qmodVal) * (c1 : ZMod qmodVal) - (b1 : ZMod qmodVal) * (c0 : ZMod qmodVal)) := by
  unfold det3Mod; rw [modAdd_cast, modSub_cast _ _ (modMul_lt _ _), modMul_cast, modMul_cast, modMul_cast,
    det2Mod_cast, det2Mod_cast, det2Mod_cast]

private lemma det4Mod_lt (r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22 r23 r30 r31 r32 r33 : Nat) :
    det4Mod r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22 r23 r30 r31 r32 r33 < qmodVal :=
  modSub_lt _ _ (modAdd_lt _ _ (modSub_lt _ _ (mod_lt_of_det _ _) (mod_lt_of_det _ _)) (mod_lt_of_det _ _)) (mod_lt_of_det _ _)

private lemma det4Mod_cast (r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22 r23 r30 r31 r32 r33 : Nat) :
    let z (n : Nat) : ZMod qmodVal := (n : ZMod qmodVal)
    ((det4Mod r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22 r23 r30 r31 r32 r33 : Nat) : ZMod qmodVal) =
      z r00 * (z r11 * (z r22 * z r33 - z r23 * z r32) - z r12 * (z r21 * z r33 - z r23 * z r31) + z r13 * (z r21 * z r32 - z r22 * z r31)) -
      z r01 * (z r10 * (z r22 * z r33 - z r23 * z r32) - z r12 * (z r20 * z r33 - z r23 * z r30) + z r13 * (z r20 * z r32 - z r22 * z r30)) +
      z r02 * (z r10 * (z r21 * z r33 - z r23 * z r31) - z r11 * (z r20 * z r33 - z r23 * z r30) + z r13 * (z r20 * z r31 - z r21 * z r30)) -
      z r03 * (z r10 * (z r21 * z r32 - z r22 * z r31) - z r11 * (z r20 * z r32 - z r22 * z r30) + z r12 * (z r20 * z r31 - z r21 * z r30)) := by
  unfold det4Mod; rw [modSub_cast _ _ (modMul_lt _ _), modAdd_cast, modSub_cast _ _ (modMul_lt _ _), modMul_cast, modMul_cast, modMul_cast, modMul_cast,
    det3Mod_cast, det3Mod_cast, det3Mod_cast, det3Mod_cast]

private lemma kModF_eq_kMod (r j : Nat) (hr : r < 4) (hj : j < 175) : kModF r j = kMod r j :=
  eq_of_beq ((rangeAll_eq_true_iff 175 _).mp ((rangeAll_eq_true_iff 4 _).mp h_kModTab r hr) j hj)

private lemma kModF_cast (r j : Nat) (hr : r < 4) (hj : j < 175) :
    ((kModF r j : Nat) : ZMod qmodVal) = (kVal r j : ZMod qmodVal) := by
  rw [kModF_eq_kMod r j hr hj]; unfold kMod; exact intToMod_cast _

private lemma matrix_solve_zero {n : Nat} (M : Matrix (Fin n) (Fin n) Int) (v : Fin n -> Real)
    (hdet : ((Int.castRingHom (ZMod qmodVal)).mapMatrix M).det ≠ 0)
    (hmv : ∀ r : Fin n, ∑ c : Fin n, (M r c : Real) * v c = 0) :
    ∀ c : Fin n, v c = 0 := by
  have hdetZ : M.det ≠ 0 := by
    intro h0; apply hdet; rw [← RingHom.map_det, h0, map_zero]
  have hdetR : ((Int.castRingHom Real).mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]; exact Int.cast_ne_zero.mpr hdetZ
  have hv : ((Int.castRingHom Real).mapMatrix M).mulVec v = 0 := by
    funext r; simpa [Matrix.mulVec, dotProduct] using hmv r
  have hu : IsUnit ((Int.castRingHom Real).mapMatrix M).det := isUnit_iff_ne_zero.mpr hdetR
  have hv0 : v = 0 := by
    have := congrArg (fun A : Matrix (Fin n) (Fin n) Real => A.mulVec v) (Matrix.nonsing_inv_mul _ hu)
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero] at this
    exact this.symm
  intro c; exact congrFun hv0 c

private lemma det2Mod_sound (r0 r1 c0 c1 : Nat)
    (hdet : det2Mod (kMod r0 c0) (kMod r0 c1) (kMod r1 c0) (kMod r1 c1) ≠ 0)
    (v0 v1 : Real)
    (h0 : (kVal r0 c0 : Real) * v0 + (kVal r0 c1 : Real) * v1 = 0)
    (h1 : (kVal r1 c0 : Real) * v0 + (kVal r1 c1 : Real) * v1 = 0) : v0 = 0 ∧ v1 = 0 := by
  have hdne : (kVal r0 c0 : Real) * (kVal r1 c1 : Real) - (kVal r0 c1 : Real) * (kVal r1 c0 : Real) ≠ 0 := by
    intro he
    have hZ : (kVal r0 c0 : Int) * kVal r1 c1 - kVal r0 c1 * kVal r1 c0 = 0 := by exact_mod_cast he
    have hmod : ((det2Mod (kMod r0 c0) (kMod r0 c1) (kMod r1 c0) (kMod r1 c1) : Nat) : ZMod qmodVal) = 0 := by
      rw [det2Mod_cast]; unfold kMod
      simp only [intToMod_cast]
      have := congrArg (Int.cast (R := ZMod qmodVal)) hZ
      simpa using this
    have hlt := det2Mod_lt (kMod r0 c0) (kMod r0 c1) (kMod r1 c0) (kMod r1 c1)
    have hval := (ZMod.natCast_eq_zero_iff _ _).mp hmod
    exact hdet (Nat.eq_zero_of_dvd_of_lt hval hlt)
  have e0 : ((kVal r0 c0 : Real) * kVal r1 c1 - (kVal r0 c1 : Real) * kVal r1 c0) * v0 = 0 := by
    linear_combination (kVal r1 c1 : Real) * h0 - (kVal r0 c1 : Real) * h1
  have e1 : ((kVal r0 c0 : Real) * kVal r1 c1 - (kVal r0 c1 : Real) * kVal r1 c0) * v1 = 0 := by
    linear_combination (kVal r0 c0 : Real) * h1 - (kVal r1 c0 : Real) * h0
  exact ⟨(mul_eq_zero.mp e0).resolve_left hdne, (mul_eq_zero.mp e1).resolve_left hdne⟩

private lemma det3Mod_sound (r0 r1 r2 c0 c1 c2 : Nat)
    (hdet : det3Mod (kMod r0 c0) (kMod r0 c1) (kMod r0 c2)
                    (kMod r1 c0) (kMod r1 c1) (kMod r1 c2)
                    (kMod r2 c0) (kMod r2 c1) (kMod r2 c2) ≠ 0)
    (v0 v1 v2 : Real)
    (h0 : (kVal r0 c0 : Real) * v0 + (kVal r0 c1 : Real) * v1 + (kVal r0 c2 : Real) * v2 = 0)
    (h1 : (kVal r1 c0 : Real) * v0 + (kVal r1 c1 : Real) * v1 + (kVal r1 c2 : Real) * v2 = 0)
    (h2 : (kVal r2 c0 : Real) * v0 + (kVal r2 c1 : Real) * v1 + (kVal r2 c2 : Real) * v2 = 0) :
    v0 = 0 ∧ v1 = 0 ∧ v2 = 0 := by
  let rows : Fin 3 -> Nat := ![r0, r1, r2]
  let cols : Fin 3 -> Nat := ![c0, c1, c2]
  let M : Matrix (Fin 3) (Fin 3) Int := fun a b => kVal (rows a) (cols b)
  have hMd : ((Int.castRingHom (ZMod qmodVal)).mapMatrix M).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    intro h0'
    apply hdet
    have hlt := det3Mod_lt (kMod r0 c0) (kMod r0 c1) (kMod r0 c2) (kMod r1 c0) (kMod r1 c1) (kMod r1 c2) (kMod r2 c0) (kMod r2 c1) (kMod r2 c2)
    have hcast : ((det3Mod (kMod r0 c0) (kMod r0 c1) (kMod r0 c2) (kMod r1 c0) (kMod r1 c1) (kMod r1 c2) (kMod r2 c0) (kMod r2 c1) (kMod r2 c2) : Nat) : ZMod qmodVal) = 0 := by
      rw [det3Mod_cast]; unfold kMod; simp only [intToMod_cast]
      have hentry : ∀ a b : Fin 3, ((Int.castRingHom (ZMod qmodVal)).mapMatrix M) a b = (kVal (rows a) (cols b) : ZMod qmodVal) := fun _ _ => rfl
      simp only [hentry, rows, cols, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0'
      linear_combination h0'
    exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hcast) hlt
  have hv := matrix_solve_zero M ![v0, v1, v2] hMd (fun r => by
    fin_cases r <;> simp [Fin.sum_univ_three, M, rows, cols]
    · exact h0
    · exact h1
    · exact h2)
  exact ⟨hv 0, hv 1, hv 2⟩

private lemma det4Mod_sound (A : Fin 4 -> Fin 4 -> Int) (v : Fin 4 -> Real)
    (hdet : det4Mod (intToMod (A 0 0)) (intToMod (A 0 1)) (intToMod (A 0 2)) (intToMod (A 0 3))
                    (intToMod (A 1 0)) (intToMod (A 1 1)) (intToMod (A 1 2)) (intToMod (A 1 3))
                    (intToMod (A 2 0)) (intToMod (A 2 1)) (intToMod (A 2 2)) (intToMod (A 2 3))
                    (intToMod (A 3 0)) (intToMod (A 3 1)) (intToMod (A 3 2)) (intToMod (A 3 3)) ≠ 0)
    (hmv : ∀ r : Fin 4, ∑ c : Fin 4, (A r c : Real) * v c = 0) :
    ∀ c : Fin 4, v c = 0 := by
  let M : Matrix (Fin 4) (Fin 4) Int := A
  have hMd : ((Int.castRingHom (ZMod qmodVal)).mapMatrix M).det ≠ 0 := by
    intro h0'
    apply hdet
    have hlt := det4Mod_lt (intToMod (A 0 0)) (intToMod (A 0 1)) (intToMod (A 0 2)) (intToMod (A 0 3))
      (intToMod (A 1 0)) (intToMod (A 1 1)) (intToMod (A 1 2)) (intToMod (A 1 3))
      (intToMod (A 2 0)) (intToMod (A 2 1)) (intToMod (A 2 2)) (intToMod (A 2 3))
      (intToMod (A 3 0)) (intToMod (A 3 1)) (intToMod (A 3 2)) (intToMod (A 3 3))
    have hcast : ((det4Mod (intToMod (A 0 0)) (intToMod (A 0 1)) (intToMod (A 0 2)) (intToMod (A 0 3))
      (intToMod (A 1 0)) (intToMod (A 1 1)) (intToMod (A 1 2)) (intToMod (A 1 3))
      (intToMod (A 2 0)) (intToMod (A 2 1)) (intToMod (A 2 2)) (intToMod (A 2 3))
      (intToMod (A 3 0)) (intToMod (A 3 1)) (intToMod (A 3 2)) (intToMod (A 3 3)) : Nat) : ZMod qmodVal) = 0 := by
      rw [det4Mod_cast]; simp only [intToMod_cast]
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four] at h0'
      simp only [Matrix.det_fin_three] at h0'
      have hs : ∀ (j : Fin 4) (a b : Fin 3),
          ((Int.castRingHom (ZMod qmodVal)).mapMatrix M).submatrix Fin.succ j.succAbove a b =
            (A a.succ (j.succAbove b) : ZMod qmodVal) := fun _ _ _ => rfl
      have hm0 : ∀ j : Fin 4, ((Int.castRingHom (ZMod qmodVal)).mapMatrix M) 0 j = (A 0 j : ZMod qmodVal) := fun _ => rfl
      simp_rw [hs, hm0] at h0'
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl,
        pow_zero, pow_one, one_mul, neg_one_mul, neg_mul] at h0'
      have hsq : (-1 : ZMod qmodVal) ^ 2 = 1 := by ring
      have hcu : (-1 : ZMod qmodVal) ^ 3 = -1 := by ring
      try rw [hsq] at h0'
      try rw [hcu] at h0'
      have hs0 : (0 : Fin 4).succAbove 0 = 1 ∧ (0 : Fin 4).succAbove 1 = 2 ∧ (0 : Fin 4).succAbove 2 = 3 := by decide
      have hs1 : (1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧ (1 : Fin 4).succAbove 2 = 3 := by decide
      have hs2 : (2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧ (2 : Fin 4).succAbove 2 = 3 := by decide
      have hs3 : (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧ (3 : Fin 4).succAbove 2 = 2 := by decide
      simp only [hs0, hs1, hs2, hs3, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).succ = (3 : Fin 4) from rfl, one_mul, neg_one_mul] at h0'
      linear_combination h0'
    exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hcast) hlt
  exact matrix_solve_zero M v hMd hmv

private lemma det4_cofactor_last_col (A : Fin 4 -> Fin 4 -> Int) (v : Fin 4 -> Real)
    (w0 w1 w2 w3 : Nat)
    (hw0 : w0 = det3Mod (intToMod (A 1 0)) (intToMod (A 1 1)) (intToMod (A 1 2))
                        (intToMod (A 2 0)) (intToMod (A 2 1)) (intToMod (A 2 2))
                        (intToMod (A 3 0)) (intToMod (A 3 1)) (intToMod (A 3 2)))
    (hw1 : w1 = modNeg (det3Mod (intToMod (A 0 0)) (intToMod (A 0 1)) (intToMod (A 0 2))
                                (intToMod (A 2 0)) (intToMod (A 2 1)) (intToMod (A 2 2))
                                (intToMod (A 3 0)) (intToMod (A 3 1)) (intToMod (A 3 2))))
    (hw2 : w2 = det3Mod (intToMod (A 0 0)) (intToMod (A 0 1)) (intToMod (A 0 2))
                        (intToMod (A 1 0)) (intToMod (A 1 1)) (intToMod (A 1 2))
                        (intToMod (A 3 0)) (intToMod (A 3 1)) (intToMod (A 3 2)))
    (hw3 : w3 = modNeg (det3Mod (intToMod (A 0 0)) (intToMod (A 0 1)) (intToMod (A 0 2))
                                (intToMod (A 1 0)) (intToMod (A 1 1)) (intToMod (A 1 2))
                                (intToMod (A 2 0)) (intToMod (A 2 1)) (intToMod (A 2 2))))
    (hdot : (w0 * intToMod (A 0 3) + w1 * intToMod (A 1 3) + w2 * intToMod (A 2 3) + w3 * intToMod (A 3 3)) % qmodVal ≠ 0)
    (hmv : ∀ r : Fin 4, ∑ c : Fin 4, (A r c : Real) * v c = 0) :
    ∀ c : Fin 4, v c = 0 := by
  let M : Matrix (Fin 4) (Fin 4) Int := A
  have hMd : ((Int.castRingHom (ZMod qmodVal)).mapMatrix M).det ≠ 0 := by
    intro h0'
    apply hdot
    have hZ : ((w0 * intToMod (A 0 3) + w1 * intToMod (A 1 3) + w2 * intToMod (A 2 3) + w3 * intToMod (A 3 3) : Nat) : ZMod qmodVal) = 0 := by
      simp only [Nat.cast_add, Nat.cast_mul, hw0, hw1, hw2, hw3,
        modNeg_cast _ (det3Mod_lt _ _ _ _ _ _ _ _ _), det3Mod_cast, intToMod_cast]
      rw [Matrix.det_succ_column _ (3 : Fin 4), Fin.sum_univ_four] at h0'
      have hs : ∀ (i : Fin 4) (a b : Fin 3),
          ((Int.castRingHom (ZMod qmodVal)).mapMatrix M).submatrix i.succAbove (3 : Fin 4).succAbove a b =
            (A (i.succAbove a) b.castSucc : ZMod qmodVal) := fun i a b => by
        show (A (i.succAbove a) ((3 : Fin 4).succAbove b) : ZMod qmodVal) = _
        rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.succAbove_last]
      have hm3 : ∀ i : Fin 4, ((Int.castRingHom (ZMod qmodVal)).mapMatrix M) i 3 = (A i 3 : ZMod qmodVal) := fun _ => rfl
      simp only [Matrix.det_fin_three] at h0'
      simp_rw [hs, hm3] at h0'
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl,
        show ((3 : Fin 4) : Nat) = 3 from rfl] at h0'
      have h0s : (0 : Fin 4).succAbove 0 = 1 ∧ (0 : Fin 4).succAbove 1 = 2 ∧ (0 : Fin 4).succAbove 2 = 3 := by decide
      have h1s : (1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧ (1 : Fin 4).succAbove 2 = 3 := by decide
      have h2s : (2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧ (2 : Fin 4).succAbove 2 = 3 := by decide
      have h3s : (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧ (3 : Fin 4).succAbove 2 = 2 := by decide
      simp only [h0s, h1s, h2s, h3s, show (0 : Fin 3).castSucc = (0 : Fin 4) from rfl,
        show (1 : Fin 3).castSucc = (1 : Fin 4) from rfl, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at h0'
      have hp3 : (-1 : ZMod qmodVal) ^ (0 + 3) = -1 := by ring
      have hp4 : (-1 : ZMod qmodVal) ^ (1 + 3) = 1 := by ring
      have hp5 : (-1 : ZMod qmodVal) ^ (2 + 3) = -1 := by ring
      have hp6 : (-1 : ZMod qmodVal) ^ (3 + 3) = 1 := by ring
      rw [hp3, hp4, hp5, hp6] at h0'
      linear_combination -h0'
    have hmod := (ZMod.natCast_eq_zero_iff _ _).mp hZ
    exact Nat.mod_eq_zero_of_dvd hmod
  exact matrix_solve_zero M v hMd hmv

private lemma det5_cofactor_last_col (A : Fin 5 -> Fin 5 -> Int) (v : Fin 5 -> Real)
    (w0 w1 w2 w3 w4 : Nat)
    (hw0 : w0 = det4Mod (intToMod (A 1 0)) (intToMod (A 1 1)) (intToMod (A 1 2)) (intToMod (A 1 3))
                        (intToMod (A 2 0)) (intToMod (A 2 1)) (intToMod (A 2 2)) (intToMod (A 2 3))
                        (intToMod (A 3 0)) (intToMod (A 3 1)) (intToMod (A 3 2)) (intToMod (A 3 3))
                        (intToMod (A 4 0)) (intToMod (A 4 1)) (intToMod (A 4 2)) (intToMod (A 4 3)))
    (hw1 : w1 = modNeg (det4Mod (intToMod (A 0 0)) (intToMod (A 0 1)) (intToMod (A 0 2)) (intToMod (A 0 3))
                                (intToMod (A 2 0)) (intToMod (A 2 1)) (intToMod (A 2 2)) (intToMod (A 2 3))
                                (intToMod (A 3 0)) (intToMod (A 3 1)) (intToMod (A 3 2)) (intToMod (A 3 3))
                                (intToMod (A 4 0)) (intToMod (A 4 1)) (intToMod (A 4 2)) (intToMod (A 4 3))))
    (hw2 : w2 = det4Mod (intToMod (A 0 0)) (intToMod (A 0 1)) (intToMod (A 0 2)) (intToMod (A 0 3))
                        (intToMod (A 1 0)) (intToMod (A 1 1)) (intToMod (A 1 2)) (intToMod (A 1 3))
                        (intToMod (A 3 0)) (intToMod (A 3 1)) (intToMod (A 3 2)) (intToMod (A 3 3))
                        (intToMod (A 4 0)) (intToMod (A 4 1)) (intToMod (A 4 2)) (intToMod (A 4 3)))
    (hw3 : w3 = modNeg (det4Mod (intToMod (A 0 0)) (intToMod (A 0 1)) (intToMod (A 0 2)) (intToMod (A 0 3))
                                (intToMod (A 1 0)) (intToMod (A 1 1)) (intToMod (A 1 2)) (intToMod (A 1 3))
                                (intToMod (A 2 0)) (intToMod (A 2 1)) (intToMod (A 2 2)) (intToMod (A 2 3))
                                (intToMod (A 4 0)) (intToMod (A 4 1)) (intToMod (A 4 2)) (intToMod (A 4 3))))
    (hw4 : w4 = det4Mod (intToMod (A 0 0)) (intToMod (A 0 1)) (intToMod (A 0 2)) (intToMod (A 0 3))
                        (intToMod (A 1 0)) (intToMod (A 1 1)) (intToMod (A 1 2)) (intToMod (A 1 3))
                        (intToMod (A 2 0)) (intToMod (A 2 1)) (intToMod (A 2 2)) (intToMod (A 2 3))
                        (intToMod (A 3 0)) (intToMod (A 3 1)) (intToMod (A 3 2)) (intToMod (A 3 3)))
    (hdot : (w0 * intToMod (A 0 4) + w1 * intToMod (A 1 4) + w2 * intToMod (A 2 4) + w3 * intToMod (A 3 4) + w4 * intToMod (A 4 4)) % qmodVal ≠ 0)
    (hmv : ∀ r : Fin 5, ∑ c : Fin 5, (A r c : Real) * v c = 0) :
    ∀ c : Fin 5, v c = 0 := by
  let M : Matrix (Fin 5) (Fin 5) Int := A
  have hMd : ((Int.castRingHom (ZMod qmodVal)).mapMatrix M).det ≠ 0 := by
    intro h0'
    apply hdot
    have hZ : ((w0 * intToMod (A 0 4) + w1 * intToMod (A 1 4) + w2 * intToMod (A 2 4) + w3 * intToMod (A 3 4) + w4 * intToMod (A 4 4) : Nat) : ZMod qmodVal) = 0 := by
      simp only [Nat.cast_add, Nat.cast_mul, hw0, hw1, hw2, hw3, hw4,
        modNeg_cast _ (det4Mod_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _), det4Mod_cast, intToMod_cast]
      -- Expand det(M) along column 4 using Matrix.det_succ_column!
      rw [Matrix.det_succ_column _ (4 : Fin 5), Fin.sum_univ_five] at h0'
      have hs : ∀ (i : Fin 5),
          (((Int.castRingHom (ZMod qmodVal)).mapMatrix M).submatrix i.succAbove (4 : Fin 5).succAbove).det =
            let r (k : Fin 4) := i.succAbove k
            let z (x : Int) : ZMod qmodVal := (x : ZMod qmodVal)
            z (A (r 0) 0) * (z (A (r 1) 1) * (z (A (r 2) 2) * z (A (r 3) 3) - z (A (r 2) 3) * z (A (r 3) 2)) - z (A (r 1) 2) * (z (A (r 2) 1) * z (A (r 3) 3) - z (A (r 2) 3) * z (A (r 3) 1)) + z (A (r 1) 3) * (z (A (r 2) 1) * z (A (r 3) 2) - z (A (r 2) 2) * z (A (r 3) 1))) -
            z (A (r 0) 1) * (z (A (r 1) 0) * (z (A (r 2) 2) * z (A (r 3) 3) - z (A (r 2) 3) * z (A (r 3) 2)) - z (A (r 1) 2) * (z (A (r 2) 0) * z (A (r 3) 3) - z (A (r 2) 3) * z (A (r 3) 0)) + z (A (r 1) 3) * (z (A (r 2) 0) * z (A (r 3) 2) - z (A (r 2) 2) * z (A (r 3) 0))) +
            z (A (r 0) 2) * (z (A (r 1) 0) * (z (A (r 2) 1) * z (A (r 3) 3) - z (A (r 2) 3) * z (A (r 3) 1)) - z (A (r 1) 1) * (z (A (r 2) 0) * z (A (r 3) 3) - z (A (r 2) 3) * z (A (r 3) 0)) + z (A (r 1) 3) * (z (A (r 2) 0) * z (A (r 3) 1) - z (A (r 2) 1) * z (A (r 3) 0))) -
            z (A (r 0) 3) * (z (A (r 1) 0) * (z (A (r 2) 1) * z (A (r 3) 2) - z (A (r 2) 2) * z (A (r 3) 1)) - z (A (r 1) 1) * (z (A (r 2) 0) * z (A (r 3) 2) - z (A (r 2) 2) * z (A (r 3) 0)) + z (A (r 1) 2) * (z (A (r 2) 0) * z (A (r 3) 1) - z (A (r 2) 1) * z (A (r 3) 0))) := by
        intro i
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
        simp only [Matrix.det_fin_three]
        have hs2 : ∀ (j : Fin 4) (a b : Fin 3),
            (((Int.castRingHom (ZMod qmodVal)).mapMatrix M).submatrix i.succAbove (4 : Fin 5).succAbove).submatrix Fin.succ j.succAbove a b =
              (A (i.succAbove a.succ) (j.succAbove b).castSucc : ZMod qmodVal) := fun j a b => by
          show (A (i.succAbove a.succ) ((4 : Fin 5).succAbove (j.succAbove b)) : ZMod qmodVal) = _
          rw [show (4 : Fin 5) = Fin.last 4 from rfl, Fin.succAbove_last]
        have hmr0 : ∀ j : Fin 4,
            (((Int.castRingHom (ZMod qmodVal)).mapMatrix M).submatrix i.succAbove (4 : Fin 5).succAbove) 0 j =
              (A (i.succAbove 0) j.castSucc : ZMod qmodVal) := fun j => by
          show (A (i.succAbove 0) ((4 : Fin 5).succAbove j) : ZMod qmodVal) = _
          rw [show (4 : Fin 5) = Fin.last 4 from rfl, Fin.succAbove_last]
        simp_rw [hs2, hmr0]
        have hs0 : (0 : Fin 4).succAbove 0 = 1 ∧ (0 : Fin 4).succAbove 1 = 2 ∧ (0 : Fin 4).succAbove 2 = 3 := by decide
        have hs1 : (1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧ (1 : Fin 4).succAbove 2 = 3 := by decide
        have hs2' : (2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧ (2 : Fin 4).succAbove 2 = 3 := by decide
        have hs3 : (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧ (3 : Fin 4).succAbove 2 = 2 := by decide
        simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl,
          hs0, hs1, hs2', hs3, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
          show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
          show (0 : Fin 4).castSucc = (0 : Fin 5) from rfl,
          show (1 : Fin 4).castSucc = (1 : Fin 5) from rfl,
          show (2 : Fin 4).castSucc = (2 : Fin 5) from rfl,
          show (3 : Fin 4).castSucc = (3 : Fin 5) from rfl,
          pow_zero, pow_one, one_mul, neg_one_mul]
        have hsq : (-1 : ZMod qmodVal) ^ 2 = 1 := by ring
        have hcu : (-1 : ZMod qmodVal) ^ 3 = -1 := by ring
        try rw [hsq]
        try rw [hcu]
        ring
      have hm4 : ∀ i : Fin 5, ((Int.castRingHom (ZMod qmodVal)).mapMatrix M) i 4 = (A i 4 : ZMod qmodVal) := fun _ => rfl
      simp_rw [hs, hm4] at h0'
      have h0s : (0 : Fin 5).succAbove 0 = 1 ∧ (0 : Fin 5).succAbove 1 = 2 ∧ (0 : Fin 5).succAbove 2 = 3 ∧ (0 : Fin 5).succAbove 3 = 4 := by decide
      have h1s : (1 : Fin 5).succAbove 0 = 0 ∧ (1 : Fin 5).succAbove 1 = 2 ∧ (1 : Fin 5).succAbove 2 = 3 ∧ (1 : Fin 5).succAbove 3 = 4 := by decide
      have h2s : (2 : Fin 5).succAbove 0 = 0 ∧ (2 : Fin 5).succAbove 1 = 1 ∧ (2 : Fin 5).succAbove 2 = 3 ∧ (2 : Fin 5).succAbove 3 = 4 := by decide
      have h3s : (3 : Fin 5).succAbove 0 = 0 ∧ (3 : Fin 5).succAbove 1 = 1 ∧ (3 : Fin 5).succAbove 2 = 2 ∧ (3 : Fin 5).succAbove 3 = 4 := by decide
      have h4s : (4 : Fin 5).succAbove 0 = 0 ∧ (4 : Fin 5).succAbove 1 = 1 ∧ (4 : Fin 5).succAbove 2 = 2 ∧ (4 : Fin 5).succAbove 3 = 3 := by decide
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
        show ((4 : Fin 5) : Nat) = 4 from rfl, h0s, h1s, h2s, h3s, h4s] at h0'
      have hp4 : (-1 : ZMod qmodVal) ^ (0 + 4) = 1 := by ring
      have hp5 : (-1 : ZMod qmodVal) ^ (1 + 4) = -1 := by ring
      have hp6 : (-1 : ZMod qmodVal) ^ (2 + 4) = 1 := by ring
      have hp7 : (-1 : ZMod qmodVal) ^ (3 + 4) = -1 := by ring
      have hp8 : (-1 : ZMod qmodVal) ^ (4 + 4) = 1 := by ring
      simp only [hp4, hp5, hp6, hp7, hp8] at h0'
      linear_combination h0'
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hZ)
  exact matrix_solve_zero M v hMd hmv

lemma adjG_testBit_iff (i j : Nat) (hi : i < 175) (hj : j < 175) :
    (adjG i).testBit j = true ↔
      j ≠ i ∧ (b0 i ∩ b0 j).Nonempty ∧ ¬ (b0 i ⊆ b0 j) ∧ ¬ (b0 j ⊆ b0 i) := by
  have hc : checkAdjG i = true := by
    by_cases h0 : i < 90
    · exact (rangeSliceAll_eq_true_iff 0 90 checkAdjG).mp h_adjG0 i (by omega) (by omega)
    · exact (rangeSliceAll_eq_true_iff 90 85 checkAdjG).mp h_adjG1 i (by omega) (by omega)
  unfold checkAdjG at hc
  have hloop : ∀ n, checkAdjG.loop i (rowMask i) (adjG i) n = true -> ∀ k, k < n ->
      (adjG i).testBit k =
        ((k != i) && ((rowMask i &&& rowMask k) != 0) &&
         ((rowMask i &&& rowMask k) != rowMask i) &&
         ((rowMask i &&& rowMask k) != rowMask k)) := by
    intro n
    induction n with
    | zero => intro _ k hk; omega
    | succ m ih =>
      intro hm k hk
      simp only [checkAdjG.loop, Bool.and_eq_true, beq_iff_eq] at hm
      by_cases e : k = m
      · subst e; exact hm.1
      · exact ih hm.2 k (by omega)
  rw [hloop 175 hc j hj]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  have hbit : ∀ r < 175, ∀ x < 171, (rowMask r).testBit x = decide (x ∈ b0 r) := by
    intro r hr x hx; have := b0_mem_iff_rowMask r x hr hx; cases hb : (rowMask r).testBit x <;> simp_all
  have hlt_r : ∀ r < 175, ∀ x, 171 ≤ x -> (rowMask r).testBit x = false := by
    intro r hr x hx
    have hrm : rangeAll 175 (fun k => rowMask k < 2 ^ 171) = true := by decide +kernel
    have hrlt : rowMask r < 2 ^ 171 := by simpa using (rangeAll_eq_true_iff 175 _).mp hrm r hr
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hrlt (Nat.pow_le_pow_right (by decide) hx))
  have hinter_ne : (rowMask i &&& rowMask j ≠ 0) ↔ (b0 i ∩ b0 j).Nonempty := by
    constructor
    · intro hne
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      apply hne; apply Nat.eq_of_testBit_eq; intro x
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hx : x < 171
      · rw [hbit i hi x hx, hbit j hj x hx]
        have : x ∉ b0 i ∩ b0 j := by simp [he]
        simp only [mem_inter, not_and] at this
        by_cases hxi : x ∈ b0 i
        · simp [hxi, this hxi]
        · simp [hxi]
      · simp [hlt_r i hi x (by omega)]
    · rintro ⟨x, hx⟩ h0
      have hx' := mem_inter.mp hx
      have hxlt : x < 171 := mem_range.mp (b0_subset_D0 i hx'.1)
      have := congrArg (fun m => m.testBit x) h0
      rw [Nat.testBit_and, hbit i hi x hxlt, hbit j hj x hxlt, Nat.zero_testBit] at this
      simp [hx'.1, hx'.2] at this
  have hsub_iff : ∀ a b, a < 175 -> b < 175 ->
      ((rowMask a &&& rowMask b = rowMask a) ↔ b0 a ⊆ b0 b) := by
    intro a b ha hb
    constructor
    · intro he x hx
      have hxlt : x < 171 := mem_range.mp (b0_subset_D0 a hx)
      have := congrArg (fun m => m.testBit x) he
      rw [Nat.testBit_and, hbit a ha x hxlt, hbit b hb x hxlt] at this
      simp [hx] at this; exact this
    · intro hsub; apply Nat.eq_of_testBit_eq; intro x
      rw [Nat.testBit_and]
      by_cases hx : x < 171
      · rw [hbit a ha x hx, hbit b hb x hx]
        by_cases hxa : x ∈ b0 a
        · simp [hxa, hsub hxa]
        · simp [hxa]
      · simp [hlt_r a ha x (by omega)]
  simp only [and_assoc, hinter_ne, not_congr (hsub_iff i j hi hj),
      show (rowMask i &&& rowMask j ≠ rowMask j) ↔ (rowMask j &&& rowMask i ≠ rowMask j) by rw [Nat.and_comm],
      not_congr (hsub_iff j i hj hi)]

lemma mem_bitsAbove_iff (m lo k : Nat) (hk : k < 175) :
    k ∈ bitsAbove m lo ↔ lo ≤ k ∧ m.testBit k = true := by
  unfold bitsAbove
  have hgo : ∀ n (acc : List Nat), k ∈ bitsAbove.go m lo n acc ↔ k ∈ acc ∨ (k < n ∧ lo ≤ k ∧ m.testBit k = true) := by
    intro n
    induction n with
    | zero => intro acc; simp [bitsAbove.go]
    | succ d ih =>
      intro acc
      unfold bitsAbove.go
      split_ifs with h
      · rw [ih]; simp only [List.mem_cons]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        constructor
        · rintro ((rfl | ha) | ⟨h1, h2, h3⟩)
          · exact Or.inr ⟨by omega, h.1, h.2⟩
          · exact Or.inl ha
          · exact Or.inr ⟨by omega, h2, h3⟩
        · rintro (ha | ⟨h1, h2, h3⟩)
          · exact Or.inl (Or.inr ha)
          · by_cases e : k = d
            · subst e; exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨by omega, h2, h3⟩
      · rw [ih]
        constructor
        · rintro (ha | ⟨h1, h2, h3⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨by omega, h2, h3⟩
        · rintro (ha | ⟨h1, h2, h3⟩)
          · exact Or.inl ha
          · by_cases e : k = d
            · subst e; exact absurd (by simp [h2, h3]) h
            · exact Or.inr ⟨by omega, h2, h3⟩
  simpa [hk] using hgo 175 []

private lemma uCoef_mul_Y0_gen (d : Nat -> Real) (uMask : Nat) (uTab : Nat -> Int)
    (j1 j2 j3 : Nat) (h1 : j1 < 169) (h2 : j2 < 169) (h3 : j3 < 169)
    (h12 : j1 < j2) (h23 : j2 < j3)
    (huM : uMask = colMask j1 ^^^ colMask j2 ^^^ colMask j3)
    (hcoef : ∀ k < 171, uTab k = uCoefCalc uMask k) :
    (∑ k ∈ D0, (uTab k : Real) * Y0 d k) =
      (deltaVal : Real) * sc0 d (D0.filter fun x => fVal x ∈ cut0 ({j1, j2, j3} : Finset Nat)) := by
  let U := D0.filter fun x => fVal x ∈ cut0 ({j1, j2, j3} : Finset Nat)
  have hUbit : ∀ x < 171, uMask.testBit x = decide (x ∈ U) := by
    intro x hx; rw [huM]
    have hc := cut0_mask_triple j1 j2 j3 x h1 h2 h3 (by omega) (by omega) (by omega) hx
    simp only [U, mem_filter, D0, mem_range, hx, true_and]
    cases hb : (colMask j1 ^^^ colMask j2 ^^^ colMask j3).testBit x <;> simp_all
  have huc : ∀ k ∈ D0, uTab k = ∑ x ∈ D0, (if x ∈ U then (-1 : Int) else 1) * adjVal x k := by
    intro k hk
    rw [hcoef k (mem_range.mp hk)]
    unfold uCoefCalc
    simp only [mem_range.mp hk, ite_true]
    have hl : ∀ n acc, uCoefCalc.loop uMask k n acc =
        acc + ∑ x ∈ Finset.range n, (if uMask.testBit x then (-1 : Int) else 1) * adjVal x k := by
      intro n
      induction n with
      | zero => intro acc; simp [uCoefCalc.loop]
      | succ m ih => intro acc; simp only [uCoefCalc.loop, sum_range_succ, ih]; ring
    rw [hl 171 0, zero_add]
    refine sum_congr rfl fun x hx => ?_
    rw [hUbit x (mem_range.mp hx)]
    by_cases h : x ∈ U <;> simp [h]
  calc
    ∑ k ∈ D0, (uTab k : Real) * Y0 d k
      = ∑ k ∈ D0, ((∑ x ∈ D0, (if x ∈ U then (-1 : Int) else 1) * adjVal x k : Int) : Real) * Y0 d k := by
          refine sum_congr rfl fun k hk => by rw [huc k hk]
    _ = ∑ x ∈ D0, (if x ∈ U then (-1 : Real) else 1) * (∑ k ∈ D0, (adjVal x k : Real) * Y0 d k) := by
          simp_rw [Int.cast_sum, sum_mul, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun x _ => sum_congr rfl fun k _ => ?_
          split_ifs <;> push_cast <;> ring
    _ = ∑ x ∈ D0, (if x ∈ U then (-1 : Real) else 1) * ((deltaVal : Real) * d x) := by
          refine sum_congr rfl fun x hx => by rw [adj_mul_Y0 d x (mem_range.mp hx)]
    _ = (deltaVal : Real) * sc0 d U := by
          unfold sc0; rw [mul_sum]
          refine sum_congr rfl fun x _ => by split_ifs <;> ring

set_option maxHeartbeats 800000 in
private lemma works_triple_gen (j1 j2 j3 : Nat) (h1 : j1 < 169) (h2 : j2 < 169) (h3 : j3 < 169)
    (h12 : j1 < j2) (h23 : j2 < j3)
    (uMask : Nat) (uTab : Nat -> Int)
    (huM : uMask = colMask j1 ^^^ colMask j2 ^^^ colMask j3)
    (hu_lt : uMask < 2 ^ 171)
    (hcoef : ∀ k < 171, uTab k = uCoefCalc uMask k)
    (htail : ∀ k, 171 ≤ k -> k < 175 -> uTab k = 0)
    (hmonoR : checkReplMono03 uMask = true)
    (hmono60 : let mr := rowMask 60; let inter := mr &&& uMask
      ((inter == 0) || (inter == mr)) && (mr != 0) && (uMask != mr) &&
      (uMask != (full171 ^^^ mr)) && (inter != uMask) = true)
    (hexc : checkExc60 uTab = true)
    (hc4_all : ∀ i < 175, checkC4Fast uTab i = true) :
    ∀ e ∈ I0, ∀ w v : Nat -> Real, (∀ i ∈ D0, 0 < w i) -> (∀ i ∈ D0, 0 < v i) ->
      (∀ i ∈ I0.erase e, sc0 w (b0 i) ^ 2 = sc0 v (b0 i) ^ 2) ->
      sc0 w (D0.filter fun x => fVal x ∈ cut0 ({j1, j2, j3} : Finset Nat)) ^ 2 =
        sc0 v (D0.filter fun x => fVal x ∈ cut0 ({j1, j2, j3} : Finset Nat)) ^ 2 ->
      ∀ i ∈ D0, w i = v i := by
  intro e heI w v hw hv hagree hUeq
  let U := D0.filter fun x => fVal x ∈ cut0 ({j1, j2, j3} : Finset Nat)
  let d (x : Nat) : Real := w x - v x
  let m (x : Nat) : Real := w x + v x
  have hmPos : ∀ x ∈ D0, 0 < m x := fun x hx => add_pos (hw x hx) (hv x hx)
  have hsc_d : ∀ S, sc0 w S - sc0 v S = sc0 d S := fun S => by
    unfold sc0 d; rw [← sum_sub_distrib]; refine sum_congr rfl fun x _ => by split_ifs <;> ring
  have hsc_m : ∀ S, sc0 w S + sc0 v S = sc0 m S := fun S => by
    unfold sc0 m; rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => by split_ifs <;> ring
  have hsq_or : ∀ S, sc0 w S ^ 2 = sc0 v S ^ 2 -> sc0 d S = 0 ∨ sc0 m S = 0 := fun S h => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | hn
    · exact Or.inl (by linarith [hsc_d S])
    · exact Or.inr (by linarith [hsc_m S])
  let T : Finset Nat := (I0.erase e).filter (fun i => Y0 d i ≠ 0)
  have hTm : ∀ i ∈ T, sc0 m (b0 i) = 0 := fun i hi =>
    (hsq_or (b0 i) (hagree i (mem_filter.mp hi).1)).resolve_left (mem_filter.mp hi).2
  have houtside : ∀ i ∈ I0, i ≠ e -> i ∉ T -> Y0 d i = 0 := fun i hi hne hnot => by
    by_contra hnz; exact hnot (mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hi⟩, hnz⟩)
  have hUbit : ∀ x < 171, uMask.testBit x = decide (x ∈ U) := by
    intro x hx; rw [huM]
    have hc := cut0_mask_triple j1 j2 j3 x h1 h2 h3 (by omega) (by omega) (by omega) hx
    simp only [U, mem_filter, D0, mem_range, hx, true_and]
    cases hb : (colMask j1 ^^^ colMask j2 ^^^ colMask j3).testBit x <;> simp_all
  have hrm_lt : ∀ t < 175, rowMask t < 2 ^ 171 := by
    have hrm : rangeAll 175 (fun s => rowMask s < 2 ^ 171) = true := by decide +kernel
    intro t ht; simpa using (rangeAll_eq_true_iff 175 _).mp hrm t ht
  have hlt_r : ∀ t < 175, ∀ x, 171 ≤ x -> (rowMask t).testBit x = false := fun t ht x hx =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (hrm_lt t ht) (Nat.pow_le_pow_right (by decide) hx))
  have hlt_u : ∀ x, 171 ≤ x -> uMask.testBit x = false := fun x hx =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hu_lt (Nat.pow_le_pow_right (by decide) hx))
  have hrow_mono_to_dU0 : ∀ r : Nat, r ∈ T ->
      ((rowMask r &&& uMask == 0) || (rowMask r &&& uMask == rowMask r)) && (rowMask r != 0) &&
      (uMask != rowMask r) && (uMask != (full171 ^^^ rowMask r)) &&
      (rowMask r &&& uMask != uMask) = true ->
      sc0 d U = 0 := by
    intro r hrT hm_chk
    have hrI : r < 175 := mem_range.mp (mem_erase.mp (mem_filter.mp hrT).1).2
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hm_chk
    obtain ⟨⟨⟨⟨hor, _⟩, hUne⟩, hUcn⟩, _⟩ := hm_chk
    have hRbit : ∀ x < 171, (rowMask r).testBit x = decide (x ∈ b0 r) := by
      intro x hx; have := b0_mem_iff_rowMask r x hrI hx; cases hb : (rowMask r).testBit x <;> simp_all
    have hmU_ne : sc0 m U ≠ 0 := by
      intro h0
      have hsr := (sc0_eq_zero_iff_sum_eq m (b0 r) (b0_subset_D0 r)).mp (hTm r hrT)
      have hsU := (sc0_eq_zero_iff_sum_eq m U (filter_subset _ _)).mp h0
      rcases hor with hdisj | hsub
      · have hD : Disjoint (b0 r) U := by
          rw [disjoint_iff_inter_eq_empty]; ext x; simp only [mem_inter, notMem_empty, iff_false, not_and]
          intro hxr hxU
          have hxlt := mem_range.mp (b0_subset_D0 r hxr)
          have := congrArg (fun n => n.testBit x) hdisj
          rw [Nat.testBit_and, hRbit x hxlt, hUbit x hxlt, Nat.zero_testBit] at this
          simp [hxr, hxU] at this
        have hsub' : b0 r ⊆ D0 \ U := fun x hx => mem_sdiff.mpr ⟨b0_subset_D0 r hx, Finset.disjoint_left.mp hD hx⟩
        have hsd_sum : ∑ x ∈ D0 \ U, m x = ∑ x ∈ U, m x := by
          have hs := sum_sdiff (filter_subset (fun x => fVal x ∈ cut0 ({j1, j2, j3} : Finset Nat)) D0) (f := m)
          linarith
        have hdiff0 : ∑ x ∈ (D0 \ U) \ b0 r, m x = 0 := by
          have hs := sum_sdiff hsub' (f := m); linarith
        have hemp : (D0 \ U) \ b0 r = ∅ := by
          by_contra hne'
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne'
          have := lt_of_lt_of_le (hmPos x (mem_sdiff.mp (mem_sdiff.mp hx).1).1)
            (single_le_sum (fun z hz => (hmPos z (mem_sdiff.mp (mem_sdiff.mp hz).1).1).le) hx)
          linarith
        have heq : b0 r = D0 \ U := subset_antisymm hsub' (sdiff_eq_empty_iff_subset.mp hemp)
        apply hUcn; apply Nat.eq_of_testBit_eq; intro x
        by_cases hx : x < 171
        · unfold full171
          rw [Nat.testBit_xor, show (1 <<< 171) - 1 = 2 ^ 171 - 1 by simp [Nat.shiftLeft_eq],
              Nat.testBit_two_pow_sub_one, hRbit x hx, hUbit x hx, heq]
          simp only [hx, decide_true, Bool.true_xor, mem_sdiff, D0, mem_range, true_and]
          by_cases hxU : x ∈ U <;> simp [hxU]
        · unfold full171
          rw [Nat.testBit_xor, show (1 <<< 171) - 1 = 2 ^ 171 - 1 by simp [Nat.shiftLeft_eq],
              Nat.testBit_two_pow_sub_one, hlt_r r hrI x (by omega), hlt_u x (by omega)]
          simp [hx]
      · have hsub' : b0 r ⊆ U := fun x hx => by
          have hxlt := mem_range.mp (b0_subset_D0 r hx)
          have := congrArg (fun n => n.testBit x) hsub
          rw [Nat.testBit_and, hRbit x hxlt, hUbit x hxlt] at this
          simp [hx] at this; exact this
        have hdiff0 : ∑ x ∈ U \ b0 r, m x = 0 := by
          have hs := sum_sdiff hsub' (f := m); linarith
        have hemp : U \ b0 r = ∅ := by
          by_contra hne'
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne'
          have := lt_of_lt_of_le (hmPos x (filter_subset _ _ (mem_sdiff.mp hx).1))
            (single_le_sum (fun z hz => (hmPos z (filter_subset _ _ (mem_sdiff.mp hz).1)).le) hx)
          linarith
        have heq : b0 r = U := subset_antisymm hsub' (sdiff_eq_empty_iff_subset.mp hemp)
        apply hUne; apply Nat.eq_of_testBit_eq; intro x
        by_cases hx : x < 171
        · rw [hUbit x hx, hRbit x hx, heq]
        · rw [hlt_u x (by omega), hlt_r r hrI x (by omega)]
    exact (hsq_or U hUeq).resolve_right hmU_ne
  -- Strict positivity of m forces T to be a clique in adjG!
  have hTclique : ∀ i ∈ T, ∀ j ∈ T, i ≠ j -> (adjG i).testBit j = true := by
    intro i hi j hj hne
    have hiI : i < 175 := mem_range.mp (mem_erase.mp (mem_filter.mp hi).1).2
    have hjI : j < 175 := mem_range.mp (mem_erase.mp (mem_filter.mp hj).1).2
    rw [adjG_testBit_iff i j hiI hjI]
    refine ⟨hne.symm, ?_, ?_, ?_⟩
    · by_contra hd; rw [Finset.not_nonempty_iff_eq_empty] at hd
      have hdisj : Disjoint (b0 i) (b0 j) := disjoint_iff_inter_eq_empty.mpr hd
      have h1 := (sc0_eq_zero_iff_sum_eq m (b0 i) (b0_subset_D0 i)).mp (hTm i hi)
      have h2 := (sc0_eq_zero_iff_sum_eq m (b0 j) (b0_subset_D0 j)).mp (hTm j hj)
      have hnf : rangeAll 175 (fun a => rangeAll 175 (fun b => (rowMask a ||| rowMask b) != full171)) = true := by
        decide +kernel
      have hne_full : (rowMask i ||| rowMask j) ≠ full171 :=
        by simpa [bne_iff_ne] using (rangeAll_eq_true_iff 175 _).mp ((rangeAll_eq_true_iff 175 _).mp hnf i hiI) j hjI
      have hdiff_ne : (D0 \ (b0 i ∪ b0 j)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
        apply hne_full; apply Nat.eq_of_testBit_eq; intro x
        by_cases hx : x < 171
        · have hxU := hemp (mem_range.mpr hx)
          rw [Nat.testBit_or, show full171.testBit x = true by
            unfold full171; rw [show (1 <<< 171) - 1 = 2 ^ 171 - 1 by simp [Nat.shiftLeft_eq],
              Nat.testBit_two_pow_sub_one]; simp [hx]]
          rcases mem_union.mp hxU with hxi | hxj
          · rw [(b0_mem_iff_rowMask i x hiI hx).mp hxi]; rfl
          · rw [(b0_mem_iff_rowMask j x hjI hx).mp hxj]; simp
        · have h171 : 2 ^ 171 ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hx)
          rw [Nat.testBit_or, Nat.testBit_lt_two_pow (lt_of_lt_of_le (hrm_lt i hiI) h171),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (hrm_lt j hjI) h171)]
          unfold full171; rw [show (1 <<< 171) - 1 = 2 ^ 171 - 1 by simp [Nat.shiftLeft_eq],
            Nat.testBit_two_pow_sub_one]; simp [hx]
      obtain ⟨z, hz⟩ := hdiff_ne
      have hzD : z ∈ D0 := (mem_sdiff.mp hz).1
      have hsubU : b0 i ∪ b0 j ⊆ D0 := union_subset (b0_subset_D0 i) (b0_subset_D0 j)
      have hs := sum_sdiff hsubU (f := m)
      have hle_z : m z ≤ ∑ x ∈ D0 \ (b0 i ∪ b0 j), m x := by
        have := sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hz)
          (fun x hx _ => (hmPos x (mem_sdiff.mp hx).1).le)
        simpa using this
      rw [sum_union hdisj] at hs
      linarith [hmPos z hzD]
    · intro hsub
      have h1 := (sc0_eq_zero_iff_sum_eq m (b0 i) (b0_subset_D0 i)).mp (hTm i hi)
      have h2 := (sc0_eq_zero_iff_sum_eq m (b0 j) (b0_subset_D0 j)).mp (hTm j hj)
      have hdiff0 : ∑ x ∈ b0 j \ b0 i, m x = 0 := by have hs := sum_sdiff hsub (f := m); linarith
      have hemp : b0 j \ b0 i = ∅ := by
        by_contra hne'; obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne'
        have := lt_of_lt_of_le (hmPos x (b0_subset_D0 j (mem_sdiff.mp hx).1))
          (single_le_sum (fun z hz => (hmPos z (b0_subset_D0 j (mem_sdiff.mp hz).1)).le) hx)
        linarith
      have heq : b0 i = b0 j := subset_antisymm hsub (sdiff_eq_empty_iff_subset.mp hemp)
      have hmeq : rowMask i = rowMask j := by
        apply Nat.eq_of_testBit_eq; intro x
        by_cases hx : x < 171
        · have h1' := b0_mem_iff_rowMask i x hiI hx; have h2' := b0_mem_iff_rowMask j x hjI hx; rw [heq] at h1'
          cases ha : (rowMask i).testBit x <;> cases hb : (rowMask j).testBit x <;> simp_all
        · rw [hlt_r i hiI x (by omega), hlt_r j hjI x (by omega)]
      have hdist : rangeAll 175 (fun a => rangeAll 175 (fun b => a == b || rowMask a != rowMask b)) = true := by decide +kernel
      have hdij := (rangeAll_eq_true_iff 175 _).mp ((rangeAll_eq_true_iff 175 _).mp hdist i hiI) j hjI
      simp [hne, hmeq] at hdij
    · intro hsub
      have h1 := (sc0_eq_zero_iff_sum_eq m (b0 i) (b0_subset_D0 i)).mp (hTm i hi)
      have h2 := (sc0_eq_zero_iff_sum_eq m (b0 j) (b0_subset_D0 j)).mp (hTm j hj)
      have hdiff0 : ∑ x ∈ b0 i \ b0 j, m x = 0 := by have hs := sum_sdiff hsub (f := m); linarith
      have hemp : b0 i \ b0 j = ∅ := by
        by_contra hne'; obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne'
        have := lt_of_lt_of_le (hmPos x (b0_subset_D0 i (mem_sdiff.mp hx).1))
          (single_le_sum (fun z hz => (hmPos z (b0_subset_D0 i (mem_sdiff.mp hz).1)).le) hx)
        linarith
      have heq : b0 i = b0 j := subset_antisymm (sdiff_eq_empty_iff_subset.mp hemp) hsub
      have hmeq : rowMask i = rowMask j := by
        apply Nat.eq_of_testBit_eq; intro x
        by_cases hx : x < 171
        · have h1' := b0_mem_iff_rowMask i x hiI hx; have h2' := b0_mem_iff_rowMask j x hjI hx; rw [heq] at h1'
          cases ha : (rowMask i).testBit x <;> cases hb : (rowMask j).testBit x <;> simp_all
        · rw [hlt_r i hiI x (by omega), hlt_r j hjI x (by omega)]
      have hdist : rangeAll 175 (fun a => rangeAll 175 (fun b => a == b || rowMask a != rowMask b)) = true := by decide +kernel
      have hdij := (rangeAll_eq_true_iff 175 _).mp ((rangeAll_eq_true_iff 175 _).mp hdist i hiI) j hjI
      simp [hne, hmeq] at hdij
  have hKeq : ∀ (S : Finset Nat), (insert e T) ⊆ S -> S ⊆ I0 -> ∀ r < 4,
      ∑ k ∈ S, (kVal r k : Real) * Y0 d k = 0 := by
    intro S hTS hSI r hr
    have := k_mul_Y0 d r hr
    rw [← sum_subset hSI (fun k hk hnot => by
      rw [houtside k hk (fun h => hnot (hTS (h ▸ mem_insert_self ..)))
          (fun h => hnot (hTS (mem_insert_of_mem h))), mul_zero])] at this
    exact this
  have hUeq_sum : ∀ (S : Finset Nat), (insert e T) ⊆ S -> S ⊆ I0 -> sc0 d U = 0 ->
      ∑ k ∈ S, (uTab k : Real) * Y0 d k = 0 := by
    intro S hTS hSI hdU0
    have hU0 := uCoef_mul_Y0_gen d uMask uTab j1 j2 j3 h1 h2 h3 h12 h23 huM hcoef
    rw [hdU0, mul_zero] at hU0
    have heq1 : ∑ x ∈ S ∩ D0, (uTab x : Real) * Y0 d x = ∑ x ∈ D0, (uTab x : Real) * Y0 d x :=
      sum_subset inter_subset_right fun c hc hnot => by
        have hcI : c ∈ I0 := mem_range.mpr (by have := mem_range.mp hc; omega)
        have hce : c ≠ e := fun h => hnot (mem_inter.mpr ⟨hTS (h ▸ mem_insert_self ..), hc⟩)
        have hnT : c ∉ T := fun h => hnot (mem_inter.mpr ⟨hTS (mem_insert_of_mem h), hc⟩)
        rw [houtside c hcI hce hnT, mul_zero]
    have heq2 : ∑ x ∈ S ∩ D0, (uTab x : Real) * Y0 d x = ∑ x ∈ S, (uTab x : Real) * Y0 d x :=
      sum_subset inter_subset_left fun c hc hnot => by
        have hge : 171 ≤ c := by by_contra hlt; push Not at hlt; exact hnot (mem_inter.mpr ⟨hc, mem_range.mpr hlt⟩)
        rw [htail c hge (mem_range.mp (hSI hc))]; simp
    rw [← heq1, heq2] at hU0; exact hU0
  have hc3_all : ∀ i < 175, checkC3Fast i = true := by
    intro i hi
    by_cases h : i < 28
    · interval_cases i
      exacts [h_c3_b0, h_c3_b1, h_c3_b2, h_c3_b3, h_c3_b4, h_c3_b5, h_c3_b6, h_c3_b7, h_c3_b8, h_c3_b9,
        h_c3_b10, h_c3_b11, h_c3_b12, h_c3_b13, h_c3_b14, h_c3_b15, h_c3_b16, h_c3_b17, h_c3_b18, h_c3_b19,
        h_c3_b20, h_c3_b21, h_c3_b22, h_c3_b23, h_c3_b24, h_c3_b25, h_c3_b26, h_c3_b27]
    · by_cases h0 : i < 43; · exact (rangeSliceAll_eq_true_iff 28 15 _).mp h_c3_s0 i (by omega) (by omega)
      by_cases h1 : i < 58; · exact (rangeSliceAll_eq_true_iff 43 15 _).mp h_c3_s1 i (by omega) (by omega)
      by_cases h2 : i < 73; · exact (rangeSliceAll_eq_true_iff 58 15 _).mp h_c3_s2 i (by omega) (by omega)
      by_cases h3 : i < 88; · exact (rangeSliceAll_eq_true_iff 73 15 _).mp h_c3_s3 i (by omega) (by omega)
      by_cases h4 : i < 103; · exact (rangeSliceAll_eq_true_iff 88 15 _).mp h_c3_s4 i (by omega) (by omega)
      by_cases h5 : i < 118; · exact (rangeSliceAll_eq_true_iff 103 15 _).mp h_c3_s5 i (by omega) (by omega)
      by_cases h6 : i < 133; · exact (rangeSliceAll_eq_true_iff 118 15 _).mp h_c3_s6 i (by omega) (by omega)
      by_cases h7 : i < 148; · exact (rangeSliceAll_eq_true_iff 133 15 _).mp h_c3_s7 i (by omega) (by omega)
      by_cases h8 : i < 163; · exact (rangeSliceAll_eq_true_iff 148 15 _).mp h_c3_s8 i (by omega) (by omega)
      exact (rangeSliceAll_eq_true_iff 163 12 _).mp h_c3_s9 i (by omega) (by omega)
  have hc2_all : ∀ i < 175, checkC2For i = true := by
    intro i hi
    by_cases h0 : i < 44; · exact (rangeSliceAll_eq_true_iff 0 44 _).mp h_c2_0 i (by omega) (by omega)
    by_cases h1 : i < 88; · exact (rangeSliceAll_eq_true_iff 44 44 _).mp h_c2_1 i (by omega) (by omega)
    by_cases h2 : i < 132; · exact (rangeSliceAll_eq_true_iff 88 44 _).mp h_c2_2 i (by omega) (by omega)
    exact (rangeSliceAll_eq_true_iff 132 43 _).mp h_c2_3 i (by omega) (by omega)
  have hno5_all : ∀ i < 175, checkNo5AndRepl i = true := by
    intro i hi
    by_cases h0 : i < 44; · exact (rangeSliceAll_eq_true_iff 0 44 _).mp h_no5_0 i (by omega) (by omega)
    by_cases h1 : i < 88; · exact (rangeSliceAll_eq_true_iff 44 44 _).mp h_no5_1 i (by omega) (by omega)
    by_cases h2 : i < 132; · exact (rangeSliceAll_eq_true_iff 88 44 _).mp h_no5_2 i (by omega) (by omega)
    exact (rangeSliceAll_eq_true_iff 132 43 _).mp h_no5_3 i (by omega) (by omega)
  have hdot3_get : ∀ (w0 w1 w2 w3 i j k e' : Nat), e' < 175 -> e' ≠ i -> e' ≠ j -> e' ≠ k ->
      ¬ (i = 60 ∧ j = 121 ∧ k = 143 ∧ e' = 85) ->
      checkC3DotAll w0 w1 w2 w3 i j k kColsList = true ->
      (w0 * kModTab0 e' + w1 * kModTab1 e' + w2 * kModTab2 e' + w3 * kModTab3 e') % qmodVal ≠ 0 := by
    intro w0 w1 w2 w3 i j k e' he' hni hnj hnk hne hd
    have hmem : (e', kModTab0 e', kModTab1 e', kModTab2 e', kModTab3 e') ∈ kColsList :=
      List.mem_map.mpr ⟨e', List.mem_range.mpr he', rfl⟩
    have hgo : ∀ (l : List (Nat × Nat × Nat × Nat × Nat)),
        checkC3DotAll w0 w1 w2 w3 i j k l = true ->
        (e', kModTab0 e', kModTab1 e', kModTab2 e', kModTab3 e') ∈ l ->
        (w0 * kModTab0 e' + w1 * kModTab1 e' + w2 * kModTab2 e' + w3 * kModTab3 e') % qmodVal ≠ 0 := by
      intro l; induction l with
      | nil => intro _ hm; simp at hm
      | cons hd' tl ih =>
        intro hc hm
        rcases hd' with ⟨a, a0, a1, a2, a3⟩
        unfold checkC3DotAll at hc
        rcases List.mem_cons.mp hm with heq | htl
        · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
          rcases Prod.mk.inj heq2 with ⟨rfl, heq3⟩
          rcases Prod.mk.inj heq3 with ⟨rfl, heq4⟩
          rcases Prod.mk.inj heq4 with ⟨rfl, rfl⟩
          have hf1 : (e' == i || e' == j || e' == k) = false := by
            simp [hni, hnj, hnk]
          have hf2 : (i == 60 && j == 121 && k == 143 && e' == 85) = false := by
            cases hb : (i == 60 && j == 121 && k == 143 && e' == 85) <;> simp_all
          simp only [hf1, hf2, Bool.false_eq_true, ite_false] at hc
          split_ifs at hc with hnz
          · exact by simpa [bne_iff_ne] using hnz
        · split_ifs at hc <;> exact ih hc htl
    exact hgo kColsList hd hmem
  have hdot4_get : ∀ (w0 w1 w2 w3 w4 i j k l e' : Nat), e' < 175 -> e' ≠ i -> e' ≠ j -> e' ≠ k -> e' ≠ l ->
      checkC4DotAll w0 w1 w2 w3 w4 i j k l ((List.range 175).map (fun x => (x, kModTab0 x, kModTab1 x, kModTab2 x, kModTab3 x, intToMod (uTab x)))) = true ->
      (w0 * kModTab0 e' + w1 * kModTab1 e' + w2 * kModTab2 e' + w3 * kModTab3 e' + w4 * intToMod (uTab e')) % qmodVal ≠ 0 := by
    intro w0 w1 w2 w3 w4 i j k l e' he' hni hnj hnk hnl hd
    have hmem : (e', kModTab0 e', kModTab1 e', kModTab2 e', kModTab3 e', intToMod (uTab e')) ∈
        (List.range 175).map (fun x => (x, kModTab0 x, kModTab1 x, kModTab2 x, kModTab3 x, intToMod (uTab x))) :=
      List.mem_map.mpr ⟨e', List.mem_range.mpr he', rfl⟩
    have hgo : ∀ (xs : List (Nat × Nat × Nat × Nat × Nat × Nat)),
        checkC4DotAll w0 w1 w2 w3 w4 i j k l xs = true ->
        (e', kModTab0 e', kModTab1 e', kModTab2 e', kModTab3 e', intToMod (uTab e')) ∈ xs ->
        (w0 * kModTab0 e' + w1 * kModTab1 e' + w2 * kModTab2 e' + w3 * kModTab3 e' + w4 * intToMod (uTab e')) % qmodVal ≠ 0 := by
      intro xs; induction xs with
      | nil => intro _ hm; simp at hm
      | cons hd' tl ih =>
        intro hc hm
        rcases hd' with ⟨a, a0, a1, a2, a3, a4⟩
        unfold checkC4DotAll at hc
        rcases List.mem_cons.mp hm with heq | htl
        · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
          rcases Prod.mk.inj heq2 with ⟨rfl, heq3⟩
          rcases Prod.mk.inj heq3 with ⟨rfl, heq4⟩
          rcases Prod.mk.inj heq4 with ⟨rfl, heq5⟩
          rcases Prod.mk.inj heq5 with ⟨rfl, rfl⟩
          have hf1 : (e' == i || e' == j || e' == k || e' == l) = false := by simp [hni, hnj, hnk, hnl]
          simp only [hf1, Bool.false_eq_true, ite_false] at hc
          split_ifs at hc with hnz
          · exact by simpa [bne_iff_ne] using hnz
        · split_ifs at hc <;> exact ih hc htl
    exact hgo _ hd hmem
  let L := T.sort (· ≤ ·)
  have hLmem : ∀ x, x ∈ L ↔ x ∈ T := fun x => Finset.mem_sort _
  have hLpw : L.Pairwise (· < ·) := by
    have h1 : L.Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
    have h2 : L.Nodup := Finset.sort_nodup _ _
    exact List.pairwise_iff_getElem.mpr fun a b ha hb hab =>
      lt_of_le_of_ne ((List.pairwise_iff_getElem.mp h1) a b ha hb hab)
        (fun he => absurd he ((List.pairwise_iff_getElem.mp h2) a b ha hb hab))
  have hYall0 : Y0 d e = 0 ∧ ∀ z ∈ T, Y0 d z = 0 := by
    match hL : L with
    | [] =>
      have hTe : T = ∅ := by ext x; rw [← hLmem]; simp
      have he0 : Y0 d e = 0 := by
        have hk : ∀ r < 4, (kVal r e : Real) * Y0 d e = 0 := fun r hr => by
          simpa [hTe] using hKeq {e} (by simp [hTe]) (by intro z hz; simp at hz; rwa [hz]) r hr
        have hc0e := (rangeAll_eq_true_iff 175 _).mp h_c0 e (mem_range.mp heI)
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hc0e
        have hnz : ∀ r < 4, kMod r e ≠ 0 -> (kVal r e : Real) ≠ 0 := fun r _ hm hz => by
          have : kVal r e = 0 := by exact_mod_cast hz
          exact hm (by simp [kMod, intToMod, this])
        rcases hc0e with ((h | h) | h) | h
        · exact (mul_eq_zero.mp (hk 0 (by decide))).resolve_left (hnz 0 (by decide) h)
        · exact (mul_eq_zero.mp (hk 1 (by decide))).resolve_left (hnz 1 (by decide) h)
        · exact (mul_eq_zero.mp (hk 2 (by decide))).resolve_left (hnz 2 (by decide) h)
        · exact (mul_eq_zero.mp (hk 3 (by decide))).resolve_left (hnz 3 (by decide) h)
      exact ⟨he0, fun z hz => by rw [hTe] at hz; simp at hz⟩
    | [i] =>
      have hiT : i ∈ T := (hLmem i).mp (by simp)
      have hTe : T = {i} := by ext x; rw [← hLmem]; simp
      have ⟨hie, hiI⟩ := mem_erase.mp (mem_filter.mp hiT).1
      have hk : ∀ r < 4, (kVal r i : Real) * Y0 d i + (kVal r e : Real) * Y0 d e = 0 := fun r hr => by
        have := hKeq {i, e} (by intro z hz; simp only [hTe, mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp)
          (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption) r hr
        rwa [sum_pair hie] at this
      have hc1_pair : ∀ a b : Nat, a < b -> b < 175 ->
          (det2Mod (kMod 0 a) (kMod 0 b) (kMod 1 a) (kMod 1 b) != 0) ||
          (det2Mod (kMod 0 a) (kMod 0 b) (kMod 2 a) (kMod 2 b) != 0) ||
          (det2Mod (kMod 0 a) (kMod 0 b) (kMod 3 a) (kMod 3 b) != 0) ||
          (det2Mod (kMod 1 a) (kMod 1 b) (kMod 2 a) (kMod 2 b) != 0) ||
          (det2Mod (kMod 1 a) (kMod 1 b) (kMod 3 a) (kMod 3 b) != 0) ||
          (det2Mod (kMod 2 a) (kMod 2 b) (kMod 3 a) (kMod 3 b) != 0) = true := fun a b hab hb =>
        (rangeSliceAll_eq_true_iff (a + 1) (175 - (a + 1)) _).mp ((rangeAll_eq_true_iff 175 _).mp h_c1 a (by omega)) b (by omega) (by omega)
      have hsolve : ∀ a b : Nat, a < b -> b < 175 ->
          (∀ r < 4, (kVal r a : Real) * Y0 d a + (kVal r b : Real) * Y0 d b = 0) ->
          Y0 d a = 0 ∧ Y0 d b = 0 := by
        intro a b hab hb hkab
        have hp := hc1_pair a b hab hb
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hp
        rcases hp with (((((h | h) | h) | h) | h) | h)
        · exact det2Mod_sound 0 1 a b h _ _ (hkab 0 (by decide)) (hkab 1 (by decide))
        · exact det2Mod_sound 0 2 a b h _ _ (hkab 0 (by decide)) (hkab 2 (by decide))
        · exact det2Mod_sound 0 3 a b h _ _ (hkab 0 (by decide)) (hkab 3 (by decide))
        · exact det2Mod_sound 1 2 a b h _ _ (hkab 1 (by decide)) (hkab 2 (by decide))
        · exact det2Mod_sound 1 3 a b h _ _ (hkab 1 (by decide)) (hkab 3 (by decide))
        · exact det2Mod_sound 2 3 a b h _ _ (hkab 2 (by decide)) (hkab 3 (by decide))
      have hpair : Y0 d i = 0 ∧ Y0 d e = 0 := by
        rcases lt_or_gt_of_ne hie with hlt | hgt
        · exact hsolve i e hlt (mem_range.mp heI) hk
        · have := hsolve e i hgt (mem_range.mp hiI) (fun r hr => by linarith [hk r hr])
          exact ⟨this.2, this.1⟩
      exact ⟨hpair.2, fun z hz => by rw [hTe, mem_singleton] at hz; subst hz; exact hpair.1⟩
    | [i, j] =>
      have hiT : i ∈ T := (hLmem i).mp (by simp)
      have hjT : j ∈ T := (hLmem j).mp (by simp)
      have hij : i < j := (List.pairwise_cons.mp hLpw).1 j (by simp)
      have hTe : T = {i, j} := by ext x; rw [← hLmem]; simp
      have ⟨hie, hiI⟩ := mem_erase.mp (mem_filter.mp hiT).1
      have ⟨hje, hjI⟩ := mem_erase.mp (mem_filter.mp hjT).1
      have hc2i := hc2_all i (mem_range.mp hiI)
      unfold checkC2For at hc2i
      have hjmem : j ∈ bitsAbove (adjG i) (i + 1) :=
        (mem_bitsAbove_iff _ _ _ (mem_range.mp hjI)).mpr ⟨by omega, hTclique i hiT j hjT (ne_of_lt hij)⟩
      have hpe := (rangeAll_eq_true_iff 175 _).mp (List.all_eq_true.mp hc2i j hjmem) e (mem_range.mp heI)
      have hneij : (e == i || e == j) = false := by simp [Ne.symm hie, Ne.symm hje]
      simp only [hneij, Bool.false_eq_true, ite_false] at hpe
      have hk : ∀ r < 4, (kVal r i : Real) * Y0 d i + (kVal r j : Real) * Y0 d j + (kVal r e : Real) * Y0 d e = 0 := fun r hr => by
        have := hKeq {i, j, e} (by intro z hz; simp only [hTe, mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp)
          (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption) r hr
        rw [sum_insert (by simp [ne_of_lt hij, hie]), sum_insert (by simp [hje]), sum_singleton] at this; linarith
      have htri : Y0 d i = 0 ∧ Y0 d j = 0 ∧ Y0 d e = 0 := by
        have hbr : ∀ t : Nat × Nat × Nat × Nat,
            t.1 < 4 -> t.2.1 < 4 -> t.2.2.1 < 4 -> t.2.2.2 < 4 ->
            ((det3Mod (kMod t.1 i) (kMod t.1 j) (kMod t.1 e) (kMod t.2.1 i) (kMod t.2.1 j) (kMod t.2.1 e) (kMod t.2.2.1 i) (kMod t.2.2.1 j) (kMod t.2.2.1 e) != 0) ||
             (det3Mod (kMod t.1 i) (kMod t.1 j) (kMod t.1 e) (kMod t.2.1 i) (kMod t.2.1 j) (kMod t.2.1 e) (kMod t.2.2.2 i) (kMod t.2.2.2 j) (kMod t.2.2.2 e) != 0)) = true ->
            Y0 d i = 0 ∧ Y0 d j = 0 ∧ Y0 d e = 0 := fun ⟨r0, r1, s0, s1⟩ hr0 hr1 hs0 hs1 hp => by
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hp
          exact hp.elim
            (fun h => det3Mod_sound r0 r1 s0 i j e h _ _ _ (hk r0 hr0) (hk r1 hr1) (hk s0 hs0))
            (fun h => det3Mod_sound r0 r1 s1 i j e h _ _ _ (hk r0 hr0) (hk r1 hr1) (hk s1 hs1))
        have hlt4 : ∀ t : Nat × Nat × Nat × Nat,
            t ∈ [(0,1,2,3),(0,2,1,3),(0,3,1,2),(1,2,0,3),(1,3,0,2),(2,3,0,1)] ->
            t.1 < 4 ∧ t.2.1 < 4 ∧ t.2.2.1 < 4 ∧ t.2.2.2 < 4 := by decide
        let a0 := kMod 0 i; let b0 := kMod 0 j
        let a1 := kMod 1 i; let b1 := kMod 1 j
        let a2 := kMod 2 i; let b2 := kMod 2 j
        let a3 := kMod 3 i; let b3 := kMod 3 j
        let chosen : Nat × Nat × Nat × Nat :=
          if det2Mod a0 b0 a1 b1 != 0 then (0, 1, 2, 3)
          else if det2Mod a0 b0 a2 b2 != 0 then (0, 2, 1, 3)
          else if det2Mod a0 b0 a3 b3 != 0 then (0, 3, 1, 2)
          else if det2Mod a1 b1 a2 b2 != 0 then (1, 2, 0, 3)
          else if det2Mod a1 b1 a3 b3 != 0 then (1, 3, 0, 2)
          else (2, 3, 0, 1)
        have htin : chosen ∈ [(0,1,2,3),(0,2,1,3),(0,3,1,2),(1,2,0,3),(1,3,0,2),(2,3,0,1)] := by
          dsimp only [chosen]; split_ifs <;> simp
        obtain ⟨h1, h2, h3, h4⟩ := hlt4 chosen htin
        exact hbr chosen h1 h2 h3 h4 hpe
      exact ⟨htri.2.2, fun z hz => by
        rw [hTe] at hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> [exact htri.1; exact htri.2.1]⟩
    | [i, j, k] =>
      have hiT : i ∈ T := (hLmem i).mp (by simp)
      have hjT : j ∈ T := (hLmem j).mp (by simp)
      have hkT : k ∈ T := (hLmem k).mp (by simp)
      have hij : i < j := (List.pairwise_cons.mp hLpw).1 j (by simp)
      have hik : i < k := (List.pairwise_cons.mp hLpw).1 k (by simp)
      have hjk : j < k := (List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2).1 k (by simp)
      have hTe : T = {i, j, k} := by ext x; rw [← hLmem]; simp
      have ⟨hie, hiI⟩ := mem_erase.mp (mem_filter.mp hiT).1
      have ⟨hje, hjI⟩ := mem_erase.mp (mem_filter.mp hjT).1
      have ⟨hke, hkI⟩ := mem_erase.mp (mem_filter.mp hkT).1
      have hk4 : ∀ r < 4, (kVal r i : Real) * Y0 d i + (kVal r j : Real) * Y0 d j +
          (kVal r k : Real) * Y0 d k + (kVal r e : Real) * Y0 d e = 0 := fun r hr => by
        have := hKeq {i, j, k, e}
          (by intro z hz; simp only [hTe, mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl <;> simp)
          (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption) r hr
        rw [sum_insert (by simp [ne_of_lt hij, ne_of_lt hik, hie]),
            sum_insert (by simp [ne_of_lt hjk, hje]),
            sum_insert (by simp [hke]), sum_singleton] at this; linarith
      let cols : Fin 4 -> Nat := ![i, j, k, e]
      let vvec : Fin 4 -> Real := fun c => Y0 d (cols c)
      by_cases hex : i = 60 ∧ j = 121 ∧ k = 143 ∧ e = 85
      · rcases hex with ⟨rfl, rfl, rfl, rfl⟩
        have hdU0 : sc0 d U = 0 := hrow_mono_to_dU0 60 hiT hmono60
        have hU0 := hUeq_sum {60, 121, 143, 85}
          (by intro z hz; simp only [hTe, mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl <;> simp)
          (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> exact mem_range.mpr (by norm_num)) hdU0
        rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton] at hU0
        let A : Fin 4 -> Fin 4 -> Int := fun r c => if r.val < 3 then kVal r.val (cols c) else uTab (cols c)
        have hdet : det4Mod (intToMod (A 0 0)) (intToMod (A 0 1)) (intToMod (A 0 2)) (intToMod (A 0 3))
            (intToMod (A 1 0)) (intToMod (A 1 1)) (intToMod (A 1 2)) (intToMod (A 1 3))
            (intToMod (A 2 0)) (intToMod (A 2 1)) (intToMod (A 2 2)) (intToMod (A 2 3))
            (intToMod (A 3 0)) (intToMod (A 3 1)) (intToMod (A 3 2)) (intToMod (A 3 3)) ≠ 0 := by
          unfold checkExc60 at hexc
          simpa [A, cols, kMod, bne_iff_ne] using hexc
        have hv0 := det4Mod_sound A vvec hdet (fun r => by
          fin_cases r <;> simp [Fin.sum_univ_four, A, cols, vvec]
          · linarith [hk4 0 (by decide)]
          · linarith [hk4 1 (by decide)]
          · linarith [hk4 2 (by decide)]
          · linarith [hU0])
        exact ⟨by simpa [vvec, cols] using hv0 3, fun z hz => by
          rw [hTe] at hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · simpa [vvec, cols] using hv0 0
          · simpa [vvec, cols] using hv0 1
          · simpa [vvec, cols] using hv0 2⟩
      · have hc3i := hc3_all i (mem_range.mp hiI)
        unfold checkC3Fast at hc3i
        have hjmem : j ∈ bitsAbove (adjG i) (i + 1) :=
          (mem_bitsAbove_iff _ _ _ (mem_range.mp hjI)).mpr ⟨by omega, hTclique i hiT j hjT (ne_of_lt hij)⟩
        have hkmem : k ∈ bitsAbove (adjG i &&& adjG j) (j + 1) :=
          (mem_bitsAbove_iff _ _ _ (mem_range.mp hkI)).mpr
            ⟨by omega, by rw [Nat.testBit_and, hTclique i hiT k hkT (ne_of_lt hik), hTclique j hjT k hkT (ne_of_lt hjk)]; rfl⟩
        have hck := List.all_eq_true.mp (List.all_eq_true.mp hc3i j hjmem) k hkmem
        simp only [Bool.and_eq_true] at hck
        have hdot := hdot3_get (c3NullVecF i j k).1 (c3NullVecF i j k).2.1 (c3NullVecF i j k).2.2.1 (c3NullVecF i j k).2.2.2
          i j k e (mem_range.mp heI) (Ne.symm hie) (Ne.symm hje) (Ne.symm hke) hex hck.2
        let A : Fin 4 -> Fin 4 -> Int := fun r c => kVal r.val (cols c)
        have hkt0 : ∀ c < 175, kModTab0 c = intToMod (kVal 0 c) := fun c hc => kModF_eq_kMod 0 c (by decide) hc
        have hkt1 : ∀ c < 175, kModTab1 c = intToMod (kVal 1 c) := fun c hc => kModF_eq_kMod 1 c (by decide) hc
        have hkt2 : ∀ c < 175, kModTab2 c = intToMod (kVal 2 c) := fun c hc => kModF_eq_kMod 2 c (by decide) hc
        have hkt3 : ∀ c < 175, kModTab3 c = intToMod (kVal 3 c) := fun c hc => kModF_eq_kMod 3 c (by decide) hc
        have hdot' : ((c3NullVecF i j k).1 * intToMod (A 0 3) + (c3NullVecF i j k).2.1 * intToMod (A 1 3) +
            (c3NullVecF i j k).2.2.1 * intToMod (A 2 3) + (c3NullVecF i j k).2.2.2 * intToMod (A 3 3)) % qmodVal ≠ 0 := by
          simpa [A, cols, hkt0 e (mem_range.mp heI), hkt1 e (mem_range.mp heI),
            hkt2 e (mem_range.mp heI), hkt3 e (mem_range.mp heI)] using hdot
        have hv0 := det4_cofactor_last_col A vvec _ _ _ _
          (by unfold c3NullVecF; simp [A, cols, hkt1, hkt2, hkt3, mem_range.mp hiI, mem_range.mp hjI, mem_range.mp hkI])
          (by unfold c3NullVecF; simp [A, cols, hkt0, hkt2, hkt3, mem_range.mp hiI, mem_range.mp hjI, mem_range.mp hkI])
          (by unfold c3NullVecF; simp [A, cols, hkt0, hkt1, hkt3, mem_range.mp hiI, mem_range.mp hjI, mem_range.mp hkI])
          (by unfold c3NullVecF; simp [A, cols, hkt0, hkt1, hkt2, mem_range.mp hiI, mem_range.mp hjI, mem_range.mp hkI])
          hdot' (fun r => by
            fin_cases r <;> simp [Fin.sum_univ_four, A, cols, vvec]
            · linarith [hk4 0 (by decide)]
            · linarith [hk4 1 (by decide)]
            · linarith [hk4 2 (by decide)]
            · linarith [hk4 3 (by decide)])
        exact ⟨by simpa [vvec, cols] using hv0 3, fun z hz => by
          rw [hTe] at hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · simpa [vvec, cols] using hv0 0
          · simpa [vvec, cols] using hv0 1
          · simpa [vvec, cols] using hv0 2⟩
    | i :: j :: k :: l :: rest =>
      have hiT : i ∈ T := (hLmem i).mp (by simp)
      have hjT : j ∈ T := (hLmem j).mp (by simp)
      have hkT : k ∈ T := (hLmem k).mp (by simp)
      have hlT : l ∈ T := (hLmem l).mp (by simp)
      have hij : i < j := (List.pairwise_cons.mp hLpw).1 j (by simp)
      have hik : i < k := (List.pairwise_cons.mp hLpw).1 k (by simp)
      have hil : i < l := (List.pairwise_cons.mp hLpw).1 l (by simp)
      have hjk : j < k := (List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2).1 k (by simp)
      have hjl : j < l := (List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2).1 l (by simp)
      have hkl : k < l := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2).2).1 l (by simp)
      have ⟨hie, hiI⟩ := mem_erase.mp (mem_filter.mp hiT).1
      have ⟨hje, hjI⟩ := mem_erase.mp (mem_filter.mp hjT).1
      have ⟨hke, hkI⟩ := mem_erase.mp (mem_filter.mp hkT).1
      have ⟨hle, hlI⟩ := mem_erase.mp (mem_filter.mp hlT).1
      have hno5i := hno5_all i (mem_range.mp hiI)
      unfold checkNo5AndRepl at hno5i
      have hjmem : j ∈ bitsAbove (adjG i) (i + 1) :=
        (mem_bitsAbove_iff _ _ _ (mem_range.mp hjI)).mpr ⟨by omega, hTclique i hiT j hjT (ne_of_lt hij)⟩
      have hkmem : k ∈ bitsAbove (adjG i &&& adjG j) (j + 1) :=
        (mem_bitsAbove_iff _ _ _ (mem_range.mp hkI)).mpr
          ⟨by omega, by rw [Nat.testBit_and, hTclique i hiT k hkT (ne_of_lt hik), hTclique j hjT k hkT (ne_of_lt hjk)]; rfl⟩
      have hlmem : l ∈ bitsAbove (adjG i &&& adjG j &&& adjG k) (k + 1) :=
        (mem_bitsAbove_iff _ _ _ (mem_range.mp hlI)).mpr
          ⟨by omega, by rw [Nat.testBit_and, Nat.testBit_and, hTclique i hiT l hlT (ne_of_lt hil),
            hTclique j hjT l hlT (ne_of_lt hjl), hTclique k hkT l hlT (ne_of_lt hkl)]; rfl⟩
      have hres := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hno5i j hjmem) k hkmem) l hlmem
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hres
      have hrestEmpty : rest = [] := by
        cases rest with
        | nil => rfl
        | cons z zs =>
          have hzT : z ∈ T := (hLmem z).mp (by simp)
          have hzI := mem_range.mp (mem_erase.mp (mem_filter.mp hzT).1).2
          have hlz : l < z := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
            (List.pairwise_cons.mp hLpw).2).2).2).1 z (by simp)
          have hzmem : z ∈ bitsAbove (adjG i &&& adjG j &&& adjG k &&& adjG l) (l + 1) :=
            (mem_bitsAbove_iff _ _ _ hzI).mpr ⟨by omega, by
              rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and,
                  hTclique i hiT z hzT (by omega), hTclique j hjT z hzT (by omega),
                  hTclique k hkT z hzT (by omega), hTclique l hlT z hzT (by omega)]; rfl⟩
          rw [List.isEmpty_iff.mp hres.1] at hzmem; simp at hzmem
      subst hrestEmpty
      have hTe : T = {i, j, k, l} := by ext x; rw [← hLmem]; simp
      have hsomeRepl : ∃ r ∈ T, r ∈ replList := by
        have toRepl : ∀ t, isRepl t = true -> t ∈ replList := fun t ht => by
          unfold isRepl at ht; simp only [Bool.or_eq_true, beq_iff_eq] at ht
          unfold replList; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rcases ht with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h) <;> simp [h]
        rcases hres.2 with ((h | h) | h) | h
        · exact ⟨i, hiT, toRepl i h⟩
        · exact ⟨j, hjT, toRepl j h⟩
        · exact ⟨k, hkT, toRepl k h⟩
        · exact ⟨l, hlT, toRepl l h⟩
      obtain ⟨r, hrT, hrRepl⟩ := hsomeRepl
      have hdU0 : sc0 d U = 0 := hrow_mono_to_dU0 r hrT (List.all_eq_true.mp hmonoR r hrRepl)
      have hc4i := hc4_all i (mem_range.mp hiI)
      unfold checkC4Fast at hc4i
      have hcl := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc4i j hjmem) k hkmem) l hlmem
      simp only [Bool.and_eq_true] at hcl
      have hdot := hdot4_get _ _ _ _ _ i j k l e (mem_range.mp heI) (Ne.symm hie) (Ne.symm hje) (Ne.symm hke) (Ne.symm hle) hcl.2
      let cols : Fin 5 -> Nat := ![i, j, k, l, e]
      let vvec : Fin 5 -> Real := fun c => Y0 d (cols c)
      let A : Fin 5 -> Fin 5 -> Int := fun r c => if r.val < 4 then kVal r.val (cols c) else uTab (cols c)
      have hset : ({i, j, k, l, e} : Finset Nat) = Finset.image cols Finset.univ := by
        ext z; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and, Fin.exists_fin_succ,
          Fin.isValue, cols, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
      have hcols_inj : Function.Injective cols := by
        intro a1 a2 he; fin_cases a1 <;> fin_cases a2 <;> simp [cols] at he ⊢ <;> omega
      have hSsub : insert e T ⊆ {i, j, k, l, e} := by
        intro z hz; simp only [hTe, mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp
      have hSI : ({i, j, k, l, e} : Finset Nat) ⊆ I0 := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hkt0 : ∀ c < 175, kModTab0 c = intToMod (kVal 0 c) := fun c hc => kModF_eq_kMod 0 c (by decide) hc
      have hkt1 : ∀ c < 175, kModTab1 c = intToMod (kVal 1 c) := fun c hc => kModF_eq_kMod 1 c (by decide) hc
      have hkt2 : ∀ c < 175, kModTab2 c = intToMod (kVal 2 c) := fun c hc => kModF_eq_kMod 2 c (by decide) hc
      have hkt3 : ∀ c < 175, kModTab3 c = intToMod (kVal 3 c) := fun c hc => kModF_eq_kMod 3 c (by decide) hc
      rw [hkt0 e (mem_range.mp heI), hkt1 e (mem_range.mp heI), hkt2 e (mem_range.mp heI), hkt3 e (mem_range.mp heI)] at hdot
      rw [hkt0 i (mem_range.mp hiI), hkt0 j (mem_range.mp hjI), hkt0 k (mem_range.mp hkI), hkt0 l (mem_range.mp hlI),
          hkt1 i (mem_range.mp hiI), hkt1 j (mem_range.mp hjI), hkt1 k (mem_range.mp hkI), hkt1 l (mem_range.mp hlI),
          hkt2 i (mem_range.mp hiI), hkt2 j (mem_range.mp hjI), hkt2 k (mem_range.mp hkI), hkt2 l (mem_range.mp hlI),
          hkt3 i (mem_range.mp hiI), hkt3 j (mem_range.mp hjI), hkt3 k (mem_range.mp hkI), hkt3 l (mem_range.mp hlI)] at hdot
      have hv0 := det5_cofactor_last_col A vvec _ _ _ _ _ rfl rfl rfl rfl rfl
        (by simpa [A, cols] using hdot) (fun r => by
          by_cases h4 : r.val < 4
          · have hkS := hKeq {i, j, k, l, e} hSsub hSI r.val h4
            rw [hset, sum_image (fun x _ y _ h => hcols_inj h)] at hkS
            simpa [A, h4, vvec] using hkS
          · have hUS := hUeq_sum {i, j, k, l, e} hSsub hSI hdU0
            rw [hset, sum_image (fun x _ y _ h => hcols_inj h)] at hUS
            simpa [A, h4, vvec] using hUS)
      exact ⟨by simpa [vvec, cols] using hv0 4, fun z hz => by
        rw [hTe] at hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · simpa [vvec, cols] using hv0 0
        · simpa [vvec, cols] using hv0 1
        · simpa [vvec, cols] using hv0 2
        · simpa [vvec, cols] using hv0 3⟩
  intro x hx
  have hY0all : ∀ k ∈ D0, Y0 d k = 0 := by
    intro k hk
    have hkI : k ∈ I0 := mem_range.mpr (by have := mem_range.mp hk; omega)
    by_cases hke : k = e
    · subst hke; exact hYall0.1
    · by_cases hkT : k ∈ T
      · exact hYall0.2 k hkT
      · exact houtside k hkI hke hkT
  have hmul := adj_mul_Y0 d x (mem_range.mp hx)
  rw [sum_eq_zero fun k hk => by rw [hY0all k hk, mul_zero]] at hmul
  have hdel_ne : (deltaVal : Real) ≠ 0 := by unfold deltaVal; norm_num
  have hdx : d x = 0 := (mul_eq_zero.mp hmul.symm).resolve_left hdel_ne
  dsimp only [d] at hdx; linarith

lemma works_A : ∀ e ∈ I0, ∀ w v : Nat -> Real, (∀ i ∈ D0, 0 < w i) -> (∀ i ∈ D0, 0 < v i) ->
    (∀ i ∈ I0.erase e, sc0 w (b0 i) ^ 2 = sc0 v (b0 i) ^ 2) ->
    sc0 w (D0.filter fun x => fVal x ∈ cut0 ({17, 43, 148} : Finset Nat)) ^ 2 =
      sc0 v (D0.filter fun x => fVal x ∈ cut0 ({17, 43, 148} : Finset Nat)) ^ 2 ->
    ∀ i ∈ D0, w i = v i := by
  have hm := h_uMasks; unfold checkUMasks03 at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm
  have h60 := h_mono60; unfold checkRow60Mono03 at h60; simp only [Bool.and_eq_true] at h60
  exact works_triple_gen 17 43 148 (by decide) (by decide) (by decide) (by decide) (by decide) uMaskA uCoefTabA hm.1
    (by decide +kernel)
    (fun k hk => by
      by_cases h0 : k < 57; · exact eq_of_beq ((rangeSliceAll_eq_true_iff 0 57 _).mp h_uCoefA_0 k (by omega) (by omega))
      by_cases h1 : k < 114; · exact eq_of_beq ((rangeSliceAll_eq_true_iff 57 57 _).mp h_uCoefA_1 k (by omega) (by omega))
      exact eq_of_beq ((rangeSliceAll_eq_true_iff 114 57 _).mp h_uCoefA_2 k (by omega) (by omega)))
    (fun k hlo hhi => by interval_cases k <;> decide +kernel)
    h_monoA (by decide +kernel) h_excA
    (fun i hi => by
      by_cases h0 : i < 44; · exact (rangeSliceAll_eq_true_iff 0 44 _).mp h_c4A_0 i (by omega) (by omega)
      by_cases h1 : i < 88; · exact (rangeSliceAll_eq_true_iff 44 44 _).mp h_c4A_1 i (by omega) (by omega)
      by_cases h2 : i < 132; · exact (rangeSliceAll_eq_true_iff 88 44 _).mp h_c4A_2 i (by omega) (by omega)
      exact (rangeSliceAll_eq_true_iff 132 43 _).mp h_c4A_3 i (by omega) (by omega))

lemma works_B : ∀ e ∈ I0, ∀ w v : Nat -> Real, (∀ i ∈ D0, 0 < w i) -> (∀ i ∈ D0, 0 < v i) ->
    (∀ i ∈ I0.erase e, sc0 w (b0 i) ^ 2 = sc0 v (b0 i) ^ 2) ->
    sc0 w (D0.filter fun x => fVal x ∈ cut0 ({76, 120, 121} : Finset Nat)) ^ 2 =
      sc0 v (D0.filter fun x => fVal x ∈ cut0 ({76, 120, 121} : Finset Nat)) ^ 2 ->
    ∀ i ∈ D0, w i = v i := by
  have hm := h_uMasks; unfold checkUMasks03 at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm
  have h60 := h_mono60; unfold checkRow60Mono03 at h60; simp only [Bool.and_eq_true] at h60
  exact works_triple_gen 76 120 121 (by decide) (by decide) (by decide) (by decide) (by decide) uMaskB uCoefTabB hm.2
    (by decide +kernel)
    (fun k hk => by
      by_cases h0 : k < 57; · exact eq_of_beq ((rangeSliceAll_eq_true_iff 0 57 _).mp h_uCoefB_0 k (by omega) (by omega))
      by_cases h1 : k < 114; · exact eq_of_beq ((rangeSliceAll_eq_true_iff 57 57 _).mp h_uCoefB_1 k (by omega) (by omega))
      exact eq_of_beq ((rangeSliceAll_eq_true_iff 114 57 _).mp h_uCoefB_2 k (by omega) (by omega)))
    (fun k hlo hhi => by interval_cases k <;> decide +kernel)
    h_monoB (by decide +kernel) h_excB
    (fun i hi => by
      by_cases h0 : i < 44; · exact (rangeSliceAll_eq_true_iff 0 44 _).mp h_c4B_0 i (by omega) (by omega)
      by_cases h1 : i < 88; · exact (rangeSliceAll_eq_true_iff 44 44 _).mp h_c4B_1 i (by omega) (by omega)
      by_cases h2 : i < 132; · exact (rangeSliceAll_eq_true_iff 88 44 _).mp h_c4B_2 i (by omega) (by omega)
      exact (rangeSliceAll_eq_true_iff 132 43 _).mp h_c4B_3 i (by omega) (by omega))

end NC03Bridge
