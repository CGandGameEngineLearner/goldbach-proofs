import Conjectures.Erdos.P388.Part088
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Choose

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.FlatMass
section FileFlatMass
section
noncomputable section

open Polynomial

namespace Consecutive.Flat

def mass (P : ℤ[X]) : ℕ := P.sum fun _ a => a.natAbs

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]

@[simp] theorem mass_monomial (i : ℕ) (a : ℤ) : mass (monomial i a) = a.natAbs := by
  simp [mass]

@[simp] theorem mass_C (a : ℤ) : mass (C a) = a.natAbs := by
  rw [← monomial_zero_left, mass_monomial]

@[simp] theorem mass_one : mass 1 = 1 := by simpa using mass_C 1

@[simp] theorem mass_X : mass X = 1 := by simp [mass]

theorem mass_range {P : ℤ[X]} {n : ℕ} (h : P.natDegree < n) :
    mass P = ∑ i ∈ Finset.range n, (P.coeff i).natAbs :=
  P.sum_over_range' (f := fun _ a => a.natAbs) (fun _ => rfl) n h

theorem coeff_le_mass (P : ℤ[X]) (i : ℕ) : (P.coeff i).natAbs ≤ mass P := by
  rw [mass_range (n := max i P.natDegree + 1) (by omega)]
  exact Finset.single_le_sum (f := fun j => (P.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

theorem mass_add (P Q : ℤ[X]) : mass (P + Q) ≤ mass P + mass Q := by
  let n := max P.natDegree Q.natDegree + 1
  have h : (P + Q).natDegree < n := (natDegree_add_le P Q).trans_lt (Nat.lt_succ_self _)
  rw [mass_range h, mass_range (P := P) (n := n) (by unfold n; omega),
    mass_range (P := Q) (n := n) (by unfold n; omega), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [coeff_add]
  exact Int.natAbs_add_le _ _

@[simp] theorem mass_neg (P : ℤ[X]) : mass (-P) = mass P := by simp [mass, sum_def]

theorem mass_sub (P Q : ℤ[X]) : mass (P - Q) ≤ mass P + mass Q := by
  simpa [sub_eq_add_neg] using mass_add P (-Q)

theorem mass_sum {ι : Type*} (S : Finset ι) (f : ι → ℤ[X]) :
    mass (∑ i ∈ S, f i) ≤ ∑ i ∈ S, mass (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mass_add _ _).trans (Nat.add_le_add_left ih _)

theorem mass_mul (P Q : ℤ[X]) : mass (P * Q) ≤ mass P * mass Q := by
  rw [mul_eq_sum_sum]
  refine (mass_sum _ _).trans ?_
  rw [show mass P = ∑ i ∈ P.support, (P.coeff i).natAbs by rfl, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [sum_def]
  refine (mass_sum _ _).trans ?_
  simp [mass_monomial, Int.natAbs_mul, show mass Q =
    ∑ j ∈ Q.support, (Q.coeff j).natAbs by rfl, Finset.mul_sum]

theorem mass_pow (P : ℤ[X]) (n : ℕ) : mass (P ^ n) ≤ mass P ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mass_mul _ _).trans (Nat.mul_le_mul_right _ ih)

theorem mass_hasseDeriv (P : ℤ[X]) (k : ℕ) :
    mass (hasseDeriv k P) ≤ 2 ^ P.natDegree * mass P := by
  rw [hasseDeriv_apply, sum_def]
  refine (mass_sum _ _).trans ?_
  rw [show mass P = ∑ i ∈ P.support, (P.coeff i).natAbs by rfl, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mass_monomial, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow i k).trans
    (Nat.pow_le_pow_right (by decide) (le_natDegree_of_mem_supp _ hi)))

theorem mass_taylor (P : ℤ[X]) (r : ℤ) :
    mass (taylor r P) ≤ (1 + r.natAbs) ^ P.natDegree * mass P := by
  conv_lhs => rw [P.as_sum_support, map_sum]
  refine (mass_sum _ _).trans ?_
  rw [show mass P = ∑ i ∈ P.support, (P.coeff i).natAbs by rfl, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [taylor_monomial, mul_comm ((1 + r.natAbs) ^ P.natDegree)]
  refine (mass_mul _ _).trans (Nat.mul_le_mul (mass_C _).le ?_)
  apply (mass_pow _ _).trans
  have h : mass (X + C r) ≤ 1 + r.natAbs := by simpa only [mass_X, mass_C] using mass_add X (C r)
  exact (Nat.pow_le_pow_left h _).trans
    (Nat.pow_le_pow_right (by omega) (le_natDegree_of_mem_supp _ hi))

theorem eval_le_mass (P : ℤ[X]) (r : ℤ) :
    (P.eval r).natAbs ≤ (1 + r.natAbs) ^ P.natDegree * mass P := by
  simpa using (coeff_le_mass (taylor r P) 0).trans (mass_taylor P r)

end Consecutive.Flat
end
end
end FileFlatMass

-- Runs.FlatFilter
section FileFlatFilter
section
noncomputable section

open Polynomial

namespace Consecutive.Flat

structure Filtered (F : ℤ[X]) (s : ℕ) (P : ℤ[X]) (w d M : ℕ) : Prop where
  degree : P.natDegree ≤ d
  size : mass P ≤ M
  jet : ∀ k ≤ s, ∀ u ≤ w - k, ∃ Q : ℤ[X],
    F ∣ hasseDeriv k P - F.derivative ^ u * Q ∧ Q.natDegree ≤ d ∧ mass Q ≤ M

namespace Filtered

variable {F P Q : ℤ[X]} {s w v d e M N : ℕ}

theorem mono (h : Filtered F s P w d M) (hd : d ≤ e) (hM : M ≤ N) :
    Filtered F s P w e N := by
  refine ⟨h.degree.trans hd, h.size.trans hM, ?_⟩
  intro k hk u hu
  obtain ⟨B, hB, hBd, hBM⟩ := h.jet k hk u hu
  exact ⟨B, hB, hBd.trans hd, hBM.trans hM⟩

theorem sub (h : Filtered F s P w d M) (g : Filtered F s Q w d N) :
    Filtered F s (P - Q) w d (M + N) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le h.degree g.degree), (mass_sub _ _).trans
    (Nat.add_le_add h.size g.size), ?_⟩
  intro k hk u hu
  obtain ⟨B, hB, hBd, hBM⟩ := h.jet k hk u hu
  obtain ⟨C, hC, hCd, hCN⟩ := g.jet k hk u hu
  refine ⟨B - C, ?_, (natDegree_sub_le _ _).trans (max_le hBd hCd),
    (mass_sub _ _).trans (Nat.add_le_add hBM hCN)⟩
  rw [map_sub, mul_sub, sub_sub_sub_comm]
  exact dvd_sub hB hC

theorem mul (h : Filtered F s P w d M) (g : Filtered F s Q v e N) :
    Filtered F s (P * Q) (w + v) (d + e) ((s + 1) * (M * N)) := by
  classical
  refine ⟨natDegree_mul_le_of_le h.degree g.degree,
    (mass_mul _ _).trans ((Nat.mul_le_mul h.size g.size).trans (Nat.le_mul_of_pos_left _ (by omega))),
    ?_⟩
  intro k hk u hu
  have split : ∀ ij ∈ Finset.antidiagonal k, ∃ B : ℤ[X],
      F ∣ hasseDeriv ij.1 P * hasseDeriv ij.2 Q - F.derivative ^ u * B ∧
      B.natDegree ≤ d + e ∧ mass B ≤ M * N := by
    intro ⟨i, j⟩ hij
    have hij' : i + j = k := Finset.mem_antidiagonal.mp hij
    let a := min u (w - i)
    have ha : a ≤ w - i := min_le_right _ _
    have hb : u - a ≤ v - j := by unfold a; omega
    have hu' : u = a + (u - a) := by unfold a; omega
    obtain ⟨B, hB, hBd, hBM⟩ := h.jet i (by omega) a ha
    obtain ⟨C, hC, hCe, hCN⟩ := g.jet j (by omega) (u - a) hb
    refine ⟨B * C, ?_, natDegree_mul_le_of_le hBd hCe,
      (mass_mul _ _).trans (Nat.mul_le_mul hBM hCN)⟩
    rw [hu', pow_add, mul_mul_mul_comm _ _ B]
    exact dvd_mul_sub_mul hB hC
  choose! B hB hBd hBM using split
  refine ⟨∑ ij ∈ Finset.antidiagonal k, B ij, ?_,
    natDegree_sum_le_of_forall_le _ _ hBd, ?_⟩
  · rw [hasseDeriv_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum hB
  · refine (mass_sum _ _).trans ((Finset.sum_le_sum hBM).trans ?_)
    rw [Finset.sum_const, smul_eq_mul, Finset.Nat.card_antidiagonal]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hk)

theorem pow_mul (h : Filtered F s P w d M) (g : Filtered F s Q v e N) (n : ℕ) :
    Filtered F s (P ^ n * Q) (n * w + v) (n * d + e) (((s + 1) * M) ^ n * N) := by
  induction n with
  | zero => simpa using g
  | succ n ih =>
    rw [pow_succ', mul_assoc, Nat.succ_mul, Nat.succ_mul, pow_succ']
    convert h.mul ih using 1 <;> ring

theorem raw (F P : ℤ[X]) (s : ℕ) :
    Filtered F s P 0 P.natDegree (2 ^ P.natDegree * mass P) := by
  refine ⟨le_rfl, Nat.le_mul_of_pos_left _ (by positivity), ?_⟩
  intro k _ u hu
  have : u = 0 := by omega
  refine ⟨hasseDeriv k P, by simp [this],
    (natDegree_hasseDeriv_le _ _).trans (Nat.sub_le _ _), mass_hasseDeriv _ _⟩

end Filtered

def factorMass (F : ℤ[X]) : ℕ :=
  1 + 2 ^ F.natDegree * (2 ^ F.natDegree * mass F)

theorem one_le_factorMass (F : ℤ[X]) : 1 ≤ factorMass F := Nat.le_add_right _ _

theorem raw_le_factorMass (F : ℤ[X]) :
    2 ^ F.natDegree * mass F ≤ factorMass F :=
  (Nat.le_mul_of_pos_left _ (show 0 < 2 ^ F.natDegree by positivity)).trans
    (Nat.le_add_left _ _)

theorem derivative_le_factorMass (F : ℤ[X]) :
    2 ^ F.derivative.natDegree * mass F.derivative ≤ factorMass F := by
  have h : mass F.derivative ≤ 2 ^ F.natDegree * mass F :=
    by simpa using mass_hasseDeriv F 1
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
    ((natDegree_derivative_le F).trans (Nat.sub_le _ _))) h).trans (Nat.le_add_left _ _)

theorem filtered_derivative (F : ℤ[X]) (s : ℕ) :
    Filtered F s F.derivative 1 F.natDegree (factorMass F) := by
  have h := (Filtered.raw F F.derivative s).mono
    ((natDegree_derivative_le F).trans (Nat.sub_le _ _)) (derivative_le_factorMass F)
  refine ⟨h.degree, h.size, ?_⟩
  intro k hk u hu
  by_cases h0 : u = 0
  · exact h.jet k hk u (by omega)
  have hk0 : k = 0 := by omega
  have hu1 : u = 1 := by omega
  exact ⟨1, by simp [hk0, hu1], by simp, by simpa using one_le_factorMass F⟩

theorem filtered_self (F : ℤ[X]) (s : ℕ) :
    Filtered F s F 2 F.natDegree (factorMass F) := by
  have h := (Filtered.raw F F s).mono le_rfl (raw_le_factorMass F)
  refine ⟨h.degree, h.size, ?_⟩
  intro k hk u hu
  by_cases h0 : u = 0
  · exact h.jet k hk u (by omega)
  by_cases hk0 : k = 0
  · exact ⟨0, by simp [hk0], by simp, by simp⟩
  have hk1 : k = 1 := by omega
  have hu1 : u = 1 := by omega
  exact ⟨1, by simp [hk1, hu1], by simp, by simpa using one_le_factorMass F⟩

end Consecutive.Flat
end
end
end FileFlatFilter

-- Runs.Flat
section FileFlat
section
noncomputable section

open Polynomial

namespace Consecutive.Flat

theorem hasse_pow_mul_mod {R : Type*} [CommRing R] (F A : R[X]) {k h : ℕ} (hkh : k ≤ h) :
    F ∣ hasseDeriv k (F ^ h * A) - if k = h then F.derivative ^ h * A else 0 := by
  induction h generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    simp [hk]
  | succ h ih =>
    cases k with
    | zero => simp [pow_succ', mul_assoc]
    | succ k =>
      rw [pow_succ', mul_assoc, hasseDeriv_mul]
      let target := if k + 1 = h + 1 then F.derivative ^ (h + 1) * A else 0
      have hmem : (1, k) ∈ Finset.antidiagonal (k + 1) :=
        Finset.mem_antidiagonal.mpr (Nat.add_comm 1 k)
      have hsum : ∑ ij ∈ Finset.antidiagonal (k + 1),
          (if (1, k) = ij then target else 0) = target := by
        rw [Finset.sum_ite_eq, ite_eq_left hmem]
      change F ∣ _ - target
      rw [← hsum, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro ⟨i, j⟩ hij
      have he : i + j = k + 1 := Finset.mem_antidiagonal.mp hij
      by_cases hi : i = 0
      · simp [hi]
      by_cases hi1 : i = 1
      · have hj : j = k := by omega
        subst i j
        have H := (ih (k := k) (by omega)).mul_left F.derivative
        simpa only [hasseDeriv_one, ite_true, target, Nat.succ.injEq, pow_succ', mul_sub,
          mul_ite, mul_zero, mul_assoc] using H
      · have hj : j < h := by omega
        have H := ih hj.le
        rw [ite_eq_right hj.ne, sub_zero] at H
        rw [ite_eq_right (by simp [Ne.symm hi1]), sub_zero]
        exact H.mul_left _

def stepDegree (F : ℤ[X]) (s : ℕ) := 2 * s * F.natDegree

def degreeBound (F : ℤ[X]) (s d : ℕ) := d + (s + 1) * stepDegree F s

def blockCost (F : ℤ[X]) (s D : ℕ) :=
  ((s + 1) * factorMass F) ^ (2 * s) * 2 ^ D

def massBound (F : ℤ[X]) (s d M : ℕ) :=
  (1 + blockCost F s (degreeBound F s d)) ^ (s + 1) * M

theorem filtered_block (F B : ℤ[X]) {h s d D M : ℕ} (hh : h ≤ s)
    (hB : B.natDegree ≤ d) (hd : d ≤ D) (hM : mass B ≤ M) :
    Filtered F s (F ^ h * (F.derivative ^ (2 * s - 2 * h) * B)) (2 * s)
      (d + stepDegree F s) (blockCost F s D * M) := by
  let b := 2 * s - 2 * h
  have he : h * 2 + (b * 1 + 0) = 2 * s := by unfold b; omega
  have he' : h + b ≤ 2 * s := by unfold b; omega
  have hraw := (Filtered.raw F B s).mono hB
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (hB.trans hd)) hM)
  have hblock := (filtered_self F s).pow_mul ((filtered_derivative F s).pow_mul hraw b) h
  rw [he] at hblock
  refine hblock.mono ?_ ?_
  · unfold stepDegree
    calc
      _ = d + (h + b) * F.natDegree := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ he') _
  · unfold blockCost
    let B₀ := (s + 1) * factorMass F
    have hb : 0 < B₀ := Nat.mul_pos (Nat.succ_pos _) (one_le_factorMass F)
    calc
      _ = B₀ ^ (h + b) * (2 ^ D * M) := by rw [pow_add, mul_assoc]
      _ ≤ B₀ ^ (2 * s) * (2 ^ D * M) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb he')
      _ = _ := (mul_assoc _ _ _).symm

private theorem exists_corrected (F A : ℤ[X]) {s d M : ℕ}
    (hA : A.natDegree ≤ d) (hM : mass A ≤ M) (n : ℕ) (hn : n ≤ s) :
    ∃ P : ℤ[X],
      Filtered F s P (2 * s) (d + (n + 1) * stepDegree F s)
        ((1 + blockCost F s (degreeBound F s d)) ^ (n + 1) * M) ∧
      F ∣ P - F.derivative ^ (2 * s) * A ∧
      ∀ k : ℕ, 0 < k → k ≤ n → F ∣ hasseDeriv k P := by
  let D := degreeBound F s d
  let K := blockCost F s D
  induction n with
  | zero =>
    have hD : d ≤ D := Nat.le_add_right _ _
    have h := filtered_block F A (Nat.zero_le s) hA hD hM
    simp only [pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero] at h
    refine ⟨F.derivative ^ (2 * s) * A, h.mono ?_ ?_, by simp, fun k hk hk' => by omega⟩
    · simp
    · rw [pow_one]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  | succ n ih =>
    obtain ⟨P, hP, hval, hjet⟩ := ih (by omega)
    let h := n + 1
    let e := d + (n + 1) * stepDegree F s
    let N := (1 + K) ^ (n + 1) * M
    have he : e ≤ D := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : n + 1 ≤ s + 1)) d
    obtain ⟨B, hB, hBd, hBM⟩ := hP.jet h hn (2 * s - h) le_rfl
    let R := F.derivative ^ (2 * s - 2 * h) * B
    have hblock : Filtered F s (F ^ h * R) (2 * s) (e + stepDegree F s) (K * N) :=
      filtered_block F B hn hBd he hBM
    refine ⟨P - F ^ h * R, ?_, ?_, ?_⟩
    · have h' := (hP.mono (Nat.le_add_right e (stepDegree F s)) le_rfl).sub hblock
      refine h'.mono ?_ ?_
      · unfold e
        rw [Nat.succ_mul (n + 1), add_assoc]
      · change N + K * N ≤ (1 + K) ^ (n + 1 + 1) * M
        rw [pow_succ', mul_assoc, add_mul, one_mul]
    · rw [sub_right_comm]
      exact dvd_sub hval (dvd_mul_of_dvd_left (dvd_pow_self F (show h ≠ 0 by unfold h; omega)) _)
    · intro k hk hkh
      rw [map_sub]
      have H := hasse_pow_mul_mod F R (k := k) (h := h) hkh
      by_cases heq : k = h
      · subst k
        rw [ite_eq_left rfl] at H
        have eq : F.derivative ^ h * R = F.derivative ^ (2 * s - h) * B := by
          unfold R
          rw [← mul_assoc, ← pow_add, show h + (2 * s - 2 * h) = 2 * s - h by unfold h; omega]
        rw [eq] at H
        simpa only [sub_sub_sub_cancel_right] using dvd_sub hB H
      · rw [ite_eq_right heq, sub_zero] at H
        exact dvd_sub (hjet k hk (by unfold h at heq; omega)) H

structure Projection (F A P : ℤ[X]) (s : ℕ) : Prop where
  value : F ∣ P - F.derivative ^ (2 * s) * A
  jets : ∀ k : ℕ, 0 < k → k < s → F ∣ hasseDeriv k P

theorem exists_first (F A : ℤ[X]) (s : ℕ) {d M : ℕ}
    (hA : A.natDegree ≤ d) (hM : mass A ≤ M) :
    ∃ P : ℤ[X], Projection F A P s ∧
      P.natDegree ≤ degreeBound F s d ∧ mass P ≤ massBound F s d M := by
  obtain ⟨P, hP, hval, hjet⟩ := exists_corrected F A hA hM s le_rfl
  exact ⟨P, ⟨hval, fun k hk hks => hjet k hk hks.le⟩, hP.degree, hP.size⟩

theorem exists_first_scaled (F A : ℤ[X]) (t : ℤ) (s : ℕ) :
    ∃ P : ℤ[X], Projection F (C t * A) P s ∧
      P.natDegree ≤ degreeBound F s A.natDegree ∧
      mass P ≤ massBound F s A.natDegree (t.natAbs * mass A) := by
  apply exists_first
  · exact natDegree_C_mul_le _ _
  · simpa only [mass_C] using mass_mul (C t) A

section Evaluation

variable {R : Type*} [CommRing R] {F A P : ℤ[X]} {s : ℕ}

theorem Projection.eval (h : Projection F A P s) (f : ℤ →+* R) {α : R}
    (hα : (F.map f).eval α = 0) :
    (P.map f).eval α = (F.derivative.map f).eval α ^ (2 * s) * (A.map f).eval α := by
  have hd := Polynomial.map_dvd f h.value
  have hz := eval_eq_zero_of_dvd_of_eval_eq_zero hd hα
  simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    eval_sub, eval_mul, eval_pow, sub_eq_zero] using hz

theorem Projection.eval_hasse (h : Projection F A P s) (f : ℤ →+* R) {α : R}
    (hα : (F.map f).eval α = 0) {k : ℕ} (hk : 0 < k) (hks : k < s) :
    (hasseDeriv k (P.map f)).eval α = 0 := by
  rw [hasseDeriv_map]
  exact eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd f (h.jets k hk hks)) hα

theorem Projection.translated (h : Projection F A P s) (f : ℤ →+* R) {α : R}
    (hα : (F.map f).eval α = 0) (r : R) :
    (X - C (α - r)) ^ s ∣
      taylor r (P.map f) - C ((F.derivative.map f).eval α ^ (2 * s) * (A.map f).eval α) := by
  rw [X_sub_C_pow_dvd_iff, ← taylor_apply, map_sub, taylor_taylor,
    sub_add_cancel, taylor_C, X_pow_dvd_iff]
  intro k hk
  rw [coeff_sub]
  by_cases h0 : k = 0
  · rw [h0, taylor_coeff_zero, h.eval f hα, coeff_C_zero, sub_self]
  · rw [taylor_coeff, h.eval_hasse f hα (by omega) hk, coeff_C_of_ne_zero h0, sub_self]

end Evaluation

end Consecutive.Flat
end
end
end FileFlat

-- Runs.FlatBezout
section FileFlatBezout
section
noncomputable section

open Polynomial

namespace Consecutive.Flat

theorem exists_inverse (P : ℤ[X]) (s t : ℕ) :
    ∃ U : ℤ[X],
      X ^ t ∣ C (P.coeff 0) ^ (s + t - 1) - P ^ s * U ∧
      mass U ≤ (1 + 2 * mass P) ^ (s + t - 1) := by
  let a := C (P.coeff 0)
  let Q := a - P
  have hX : X ∣ Q := by rw [X_dvd_iff]; simp only [Q, a, coeff_sub, coeff_C_zero, sub_self]
  have ha : mass a ≤ mass P := (mass_C _).le.trans (coeff_le_mass _ _)
  have hQ : mass Q ≤ 2 * mass P := by
    rw [two_mul]
    exact (mass_sub _ _).trans (Nat.add_le_add_right ha _)
  let K := 1 + 2 * mass P
  induction s generalizing t with
  | zero =>
    refine ⟨a ^ (0 + t - 1), by simp [a], ?_⟩
    exact (mass_pow _ _).trans (Nat.pow_le_pow_left (by omega : mass a ≤ 1 + 2 * mass P) _)
  | succ s ih =>
    induction t with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ t jh =>
      have el : s + (t + 1) - 1 = s + t := by omega
      have er : s + 1 + t - 1 = s + t := by omega
      have en : s + 1 + (t + 1) - 1 = s + t + 1 := by omega
      obtain ⟨U, hU, hUm⟩ := ih (t + 1)
      obtain ⟨V, hV, hVm⟩ := jh
      rw [el] at hU hUm
      rw [er] at hV hVm
      rw [en]
      refine ⟨U + Q * V, ?_, ?_⟩
      · have hx : X ^ (t + 1) ∣ Q * (a ^ (s + t) - P ^ (s + 1) * V) := by
          rw [pow_succ']
          exact mul_dvd_mul hX hV
        convert dvd_add (hU.mul_left P) hx using 1
        unfold Q a
        rw [pow_succ, pow_succ]
        ring
      · calc
          _ ≤ mass U + mass Q * mass V :=
            (mass_add _ _).trans (Nat.add_le_add_left (mass_mul _ _) _)
          _ ≤ K ^ (s + t) + 2 * mass P * K ^ (s + t) :=
            Nat.add_le_add hUm (Nat.mul_le_mul hQ hVm)
          _ = _ := by unfold K; rw [pow_succ', add_mul, one_mul]

theorem exists_scaled_trunc {P : ℤ[X]} {N s : ℕ} (hN : 0 < N)
    (h : X ^ s ∣ P.map (Int.castRingHom (ZMod N))) :
    ∃ Q : ℤ[X], X ^ s ∣ P - C (N : ℤ) * Q ∧ Q.natDegree ≤ s ∧ mass Q ≤ mass P := by
  classical
  have lift : ∀ i ∈ Finset.range s, ∃ a : ℤ, P.coeff i = (N : ℤ) * a := by
    intro i hi
    have hz := X_pow_dvd_iff.mp h i (Finset.mem_range.mp hi)
    rw [coeff_map, Int.coe_castRingHom] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  choose! a ha using lift
  let Q : ℤ[X] := ∑ i ∈ Finset.range s, monomial i (a i)
  refine ⟨Q, ?_, ?_, ?_⟩
  · apply X_pow_dvd_iff.mpr
    intro i hi
    have hi' := Finset.mem_range.mpr hi
    have hc : Q.coeff i = a i := by
      unfold Q
      simp only [finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.sum_ite_eq, if_pos hi']
    rw [coeff_sub, coeff_C_mul, hc, ha _ hi', sub_self]
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_monomial_le _).trans (Finset.mem_range.mp hi).le
  · refine (mass_sum _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range s, (P.coeff i).natAbs := by
        apply Finset.sum_le_sum
        intro i hi
        rw [mass_monomial, ha i hi, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_left _ hN
      _ ≤ mass P := by
        rw [mass_range (P := P) (n := max s P.natDegree + 1) (by omega)]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

end Consecutive.Flat
end
end
end FileFlatBezout

-- Runs.FlatLocal
section FileFlatLocal
section
noncomputable section

open Polynomial

namespace Consecutive.Flat

section Local

variable {R : Type*} [CommRing R]

theorem X_pow_dvd_cancel {U V : R[X]} {s : ℕ}
    (hU : IsUnit (U.coeff 0)) (h : X ^ s ∣ U * V) : X ^ s ∣ V := by
  induction s generalizing V with
  | zero => simp
  | succ s ih =>
    have h0 := X_pow_dvd_iff.mp h 0 (Nat.succ_pos _)
    rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero] at h0
    obtain ⟨W, rfl⟩ := X_dvd_iff.mpr ((hU.mul_right_eq_zero).mp h0)
    rw [pow_succ', mul_left_comm U X, isRegular_X.left.dvd_cancel_left] at h
    rw [pow_succ', isRegular_X.left.dvd_cancel_left]
    exact ih h

theorem unit_coeff_zero {U : R[X]} {x : R}
    (hx : IsNilpotent x) (hu : IsUnit (U.eval x)) : IsUnit (U.coeff 0) := by
  obtain ⟨a, ha⟩ := sub_dvd_eval_sub 0 x U
  have hn : IsNilpotent (U.eval 0 - U.eval x) := by
    obtain ⟨n, hn⟩ := hx.neg
    refine ⟨n, ?_⟩
    rw [ha, zero_sub, mul_pow, hn, zero_mul]
  rw [coeff_zero_eq_eval_zero]
  simpa using hn.isUnit_add_right_of_commute hu (Commute.all _ _)

theorem local_transfer {F P U : R[X]} {x : R} {s : ℕ}
    (hx : IsNilpotent x) (hF : F.eval x = 0) (hD : IsUnit (F.derivative.eval x))
    (hP : (X - C x) ^ s ∣ P) (hU : X ^ s ∣ F ^ s * U) :
    X ^ s ∣ U * P := by
  obtain ⟨H, hH⟩ := dvd_iff_isRoot.mpr (show F.IsRoot x from hF)
  have hh : IsUnit (H.eval x) := by
    rw [hH, derivative_mul] at hD
    simpa using hD
  have hc : IsUnit ((H ^ s).coeff 0) := by
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
    exact (unit_coeff_zero hx hh).pow s
  apply X_pow_dvd_cancel hc
  obtain ⟨V, hV⟩ := hP
  rw [hV]
  rw [hH, mul_pow] at hU
  convert hU.mul_right V using 1
  ring

end Local

theorem exists_second {F P : ℤ[X]} {s N : ℕ} {d : ℤ}
    (hN : 0 < N) (hd : (F.coeff 0) ^ (2 * s - 1) = (N : ℤ) * d)
    {x : ZMod N} (hx : IsNilpotent x)
    (hF : (F.map (Int.castRingHom (ZMod N))).eval x = 0)
    (hD : IsUnit ((F.map (Int.castRingHom (ZMod N))).derivative.eval x))
    (hP : (X - C x) ^ s ∣ P.map (Int.castRingHom (ZMod N))) :
    ∃ Q : ℤ[X], X ^ s ∣ C d * P - F ^ s * Q ∧ Q.natDegree ≤ s ∧
      mass Q ≤ (1 + 2 * mass F) ^ (2 * s - 1) * mass P := by
  let f := Int.castRingHom (ZMod N)
  obtain ⟨U, hU, hM⟩ := exists_inverse F s s
  rw [← two_mul, ← C_pow, hd, C_mul] at hU
  rw [← two_mul] at hM
  have hU' : X ^ s ∣ (F.map f) ^ s * U.map f := by
    have h := Polynomial.map_dvd f hU
    have hz : f (N : ℤ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvd_rfl
    simpa only [Polynomial.map_pow, map_X, Polynomial.map_sub, Polynomial.map_mul,
      map_C, hz, C_0, zero_mul, zero_sub, dvd_neg] using h
  have hz : X ^ s ∣ (U * P).map f := by
    rw [Polynomial.map_mul]
    exact local_transfer hx hF hD hP hU'
  obtain ⟨Q, hQ, hQd, hQM⟩ := exists_scaled_trunc hN hz
  refine ⟨Q, ?_, hQd, hQM.trans ((mass_mul U P).trans (Nat.mul_le_mul_right _ hM))⟩
  have ht : X ^ s ∣ C (N : ℤ) * (C d * P - F ^ s * Q) := by
    convert dvd_add (hU.mul_right P) (hQ.mul_left (F ^ s)) using 1
    ring
  apply X_pow_dvd_iff.mpr
  intro i hi
  have hc := X_pow_dvd_iff.mp ht i hi
  rw [coeff_C_mul] at hc
  exact (mul_eq_zero.mp hc).resolve_left (by omega)

end Consecutive.Flat
end
end
end FileFlatLocal

-- Runs.FlatTwo
section FileFlatTwo
section
noncomputable section

open Polynomial

namespace Consecutive.Flat

structure LocalRoot (F : ℤ[X]) (r : ℤ) {N : ℕ} (α : ZMod N) : Prop where
  root : (F.map (Int.castRingHom (ZMod N))).eval α = 0
  simple : IsUnit ((F.derivative.map (Int.castRingHom (ZMod N))).eval α)
  offset : IsNilpotent (α - (r : ZMod N))

theorem exists_second_abs {F P : ℤ[X]} {s N D : ℕ}
    (hN : 0 < N) (hd : (F.coeff 0).natAbs ^ (2 * s - 1) = N * D)
    {x : ZMod N} (hx : IsNilpotent x)
    (hF : (F.map (Int.castRingHom (ZMod N))).eval x = 0)
    (hD : IsUnit ((F.map (Int.castRingHom (ZMod N))).derivative.eval x))
    (hP : (X - C x) ^ s ∣ P.map (Int.castRingHom (ZMod N))) :
    ∃ Q : ℤ[X], X ^ s ∣ C (D : ℤ) * P - F ^ s * Q ∧ Q.natDegree ≤ s ∧
      mass Q ≤ (1 + 2 * mass F) ^ (2 * s - 1) * mass P := by
  have habs : ((F.coeff 0) ^ (2 * s - 1)).natAbs = ((N : ℤ) * (D : ℤ)).natAbs := by
    rw [Int.natAbs_pow, hd, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  rcases Int.natAbs_eq_natAbs_iff.mp habs with hp | hm
  · exact exists_second hN hp hx hF hD hP
  · rw [← mul_neg] at hm
    obtain ⟨Q, hQ, hdQ, hmQ⟩ := exists_second hN hm hx hF hD hP
    refine ⟨-Q, ?_, by simpa using hdQ, by simpa using hmQ⟩
    convert dvd_neg.mpr hQ using 1
    rw [C_neg]
    ring

structure TwoPoint (F A G : ℤ[X]) (r y : ℤ) (s D : ℕ) : Prop where
  zero : X ^ s ∣ G
  lift : ∃ P : ℤ[X], Projection F A P s ∧
    (taylor r F) ^ s ∣ G - C (((-1 : ℤ) ^ (s - 1)) * D) * (taylor r P - C y)

section Endpoints

variable {F A G : ℤ[X]} {r y : ℤ} {s D : ℕ} {R : Type*} [CommRing R]

theorem TwoPoint.zero_map (h : TwoPoint F A G r y s D) (f : ℤ →+* R) :
    X ^ s ∣ G.map f := by
  simpa only [Polynomial.map_pow, map_X] using Polynomial.map_dvd f h.zero

theorem TwoPoint.endpoint (h : TwoPoint F A G r y s D) (f : ℤ →+* R)
    {α : R} (hα : (F.map f).eval α = 0) :
    (X - C (α - f r)) ^ s ∣ G.map f -
      C (((-1 : R) ^ (s - 1)) * D *
        ((F.derivative.map f).eval α ^ (2 * s) * (A.map f).eval α - f y)) := by
  obtain ⟨P, hP, hG⟩ := h.lift
  have hF : X - C (α - f r) ∣ (taylor r F).map f := by
    rw [map_taylor, dvd_iff_isRoot, IsRoot, taylor_eval_sub]
    exact hα
  have hg := Polynomial.map_dvd f hG
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul, map_C,
    Polynomial.map_sub, map_taylor P, map_C, map_mul, map_pow, map_neg, map_one, map_natCast] at hg
  have ht := (pow_dvd_pow_of_dvd hF s).trans hg
  have hp := (hP.translated f hα (f r)).mul_left (C (((-1 : R) ^ (s - 1)) * D))
  convert dvd_add ht hp using 1
  rw [C_mul, C_sub]
  ring

end Endpoints

def shiftMass (F : ℤ[X]) (r : ℤ) := (1 + r.natAbs) ^ F.natDegree * mass F

def twoDegree (F : ℤ[X]) (s d : ℕ) :=
  max (degreeBound F s d) (s * F.natDegree + s)

def twoMass (F : ℤ[X]) (r y : ℤ) (s d M : ℕ) :=
  let B := shiftMass F r
  (B ^ (2 * s - 1) + B ^ s * (1 + 2 * B) ^ (2 * s - 1)) *
    ((1 + r.natAbs) ^ (degreeBound F s d) * massBound F s d M + y.natAbs)

private theorem two_estimates {F P Q : ℤ[X]} {s d dF D M B : ℕ}
    (hPd : P.natDegree ≤ d) (hFd : F.natDegree ≤ dF) (hQd : Q.natDegree ≤ s)
    (hPM : mass P ≤ M) (hFB : mass F ≤ B) (hD : D ≤ B ^ (2 * s - 1))
    (hQM : mass Q ≤ (1 + 2 * mass F) ^ (2 * s - 1) * mass P) :
    let G := C ((-1 : ℤ) ^ (s - 1)) * (C (D : ℤ) * P - F ^ s * Q)
    G.natDegree ≤ max d (s * dF + s) ∧
    mass G ≤ (B ^ (2 * s - 1) + B ^ s * (1 + 2 * B) ^ (2 * s - 1)) * M := by
  dsimp only
  constructor
  · exact (natDegree_C_mul_le _ _).trans (natDegree_sub_le_of_le
      ((natDegree_C_mul_le _ _).trans hPd)
      (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ hFd) hQd))
  · refine (mass_mul _ _).trans ?_
    rw [mass_C, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, add_mul]
    refine (mass_sub _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (mass_mul _ _).trans (Nat.mul_le_mul ?_ hPM)
      rw [mass_C, Int.natAbs_natCast]
      exact hD
    · rw [mul_assoc]
      refine (mass_mul _ _).trans (Nat.mul_le_mul ((mass_pow _ _).trans
        (Nat.pow_le_pow_left hFB _)) (hQM.trans (Nat.mul_le_mul ?_ hPM)))
      exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hFB) 1) _

theorem exists_twoPoint {F A : ℤ[X]} {r y : ℤ} {s N D d M : ℕ} {α : ZMod N}
    (hA : A.natDegree ≤ d) (hM : mass A ≤ M)
    (hN : 0 < N) (hd : (F.eval r).natAbs ^ (2 * s - 1) = N * D)
    (hα : LocalRoot F r α)
    (hy : (F.derivative.map (Int.castRingHom (ZMod N))).eval α ^ (2 * s) *
      (A.map (Int.castRingHom (ZMod N))).eval α = (y : ZMod N)) :
    ∃ G : ℤ[X], TwoPoint F A G r y s D ∧
      G.natDegree ≤ twoDegree F s d ∧ mass G ≤ twoMass F r y s d M := by
  let f := Int.castRingHom (ZMod N)
  let x := α - f r
  obtain ⟨P, hP, hPd, hPM⟩ := exists_first F A s hA hM
  let T := taylor r F
  let V := taylor r P - C y
  have hT : (T.map f).eval x = 0 := by
    unfold T x
    rw [map_taylor, taylor_eval_sub]
    exact hα.root
  have hD : IsUnit ((T.map f).derivative.eval x) := by
    unfold T x
    rw [map_taylor, taylor_apply, derivative_comp, derivative_add, derivative_X,
      derivative_C, add_zero, one_mul, ← taylor_apply, taylor_eval_sub, derivative_map]
    exact hα.simple
  have hV : (X - C x) ^ s ∣ V.map f := by
    unfold V x
    rw [Polynomial.map_sub, map_taylor, map_C]
    have ht := hP.translated f hα.root (f r)
    rw [hy] at ht
    exact ht
  have hd' : (T.coeff 0).natAbs ^ (2 * s - 1) = N * D := by
    unfold T
    rw [taylor_coeff_zero]
    exact hd
  obtain ⟨Q, hQ, hQd, hQM⟩ := exists_second_abs hN hd' hα.offset hT hD hV
  let G := C ((-1 : ℤ) ^ (s - 1)) * (C (D : ℤ) * V - T ^ s * Q)
  refine ⟨G, ⟨hQ.mul_left _, P, hP, ?_⟩, ?_⟩
  · change T ^ s ∣ G - C (((-1 : ℤ) ^ (s - 1)) * D) * V
    unfold G
    rw [C_mul, mul_sub, mul_assoc, sub_right_comm, sub_self, zero_sub, dvd_neg]
    exact (dvd_mul_right _ _).mul_left _
  · have hVd : V.natDegree ≤ degreeBound F s d := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_taylor]
        exact hPd
      · simp
    have hVM : mass V ≤ (1 + r.natAbs) ^ (degreeBound F s d) * massBound F s d M +
        y.natAbs := by
      exact (mass_sub _ _).trans (Nat.add_le_add ((mass_taylor P r).trans
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hPd) hPM)) (mass_C _).le)
    have hD' : D ≤ shiftMass F r ^ (2 * s - 1) := by
      apply (Nat.le_mul_of_pos_left D hN).trans
      rw [← hd]
      exact Nat.pow_le_pow_left (eval_le_mass F r) _
    exact two_estimates hVd (natDegree_taylor F r).le hQd hVM (mass_taylor F r) hD' hQM

end Consecutive.Flat
end
end
end FileFlatTwo

-- Runs.FlatPrime
section FileFlatPrime
section
noncomputable section

open Polynomial

namespace Consecutive.Flat

abbrev atRoot (P : ℤ[X]) {R : Type*} [CommRing R] (x : R) :=
  (P.map (Int.castRingHom R)).eval x

theorem map_atRoot {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : ℤ[X]) (x : R) : f (atRoot P x) = atRoot P (f x) := by
  unfold atRoot
  rw [← eval_map_apply, Polynomial.map_map,
    show f.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim _ _]

theorem LocalRoot.map {F : ℤ[X]} {r : ℤ} {N M : ℕ} {α : ZMod N}
    (h : LocalRoot F r α) (f : ZMod N →+* ZMod M) : LocalRoot F r (f α) := by
  constructor
  · change atRoot F (f α) = 0
    rw [← map_atRoot, show atRoot F α = 0 from h.root, map_zero]
  · change IsUnit (atRoot F.derivative (f α))
    rw [← map_atRoot]
    exact h.simple.map f
  · simpa only [map_sub, map_intCast] using h.offset.map f

theorem nilpotent_of_reduction {ℓ n : ℕ} {u : ZMod (ℓ ^ n)}
    (f : ZMod (ℓ ^ n) →+* ZMod ℓ) (h : f u = 0) : IsNilpotent u := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective u
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨b, rfl⟩ := h
  refine ⟨n, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

theorem exists_center {F : ℤ[X]} {ℓ n : ℕ} (hℓ : 1 < ℓ) (hn : 2 ≤ n)
    {α : ZMod (ℓ ^ n)} (hF : atRoot F α = 0) (hD : IsUnit (atRoot F.derivative α)) :
    ∃ r : ℤ, 0 ≤ r ∧ r < (ℓ : ℤ) ^ 2 ∧ LocalRoot F r α ∧
      ℓ ∣ (F.eval r).natAbs ∧ ¬ ℓ ^ 2 ∣ (F.eval r).natAbs := by
  have : NeZero ℓ := ⟨by omega⟩
  let f := ZMod.castHom (pow_dvd_pow ℓ hn) (ZMod (ℓ ^ 2))
  let g := ZMod.castHom (dvd_pow_self ℓ (by decide : 2 ≠ 0)) (ZMod ℓ)
  let β := f α
  let z := β + (ℓ : ZMod (ℓ ^ 2))
  let r := (z.val : ℤ)
  have hr : (r : ZMod (ℓ ^ 2)) = z := by
    unfold r
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hβ : atRoot F β = 0 := by
    unfold β
    rw [← map_atRoot, hF, map_zero]
  have hβ' : IsUnit (atRoot F.derivative β) := by
    unfold β
    rw [← map_atRoot]
    exact hD.map _
  have hv : (↑(F.eval r) : ZMod (ℓ ^ 2)) = atRoot F.derivative β * ℓ := by
    have hsq : (ℓ : ZMod (ℓ ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    change Int.castRingHom _ (F.eval r) = _
    rw [← eval_map_apply, show Int.castRingHom _ r = z from hr]
    unfold z
    unfold atRoot at hβ
    rw [eval_add_of_sq_eq_zero _ _ _ hsq, derivative_map, hβ, zero_add]
  have hoff : IsNilpotent (α - (r : ZMod (ℓ ^ n))) := by
    apply nilpotent_of_reduction (g.comp f)
    rw [RingHom.comp_apply, map_sub, map_intCast, hr]
    change g (β - (β + ↑ℓ)) = 0
    rw [map_sub, map_add, map_natCast, ZMod.natCast_self, add_zero, sub_self]
  refine ⟨r, by unfold r; omega, ?_, ⟨hF, hD, hoff⟩, ?_, ?_⟩
  · unfold r
    exact_mod_cast ZMod.val_lt z
  · have h := congrArg g hv
    rw [map_intCast, map_mul, map_natCast, ZMod.natCast_self, mul_zero,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
  · intro hd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (F.eval r) (ℓ ^ 2)).mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))
    rw [hv, hβ'.mul_right_eq_zero, ZMod.natCast_eq_zero_iff] at hz
    have hl : ℓ ^ 1 < ℓ ^ 2 := Nat.pow_lt_pow_right hℓ (by decide)
    rw [pow_one] at hl
    exact (not_le_of_gt hl) (Nat.le_of_dvd (by omega) hz)

def denominator (F : ℤ[X]) (r : ℤ) (ℓ s : ℕ) :=
  ((F.eval r).natAbs / ℓ) ^ (2 * s - 1)

def multiplier (F : ℤ[X]) (r : ℤ) (ℓ s : ℕ) :=
  denominator F r ℓ s * s.factorial ^ (s - 1)

theorem denominator_eq {F : ℤ[X]} {r : ℤ} {ℓ : ℕ} (s : ℕ)
    (h : ℓ ∣ (F.eval r).natAbs) :
    (F.eval r).natAbs ^ (2 * s - 1) = ℓ ^ (2 * s - 1) * denominator F r ℓ s := by
  rw [denominator, ← mul_pow, Nat.mul_div_cancel' h]

theorem denominator_coprime {F : ℤ[X]} {r : ℤ} {ℓ : ℕ} (s : ℕ)
    (hℓ : ℓ.Prime) (h : ℓ ∣ (F.eval r).natAbs) (h2 : ¬ ℓ ^ 2 ∣ (F.eval r).natAbs) :
    ℓ.Coprime (denominator F r ℓ s) := by
  apply Nat.Coprime.pow_right
  apply hℓ.coprime_iff_not_dvd.mpr
  intro ht
  apply h2
  rw [sq]
  simpa only [Nat.mul_div_cancel' h] using (mul_dvd_mul_left ℓ ht)

theorem multiplier_coprime {F : ℤ[X]} {r : ℤ} {ℓ s : ℕ}
    (hℓ : ℓ.Prime) (hs : s < ℓ) (h : ℓ ∣ (F.eval r).natAbs) (h2 : ¬ ℓ ^ 2 ∣ (F.eval r).natAbs) :
    ℓ.Coprime (multiplier F r ℓ s) :=
  (denominator_coprime s hℓ h h2).mul_right
    (Nat.Coprime.pow_right _ (hℓ.coprime_factorial_of_lt hs))

theorem positive_representative {N : ℕ} (hN : 0 < N) (z : ZMod N) :
    ∃ t : ℤ, 1 ≤ t ∧ t ≤ (N : ℤ) ∧ (t : ZMod N) = z := by
  have : NeZero N := ⟨hN.ne'⟩
  by_cases h : z = 0
  · exact ⟨N, by omega, le_rfl, by rw [Int.cast_natCast, ZMod.natCast_self, h]⟩
  have hn := (ZMod.val_eq_zero z).not.mpr h
  have ht := z.val_lt
  exact ⟨z.val, by omega, by omega, by rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩

structure Normalized (F : ℤ[X]) (ℓ s : ℕ) (α : ZMod (ℓ ^ (2 * s))) (r t : ℤ) : Prop where
  prime : ℓ.Prime
  order : 0 < s
  large : s < ℓ
  center : 0 ≤ r ∧ r < (ℓ : ℤ) ^ 2
  scale : 1 ≤ t ∧ t ≤ (ℓ : ℤ) ^ (2 * s)
  place : LocalRoot F r α
  divides : ℓ ∣ (F.eval r).natAbs
  simple_divides : ¬ ℓ ^ 2 ∣ (F.eval r).natAbs
  normalization : (multiplier F r ℓ s : ZMod (ℓ ^ (2 * s))) * t *
    atRoot F.derivative α ^ (2 * s) = 1

theorem exists_normalized {F : ℤ[X]} {ℓ s : ℕ} (hℓ : ℓ.Prime) (hs : 0 < s) (hl : s < ℓ)
    {α : ZMod (ℓ ^ (2 * s))} (hF : atRoot F α = 0) (hD : IsUnit (atRoot F.derivative α)) :
    ∃ r t : ℤ, Normalized F ℓ s α r t := by
  obtain ⟨r, hr, hr', hα, h, h2⟩ := exists_center hℓ.one_lt (by omega : 2 ≤ 2 * s) hF hD
  have hM : IsUnit (multiplier F r ℓ s : ZMod (ℓ ^ (2 * s))) :=
    (ZMod.isUnit_iff_coprime _ _).mpr
      (Nat.Coprime.pow_right _ (multiplier_coprime hℓ hl h h2).symm)
  obtain ⟨u, hu⟩ := (hM.mul (hD.pow (2 * s))).exists_right_inv
  obtain ⟨t, ht, ht', ht''⟩ := positive_representative (pow_pos hℓ.pos _) u
  refine ⟨r, t, hℓ, hs, hl, ⟨hr, hr'⟩, ⟨ht, ?_⟩, hα, h, h2, ?_⟩
  · simpa only [Nat.cast_pow] using ht'
  · rw [ht'', mul_right_comm]
    exact hu

section Group

variable {F : ℤ[X]} {ℓ s : ℕ} {α : ZMod (ℓ ^ (2 * s))} {r t : ℤ}

theorem Normalized.coprime (h : Normalized F ℓ s α r t) :
    ℓ.Coprime (multiplier F r ℓ s) :=
  multiplier_coprime h.prime h.large h.divides h.simple_divides

theorem Normalized.denominator_pos (h : Normalized F ℓ s α r t) :
    0 < denominator F r ℓ s := by
  have hn := h.prime.coprime_iff_not_dvd.mp
    (denominator_coprime s h.prime h.divides h.simple_divides)
  exact Nat.pos_of_ne_zero (fun hz => hn (hz ▸ dvd_zero _))

theorem Normalized.multiplier_pos (h : Normalized F ℓ s α r t) :
    0 < multiplier F r ℓ s :=
  Nat.mul_pos h.denominator_pos (pow_pos (Nat.factorial_pos _) _)

theorem Normalized.denominator_le (h : Normalized F ℓ s α r t) :
    denominator F r ℓ s ≤ shiftMass F r ^ (2 * s - 1) := by
  apply (Nat.le_mul_of_pos_left _ (pow_pos h.prime.pos (2 * s - 1))).trans
  rw [← denominator_eq s h.divides]
  exact Nat.pow_le_pow_left (eval_le_mass F r) _

theorem Normalized.flatten (h : Normalized F ℓ s α r t) (A : ℤ[X]) :
    ∃ (y : ℤ) (G : ℤ[X]),
      0 ≤ y ∧ y < (ℓ : ℤ) ^ (2 * s) ∧
      atRoot F.derivative α ^ (2 * s) * atRoot (C t * A) α = (y : ZMod (ℓ ^ (2 * s))) ∧
      (multiplier F r ℓ s : ZMod (ℓ ^ (2 * s))) * y = atRoot A α ∧
      TwoPoint F (C t * A) G r y s (denominator F r ℓ s) ∧
      G.natDegree ≤ twoDegree F s A.natDegree ∧
      mass G ≤ twoMass F r y s A.natDegree (t.natAbs * mass A) := by
  have : NeZero ℓ := ⟨h.prime.ne_zero⟩
  let z := atRoot F.derivative α ^ (2 * s) * atRoot (C t * A) α
  let y := (z.val : ℤ)
  have hy : atRoot F.derivative α ^ (2 * s) * atRoot (C t * A) α =
      (y : ZMod (ℓ ^ (2 * s))) := by
    unfold y
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  let f := ZMod.castHom (pow_dvd_pow ℓ (Nat.sub_le (2 * s) 1)) (ZMod (ℓ ^ (2 * s - 1)))
  have hy' := congrArg f hy
  rw [map_mul, map_pow, map_atRoot, map_atRoot, map_intCast] at hy'
  have hM : mass (C t * A) ≤ t.natAbs * mass A := by simpa only [mass_C] using mass_mul (C t) A
  obtain ⟨G, hG, hGd, hGM⟩ := exists_twoPoint (natDegree_C_mul_le _ _) hM
    (pow_pos h.prime.pos _) (denominator_eq s h.divides) (h.place.map f) hy'
  refine ⟨y, G, by unfold y; omega, ?_, hy, ?_, hG, hGd, hGM⟩
  · unfold y
    exact_mod_cast ZMod.val_lt z
  · have ht : atRoot (C t * A) α = t * atRoot A α := by
      unfold atRoot
      rw [Polynomial.map_mul, map_C, eval_mul, eval_C]
      rfl
    rw [← hy, ht]
    calc
      _ = ((multiplier F r ℓ s : ZMod (ℓ ^ (2 * s))) * t *
          atRoot F.derivative α ^ (2 * s)) * atRoot A α := by ring
      _ = _ := by rw [h.normalization, one_mul]

end Group

theorem TwoPoint.scaled_endpoint {F A G : ℤ[X]} {r t y : ℤ} {s D : ℕ}
    (h : TwoPoint F (C t * A) G r y s D) {R : Type*} [CommRing R]
    (f : ℤ →+* R) {α : R} (hα : (F.map f).eval α = 0) :
    (X - C (α - f r)) ^ s ∣ G.map f -
      C (((-1 : R) ^ (s - 1)) * D *
        (f t * (F.derivative.map f).eval α ^ (2 * s) * (A.map f).eval α - f y)) := by
  have ht := h.endpoint f hα
  rw [Polynomial.map_mul, map_C, eval_mul, eval_C, ← mul_assoc, mul_comm _ (f t)] at ht
  exact ht

end Consecutive.Flat
end
end
end FileFlatPrime

-- Runs.FlatBounds
section FileFlatBounds
section
noncomputable section

open Polynomial

namespace Consecutive.Flat

def degreeCost (s : ℕ) := 1 + (s + 1) * (2 * s)

def firstCost (s : ℕ) := (5 * (2 * s) + degreeCost s + 1) * (s + 1)

def totalCost (s : ℕ) := (10 * s + 1) + (degreeCost s + firstCost s + 2 * s)

theorem degreeBound_le {F : ℤ[X]} {a d : ℕ} (s : ℕ)
    (hF : F.natDegree ≤ d) (ha : a ≤ d) : degreeBound F s a ≤ degreeCost s * d := by
  unfold degreeCost degreeBound stepDegree
  rw [add_mul 1, one_mul, mul_assoc (s + 1)]
  exact Nat.add_le_add ha (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hF))

theorem twoDegree_le {F : ℤ[X]} {a d : ℕ} (s : ℕ)
    (hd : 1 ≤ d) (hF : F.natDegree ≤ d) (ha : a ≤ d) :
    twoDegree F s a ≤ degreeCost s * d := by
  refine max_le (degreeBound_le s hF ha) ?_
  calc
    _ ≤ s * d + s * d := Nat.add_le_add (Nat.mul_le_mul_left _ hF) (Nat.le_mul_of_pos_right s hd)
    _ = 2 * s * d := by rw [mul_assoc, two_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (Nat.succ_pos s)).trans
      (Nat.le_add_left _ _))

section PowerBounds

variable {B x y a b d : ℕ}

private theorem prod_le (hx : x ≤ B ^ a) (hy : y ≤ B ^ b) : x * y ≤ B ^ (a + b) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

private theorem power_le (hx : x ≤ B ^ a) (n : ℕ) : x ^ n ≤ B ^ (a * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx n

private theorem sum_le (hB : 2 ≤ B) (hx : x ≤ B ^ a) (hy : y ≤ B ^ a) :
    x + y ≤ B ^ (a + 1) := by
  rw [pow_succ']
  exact (Nat.add_le_add hx hy).trans ((two_mul _).symm.le.trans (Nat.mul_le_mul_right _ hB))

private theorem succ_le (hB : 2 ≤ B) (hx : x ≤ B ^ a) : 1 + x ≤ B ^ (a + 1) :=
  sum_le hB (show 0 < B ^ a from pow_pos (by omega) _) hx

private theorem power_le_of_degree (hx : 0 < x) (hd : b ≤ a * d) (h : x ^ d ≤ B) :
    x ^ b ≤ B ^ a := by
  refine (Nat.pow_le_pow_right hx hd).trans ?_
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h a

private theorem scale_le {s : ℕ} (hB : 2 ≤ B) (hx : x ≤ B ^ 2) :
    x ^ (2 * s - 1) + x ^ s * (1 + 2 * x) ^ (2 * s - 1) ≤ B ^ (10 * s + 1) := by
  have hB' : 0 < B := by omega
  have h₂ : 2 ≤ B ^ 1 := by rwa [pow_one]
  have hx' : 1 + 2 * x ≤ B ^ 4 := succ_le hB (prod_le h₂ hx)
  apply sum_le hB
  · exact (power_le hx _).trans (Nat.pow_le_pow_right hB' (by omega))
  · exact (prod_le (power_le hx _) (power_le hx' _)).trans
      (Nat.pow_le_pow_right hB' (by omega))

end PowerBounds

theorem firstCost_le {F : ℤ[X]} {d a B s : ℕ} (hF : F.natDegree ≤ d) (ha : a ≤ d)
    (hB : 2 ≤ B) (hs : s + 1 ≤ B) (h₂ : 2 ^ d ≤ B) (hM : mass F ≤ B) :
    (1 + blockCost F s (degreeBound F s a)) ^ (s + 1) ≤ B ^ firstCost s := by
  have hpow : 2 ^ F.natDegree ≤ B ^ 1 := by
    rw [pow_one]
    exact (Nat.pow_le_pow_right (by decide) hF).trans h₂
  have hx : mass F ≤ B ^ 1 := by rwa [pow_one]
  have hf : factorMass F ≤ B ^ 4 := succ_le hB (prod_le hpow (prod_le hpow hx))
  have hs' : s + 1 ≤ B ^ 1 := by rwa [pow_one]
  have hbase : (s + 1) * factorMass F ≤ B ^ 5 := prod_le hs' hf
  have hdeg := power_le_of_degree (by decide) (degreeBound_le s hF ha) h₂
  exact power_le (succ_le hB (prod_le (power_le hbase (2 * s)) hdeg)) (s + 1)

theorem twoMass_le {F A : ℤ[X]} {r t y : ℤ} {d B s : ℕ}
    (hF : F.natDegree ≤ d) (hA : A.natDegree ≤ d)
    (hB : 2 ≤ B) (hs : s + 1 ≤ B) (h₂ : 2 ^ d ≤ B) (hM : mass F ≤ B)
    (hr : (1 + r.natAbs) ^ d ≤ B)
    (ht : t.natAbs ≤ B ^ (2 * s)) (hy : y.natAbs ≤ B ^ (2 * s)) :
    twoMass F r y s A.natDegree (t.natAbs * mass A) ≤ B ^ totalCost s * (1 + mass A) := by
  have hr' : (1 + r.natAbs) ^ F.natDegree ≤ B ^ 1 := by
    rw [pow_one]
    exact (Nat.pow_le_pow_right (by omega) hF).trans hr
  have hshift : shiftMass F r ≤ B ^ 2 :=
    prod_le hr' (show mass F ≤ B ^ 1 by rwa [pow_one])
  have hscale := scale_le (s := s) hB hshift
  have hblock := firstCost_le hF hA hB hs h₂ hM
  have hrD := power_le_of_degree (by omega) (degreeBound_le s hF hA) hr
  have hcoef := prod_le (prod_le hrD hblock) ht
  have hy' : y.natAbs ≤ B ^ (degreeCost s + firstCost s + 2 * s) :=
    hy.trans (Nat.pow_le_pow_right (by omega) (by omega))
  unfold totalCost
  rw [pow_add, mul_assoc]
  apply Nat.mul_le_mul hscale
  unfold massBound
  rw [← mul_assoc, ← mul_assoc,
    mul_add, mul_one, add_comm _ y.natAbs]
  exact Nat.add_le_add hy' (Nat.mul_le_mul_right _ hcoef)

def multiplierCost (s : ℕ) := 2 * (2 * s - 1) + s * (s - 1)

section Group

variable {F : ℤ[X]} {ℓ s d k : ℕ} {α : ZMod (ℓ ^ (2 * s))} {r t : ℤ}

private theorem center_bound (h : Normalized F ℓ s α r t) (hd : 1 ≤ d) (hk : 2 ≤ k) :
    ℓ ≤ ℓ ^ (k * d) ∧ (1 + r.natAbs) ^ d ≤ ℓ ^ (k * d) := by
  have hp : 1 ≤ k * d := Nat.mul_pos (by omega) hd
  have he : (ℓ : ℤ) ^ 2 = (↑(ℓ ^ 2) : ℤ) := by rw [Nat.cast_pow]
  obtain ⟨h₀, h₁⟩ := h.center
  rw [he] at h₁
  constructor
  · exact (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right h.prime.pos hp)
  · have hr : 1 + r.natAbs ≤ ℓ ^ 2 := by omega
    rw [pow_mul]
    exact Nat.pow_le_pow_left (hr.trans (Nat.pow_le_pow_right h.prime.pos hk)) _

theorem Normalized.multiplier_le (h : Normalized F ℓ s α r t)
    (hd : 1 ≤ d) (hk : 2 ≤ k) (hF : F.natDegree ≤ d) (hM : mass F ≤ ℓ ^ (k * d)) :
    multiplier F r ℓ s ≤ ℓ ^ (k * d * multiplierCost s) := by
  obtain ⟨hℓ, hr⟩ := center_bound h hd hk
  have hb : (1 + r.natAbs) ^ F.natDegree ≤ ℓ ^ (k * d) :=
    (Nat.pow_le_pow_right (by omega) hF).trans hr
  have hshift : shiftMass F r ≤ (ℓ ^ (k * d)) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hb hM
  have hc := (Nat.factorial_le_pow s).trans (Nat.pow_le_pow_left (h.large.le.trans hℓ) s)
  rw [pow_mul]
  exact prod_le (h.denominator_le.trans (power_le hshift _)) (power_le hc _)

theorem Normalized.flatten_bound (h : Normalized F ℓ s α r t)
    (hd : 1 ≤ d) (hk : 2 ≤ k) (hF : F.natDegree ≤ d) (hM : mass F ≤ ℓ ^ (k * d))
    {A : ℤ[X]} (hA : A.natDegree ≤ d) :
    ∃ (y : ℤ) (G : ℤ[X]),
      0 ≤ y ∧ y < (ℓ : ℤ) ^ (2 * s) ∧
      atRoot F.derivative α ^ (2 * s) * atRoot (C t * A) α = (y : ZMod (ℓ ^ (2 * s))) ∧
      (multiplier F r ℓ s : ZMod (ℓ ^ (2 * s))) * y = atRoot A α ∧
      TwoPoint F (C t * A) G r y s (denominator F r ℓ s) ∧
      G.natDegree ≤ degreeCost s * d ∧
      mass G ≤ ℓ ^ (k * d * totalCost s) * (1 + mass A) := by
  obtain ⟨y, G, hy, hy', hz, hz', hG, hGd, hGM⟩ := h.flatten A
  refine ⟨y, G, hy, hy', hz, hz', hG, hGd.trans (twoDegree_le s hd hF hA), hGM.trans ?_⟩
  obtain ⟨hℓ, hr⟩ := center_bound h hd hk
  have hB : 2 ≤ ℓ ^ (k * d) := h.prime.two_le.trans hℓ
  have h₂ : 2 ^ d ≤ ℓ ^ (k * d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (h.prime.two_le.trans ((pow_one ℓ).symm.le.trans
      (Nat.pow_le_pow_right h.prime.pos (by omega)))) _
  have he : (ℓ : ℤ) ^ (2 * s) = (↑(ℓ ^ (2 * s)) : ℤ) := by rw [Nat.cast_pow]
  obtain ⟨ht, ht'⟩ := h.scale
  rw [he] at ht' hy'
  have htB := Nat.pow_le_pow_left hℓ (2 * s)
  rw [pow_mul]
  exact twoMass_le hF hA hB (h.large.trans_le hℓ) h₂ hM hr
    ((show t.natAbs ≤ ℓ ^ (2 * s) by omega).trans htB)
    ((show y.natAbs ≤ ℓ ^ (2 * s) by omega).trans htB)

end Group

end Consecutive.Flat
end
end
end FileFlatBounds

-- Runs.FlatFibre
section FileFlatFibre
section
noncomputable section

open Polynomial
open Consecutive.Fibre

namespace Consecutive.Flat

theorem mass_eq_coeffNorm (P : ℤ[X]) : (mass P : ℝ) = coeffNorm P := by
  rw [mass_range (Nat.lt_succ_self P.natDegree),
    coeffNorm_eq_sum (Nat.lt_succ_self P.natDegree), Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem atRoot_int {R : Type*} [CommRing R] (P : ℤ[X]) (x : ℤ) :
    atRoot P (x : R) = (↑(P.eval x) : R) :=
  eval_map_apply (Int.castRingHom R) _

theorem isUnit_of_not_dvd {ℓ n : ℕ} {a : ℤ}
    (hℓ : ℓ.Prime) (hn : 0 < n) (ha : ¬ (ℓ : ℤ) ∣ a) : IsUnit (a : ZMod (ℓ ^ n)) := by
  have ha' : ¬ ℓ ∣ a.natAbs := fun h => ha
    (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hℓ hn).mpr ha'
  rcases Int.natAbs_eq_iff.mp (rfl : a.natAbs = a.natAbs) with hp | hm
  · rw [hp, Int.cast_natCast]
    exact hu
  · rw [hm, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

theorem eval_fibre_int (d : ℕ) (a x : ℤ) :
    (fibrePolynomial ℤ d a).eval x =
      (d.factorial : ℤ) * (Ring.multichoose (x + 1) d - a) := by
  rw [fibrePolynomial, eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_C,
    Int.cast_id, mul_sub, factorial_mul_multichoose]

theorem fibre_simple {ℓ n d : ℕ} {x a : ℤ} (hℓ : ℓ.Prime) (hn : 0 < n)
    (hD : ¬ (ℓ : ℤ) ∣ (rising (1 : ℤ) d).derivative.eval x)
    (ha : (a : ZMod (ℓ ^ n)) = ↑(Ring.multichoose (x + 1) d)) :
    atRoot (fibrePolynomial ℤ d a) (x : ZMod (ℓ ^ n)) = 0 ∧
    IsUnit (atRoot (fibrePolynomial ℤ d a).derivative (x : ZMod (ℓ ^ n))) := by
  constructor
  · rw [atRoot_int, eval_fibre_int, Int.cast_mul, Int.cast_sub, ha, sub_self, mul_zero]
  · rw [fibrePolynomial_eq_rising, derivative_sub, derivative_C, sub_zero, atRoot_int]
    exact isUnit_of_not_dvd hℓ hn hD

theorem mass_rising_one (d : ℕ) : mass (rising (1 : ℤ) d) ≤ (d + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [rising_succ, pow_succ']
    refine (mass_mul _ _).trans (Nat.mul_le_mul ?_ (ih.trans (Nat.pow_le_pow_left (by omega) d)))
    refine (mass_add _ _).trans ?_
    rw [mass_X, mass_C]
    omega

def fibreCost (s : ℕ) := 2 * s + 3

theorem mass_fibre_le {d ℓ s : ℕ} {a : ℤ} (hd : 1 ≤ d) (hℓ : d < ℓ)
    (ha : a.natAbs ≤ (d + 1) * ℓ ^ (2 * s)) :
    mass (fibrePolynomial ℤ d a) ≤ ℓ ^ (fibreCost s * d) := by
  have hp : 0 < ℓ := by omega
  have hP := (mass_rising_one d).trans (Nat.pow_le_pow_left hℓ d)
  have hQ : mass (C ((d.factorial : ℤ) * (a : ℤ))) ≤ ℓ ^ (d + 1 + 2 * s) := by
    rw [mass_C, Int.natAbs_mul, Int.natAbs_natCast, add_assoc, pow_add, pow_add ℓ 1, pow_one]
    exact Nat.mul_le_mul ((Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left hℓ.le d))
      (ha.trans (Nat.mul_le_mul_right _ hℓ))
  rw [fibrePolynomial_eq_rising, Int.cast_id]
  refine (mass_sub _ _).trans ?_
  have hP' := hP.trans (Nat.pow_le_pow_right hp (by omega : d ≤ d + 1 + 2 * s))
  refine (Nat.add_le_add hP' hQ).trans ?_
  rw [← two_mul]
  apply (Nat.mul_le_mul_right _ (by omega : 2 ≤ ℓ)).trans
  rw [← pow_succ']
  apply Nat.pow_le_pow_right hp
  unfold fibreCost
  have hs := Nat.le_mul_of_pos_right (2 * s) hd
  rw [add_mul]
  omega

end Consecutive.Flat
end
end
end FileFlatFibre

-- Runs.FlatHensel
section FileFlatHensel
section
noncomputable section

open Polynomial

namespace Consecutive.Flat

theorem simple_root_unique {R : Type*} [CommRing R] {F : R[X]} {x y : R}
    (hx : F.eval x = 0) (hD : IsUnit (F.derivative.eval x)) (hy : F.eval y = 0)
    (hn : IsNilpotent (x - y)) : y = x := by
  obtain ⟨H, hH⟩ := dvd_iff_isRoot.mpr (show F.IsRoot x from hx)
  have hu : IsUnit ((taylor y H).eval (x - y)) := by
    rw [taylor_eval_sub]
    rw [hH, derivative_mul] at hD
    simpa using hD
  have hv := unit_coeff_zero hn hu
  rw [taylor_coeff_zero] at hv
  rw [hH, eval_mul, eval_sub, eval_X, eval_C, hv.mul_left_eq_zero, sub_eq_zero] at hy
  exact hy

variable {ℓ n : ℕ} [hℓ : Fact ℓ.Prime]

theorem toZModPow_zero_iff {x : ℤ_[ℓ]} :
    PadicInt.toZModPow n x = 0 ↔ (ℓ : ℤ_[ℓ]) ^ n ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem norm_lt_of_reduces_to_zero {x : ℤ_[ℓ]} (hn : 0 < n)
    (hx : PadicInt.toZModPow n x = 0) : ‖x‖ < 1 :=
  (PadicInt.norm_lt_one_iff_dvd _).mpr
    ((dvd_pow_self _ hn.ne').trans (toZModPow_zero_iff.mp hx))

theorem nilpotent_of_norm_lt {x : ℤ_[ℓ]} (hx : ‖x‖ < 1) (n : ℕ) :
    IsNilpotent (PadicInt.toZModPow n x) := by
  obtain ⟨u, hu⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp hx
  refine ⟨n, ?_⟩
  rw [hu, map_mul, map_natCast, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

theorem unit_of_reduces_to_unit {x : ℤ_[ℓ]} (hn : 0 < n)
    (hx : IsUnit (PadicInt.toZModPow n x)) : IsUnit x := by
  have : Fact (1 < ℓ ^ n) := ⟨one_lt_pow₀ hℓ.out.one_lt hn.ne'⟩
  by_contra h
  exact (nilpotent_of_norm_lt (PadicInt.not_isUnit_iff.mp h) n).not_isUnit hx

theorem hensel_lift {F : ℤ[X]} {α : ZMod (ℓ ^ n)} (hn : 0 < n)
    (hF : atRoot F α = 0) (hD : IsUnit (atRoot F.derivative α)) :
    ∃ z : ℤ_[ℓ], atRoot F z = 0 ∧ IsUnit (atRoot F.derivative z) ∧
      PadicInt.toZModPow n z = α ∧
      ∀ w : ℤ_[ℓ], atRoot F w = 0 → PadicInt.toZModPow n w = α → w = z := by
  let g : ℤ_[ℓ] →+* ZMod (ℓ ^ n) := PadicInt.toZModPow n
  let x : ℤ_[ℓ] := α.val
  have hx : g x = α := by
    unfold x
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hxF : g (atRoot F x) = 0 := by rw [map_atRoot, hx, hF]
  have hxD : IsUnit (g (atRoot F.derivative x)) := by rw [map_atRoot, hx]; exact hD
  have hval := norm_lt_of_reduces_to_zero hn hxF
  have hder := PadicInt.isUnit_iff.mp (unit_of_reduces_to_unit hn hxD)
  have h : ‖atRoot F x‖ < ‖atRoot F.derivative x‖ ^ 2 := by
    rw [hder, one_pow]
    exact hval
  have hae (P : ℤ[X]) (w : ℤ_[ℓ]) : aeval w P = atRoot P w := by
    rw [← eval_map_algebraMap, algebraMap_int_eq]
  have hh : ‖aeval x F‖ < ‖aeval x F.derivative‖ ^ 2 := by
    rw [hae, hae]
    exact h
  obtain ⟨z, hz, hzx, hzD, huniq⟩ := hensels_lemma hh
  simp only [hae, hder] at hz hzx hzD huniq
  refine ⟨z, hz, PadicInt.isUnit_iff.mpr hzD, ?_, ?_⟩
  · have hz' : atRoot F (g z) = 0 := by rw [← map_atRoot, hz, map_zero]
    have hn' : IsNilpotent (α - g z) := by
      rw [← hx, ← map_sub]
      apply nilpotent_of_norm_lt
      rwa [norm_sub_rev]
    apply simple_root_unique hF _ hz' hn'
    rw [derivative_map]
    exact hD
  · intro w hw hw'
    apply huniq w hw
    apply norm_lt_of_reduces_to_zero hn
    rw [map_sub, hw', hx, sub_self]

end Consecutive.Flat
end
end
end FileFlatHensel
