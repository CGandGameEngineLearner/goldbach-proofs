import Conjectures.CenterManuscripts.GoelMatrixDecision.M01Characteristic

/-
SPDX-License-Identifier: Apache-2.0
Orbit intersection using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace OrbitMeet

open Matrix Recurrence

def Realized (d H : ℕ) (u : ℕ → ℤ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (A : Matrix ι ι ℤ) (v w : ι → ℤ),
    Fintype.card ι ≤ d ∧ MatBound H A ∧ VecBound H v ∧ VecBound H w ∧
      ∀ n, u n = w ⬝ᵥ orbit A v n

def firstCost (d H : ℕ) := charCost d H + d * H * (d * growth d H d * H)
def repeatStep (d : ℕ) := (2 * d ^ 4).factorial
def startAt (d H : ℕ) := zeroThreshold d (firstCost d H) + d
def searchAt (d H : ℕ) := startAt d H + repeatStep d

variable {d D B H n : ℕ} {u f : ℕ → ℤ}

theorem abs_bound {x : ℤ} (h : x.natAbs ≤ H) : |x| ≤ (H : ℤ) := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

theorem Realized.periodic (h : Realized d H u) :
    ZerosPeriodicFrom u (repeatStep d) (startAt d H) := by
  obtain ⟨ι, _, _, A, v, w, hd, ha, hv, hw, eq⟩ := h
  have sol : (equation A).IsSolution u := by rw [funext eq]; exact solution A v w
  have le : (equation A).order ≤ d := hd
  have coeff (i) : |(equation A).coeffs i| ≤ (firstCost d H : ℤ) :=
    abs_bound ((equation_coeff ha hd i).trans le_self_add)
  have init (i) (hi : i < (equation A).order) : |u i| ≤ (firstCost d H : ℤ) := by
    rw [eq]
    have h' := ha.orbit hv hd i
    have small : VecBound (d * growth d H d * H) (orbit A v i) :=
      h'.mono (by gcongr; exact growth_mono le_rfl le_rfl (hi.le.trans le))
    exact abs_bound ((hw.dot small hd).trans le_add_self)
  have z := zerosPeriodicFrom_of_isSolution sol le coeff init
  intro i j hi hj
  exact z i j ((Nat.add_le_add_left le _).trans_lt hi) ((Nat.add_le_add_left le _).trans_lt hj)

theorem Realized.simultaneous {ι : Type} {u : ι → ℕ → ℤ} (h : ∀ i, Realized d H (u i))
    (zero : ∀ i, u i n = 0) : ∃ k ≤ searchAt d H, ∀ i, u i k = 0 := by
  by_cases early : n ≤ startAt d H
  · exact ⟨n, early.trans le_self_add, zero⟩
  have pos : 0 < repeatStep d := Nat.factorial_pos _
  obtain ⟨k, ⟨lo, hi⟩, eq⟩ :
      ∃ k, (startAt d H < k ∧ k < startAt d H + 1 + repeatStep d) ∧
        k % repeatStep d = n % repeatStep d := by
    simpa only [Finset.mem_image, Finset.mem_Ico] using!
      (Nat.image_Ico_mod (startAt d H + 1) (repeatStep d)).superset
        (Finset.mem_range.2 (n.mod_lt pos))
  exact ⟨k, by unfold searchAt; omega, fun i ↦
    ((h i).periodic k n lo (by omega) eq).2 (zero i)⟩

theorem Realized.mono (h : Realized d H u) (hd : d ≤ D) (le : H ≤ B) : Realized D B u := by
  obtain ⟨ι, _, _, A, v, w, width, ha, hv, hw, eq⟩ := h
  exact ⟨ι, _, _, A, v, w, width.trans hd, ha.mono le, hv.mono le, hw.mono le, eq⟩

theorem Realized.of_eq (h : Realized d H u) (eq : ∀ n, u n = f n) : Realized d H f :=
  (funext eq) ▸ h

theorem Realized.observe {A : Mat d} {v w : Vec d} (ha : MatBound H A) (hv : VecBound H v)
    (hw : VecBound H w) : Realized d H (fun n ↦ w ⬝ᵥ orbit A v n) :=
  ⟨Fin d, inferInstance, inferInstance, A, v, w, (Fintype.card_fin _).le, ha, hv, hw, fun _ ↦ rfl⟩

theorem Realized.coord {A : Mat d} {v : Vec d} (ha : MatBound H A) (hv : VecBound H v)
    (hH : 1 ≤ H) (i : Fin d) : Realized d H (fun n ↦ orbit A v n i) := by
  have h : VecBound H (Pi.single (M := fun _ ↦ ℤ) i 1) := by
    intro j
    rw [Pi.single_apply]
    split <;> simp [hH]
  exact (Realized.observe ha hv h).of_eq fun n ↦ by simp [single_dotProduct]

theorem Realized.const {z : ℤ} (h : z.natAbs ≤ H) (hH : 1 ≤ H) :
    Realized 1 H (fun _ ↦ z) := by
  refine ⟨Unit, inferInstance, inferInstance, 1, fun _ ↦ z, fun _ ↦ 1, by simp, ?_,
    fun _ ↦ h, fun _ ↦ hH, ?_⟩
  · intro i j
    simp [Matrix.one_apply, hH]
  · intro n
    simp [orbit, dotProduct]
end OrbitMeet
