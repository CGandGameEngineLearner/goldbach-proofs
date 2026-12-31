import Conjectures.TriangleLogSaving.Gv06.Frame

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairG

open scoped Topology

open CellP

def lot (N b l q r a c : ℕ) := (residue N l (l+b) q r a c).filter Nat.Prime
def charge (N b q a c : ℕ) : ℝ := (b:ℝ) / (Nat.totient q:ℝ) * dens N q a c

def Fair (C : ℝ) (N b : ℕ) : Prop :=
  ∀ l q r a c : ℕ, b ≤ l → l+b ≤ N → 0 < q → (q:ℝ) ≤ tau N ^ 12 →
    r.Coprime q → (∀ p ∈ oddP (boundP N), p ∣ q → (r+a) % p ≠ c % p) →
    let H := charge N b q a c
    let L := lot N b l q r a c
    (N:ℝ) ≤ C * tau N * q * H ∧ H ≤ 2 * tau N^2 * L.card ∧
    (L.card:ℝ) * tau N^2 ≤ 4 * H ∧ 10000 * tau N ≤ (L.card:ℝ)

theorem frame_t {N b m Q : ℕ} (h : Frame N b m Q) : 0 < tau N := by linarith [h.tl]
theorem frame_sq {N b m Q : ℕ} (h : Frame N b m Q) : tau N ^ 2 = Real.log N :=
  Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast show 1 ≤ N by have := h.lo; have := h.bn; omega))

theorem town {N b m Q : ℕ} (h : Frame N b m Q) : 1 ≤ (1:ℝ) * tau N ^ 12 := by
  rw [one_mul]
  exact one_le_pow₀ (by linarith [h.tl])

end PairG
