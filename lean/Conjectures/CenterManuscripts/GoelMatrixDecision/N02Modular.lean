import Conjectures.CenterManuscripts.GoelMatrixDecision.N01FirstHit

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

variable {d H : ℕ} {A : Mat d} {v w : Vec d} {e : ℤ}

theorem dot_congr {x y : Vec d} (w : Vec d) (eq : ∀ i, x i ≡ y i [ZMOD e]) :
    w ⬝ᵥ x ≡ w ⬝ᵥ y [ZMOD e] :=
  Int.ModEq.sum fun i _ ↦ (eq i).mul_left _

theorem orbit_congr (A : Mat d) {m n : ℕ}
    (h : ∀ i, orbit A v m i ≡ orbit A v n i [ZMOD e]) (k : ℕ) (i : Fin d) :
    orbit A v (m+k) i ≡ orbit A v (n+k) i [ZMOD e] := by
  rw [orbit_add, orbit_add A v n]
  exact dot_congr ((A^k) i) h

def residue (he : 0 < e) (x : ℤ) : Fin e.natAbs :=
  ⟨(x % e).toNat, (Int.toNat_lt (Int.emod_nonneg _ he.ne')).2 (by
    rw [Int.natAbs_of_nonneg he.le]
    exact Int.emod_lt_of_pos _ he)⟩

theorem residue_eq (he : 0 < e) {x y : ℤ} (h : residue he x = residue he y) :
    x ≡ y [ZMOD e] := by
  have h' : (x % e).toNat = (y % e).toNat := congrArg Fin.val h
  unfold Int.ModEq
  have := Int.emod_nonneg x he.ne'
  have := Int.emod_nonneg y he.ne'
  omega

theorem modular_period (A : Mat d) (v : Vec d) (he : 0 < e) (bound : e.natAbs ≤ H) :
    ∃ p, 0 < p ∧ p ≤ H ^ d ∧ ∀ n ≥ H ^ d, ∀ i,
      orbit A v (n+p) i ≡ orbit A v n i [ZMOD e] := by
  let f (j : Fin (H^d+1)) := fun i : Fin d ↦ residue he (orbit A v j.val i)
  have card : Fintype.card (Fin d → Fin e.natAbs) < Fintype.card (Fin (H^d+1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_left bound _)
  obtain ⟨a, b, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  obtain ⟨k, l, lt, cap, h⟩ :
      ∃ k l : ℕ, k < l ∧ l ≤ H^d ∧ ∀ i, orbit A v l i ≡ orbit A v k i [ZMOD e] := by
    rcases lt_or_gt_of_ne ne with le|le
    · exact ⟨a.val, b.val, le, Nat.le_of_lt_succ b.isLt, fun i ↦ residue_eq he (congrFun same.symm i)⟩
    · exact ⟨b.val, a.val, le, Nat.le_of_lt_succ a.isLt, fun i ↦ residue_eq he (congrFun same i)⟩
  refine ⟨l-k, by omega, by omega, ?_⟩
  intro n hn i
  simpa only [show l+(n-k) = n+(l-k) by omega, show k+(n-k) = n by omega]
    using orbit_congr A h (n-k) i

theorem modular_line (A : Mat d) (v w : Vec d) (c : ℤ) (he : 0 < e)
    (bound : e.natAbs ≤ H) :
    ∃ p, 0 < p ∧ p ≤ H ^ d ∧ ∀ n ≥ H ^ d, ∀ j,
      w ⬝ᵥ orbit A v (n+p*j) - c ≡ w ⬝ᵥ orbit A v n - c [ZMOD e] := by
  obtain ⟨p, hp, pb, eq⟩ := modular_period A v he bound
  refine ⟨p, hp, pb, ?_⟩
  intro n hn j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ((dot_congr w (eq _ (hn.trans le_self_add))).sub_right c).trans ih

def modWindow (d H L : ℕ) := H^d * L

theorem through_index {n T L : ℕ} (A : Mat d) (v w : Vec d) (c : ℤ)
    (he : 0 < e) (bound : e.natAbs ≤ H) (hl : 0 < L)
    (late : T + H ^ d < n) (dv : e ∣ w ⬝ᵥ orbit A v n - c) :
    ∃ b p k : ℕ, T < b ∧ b ≤ T + H^d + modWindow d H L ∧ p ≤ modWindow d H L ∧
      n = b + p*k ∧ ∀ i, n ≡ b+p*i [MOD L] ∧ e ∣ w ⬝ᵥ orbit A v (b+p*i) - c := by
  obtain ⟨q, hq, qb, congr⟩ := modular_line A v w c he bound
  let p := q * L
  have hp : 0 < p := Nat.mul_pos hq hl
  have pb : p ≤ modWindow d H L := Nat.mul_le_mul_right _ qb
  let a := T + H^d + 1
  let b := a + (n-a) % p
  let k := (n-a)/p
  have cap : b ≤ T + H^d + modWindow d H L := by
    have := Nat.mod_lt (n-a) hp
    unfold b a at *
    omega
  have lo : T + H^d < b := Nat.le_add_right a _
  have eq : n = b+p*k := by
    have := Nat.div_add_mod (n-a) p
    dsimp only [a, b, k] at *
    omega
  have all (i) : w ⬝ᵥ orbit A v (b+p*i) - c ≡ w ⬝ᵥ orbit A v b - c [ZMOD e] := by
    rw [show p*i = q*(L*i) by unfold p; ring]
    exact congr _ (by omega) _
  have ml (i) : b+p*i ≡ b [MOD L] := by
    have le : L ∣ p*i := dvd_mul_of_dvd_left (dvd_mul_left L q) i
    simpa using (Nat.modEq_zero_iff_dvd.2 le).add_left b
  refine ⟨b, p, k, by omega, cap, pb, eq, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [eq]
    exact (ml k).trans (ml i).symm
  · rw [eq] at dv
    exact ((all i).trans (all k).symm).dvd_iff.mpr dv
end OrbitMeet
