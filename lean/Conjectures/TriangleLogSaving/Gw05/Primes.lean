import Mathlib
import Conjectures.TriangleLogSaving.Gw05.Basic

namespace GW5
open Finset

namespace PrimeCert

/-- A balanced product of the next 2^k positive integers after x. -/
def cover : ℕ → ℕ → ℕ
  | 0, x => x + 1
  | k + 1, x => cover k x * cover k (x + 2^k)

theorem cover_dvd {k x p : ℕ} (hl : x < p) (hu : p ≤ x + 2^k) : p ∣ cover k x := by
  induction k generalizing x with
  | zero =>
    rw [cover]
    exact dvd_of_eq (by omega)
  | succ k ih =>
    rw [cover]
    rw [pow_succ] at hu
    by_cases h : p ≤ x + 2^k
    · exact dvd_mul_of_dvd_left (ih hl h) _
    · exact dvd_mul_of_dvd_right (ih (lt_of_not_ge h) (by omega)) _

theorem not_dvd_cover {k x p : ℕ} (hp : p.Prime) (hu : x + 2^k < p) :
    ¬p ∣ cover k x := by
  induction k generalizing x with
  | zero =>
    rw [cover]
    intro hd
    have := Nat.le_of_dvd (by omega : 0 < x + 1) hd
    omega
  | succ k ih =>
    rw [cover, hp.dvd_mul]
    rw [pow_succ] at hu
    exact not_or.mpr ⟨ih (by omega), ih (by omega)⟩

def product : ℕ := cover 13 0

theorem prime_iff {r : ℕ} (hl : 8192 < r) (hu : r ≤ 25000000) :
    r.Prime ↔ Nat.gcd r product = 1 := by
  change r.Prime ↔ Nat.Coprime r (cover 13 0)
  constructor
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (not_dvd_cover hp (by omega))
  · intro hc
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro p hp hpr hpd
    have hr : r ≤ (2^13)^2 := hu.trans (by decide)
    have hp' := hpr.trans (Nat.sqrt_le_sqrt hr)
    rw [Nat.sqrt_eq'] at hp'
    have hpc : p ∣ cover 13 0 := cover_dvd (by omega) (by simpa using hp')
    have he := Nat.eq_one_of_dvd_coprimes hc hpd hpc
    omega

theorem interval {y : ℕ} : y ∈ I ↔ 8000000 ≤ y ∧ y < 16000000 := by
  rw [I, mem_filter, mem_Icc]
  unfold n
  omega

theorem inB {y : ℕ} (hy : 8000000 ≤ y ∧ y < 16000000)
    (hg : Nat.gcd (n - y) product = 1) : y ∈ B := by
  have hl : 8192 < n - y := by unfold n; omega
  have hu : n - y ≤ 25000000 := by unfold n; omega
  exact mem_filter.mpr ⟨interval.mpr hy, (prime_iff hl hu).mpr hg⟩

theorem inA_iff {y : ℕ} (hy : y ∈ B) : y ∈ A ↔ Nat.gcd y product = 1 := by
  have hi := (mem_filter.mp hy).1
  have hb := interval.mp hi
  rw [A, mem_filter, and_iff_right hi]
  exact prime_iff (by omega) (by omega)

/-- Four reflected primes and three composite original positions. -/
def row (x : ℕ) : Bool :=
  decide (8000000 ≤ x ∧ x + c < 16000000 ∧
    Nat.gcd (n - x) product = 1 ∧ Nat.gcd (n - (x + c)) product = 1 ∧
    Nat.gcd (n - (x + a)) product = 1 ∧ Nat.gcd (n - (x + b)) product = 1 ∧
    Nat.gcd x product ≠ 1 ∧ Nat.gcd (x + c) product ≠ 1 ∧ Nat.gcd (x + a) product ≠ 1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem rows : xs.all row = true := by decide +kernel

theorem row_spec {x : ℕ} (hx : x ∈ X) :
    (x ∈ B ∧ x ∉ A) ∧ (x + c ∈ B ∧ x + c ∉ A) ∧
    (x + a ∈ B ∧ x + a ∉ A) ∧ x + b ∈ B := by
  have h := List.all_eq_true.mp rows x (List.mem_toFinset.mp hx)
  unfold row at h
  obtain ⟨hl, hu, g₀, gc, ga, gb, h₀, hc, ha⟩ := of_decide_eq_true h
  unfold c at hu
  have z₀ := inB (by omega) g₀
  have zc := inB (by unfold c; omega) gc
  have za := inB (by unfold a; omega) ga
  have zb := inB (by unfold b; omega) gb
  exact ⟨⟨z₀, fun h' => h₀ ((inA_iff z₀).mp h')⟩,
    ⟨zc, fun h' => hc ((inA_iff zc).mp h')⟩,
    ⟨za, fun h' => ha ((inA_iff za).mp h')⟩, zb⟩

theorem core_spec {y : ℕ} (hy : y ∈ K) : y ∈ B ∧ y ∉ A := by
  rcases mem_union.mp hy with h | h
  · exact (row_spec h).1
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact (row_spec hx).2.1

theorem left_spec {y : ℕ} (hy : y ∈ S) : y ∈ B ∧ y ∉ A := by
  rcases mem_union.mp hy with h | h
  · exact core_spec h
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact (row_spec hx).2.2.1

def selected : Finset ℕ :=
  ((xs.map fun x => x + b).filter fun y => Nat.gcd y product == 1).toFinset

theorem selected_spec {y : ℕ} :
    y ∈ selected ↔ y ∈ shift X b ∧ Nat.gcd y product = 1 := by
  simp only [selected, shift, X, List.mem_toFinset, List.mem_filter, List.mem_map,
    Finset.mem_image, beq_iff_eq]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem selected_card : selected.card = 44 := by decide +kernel

def isolatedAt (x y : ℕ) : Bool :=
  decide (y = x + b ∨ y < 8000000 ∨ 16000000 ≤ y ∨ Nat.gcd y product ≠ 1)

/-- The quotient of any point of I by m lies between 15 and 30 inclusive. -/
def isolated (x : ℕ) : Bool :=
  (List.range 16).all fun i => isolatedAt x ((x + b) % m + m * (i + 15))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem isolation : xs.all isolated = true := by decide +kernel

end PrimeCert

open PrimeCert

theorem subS : S ⊆ B := fun _ h => (left_spec h).1

theorem subT : T ⊆ B := by
  intro y hy
  rcases mem_union.mp hy with h | h
  · exact (core_spec h).1
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact (row_spec hx).2.2.2

theorem disAS : Disjoint A S := by
  exact Finset.disjoint_left.mpr fun _ ha hs => (left_spec hs).2 ha

theorem cardAT : (A ∩ T).card = 44 := by
  have he : A ∩ T = selected := by
    ext y
    rw [mem_inter, selected_spec]
    constructor
    · rintro ⟨ha, ht⟩
      refine ⟨?_, (inA_iff (subT ht)).mp ha⟩
      rcases mem_union.mp ht with hk | hb
      · exact ((core_spec hk).2 ha).elim
      · exact hb
    · rintro ⟨hb, hg⟩
      have ht : y ∈ T := mem_union.mpr (Or.inr hb)
      exact ⟨(inA_iff (subT ht)).mpr hg, ht⟩
  rw [he]
  exact selected_card

theorem iso : ∀ x ∈ X, ∀ y ∈ A, y % m = (x + b) % m → y = x + b := by
  intro x hx y hy hmod
  obtain ⟨hi, hp⟩ := mem_filter.mp hy
  have hb := interval.mp hi
  have hg := (prime_iff (r := y) (by omega) (by omega)).mp hp
  have hlow : 15 ≤ y / m := by unfold m; omega
  have hk : y / m - 15 ∈ List.range 16 := List.mem_range.mpr (by unfold m; omega)
  have hrep : (x + b) % m + m * (y / m - 15 + 15) = y := by
    rw [← hmod, Nat.sub_add_cancel hlow, Nat.mod_add_div]
  have h := List.all_eq_true.mp isolation x (List.mem_toFinset.mp hx)
  unfold isolated at h
  have hz := List.all_eq_true.mp h _ hk
  change isolatedAt x ((x + b) % m + m * (y / m - 15 + 15)) = true at hz
  rw [hrep] at hz
  unfold isolatedAt at hz
  rcases of_decide_eq_true hz with he | hlo | hhi | hc
  · exact he
  · omega
  · omega
  · exact (hc hg).elim

end GW5
