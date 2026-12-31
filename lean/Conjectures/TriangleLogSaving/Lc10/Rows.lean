import Mathlib

namespace LCTen

open Finset
open scoped Classical

def N : ℕ := 82990547640
def k : ℕ := 3^20
def col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
/-- Use choice to keep the enormous finite table out of the normalizer. -/
noncomputable def wrap {α : Type} (s : α) : α := Classical.choose (show ∃ t : α, t = s from ⟨s,rfl⟩)

theorem unwrap {α : Type} (s : α) : wrap s = s :=
  Classical.choose_spec (show ∃ t : α, t = s from ⟨s,rfl⟩)

noncomputable def A := wrap ((Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x)
def rows := fun S : Finset ℕ => S.biUnion col
noncomputable def V := fun (D x : ℕ) => wrap ((Finset.Icc 2 D).filter fun p => p.Prime ∧ p ∣ x)
noncomputable def obs := fun (D : ℕ) (R : Finset ℕ) => R.biUnion fun x => R.image fun y => V D x ∩ V D y
noncomputable def R := wrap (rows A)
def D : ℕ := 9218586
noncomputable def B := wrap (obs D R)

def X (j i : ℕ) := N/4 + 1 + 2*(j+k*i)


theorem row_of_col {j i : ℕ} (h : j ∈ A) (hi : i < 3) : X j i ∈ R := by
  unfold R rows
  simp only [unwrap]
  exact mem_biUnion.mpr ⟨j, h, mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩⟩

private lemma row_bounds {x : ℕ} (hx : x ∈ R) :
    N ≤ 4*x ∧ 2*x < N ∧ N < x.minFac^3 := by
  unfold R rows at hx
  simp only [unwrap] at hx
  obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
  unfold A at hj
  simp only [unwrap] at hj
  have h := (mem_filter.mp hj).2 x hxj
  exact ⟨h.1, h.2.1, h.2.2.2.1⟩

private lemma row_eq_mul {x p q : ℕ} (hx : x ∈ R) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hpx : p ∣ x) (hqx : q ∣ x) : x = p*q := by
  obtain ⟨hl, hu, hc⟩ := row_bounds hx
  obtain ⟨r, he⟩ := Nat.Prime.dvd_mul_of_dvd_ne hne hp hq hpx hqx
  have hr : r ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    have hN : 0 < N := by decide
    omega
  by_cases hr1 : r = 1
  · simpa only [hr1, mul_one] using he
  have hmr := Nat.minFac_le_of_dvd (show 2 ≤ r by omega)
    (show r ∣ x from ⟨p*q, by rw [mul_comm, he]⟩)
  have hle : x.minFac^3 ≤ x := by
    calc
      x.minFac^3 = x.minFac*x.minFac*x.minFac := by rw [pow_succ, pow_two]
      _ ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul (Nat.minFac_le_of_dvd hp.two_le hpx)
        (Nat.minFac_le_of_dvd hq.two_le hqx)) hmr
      _ = x := he.symm
  omega

private lemma obs_pair {x y : ℕ} (hx : x ∈ R) (hy : y ∈ R) : V D x ∩ V D y ∈ B := by
  unfold B obs
  simp only [unwrap]
  exact mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨y, hy, rfl⟩⟩

theorem singleton_of_pair {x y p : ℕ} (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y)
    (hp : p.Prime) (hle : p ≤ D) (hpx : p ∣ x) (hpy : p ∣ y) : {p} ∈ B := by
  have he : V D x ∩ V D y = {p} := by
    unfold V
    simp only [unwrap]
    ext q
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hqx, hqy⟩
      obtain ⟨_, hq, hd⟩ := mem_filter.mp hqx
      by_contra hn
      exact hxy ((row_eq_mul hx hp hq (Ne.symm hn) hpx hd).trans
        (row_eq_mul hy hp hq (Ne.symm hn) hpy (mem_filter.mp hqy).2.2).symm)
    · rintro rfl
      exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hle⟩, hp, hpx⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hle⟩, hp, hpy⟩⟩
  exact he ▸ obs_pair hx hy

theorem empty_of_prime {x : ℕ} (hx : x ∈ R) (hp : x.Prime) : ∅ ∈ B := by
  have hlt : D < x := by
    have h := (row_bounds hx).1
    have hD : 4*D < N := by decide
    omega
  have he : V D x = ∅ := by
    unfold V
    simp only [unwrap]
    apply eq_empty_of_forall_notMem
    intro p h
    obtain ⟨hI, hq, hd⟩ := mem_filter.mp h
    have hpx := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    exact hlt.not_ge (hpx ▸ (mem_Icc.mp hI).2)
  have hm := obs_pair hx hx
  rwa [inter_self, he] at hm

end LCTen
