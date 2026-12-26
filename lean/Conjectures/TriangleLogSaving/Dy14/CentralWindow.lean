import Conjectures.TriangleLogSaving.Dy14.ResidueTable
import Mathlib.Data.Nat.Prime.Basic

/-! The central interval and the paired sift. All endpoints use natural
    division. Reflection is exact when the scale is a multiple of eight. -/

namespace ResidueTable

open Finset

def window (X : ℕ) : Finset ℕ := Icc (3 * X / 8) (5 * X / 8)

def sifted (X y : ℕ) : Finset ℕ :=
  (window X).filter fun m => y < m.minFac ∧ y < (X - m).minFac

def reflectedPrimes (X y : ℕ) : Finset ℕ :=
  (sifted X y).filter fun m => Nat.Prime (X - m)

def nonprimes (A : Finset ℕ) : Finset ℕ :=
  A.filter fun m => ¬ Nat.Prime m

open scoped Classical in
noncomputable def closure (D : ℕ) (J U : Finset ℕ) : Finset ℕ :=
  J.filter fun m => Covered D U m

variable {X y k m D : ℕ} {A U J : Finset ℕ}

theorem mem_window : m ∈ window X ↔ 3 * X / 8 ≤ m ∧ m ≤ 5 * X / 8 :=
  mem_Icc

theorem window_le (h : m ∈ window X) : m ≤ X := by
  obtain ⟨_, hm⟩ := mem_window.mp h
  omega

theorem window_card (h : 8 ∣ X) : (window X).card = X / 4 + 1 := by
  rw [window, Nat.card_Icc]
  omega

theorem reflect_mem_window (h : 8 ∣ X) (hm : m ∈ window X) : X - m ∈ window X := by
  rw [mem_window] at hm ⊢
  omega

theorem dyadic_eight (hk : 3 ≤ k) : 8 ∣ 2 ^ k :=
  show 2^3 ∣ (2:ℕ)^k from pow_dvd_pow 2 hk

theorem mem_sifted :
    m ∈ sifted X y ↔ m ∈ window X ∧ y < m.minFac ∧ y < (X - m).minFac :=
  mem_filter

theorem reflect_mem_sifted (h : 8 ∣ X) (hm : m ∈ sifted X y) : X - m ∈ sifted X y := by
  obtain ⟨hi, hl, hr⟩ := mem_sifted.mp hm
  exact mem_sifted.mpr ⟨reflect_mem_window h hi, hr, by rwa [Nat.sub_sub_self (window_le hi)]⟩

theorem mem_nonprimes : m ∈ nonprimes A ↔ m ∈ A ∧ ¬ Nat.Prime m := mem_filter

open scoped Classical in
theorem mem_closure : m ∈ closure D J U ↔ m ∈ J ∧ Covered D U m := mem_filter

theorem subset_closure (h : U ⊆ J) : U ⊆ closure D J U := by
  intro m hm
  exact mem_closure.mpr ⟨h hm, fun _ _ => ⟨m, hm, rfl⟩⟩

theorem closure_mono_moduli {H : ℕ} (h : H ≤ D) :
    closure D J U ⊆ closure H J U := by
  intro m hm
  obtain ⟨hj,hv⟩ := mem_closure.mp hm
  refine mem_closure.mpr ⟨hj, fun d hd => hv d ?_⟩
  exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans h⟩

theorem Same.subset_closure (h : Same D A U) (ha : A ⊆ J) :
    A ⊆ closure D J U := by
  intro m hm
  exact mem_closure.mpr ⟨ha hm, h.covered hm⟩

/-- The local admissibility checks impose no additional constraints
    once the table matches. The reference set may be smaller than U. -/
theorem Same.nonprimes_iff {T : Finset ℕ} (h : Same D A T) (ht : T ⊆ U) :
    A ⊆ nonprimes (closure D J U) ↔ A ⊆ nonprimes J := by
  constructor
  · intro ha m hm
    obtain ⟨hv,hn⟩ := mem_nonprimes.mp (ha hm)
    exact mem_nonprimes.mpr ⟨(mem_closure.mp hv).1, hn⟩
  intro ha m hm
  obtain ⟨hj,hn⟩ := mem_nonprimes.mp (ha hm)
  refine mem_nonprimes.mpr ⟨mem_closure.mpr ⟨hj, ?_⟩, hn⟩
  intro d hd
  obtain ⟨n,hn',eq⟩ := h.covered hm d hd
  exact ⟨n, ht hn', eq⟩

end ResidueTable
