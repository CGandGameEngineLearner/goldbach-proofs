import Conjectures.TriangleLogSaving.Gu06.CRT
import Conjectures.TriangleLogSaving.Gu06.Defs

open Finset Real Filter
open scoped Classical
noncomputable section
namespace RoughH

def windowH (n : ℕ) (l : ℝ) (D : Finset ℤ) :=
  (cloud n l D).filter fun x => n ≤ 4*x ∧ 32*x ≤ 9*n

def residues (D : Finset ℤ) (p : ℕ) := D.image fun (a : ℤ) => (a : ZMod p)

def apt (D : Finset ℤ) := ∀ p : ℕ, p.Prime → (residues D p).card < p

private def marks (n : ℕ) (D : Finset ℤ) (p : ℕ) :=
  (residues D p).image fun a => ((a.val:ℤ) + (n/4+1:ℕ))

private theorem mark_inj (n : ℕ) (D : Finset ℤ) (p : ℕ) [NeZero p] :
    Set.InjOn (fun a : ℤ => -(a : ZMod p)) (↑(marks n D p) : Set ℤ) := by
  rintro a ha b hb hab
  obtain ⟨x, -, rfl⟩ := mem_image.mp ha
  obtain ⟨y, -, rfl⟩ := mem_image.mp hb
  simp only [neg_inj, Int.cast_add, add_left_inj, Int.cast_natCast, ZMod.natCast_zmod_val] at hab
  rw [hab]

theorem masks (n : ℕ) (D : Finset ℤ) (hD : apt D) (r : ℕ) (hr : D.card ≤ r) :
    ∃ G : ℕ → Finset ℤ, (∀ p : ℕ, p.Prime →
      Set.InjOn (fun a : ℤ => -(a : ZMod p)) (↑(G p) : Set ℤ) ∧ (G p).card ≤ r ∧ (G p).card < p) ∧
      ∀ i : ℕ, ∀ a ∈ D, ∀ p : ℕ, p.Prime → (p:ℤ) ∣ ((i+(n/4+1):ℕ):ℤ) + a →
        ∃ b ∈ G p, (p:ℤ) ∣ (i:ℤ)+b := by
  refine ⟨marks n D, fun p hp => have : NeZero p := ⟨hp.ne_zero⟩; ⟨mark_inj _ _ _, card_image_le.trans (card_image_le.trans hr),
    lt_of_le_of_lt card_image_le (hD p hp)⟩, ?_⟩
  intro i a ha p hp h
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨_, mem_image_of_mem _ (show (a : ZMod p) ∈ residues D p from mem_image_of_mem _ ha), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  push_cast at h ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination h

theorem deliver (n y : ℕ) (_hn : 1024 ≤ n) (l : ℝ) (hy : Real.exp l < y+1)
    (D : Finset ℤ) (hd : ∀ x : ℕ, n ≤ 4*x → 32*x ≤ 9*n → ∀ a ∈ D, ((x:ℤ)+a).natAbs ≠ 1)
    (G : ℕ → Finset ℤ)
    (hm : ∀ i : ℕ, ∀ a ∈ D, ∀ p : ℕ, p.Prime → (p:ℤ) ∣ ((i+(n/4+1):ℕ):ℤ) + a →
        ∃ b ∈ G p, (p:ℤ) ∣ (i:ℤ)+b) :
    ((range (n/64)).filter (fun i : ℕ => ∀ p ∈ y.primesLE, ¬ (∃ b ∈ G p, (p:ℤ) ∣ (i:ℤ)+b))).card ≤
    (windowH n l D).card := by
  refine card_le_card_of_injOn (fun i => i+(n/4+1)) ?_ ?_
  · intro i hi
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    have hx : n ≤ 4*(i+(n/4+1)) := by omega
    have hx' : 32*(i+(n/4+1)) ≤ 9*n := by omega
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), ?_⟩, hx, hx'⟩
    intro a ha
    let v := (((i+(n/4+1):ℕ):ℤ)+a).natAbs
    have hp : Nat.Prime v.minFac := Nat.minFac_prime (hd _ hx hx' a ha)
    have h : y < v.minFac := by
      by_contra! h
      apply hi' v.minFac (Nat.mem_primesLE.mpr ⟨h,hp⟩)
      exact hm i a ha _ hp (by rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]; exact Nat.minFac_dvd v)
    change l < Real.log (v.minFac:ℝ)
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos : (0:ℝ) < v.minFac)).mpr
      (hy.trans_le (by exact_mod_cast h))
  · intro i _ j _ h
    exact Nat.add_right_cancel h
