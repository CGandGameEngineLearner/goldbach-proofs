import Conjectures.TriangleLogSaving.Gu01

-- Adapted our private GP06 draft. Discrepancy argument from Gu01 by kamyururi.
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
open Finset
open scoped Classical
namespace RoughH
theorem crtCount (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (D : ℕ → Finset ℤ)
    (hi : ∀ p ∈ P, Set.InjOn (fun a : ℤ => -(a : ZMod p)) (↑(D p) : Set ℤ))
    (m : ℕ) :
    |(((range m).filter (fun i : ℕ => ∀ p ∈ P, ∃ a ∈ D p, (p:ℤ) ∣ (i:ℤ)+a)).card : ℝ) -
      m * ∏ p ∈ P, ((D p).card:ℝ) / (p:ℝ)| ≤ ∏ p ∈ P, (p:ℝ) := by
  let q := ∏ p : P, p.val
  have : NeZero q := ⟨(prod_pos fun p _ => (hp p.val p.property).pos).ne'⟩
  let e : ZMod q ≃+* (∀ p : P, ZMod p.val) :=
    ZMod.prodEquivPi (fun p : P => p.val) fun i j hij =>
      (Nat.coprime_primes (hp _ i.property) (hp _ j.property)).mpr
        (fun h => hij (Subtype.ext h))
  let s := fun p : P => (D p.val).image fun a : ℤ => -(a : ZMod p.val)
  let F := fun x : ZMod q => e x ∈ Fintype.piFinset s
  have c : (univ.filter F).card = ∏ p ∈ P, (D p).card := by
    calc
      _ = (Fintype.piFinset s).card := card_equiv e.toEquiv (fun x => by
        simp only [mem_filter, mem_univ, true_and]; rfl)
      _ = ∏ p : P, (D p.val).card := by
        rw [Fintype.card_piFinset]
        exact prod_congr rfl fun p _ => card_image_of_injOn (hi _ p.property)
      _ = _ := prod_attach P (fun p => (D p).card)
  have eq : ((range m).filter (fun i : ℕ => ∀ p ∈ P, ∃ a ∈ D p, (p:ℤ) ∣ (i:ℤ)+a)) =
      ((Ico 0 m).filter fun i : ℕ => F (i : ZMod q)):= by
    rw [Nat.Ico_zero_eq_range]
    refine filter_congr fun i _ => ?_
    simp only [F, map_natCast, Fintype.mem_piFinset, Pi.natCast_apply, s, mem_image,
      Subtype.forall, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_natCast,
      neg_eq_iff_add_eq_zero, add_comm]
  have b : (univ.filter F).card ≤ q := by
    simpa only [card_univ, ZMod.card] using card_filter_le univ F
  have hq : q = ∏ p ∈ P, p := prod_attach P id
  rw [eq, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← hq, ← c]
  refine le_trans ?_ (Nat.cast_le.mpr b)
  simpa only [zero_add, div_mul_eq_mul_div, ← mul_div_assoc, mul_comm] using
    zmod_predicate_Ico_discrepancy q F 0 m

end RoughH
