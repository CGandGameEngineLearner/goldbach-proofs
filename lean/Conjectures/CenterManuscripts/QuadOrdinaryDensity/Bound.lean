import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/- Apache-2.0. Each divisor gives at most six residue classes. -/
namespace OrdinaryQ
open Finset

def test (z g : ℤ) : ℤ :=
  (z^2-g^2)*(z^2-9*g^2)*(9*z^2-g^2)

def Covered (B p : ℕ) : Prop :=
  p = 3 ∨ ∀ z : ℤ, ¬ (p:ℤ) ∣ z → ∃ d : ℕ, d ∣ B ∧ (p:ℤ) ∣ test z d

inductive Win (m : ℕ) : ℕ → Prop
  | finish {B p : ℕ} (hp : p.Prime) (ho : 2 < p) (hf : ¬ p ∣ B)
      (hc : Covered B p) (hd : p*p ∣ m) : Win m B
  | more {B p : ℕ} (hp : p.Prime) (ho : 2 < p) (hf : ¬ p ∣ B)
      (hc : Covered B p) (hd : p ∣ m) (next : Win m (B*p)) : Win m B

theorem cover_bound {B p : ℕ} (hb : 0 < B) (hp : p.Prime) (ho : 2 < p)
    (hc : Covered B p) : p ≤ 6*B.divisors.card+1 := by
  classical
  have hd : 0 < B.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hb.ne'⟩⟩
  by_cases he : p = 3
  · omega
  have : Fact p.Prime := ⟨hp⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have h' : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 3) h'
    omega
  let f := fun x : ZMod p => 3*x
  let D := fun d : ℕ => (let u : ZMod p := d; {u,-u,3*u,-(3*u),9*u,-(9*u)} : Finset (ZMod p))
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ h3 h
  have hsub : univ.image f ⊆ insert 0 (B.divisors.biUnion D) := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    by_cases hx : x = 0
    · simp [hx,f]
    have hn : ¬ (p:ℤ) ∣ (x.val:ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact hx
    obtain ⟨d,hdb,ht⟩ := hc.resolve_left he x.val hn
    apply mem_insert_of_mem
    refine mem_biUnion.mpr ⟨d,Nat.mem_divisors.mpr ⟨hdb,hb.ne'⟩,?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at ht
    unfold test at ht
    push_cast at ht
    rw [ZMod.natCast_zmod_val, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero,
      show (9:ZMod p)*d^2 = (3*d)^2 by ring, show (9:ZMod p)*x^2 = (3*x)^2 by ring,
      sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg] at ht
    simp only [D, f,mem_insert,mem_singleton]
    rcases ht with ((e|e)|(e|e))|(e|e)
    · exact Or.inr (Or.inr (Or.inl (by rw [e])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [e]; ring))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [e]; ring)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [e]; ring)))))
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  have hD (d : ℕ) : (D d).card ≤ 6 := by
    dsimp [D]
    repeat' first | apply Nat.succ_le_succ | apply le_trans (card_insert_le _ _)
    simp
  have h1 := (card_le_card hsub).trans (card_insert_le _ _)
  rw [card_image_of_injective _ hf, card_univ, ZMod.card] at h1
  have h2 := (card_biUnion_le (s:=B.divisors) (t:=D)).trans
    (sum_le_sum (fun d _ => hD d))
  simp only [sum_const, smul_eq_mul] at h2
  omega

theorem div_count {B p : ℕ} (hp : p.Prime) (hf : ¬ p ∣ B) :
    (B*p).divisors.card = B.divisors.card*2 := by
  rw [(hp.coprime_iff_not_dvd.mpr hf).symm.card_divisors_mul,hp.divisors]
  simp [hp.ne_one.symm]

end OrdinaryQ
