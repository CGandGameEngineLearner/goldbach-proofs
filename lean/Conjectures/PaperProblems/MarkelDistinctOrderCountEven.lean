import Mathlib

open Finset

private theorem even_card_filter_b35 {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {p : G → Prop} [DecidablePred p]
    (hp : ∀ x : G, p x → p x⁻¹) (hfix : ∀ x : G, p x → x⁻¹ ≠ x) :
    Even (Finset.univ.filter p).card := by
  have hsum : ∑ x ∈ Finset.univ.filter p, (1 : ZMod 2) = 0 := by
    apply Finset.sum_involution (fun x _ => x⁻¹)
    · intro x hx
      decide
    · intro x hx _
      exact hfix x (Finset.mem_filter.mp hx).2
    · intro x hx
      simp
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hp x (Finset.mem_filter.mp hx).2⟩
  have hz : ((Finset.univ.filter p).card : ZMod 2) = 0 := by
    simpa using hsum
  exact ZMod.natCast_eq_zero_iff_even.mp hz

theorem Conjectures.PaperProblems.MarkelDistinctOrderCountEven : ∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ k : ℕ, 2 < k → Even (Nat.card {x : G // orderOf x = k}) := by
  intro G _ _ _ k hk
  classical
  have hconv : Nat.card {x : G // orderOf x = k}
      = (Finset.univ.filter (fun x : G => orderOf x = k)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hconv]
  apply even_card_filter_b35
  · intro x hx
    rw [orderOf_inv]
    exact hx
  · intro x hx hxx
    have hx2 : x ^ 2 = 1 := by
      rw [pow_two]
      exact inv_eq_iff_mul_eq_one.mp hxx
    have hdvd : orderOf x ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hx2
    have hle : orderOf x ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
