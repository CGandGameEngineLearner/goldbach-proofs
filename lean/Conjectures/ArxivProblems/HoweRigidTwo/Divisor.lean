import Conjectures.ArxivProblems.HoweRigidTwo.Dyadic

/-! For a squarefree divisor of a²−1 the choices of signs at its prime
factors determine one residue class. -/

open Finset
open scoped BigOperators Classical
namespace RigidTwo.Symbols

theorem modEq_prime_prod {a b : ℕ} {S : Finset ℕ}
    (h : ∀ p ∈ S, Nat.Prime p) (hc : ∀ p ∈ S, a ≡ b [MOD p]) :
    a ≡ b [MOD ∏ p ∈ S, p] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert p S hp ih =>
    have hs (q : ℕ) (hq : q ∈ S) := h q (mem_insert_of_mem hq)
    rw [prod_insert hp]
    have hd : p.Coprime (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes (h p (mem_insert_self _ _)) (hs q hq)).mpr ?_
      rintro rfl
      contradiction
    exact (Nat.modEq_and_modEq_iff_modEq_mul hd).mp ⟨hc p (mem_insert_self _ _),
      ih hs (fun q hq => hc q (mem_insert_of_mem hq))⟩

theorem factor_sq (a : ℕ) : a^2-1 = (a-1)*(a+1) := by
  simpa [mul_comm] using Nat.sq_sub_sq a 1

theorem same_left {a b u : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hua : u ∣ a-1) (hub : u ∣ b-1) :
    a ≡ b [MOD u] :=
  ((Nat.modEq_iff_dvd' ha).mpr hua).symm.trans ((Nat.modEq_iff_dvd' hb).mpr hub)

theorem same_right {a b v : ℕ} (hva : v ∣ a+1) (hvb : v ∣ b+1) : a ≡ b [MOD v] :=
  Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
    ((Nat.modEq_zero_iff_dvd.mpr hva).trans (Nat.modEq_zero_iff_dvd.mpr hvb).symm)

theorem same_div {a b t : ℕ} (h : a ≡ b [MOD t]) (he : a/t = b/t) : a = b := by
  calc
    _ = a % t + t*(a/t) := (Nat.mod_add_div a t).symm
    _ = b % t + t*(b/t) := by rw [he,show a % t = b % t from h]
    _ = b := Nat.mod_add_div _ _

theorem roots {A : Finset ℕ} {Y D : ℕ} (hsq : Squarefree D)
    (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Y ∧ D ∣ a^2-1) :
    A.card ≤ (Y/D+1)*2^D.primeFactors.card := by
  let signs (a : ℕ) := D.primeFactors.filter (· ∣ a-1)
  have other {p a : ℕ} (hp : p ∈ D.primeFactors) (h : a ∈ A)
      (hn : p ∉ signs a) : p ∣ a+1 := by
    have hd := (Nat.dvd_of_mem_primeFactors hp).trans (ha a h).2.2
    rw [factor_sq] at hd
    exact ((Nat.prime_of_mem_primeFactors hp).dvd_mul.mp hd).resolve_left
      fun hx => hn (mem_filter.mpr ⟨hp,hx⟩)
  let A' := range (Y/D+1) ×ˢ D.primeFactors.powerset
  have he : A'.card = (Y/D+1)*2^D.primeFactors.card := by
    rw [card_product,card_range,card_powerset]
  rw [← he]
  apply card_le_card_of_injOn (fun a => (a/D,signs a))
  · intro a h
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (ha a h).2.1)),mem_powerset.mpr (filter_subset _ _)⟩
  · intro a h b h' heq
    have he1 : signs a = signs b := congrArg Prod.snd heq
    apply same_div _ (show a/D = b/D from congrArg Prod.fst heq)
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    apply modEq_prime_prod (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    intro p hp
    by_cases hv : p ∈ signs a
    · have hv' : p ∈ signs b := he1 ▸ hv
      exact same_left (ha a h).1 (ha b h').1 (mem_filter.mp hv).2 (mem_filter.mp hv').2
    · have hv' : p ∉ signs b := he1 ▸ hv
      exact same_right (other hp h hv) (other hp h' hv')

end RigidTwo.Symbols
