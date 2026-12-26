import Conjectures.ArxivProblems.HoweRigidTwo.Product

/-! The rigid congruence. Each of the old factors has p ≡ 5 modulo 8.
Removing 4 from p−1 and 2 from p+1 leaves coprime odd factors, so the
extra common factor of two is supplied by the prescribed modulus. -/

open Finset
open scoped BigOperators Classical
namespace RigidTwo.NeighbourProduct
open NeighbourFullNeighbours

theorem combine {p N : ℕ} (hp : p % 8 = 5)
    (h8 : N ≡ 1 [MOD 8]) (hl : N ≡ 1 [MOD p-1]) (hr : N ≡ 1 [MOD p+1]) :
    N ≡ 1 [MOD p^2-1] := by
  let u := (p-1)/4
  let v := (p+1)/2
  have hu : p-1 = 4*u := by unfold u; omega
  have hv : p+1 = 2*v := by unfold v; omega
  have h₂u : Nat.Coprime 2 u := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have h₂v : Nat.Coprime 2 v := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have hc : Nat.Coprime u v := by
    refine Nat.coprime_of_dvd fun q hq hd hd' => hq.not_dvd_one ?_
    have hh := Nat.dvd_sub hd' (hd.trans (Nat.dvd_mul_left u 2))
    rwa [show v - 2*u = 1 by omega] at hh
  have hcop : Nat.Coprime 8 (u*v) := (h₂u.mul_right h₂v).pow_left 3
  have he : p^2-1 = 8*(u*v) := by
    rw [Symbols.factor_sq,hu,hv]; ring
  rw [he]
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h8,
    (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨hl.of_dvd (hu.symm ▸ Nat.dvd_mul_left _ _),hr.of_dvd (hv.symm ▸ Nat.dvd_mul_left _ _)⟩⟩

theorem old {p d Q t N : ℕ} (hp : Residues p) (h : OldConditions p t d Q)
    (hd : 8 ∣ d) (h₁ : N ≡ 1 [MOD d]) (h₂ : N ≡ 1 [MOD Q]) :
    N ≡ 1 [MOD p^2-1] := by
  apply combine hp.1 (h₁.of_dvd hd) (h₁.of_dvd h.pred_dvd)
  obtain ⟨m,r,he,hm,hr,hc,_⟩ := h.succ_split
  rw [he]
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h₁.of_dvd hm,h₂.of_dvd hr⟩

def RigidWitness (N : ℕ) : Prop :=
  Squarefree N ∧ ∀ p ∈ N.primeFactors, ∀ j ∈ Icc 1 2, N ≡ 1 [MOD p^j-1]

theorem rigid_of_product {A B : Finset ℕ} {t d Q : ℕ}
    (h : ProductWitness A B t d Q) : RigidWitness (candidate A B) := by
  have he : (candidate A B).primeFactors = A ∪ B :=
    Nat.primeFactors_prod fun p hp => (h.primes p hp).1
  constructor
  · have hs := Nat.squarefree_prod_primeFactors (candidate A B)
    rw [he] at hs
    exact hs
  · intro p hp j hj
    rw [he] at hp
    have h₂ : candidate A B ≡ 1 [MOD p^2-1] := by
      rcases mem_union.mp hp with ha|hb
      · exact old (h.primes _ hp).2.2 (h.old p ha) h.modulus_dvd h.paid h.shared
      · exact h.auxiliary p hb
    have hh := mem_Icc.mp hj
    rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
    · rw [pow_one]
      exact h₂.of_dvd (by rw [Symbols.factor_sq]; exact Nat.dvd_mul_right _ _)
    · exact h₂

theorem physical {B A : Finset ℕ} {a t d Q R : ℕ}
    (hA : A.Nonempty) (hAB : A ⊆ B) (hout : a ∉ B)
    (ha : a.Prime ∧ 13 < a ∧ Residues a)
    (hp : ∀ p ∈ B, p.Prime ∧ 13 < p ∧ Residues p)
    (hd : 8 ∣ d) (hOld : ∀ p ∈ B, OldConditions p t d Q)
    (hs : ∃ m j : ℕ, a^2-1 = m*j*R ∧ m.Coprime j ∧ (m*j).Coprime R ∧ m ∣ d ∧ j ∣ Q)
    (h₁ : a * (∏ p ∈ A, p) ≡ 1 [MOD d])
    (h₂ : a * (∏ p ∈ A, p) ≡ 1 [MOD Q])
    (h₃ : a * (∏ p ∈ A, p) ≡ 1 [MOD R]) :
    ProductWitness A {a} t d Q := by
  have hn : a ∉ A := fun hm => hout (hAB hm)
  have hset : A ∪ {a} = insert a A := by ext; simp
  have hprod : candidate A {a} = a * (∏ p ∈ A, p) := by
    rw [candidate,hset,prod_insert hn]
  refine ⟨by simpa using hn,?_,?_,hd,hprod.symm ▸ h₁,hprod.symm ▸ h₂,
    fun p h => hOld _ (hAB h),?_⟩
  · rw [hset,card_insert_of_notMem hn]
    exact Nat.succ_le_succ (card_pos.mpr hA)
  · intro p h
    rcases mem_union.mp h with h|h
    · exact hp _ (hAB h)
    · exact (mem_singleton.mp h).symm ▸ ha
  · intro p h
    obtain rfl := mem_singleton.mp h
    obtain ⟨m,j,he,hc,hc',hm,hj⟩ := hs
    rw [hprod,he]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc').mp
      ⟨(Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h₁.of_dvd hm,h₂.of_dvd hj⟩,h₃⟩

end RigidTwo.NeighbourProduct
