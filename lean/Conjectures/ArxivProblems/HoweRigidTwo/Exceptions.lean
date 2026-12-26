import Conjectures.ArxivProblems.HoweRigidTwo.Long

/-! A uniform bound on auxiliary primes that could have a quadratic obstruction. -/

open Finset
open scoped BigOperators Classical
namespace RigidTwo.Symbols
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X s Y z width C cap b T H P Q : ℕ}
    {p : ι → ℕ} [∀ i, Fact (p i).Prime] {w : ι → ℝ}

def Budget (X s Y z width C cap : ℕ) : Prop :=
  ∃ b T H P Q : ℕ, 1 ≤ z ∧ 1 ≤ T ∧ 1 ≤ H ∧ Y ≤ 2^b ∧ T ≤ 2^b ∧
    Periods.Window X s P z ∧ Periods.Window X s Q T ∧
    H*(16*(2*b+1)*2^width*T) ≤ P ∧ H*(512*(b+1)^2) ≤ Q ∧
    C*(2*Y) ≤ cap*H

theorem Budget.reduce {s' C' cap' : ℕ} (a : Budget X s Y z width C cap)
    (hs : s ≤ s') (hc : C' ≤ C) (hq : cap ≤ cap') :
    Budget X s' Y z width C' cap' := by
  obtain ⟨b,T,H,P,Q,hz,ht,hh,hy,ht',hp,hq',h₁,h₂,h₃⟩ := a
  exact ⟨b,T,H,P,Q,hz,ht,hh,hy,ht',hp.extend hs le_rfl,hq'.extend hs le_rfl,h₁,h₂,
    (Nat.mul_le_mul_right _ hc).trans (h₃.trans (Nat.mul_le_mul_right H hq))⟩

def Exceptional (p : ι → ℕ) [∀ i, Fact (p i).Prime] (w : ι → ℝ)
    (z width a : ℕ) : Prop :=
  ∃ D : ℕ, z ≤ D ∧ Squarefree D ∧ D.primeFactors.card ≤ width ∧
    Large p w D ∧ D ∣ a^2-1

private theorem save {n A : ℕ} (ha : 0 < A) (h₁ : n*P ≤ A*Y) (h₂ : H*A ≤ P) :
    n*H ≤ Y := by
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [show A*(n*H) = n*(H*A) by ring]
  exact (Nat.mul_le_mul_left n h₂).trans h₁

theorem one_weight (d : Data X p w)
    (hz : 1 ≤ z) (ht : 1 ≤ T) (hy : Y ≤ 2^b) (ht' : T ≤ 2^b)
    (hp : Periods.Window X (Fintype.card ι) P z)
    (hq : Periods.Window X (Fintype.card ι) Q T)
    (h₁ : H*(16*(2*b+1)*2^width*T) ≤ P) (h₂ : H*(512*(b+1)^2) ≤ Q)
    (A : Finset ℕ) (ha : ∀ a ∈ A, 2 ≤ a ∧ a ≤ Y ∧ ∀ i, ¬p i ∣ a^2-1)
    (h : ∀ a ∈ A, Exceptional p w z width a) :
    A.card * H ≤ 2*Y := by
  let near (a : ℕ) := ∃ D : ℕ, z ≤ D ∧ D ≤ Y*T ∧ Squarefree D ∧
    D.primeFactors.card ≤ width ∧ Large p w D ∧ D ∣ a^2-1
  have hn := short d hp hz ht hy ht' (A.filter near) (fun a hh =>
    ⟨(show 1 ≤ 2 by decide).trans (ha a (mem_filter.mp hh).1).1,
      (ha a (mem_filter.mp hh).1).2.1⟩) (fun a hh => (mem_filter.mp hh).2)
  have hf := long d hq ht hy (A.filter (fun a => ¬near a))
    (fun a hh => ha a (mem_filter.mp hh).1) (by
      intro a h'
      obtain ⟨ha',hnot⟩ := mem_filter.mp h'
      obtain ⟨D,hzD,hsq,hc,hl,hd⟩ := h a ha'
      refine ⟨D,le_of_not_ge ?_,hl,hd⟩
      exact fun hh => hnot ⟨D,hzD,hh,hsq,hc,hl,hd⟩)
  rw [← card_filter_add_card_filter_not near,add_mul,two_mul]
  exact Nat.add_le_add (save (by positivity) hn h₁) (save (by positivity) hf h₂)

theorem exceptions (W : κ → ι → ℝ) (d : ∀ k, Data X p (W k))
    (budget : Budget X s Y z width C cap) (hs : s ≤ Fintype.card ι) (hc : Fintype.card κ ≤ C)
    (A : Finset ℕ) (ha : ∀ a ∈ A, 2 ≤ a ∧ a ≤ Y ∧ ∀ i, ¬p i ∣ a^2-1)
    (h : ∀ a ∈ A, ∃ k, Exceptional p (W k) z width a) : A.card ≤ cap := by
  obtain ⟨b,T,H,P,Q,hz,ht,hh,hy,ht',hp,hq,h₁,h₂,h₃⟩ := budget.reduce hs hc le_rfl
  let U (k : κ) := A.filter (Exceptional p (W k) z width)
  have hU : A ⊆ univ.biUnion U := by
    intro a ha'
    obtain ⟨k,hk⟩ := h a ha'
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨ha',hk⟩⟩
  apply Nat.le_of_mul_le_mul_right _ hh
  refine (Nat.mul_le_mul_right H ((card_le_card hU).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  have he (k : κ) (_ : k ∈ univ) := one_weight (d k) hz ht hy ht' hp hq h₁ h₂ (U k)
    (fun a hx => ha a (mem_filter.mp hx).1) (fun a hx => (mem_filter.mp hx).2)
  refine (sum_le_sum he).trans ?_
  rw [sum_const,smul_eq_mul,card_univ]
  exact h₃

end
end RigidTwo.Symbols
