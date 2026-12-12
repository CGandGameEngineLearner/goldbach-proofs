import Mathlib

/-! A finite integer set splits into the odd and even multiples of the gcd
    of its differences from a member. -/

namespace Erdos963.IntegerSplit

/-- Nonempty binary fibers, with the larger fiber named first. -/
theorem exists_binary_fibers {A : Finset ℤ} (hA : 2≤A.card) :
    ∃ (X Y : Finset ℤ) (a g : ℤ), X∪Y=A ∧ Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧
      Y.card≤X.card ∧ g≠0 ∧ (∀ x∈X, 2*g∣x-a) ∧ (∀ y∈Y, 2*g∣y-(a+g)) := by
  classical
  obtain ⟨u,v,hu,hv,huv⟩ := Finset.one_lt_card_iff.mp (show 1<A.card by omega)
  let g : ℤ := A.gcd (fun x => x-u)
  have divides {x : ℤ} (hx : x∈A) : g∣x-u := Finset.gcd_dvd hx
  have hg : g≠0 := by
    intro hz
    have hd := divides hv
    rw [hz] at hd
    simpa using (huv (sub_eq_zero.mp (zero_dvd_iff.mp hd)).symm)
  have other : ∃ x∈A, ¬2*g ∣ x-u := by
    by_contra! hn
    have hd : 2*g∣g := Finset.dvd_gcd hn
    obtain ⟨j,hj⟩ := hd
    have hp : (1-2*j)*g=0 := by linear_combination hj
    have := (mul_eq_zero.mp hp).resolve_right hg
    omega
  obtain ⟨w,hw,hnw⟩ := other
  let X := A.filter (fun x => 2*g ∣ x-u)
  let Y := A.filter (fun x => ¬2*g ∣ x-u)
  have hXY : X∪Y=A := by
    ext x
    by_cases hx : 2*g∣x-u <;> simp [X,Y,hx]
  have hd : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  have hX : X.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨hu,by simp⟩⟩
  have hY : Y.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨hw,hnw⟩⟩
  have first (x : ℤ) (hx : x∈X) : 2*g∣x-u := (Finset.mem_filter.mp hx).2
  have second : ∀ y∈Y, 2*g∣y-(u+g) := by
    intro y hy
    obtain ⟨hyA,hn⟩ := Finset.mem_filter.mp hy
    obtain ⟨k,hk⟩ := divides hyA
    obtain ⟨j,hj|hj⟩ := Int.even_or_odd' k
    · exact (hn ⟨j,by linear_combination hk + g*hj⟩).elim
    · exact ⟨j,by linear_combination hk + g*hj⟩
  rcases le_total Y.card X.card with hyx|hxy
  · exact ⟨X,Y,u,g,hXY,hd,hX,hY,hyx,hg,first,second⟩
  · refine ⟨Y,X,u+g,g,(Finset.union_comm Y X).trans hXY,hd.symm,hY,hX,hxy,hg,second,?_⟩
    intro x hx
    obtain ⟨v,hv⟩ := first x hx
    exact ⟨v-1,by linear_combination hv⟩

#print axioms exists_binary_fibers

end Erdos963.IntegerSplit
