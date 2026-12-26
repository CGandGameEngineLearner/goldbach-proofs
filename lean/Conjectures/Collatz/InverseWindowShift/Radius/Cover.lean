import Conjectures.Collatz.InverseWindowShift.Radius.Tail

namespace IRAD
open Finset Branch26 IEB

def hits (n m k y H : ℕ) :=
  (Ico (2^n) (2^(n+1))).filter fun x => X n x = y ∧ 2^n*y < 3^k*x + 2^m*H

def dense (k l z r : ℕ) :=
  (fibre k l z).filter fun x => W (l-2*r) x + r ≤ k

variable {k l n m z y H r x : ℕ}

theorem lower_cover (hl : l ≤ n) (hm : 2^l ≤ 2^m * H)
    (hlo : 3^k < y) (hhi : y < 2*3^k) :
    F k l (2^(n-l)*y) ≤ (hits n m k y H).card +
      ∑ r ∈ Icc 1 k, (dense k l (2^(n-l)*y) r).card := by
  let z := 2^(n-l)*y
  have sub : fibre k l z ⊆ hits n m k y H ∪ (Icc 1 k).biUnion (dense k l z) := by
    intro x hx
    rw [mem_union]
    by_cases hd : ∃ r, 1 ≤ r ∧ r ≤ k ∧ W (l-2*r) x + r ≤ k
    · obtain ⟨r,hr,hu,hw⟩ := hd
      exact Or.inr (mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨hr,hu⟩,mem_filter.mpr ⟨hx,hw⟩⟩)
    push Not at hd
    obtain ⟨_,he,hw⟩ := in_fibre.mp hx
    have ht := remainder hw hd
    have hb : X n x = y := by
      have hx' := (no_odd (x:=X l x) (n:=n-l) (z:=y)).mpr he
      rw [← (block l (n-l) x).1,Nat.add_sub_of_le hl] at hx'
      exact hx'.1
    have ha : 2^n*y = 3^k*x+R l x := by
      rw [← hw,← affine,he]
      unfold z
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hl]
    have hn : 2^l ≤ 2^n := Nat.pow_le_pow_right (by decide) hl
    have hp : 0 < 3^k := by positivity
    refine Or.inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,hb,by omega⟩)
    · apply Nat.le_of_mul_le_mul_left _ hp
      have hv := Nat.mul_le_mul_left (2^n) hlo
      rw [Nat.mul_succ,mul_comm (2^n) (3^k)] at hv
      omega
    · apply Nat.lt_of_mul_lt_mul_left (a:=3^k)
      have hv := Nat.mul_lt_mul_of_pos_left hhi (by positivity : 0 < 2^n)
      rw [show 2^n*(2*3^k) = 3^k*2^(n+1) by ring] at hv
      omega
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

theorem upper_cover (hl : l ≤ n) (hm : n = l ∨ 2^m * H ≤ 2^l)
    (hlo : 3^k < y) (hhi : y < 2*3^k) :
    (hits n m k y H).card ≤ F k l (2^(n-l)*y) := by
  change _ ≤ (fibre _ _ _).card
  apply card_le_card
  intro x hx
  obtain ⟨hx,he,hr⟩ := mem_filter.mp hx
  have hw := weight hx (by rw [he];exact hlo) (by rw [he];exact hhi)
  refine in_fibre.mpr ⟨lt_of_lt_of_le (by positivity) (mem_Ico.mp hx).1,?_⟩
  rcases hm with rfl|hm
  · simp [he,hw]
  have ha := affine n x
  rw [he,hw] at ha
  have ht : R n x < 2^l := by omega
  simpa only [he,hw] using freeze_tail hl ht

end IRAD
