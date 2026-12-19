import Conjectures.OddPerfect.UpwardOrderUnconditional.MDIndex

/-! Finite reduction and special prime sets. The analytic hypothesis for
single factors only occurs for d dividing p-1 at a selected p. -/
namespace UpwardOrder.MD
open Finset
open scoped Classical
noncomputable section

def threshold (S : Finset ℕ) : ℕ := max 16 ((∏ p ∈ S, p)^2)

def relevant (S : Finset ℕ) (d : ℕ) : Prop :=
  1 < d ∧ Odd d ∧ ∃ p ∈ S, d ∣ p - 1

def FixedInputs (S : Finset ℕ) (X : ℕ) : Prop :=
  ∀ d, relevant S d → ∀ x : ℕ, x.Prime → X ≤ x →
    1000 * L (part S (phiVal d x)) ≤ 1001 * L x

variable {S : Finset ℕ} {x d X n : ℕ}

theorem relevant_finite (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) :
    {d | relevant S d}.Finite := by
  apply (finite_toSet (S.biUnion fun p => (p - 1).divisors)).subset
  rintro d ⟨_,_,p,hp,hd⟩
  have := (pr p hp).one_lt
  exact mem_biUnion.mpr ⟨p,hp,Nat.mem_divisors.mpr ⟨hd,by omega⟩⟩

theorem small_part (pr : ∀ p ∈ S, Nat.Prime p)
    (hx : x.Prime) (hX : threshold S ≤ x) (hd : 1 < d) (ho : Odd d)
    (avoid : ¬relevant S d) : 2 * L (part S (phiVal d x)) ≤ L x := by
  have h := part_bound pr hx.one_lt hd ho (fun p hp h => avoid ⟨hd,ho,p,hp,h⟩)
  have hsq := (Nat.pow_le_pow_left h 2).trans ((le_max_right _ _).trans hX)
  have hpos : 0 < phiVal d x :=
    lt_of_le_of_lt (Nat.zero_le _) (Polynomial.sub_one_lt_natAbs_cyclotomic_eval hd hx.one_lt.ne')
  have le := Lmono (pow_pos (Nat.pos_of_dvd_of_pos (part_dvd S hpos) hpos) 2) hsq
  rw [Lpow] at le
  norm_num at le
  exact le

theorem reduce_single (pr : ∀ p ∈ S, Nat.Prime p)
    (hX : threshold S ≤ X) (h : FixedInputs S X) : Single S X := by
  intro x hx hx' d hd ho
  by_cases hrel : relevant S d
  · exact h d hrel x hx hx'
  have hsmall := small_part pr hx (hX.trans hx') hd ho hrel
  linarith [Lpos hx.one_lt]

theorem reduce_separate (pr : ∀ p ∈ S, Nat.Prime p)
    (hX : threshold S ≤ X) (h : ¬relevant S 3) : Separate S X := by
  intro x _ hx _ hx' _ _ _ ha _
  have hh := small_part pr hx (hX.trans hx') (by decide : 1 < 3) (by decide) h
  rw [phi_three] at hh
  linarith [Lpos hx.one_lt]

theorem finite_bound (D : ℕ) (hodd : Odd n) (hn : n.Perfect)
    (pr : ∀ p ∈ S, Nat.Prime p) (hX : threshold S ≤ X)
    (hs : FixedInputs S X) (hsep : relevant S 3 → Separate S X) :
    ∃ V f, Packing n V f ∧ (marks n D V f).card = maxMarks n D ∧
      (maxMarks n D : ℝ) ≤ tiny X + 3 + 3 * (largeRows n S V f).card + 340 * drops n S V f := by
  apply md_bound D hodd hn ((le_max_left _ _).trans hX) (reduce_single pr hX hs)
  by_cases h : relevant S 3
  · exact hsep h
  exact reduce_separate pr hX h

theorem unconditional_bound (D : ℕ) (hodd : Odd n) (hn : n.Perfect)
    (pr : ∀ p ∈ S, Nat.Prime p) (hnone : ∀ d, ¬relevant S d) :
    ∃ V f, Packing n V f ∧ (marks n D V f).card = maxMarks n D ∧
      (maxMarks n D : ℝ) ≤ tiny (threshold S) + 3 +
        3 * (largeRows n S V f).card + 340 * drops n S V f :=
  finite_bound D hodd hn pr le_rfl (fun d hd => (hnone d hd).elim)
    (fun hd => (hnone _ hd).elim)

theorem three_five_inputs : Single {3,5} 225 ∧ Separate {3,5} 225 := by
  have pr : ∀ p ∈ ({3,5} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have hh : ∀ d, ¬relevant {3,5} d := by
    rintro d ⟨hd,ho,p,hp,hdiv⟩
    simp only [mem_insert,mem_singleton] at hp
    have le := Nat.le_of_dvd (show 0 < p-1 by omega) hdiv
    rw [Nat.odd_iff] at ho
    have : d = 3 := by omega
    subst d
    rcases hp with rfl | rfl <;> norm_num at hdiv
  have hX : threshold {3,5} ≤ 225 := by simp [threshold]
  exact ⟨reduce_single pr hX (fun d hd => (hh d hd).elim), reduce_separate pr hX (hh 3)⟩

theorem bound_three_five (D : ℕ) (hodd : Odd n) (hn : n.Perfect) :
    ∃ V f, Packing n V f ∧ (marks n D V f).card = maxMarks n D ∧
      (maxMarks n D : ℝ) ≤ tiny 225 + 3 +
        3 * (largeRows n {3,5} V f).card + 340 * drops n {3,5} V f := by
  exact md_bound D hodd hn (by decide : 16 ≤ 225) three_five_inputs.1 three_five_inputs.2

end
end UpwardOrder.MD
#print axioms UpwardOrder.MD.relevant_finite
#print axioms UpwardOrder.MD.finite_bound
#print axioms UpwardOrder.MD.unconditional_bound
#print axioms UpwardOrder.MD.bound_three_five
