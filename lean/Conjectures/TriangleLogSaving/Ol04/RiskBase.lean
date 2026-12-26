import Conjectures.TriangleLogSaving.Ol04.Masks
import Conjectures.TriangleLogSaving.Ol04.Test
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OL.RiskData
open Finset

def N := Finset.range 176

def code (h : ℕ → Finset ℕ) (a b c d x : ℕ) : ℕ :=
  (if x ∈ h a then 1 else 0) + (if x ∈ h b then 2 else 0) +
  (if x ∈ h c then 4 else 0) + (if x ∈ h d then 8 else 0)

def bits : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^x ||| bits xs

def full : ℕ := 2^171-1
def pick (M v i : ℕ) := if v.testBit i then M else M ^^^ full
def cell (A B C E v : ℕ) := full &&& pick A v 0 &&& pick B v 1 &&& pick C v 2 &&& pick E v 3
def occ (R : ℕ → ℕ) (a b c d : ℕ) :=
  bits ((List.range 16).filter fun v => cell (R a) (R b) (R c) (R d) v != 0)



theorem bits_iff (xs : List ℕ) (k : ℕ) : (bits xs).testBit k = true ↔ k ∈ xs := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    rw [bits, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      ih, List.mem_cons, eq_comm (a := x) (b := k)]

private theorem pick_bit (M v i x : ℕ) (hx : x < 171) :
    (pick M v i).testBit x = true ↔ M.testBit x = v.testBit i := by
  cases hi : v.testBit i with
  | true => simp [pick, hi]
  | false =>
    simp only [pick,hi,Bool.false_eq_true,ite_false,full,Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one,decide_eq_true hx]
    cases M.testBit x <;> decide

private theorem nibble_iff : ∀ (v : Fin 16) (A B C E : Bool),
    (A = v.val.testBit 0 ∧ B = v.val.testBit 1 ∧ C = v.val.testBit 2 ∧
      E = v.val.testBit 3) ↔
    (if A then 1 else 0) + (if B then 2 else 0) + (if C then 4 else 0) +
      (if E then 8 else 0) = v.val := by decide +kernel

private theorem cell_bit {R : ℕ → ℕ} {h : ℕ → Finset ℕ}
    (hr : ∀ i ∈ N, ∀ x ∈ D, (R i).testBit x = true ↔ x ∈ h i)
    {a b c d : ℕ} (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N) (hd : d ∈ N)
    (v : Fin 16) (x : ℕ) :
    (cell (R a) (R b) (R c) (R d) v.val).testBit x = true ↔
      x ∈ D ∧ code h a b c d x = v.val := by
  simp only [cell,Nat.testBit_and,Bool.and_eq_true,full,Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq,and_assoc]
  by_cases hx : x ∈ D
  · have hlt : x < 171 := mem_range.mp hx
    simp only [hx,hlt,true_and,pick_bit _ _ _ x hlt,nibble_iff,code,
      hr _ ha x hx,hr _ hb x hx,hr _ hc x hx,hr _ hd x hx]
  · have hlt : ¬x < 171 := fun h => hx (mem_range.mpr h)
    simp [hx,hlt]

theorem occ_correct {R : ℕ → ℕ} {h : ℕ → Finset ℕ}
    (hr : ∀ i ∈ N, ∀ x ∈ D, (R i).testBit x = true ↔ x ∈ h i)
    {a b c d : ℕ} (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N) (hd : d ∈ N) :
    ∀ v : Fin 16, (occ R a b c d).testBit v.val = true ↔
      ∃ x ∈ D, code h a b c d x = v.val := by
  intro v
  rw [occ,bits_iff,List.mem_filter,List.mem_range,and_iff_right v.isLt,bne_iff_ne]
  constructor
  · intro hn
    obtain ⟨x,hx⟩ := Nat.exists_testBit_of_ne_zero hn
    exact ⟨x,(cell_bit hr ha hb hc hd v x).mp hx⟩
  · rintro ⟨x,hx,hxv⟩ he
    have hx' := (cell_bit hr ha hb hc hd v x).mpr ⟨hx,hxv⟩
    rw [he] at hx'
    simp at hx'


/-- Positive masses exactly on the occupied cells, with equal total mass
on the two sides of each of the four cuts. -/
def checkMass (occ : ℕ) (mass : ℕ → ℕ) : Bool :=
  ((List.range 16).all fun v => (decide (0 < mass v) == occ.testBit v)) &&
  ((List.range 4).all fun j =>
    (2 * ∑ v ∈ range 16, if v.testBit j then mass v else 0) == (∑ v ∈ range 16, mass v))

noncomputable section

private def spread (g mass : ℕ → ℕ) (x : ℕ) : ℝ :=
  (mass (g x) : ℝ) / ((D.filter fun y => g y = g x).card : ℝ)

/-- Uniformly distributing a prescribed mass over the corresponding
cell recovers exactly that mass, including for empty cells. -/
private lemma spread_sum {g mass : ℕ → ℕ} (v : ℕ)
    (hv : 0 < mass v ↔ ∃ x ∈ D, g x = v) :
    ∑ x ∈ D.filter (fun x => g x = v), spread g mass x = (mass v : ℝ) := by
  let S := D.filter fun x => g x = v
  calc
    _ = ∑ _x ∈ S, (mass v : ℝ) / (S.card : ℝ) := by
      refine sum_congr rfl ?_
      intro x hx
      rw [spread,(mem_filter.mp hx).2]
    _ = (mass v : ℝ) := by
      rw [sum_const,nsmul_eq_mul]
      by_cases h : 0 < mass v
      · obtain ⟨x,hx,hgx⟩ := hv.mp h
        have hn : (S.card : ℝ) ≠ 0 :=
          ne_of_gt (Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hgx⟩⟩))
        exact mul_div_cancel₀ _ hn
      · simp [Nat.eq_zero_of_not_pos h]

theorem realize_mass {g : ℕ → ℕ} {occ : ℕ} (hg : ∀ x ∈ D, g x < 16)
    (ho : ∀ v : Fin 16, occ.testBit v.val = true ↔ ∃ x ∈ D, g x = v.val)
    (mass : ℕ → ℕ) (hm : checkMass occ mass = true) :
    ∃ w : ℕ → ℝ, (∀ x ∈ D, 0 < w x) ∧
      ∀ (U : Finset ℕ) (j : ℕ), j < 4 →
        (∀ x ∈ D, x ∈ U ↔ (g x).testBit j = true) → lin U w = 0 := by
  simp only [checkMass,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at hm
  have hs (v : ℕ) (hv : v < 16) : 0 < mass v ↔ ∃ x ∈ D, g x = v := by
    have q := ho ⟨v,hv⟩
    change occ.testBit v = true ↔ _ at q
    rw [← hm.1 v hv,decide_eq_true_eq] at q
    exact q
  refine ⟨spread g mass,?_,?_⟩
  · intro x hx
    exact div_pos (Nat.cast_pos.mpr ((hs (g x) (hg x hx)).mpr ⟨x,hx,rfl⟩))
      (Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩))
  · intro U j hj hu
    have hb : (2 : ℝ) * (∑ v ∈ range 16, if v.testBit j then (mass v : ℝ) else 0) =
        ∑ v ∈ range 16, (mass v : ℝ) := by
      exact_mod_cast hm.2 j hj
    have maps : ∀ x ∈ D, g x ∈ range 16 := fun x hx => mem_range.mpr (hg x hx)
    unfold lin
    rw [← sum_fiberwise_of_maps_to maps]
    calc
      _ = ∑ v ∈ range 16, ((mass v : ℝ) - 2 * (if v.testBit j then (mass v : ℝ) else 0)) := by
        refine sum_congr rfl ?_
        intro v hv
        have hsum := spread_sum v (hs v (mem_range.mp hv))
        by_cases he : v.testBit j = true
        · rw [ite_eq_left he,show (mass v : ℝ) - 2 * mass v = - (mass v : ℝ) by ring,
            ← hsum, ← sum_neg_distrib]
          refine sum_congr rfl ?_
          intro x hx
          obtain ⟨hx,hx'⟩ := mem_filter.mp hx
          rw [ite_eq_left ((hu x hx).mpr (hx' ▸ he))]
        · rw [ite_eq_right he,mul_zero,sub_zero,← hsum]
          refine sum_congr rfl ?_
          intro x hx
          obtain ⟨hx,hx'⟩ := mem_filter.mp hx
          rw [ite_eq_right (fun hxU => he (hx' ▸ (hu x hx).mp hxU))]
      _ = 0 := by rw [sum_sub_distrib, ← mul_sum, hb, sub_self]

end


private theorem labels (h : ℕ → Finset ℕ) (a b c d x : ℕ) :
    let v := code h a b c d x
    v < 16 ∧ (x ∈ h a ↔ v.testBit 0 = true) ∧
      (x ∈ h b ↔ v.testBit 1 = true) ∧ (x ∈ h c ↔ v.testBit 2 = true) ∧
      (x ∈ h d ↔ v.testBit 3 = true) := by
  have ht : ∀ p q r s : Bool,
      let v : ℕ := (if p then 1 else 0) + (if q then 2 else 0) +
        (if r then 4 else 0) + (if s then 8 else 0)
      v < 16 ∧ (p = true ↔ v.testBit 0 = true) ∧
        (q = true ↔ v.testBit 1 = true) ∧ (r = true ↔ v.testBit 2 = true) ∧
        (s = true ↔ v.testBit 3 = true) := by decide +kernel
  simpa only [decide_eq_true_eq,code] using ht (decide (x ∈ h a)) (decide (x ∈ h b))
    (decide (x ∈ h c)) (decide (x ∈ h d))

theorem lower_sound {h : ℕ → Finset ℕ} {a b c d occ : ℕ}
    (ho : ∀ v : Fin 16, occ.testBit v.val = true ↔ ∃ x ∈ D, code h a b c d x = v.val)
    (mass : ℕ → ℕ) (hm : checkMass occ mass = true) :
    ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
      ∀ i ∈ ({a,b,c,d} : Finset ℕ), lin (h i) m = 0 := by
  have ht := labels h a b c d
  obtain ⟨m,hm',hu⟩ := realize_mass (g := code h a b c d) (fun x _ => (ht x).1) ho mass hm
  refine ⟨m,hm',?_⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact hu _ 0 (by decide) (fun x _ => (ht x).2.1)
  · exact hu _ 1 (by decide) (fun x _ => (ht x).2.2.1)
  · exact hu _ 2 (by decide) (fun x _ => (ht x).2.2.2.1)
  · exact hu _ 3 (by decide) (fun x _ => (ht x).2.2.2.2)



def fits (U : Finset ℕ) (p : ℕ) : Prop :=
  ∀ x ∈ D, p.testBit x = true ↔ x ∈ U

theorem fits_R {i : ℕ} (hi : i ∈ I) : fits (r i) (R i) := R_eq i hi

theorem fits_RR {i : ℕ} (hi : i ∈ I) (u : ℕ) : fits (insert u (r i)) (RR i u) := by
  intro x hx
  rw [RR,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
    R_eq i hi x hx,mem_insert,or_comm,eq_comm (a := u)]

end OL.RiskData
