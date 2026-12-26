import Mathlib
import Conjectures.TriangleLogSaving.Oi02.Ledger

/- EvenBits -/

namespace Orchard
open Finset Book
namespace BinaryLaw

def diff (A B : Finset ℕ) := (A \ B) ∪ (B \ A)

theorem diff_even (A B : Finset ℕ) :
    Even (diff A B).card ↔ (Even A.card ↔ Even B.card) := by
  have d : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have h := card_sdiff_add_card_inter A B
  have k := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at k
  rw [diff,card_union_of_disjoint d]
  simp only [Nat.even_iff]
  omega

theorem diff_inter (A B W : Finset ℕ) :
    diff A B ∩ W = diff (A ∩ W) (B ∩ W) := by
  ext x
  simp only [diff,mem_inter,mem_union,mem_sdiff]
  tauto

def bits (n m : ℕ) := (range n).filter fun i => m.testBit i

theorem bits_xor (n a b : ℕ) :
    bits n (a ^^^ b) = diff (bits n a) (bits n b) := by
  ext x
  simp only [bits,diff,mem_filter,mem_sdiff,mem_union,Nat.testBit_xor]
  cases a.testBit x <;> cases b.testBit x <;> simp

theorem halves (n m : ℕ) :
    (bits (n+n) m).card = (bits n m).card + (bits n (m >>> n)).card := by
  unfold bits
  rw [card_filter,card_filter,card_filter,sum_range_add]
  simp only [Nat.testBit_shiftRight,add_comm n]

def foldEven : ℕ → ℕ → Bool
  | 0, m => !m.testBit 0
  | n+1, m => foldEven n (m ^^^ (m >>> 2^n))

theorem foldEven_iff (n m : ℕ) : foldEven n m = true ↔ Even (bits (2^n) m).card := by
  induction n generalizing m with
  | zero =>
    simp only [foldEven,pow_zero,bits,card_filter,sum_range_one,Nat.even_iff]
    cases m.testBit 0 <;> decide
  | succ n ih =>
    rw [foldEven,ih,bits_xor,diff_even,pow_succ,mul_two,halves]
    simp only [Nat.even_iff]
    omega

theorem truncated (u : ℕ) : bits (2^8) (u % 2^171) = cells u := by
  ext x
  rw [bits,mem_filter,mem_range,mem_cells,D,mem_range,Nat.testBit_mod_two_pow]
  by_cases h : x < 171
  · have e : x < 256 := h.trans (by decide)
    simp [h,e]
  · simp [h]

end BinaryLaw
open BinaryLaw

def lawEven (u v : ℕ) : Bool := foldEven 8 ((u &&& v) % 2^171)

theorem lawEven_iff (u v : ℕ) :
    lawEven u v = true ↔ Even (cells u ∩ cells v).card := by
  rw [lawEven,foldEven_iff,truncated,cells_and]
end Orchard

/- LawSweep -/

namespace Orchard.BinaryLaw

def fullMask : ℕ := 2^171 - 1
def equations := fullMask :: (((List.range 175).filter fun i => decide (i ∉ lost)).map rowCode)
def units : List ℕ := [2^0,2^1,2^4,2^5]

def clearColumn (n p : ℕ) (L : List ℕ) :=
  (L.filter (· != p)).map fun m => if m.testBit n then m ^^^ p else m

def sweep : ℕ → List ℕ → Bool
  | 0, _ => true
  | n+1, L =>
    match L.find? (fun m => m.testBit n) with
    | none => false
    | some p => decide (p < 2^(n+1)) && sweep n (clearColumn n p L)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem rank : sweep 171 (equations ++ units) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem projected : ∀ a b c d : Bool, ∃ m ∈ lawCodes,
    m.testBit 0 = a ∧ m.testBit 1 = b ∧ m.testBit 4 = c ∧ m.testBit 5 = d := by decide +kernel
end Orchard.BinaryLaw

/- Laws2 -/

namespace Orchard
open Finset Book
namespace BinaryLaw

def Checks (W : Finset ℕ) (L : List ℕ) := ∀ m ∈ L, Even (cells m ∩ W).card

theorem row_xor {a b : ℕ} {W : Finset ℕ} (u : Even (cells a ∩ W).card)
    (v : Even (cells b ∩ W).card) : Even (cells (a ^^^ b) ∩ W).card := by
  have h : cells (a ^^^ b) = diff (cells a) (cells b) := bits_xor 171 a b
  rw [h,diff_inter,diff_even]
  exact ⟨fun _ => v, fun _ => u⟩

theorem sweep_ok {n : ℕ} {L : List ℕ} {W : Finset ℕ} (nc : n ≤ 171)
    (ok : sweep n L = true) (h : Checks W L) : ∀ i < n, i ∉ W := by
  induction n generalizing L with
  | zero => exact fun _ hl => (Nat.not_lt_zero _ hl).elim
  | succ n ih =>
    rw [sweep] at ok
    split at ok
    · contradiction
    · rename_i p he
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      have hp := h p (List.mem_of_find?_eq_some he)
      have bit := List.find?_some he
      have ht : Checks W (clearColumn n p L) := by
        intro c hc
        obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hc
        have hu := h m (List.mem_filter.mp hm).1
        split
        · exact row_xor hu hp
        · exact hu
      have hh := ih (Nat.le_of_succ_le nc) ok.2 ht
      intro i hi hw
      obtain hl | heq := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
      · exact hh i hl hw
      subst i
      have eq : cells p ∩ W = {n} := by
        ext x
        rw [mem_singleton,mem_inter,mem_cells]
        constructor
        · rintro ⟨⟨_,hx⟩,hxw⟩
          rcases lt_trichotomy x n with l | e | l
          · exact (hh x l hxw).elim
          · exact e
          · have lt : p < 2^x :=
              lt_of_lt_of_le ok.1 (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt l))
            rw [Nat.testBit_lt_two_pow lt] at hx
            contradiction
        · rintro rfl
          exact ⟨⟨mem_range.mpr nc,bit⟩,hw⟩
      rw [eq,card_singleton,Nat.even_iff] at hp
      contradiction

theorem full_cells : cells fullMask = D := by
  ext x
  simp only [mem_cells,D,mem_range,fullMask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,and_self]

theorem laws_iff (rows : ∀ i ∈ I, r i = cells (rowCode i)) (W : Finset ℕ) :
    W ∈ laws ↔ W ⊆ D ∧ Checks W equations := by
  classical
  rw [laws,mem_filter,mem_powerset]
  refine and_congr_right fun hw => ?_
  constructor
  · rintro ⟨he,hr⟩ m hm
    rcases List.mem_cons.mp hm with e | h
    · rw [e,full_cells,inter_eq_right.mpr hw]
      exact he
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      have hI : i ∈ I := mem_range.mpr (List.mem_range.mp (List.mem_filter.mp hi).1)
      have hk : i ∈ keep := mem_sdiff.mpr ⟨hI,of_decide_eq_true (List.mem_filter.mp hi).2⟩
      exact hr _ (mem_image.mpr ⟨i,hk,rows i hI⟩)
  · intro h
    have q := h fullMask (List.mem_cons_self ..)
    rw [full_cells,inter_eq_right.mpr hw] at q
    refine ⟨q,?_⟩
    intro S hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    obtain ⟨hI,hk⟩ := mem_sdiff.mp hi
    rw [rows i hI]
    exact h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_filter.mpr
      ⟨List.mem_range.mpr (mem_range.mp hI),decide_eq_true hk⟩,rfl⟩))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem checked : (lawCodes.all fun m => equations.all fun p => lawEven p m) = true := by
  decide +kernel

theorem examples {m : ℕ} (hm : m ∈ lawCodes) : Checks (cells m) equations := by
  intro p hp
  exact (lawEven_iff _ _).mp (List.all_eq_true.mp (List.all_eq_true.mp checked m hm) p hp)

theorem single {W V : Finset ℕ} {i : ℕ} (h : i ∈ W ↔ i ∈ V) :
    Even (cells (2^i) ∩ diff W V).card := by
  have e : cells (2^i) ∩ diff W V = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,hd⟩ := mem_inter.mp hx
    have hi := (mem_cells.mp hx).2
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at hi
    subst x
    simp only [diff,mem_union,mem_sdiff,h] at hd
    tauto
  rw [e,card_empty]
  exact Even.zero

theorem projected_match (W : Finset ℕ) : ∃ m ∈ lawCodes, Checks (diff W (cells m)) units := by
  obtain ⟨m,hm,h0,h1,h4,h5⟩ := projected (decide (0 ∈ W)) (decide (1 ∈ W))
    (decide (4 ∈ W)) (decide (5 ∈ W))
  refine ⟨m,hm,?_⟩
  intro x hx
  simp only [units,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact single (i:=0) (by rw [mem_cells,h0,and_iff_right (by decide),decide_eq_true_eq])
  · exact single (i:=1) (by rw [mem_cells,h1,and_iff_right (by decide),decide_eq_true_eq])
  · exact single (i:=4) (by rw [mem_cells,h4,and_iff_right (by decide),decide_eq_true_eq])
  · exact single (i:=5) (by rw [mem_cells,h5,and_iff_right (by decide),decide_eq_true_eq])

theorem unique_law {W : Finset ℕ} (sub : W ⊆ D) (h : Checks W equations) :
    ∃ m ∈ lawCodes, W = cells m := by
  obtain ⟨m,hm,hp⟩ := projected_match W
  refine ⟨m,hm,?_⟩
  have all : Checks (diff W (cells m)) (equations ++ units) := by
    intro p he
    rcases List.mem_append.mp he with hl | hr
    · rw [inter_comm,diff_inter,diff_even,inter_comm W,inter_comm (cells m)]
      exact ⟨fun _ => examples hm p hl,fun _ => h p hl⟩
    · exact hp p hr
  have hx := sweep_ok (le_refl _) rank all
  ext x
  constructor
  · intro hw
    by_contra hv
    exact hx x (mem_range.mp (sub hw)) (mem_union.mpr (.inl (mem_sdiff.mpr ⟨hw,hv⟩)))
  · intro hv
    by_contra hw
    exact hx x (mem_range.mp (small m hv)) (mem_union.mpr (.inr (mem_sdiff.mpr ⟨hv,hw⟩)))
end BinaryLaw

open BinaryLaw in
theorem all_laws (rows : ∀ i ∈ I, r i = cells (rowCode i)) :
    laws = (lawCodes.map cells).toFinset := by
  ext W
  rw [laws_iff rows,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨sub,h⟩
    obtain ⟨m,hm,e⟩ := unique_law sub h
    exact ⟨m,hm,e.symm⟩
  · rintro ⟨m,hm,rfl⟩
    exact ⟨small m,examples hm⟩
end Orchard
