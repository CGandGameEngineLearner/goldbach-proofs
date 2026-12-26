import Conjectures.Collatz.InverseSuffixCount
import Conjectures.Collatz.InverseMixedDifference

/-! Use yubosun123's Branch26 orbit identities from InverseSuffixCount.
Splitting off the final iterate gives an exact recursion. A predecessor
with positive odd weight necessarily has residue 1 or 2 modulo 3. -/
namespace IEB
open Finset Branch26

def fibre (k n z : ℕ) := (Icc 1 (2^n*z)).filter fun x => X n x = z ∧ W n x = k

theorem in_fibre {k n z x : ℕ} :
    x ∈ fibre k n z ↔ 0 < x ∧ X n x = z ∧ W n x = k := by
  rw [fibre,mem_filter,mem_Icc]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
  rintro ⟨hx,rfl,hw⟩
  refine ⟨⟨hx,?_⟩,rfl,hw⟩
  rw [affine]
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)

theorem no_odd {x n z : ℕ} : X n x = z ∧ W n x = 0 ↔ x = 2^n*z := by
  induction n generalizing z with
  | zero => simp [xz,wz]
  | succ n ih =>
    rw [xs,T,ws,pow_succ,mul_assoc]
    rw [← ih]
    by_cases hp : X n x % 2 = 0
    · rw [ite_eq_left hp,ite_eq_right (show X n x % 2 ≠ 1 by omega)]
      exact and_congr_left' (by omega)
    · rw [ite_eq_right hp,ite_eq_left (show X n x % 2 = 1 by omega)]
      constructor
      · intro h;have := h.2;omega
      · intro h;have := h.1;omega

theorem even_count (n z : ℕ) (hz : 0 < z) : F 0 n z = 1 := by
  have eq : fibre 0 n z = {2^n*z} := by
    ext x
    rw [in_fibre,no_odd,mem_singleton]
    exact ⟨fun h => h.2,fun h => ⟨by rw [h];positivity,h⟩⟩
  change (fibre _ _ _).card = _
  rw [eq,card_singleton]

def legal (k b z : ℕ) : Prop :=
  if k = 0 then 2^b*z % 3 = 1 else MX.valid b z

instance (k b z : ℕ) : Decidable (legal k b z) := by
  unfold legal
  split <;> infer_instance

theorem legal_one (k z : ℕ) :
    legal k 1 z ↔ 2*z % 3 = 1 ∧ (0 < k → ((2*z-1)/3) % 3 ≠ 0) := by
  simp only [legal,MX.valid,mem_insert,mem_singleton,pow_one]
  split <;> omega

theorem exact_step (k n z : ℕ) :
    F (k+1) (n+1) z = F (k+1) n (2*z) +
      (if legal k 1 z then F k n (MX.nxt 1 z) else 0) := by
  let L := if legal k 1 z then fibre k n (MX.nxt 1 z) else ∅
  have hl (x : ℕ) : x ∈ L ↔ legal k 1 z ∧ x ∈ fibre k n (MX.nxt 1 z) := by
    unfold L
    split <;> simp_all only [true_and,false_and,notMem_empty]
  have eq : fibre (k+1) (n+1) z = fibre (k+1) n (2*z) ∪ L := by
    ext x
    rw [mem_union,hl,in_fibre,in_fibre,in_fibre,legal_one,xs,ws]
    have h := @oddUnit n x
    simp only [T,MX.nxt,pow_one]
    split_ifs <;> omega
  have hd : Disjoint (fibre (k+1) n (2*z)) L := by
    rw [disjoint_left]
    intro x hx hy
    have h := (in_fibre.mp hx).2.2
    have g := (in_fibre.mp (hl x|>.mp <| hy).2).2.2
    omega
  change (fibre (k+1) (n+1) z).card = _
  rw [eq,card_union_of_disjoint hd]
  unfold L
  split <;> rfl

theorem exact_gaps (k n z : ℕ) :
    F (k+1) n z = ∑ i ∈ range n, if legal k (i+1) z then
      F k (n-(i+1)) (MX.nxt (i+1) z) else 0 := by
  induction n generalizing z with
  | zero => simp [F,wz]
  | succ n ih =>
    rw [exact_step,ih,sum_range_succ']
    simp only [Nat.zero_add,Nat.succ_sub_succ_eq_sub]
    congr 1
    apply sum_congr rfl
    intro i hi
    have e : 2^(i+1+1)*z = 2^(i+1)*(2*z) := by rw [pow_succ _ (i+1),mul_assoc]
    have eq : legal k (i+1+1) z ↔ legal k (i+1) (2*z) := by
      simp only [legal,MX.valid,e]
    by_cases hx : legal k (i+1) (2*z)
    · rw [ite_eq_left hx,ite_eq_left (eq.mpr hx)]
      simp only [MX.nxt,e]
    · rw [ite_eq_right hx,ite_eq_right (mt eq.mp hx)]

def scaled (k n z : ℕ) : ℤ := (2 * 3^(k-1) : ℤ) * F k n z

theorem scaled_step (k n z : ℕ) :
    scaled (k+2) n z = 3 * ∑ i ∈ range n,
      if MX.valid (i+1) z then scaled (k+1) (n-(i+1)) (MX.nxt (i+1) z) else 0 := by
  rw [scaled,exact_gaps,Nat.cast_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [legal,Nat.succ_ne_zero,ite_false,scaled,Nat.add_sub_cancel,Nat.cast_ite,Nat.cast_zero]
  rw [show k+2-1 = k+1 by omega]
  split <;> ring
end IEB
