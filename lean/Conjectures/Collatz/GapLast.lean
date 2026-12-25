import Mathlib

open Finset
open scoped Classical

namespace Backward
private def T (x : ℕ) := if x % 2 = 0 then x/2 else (3*x+1)/2
private def R (n x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n
private def K (n x : ℕ) := ((range n).filter (fun i => R i x % 2 = 1)).card
private abbrev ok (h z b : ℕ) := 0 < b ∧ 2^b*z % 3 = 1 ∧ (h = 0 ∨ 2^b*z % 9 ≠ 1)
private def D (z b : ℕ) := (2^b*z-1)/3

private lemma next (n x : ℕ) : R (n+1) x = T (R n x) := rfl

private lemma visits (n x : ℕ) : K (n+1) x = K n x + if R n x % 2 = 1 then 1 else 0 := by
  unfold K
  rw [range_add_one,filter_insert]
  split <;> simp_all

private lemma small (n x : ℕ) : x ≤ 2^n * R n x := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [pow_succ,mul_assoc,next]
    refine ih.trans (Nat.mul_le_mul_left _ ?_)
    unfold T
    split <;> omega

private lemma indiv (n x : ℕ) (hx : 0 < K n x) : R n x % 3 ≠ 0 := by
  induction n with
  | zero => simp [K] at hx
  | succ n ih =>
    rw [visits] at hx
    rw [next]
    unfold T
    split
    · have e : 0 < K n x := by split at hx <;> omega
      have := ih e
      omega
    · omega

private def fiber (P : ℕ → Prop) [DecidablePred P] (k n z : ℕ) :=
  (Icc 1 (2^n*z)).filter (fun x => P x ∧ K n x = k ∧ R n x = z)

private lemma mem {P : ℕ → Prop} [DecidablePred P] {x k n z : ℕ} :
    x ∈ fiber P k n z ↔ 0 < x ∧ P x ∧ K n x = k ∧ R n x = z := by
  rw [fiber,mem_filter,mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hx,hp,hk,rfl⟩
    exact ⟨⟨hx,small n x⟩,hp,hk,rfl⟩

private def size (P : ℕ → Prop) [DecidablePred P] (k n z : ℕ) := (fiber P k n z).card

private lemma split_size (P : ℕ → Prop) [DecidablePred P] (k n z : ℕ) :
    size P (k+1) (n+1) z =
      (if ok k z 1 then size P k n (D z 1) else 0) + size P (k+1) n (2*z) := by
  let L := if ok k z 1 then fiber P k n (D z 1) else ∅
  let E := fiber P (k+1) n (2*z)
  have elm (x : ℕ) : x ∈ L ↔ ok k z 1 ∧ 0 < x ∧ P x ∧ K n x = k ∧ R n x = D z 1 := by
    unfold L
    split
    · rename_i h
      rw [mem,and_iff_right h]
    · rename_i h
      simp only [h, false_and, notMem_empty,iff_self]
  have disj : Disjoint L E := by
    refine disjoint_left.mpr (fun {x} hl he => ?_)
    have := (elm x).mp hl
    have := mem.mp he
    omega
  have decomp : fiber P (k+1) (n+1) z = L ∪ E := by
    ext x
    rw [mem_union,elm,mem,visits,next]
    change _ ↔ _ ∨ x ∈ fiber P (k+1) n (2*z)
    rw [mem]
    simp only [T,D,ok,pow_one]
    have := indiv n x
    split_ifs <;> grind
  unfold size
  rw [decomp,card_union_of_disjoint disj]
  unfold L E
  split <;> simp

private lemma tails (P : ℕ → Prop) [DecidablePred P] (k n z : ℕ) :
    size P (k+1) n z =
      ∑ b ∈ Icc 1 n, if ok k z b then size P k (n-b) (D z b) else 0 := by
  induction n generalizing z with
  | zero => simp [size,fiber,K]
  | succ n ih =>
    rw [split_size,ih,show Icc 1 (n+1) = insert 1 ((Icc 1 n).image (fun b => b+1)) by
      ext b
      simp only [mem_Icc,mem_insert,mem_image]
      constructor
      · rintro ⟨h,h'⟩
        by_cases e : b = 1
        · exact .inl e
        · exact .inr ⟨b-1,by omega,by omega⟩
      · rintro (rfl|⟨a,ha,rfl⟩) <;> omega,
      sum_insert (by simp), Nat.add_sub_cancel, sum_image (by intro a _ b _ e; exact Nat.succ.inj e)]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    have : 0 < b := (mem_Icc.mp hb).1
    simp [ok,D,pow_succ,mul_assoc,this]

end Backward

open Backward

theorem Conjectures.Collatz.GapLast : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let F : ℕ → ℕ → ℕ → ℕ := fun k n z => ((Finset.Icc 1 (2 ^ n * z)).filter (fun x => (W n x).card = k ∧ Tn n x = z)).card; let A : ℕ → ℕ → ℕ → Prop := fun h z b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1); let D : ℕ → ℕ → ℕ := fun z b => (2 ^ b * z - 1) / 3; ∀ k n z : ℕ, 0 < z → F (k + 1) n z = (Finset.Icc 1 n).sum (fun b => if A k z b then F k (n - b) (D z b) else 0))) := by
  intro stepC runC W F A back k n z _
  have e := tails (fun _ => True) k n z
  simpa only [size,fiber,true_and] using! e
