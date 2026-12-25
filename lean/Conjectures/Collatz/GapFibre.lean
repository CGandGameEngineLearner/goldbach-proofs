import Mathlib
import Conjectures.Collatz.ReturnQuotient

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

private lemma zero_size (P : ℕ → Prop) [DecidablePred P] (n z : ℕ) (hz : 0 < z) :
    size P 0 n z = if P (2^n*z) then 1 else 0 := by
  induction n generalizing z with
  | zero =>
    have e : fiber P 0 0 z = if P z then {z} else ∅ := by
      ext x
      rw [mem]
      simp only [K,R,range_zero]
      by_cases h : P z <;> simp [h] <;> grind
    rw [size,e]
    split <;> simp_all
  | succ n ih =>
    have e : fiber P 0 (n+1) z = fiber P 0 n (2*z) := by
      ext x
      rw [mem,mem,visits,next]
      unfold T
      split_ifs <;> grind
    rw [size,e,pow_succ,mul_assoc]
    exact ih (2*z) (by omega)

private lemma band {n k y x : ℕ} (hl : 3^k < y) (hu : y < 2*3^k) (hit : R n x = y) :
    x ∈ Ico (2^n) (2^(n+1)) ↔ K n x = k := by
  have eq : R n x / 3^(K n x) = x / 2^n := Conjectures.Collatz.ReturnQuotient n x
  rw [hit] at eq
  have i : x ∈ Ico (2^n) (2^(n+1)) ↔ x / 2^n = 1 := by
    rw [mem_Ico,pow_succ',show x / 2^n = 1 ↔ 1 ≤ x / 2^n ∧ x / 2^n < 2 by omega,
      Nat.le_div_iff_mul_le (by positivity), Nat.div_lt_iff_lt_mul (by positivity),one_mul]
  rw [i,← eq,show y / 3^(K n x) = 1 ↔ 1 ≤ y / 3^(K n x) ∧ y / 3^(K n x) < 2 by omega,
    Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity),one_mul]
  constructor
  · rintro ⟨a,b⟩
    rcases lt_trichotomy (K n x) k with e|e|e
    · have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show K n x+1 ≤ k from e)
      rw [pow_succ] at h
      omega
    · exact e
    · have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show k+1 ≤ K n x from e)
      rw [pow_succ] at h
      omega
  · intro h; rw [h]; exact ⟨hl.le,hu⟩

private lemma restrict {k y : ℕ} (P : ℕ → Prop) [DecidablePred P] (n : ℕ)
    (hl : 3^k < y) (hu : y < 2*3^k) :
    ((Ico (2^n) (2^(n+1))).filter (fun x => P x ∧ R n x = y)).card = size P k n y := by
  unfold size
  congr 1
  ext x
  rw [mem_filter,mem]
  by_cases e : R n x = y
  · have pos (a : x ∈ Ico (2^n) (2^(n+1))) : 0 < x :=
      lt_of_lt_of_le (by positivity) (mem_Ico.mp a).1
    have := band hl hu e
    tauto
  · simp [e]


private lemma go_back {h z b : ℕ} (e : ok h z b) : 0 < D z b := by
  have := e.2.1
  have t : 2 ∣ 2^b*z := dvd_mul_of_dvd_left (dvd_pow_self _ e.1.ne') _
  unfold D
  omega



end Backward

open Backward

theorem Conjectures.Collatz.GapFibre : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let N : ℕ → ℕ → ℕ := fun n y : ℕ => ((I n).filter (fun x : ℕ => (Tn n x : ℕ) = y)).card; let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let F : ℕ → ℕ → ℕ → ℕ := fun k n z => ((Finset.Icc 1 (2 ^ n * z)).filter (fun x => (W n x).card = k ∧ Tn n x = z)).card; let A : ℕ → ℕ → ℕ → Prop := fun h z b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1); let D : ℕ → ℕ → ℕ := fun z b => (2 ^ b * z - 1) / 3; let G : ℕ → ℕ → ℕ → ℕ := fun k n z => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1) (fun h g m w => (Finset.Icc 1 m).sum (fun b => if A h w b then g (m - b) (D w b) else 0)) k n z; (∀ k n z : ℕ, 0 < z → F k n z = G k n z) ∧ (∀ n k y : ℕ, 0 < k → 3 ^ k < y → y < 2 * 3 ^ k → N n y = G k n y))) := by
  intro t r i c w f a d g
  have E (k n z : ℕ) (hz : 0 < z) : size (fun _ => True) k n z = g k n z := by
    induction k generalizing n z with
    | zero => rw [zero_size _ n z hz, ite_eq_left trivial]; rfl
    | succ k ih =>
      rw [tails]
      change _ = ∑ b ∈ Icc 1 n, if ok k z b then g k (n-b) (D z b) else 0
      refine sum_congr rfl fun b _ => ?_
      split
      · rename_i h; exact ih (n-b) _ (go_back h)
      · rfl
  constructor
  · intro k n z hz
    simpa only [size,fiber,true_and] using! E k n z hz
  · intro n k y _ lo hi
    have e := restrict (fun _ => True) n lo hi
    rw [E k n y (by omega)] at e
    simpa only [true_and] using! e
