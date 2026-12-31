import Conjectures.TriangleLogSaving.Gj08.Base

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8


/-- Test all offsets between lo and lo + len - 1 in both directions. -/
private def swing (a d lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 =>
    let s := (lo+t)*d
    swing a d lo t ||| ((a <<< s) ||| (a >>> s))

private def bothWays (x y d lo len : ℕ) : Prop :=
  ∃ i, lo ≤ i ∧ i < lo+len ∧ (y + i*d = x ∨ x + i*d = y)

private lemma testSwing {a : ℕ} {S : Finset ℕ} (ha : bitsOf a S) (x d lo len : ℕ) :
    (swing a d lo len).testBit x = true ↔ ∃ y ∈ S, bothWays x y d lo len := by
  induction len with
  | zero =>
    simp [swing,bothWays]
    intro _ _ i hi hlt
    exact (not_lt.mpr hi hlt).elim
  | succ t ih =>
    rw [swing,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_or,Bool.or_eq_true,
      Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq,ha,ha]
    constructor
    · rintro (⟨y,hy,i,hl,hu,h⟩ | ⟨hs,h⟩ | h)
      · exact ⟨y,hy,i,hl,by omega,h⟩
      · exact ⟨_,h,lo+t,by omega,by omega,Or.inl (Nat.sub_add_cancel hs)⟩
      · exact ⟨_,h,lo+t,by omega,by omega,Or.inr (Nat.add_comm _ _)⟩
    · rintro ⟨y,hy,i,hl,hu,h⟩
      by_cases hlt : i < lo+t
      · exact Or.inl ⟨y,hy,i,hl,hlt,h⟩
      rw [show i = lo+t by omega] at h
      rcases h with h|h
      · exact Or.inr (Or.inl ⟨by omega,by rwa [show x - (lo+t)*d = y by omega]⟩)
      · exact Or.inr (Or.inr (by rwa [show (lo+t)*d+x = y by omega]))

private lemma sameResidue (x y d : ℕ) :
    x % d = y % d ↔ ∃ i, y + i*d = x ∨ x + i*d = y := by
  constructor
  · intro h
    have hx := Nat.mod_add_div x d
    have hy := Nat.mod_add_div y d
    rw [h] at hx
    rcases le_total (x/d) (y/d) with he|he
    · refine ⟨y/d-x/d,Or.inr ?_⟩
      rw [mul_comm, Nat.mul_sub]
      have := Nat.mul_le_mul_left d he
      omega
    · refine ⟨x/d-y/d,Or.inl ?_⟩
      rw [mul_comm, Nat.mul_sub]
      have := Nat.mul_le_mul_left d he
      omega
  · rintro ⟨i,rfl|rfl⟩
    · exact Nat.add_mul_mod_self_right _ _ _
    · exact (Nat.add_mul_mod_self_right _ _ _).symm

private lemma nearI {x y : ℕ} (hx : x ∈ I) (hy : y ∈ I) :
    bothWays x y m 1 15 ↔ y % m = x % m ∧ y ≠ x := by
  rw [eq_comm (a := y % m),sameResidue]
  have xa := memI.mp hx
  have ya := memI.mp hy
  constructor
  · rintro ⟨i,hl,_,hi⟩
    exact ⟨⟨i,hi⟩,by unfold m at hi; omega⟩
  · rintro ⟨⟨i,hi⟩,hne⟩
    unfold m at hi ⊢
    exact ⟨i,by omega,by omega,hi⟩

private lemma farI {x y : ℕ} (hx : x ∈ I) (hy : y ∈ I) :
    bothWays x y (2*m) 4 4 ↔
      x % (2*m) = y % (2*m) ∧ n < 8*((x:ℤ)-(y:ℤ)).natAbs := by
  rw [sameResidue]
  have xa := memI.mp hx
  have ya := memI.mp hy
  unfold m n
  constructor
  · rintro ⟨i,hl,hu,hi⟩
    exact ⟨⟨i,hi⟩,by omega⟩
  · rintro ⟨⟨i,hi⟩,hne⟩
    exact ⟨i,by omega,by omega,hi⟩

private def minusMask (a b : ℕ) := a ^^^ (a &&& b)

private lemma testMinus (a b x : ℕ) :
    (minusMask a b).testBit x = true ↔ a.testBit x = true ∧ ¬ b.testBit x = true := by
  rw [minusMask,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit x <;> cases b.testBit x <;> decide

def eb (a b u : ℕ) : ℕ :=
  minusMask (a &&& u) (b ||| swing a m 1 15) &&& swing b (2*m) 4 4

def vb (e b : ℕ) : ℕ := e ||| (b &&& swing e (2*m) 4 4)

lemma eb_ok {a b u : ℕ} (ha : bitsOf a A) (hb : bitsOf b B) (hu : bitsOf u U) :
    bitsOf (eb a b u) E := by
  intro x
  rw [eb,Nat.testBit_and,Bool.and_eq_true,testMinus,Nat.testBit_and,Bool.and_eq_true,
    Nat.testBit_or,Bool.or_eq_true,ha,hu,hb,testSwing ha,testSwing hb,E,Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨hx,hxu⟩,no⟩,y,hy,hw⟩
    have xi : x ∈ I := (Finset.mem_filter.mp hx).1
    refine ⟨hx,hxu,fun h => no (.inl h),?_,y,hy,(farI xi (Finset.mem_filter.mp hy).1).mp hw⟩
    intro j hj hjx
    by_contra he
    exact no (.inr ⟨j,hj,(nearI xi (Finset.mem_filter.mp hj).1).mpr ⟨hjx,he⟩⟩)
  · rintro ⟨hx,hxu,hxb,one,y,hy,hw⟩
    have xi : x ∈ I := (Finset.mem_filter.mp hx).1
    refine ⟨⟨⟨hx,hxu⟩,?_⟩,y,hy,(farI xi (Finset.mem_filter.mp hy).1).mpr hw⟩
    rintro (h|⟨j,hj,hw'⟩)
    · exact hxb h
    obtain ⟨hr,hne⟩ := (nearI xi (Finset.mem_filter.mp hj).1).mp hw'
    exact hne (one j hj hr)

private lemma farFlip {x y : ℕ} (hx : x ∈ E) (hy : y ∈ B) :
    bothWays y x (2*m) 4 4 ↔
      x % (2*m) = y % (2*m) ∧ n < 8*((x:ℤ)-(y:ℤ)).natAbs := by
  have xi : x ∈ I := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  rw [← farI xi (Finset.mem_filter.mp hy).1]
  simp only [bothWays,or_comm]

lemma vb_ok {e b : ℕ} (he : bitsOf e E) (hb : bitsOf b B) : bitsOf (vb e b) V := by
  intro y
  rw [vb,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,he,hb,testSwing he,
    V,mem_biUnion]
  constructor
  · rintro (hy|⟨hy,x,hx,hw⟩)
    · exact ⟨y,hy,mem_insert_self _ _⟩
    · exact ⟨x,hx,mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy,(farFlip hx hy).mp hw⟩)⟩
  · rintro ⟨x,hx,hm⟩
    rcases mem_insert.mp hm with rfl|hm
    · exact Or.inl hx
    · obtain ⟨hy,hw⟩ := Finset.mem_filter.mp hm
      exact Or.inr ⟨hy,x,hx,(farFlip hx hy).mpr hw⟩

end JG8
end
