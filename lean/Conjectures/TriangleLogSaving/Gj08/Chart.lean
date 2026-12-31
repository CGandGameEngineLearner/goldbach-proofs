import Conjectures.TriangleLogSaving.Gj08.Base

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

abbrev MapData := List (ℕ × List ℕ)

def readBits : List ℕ → ℕ
  | [] => 0
  | i :: is => (1 <<< i) ||| readBits is

def table : MapData → ℕ
  | [] => 0
  | (a,is) :: ys => (readBits is <<< a) ||| table ys

def entries (ys : MapData) := ys.flatMap fun p => p.2.map (p.1 + ·)

lemma readBits_spec (is : List ℕ) (x : ℕ) :
    (readBits is).testBit x = true ↔ x ∈ is := by
  induction is with
  | nil => simp [readBits]
  | cons i is ih =>
    rw [readBits,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    simp [eq_comm]

lemma table_spec (ys : MapData) (x : ℕ) : (table ys).testBit x = true ↔ x ∈ entries ys := by
  induction ys with
  | nil => simp [table,entries]
  | cons p ys ih =>
    obtain ⟨a,is⟩ := p
    rw [table,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,readBits_spec]
    simp only [entries,List.flatMap_cons,List.mem_append,List.mem_map]
    refine or_congr ?_ Iff.rfl
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨_,h,Nat.add_sub_of_le hx⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨by omega, by simpa using hy⟩

lemma coverage {ys : MapData} {S : Finset ℕ} (h : bitsOf (table ys) S) :
    ∀ x : ℕ, x ∈ S ↔ x ∈ entries ys :=
  fun x => (h x).symm.trans (table_spec ys x)

lemma size {ys : MapData} {S : Finset ℕ} {k : ℕ} (h : bitsOf (table ys) S)
    (hn : (entries ys).Nodup) (hl : (entries ys).length = k) : S.card = k := by
  have he : S = (entries ys).toFinset := by
    ext x
    rw [List.mem_toFinset,coverage h]
  rw [he,List.toFinset_card_of_nodup hn,hl]

end JG8
end
