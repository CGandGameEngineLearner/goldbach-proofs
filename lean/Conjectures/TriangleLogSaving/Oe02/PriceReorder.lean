import Conjectures.TriangleLogSaving.Oe02.ModelBase
import Conjectures.TriangleLogSaving.Oe02.PopProof
import Conjectures.TriangleLogSaving.Oe02.PriceData

namespace OE
open Finset JG13KPrime

namespace Price

private def original (y : ℕ) : ℕ := (0xababababababa9abababababababa6ababababababa7a3ababababababa19aababababa5aba09397abab99a4ab9e8c95abab94a2ab988a8babaa928f9f967f869da891839b857e82909c8e79897b73818d7a847288776e7c87766a6380706c787d756461686f6274666b4f5e656d5a715d574e595867556953524a485660545f4b464341475c514c44423d2e3c5b4d40383e37273b504931352f3626393f453034232d242c3a33203222291a172a281c2b182113151e1f1125141b0e0d0f19081d12100b0a07030216060c0509040100 >>> (8*y)) % 256
private def slot (x : ℕ) : ℕ := (0x12191117181514171316151214111011161413151214131512111012100f141313100f0e12110f1111100e12110d0f100f100e0f0e0d0d100f0c0e0d0f0c0e0c0e0b0d0b0c0c0d0e0d0d0a0a0c0b09080c0b0b0b0a0b0a0a0a09070c0b0809090a070a090906080908090806070808070506070706060505040706060805050304040407060205050403050303010402040203040003020301030102020200010100020100000001010000 >>> (8*x)) % 256

private def checkBits (k : ℕ) : Bool :=
  rangeAll 208 fun y =>
    (price k).testBit y == (decide (original y < 171) && (G k).testBit (original y))

set_option maxRecDepth 8192 in
private theorem bits_ok : rangeAll 175 checkBits = true := by decide +kernel

private theorem original_slot : rangeAll 8 (fun i => rangeAll 26 fun j =>
    let x := original (i+8*j)
    decide (x < 171 → (F i).testBit x = true ∧ slot x = j)) = true := by decide +kernel

private theorem slot_original : rangeAll 8 (fun i => rangeAll 171 fun x =>
    decide ((F i).testBit x = true → slot x < 26 ∧ original (i+8*slot x) = x)) = true := by
  decide +kernel

private lemma bit_fold (l : List ℕ) (hb : ∀ k ∈ l, k < 175) {y : ℕ} (hy : y < 208) :
    (fold price l).testBit y = (decide (original y < 171) &&
      (fold G l).testBit (original y)) := by
  induction l with
  | nil => simp [fold]
  | cons k l ih =>
    have h := eq_of_beq ((rangeAll_eq_true_iff _ _).mp
      ((rangeAll_eq_true_iff _ _).mp bits_ok k (hb k (by simp))) y hy)
    change (price k ^^^ fold price l).testBit y =
      (decide (original y < 171) && (G k ^^^ fold G l).testBit (original y))
    rw [Nat.testBit_xor, Nat.testBit_xor, h, ih fun i hi => hb i (List.mem_cons_of_mem k hi)]
    cases decide (original y < 171) <;> simp

lemma bit_card (l : List ℕ) (hb : ∀ k ∈ l, k < 175) {i : ℕ} (hi : i < 8) :
    ((range 26).filter fun j => (fold price l).testBit (i+8*j)).card =
      wt (fold G l &&& F i) := by
  have hm (j) (hj : j < 26) (ht : (fold price l).testBit (i+8*j) = true) :
      original (i+8*j) < 171 ∧ (fold G l).testBit (original (i+8*j)) = true ∧
        (F i).testBit (original (i+8*j)) = true ∧ slot (original (i+8*j)) = j := by
    rw [bit_fold l hb (by omega),Bool.and_eq_true,decide_eq_true_eq] at ht
    have h := of_decide_eq_true ((rangeAll_eq_true_iff _ _).mp
      ((rangeAll_eq_true_iff _ _).mp original_slot i hi) j hj)
    exact ⟨ht.1,ht.2,h ht.1⟩
  apply card_bij (fun j _ => original (i+8*j))
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨ha,hb',hc,_⟩ := hm j (mem_range.mp hj) hj'
    exact mem_filter.mpr ⟨mem_range.mpr ha,by rw [Nat.testBit_and,hb',hc]; rfl⟩
  · intro j hj k hk he
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    exact (hm j (mem_range.mp hj) hj').2.2.2.symm.trans
      ((congrArg slot he).trans (hm k (mem_range.mp hk) hk').2.2.2)
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    rw [Nat.testBit_and,Bool.and_eq_true] at hx'
    have h := of_decide_eq_true ((rangeAll_eq_true_iff _ _).mp
      ((rangeAll_eq_true_iff _ _).mp slot_original i hi) x (mem_range.mp hx))
    obtain ⟨hk,he⟩ := h hx'.2
    refine ⟨slot x,mem_filter.mpr ⟨mem_range.mpr hk,?_⟩,he⟩
    rw [bit_fold l hb (by omega),he,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨mem_range.mp hx,hx'.1⟩

end Price
end OE
