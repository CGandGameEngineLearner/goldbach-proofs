import Conjectures.TriangleLogSaving.Gv01.VCalc
import Conjectures.TriangleLogSaving.Gv01.VSpread

namespace GV01

def linked : List Block → ℕ → ℕ → ℕ → Bool
  | [], _, _, w => Nat.beq w 0
  | r :: rs, x, y, w =>
    Nat.beq r.1 (x % 2^16446) &&
    (Nat.beq r.2.1 (y % 2^16446) &&
    (Nat.beq r.2.2 (w % 2^16384) &&
    linked rs (x >>> 16384) (y >>> 16384) (w >>> 16384)))

lemma lower_pack (x d : ℕ) (hd : d < 16384) :
    packWord 62 ((x % 2^16446) >>> d) = packWord 62 (x >>> d) := by
  let f : ℕ → ℕ := fun i => if x.testBit i then 1 else 0
  have hf : ∀ i, f i ≤ 1 := by
    intro i
    unfold f
    split <;> decide
  rw [packWord_eq (d := d) (x := f) le_rfl hf,packWord_eq (d := d) (x := f) le_rfl hf]
  · intro i _
    simp only [Nat.testBit_shiftRight, f]
    cases x.testBit (d+i) <;> simp
  · intro i hi
    rw [Nat.testBit_shiftRight,Nat.testBit_mod_two_pow, decide_eq_true (by omega),Bool.true_and]
    unfold f
    cases x.testBit (d+i) <;> simp

theorem linked_ok {l : List Block} (ok : GoodBlocks l) {x y w : ℕ}
    (h : linked l x y w = true) (d : ℕ) (hd : w.testBit d = true) :
    inspectOne x y d = true := by
  induction l generalizing d x y w with
  | nil =>
    have e : w = 0 := Nat.beq_eq.mp h
    simp [e] at hd
  | cons r l ih =>
    simp only [linked,Bool.and_eq_true,Nat.beq_eq] at h
    obtain ⟨hx,hy,hw,hmore⟩ := h
    by_cases hl : d < 16384
    · have hr := ok r (List.mem_cons_self) d (by
        rw [hw,Nat.testBit_mod_two_pow,decide_eq_true hl,Bool.true_and,hd])
      rw [hx,hy] at hr
      change review 62 62 (packWord 62 ((x % 2^16446) >>> d))
        (packWord 62 ((y % 2^16446) >>> d)) = true at hr
      rw [lower_pack _ _ hl,lower_pack _ _ hl] at hr
      exact hr
    · have hs : 16384+(d-16384) = d := by omega
      have ht := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht)) hmore
        (d-16384) (by rw [Nat.testBit_shiftRight,hs,hd])
      change review 62 62 (packWord 62 (x >>> 16384 >>> (d-16384)))
        (packWord 62 (y >>> 16384 >>> (d-16384))) = true at ht
      rw [← Nat.shiftRight_add,← Nat.shiftRight_add,hs] at ht
      exact ht
end GV01
