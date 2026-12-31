import Conjectures.TriangleLogSaving.Dn03.BitRow
import Conjectures.TriangleLogSaving.Dn03.Sieve

namespace DN03

def exceptOK (r z : ℕ) : Bool :=
  if z = 0 then true else
    let m := z % 262144
    let i := z / 262144 % 3
    let d := z / 262144 / 3
    let x := N - cell (r + 15015*m) i
    decide (m < width ∧ 1 < d ∧ d < x ∧ x % d = 0)

def exclude (z : ℕ) : ℕ := if z = 0 then 0 else 1 <<< (z % 262144)
def excludeBack (z : ℕ) : ℕ := if z = 0 then 0 else 1 <<< (width-1-z % 262144)

def verified (L : ℕ → List ℕ → Bool) (r : ℕ) (e : Entry) : Bool :=
  let u := mask r
  let v := mask (backbase-r)
  (u &&& (e.front ||| exclude e.excluded) == u) &&
  (v &&& (e.back ||| excludeBack e.excluded) == v) &&
  exceptOK r e.excluded && L r e.low

def verifyBlock (L : ℕ → List ℕ → Bool) (lo hi : ℕ) (F : Rows) : Bool :=
  (List.range' lo (hi-lo)).all fun r => !(wheel r) || verified L r (F r)

def GoodBlock (L : ℕ → List ℕ → Bool) (lo hi : ℕ) (F : Rows) : Prop :=
  ∀ r, lo ≤ r → r < hi → wheel r = true → verified L r (F r) = true

lemma getBlock {L : ℕ → List ℕ → Bool} {lo hi : ℕ} {F : Rows}
    (h : verifyBlock L lo hi F = true) : GoodBlock L lo hi F := by
  intro r hr hs hw
  have := List.all_eq_true.mp h r (List.mem_range'_1.mpr ⟨hr,by omega⟩)
  simpa only [hw, Bool.not_true, Bool.false_or] using this

lemma glue {L : ℕ → List ℕ → Bool} {lo mid hi : ℕ} {F G : Rows}
    (a : GoodBlock L lo mid F) (b : GoodBlock L mid hi G) :
    GoodBlock L lo hi (splitAtN mid F G) := by
  intro r hr hs hw
  by_cases h : r < mid
  · rw [splitAtN,ite_eq_left h]
    exact a _ hr h hw
  · rw [splitAtN,ite_eq_right h]
    exact b _ (by omega) hs hw

lemma one_of_bit {i j : ℕ} (h : (1 <<< i : ℕ).testBit j = true) : i = j := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  omega

lemma clear_of_good {z j : ℕ} (hj : j ∈ A) (hex : exceptOK (j % 15015) z = true) :
    (exclude z).testBit (j / 15015) = false ∧
    (excludeBack z).testBit (width-1-j / 15015) = false := by
  by_cases hz : z = 0
  · simp [exclude,excludeBack,hz]
  simp only [exceptOK,hz,↓reduceIte,decide_eq_true_eq] at hex
  have ne : z % 262144 ≠ j / 15015 := by
    intro eq
    rw [eq,Nat.mod_add_div] at hex
    let i := z/262144 % 3
    have mp : cell j i ∈ col j :=
      Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),rfl⟩
    have hp := ((Finset.mem_filter.mp hj).2 _ mp).2.2.1
    have hd := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hex.2.2.2)
    unfold i at hd
    omega
  simp only [exclude,excludeBack,hz,↓reduceIte]
  constructor
  · apply Bool.eq_false_iff.mpr
    exact fun h => ne (one_of_bit h)
  · apply Bool.eq_false_iff.mpr
    intro h
    have := one_of_bit h
    have := (coverA hj).1
    omega

lemma bits_le {x y z i : ℕ} (h : x &&& (y ||| z) = x)
    (hx : x.testBit i = true) (hz : z.testBit i = false) : y.testBit i = true := by
  have hh := congrArg (fun v : ℕ => v.testBit i) h
  simpa only [Nat.testBit_and, Nat.testBit_or, hx, hz, Bool.true_and, Bool.or_false] using hh

lemma readBits {L : ℕ → List ℕ → Bool} {F : Rows} (hf : GoodBlock L 0 15015 F)
    {j : ℕ} (hj : j ∈ A) :
    (F (j % 15015)).front.testBit (j / 15015) = true ∧
    (F (j % 15015)).back.testBit (width-1-j / 15015) = true ∧
    L (j % 15015) (F (j % 15015)).low = true := by
  have h := hf _ (Nat.zero_le _) (Nat.mod_lt _ (by decide)) (wheelA hj)
  simp only [verified, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h₁,h₂⟩,he⟩,hl⟩ := h
  have he' := clear_of_good hj he
  exact ⟨bits_le h₁ (coverA hj).2 he'.1,bits_le h₂ (backA hj) he'.2,hl⟩

end DN03
