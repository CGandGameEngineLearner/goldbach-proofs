import Conjectures.TriangleLogSaving.Ou01.Geometry

namespace OV01
open PairErasure Finset

def edge (i j : ℕ) : Bool :=
  ((code i &&& code j) != 0) && ((code i &&& code j) != code i) &&
    ((code i &&& code j) != code j)

def mask (i : ℕ) (a : Bool) : ℕ :=
  if a then code i else (2^171-1) ^^^ code i

def meet (i j k : ℕ) (a b c : Bool) : Bool :=
  ((mask i a &&& mask j b &&& mask k c) != 0)

def parity (i j k : ℕ) : Bool :=
  (meet i j k false false false && meet i j k false true true &&
    meet i j k true false true && meet i j k true true false) ||
  (meet i j k false false true && meet i j k false true false &&
    meet i j k true false false && meet i j k true true true)

-- Among columns 0, 1 and 10 every row contains at most one.
set_option maxRecDepth 4096 in
private theorem thin : ∀ i ∈ I, (code i &&& 1027) ∈ ({0,1,2,1024} : Finset ℕ) := by
  decide +kernel

private theorem uncovered (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) :
    (code i ||| code j) ≠ 2^171 - 1 := by
  have h : ∀ a ∈ ({0,1,2,1024} : Finset ℕ), ∀ b ∈ ({0,1,2,1024} : Finset ℕ),
      (a ||| b) ≠ ((2^171 - 1) &&& 1027) := by decide +kernel
  intro e
  apply h _ (thin i hi) _ (thin j hj)
  rw [← e]
  apply Nat.eq_of_testBit_eq
  intro x
  simp only [Nat.testBit_or, Nat.testBit_and]
  cases (code i).testBit x <;> cases (code j).testBit x <;>
    cases (1027 : ℕ).testBit x <;> rfl

private lemma high {i x : ℕ} (hi : i ∈ I) (hx : ¬ x < 171) :
    (code i).testBit x = false :=
  Nat.testBit_eq_false_of_lt ((codes_ok.2 i hi).1.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hx)))

private lemma test_mask {i x : ℕ} (hi : i ∈ I) (a : Bool) :
    (mask i a).testBit x = true ↔ x ∈ D ∧ (x ∈ row i ↔ a = true) := by
  cases a
  · simp only [mask, Bool.false_eq_true, ite_false, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    by_cases h : x < 171
    · simp [mem_row,D,h]
    · simp [D,h,high hi h]
  · by_cases h : x < 171
    · simp [mask,mem_row,D,h]
    · simp [mask,D,h,high hi h]

private lemma hit {n : ℕ} (hn : n ≠ 0) : ∃ x, n.testBit x = true := by
  by_contra! h
  apply hn
  apply Nat.eq_of_testBit_eq
  intro x
  simpa using h x

private lemma triple {i j k : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    {a b c : Bool} (e : meet i j k a b c = true) :
    ∃ x ∈ D, (x ∈ row i ↔ a = true) ∧ (x ∈ row j ↔ b = true) ∧
      (x ∈ row k ↔ c = true) := by
  unfold meet at e
  obtain ⟨x,hx⟩ := hit (bne_iff_ne.mp e)
  simp only [Nat.testBit_and, Bool.and_eq_true, test_mask hi, test_mask hj,
    test_mask hk] at hx
  exact ⟨x,hx.2.1,hx.1.1.2,hx.1.2.2,hx.2.2⟩

lemma center3_bits {i j k : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (e : parity i j k = true) :
    ∃ p : Bool, ∀ a b c : Bool, (a ^^ b ^^ c) = p →
      ∃ x ∈ D, (x ∈ row i ↔ a = true) ∧ (x ∈ row j ↔ b = true) ∧
        (x ∈ row k ↔ c = true) := by
  simp only [parity, Bool.or_eq_true, Bool.and_eq_true] at e
  rcases e with ⟨⟨⟨a₁,a₂⟩,a₃⟩,a₄⟩ | ⟨⟨⟨a₁,a₂⟩,a₃⟩,a₄⟩
  · refine ⟨false, fun a b c h => triple hi hj hk ?_⟩
    cases a <;> cases b <;> cases c <;> first | contradiction | assumption
  · refine ⟨true, fun a b c h => triple hi hj hk ?_⟩
    cases a <;> cases b <;> cases c <;> first | contradiction | assumption

private lemma differ {m n : ℕ} (h : m ≠ n) :
    ∃ x, m.testBit x ≠ n.testBit x := by
  by_contra! hn
  exact h (Nat.eq_of_testBit_eq hn)

lemma center2_bits {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (e : edge i j = true) :
    ∀ a b : Bool, ∃ x ∈ D, (x ∈ row i ↔ a = true) ∧ (x ∈ row j ↔ b = true) := by
  simp only [edge, Bool.and_eq_true, bne_iff_ne] at e
  intro a b
  cases a <;> cases b
  · obtain ⟨x,hx⟩ := differ (uncovered i hi j hj)
    rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one] at hx
    by_cases hx' : x < 171
    · refine ⟨x, mem_range.mpr hx', ?_⟩
      simp [hx',mem_row,D] at hx ⊢
      exact hx
    · simp [hx',high hi hx',high hj hx'] at hx
  · obtain ⟨x,hx⟩ := differ e.2
    by_cases hx' : x < 171
    · refine ⟨x, mem_range.mpr hx', ?_⟩
      cases a : (code i).testBit x <;> cases b : (code j).testBit x <;>
        simp [Nat.testBit_and,a,b,hx',mem_row,D] at hx ⊢
    · simp [Nat.testBit_and,high hi hx',high hj hx'] at hx
  · obtain ⟨x,hx⟩ := differ e.1.2
    by_cases hx' : x < 171
    · refine ⟨x, mem_range.mpr hx', ?_⟩
      cases a : (code i).testBit x <;> cases b : (code j).testBit x <;>
        simp [Nat.testBit_and,a,b,hx',mem_row,D] at hx ⊢
    · simp [Nat.testBit_and,high hi hx',high hj hx'] at hx
  · obtain ⟨x,hx⟩ := hit e.1.1
    by_cases hx' : x < 171
    · refine ⟨x, mem_range.mpr hx', ?_⟩
      simpa [Nat.testBit_and,hx',mem_row,D] using hx
    · simp [Nat.testBit_and,high hi hx'] at hx


/- Adapted from the verified Ou02.PositiveMass. A strict containment
   prevents simultaneous bisection, and disjoint bisectors cover D. -/
private def signed (m : ℕ → ℝ) (a x : ℕ) : ℝ := if a.testBit x then -m x else m x
private def Zero (m : ℕ → ℝ) (a : ℕ) := a < 2^171 ∧ ∑ x ∈ D, signed m a x = 0

private lemma rig {f g : ℕ → ℝ} (h : ∀ x ∈ D, f x ≤ g x)
    (he : ∑ x ∈ D, f x = ∑ x ∈ D, g x) : ∀ x ∈ D, f x = g x := by
  intro x hx
  by_contra hn
  exact (ne_of_lt (sum_lt_sum h ⟨x, hx, lt_of_le_of_ne (h x hx) hn⟩)) he

variable {m : ℕ → ℝ} {a b c d : ℕ}

private lemma outOfRange (ha : Zero m a) {x : ℕ} (hx : ¬x < 171) : a.testBit x = false := by
  rw [← Nat.mod_eq_of_lt ha.1, Nat.testBit_mod_two_pow, decide_eq_false hx, Bool.false_and]

private lemma nested (hp : ∀ x ∈ D, 0 < m x) (ha : Zero m a) (hb : Zero m b)
    (hs : a &&& b = a) : a = b := by
  have le : ∀ x ∈ D, signed m b x ≤ signed m a x := by
    intro x hx
    have ht : (a.testBit x && b.testBit x) = a.testBit x :=
      (Nat.testBit_and _ _ _).symm.trans (congrArg (fun u : ℕ => u.testBit x) hs)
    cases h1 : a.testBit x <;> cases h2 : b.testBit x <;>
      simp [h1,h2,signed] at ht ⊢
    linarith [hp x hx]
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < 171
  · have hd : x ∈ D := mem_range.mpr hx
    have e := rig le (by rw [ha.2, hb.2]) x hd
    cases h1 : a.testBit x <;> cases h2 : b.testBit x <;>
      simp [h1,h2,signed] at e ⊢ <;> linarith [hp x hd]
  · rw [outOfRange ha hx, outOfRange hb hx]

private lemma cover (hp : ∀ x ∈ D, 0 < m x) (ha : Zero m a) (hb : Zero m b)
    (hs : a &&& b = 0) : a ||| b = 2^171 - 1 := by
  have le : ∀ x ∈ D, -signed m b x ≤ signed m a x := by
    intro x hx
    have ht := congrArg (fun u : ℕ => u.testBit x) hs
    change (a &&& b).testBit x = (0 : ℕ).testBit x at ht
    cases h1 : a.testBit x <;> cases h2 : b.testBit x <;>
      simp [Nat.testBit_and,h1,h2,signed] at ht ⊢
    linarith [hp x hx]
  apply Nat.eq_of_testBit_eq
  intro x
  rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  by_cases hx : x < 171
  · have hd : x ∈ D := mem_range.mpr hx
    have e := rig le (by rw [sum_neg_distrib, ha.2, hb.2, neg_zero]) x hd
    cases h1 : a.testBit x <;> cases h2 : b.testBit x <;>
      simp [h1,h2,hx,signed] at e ⊢
    linarith [hp x hd]
  · simp [outOfRange ha hx, outOfRange hb hx, hx]


private lemma zero_code {i : ℕ} (hi : i ∈ I) {m : ℕ → ℝ}
    (h : obs (row i) m = 0) : Zero m (code i) := by
  refine ⟨(codes_ok.2 i hi).1, ?_⟩
  rw [← h]
  exact sum_congr rfl fun x hx => by simp only [mem_row,hx,true_and,signed]

lemma edge_of_zero {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    {m : ℕ → ℝ} (hp : Pos m) (ha : obs (row i) m = 0) (hb : obs (row j) m = 0) :
    edge i j = true := by
  have ne : code i ≠ code j := fun e => hij (card_image_iff.mp codes_ok.1 hi hj e)
  have h1 := zero_code hi ha
  have h2 := zero_code hj hb
  simp only [edge, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨fun he => uncovered i hi j hj (cover hp h1 h2 he),
    fun he => ne (nested hp h1 h2 he)⟩, ?_⟩
  rw [Nat.and_comm]
  exact fun he => ne (nested hp h2 h1 he).symm

end OV01
