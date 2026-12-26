import Conjectures.TriangleLogSaving.Oh04.Weights
import Conjectures.TriangleLogSaving.Oh04.Cases

namespace OI
open Finset OE

variable {A B C U : Finset ℕ} {a b c d : ℝ}
private def Bound (A B C U : Finset ℕ) (a b c d : ℝ) :=
  ∀ i ∈ D, wb a A i + wb b B i + wb c C i + wb d U i ≤ 0

private lemma rot (h : Bound A B C U a b c d) : Bound B C A U b c a d := by
  intro i hi
  linarith only [h i hi]

private lemma single_bound (h : Bound A B C U a b c d)
    (hA : A ⊆ D) (p : ∃ i ∈ A, i ∉ B ∧ i ∉ C) :
    a ≤ 0 ∨ a + d ≤ 0 := by
  obtain ⟨i,ha,hb,hc⟩ := p
  have w := h i (hA ha)
  simp [wb,ha,hb,hc] at w
  split at w
  · exact .inr w
  · exact .inl (by simpa using w)

private lemma neg_sub (h : Bound A B C U a b c d)
    (hU : U ⊆ D) (ha : a < 0) (hb : b ≤ 0) (hc : c ≤ 0)
    (hz : a + b + c + d = 0) : U ⊆ A := by
  intro i hi
  by_contra hn
  have w := h i (hU hi)
  simp [wb,hi,hn] at w
  split_ifs at w <;> linarith

private lemma pos_sub (h : Bound A B C U a b c d)
    (hA : A ⊆ D) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) : A ⊆ U := by
  intro i hi
  by_contra hn
  have w := h i (hA hi)
  simp [wb,hi,hn] at w
  split_ifs at w <;> linarith

private lemma branch (h : Bound A B C U a b c d)
    (hA : A ⊆ D) (hB : B ⊆ D) (ha : a + d ≤ 0) (hb : b + d ≤ 0)
    (hc : c < 0) (hz : a + b + c + d = 0) : fork A B C U := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  constructor
  · intro i hi
    obtain ⟨u,v⟩ := mem_inter.mp hi
    by_contra hn
    have w := h i (hA u)
    simp [wb,u,v,hn] at w
    split_ifs at w <;> linarith
  · intro i hi
    by_contra hn
    simp only [mem_union,mem_sdiff,mem_inter] at hi
    rcases hi with ((⟨u,v⟩ | ⟨u,v⟩) | ⟨u,v⟩)
    · have w := h i (hA u)
      simp [wb,u,v,hn] at w
      split_ifs at w <;> linarith
    · have w := h i (hB u)
      simp [wb,u,v,hn] at w
      split_ifs at w <;> linarith
    · have w := h i (hA u)
      simp [wb,u,v,hn] at w
      split_ifs at w <;> linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem separation {A B C U : Finset ℕ}
    (hA : A ⊆ D) (hB : B ⊆ D) (hC : C ⊆ D) (hU : U ⊆ D)
    (pa : ∃ i ∈ A, i ∉ B ∧ i ∉ C) (pb : ∃ i ∈ B, i ∉ C ∧ i ∉ A)
    (pc : ∃ i ∈ C, i ∉ A ∧ i ∉ B)
    (hx : ∃ x ∈ U, x ∈ A ∧ x ∈ B ∧ x ∈ C)
    (hy : ∃ y ∈ D, y ∉ U ∧ y ∉ A ∧ y ∉ B ∧ y ∉ C)
    (hn : ¬ ∃ m : ℕ → ℝ, (∀ i ∈ D, 0 < m i) ∧ lin A m = 0 ∧ lin B m = 0 ∧
      lin C m = 0 ∧ lin U m = 0) : Cases A B C U := by
  obtain ⟨a,b,c,d,hpos,hz,h⟩ := weights hx hy hU hn
  change Bound A B C U a b c d at h
  have b' := rot h
  have c' := rot b'
  have hbz : b + c + a + d = 0 := by linarith only [hz]
  have hcz : c + a + b + d = 0 := by linarith only [hz]
  have ia := single_bound h hA pa
  have ib := single_bound b' hB pb
  have ic := single_bound c' hC pc
  unfold Cases
  rcases le_or_gt 0 d with hd|hd
  · have ha : a ≤ 0 := by rcases ia with y|y <;> linarith only [y,hd]
    have hb : b ≤ 0 := by rcases ib with y|y <;> linarith only [y,hd]
    have hc : c ≤ 0 := by rcases ic with y|y <;> linarith only [y,hd]
    rcases ha.eq_or_lt with ea|ea
    · rcases hb.eq_or_lt with eb|eb
      · rcases hc.eq_or_lt with ec|ec
        · have ed : d = 0 := by linarith only [hz,ea,eb,ec]
          simp [ea,eb,ec,ed] at hpos
        · exact .inr (.inr (.inl (neg_sub c' hU ec ha hb hcz)))
      · exact .inr (.inl (neg_sub b' hU eb hc ha hbz))
    · exact .inl (neg_sub h hU ea hb hc hz)
  · right; right; right
    have ha : a + d ≤ 0 := by rcases ia with y|y <;> linarith only [y,hd]
    have hb : b + d ≤ 0 := by rcases ib with y|y <;> linarith only [y,hd]
    have hc : c + d ≤ 0 := by rcases ic with y|y <;> linarith only [y,hd]
    by_cases ea : a < 0
    · right; right; right; right; left; exact branch b' hB hC hb hc ea hbz
    by_cases eb : b < 0
    · right; right; right; right; right; exact branch c' hC hA hc ha eb hcz
    by_cases ec : c < 0
    · right; right; right; left; exact branch h hA hB ha hb ec hz
    by_cases fa : 0 < a
    · left; exact pos_sub h hA fa (le_of_not_gt eb) (le_of_not_gt ec)
    by_cases fb : 0 < b
    · right; left; exact pos_sub b' hB fb (le_of_not_gt ec) (le_of_not_gt ea)
    right; right; left
    exact pos_sub c' hC (by linarith only [fa,fb,hd,hz]) (le_of_not_gt ea) (le_of_not_gt eb)
end OI
