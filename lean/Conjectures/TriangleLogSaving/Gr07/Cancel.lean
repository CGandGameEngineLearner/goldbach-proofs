import Conjectures.TriangleLogSaving.Gr07.Board

-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Shift residual as in our GQ03 Lag, from GQ10, GQ05, GL06 and GR05.
open Finset
open scoped Classical
noncomputable section
namespace OrbitH
open Crown

theorem cancelWide (Z : Finset ℤ) (v : V) (hp : 0 < R v) (w : ℤ → ℝ)
    (hw : ∃ E : Finset ℤ, ∀ z, w z ≠ 0 → z ∈ E)
    (hi : ∀ x ∈ Z, ∀ b ∈ wings v, ∀ z ∈ Z, ∀ a ∈ wings v, x+b = z+a → x=z ∧ b=a) :
    sym (wide v Z) w ↔ sym Z w := by
  have hb : 0 < B v := by unfold B; omega
  let F := fun d : ℤ => ∑ z ∈ Z, w (z+d)
  let g := fun d : ℤ => F d - F (-d)
  have wideSum (d : ℤ) : (∑ y ∈ wide v Z, w (y+d)) = F (d+B v) + F (d-B v) := by
    unfold wide F
    rw [sum_biUnion, ← sum_add_distrib]
    · refine sum_congr rfl fun x _ => ?_
      rw [sum_image (by intro a _ b _ h; exact add_left_cancel h), wings,
        sum_insert (by simp; omega), sum_singleton]
      congr 2 <;> omega
    · intro x hx z hz hne
      apply disjoint_left.mpr
      intro y hy hy'
      obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
      obtain ⟨a,ha,he⟩ := mem_image.mp hy'
      exact hne (hi x hx b hb' z hz a ha he.symm).1
  have hs : sym Z w ↔ ∀ d, g d = 0 := by
    simp only [sym,g,F,sub_eq_zero]
    simp only [sub_eq_add_neg]
  have hw' : sym (wide v Z) w ↔ ∀ d, g (d+B v) + g (d-B v) = 0 := by
    unfold sym
    apply forall_congr'
    intro d
    simp only [sub_eq_add_neg, wideSum]
    unfold g
    rw [show -(d+B v) = -d + -B v by omega, show -(d+ -B v) = -d+B v by omega]
    constructor <;> intro h <;> linarith
  rw [hs,hw']
  constructor
  · intro h d
    obtain ⟨E,hE⟩ := hw
    let A := (Z ×ˢ E).image fun p => p.2-p.1
    have sup (t : ℤ) (ht : F t ≠ 0) : t ∈ A := by
      obtain ⟨x,hx,hn⟩ := exists_ne_zero_of_sum_ne_zero ht
      exact mem_image.mpr ⟨(x,x+t),mem_product.mpr ⟨hx,hE _ hn⟩,by simp⟩
    let T := (A ∪ A.image Neg.neg).filter fun t => g t ≠ 0
    have mem (t : ℤ) (ht : g t ≠ 0) : t ∈ T := by
      refine mem_filter.mpr ⟨?_,ht⟩
      by_cases hf : F t = 0
      · exact mem_union_right _ (mem_image.mpr ⟨-t,sup _ (by
          intro he
          exact ht (by simp [g,hf,he])),neg_neg _⟩)
      exact mem_union_left _ (sup _ hf)
    by_contra hd
    have hne : T.Nonempty := ⟨d,mem d hd⟩
    let t := T.max' hne
    have ht : g t ≠ 0 := (mem_filter.mp (T.max'_mem hne)).2
    have he := h (t+B v)
    rw [add_sub_cancel_right] at he
    have ht' : g (t+B v+B v) ≠ 0 := by
      intro hz
      exact ht (by simpa [hz] using he)
    have hle : t+B v+B v ≤ t := T.le_max' _ (mem _ ht')
    omega
  · intro h d
    rw [h,h,add_zero]

end OrbitH
