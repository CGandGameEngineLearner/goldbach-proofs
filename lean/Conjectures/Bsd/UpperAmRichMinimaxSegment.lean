import Mathlib
import Conjectures.Bsd.ClosureUpperAirMidV1

open Conjectures.Bsd.UpperAirMidV1.FlagsRichTally

namespace SegmentBound

private lemma cross (n : ℕ) (p : Fin n → Prop) (hn : 0 < n) :
    (∃ i, p i ∧ i.val = 0) ∨ (∃ i, ¬ p i ∧ i.val + 1 = n) ∨
      ∃ i j, ¬ p i ∧ p j ∧ j.val = i.val+1 := by
  classical
  by_contra! h
  have all (i : ℕ) (hi : i < n) : ¬ p ⟨i,hi⟩ := by
    induction i with
    | zero => exact fun hp => h.1 _ hp rfl
    | succ i ih =>
      intro hp
      exact h.2.2 ⟨i,by omega⟩ ⟨i+1,hi⟩ (ih (by omega)) hp rfl
  exact h.2.1 ⟨n-1,by omega⟩ (all _ _) (by simp; omega)

private lemma zeroMix (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*x+t*y = 0 := by
  rcases hx.eq_or_lt with e|h
  · exact ⟨0,le_rfl,zero_le_one,by simp [← e]⟩
  have hd : 0 < x-y := by linarith
  refine ⟨x/(x-y), by positivity, (div_le_one hd).mpr (by linarith), ?_⟩
  field_simp
  ring

variable {α : Type*} {w : ℝ → α → α → α} {f g : α → ℝ}

private lemma blend_le {x y b t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : x ≤ b) (hy : y ≤ b) : t*x+(1-t)*y ≤ b := by
  linarith [mul_le_mul_of_nonneg_left hx ht, mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht')]

/-- A common upper bound on one linear objective at the two endpoints
also bounds both losses somewhere on the segment. -/
private lemma segment (hf : JConv w f) (hg : JConv w g) {x y : α}
    (hx : 0 ≤ f x - g x) (hy : f y - g y ≤ 0) (t : ℝ) (B : α → ℝ)
    (a : ∀ z, t*f x + (1-t)*g x ≤ B z) (b : ∀ z, t*f y + (1-t)*g y ≤ B z) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ z, max (f (w s x y)) (g (w s x y)) ≤ B z := by
  obtain ⟨s,hs,hu,e⟩ := zeroMix _ _ hx hy
  refine ⟨s,hs,hu,fun z => ?_⟩
  have h := blend_le hs hu (b z) (a z)
  apply max_le
  · exact (hf hs hu x y).trans (by linarith only [h,e,congrArg (t * ·) e])
  · exact (hg hs hu x y).trans (by linarith only [h,congrArg (t * ·) e])

private lemma endpoint (hf : JConv w f) (hg : JConv w g) (x : α) :
    max (f (w 0 x x)) (g (w 0 x x)) ≤ max (f x) (g x) :=
  max_le_max (by simpa using hf le_rfl zero_le_one x x)
    (by simpa using hg le_rfl zero_le_one x x)

end SegmentBound
open SegmentBound

theorem Conjectures.Bsd.UpperAmRichMinimaxSegment : (Conjectures.Bsd.UpperAirMidV1.FlagsRichTally.AmRichMinimaxSegment) := by
  unfold AmRichMinimaxSegment
  refine ⟨cross,zeroMix,?_,?_⟩
  · intro α w f g t x y hf hg ht hu hx hy a b
    refine segment hf hg hx hy t _ (fun z => (a z).trans ?_) (fun z => (b z).trans ?_)
    all_goals exact blend_le ht hu (le_max_left _ _) (le_max_right _ _)
  · intro α w f g n M x hf hg hn hm hb hopt
    let d : ℝ := n-1
    have hd : 0 < d := by
      unfold d
      have h : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have eps : 0 ≤ 2*M/d := by positivity
    have ratio (i : Fin n) : (i.val : ℝ) / d ≤ 1 := by
      apply (div_le_one hd).mpr
      apply le_sub_iff_add_le.mpr
      exact_mod_cast (show i.val + 1 ≤ n from i.isLt)
    rcases cross n (fun i => f (x i) - g (x i) ≤ 0) (by omega) with
      ⟨i,h,e⟩|⟨i,h,e⟩|⟨i,j,hi,hj,e⟩
    · refine ⟨i,i,0,le_rfl,zero_le_one,fun z => (endpoint hf hg _).trans ?_⟩
      rw [max_eq_right (sub_nonpos.mp h)]
      have h₀ : g (x i) ≤ g z := by simpa [e] using hopt i z
      exact (h₀.trans (le_max_right _ _)).trans (le_add_of_nonneg_right eps)
    · refine ⟨i,i,0,le_rfl,zero_le_one,fun z => (endpoint hf hg _).trans ?_⟩
      rw [max_eq_left (sub_nonneg.mp (le_of_not_ge h))]
      have he : (i.val : ℝ)/d = 1 := by
        apply (div_eq_one_iff_eq hd.ne').mpr
        exact eq_sub_of_add_eq (by exact_mod_cast e)
      have h₁ := hopt i z
      change (i.val:ℝ) / d = 1 at he
      dsimp [d] at he
      have hf' : f (x i) ≤ f z := by simpa only [he, one_mul,sub_self,zero_mul,add_zero] using h₁
      exact (hf'.trans (le_max_left _ _)).trans (le_add_of_nonneg_right eps)
    · refine ⟨i,j,segment hf hg (le_of_not_ge hi) hj (j.val/d) _ ?_ ?_⟩
      · intro z
        have h := (hopt i z).trans (blend_le (by positivity) (ratio i)
          (le_max_left _ _) (le_max_right _ _))
        have he : (j.val : ℝ)/d = (i.val:ℝ)/d + 1/d := by rw [e]; push_cast; rw [add_div]
        rw [he]
        change (i.val:ℝ)/d * f (x i) + (1-(i.val:ℝ)/d)*g (x i) ≤ _ at h
        change _ ≤ _ + 2*M/d
        rw [div_eq_mul_one_div (2*M)]
        linarith only [h,mul_le_mul_of_nonneg_right (hb i) (by positivity : 0 ≤ 1/d)]
      · intro z
        apply (hopt j z).trans
        exact (blend_le (by positivity) (ratio j) (le_max_left _ _) (le_max_right _ _)).trans
          (le_add_of_nonneg_right eps)
