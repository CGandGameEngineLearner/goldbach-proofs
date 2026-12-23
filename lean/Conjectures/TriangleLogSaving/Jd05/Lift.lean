import Conjectures.TriangleLogSaving.Jd05.Cuts
import Conjectures.TriangleLogSaving.Jd05.Scene

/- Transport robustness on the 171 positions along the fixed bijection.
   A complemented cut changes only the sign of the unsigned reading. -/
namespace Extra
open Finset PhaseRows
open JRSeven (D q separated points imageQ)
noncomputable section
open scoped Classical
def good (w : ℕ → ℝ) :=
  (∀ x ∈ rowset, 0 ≤ w x) ∧ 3 ≤ (rowset.filter fun x => 0 < w x).card
def readSq (U : Finset ℕ) (w : ℕ → ℝ) :=
  (∑ x ∈ rowset, if x ∈ U then -w x else w x)^2
def Recovery := ∀ ⦃e : ℕ⦄ ⦃m d : ℕ → ℝ⦄, e ∈ I → Scene e m d → ∀ x ∈ D, d x = 0

lemma injective : Set.InjOn q (↑D : Set ℕ) :=
  fun x hx y hy h => separated x hx y hy h

lemma pull {w : ℕ → ℝ} (h : good w) :
    (∀ x ∈ D, 0 ≤ (w ∘ q) x) ∧ 3 ≤ (live (w ∘ q)).card := by
  refine ⟨fun x hx => h.1 _ (points x hx).2, h.2.trans ?_⟩
  apply le_trans _ (card_image_le (s := live (w ∘ q)) (f := q))
  apply card_le_card
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  rw [← imageQ] at hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact mem_image_of_mem q (mem_filter.mpr ⟨hx,hp'⟩)

set_option maxRecDepth 8192 in
lemma transport {i : ℕ} (hi : i ∈ I) (w : ℕ → ℝ) :
    readSq (cut (V i)) w = score (w ∘ q) i ^ 2 := by
  unfold readSq
  rw [← imageQ, sum_image injective, ← readout]
  apply sq_eq_sq_iff_eq_or_eq_neg.mpr
  cases hf : sw.testBit i
  · left
    refine sum_congr rfl fun x hx => ?_
    have h := faithful i x hi hx
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    simp only [h,Function.comp_apply]
  · right
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x hx => ?_
    have h := faithful i x hi hx
    simp only [hf, ↓reduceIte] at h
    by_cases a : x ∈ R i <;> simp [h,a]

set_option maxRecDepth 8192 in
lemma robust (recover : Recovery) :
    ∀ E ∈ I.image V, ∀ w v : ℕ → ℝ, good w → good v →
    (∀ U ∈ (I.image V).erase E, readSq (cut U) w = readSq (cut U) v) →
    ∀ i ∈ rowset, w i = v i := by
  intro E hE w v hw hv hsq
  obtain ⟨e,he,rfl⟩ := mem_image.mp hE
  obtain ⟨aw,bw⟩ := pull hw
  have h : ∀ i ∈ I, i ≠ e → score (w ∘ q) i ^ 2 = score (v ∘ q) i ^ 2 := by
    intro i hi ne
    rw [← transport hi,← transport hi]
    exact hsq _ (mem_erase.mpr ⟨fun eq => ne (different hi he eq),mem_image_of_mem V hi⟩)
  have hs := make_scene aw (pull hv).1 bw h
  intro p hp
  rw [← imageQ] at hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact sub_eq_zero.mp (recover he hs x hx)

lemma masks_ok : I.image V ⊆ (range 169).powerset ∧ (I.image V).card = 176 := by
  constructor
  · intro U hU
    obtain ⟨i,_,rfl⟩ := mem_image.mp hU
    exact mem_powerset.mpr (allowed i)
  · rw [card_image_of_injOn different]
    exact card_range _
end
end Extra
