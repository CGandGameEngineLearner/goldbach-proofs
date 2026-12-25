import Conjectures.TriangleLogSaving.Oa03.Classify
import Conjectures.TriangleLogSaving.Oa03.Geometry

open Finset WOa01
namespace WOa03


lemma uniqueCollision (H : ∀ a ∈ range 2, ∀ b ∈ range 8, ∀ c ∈ range 4, sweepAlt a b c = true) :
    ∀ z ∈ pool, ∀ w v, collide z w v → ∀ S : Finset ℕ,
    (∀ i, i ∈ S ↔ i ∈ I ∧ dif z w v i ≠ 0) → z = y0 ∧ S = {86,177} := by
  intro z hz w v hc S hS
  obtain ⟨hw,hv,hne,hsq⟩ := hc
  have hs : S ⊆ I := fun i hi => ((hS i).mp hi).1
  have hn : ∀ i ∈ S, dif z w v i ≠ 0 := fun i hi => ((hS i).mp hi).2
  have hm : ∀ i ∈ I, i ∉ S → dif z w v i = 0 := by
    intro i hi h; by_contra hh; exact h ((hS i).mpr ⟨hi,hh⟩)
  -- Deleting one row still leaves an injective linear map.
  have hr : ∀ e ∈ I, ¬ S ⊆ {e} := by
    intro e he heS
    have hl : ∀ i ∈ I.erase e, lin (tab z i) (fun x => w x - v x) = 0 := by
      intro i hi
      have hi' := mem_erase.mp hi
      have h := hm i hi'.2 (fun h => hi'.1 (mem_singleton.mp (heS h)))
      simpa only [dif,lin_eval,mul_sub,sum_sub_distrib] using h
    have heq := rankOK_of_tq hz e he _ hl
    exact hne (fun x hx => sub_eq_zero.mp (heq x hx))
  -- A nonzero difference forces opposite signs. Each flipped row thus
  -- has precisely half the total mass of the strictly positive sum w + v.
  have hz' (i : ℕ) (hi : i ∈ S) : lin (tab z i) (fun x => w x + v x) = 0 := by
    have h := (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq i (hs hi))).resolve_left (sub_ne_zero.mp (hn i hi))
    have hh : lin (tab z i) w + lin (tab z i) v = 0 := by rw [h,neg_add_cancel]
    simpa only [lin_eval,mul_add,sum_add_distrib] using hh
  have hg : connected S := fun i hi j hj hij => edge z hz (fun x => w x + v x)
    (fun x hx => add_pos (hw x hx) (hv x hx)) (hs hi) (hs hj) hij (hz' i hi) (hz' j hj)
  obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := cfg_of_mem z hz
  exact classify (H a ha b hb c hc) S _ hs hg hn hr (equations a b c ha hb hc w v S hs hm)

end WOa03
