import Conjectures.Collatz.FourthCapCollapse.Layers
import Conjectures.Collatz.FourthCapCollapse.Split

open Finset
open scoped Classical
open Esythium.ScaleProfilePrimitives Esythium.ScaleProfileResearch
namespace CapCollapse

lemma leading_at (r n t i y : ℕ) (hd : 0 < D r) (hi : i ≤ D r)
    (hbin : (2*t) * Nat.choose (n+3*i) i * Nat.choose (n+3*(D r-i)) (D r-i)
      ≤ Nat.choose (2*n+2-3*D r) (D r)) :
    t * ((leading r n i).filter (fun x => U (2*n) x = y)).card ≤
      ((sel r n).filter (fun x => U (2*n) x = y)).card := by
  rcases ((leading r n i).filter (fun x => U (2*n) x = y)).eq_empty_or_nonempty with
    hh | ⟨z,hz⟩
  · simp [hh]
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨hz,hk,_⟩ := mem_filter.mp hz
  obtain ⟨hzi,hzy⟩ := mem_filter.mp hz
  have hb := FourthLift.band (2*n) z hzi (show 0 < K (2*n) z by omega)
  change 3^K (2*n) z < U (2*n) z ∧ U (2*n) z < 2*3^K (2*n) z ∧ U (2*n) z % 3 ≠ 0 at hb
  rw [he,hk] at hb
  rw [he] at hzy
  have hs : ((leading r n i).filter (fun x => U (2*n) x = y)) ⊆ part n y i := by
    intro x hx
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    obtain ⟨hx,_,hi'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hx).1,ha⟩,hi'⟩
  have ht : mass n y ⊆ ((sel r n).filter (fun x => U (2*n) x = y)) :=
    fun x hx => mem_filter.mpr ⟨mass_sub n hzy hx,(mem_filter.mp hx).2⟩
  refine (Nat.mul_le_mul_left _ (card_le_card hs)).trans (le_trans ?_ (card_le_card ht))
  apply Nat.le_of_mul_le_mul_left _ (q_positive (D r))
  calc
    _ = t * (q (D r) * (part n y i).card) := by ac_rfl
    _ ≤ t * (2 * Nat.choose (n+3*i) i * Nat.choose (n+3*(D r-i)) (D r-i)) :=
      Nat.mul_le_mul_left t (split_bound n _ y i hd hi hb.1 hb.2.1 hb.2.2)
    _ = 2*t * Nat.choose (n+3*i) i * Nat.choose (n+3*(D r-i)) (D r-i) := by ac_rfl
    _ ≤ _ := hbin.trans (mass_large n (D r) y hd hb.1 hb.2.1 hb.2.2)

lemma leading_small (r n t i : ℕ) (hd : 0 < D r) (hi : i ≤ D r)
    (hbin : (2*t) * Nat.choose (n+3*i) i * Nat.choose (n+3*(D r-i)) (D r-i)
      ≤ Nat.choose (2*n+2-3*D r) (D r)) :
    t * (leading r n i).card ≤ (sel r n).card := by
  let f := U (2*n)
  let Z := (sel r n).image f
  have hm : Set.MapsTo f (↑(leading r n i)) (↑Z) :=
    fun x hx => mem_image_of_mem f (mem_filter.mp hx).1
  have ht : Set.MapsTo f (↑(sel r n)) (↑Z) :=
    fun x hx => mem_image_of_mem f hx
  rw [card_eq_sum_card_fiberwise hm, card_eq_sum_card_fiberwise ht, mul_sum]
  exact sum_le_sum fun y _ => leading_at r n t i y hd hi hbin

end CapCollapse
