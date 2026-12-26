import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.CoreClasses

namespace SevenOdd
open Finset

/-- Changing prescribed signs preserves distinct subset sums on a set
where the sign map is injective. An entry with its sign reversed also
has its membership bit reversed. This translates all subset sums by
a common constant. -/
theorem pull_sign {S : ZS} (p : ℤ → Prop) [DecidablePred p]
    (hi : Set.InjOn (fun x => if p x then x else -x) (S : Set ℤ))
    (h : Independent (S.image fun x => if p x then x else -x)) :
    Independent S := by
  let f := fun x => if p x then x else -x
  let test := fun (A : ZS) (x : ℤ) => if p x then x ∈ A else x ∉ A
  classical
  let flip := fun A => (S.filter (test A)).image f
  have sub (A) : flip A ⊆ S.image f := image_mono f (filter_subset _ _)
  have mem {x} (hx : x ∈ S) (A) : f x ∈ flip A ↔ test A x := by
    constructor
    · intro hx'
      obtain ⟨y,hy,hf⟩ := mem_image.mp hx'
      obtain ⟨hy',hyt⟩ := mem_filter.mp hy
      have : y = x := hi hy' hx hf
      rwa [← this]
    · exact fun ht => mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,ht⟩,rfl⟩
  have shift (A) (hA : A ⊆ S) :
      (flip A).sum id = A.sum id + ∑ x ∈ S, if p x then 0 else -x := by
    have hi' : Set.InjOn f (↑(S.filter (test A)) : Set ℤ) :=
      hi.mono (show ↑(S.filter (test A)) ⊆ (S : Set ℤ) from filter_subset _ _)
    have ht : (∑ x ∈ S, if x ∈ A then x else 0) = A.sum id := by
      rw [sum_ite_mem, inter_eq_right.mpr hA]
      rfl
    rw [← ht, ← sum_add_distrib]
    unfold flip
    rw [sum_image hi', sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ A <;> by_cases hp : p x <;> simp [f,hx,hp]
  intro A hA B hB he
  have hf := h _ (sub A) _ (sub B) (by rw [shift A hA, shift B hB, he])
  ext x
  by_cases hx : x ∈ S
  · have ht : test A x ↔ test B x := by rw [← mem hx, ← mem hx, hf]
    by_cases hp : p x <;> simp [test,hp] at ht <;> tauto
  exact iff_of_false (mt (@hA x) hx) (mt (@hB x) hx)

theorem small_sign {S : ZS} {r : ℕ} (p : ℤ → Prop) [DecidablePred p]
    (hi : Set.InjOn (fun x => if p x then x else -x) (S : Set ℤ))
    (hs : Small S r) : Small (S.image fun x => if p x then x else -x) r := by
  intro U hU hu
  obtain ⟨A,ha,rfl⟩ := subset_image_iff.mp hU
  exact card_image_le.trans (hs A ha (pull_sign p (hi.mono ha) hu))

theorem orient {S : ZS} (hp : ∀ x ∈ S, 0 < x ∧ Odd x) (hs : Small S 6) :
    ∃ U : ZS, U.card = S.card ∧ residue U 1 4 ∧ Small U 6 := by
  let f := fun x : ℤ => if x % 4 = 1 then x else -x
  have hi : Set.InjOn f (S : Set ℤ) := by
    intro x hx y hy he
    have h₁ := (hp x hx).1
    have h₂ := (hp y hy).1
    unfold f at he
    split_ifs at he <;> omega
  refine ⟨S.image f, card_image_of_injOn hi, ?_,
    small_sign (fun x => x % 4 = 1) hi hs⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨j,h⟩ := (hp x hx).2
  unfold f
  split <;> omega

variable {S A B C D : ZS} {r : ℤ}

/-- A single class modulo eight cannot contain 29 of the points. -/
theorem no_large_class (hs : Small S 6) (hr : r % 4 = 1)
    (hA : A ⊆ S) (ra : residue A r 8) : A.card ≤ 28 := by
  by_contra! ha
  obtain ⟨P,hp,hc,hb⟩ := selectSeven A ha
  have hh := hs P (hp.trans hA) (hb.independent_eight hr (ra.mono hp) hc.le)
  omega

theorem one_side (hs : Small S 6)
    (hA : A ⊆ S) (hB : B ⊆ S) (hC : C ⊆ S) (hD : D ⊆ S)
    (hr : r % 4 = 1) (ra : residue A r 16) (rb : residue B (-3*r) 16)
    (rc : residue C (9*r) 16) (rd : residue D (5*r) 16)
    (hl : 17 ≤ A.card + C.card) (hne : 0 < B.card + D.card)
    (hn : A.card + B.card + C.card + D.card = 33) : False := by
  rcases le_total C.card A.card with h | h
  · exact classes_impossible hs hA hB hC hD hr ra rb rc rd h hl hne hn
  refine classes_impossible hs hC hD hA hB (r := 9*r) (by omega) rc ?_ ?_ ?_ h
    (by omega) (by omega) (by omega)
  · intro x hx
    have := rd x hx
    omega
  · intro x hx
    have := ra x hx
    omega
  · intro x hx
    have := rb x hx
    omega

def layer (S : ZS) (r m : ℤ) := S.filter fun x => m ∣ x-r

theorem layer_subset (S : ZS) (r m : ℤ) : layer S r m ⊆ S := filter_subset _ _

theorem layer_residue (S : ZS) (r m : ℤ) : residue (layer S r m) r m :=
  fun _ hx => (mem_filter.mp hx).2

theorem split_cards (S : ZS) (a b c m k : ℤ)
    (h : ∀ x ∈ S, (m ∣ x-a) ↔ ((k ∣ x-b) ∨ (k ∣ x-c)))
    (hd : ∀ x ∈ S, k ∣ x-b → ¬ k ∣ x-c) :
    (layer S a m).card = (layer S b k).card + (layer S c k).card := by
  have he : layer S a m = layer S b k ∪ layer S c k := by
    ext x
    simp only [layer, mem_union, mem_filter]
    by_cases hx : x ∈ S
    · simpa only [hx, true_and] using h x hx
    simp [hx]
  rw [he, card_union_of_disjoint]
  exact disjoint_left.mpr fun x hx hy =>
    hd x (mem_filter.mp hx).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2

theorem oriented (hs : Small S 6) (h : residue S 1 4) (hn : S.card = 33) : False := by
  have h₀ : layer S 1 4 = S := filter_eq_self.mpr h
  have hab := split_cards S 1 1 5 4 8 (by intro x _; omega) (by intro x _; omega)
  have hac := split_cards S 1 1 9 8 16 (by intro x _; omega) (by intro x _; omega)
  have hbd := split_cards S 5 (-3) 5 8 16 (by intro x _; omega) (by intro x _; omega)
  rw [h₀, hn] at hab
  have hl := no_large_class hs (by decide : (1:ℤ) % 4 = 1)
    (layer_subset S 1 8) (layer_residue S 1 8)
  have hr := no_large_class hs (by decide : (5:ℤ) % 4 = 1)
    (layer_subset S 5 8) (layer_residue S 5 8)
  by_cases hp : 17 ≤ (layer S 1 8).card
  · exact one_side hs (layer_subset S 1 16) (layer_subset S (-3) 16)
      (layer_subset S 9 16) (layer_subset S 5 16) (r := 1) (by decide)
      (layer_residue _ _ _) (layer_residue _ _ _) (layer_residue _ _ _) (layer_residue _ _ _)
      (by omega) (by omega) (by omega)
  refine one_side hs (layer_subset S 5 16) (layer_subset S 1 16)
    (layer_subset S (-3) 16) (layer_subset S 9 16) (r := 5) (by decide)
    (layer_residue S 5 16) ?_ ?_ ?_ (by omega) (by omega) (by omega)
  · intro x hx
    have := layer_residue S 1 16 x hx
    omega
  · intro x hx
    have := layer_residue S (-3) 16 x hx
    omega
  · intro x hx
    have := layer_residue S 9 16 x hx
    omega

/-- Every 33 distinct positive odd integers contain seven with all subset sums distinct. -/
theorem odd_six (O : ZS) (ho : ∀ x ∈ O, 0 < x ∧ Odd x) (hs : Small O 6) :
    O.card ≤ 32 := by
  by_contra! hn
  obtain ⟨P,hp,hc⟩ := exists_subset_card_eq (show 33 ≤ O.card by omega)
  obtain ⟨U,hu,hr,hs'⟩ := orient (S := P) (fun x hx => ho x (hp hx))
    (fun T ht => hs T (ht.trans hp))
  exact oriented hs' hr (hu.trans hc)

end SevenOdd
