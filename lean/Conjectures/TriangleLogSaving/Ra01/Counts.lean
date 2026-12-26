import Conjectures.TriangleLogSaving.Ra01.Mode0
import Conjectures.TriangleLogSaving.Ra01.Mode1

/-!
RA01 reduces to four independent counts. The two possible actions on
the length-80 relations have the same contribution because their middle
classes have identical sizes and identical numbers of paths.
-/

namespace RAOne

open Finset PhaseRows JR11Code JG11 Conjectures.TriangleLogSaving.Rg01Aux
  Ra05Aux Ra05Graph Ra05Data Ra05Bridge
open scoped Classical

def total : ℕ := (48 : ℕ).factorial * (43 : ℕ).factorial *
  (43 : ℕ).factorial * (37 : ℕ).factorial

lemma four_counts {α β γ δ : Type} (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ)
    (a b c d : ℕ) (ha : A.card = a) (hb : B.card = b) (hc : C.card = c) (hd : D.card = d) :
    (A ×ˢ B ×ˢ C ×ˢ D).card = a * b * c * d ∧
    (A ×ˢ B ×ˢ C ×ˢ D).card = a * c * b * d := by
  rw [card_product, card_product, card_product, ha, hb, hc, hd]
  constructor <;> ring

lemma card_ok0 : (pathSet G0 trip0 ×ˢ pathSet G1 trip1 ×ˢ pathSet G2 trip2 ×ˢ pathSet G3 trip3).card = (count48 G0 * count43 G1 * count43 G2 * count37 G3) :=
  (four_counts _ _ _ _ _ _ _ _ (pathCard0 G0) (pathCard1 G1) (pathCard2 G2) (pathCard3 G3)).1

lemma card_ok1 : (pathSet G0 trip0 ×ˢ pathSet G2 trip1 ×ˢ pathSet G1 trip2 ×ˢ pathSet G3 trip3).card = (count48 G0 * count43 G1 * count43 G2 * count37 G3) :=
  (four_counts _ _ _ _ _ _ _ _ (pathCard0 G0) (pathCard1 G2) (pathCard2 G1) (pathCard3 G3)).2

lemma encode_iff (a : Lab) :
    Enc (fn a) ↔ (∃ p, mkLab0 p = a) ∨ ∃ p, mkLab1 p = a := by
  constructor
  · intro ha
    rcases classMap (enc_bij ha) ha with h0 | h1
    · exact Or.inl ((exists_mkLab_of_enc ha).1 h0)
    · exact Or.inr ((exists_mkLab_of_enc ha).2 h1)
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact mkLab0_enc p
    · exact mkLab1_enc p

lemma card_images (A B : Finset ProdPerm) :
    (A.image mkLab0 ∪ B.image mkLab1).card = A.card + B.card := by
  have h : Disjoint (A.image mkLab0) (B.image mkLab1) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨p, _, rfl⟩ := mem_image.mp ha
    obtain ⟨q, _, heq⟩ := mem_image.mp hb
    exact enc_not_both_keep_swp (mkLab0_enc p) (mkLab0_isKeep p) (heq ▸ mkLab1_isSwp q)
  rw [card_union_of_disjoint h, card_image_of_injective _ mkLab0_inj,
    card_image_of_injective _ mkLab1_inj]

lemma combine {a b c d : ℕ} (h : a = b + c) (h₁ : b = d) (h₂ : c = d) : a = 2 * d := by
  rw [h, h₁, h₂, two_mul]

lemma exact_counts (pop pairs : Finset (Fin 171 → Fin 16814))
    (hpop : ∀ a, a ∈ pop ↔ Enc (fn a))
    (hpair : ∀ a, a ∈ pairs ↔ a ∈ pop ∧ passAll a) :
    pop.card = 2 * total ∧ pairs.card = 2 * (count48 G0 * count43 G1 * count43 G2 * count37 G3) := by
  have hp : pop = univ.image mkLab0 ∪ univ.image mkLab1 := by
    ext a
    simp only [hpop, encode_iff, mem_union, mem_image, mem_univ, true_and]
  have hs : pairs = ok0.image mkLab0 ∪ ok1.image mkLab1 := by
    ext a
    rw [hpair, hpop, encode_iff, mem_union]
    constructor
    · rintro ⟨(⟨p, rfl⟩ | ⟨p, rfl⟩), h⟩
      · exact Or.inl (mem_image.mpr ⟨p, (mem_ok0 p).mp h, rfl⟩)
      · exact Or.inr (mem_image.mpr ⟨p, (mem_ok1 p).mp h, rfl⟩)
    · rintro (h | h)
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
        exact ⟨Or.inl ⟨p,rfl⟩, (mem_ok0 p).mpr hp⟩
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
        exact ⟨Or.inr ⟨p,rfl⟩, (mem_ok1 p).mpr hp⟩
  have hu : (univ : Finset ProdPerm).card = total := by
    simp only [card_univ, ProdPerm, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
      total, mul_assoc]
  constructor
  · exact combine ((congrArg Finset.card hp).trans (card_images univ univ)) hu hu
  · exact combine ((congrArg Finset.card hs).trans (card_images ok0 ok1)) card_ok0 card_ok1

lemma transfer {a b u v : ℕ} (h₁ : a = 2 * u) (h₂ : b = 2 * v)
    (hu : 0 < u) (hl : u ≤ 10 ^ 30 * v) (hh : 10 ^ 20 * v ≤ u) :
    0 < a ∧ a ≤ 10^30 * b ∧ 10^20 * b ≤ a := by
  rw [h₁, h₂, mul_left_comm (10^30 : ℕ) 2, mul_left_comm (10^20 : ℕ) 2]
  exact ⟨Nat.mul_pos (by decide) hu, Nat.mul_le_mul_left 2 hl, Nat.mul_le_mul_left 2 hh⟩

theorem reduce (pop pairs : Finset (Fin 171 → Fin 16814))
    (hpop : ∀ a, a ∈ pop ↔ Enc (fn a))
    (hpair : ∀ a, a ∈ pairs ↔ a ∈ pop ∧ passAll a)
    (lower : total ≤ 10 ^ 30 * (count48 G0 * count43 G1 * count43 G2 * count37 G3))
    (upper : 10 ^ 20 * (count48 G0 * count43 G1 * count43 G2 * count37 G3) ≤ total) :
    0 < pop.card ∧ pop.card ≤ 10^30 * pairs.card ∧ 10^20 * pairs.card ≤ pop.card := by
  obtain ⟨hp, hq⟩ := exact_counts pop pairs hpop hpair
  have ht : 0 < total := by
    unfold total
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.factorial_pos _)) (Nat.factorial_pos _)
  exact transfer hp hq ht lower upper

end RAOne
