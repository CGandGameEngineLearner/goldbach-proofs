import Mathlib
import Conjectures.Erdos.P89.RotationBox
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.CrossRayBox

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Based on Conjectures.Erdos.P89.ExceptionalCount, SignificantSet and RotationBox.
The estimates below restrict both coordinates to a prescribed rectangle.
The error terms retain their original scale in the ambient set P.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive Growth Project Passing

variable {P U A B : Finset ℂ} {D E : Finset Segment} {F : StableField}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {H K X a b Z T ρ C c₀ ω ε δ ξ N d : ℝ}

namespace Cross
variable {α : Type} [DecidableEq α] {f : ℂ → α} {r : α → ℂ → Prop}

theorem rectangle_graph (ha : A ⊆ P) (hb : B ⊆ P) (f : ℂ → α) (r : α → ℂ → Prop) :
    graph A B f r = (A ×ˢ B) ∩ graph P P f r := by
  ext s
  rw [graph_mem, mem_inter, mem_product, graph_mem]
  exact ⟨fun h => ⟨h.1, ⟨ha h.1.1, hb h.1.2⟩, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem rows_mono (hb : B ⊆ P) (I : Finset α) (r : α → ℂ → Prop) :
    rows B I r ≤ rows P I r := by
  unfold rows target
  exact sum_le_sum fun _ _ => Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hb))

theorem upper_graph (hu : Upper P D ω C ε) (hω : 0 ≤ ω) (hε : 0 ≤ ε)
    (ha : A ⊆ P) (hb : B ⊆ P) (hr : rows P (P.image f) r ≤ X * P.card) :
    hits D (graph A B f r) ≤
      ω * (C * (graph A B f r).card + ε * (1 + X) * (P.card : ℝ) ^ 2) := by
  refine (hu.graph_le ha hb (I₀ := P.image f)
    (fun x hx => mem_image_of_mem f (ha hx)) r).trans ?_
  have he := add_le_add (Nat.cast_le.mpr (card_le_card ha) : (A.card : ℝ) ≤ P.card)
    ((rows_mono hb _ _).trans hr)
  apply mul_le_mul_of_nonneg_left _ hω
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (le_of_eq (by ring))

/- Keep the ambient partition into light and heavy labels. -/
set_option maxHeartbeats 800000 in
theorem light_rectangle (hu : Upper P D ω C (δ * δ)) (hl : Lower P D ω c₀ (δ * δ))
    (ha : A ⊆ P) (hb : B ⊆ P)
    (hω : 0 ≤ ω) (hc : 0 ≤ C) (hc₀ : 0 ≤ c₀) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (hx : 0 ≤ X) (hr : rows P (P.image f) r ≤ X * P.card) :
    ω * (c₀ * (graph (A ∩ light P f δ) B f (complement r)).card) ≤
      hits D (graph A B f (complement r)) +
        ω * (δ * (C * X + (1 + X) + 2) * (P.card : ℝ) ^ 2) := by
  let V := A ∩ light P f δ
  have hVA : V ⊆ A := inter_subset_left
  have hVL : V ⊆ light P f δ := inter_subset_right
  have hVP := hVA.trans ha
  have hp := hl V hVP B hb
  rw [hits_split _ _ _ f r] at hp
  have h1 := (hits_mono D (graph_sub (f := f) (R₀ := r) hVL hb)).trans
    (hu.light hω hc hδ hd hx hr)
  have h2 := hits_mono D (graph_sub (f := f) (R₀ := complement r) hVA (Subset.refl B))
  have h3 : ω * (δ * δ * P.card * (V.card + (B.card : ℝ))) ≤
      ω * (δ * P.card * ((P.card : ℝ) + P.card)) := by
    have hv : (V.card : ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card hVP)
    have hb' : (B.card : ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card hb)
    have hδ' := mul_le_of_le_one_right hδ hd
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_right hδ' (Nat.cast_nonneg _)) (add_le_add hv hb')
        (by positivity) (by positivity)) hω
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (graph_card_le V B f (complement r)) hc₀) hω
  change ω * (c₀ * (graph V B f (complement r)).card) ≤ _
  linarith only [hp, h1, h2, h3, h4]

set_option maxHeartbeats 800000 in
theorem heavy_rectangle (hl : Lower P D ω c₀ (δ * δ))
    (ha : A ⊆ P) (hb : B ⊆ P)
    (hω : 0 ≤ ω) (hδ : 0 ≤ δ) (hd : δ ≤ 1) (f : ℂ → α) (r : α → ℂ → Prop) :
    ω * (c₀ * (graph (A \ (A ∩ light P f δ)) B f r).card) ≤
      hits D (graph A B f r) + ω * (δ * 2 * (P.card : ℝ) ^ 2) := by
  let V := A \ (A ∩ light P f δ)
  let J := P \ light P f δ
  have hVA : V ⊆ A := sdiff_subset
  have hVJ : V ⊆ J := by
    intro z hz
    obtain ⟨hz, h⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨ha hz, fun h' => h (mem_inter.mpr ⟨hz, h'⟩)⟩
  have he := hl.graph_le (hVA.trans ha) hb (I₀ := J.image f)
    (fun z hz => mem_image_of_mem _ (hVJ hz)) r
  refine he.trans (add_le_add (hits_mono D (graph_sub hVA (Subset.refl B))) ?_)
  apply mul_le_mul_of_nonneg_left _ hω
  have hcount := add_le_add (Nat.cast_le.mpr (card_le_card hVJ) : (V.card : ℝ) ≤ J.card)
    (rows_mono hb (J.image f) r)
  have hh : (δ + 1) * (P.card : ℝ) ≤ 2 * P.card :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have h := (mul_le_mul_of_nonneg_left hcount hδ).trans ((heavy_rows hδ P f r).trans hh)
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ δ * P.card)]

theorem rectangle_coverage (hu : Upper P D ω C (δ * δ)) (hl : Lower P D ω c₀ (δ * δ))
    (ha : A ⊆ P) (hb : B ⊆ P)
    (hω : 0 ≤ ω) (hc : 0 ≤ C) (hc₀ : 0 ≤ c₀) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (hx : 0 ≤ X) (hr : rows P (P.image f) r ≤ X * P.card) :
    ω * (c₀ * (graph A B f (complement r)).card) ≤
      2 * hits D (graph A B f (complement r)) +
        ω * (δ * (C * X + X + 5) * (P.card : ℝ) ^ 2) := by
  have h1 := light_rectangle hu hl ha hb hω hc hc₀ hδ hd hx hr
  have h2 := heavy_rectangle hl ha hb hω hδ hd f (complement r)
  rw [graph_split (show A ∩ light P f δ ⊆ A from inter_subset_left) B f (complement r)]
  linarith only [h1, h2]

theorem links_upper (q : Setup P U F ι H K a Z b)
    (ha : A ⊆ P) (hb : B ⊆ P) (hu : Upper P D ω C ε) (hω : 0 ≤ ω) (hε : 0 ≤ ε) :
    hits (D ∩ (A ×ˢ B)) q.links ≤
      ω * (C * hits (A ×ˢ B) q.links + ε * (1 + exp K) * (P.card : ℝ) ^ 2) := by
  have h := upper_graph hu hω hε ha hb q.rows_bound
  rw [rectangle_graph ha hb] at h
  simpa only [hits, Setup.links, inter_assoc] using h

theorem holes_lower (q : Setup P U F ι H K a Z b)
    (ha : A ⊆ P) (hb : B ⊆ P) (hu : Upper P D ω C (δ * δ))
    (hl : Lower P D ω c₀ (δ * δ)) (hω : 0 ≤ ω) (hc : 0 ≤ C) (hc₀ : 0 ≤ c₀)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) :
    ω * (c₀ * hits (A ×ˢ B) q.holes) ≤ 2 * hits (D ∩ (A ×ˢ B)) q.holes +
      ω * (δ * (C * exp K + exp K + 5) * (P.card : ℝ) ^ 2) := by
  have h := rectangle_coverage hu hl ha hb hω hc hc₀ hδ hd (exp_pos _).le q.rows_bound
  rw [rectangle_graph ha hb] at h
  simpa only [hits, Setup.holes, inter_assoc] using h

theorem holes_lost (q : Setup P U F ι H K a Z b)
    (he : E ⊆ D) (hn : (D.card : ℝ) ≤ E.card + ω * N * (P.card : ℝ) ^ 2)
    (hl : hits (E ∩ (A ×ˢ B)) q.holes ≤ ω * ξ * (P.card : ℝ) ^ 2) :
    hits (D ∩ (A ×ˢ B)) q.holes ≤ ω * (N + ξ) * (P.card : ℝ) ^ 2 := by
  have hs : (D ∩ (A ×ˢ B)) ∩ q.holes ⊆ ((E ∩ (A ×ˢ B)) ∩ q.holes) ∪ (D \ E) := by
    intro z hz
    obtain ⟨h, hz⟩ := mem_inter.mp hz
    obtain ⟨hzD, hzAB⟩ := mem_inter.mp h
    by_cases hE : z ∈ E
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨hE, hzAB⟩, hz⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hzD, hE⟩)
  have h1 := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans (card_union_le ..))
  have h2 := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card he)
  rw [Nat.cast_add] at h1 h2
  unfold hits at hl ⊢
  linarith only [hl, hn, h1, h2]

theorem twice_area (hab : Disjoint A B) (hP : P = A ∪ B) (hs : A.card = B.card) :
    (P.card : ℝ) ^ 2 = 4 * (A.card : ℝ) * B.card := by
  rw [hP, card_union_of_disjoint hab, Nat.cast_add, hs]
  ring

theorem reduce_full (q : Setup P U F ι H K a Z b)
    (hab : Disjoint A B) (hP : P = A ∪ B) (hs : A.card = B.card)
    (he : E ⊆ D) (hω : 0 < ω) (hc : 0 ≤ C) (hc₀ : 0 < c₀)
    (hu : Upper P D ω C (δ * δ)) (hv : Lower P D ω c₀ (δ * δ))
    (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (hn : (D.card : ℝ) ≤ E.card + ω * N * (P.card : ℝ) ^ 2)
    (hl : hits (E ∩ (A ×ˢ B)) q.holes ≤ ω * ξ * (P.card : ℝ) ^ 2)
    (ht : 2 * (N + ξ) + δ * (C * exp K + exp K + 5) ≤ c₀ / 8 * d) :
    hits (A ×ˢ B) q.holes ≤ d / 2 * A.card * B.card := by
  have ha : A ⊆ P := by rw [hP]; exact subset_union_left
  have hb : B ⊆ P := by rw [hP]; exact subset_union_right
  have h1 := holes_lower q ha hb hu hv hω.le hc hc₀.le hδ hd
  have h2 := holes_lost q he hn hl
  have h3 := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ω * (P.card : ℝ) ^ 2)
  have h4 : hits (A ×ˢ B) q.holes ≤ d / 8 * (P.card : ℝ) ^ 2 := by
    apply le_of_mul_le_mul_left _ (mul_pos hω hc₀)
    linarith only [h1, h2, h3]
  rw [twice_area hab hP hs] at h4
  linarith only [h4]

theorem reduce_dense (q : Setup P U F ι H K a Z b)
    (hab : Disjoint A B) (hP : P = A ∪ B)
    (he : E ⊆ D) (hω : 0 < ω) (hc : 0 < C) (hc₀ : 0 < c₀)
    (hu : Upper P D ω C ε) (hε : 0 ≤ ε)
    (hn : ω * c₀ * (P.card : ℝ) ^ 2 ≤ hits E (A ×ˢ B))
    (hl : hits (E ∩ (A ×ˢ B)) q.holes ≤ ω * ξ * (P.card : ℝ) ^ 2)
    (ht : ξ + ε * (1 + exp K) ≤ c₀ / 2) :
    2 * (c₀ / C) * A.card * B.card ≤ hits (A ×ˢ B) q.links := by
  have ha : A ⊆ P := by rw [hP]; exact subset_union_left
  have hb : B ⊆ P := by rw [hP]; exact subset_union_right
  have hg : hits (E ∩ (A ×ˢ B)) q.links ≤ hits (D ∩ (A ×ˢ B)) q.links :=
    Nat.cast_le.mpr (card_le_card (inter_subset_inter
      (inter_subset_inter he (Subset.refl _)) (Subset.refl _)))
  have h1 := q.hits_add (show E ∩ (A ×ˢ B) ⊆ P ×ˢ P from
    inter_subset_right.trans (product_subset_product ha hb))
  have h2 := links_upper q ha hb hu hω.le hε
  have h3 := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ω * (P.card : ℝ) ^ 2)
  have h4 : c₀ / (2 * C) * (P.card : ℝ) ^ 2 ≤ hits (A ×ˢ B) q.links := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hω
    change ω * c₀ * (P.card : ℝ) ^ 2 ≤ ((E ∩ (A ×ˢ B)).card : ℝ) at hn
    linarith only [hn, h1, h2, h3, hg, hl]
  have h5 : 4 * (A.card : ℝ) * B.card ≤ (P.card : ℝ) ^ 2 := by
    rw [hP, card_union_of_disjoint hab, Nat.cast_add]
    nlinarith only [sq_nonneg ((A.card : ℝ) - B.card)]
  exact le_trans (le_of_eq (by field_simp <;> ring))
    ((mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ c₀ / (2 * C))).trans h4)

end Cross

namespace Bounds

/- Almost all of the tested edges survive. The factor eight pays for
   restricting to one oriented rectangle and for the two centers. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem cross_improve (hc : 0 < C) (hd : 0 < c₀) :
    ∀ᶠ x : ℝ in atTop, ∀ (P U A B : Finset ℂ) (F : StableField) (ι : Type)
      [Fintype ι] [DecidableEq ι] (q : Grouping P U F ι x),
      (F.degree : ℝ) ≤ exp (0.001 * x) →
      Source P U F (exp (2 * x)) (exp (4 * x)) →
      A.Nonempty → Disjoint A B → P = A ∪ B → A.card = B.card →
      ∀ (ω : ℝ) (D E : Finset Segment), 0 < ω → E ⊆ D →
      coarse P D ω C x → Lower P D ω c₀ (error x * error x) →
      (D.card : ℝ) ≤ E.card + ω * exp (-0.04 * x) * (P.card : ℝ) ^ 2 →
      hits (E ∩ (A ×ˢ B)) q.holes ≤ ω * exp (-0.06 * x) * (P.card : ℝ) ^ 2 →
      ∃ Q ⊆ A, ∃ R ⊆ B,
        (1 - exp (-0.03 * x)) * A.card ≤ (Q.card : ℝ) ∧
        (1 - exp (-0.03 * x)) * B.card ≤ (R.card : ℝ) ∧
        Nonempty (BoxData (Q ∪ R) F (exp (20 * x))) := by
  filter_upwards [cross_box_ready, strong_rate C (by positivity : 0 < c₀ / 8)]
    with x hbox hr
  intro P U A B F ι _ _ q hf hs ha hab hP hn ω D E hω he hu hv hkeep hl
  have hb : B.Nonempty := card_pos.mp (by rw [← hn]; exact card_pos.mpr ha)
  have haP : A ⊆ P := by rw [hP]; exact subset_union_left
  have hbP : B ⊆ P := by rw [hP]; exact subset_union_right
  have h := Cross.reduce_full q hab hP hn he hω hc.le hd hu hv
    (error_pos x).le (error_le x) hkeep hl hr.1
  refine hbox P U F ι q hf hs A B ha hb hab hP _ hr.2 ?_
  have hρ := (exp_pos _).le.trans hr.2
  have hε : 0 ≤ 1 - 2 * (exp (-0.03 * x) / 2) := by linarith only [hρ]
  have hlinks := Cross.holes_to_links q haP hbP hε h
  rwa [show 2 * (exp (-0.03 * x) / 2) = exp (-0.03 * x) by ring] at hlinks

/- With only an upper bound for the sieve, a positive proportion in the
   rectangle suffices. No balance assumption on the colors is needed. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem cross_first (hc : 0 < C) (hd : 0 < c₀) :
    ∀ᶠ x : ℝ in atTop, ∀ (P U A B : Finset ℂ) (F : StableField) (ι : Type)
      [Fintype ι] [DecidableEq ι] (q : Grouping P U F ι x),
      (F.degree : ℝ) ≤ exp (0.001 * x) →
      Source P U F (exp (2 * x)) (exp (4 * x)) →
      A.Nonempty → B.Nonempty → Disjoint A B → P = A ∪ B →
      ∀ (ω : ℝ) (D E : Finset Segment), 0 < ω → E ⊆ D →
      coarse P D ω C x → ω * c₀ * (P.card : ℝ) ^ 2 ≤ hits E (A ×ˢ B) →
      hits (E ∩ (A ×ˢ B)) q.holes ≤ ω * exp (-0.06 * x) * (P.card : ℝ) ^ 2 →
      ∃ Q ⊆ A, ∃ R ⊆ B,
        c₀ / C * A.card ≤ (Q.card : ℝ) ∧ c₀ / C * B.card ≤ (R.card : ℝ) ∧
        Nonempty (BoxData (Q ∪ R) F (exp (20 * x))) := by
  filter_upwards [cross_box_ready, weak_rate hc hd] with x hbox hr
  intro P U A B F ι _ _ q hf hs ha hb hab hP ω D E hω he hu hn hl
  have h := Cross.reduce_dense q hab hP he hω hc hd hu
    (mul_self_nonneg _) hn hl hr.1
  have hρ : exp (-exp (0.11 * x)) ≤ c₀ / C :=
    hr.2.trans (div_le_div_of_nonneg_left hd.le hc (by linarith))
  refine hbox P U F ι q hf hs A B ha hb hab hP _ hρ ?_
  exact h.trans (le_mul_of_one_le_left (hits_nonneg _ _) (le_add_of_nonneg_right (by positivity)))

end Bounds
end Erdos89.Rotation
end
