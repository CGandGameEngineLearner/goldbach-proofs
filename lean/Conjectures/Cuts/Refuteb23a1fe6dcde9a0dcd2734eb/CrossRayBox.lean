import Mathlib
import Conjectures.Erdos.P89.SignificantSet

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Based on Conjectures.Erdos.P89.RayBox and Conjectures.Erdos.P89.SignificantSet.
Changes for Erdős problem 661 include selecting adjacent centers in a bipartite
graph and fitting both sets of neighbors in the same number field box.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation

namespace Cross

/- Each nonempty fiber contributes one copy of the weight. -/
theorem fiber_weight {α β : Type} [DecidableEq β] {D : Finset α} {V : Finset β}
    (f : α → β) (hf : ∀ z ∈ D, f z ∈ V) {w : ℝ} (hw : 0 ≤ w) :
    (∑ z ∈ D, w / ((D.filter fun y => f y = f z).card : ℝ)) ≤ V.card * w := by
  let p (b : β) := w / ((D.filter fun y => f y = b).card : ℝ)
  change (∑ z ∈ D, p (f z)) ≤ (V.card : ℝ) * w
  rw [← sum_fiberwise_of_maps_to' hf p]
  calc
    _ ≤ ∑ _b ∈ V, w := by
      refine sum_le_sum fun b _ => ?_
      rw [sum_const, nsmul_eq_mul]
      unfold p
      by_cases h : ((D.filter fun y => f y = b).card : ℝ) = 0
      · rw [h, zero_mul]
        exact hw
      · exact (mul_div_cancel₀ _ h).le
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/- At density d one can take ρ = d / (2 - d). In particular one can use
   d/2 for sparse graphs or 1 - 2ε when at most ε of the edges are missing. -/
set_option maxHeartbeats 800000 in
theorem double_star {α β : Type} [DecidableEq α] [DecidableEq β]
    {A : Finset α} {B : Finset β} {E : Finset (α × β)} {ρ : ℝ}
    (ha : A.Nonempty) (hb : B.Nonempty) (hs : E ⊆ A ×ˢ B) (hρ : 0 < ρ)
    (he : 2 * ρ * A.card * B.card ≤ (1 + ρ) * E.card) :
    ∃ z ∈ E, ∃ Q ⊆ A, ∃ R ⊆ B,
      ρ * A.card ≤ (Q.card : ℝ) ∧ ρ * B.card ≤ (R.card : ℝ) ∧
      (∀ x ∈ Q, (x, z.2) ∈ E) ∧ (∀ y ∈ R, (z.1, y) ∈ E) := by
  have ha' : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ha)
  have hb' : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hb)
  have he' : 0 < (E.card : ℝ) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) he) (by positivity)
  let row (x : α) := E.filter fun z => z.1 = x
  let col (y : β) := E.filter fun z => z.2 = y
  let r (z : α × β) := (B.card : ℝ) / (row z.1).card
  let c (z : α × β) := (A.card : ℝ) / (col z.2).card
  have hr : (∑ z ∈ E, r z) ≤ (A.card : ℝ) * B.card :=
    fiber_weight Prod.fst (fun _ h => (mem_product.mp (hs h)).1) hb'.le
  have hc : (∑ z ∈ E, c z) ≤ (B.card : ℝ) * A.card :=
    fiber_weight Prod.snd (fun _ h => (mem_product.mp (hs h)).2) ha'.le
  have hw : (∑ z ∈ E, ρ * (r z + c z)) ≤ ∑ _z ∈ E, (1 + ρ) := by
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add hr hc) hρ.le).trans
      (by linarith only [he])
  obtain ⟨z, hz, hwz⟩ := exists_le_of_sum_le (card_pos.mp (Nat.cast_pos.mp he')) hw
  let Q := (col z.2).image Prod.fst
  let R := (row z.1).image Prod.snd
  have hQ : Q ⊆ A := by
    intro x hx
    obtain ⟨s, h, rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (hs (mem_filter.mp h).1)).1
  have hR : R ⊆ B := by
    intro y hy
    obtain ⟨s, h, rfl⟩ := mem_image.mp hy
    exact (mem_product.mp (hs (mem_filter.mp h).1)).2
  have hQn : Q.card = (col z.2).card :=
    card_image_of_injOn (fun _ h _ h' e =>
      Prod.ext e ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm))
  have hRn : R.card = (row z.1).card :=
    card_image_of_injOn (fun _ h _ h' e =>
      Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm) e)
  have hcp : 0 < ((col z.2).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, rfl⟩⟩)
  have hrp : 0 < ((row z.1).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, rfl⟩⟩)
  have hrc : 1 ≤ c z := by
    apply (le_div_iff₀ hcp).mpr
    rw [one_mul, ← hQn]
    exact Nat.cast_le.mpr (card_le_card hQ)
  have hrr : 1 ≤ r z := by
    apply (le_div_iff₀ hrp).mpr
    rw [one_mul, ← hRn]
    exact Nat.cast_le.mpr (card_le_card hR)
  refine ⟨z, hz, Q, hQ, R, hR, ?_, ?_, ?_, ?_⟩
  · have h : ρ * c z ≤ 1 := by
      linarith only [hwz, mul_le_mul_of_nonneg_left hrr hρ.le]
    unfold c at h
    rw [← mul_div_assoc, div_le_iff₀ hcp, one_mul, ← hQn] at h
    exact h
  · have h : ρ * r z ≤ 1 := by
      linarith only [hwz, mul_le_mul_of_nonneg_left hrc hρ.le]
    unfold r at h
    rw [← mul_div_assoc, div_le_iff₀ hrp, one_mul, ← hRn] at h
    exact h
  · intro x hx
    obtain ⟨s, h, rfl⟩ := mem_image.mp hx
    rw [← (mem_filter.mp h).2]
    exact (mem_filter.mp h).1
  · intro y hy
    obtain ⟨s, h, rfl⟩ := mem_image.mp hy
    rw [← (mem_filter.mp h).2]
    exact (mem_filter.mp h).1

theorem density_bound {m n d ρ e : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hρ : 0 ≤ ρ)
    (h : 2 * ρ ≤ (1 + ρ) * d) (he : d * m * n ≤ e) :
    2 * ρ * m * n ≤ (1 + ρ) * e := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hm) hn).trans ?_
  rw [mul_assoc (1 + ρ), mul_assoc (1 + ρ)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem dense {m n d e : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hd : 0 ≤ d)
    (he : d * m * n ≤ e) :
    2 * (d / 2) * m * n ≤ (1 + d / 2) * e :=
  density_bound hm hn (by positivity) (by nlinarith [sq_nonneg d]) he

theorem near_full {m n ε e : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hε : 0 ≤ 1 - 2 * ε)
    (he : (1 - ε) * m * n ≤ e) :
    2 * (1 - 2 * ε) * m * n ≤ (1 + (1 - 2 * ε)) * e :=
  density_bound hm hn hε (by nlinarith [sq_nonneg ε]) he

open Project Passing

theorem holes_to_links {P U A B : Finset ℂ} {F : StableField} {ι : Type}
    [Fintype ι] [DecidableEq ι] {H K a Z b ε : ℝ}
    (q : Setup P U F ι H K a Z b) (ha : A ⊆ P) (hb : B ⊆ P)
    (hε : 0 ≤ 1 - 2 * ε) (he : hits (A ×ˢ B) q.holes ≤ ε * A.card * B.card) :
    2 * (1 - 2 * ε) * A.card * B.card ≤
      (1 + (1 - 2 * ε)) * hits (A ×ˢ B) q.links := by
  have h := q.hits_add (product_subset_product ha hb)
  rw [card_product, Nat.cast_mul] at h
  exact near_full (Nat.cast_nonneg _) (Nat.cast_nonneg _) hε (by linarith only [h, he])

end Cross

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors

namespace Cross

variable {P Q R U : Finset ℂ} {F : StableField} {I : Ideal (𝓞 F.K)}
    {L₀ : (F.K →+* ℂ) → ℝ} {a T : ℝ} {v w : ℂ}

/- We bound the actual coordinates separately from their denominators.
   Dividing by two keeps the original radii for all embeddings. -/
structure BoxPoint (F : StableField) (I : Ideal (𝓞 F.K)) (T : ℝ)
    (L₀ : (F.K →+* ℂ) → ℝ) (z : ℂ) : Prop where
  mem : z ∈ F.K
  bound : ∀ σ : F.K →+* ℂ, ‖σ ⟨z, mem⟩‖ ≤ L₀ σ
  clear : ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ exp T ∧
    m * (⟨z, mem⟩ : F.K) ∈ (I : FractionalIdeal (𝓞 F.K)⁰ F.K)

theorem integral_zero (h : IntegralHold F I a L₀ v) : IntegralHold F I a L₀ 0 := by
  obtain ⟨m, hm, hma, x, _, _, hx⟩ := h
  refine ⟨m, hm, hma, 0, I.zero_mem, ?_, ?_⟩
  · rw [map_zero, mul_zero]
  · intro σ
    rw [map_zero, norm_zero]
    exact (norm_nonneg _).trans (hx σ)

set_option maxHeartbeats 800000 in
theorem half_point (hv : IntegralHold F I a L₀ v) (hw : IntegralHold F I a L₀ w)
    (ht : 2 * a + 1 ≤ T) : BoxPoint F I T L₀ ((v - w) / 2) := by
  have hmem : (v - w) / 2 ∈ F.K := by
    simpa using F.K.div_mem (F.K.sub_mem hv.mem hw.mem) (natCast_mem F.K 2)
  have hcast : (⟨(v - w) / 2, hmem⟩ : F.K) =
      ((⟨v, hv.mem⟩ : F.K) - ⟨w, hw.mem⟩) / 2 := by
    apply Subtype.ext
    change (v - w) / 2 = F.K.subtype (((⟨v, hv.mem⟩ : F.K) - ⟨w, hw.mem⟩) / 2)
    rw [map_div₀, map_sub, map_ofNat]
    rfl
  refine ⟨hmem, ?_, ?_⟩
  · intro σ
    rw [hcast, map_div₀, map_sub, map_ofNat, norm_div,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h := norm_sub_le_of_le (hv.bound hv.mem σ) (hw.bound hw.mem σ)
    linarith only [h]
  obtain ⟨m, hm, hma, hmx⟩ := hv.clear hv.mem
  obtain ⟨n, hn, hna, hny⟩ := hw.clear hw.mem
  have hm' : 0 < m := hm
  have hn' : 0 < n := hn
  refine ⟨2 * m * n, show 0 < 2 * m * n by positivity, ?_, ?_⟩
  · have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    push_cast
    calc
      _ ≤ exp 1 * exp a * exp a :=
        mul_le_mul (mul_le_mul h2 hma (by positivity) (exp_pos _).le)
          hna (by positivity) (by positivity)
      _ ≤ exp T := by rw [← exp_add, ← exp_add, exp_le_exp] ; linarith only [ht]
  · let J : Submodule (𝓞 F.K) F.K := (I : FractionalIdeal (𝓞 F.K)⁰ F.K)
    change (m : F.K) * (⟨v, hv.mem⟩ : F.K) ∈ J at hmx
    change (n : F.K) * (⟨w, hw.mem⟩ : F.K) ∈ J at hny
    have h := J.sub_mem (nsmul_mem hmx n) (nsmul_mem hny m)
    rw [nsmul_eq_mul, nsmul_eq_mul] at h
    have he : ((2 * m * n : ℕ) : F.K) * (⟨(v - w) / 2, hmem⟩ : F.K) =
        (n : F.K) * (m * (⟨v, hv.mem⟩ : F.K)) -
          (m : F.K) * (n * (⟨w, hw.mem⟩ : F.K)) := by
      rw [hcast]
      push_cast
      ring
    rw [he]
    exact h

theorem point_box {u t : ℂ} (hn : I ≠ ⊥) (hp : ∀ σ, 0 < L₀ σ)
    (hr : ∀ σ τ, (∀ z, τ z = conj (σ z)) → L₀ σ = L₀ τ)
    (hd : log |(NumberField.discr F.K : ℝ)| ≤ T)
    (hv : ∏ σ, L₀ σ ≤ (P.card : ℝ) * exp T * Ideal.absNorm I)
    (hu : u ≠ 0) (h : ∀ z ∈ P, BoxPoint F I T L₀ (u * (z - t))) :
    Nonempty (BoxData P F T) := by
  have hx : ∀ z ∈ P, BoxPoint F I T L₀ (u * z + -(u * t)) := by
    intro z hz
    rw [← sub_eq_add_neg, ← mul_sub]
    exact h z hz
  refine ⟨⟨⟨u, -(u * t), hu, fun z hz => (hx z hz).mem⟩, I,
    FractionalIdeal.coeIdeal_ne_zero.mpr hn, L₀, hp, hr, hd, ?_,
    fun z hz => (hx z hz).bound, fun z hz => (hx z hz).clear⟩⟩
  rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
  exact hv

/- The two incident stars have opposite orientations in A × B. -/
theorem point_from_stars {u x y : ℂ}
    (hxy : IntegralHold F I a L₀ (u * (y - x)))
    (hQ : ∀ z ∈ Q, IntegralHold F I a L₀ (u * (y - z)))
    (hR : ∀ z ∈ R, IntegralHold F I a L₀ (u * (z - x)))
    (ht : 2 * a + 1 ≤ T) :
    ∀ z ∈ Q ∪ R, BoxPoint F I T L₀ (u / 2 * (z - x)) := by
  intro z hz
  rcases mem_union.mp hz with hz | hz
  · rw [show u / 2 * (z - x) = (u * (y - x) - u * (y - z)) / 2 by ring]
    exact half_point hxy (hQ _ hz) ht
  · rw [show u / 2 * (z - x) = (u * (z - x) - 0) / 2 by ring]
    exact half_point (hR _ hz) (integral_zero hxy) ht

end Cross

open Motion Progress Erdos89.Additive

variable {P Q R U A B : Finset ℂ} {F : StableField} {ι : Type}
    [Fintype ι] [DecidableEq ι] {H K X a b Z T ρ : ℝ} {k : ℕ}

namespace Project

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem ray_box_cross {o : ι} {x y : ℂ}
    (p : Chart P ι) (p₀ : Project.Model F p.β p.M a Z)
    (h : Ray F p.β p.M a Z o) (ho : o ∉ short p.M Z)
    (hs : Source P U F H b) (hp : Additive.Small P k)
    (hH : 0 ≤ H) (hb : 0 ≤ b) (ha : 0 ≤ a) (hZ : 0 ≤ Z)
    (ht : (Fintype.card ι : ℝ) * F.degree + 1 ≤ exp (reducedPrice (Fintype.card ι) a Z))
    (hd : frameCost F (F.degree * H) ≤ T) (hT : 2 * a + 1 ≤ T)
    (hq : exp (rayPrice F (Fintype.card ι) k H b a Z) * P.card ≤ (Q ∪ R).card * exp T)
    (hxy : p₀.Good (y - x)) (hQ : ∀ z ∈ Q, p₀.Good (y - z))
    (hR : ∀ z ∈ R, p₀.Good (z - x)) :
    Nonempty (BoxData (Q ∪ R) F T) := by
  obtain ⟨s₀⟩ := h.steps (p.proper.nonzero o)
  obtain ⟨δ₀, hf, hx, hn, hv⟩ := ray_volume p p₀ s₀ h ho hs hp hH hb ha hZ ht
  have hbase := p₀.good_hold s₀ hf ha hZ le_rfl hxy
  exact Cross.point_box hn (Steps.radius_pos hx _) (fun _ _ => Steps.radius_conj δ₀ _)
    (hs.discr.trans hd) (hv.trans (mul_le_mul_of_nonneg_right hq (by positivity)))
    (div_ne_zero (p₀.amp_ne s₀) (by norm_num : (2 : ℂ) ≠ 0))
    (Cross.point_from_stars hbase
      (fun z hz => p₀.good_hold s₀ hf ha hZ le_rfl (hQ z hz))
      (fun z hz => p₀.good_hold s₀ hf ha hZ le_rfl (hR z hz)) hT)

namespace Setup
open Passing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem cross_box (q : Setup P U F ι H K a Z b)
    (ha : A.Nonempty) (hb : B.Nonempty) (hab : Disjoint A B) (hP : P = A ∪ B)
    (hρ : 0 < ρ)
    (hl : 2 * ρ * A.card * B.card ≤ (1 + ρ) * hits (A ×ˢ B) q.links)
    (hs : Source P U F H X) (hx : 0 ≤ X)
    (ht : (Fintype.card ι : ℝ) * F.degree + 1 ≤ exp (reducedPrice (Fintype.card ι) a Z))
    (hd : frameCost F (F.degree * H) ≤ T) (hT : 2 * a + 1 ≤ T)
    (hq : exp (rayPrice F (Fintype.card ι) q.k H X a Z) ≤ ρ * exp T) :
    ∃ Q ⊆ A, ∃ R ⊆ B, ρ * A.card ≤ (Q.card : ℝ) ∧ ρ * B.card ≤ (R.card : ℝ) ∧
      Nonempty (BoxData (Q ∪ R) F T) := by
  obtain ⟨s, hs', Q, hQ, R, hR, hqn, hrn, hleft, hright⟩ :=
    Cross.double_star (E := (A ×ˢ B) ∩ q.links) ha hb inter_subset_left hρ hl
  have hedge := (mem_inter.mp hs').2
  have hline : q.line := (q.mem_links.mp hedge).2.1
  have good : ∀ z ∈ q.links, q.pivot.Good (z.2 - z.1) := by
    intro z hz
    obtain ⟨hm, hp⟩ := q.mem_links.mp hz
    exact q.paired_good (mem_product.mpr hm) hp
  have hQR : Disjoint Q R := hab.mono hQ hR
  have hn : ρ * P.card ≤ ((Q ∪ R).card : ℝ) := by
    rw [hP, card_union_of_disjoint hab, card_union_of_disjoint hQR, Nat.cast_add, Nat.cast_add,
      mul_add]
    exact add_le_add hqn hrn
  refine ⟨Q, hQ, R, hR, hqn, hrn, ?_⟩
  refine ray_box_cross (x := s.1) (y := s.2) q.chart q.pivot hline q.long hs q.small
    q.H_nonneg hx q.a_nonneg q.Z_nonneg ht hd hT ?_ (good s hedge)
    (fun z hz => good (z, s.2) (mem_inter.mp (hleft z hz)).2)
    (fun z hz => good (s.1, z) (mem_inter.mp (hright z hz)).2)
  exact (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans
    (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hn (exp_pos _).le)

end Setup
end Project

namespace Bounds
open Growth Project Passing

/- The fixed radii allow the same exponent as the original one-center box. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem cross_box_ready :
    ∀ᶠ x : ℝ in atTop, ∀ (P U : Finset ℂ) (F : StableField) (ι : Type)
      [Fintype ι] [DecidableEq ι] (q : Grouping P U F ι x),
      (F.degree : ℝ) ≤ exp (0.001 * x) →
      Source P U F (exp (2 * x)) (exp (4 * x)) →
      ∀ A B : Finset ℂ, A.Nonempty → B.Nonempty → Disjoint A B → P = A ∪ B →
      ∀ ρ : ℝ, exp (-exp (0.11 * x)) ≤ ρ →
      2 * ρ * A.card * B.card ≤ (1 + ρ) * hits (A ×ˢ B) q.links →
      ∃ Q ⊆ A, ∃ R ⊆ B, ρ * A.card ≤ (Q.card : ℝ) ∧ ρ * B.card ≤ (R.card : ℝ) ∧
        Nonempty (BoxData (Q ∪ R) F (exp (20 * x))) := by
  filter_upwards [small_prices, volume_bound, eventually_ge_atTop (1 : ℝ)] with x h1 h2 hx
  intro P U F ι _ _ q hd hs A B ha hb hab hP ρ hr hl
  obtain ⟨_, _, _, ht, hf⟩ := h1 F hd _ q.rank
  have hv := h2 F hd _ q.rank _ q.doubling
  refine q.cross_box ha hb hab hP ((exp_pos _).trans_le hr) hl hs (exp_pos _).le ?_ hf ?_ ?_
  · refine ht.trans ?_
    refine le_trans ?_ (add_one_le_exp _)
    unfold reducedPrice pivotPrice
    have : 0 ≤ (Fintype.card ι : ℝ) * (Fintype.card ι + (exp (5 * x) + exp (8 * x))) :=
      by positivity
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  · have h3 : 3 ≤ exp (15 * x) := by linarith [add_one_le_exp (15 * x)]
    have h4 : 1 ≤ exp (5 * x) := one_le_exp_iff.mpr (by linarith)
    rw [show (20 : ℝ) * x = 15 * x + 5 * x by ring, exp_add]
    linarith only [h4, mul_le_mul_of_nonneg_right h3 (exp_pos (5 * x)).le]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    linarith

end Bounds
end Erdos89.Rotation
end
