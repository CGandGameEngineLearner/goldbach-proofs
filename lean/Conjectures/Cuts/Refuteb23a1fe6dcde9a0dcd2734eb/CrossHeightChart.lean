import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.CrossHeightModel

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Based on Conjectures.Erdos.P89.FirstDoubling and ScaleTuple.
A label can now be recovered from either of two centers. Normalization at
the first center leaves the same number of parameters and denominators.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q : Finset ℂ} {H : ℝ} {x y : ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Chart
variable (a : Chart P ι)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem rebuild_by_label (h : Q ⊆ P) (origin : ℂ → ℂ)
    (hx : ∀ p ∈ Q, origin (a.label p) ∈ P) (hn : 0 < P.card)
    (ha : (a.A.card:ℝ)^2 ≤ H) (hh : 2 ≤ H)
    (hr : ∀ p ∈ Q, a.Recovers H (a.label p-a.label (origin (a.label p)))) :
    ∃ b : ℂ → Option ι × Option ι → ℤ, ∀ p ∈ Q, ∃ d : ℂ,
      d ≠ 0 ∧ Sized (b (a.label p)) (2 * size P^2) ∧
      form a.quad (b (a.label p)) = d ∧ Short a.cube (6 * size P^3) (d*(p-origin (a.label p))) := by
  have h₁ (y : ℂ) (hy : a.Recovers H (y-a.label (origin y))) :
      ∃ b d, d ≠ 0 ∧ Sized b (2 * size P^2) ∧ form a.quad b = d ∧
        Short a.cube (4 * size P^3) (d*(y-a.label (origin y))) := by
    obtain ⟨d,hd,⟨b,hb,he⟩,hs⟩ := a.solve ha hh hn hy
    exact ⟨b,d,hd,hb,he,hs⟩
  choose! b d hd hb he hs using h₁
  refine ⟨b,fun p hp => ⟨_,hd _ (hr p hp),hb _ (hr p hp),he _ (hr p hp),?_⟩⟩
  have ht : Short (pad a.β) (size P) (p-origin (a.label p)-(a.label p-a.label (origin (a.label p)))) := by
    by_cases he : origin (a.label p) = p
    · rw [he]
      simp only [sub_self]
      exact zero_short _ (by unfold size; positivity)
    · exact a.control (s := (origin (a.label p),p)) (mem_offDiag.mpr ⟨hx p hp,h hp,he⟩)
  have hd' : Short a.quad (2 * size P^2) (d (a.label p)) :=
    ⟨_,hb _ (hr p hp),he _ (hr p hp)⟩
  have ht' := (hs _ (hr p hp)).add (hd'.mul ht)
  rw [← mul_add,add_sub_cancel] at ht'
  exact ht'.mono (by ring_nf; exact le_rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem linear_model_two (h : Q ⊆ P) (hx : x ∈ P) (hy : y ∈ P)
    (ha : (a.A.card : ℝ) ^ 2 ≤ H) (hh : 2 ≤ H)
    (hr : ∀ p ∈ Q, a.Recovers H (a.label p - a.label x) ∨
      a.Recovers H (a.label p - a.label y)) (u : ℂ) :
    ∃ m : Model Q (Params ι) (6 * size P ^ 3),
      (Q.image m.den).card ≤ a.A.card ∧ ∃ z, m.Valid (fun p => u * p + -u * x) z := by
  let fromX (l : ℂ) := a.Recovers H (l - a.label x)
  let origin (l : ℂ) := if fromX l then x else y
  have ho (p : ℂ) (_ : p ∈ Q) : origin (a.label p) ∈ P := by
    unfold origin
    split
    · exact hx
    · exact hy
  have hre (p : ℂ) (hp : p ∈ Q) :
      a.Recovers H (a.label p - a.label (origin (a.label p))) := by
    unfold origin
    by_cases h : fromX (a.label p)
    · rw [if_pos h]
      exact h
    · rw [if_neg h]
      exact (hr p hp).resolve_left h
  have hn : 0 < P.card := card_pos.mpr ⟨x, hx⟩
  obtain ⟨b, he⟩ := a.rebuild_by_label h origin ho hn ha hh hre
  simp only [Short] at he
  choose! d hd hb hf w hw hg using he
  let extra (p : ℂ) : Double ι → ℤ := if fromX (a.label p) then 0 else b (a.label p)
  let n := fun p => joined (w p) (joined (extra p) (0 : Double ι → ℤ))
  let t := fun l => joined (0 : Double ι × Option ι → ℤ)
    (joined (0 : Double ι → ℤ) (b l))
  have hn' : (1 : ℝ) ≤ P.card := by exact_mod_cast hn
  have h₀ : 1 ≤ size P := by unfold size; linarith [one_le_pow₀ hn' (n := 8)]
  have hs : 2 * size P ^ 2 ≤ 6 * size P ^ 3 := by
    have : size P ^ 2 ≤ size P ^ 3 := pow_le_pow_right₀ h₀ (by norm_num)
    linarith [sq_nonneg (size P)]
  have hz : 0 ≤ 6 * size P ^ 3 := by unfold size; positivity
  have ht (p) (hp : p ∈ Q) : Sized (b (a.label p)) (6 * size P ^ 3) :=
    fun i => (hb p hp i).trans hs
  have hk (p) (hp : p ∈ Q) : Sized (extra p) (6 * size P ^ 3) := by
    unfold extra
    split
    · exact sized_zero hz
    · exact ht p hp
  have hu (p) (hp : p ∈ Q) : u * (y - x) * form a.quad (extra p) =
      u * (origin (a.label p) - x) * d p := by
    by_cases hh : fromX (a.label p)
    · simp [origin, extra, hh, form_zero]
    · simp [origin, extra, hh, hf p hp]
  let m : Model Q (Params ι) (6 * size P ^ 3) :=
    ⟨n, fun p => t (a.label p), fun p hp => (hw p hp).join ((hk p hp).join (sized_zero hz)),
      fun p hp => (sized_zero hz).join ((sized_zero hz).join (ht p hp))⟩
  refine ⟨m, le_trans (card_le_card ?_) (card_image_le (s := a.A) (f := t)),
    Sum.elim (fun i => u * a.cube i) (Sum.elim (fun i => u * (y - x) * a.quad i) a.quad), ?_⟩
  · exact image_subset_iff.mpr fun p hp => mem_image.mpr ⟨_, a.mem _ (h hp), rfl⟩
  · intro p hp
    simp only [m, n, t, form_join, form_scale, hg p hp, hf p hp, hu p hp, form_zero, zero_add, add_zero]
    exact ⟨hd p hp, by ring⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem low_two (h : Q ⊆ P) (hx : x ∈ Q) (hy : y ∈ P)
    (ha : (a.A.card : ℝ) ^ 2 ≤ H) (hh : 2 ≤ H)
    (hr : ∀ p ∈ Q, a.Recovers H (a.label p - a.label x) ∨
      a.Recovers H (a.label p - a.label y)) (hn : 2 ≤ Q.card) (hctrl : Model.Controlled Q)
    (hmodel : ∃ F : StableField, (F.degree : ℝ) ≤ 100 * W Q.card ^ 2 ∧
      Minimal Q F ∧ Over Q F.K) :
    Low Q (chartHeight (Fintype.card (Params ι)) Q.card P.card a.A.card) := by
  obtain ⟨F, hf, hm, ho⟩ := hmodel
  obtain ⟨t, ht, htx⟩ := exists_mem_ne hn x
  have hu : (t - x)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr htx)
  have hz : normalize x t x = 0 := by rw [normalize_eq, sub_self, zero_div]
  have hi : normalize x t t = 1 := by rw [normalize_eq, div_self (sub_ne_zero.mpr htx)]
  obtain ⟨m, hk, hv⟩ := a.linear_model_two h (h hx) hy ha hh hr (t - x)⁻¹
  obtain ⟨v, I, hv, hw⟩ := Model.cross_anchored hctrl (affine_inj hu _).injOn
    (affine_preserves _ _) hx ht hz hi hv
  obtain ⟨z, hz, hclear⟩ := hv.clear hw (by unfold Chart.size; positivity)
    (fun _ hy => normalize_mem ho hx ht hy) hk
  refine ⟨F, z * (t - x)⁻¹, z * (-(t - x)⁻¹ * x), mul_ne_zero hz hu, hf, hm, fun p hp => ?_⟩
  rw [mul_assoc, ← mul_add]
  exact hclear p hp

end Chart
end Erdos89.Progress
end
