import Mathlib
import Conjectures.Erdos.DissociatedRankDescent.Tangent

/-! Reduction of dissociated-subset inequalities to a bounded rank. -/

namespace RankDescent
open Finset Submodule Module

/-- The normalized count of nonzero sign classes at each rank (used for rank ≥ 4). -/
noncomputable def balance (t m d : ℕ) : ℝ :=
  (2:ℝ)^t * m / (2^d * ((t:ℝ)-1) * ((t:ℝ)-2))

theorem balance_step {t a b p d e : ℕ} (ht : 4 ≤ t) (hp : 0 < p) (hd : p + e ≤ d)
    (h : (1 - 2 / (((t + 1 : ℕ) : ℝ) - 1)) * a < (2:ℝ) ^ (p-1) * b) :
    balance (t+1) a d < balance t b e := by
  have ht' : (4:ℝ) ≤ t := by exact_mod_cast ht
  have h1 : 0 < (t:ℝ) - 2 := by linarith
  have h2 : 0 < (t:ℝ) - 1 := by linarith
  have h3 : 0 < (t:ℝ) + 1 - 1 := by linarith
  push_cast at h
  rw [show (1 - 2 / ((t:ℝ) + 1 - 1)) =
     ((t:ℝ) - 2) / (t + 1 - 1) by field_simp; ring, div_mul_eq_mul_div, div_lt_iff₀ h3] at h
  have h4 : (2:ℝ) ^ (p-1) * 2 * 2^e ≤ (2:ℝ)^d := by
    rw [← pow_succ, Nat.sub_add_cancel hp, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hd
  unfold balance
  push_cast
  rw [show (t:ℝ) + 1 - 2 = t - 1 by ring, div_lt_div_iff₀ (by positivity) (by positivity),
    pow_succ]
  have hx := mul_lt_mul_of_pos_right h (show 0 < (2:ℝ)^t * 2 * 2^e * (t-1) by positivity)
  have hy := mul_le_mul_of_nonneg_right h4
    (show 0 ≤ (2:ℝ)^t * b * ((t:ℝ)+1-1) * (t-1) by positivity)
  linarith only [hx,hy]

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem balance_base {k : ℕ} (hk : 4 ≤ k) (he : finrank ℝ E = k)
    (A : Finset E) (hspan : span ℝ (A : Set E) = ⊤)
    (hv : ∀ i ∈ A, i ≠ 0) (hp : ∀ i ∈ A, ∀ j ∈ A, i ≠ -j) :
    ∃ (f : E →ₗ[ℝ] (Fin k → ℝ)) (B : Finset (Fin k → ℝ)),
      span ℝ (B : Set (Fin k → ℝ)) = ⊤ ∧
      (∀ b ∈ B, b ≠ 0) ∧ (∀ b ∈ B, ∀ c ∈ B, b ≠ -c) ∧
      (∀ b ∈ B, ∃ a ∈ A, f a = b) ∧ (∀ a ∈ A, f a ≠ 0 → f a ∈ B ∨ -f a ∈ B) ∧
      dim B ≤ dim A ∧ balance k A.card (dim A) ≤ balance k B.card (dim B) := by
  classical
  let e := (Module.finBasisOfFinrankEq ℝ E he).equivFun
  let f := e.toLinearMap
  let B := A.image f
  have hi : Function.Injective f := e.injective
  have hd : dim B ≤ dim A := by
    have h := dim_quotient A ∅ f.toAddMonoidHom (empty_subset _) (by simp)
    exact le_trans (Nat.le_add_left _ _) h
  refine ⟨f, B, ?_, ?_, ?_, fun b hb => mem_image.mp hb,
    fun a ha _ => Or.inl (mem_image_of_mem f ha), hd, ?_⟩
  · unfold B
    rw [coe_image, ← Submodule.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top]
    exact e.surjective
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact fun h => hv a ha (hi (h.trans (map_zero f).symm))
  · intro b hb c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨a',ha',rfl⟩ := mem_image.mp hc
    rw [← map_neg]
    exact fun h => hp a ha a' ha' (hi h)
  · have ht : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 0 < (k : ℝ) - 1 := by linarith
    have h2 : 0 < (k : ℝ) - 2 := by linarith
    rw [show B.card = A.card from card_image_of_injective _ hi]
    unfold balance
    gcongr
    norm_num


/-- A linear compression_four to any prescribed rank at least four. Every surviving
image is represented up to sign. Dissociative dimension drops by at least
the rank drop and normalized density strictly increases in every nontrivial cut. -/
theorem compression_four (k t : ℕ) (hk : 4 ≤ k) (hkt : k ≤ t)
    (ht : finrank ℝ E = t) (A : Finset E) (hspan : span ℝ (A : Set E) = ⊤)
    (hv : ∀ i ∈ A, i ≠ 0) (hp : ∀ i ∈ A, ∀ j ∈ A, i ≠ -j) :
    ∃ (f : E →ₗ[ℝ] (Fin k → ℝ)) (B : Finset (Fin k → ℝ)),
      span ℝ (B : Set (Fin k → ℝ)) = ⊤ ∧
      (∀ b ∈ B, b ≠ 0) ∧ (∀ b ∈ B, ∀ c ∈ B, b ≠ -c) ∧
      (∀ b ∈ B, ∃ a ∈ A, f a = b) ∧ (∀ a ∈ A, f a ≠ 0 → f a ∈ B ∨ -f a ∈ B) ∧
      dim B + t ≤ dim A + k ∧ balance t A.card (dim A) ≤ balance k B.card (dim B) ∧
      (k < t → balance t A.card (dim A) < balance k B.card (dim B)) := by
  classical
  induction t using Nat.strong_induction_on generalizing E with
  | ind t ih =>
    rcases hkt.eq_or_lt with h|h
    · subst k
      obtain ⟨f, B, hB, hb, hn, hy, hx, hd, hρ⟩ := balance_base hk ht A hspan hv hp
      exact ⟨f, B, hB, hb, hn, hy, hx, Nat.add_le_add_right hd t, hρ, fun hn => (lt_irrefl _ hn).elim⟩
    obtain ⟨i, _, C, hC, hc, hc', hl, hs, hr, hj, hd, hq⟩ :=
      sharp_step A hspan hv hp (by omega)
    rw [ht] at hr hq
    let r := finrank ℝ (E ⧸ ℝ ∙ i)
    have he : r + 1 = t := hr
    obtain ⟨g, B, hB, hb, hn, hpre, hpost, hdim, hρ, _⟩ :=
      ih r (by omega) (by omega) rfl C hC hc hc'
    have hf : balance t A.card (dim A) < balance k B.card (dim B) := by
      rw [← he] at hq ⊢
      exact (balance_step (t := r) (by omega) hj hd hq).trans_le hρ
    refine ⟨g.comp (ℝ ∙ i).mkQ, B, hB, hb, hn, ?_, ?_, by omega, hf.le, fun _ => hf⟩
    · intro b hb'
      obtain ⟨c,hc'',hcB⟩ := hpre b hb'
      obtain ⟨a,ha,hac⟩ := hl c hc''
      exact ⟨a,ha, (congrArg g hac).trans hcB⟩
    · intro a ha hz
      rw [LinearMap.comp_apply] at hz ⊢
      have haz : (ℝ ∙ i).mkQ a ≠ 0 := by
        intro h0
        exact hz (by rw [h0, map_zero])
      rcases hs a ha haz with hm|hm
      · exact hpost _ hm hz
      · have hnz : g (-(ℝ ∙ i).mkQ a) ≠ 0 := by rw [map_neg]; exact neg_ne_zero.mpr hz
        simpa only [map_neg, neg_neg, or_comm] using (hpost _ hm hnz).symm


/-- Clearing the denominators gives a comparison entirely in natural numbers. -/
theorem balance_arithmetic {k t m n d e : ℕ} (hk : 4 ≤ k) (ht : k ≤ t)
    (h : balance t m d ≤ balance k n e) :
    2^(t+e) * m * (k-1) * (k-2) ≤ 2^(k+d) * n * (t-1) * (t-2) := by
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have ht' : (k:ℝ) ≤ t := by exact_mod_cast ht
  have h1 : 0 < (t:ℝ)-1 := by linarith
  have h2 : 0 < (t:ℝ)-2 := by linarith
  have h3 : 0 < (k:ℝ)-1 := by linarith
  have h4 : 0 < (k:ℝ)-2 := by linarith
  unfold balance at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  have he : (2:ℝ)^(t+e) * m * ↑(k-1) * ↑(k-2) ≤ (2:ℝ)^(k+d) * n * ↑(t-1) * ↑(t-2) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k),
      Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub (by omega : 2 ≤ t), pow_add, pow_add]
    push_cast
    linarith only [h]
  exact_mod_cast he

/-- Clearing the denominators gives a comparison entirely in natural numbers. -/
theorem balance_strict {k t m n d e : ℕ} (hk : 4 ≤ k) (ht : k ≤ t)
    (h : balance t m d < balance k n e) :
    2^(t+e) * m * (k-1) * (k-2) < 2^(k+d) * n * (t-1) * (t-2) := by
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have ht' : (k:ℝ) ≤ t := by exact_mod_cast ht
  have h1 : 0 < (t:ℝ)-1 := by linarith
  have h2 : 0 < (t:ℝ)-2 := by linarith
  have h3 : 0 < (k:ℝ)-1 := by linarith
  have h4 : 0 < (k:ℝ)-2 := by linarith
  unfold balance at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
  have he : (2:ℝ)^(t+e) * m * ↑(k-1) * ↑(k-2) < (2:ℝ)^(k+d) * n * ↑(t-1) * ↑(t-2) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k),
      Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub (by omega : 2 ≤ t), pow_add, pow_add]
    push_cast
    linarith only [h]
  exact_mod_cast he

end RankDescent
