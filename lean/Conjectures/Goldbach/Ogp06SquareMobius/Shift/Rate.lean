import Conjectures.Goldbach.Ogp06SquareMobius.Shift.Signed

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Shift.Rate.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! The estimate at the progression scale, then at the original real endpoint. -/
noncomputable section
open Finset Filter
open DeltaTransfer (Cancellation)
open scoped Classical
namespace OGP.Shift

variable {W : ℕ → ℝ} {G : ℕ → ℂ} {ε η C : ℝ} {H X B k : ℕ}

def AtScale (W : ℕ → ℝ) (ε η : ℝ) (B H k : ℕ) (C : ℝ) : Prop :=
  ∀ X : ℕ, X ≤ H → ∀ s : Finset ℕ, s ⊆ Icc 1 X →
    ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → Tests η H k B s g →
      ‖∑ n ∈ s, (W n:ℂ)*g n‖ ≤ C * budget ε 1 H X

lemma both (he : 0 < ε) (hl : 2 ≤ Real.log H) (hx : X ≤ H) (hc : 0 < C)
    (hf : AtScale W ε η B H k C) {s : Finset ℕ} (hs : s ⊆ Icc 1 X)
    (hg : ∀ n, ‖G n‖ ≤ 1) (ht : Cancellation (s.filter (ASingle.Typical η H k))
      G (2*((H:ℝ)/(Real.log H)^B))) :
    ‖∑ n ∈ s, (W n:ℂ)*G n‖ ≤ 4*C*H*(Real.log H)^(-1/2+ε) := by
  have hl0 : 0 < Real.log H := by linarith
  have hb : budget ε 1 H X ≤ 2 * ((H:ℝ) * (Real.log H)^(-1/2+ε)) := by
    rw [budget,two_mul,pow_one]
    refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) (by positivity)) ?_
    rw [div_eq_mul_inv,← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by linarith)) (by positivity)
  rw [← sum_filter_add_sum_filter_not s (ASingle.Typical η H k)]
  refine (norm_add_le _ _).trans ?_
  have b := hf X hx _ ((filter_subset (ASingle.Typical η H k) s).trans hs) G hg (.inl ht)
  have c := hf X hx _ ((filter_subset (fun n => ¬ ASingle.Typical η H k n) s).trans hs) G hg
    (.inr fun n hn => (mem_filter.mp hn).2)
  linarith only [b,c,mul_le_mul_of_nonneg_left hb hc.le]

lemma at_scale (hu : Uniform W) (hg : Ogp.Bdd G) (hm : ∀ p : ℕ, p.Prime → G p = -1)
    (he : 0 < ε) (he' : ε < 1/2) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, ∀ h : ℤ,
      h ≠ 0 → 1+X+h.natAbs ≤ H → h.natAbs ∣ H → (h.natAbs:ℝ) ≤ Real.log H →
      ‖∑ n ∈ indices h X, (W n:ℂ)*shifted G h n‖ ≤ D*H*(Real.log H)^(-1/2+ε) := by
  obtain ⟨η,hη,hη',h⟩ := hu ε he he'
  obtain ⟨B,hB,hh⟩ := h 1
  obtain ⟨k,k',ht⟩ := signed_tests hg hm hη hη' hB
  obtain ⟨C,hC,h₁⟩ := hh k
  obtain ⟨D,hD,h₂⟩ := hh k'
  refine ⟨4*(C+D),by positivity,?_⟩
  filter_upwards [h₁,h₂,ht,log_lim.eventually_ge_atTop 2] with H h₁ h₂ ht hl
  intro X t hn hx hd hb
  obtain ⟨i,hi,hs⟩ := ht X t hn hx hd hb
  refine both he hl (by omega : X ≤ H) (by positivity) (k := i) ?_
    (filter_subset _ _) (fun n => hg.bd _) hs
  intro Y hy s hY g hgg htt
  rcases hi with rfl|rfl
  · exact (h₁ Y hy s hY g hgg htt).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hD.le) (budget_pos hl ε _ _))
  · exact (h₂ Y hy s hY g hgg htt).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC.le) (budget_pos hl ε _ _))

def scale (d : ℕ) (x : ℝ) := d * (⌊x⌋₊ + 2)

lemma scale_bounds {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 1 ≤ x) :
    1+⌊x⌋₊+d ≤ scale d x ∧ x ≤ scale d x ∧ (scale d x:ℝ) ≤ 3*d*x := by
  have h : 1+⌊x⌋₊+d ≤ scale d x := by
    unfold scale
    nlinarith [Nat.mul_le_mul_right ⌊x⌋₊ hd]
  refine ⟨h,?_,?_⟩
  · refine (Nat.lt_floor_add_one x).le.trans ?_
    exact_mod_cast (by omega : ⌊x⌋₊ + 1 ≤ scale d x)
  · unfold scale
    push_cast
    have h' : (⌊x⌋₊:ℝ) + 2 ≤ 3*x := by linarith [Nat.floor_le (by linarith : 0 ≤ x)]
    exact (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg d)).trans_eq (by ring)

lemma rate (hu : Uniform W) (hg : Ogp.Bdd G) (hm : ∀ p : ℕ, p.Prime → G p = -1)
    {t : ℤ} (hn : t ≠ 0) (he : 0 < ε) :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
      ‖∑ n ∈ indices t ⌊X⌋₊, (W n:ℂ)*shifted G t n‖ ≤ C*X*Real.log X ^ (-1/2+ε) := by
  let e := min ε (1/4)
  have he0 : 0 < e := lt_min he (by norm_num)
  have he1 : e < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨C,hC,h⟩ := at_scale hu hg hm he0 he1
  let d := t.natAbs
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn)
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have lim : Tendsto (scale d) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_nat_floor_atTop
    filter_upwards [eventually_ge_atTop 1] with x hx
    have := (scale_bounds hd hx).1
    omega
  have eventually : ∀ᶠ X : ℝ in atTop,
      ‖∑ n ∈ indices t ⌊X⌋₊, (W n:ℂ)*shifted G t n‖ ≤ C*(3*d)*X*Real.log X ^ (-1/2+ε) := by
    filter_upwards [lim.eventually h,(log_lim.comp lim).eventually_ge_atTop (d:ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop 1]
      with X h hlog hl hx
    obtain ⟨h1,h2,h3⟩ := scale_bounds hd hx
    refine (h ⌊X⌋₊ t hn h1 (dvd_mul_right d _) hlog).trans ?_
    have hxl : 0 < Real.log X := by linarith
    have hL := Real.log_le_log (by linarith : 0 < X) h2
    rw [mul_assoc C (3*(d:ℝ))]
    refine mul_le_mul (mul_le_mul_of_nonneg_left h3 hC.le) ?_
      (Real.rpow_nonneg (hxl.le.trans hL) _) (by positivity)
    exact (Real.rpow_le_rpow_of_nonpos hxl hL (by linarith : -1/2+e ≤ 0)).trans
      (Real.rpow_le_rpow_of_exponent_le hl (add_le_add_right (min_le_left _ _) _))
  obtain ⟨X₀,hX⟩ := eventually_atTop.1 eventually
  exact ⟨C*(3*d),X₀,by positivity,hX⟩

end OGP.Shift
