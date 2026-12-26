import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part008
import Conjectures.Erdos.P99.Part012

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.SecOne.Shift
namespace E99Hoop.SecOne
open MeasureTheory Set Filter Topology
noncomputable section
theorem isClosed_of_periodic {Z : Set ℝ} (hZ : (Z ∩ Icc 0 (2 * Real.pi)).Finite)
    (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) : IsClosed Z := by
  have h2 : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hfin : ((fun x : ℝ => (x : AddCircle (2 * Real.pi))) '' (Z ∩ Icc 0 (2 * Real.pi))).Finite := hZ.image _
  have hcont : Continuous (fun x : ℝ => (x : AddCircle (2 * Real.pi))) := AddCircle.continuous_mk' _
  have he : Z = (fun x : ℝ => (x : AddCircle (2 * Real.pi))) ⁻¹'
      ((fun x : ℝ => (x : AddCircle (2 * Real.pi))) '' (Z ∩ Icc 0 (2 * Real.pi))) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico h2 x 0
      rw [zsmul_eq_mul, zero_add] at hk
      refine ⟨x + k * (2 * Real.pi), ⟨(mem_add_int_mul hZper k x).1 hx, hk.1, hk.2.le⟩, ?_⟩
      show ((x + k * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = x
      rw [AddCircle.coe_add, ← zsmul_eq_mul, (AddCircle.coe_eq_zero_iff _).2 ⟨k, rfl⟩, add_zero]
    · rintro ⟨y, ⟨hy, -⟩, hxy⟩
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).1
        (show ((x - y : ℝ) : AddCircle (2 * Real.pi)) = 0 by
          rw [AddCircle.coe_sub]
          exact sub_eq_zero.2 hxy.symm)
      rw [zsmul_eq_mul] at hk
      have : x = y + k * (2 * Real.pi) := by linarith
      rw [this]
      exact (mem_add_int_mul hZper k y).1 hy
  rw [he]
  exact hfin.isClosed.preimage hcont
theorem S_subset_of_gap {N : ℕ} {a b : Fin N → ℝ} {Z : Set ℝ} {S : ℝ → Finset (Fin N)}
    (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z)
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    {θ θ' : ℝ} (hgap : ∀ x ∈ uIcc θ θ', x ∉ Z) : S θ ⊆ S θ' := by
  intro j hj
  obtain ⟨k, h1, h2⟩ := (hS θ (hgap _ left_mem_uIcc) j).1 hj
  refine (hS θ' (hgap _ right_mem_uIcc) j).2 ⟨k, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    refine hgap (a j - k * (2 * Real.pi)) (mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)) ?_
    rw [mem_add_int_mul hZper k, sub_add_cancel]
    exact (hends j).1
  · by_contra hc
    push Not at hc
    refine hgap (b j - k * (2 * Real.pi)) (mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)) ?_
    rw [mem_add_int_mul hZper k, sub_add_cancel]
    exact (hends j).2
theorem S_eq_of_gap {N : ℕ} {a b : Fin N → ℝ} {Z : Set ℝ} {S : ℝ → Finset (Fin N)}
    (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z)
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    {θ θ' : ℝ} (hgap : ∀ x ∈ uIcc θ θ', x ∉ Z) : S θ = S θ' :=
  Finset.Subset.antisymm (S_subset_of_gap hZper hends hS hgap)
    (S_subset_of_gap hZper hends hS (by rwa [uIcc_comm]))
theorem S_add_int_mul {N : ℕ} {a b : Fin N → ℝ} {Z : Set ℝ} {S : ℝ → Finset (Fin N)}
    (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z)
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    {θ : ℝ} (hθ : θ ∉ Z) (n : ℤ) : S (θ + n * (2 * Real.pi)) = S θ := by
  have hθ' : θ + n * (2 * Real.pi) ∉ Z := fun hc => hθ ((mem_add_int_mul hZper n θ).2 hc)
  ext j
  rw [hS _ hθ', hS _ hθ]
  constructor
  · rintro ⟨k, h1, h2⟩
    refine ⟨n + k, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨k, h1, h2⟩
    refine ⟨k - n, ?_, ?_⟩ <;> push_cast <;> linarith
theorem continuousOn_card {N : ℕ} {a b : Fin N → ℝ} {Z : Set ℝ} {S : ℝ → Finset (Fin N)}
    (hZ : (Z ∩ Icc 0 (2 * Real.pi)).Finite) (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z)
    (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z)
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j) :
    ContinuousOn (fun θ => ((S θ).card : ℝ)) Zᶜ := by
  have hop : IsOpen Zᶜ := (isClosed_of_periodic hZ hZper).isOpen_compl
  intro θ hθ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hop θ hθ
  have hev : (fun x => ((S x).card : ℝ)) =ᶠ[𝓝 θ] fun _ => ((S θ).card : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds θ hε] with x hx
    have : S x = S θ := by
      refine S_eq_of_gap hZper hends hS fun y hy => hball ?_
      exact (convex_ball θ ε).ordConnected.uIcc_subset hx (Metric.mem_ball_self hε) hy
    simp only [this]
  exact (continuousAt_const.congr hev.symm).continuousWithinAt
def shiftB (θ₀ w z θ : ℝ) : ℝ :=
  z * (max 0 (min 1 ((Real.cos (θ - θ₀) - Real.cos w) / (Real.cos (w / 2) - Real.cos w))) -
    max 0 (min 1 ((-Real.cos (θ - θ₀) - Real.cos w) / (Real.cos (w / 2) - Real.cos w))))
theorem continuous_shiftB (θ₀ w z : ℝ) : Continuous (shiftB θ₀ w z) := by
  unfold shiftB
  fun_prop
theorem shiftB_add_pi (θ₀ w z θ : ℝ) : shiftB θ₀ w z (θ + Real.pi) = -shiftB θ₀ w z θ := by
  unfold shiftB
  rw [show θ + Real.pi - θ₀ = θ - θ₀ + Real.pi by ring, Real.cos_add_pi, neg_neg]
  ring
theorem abs_shiftB_le {z : ℝ} (hz : 0 ≤ z) (θ₀ w θ : ℝ) : |shiftB θ₀ w z θ| ≤ z := by
  unfold shiftB
  have key : ∀ x : ℝ, 0 ≤ max 0 (min 1 x) ∧ max 0 (min 1 x) ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  rw [abs_mul, abs_of_nonneg hz]
  refine mul_le_of_le_one_right hz (abs_le.2 ⟨?_, ?_⟩) <;>
    linarith [(key ((Real.cos (θ - θ₀) - Real.cos w) / (Real.cos (w / 2) - Real.cos w))).1,
      (key ((Real.cos (θ - θ₀) - Real.cos w) / (Real.cos (w / 2) - Real.cos w))).2,
      (key ((-Real.cos (θ - θ₀) - Real.cos w) / (Real.cos (w / 2) - Real.cos w))).1,
      (key ((-Real.cos (θ - θ₀) - Real.cos w) / (Real.cos (w / 2) - Real.cos w))).2]
theorem shiftB_gap {w : ℝ} (hw : 0 < w) (hw1 : w < Real.pi / 4) : 0 < Real.cos (w / 2) - Real.cos w :=
  sub_pos.2 (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith))
theorem shiftB_cos_pos {w : ℝ} (hw : 0 < w) (hw1 : w < Real.pi / 4) : 0 < Real.cos w :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
theorem max_min_of_nonpos {x : ℝ} (hx : x ≤ 0) : max 0 (min 1 x) = 0 :=
  max_eq_left ((min_le_right _ _).trans hx)
theorem cos_le_of_abs_le {x y : ℝ} (hxy : |x| ≤ y) (hy : y ≤ Real.pi) : Real.cos y ≤ Real.cos x := by
  rw [← Real.cos_abs x]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hy hxy
theorem shiftB_eq {θ₀ w z θ : ℝ} (hw : 0 < w) (hw1 : w < Real.pi / 4) (hθ : |θ - θ₀| ≤ w / 2) : shiftB θ₀ w z θ = z := by
  have hg := shiftB_gap hw hw1
  have hc := shiftB_cos_pos hw hw1
  have h1 : Real.cos (w / 2) ≤ Real.cos (θ - θ₀) := cos_le_of_abs_le hθ (by linarith [Real.pi_pos])
  unfold shiftB
  rw [max_min_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith : -Real.cos (θ - θ₀) - Real.cos w ≤ 0) hg.le),
    min_eq_left ((one_le_div hg).2 (by linarith)), max_eq_right zero_le_one]
  ring
theorem shiftB_nonneg {θ₀ w z θ : ℝ} (hz : 0 ≤ z) (hw : 0 < w) (hw1 : w < Real.pi / 4) (hθ : |θ - θ₀| ≤ w) :
    0 ≤ shiftB θ₀ w z θ := by
  have hg := shiftB_gap hw hw1
  have hc := shiftB_cos_pos hw hw1
  have h1 : Real.cos w ≤ Real.cos (θ - θ₀) := cos_le_of_abs_le hθ (by linarith [Real.pi_pos])
  unfold shiftB
  rw [max_min_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith : -Real.cos (θ - θ₀) - Real.cos w ≤ 0) hg.le), sub_zero]
  exact mul_nonneg hz (le_max_left _ _)
theorem exists_int_of_cos_lt {x w : ℝ} (hw : 0 < w) (hx : Real.cos w < Real.cos x) :
    ∃ k : ℤ, |x + k * (2 * Real.pi)| ≤ w := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x (-Real.pi)
  rw [zsmul_eq_mul] at hk
  refine ⟨k, ?_⟩
  by_contra hc
  push Not at hc
  have h1 : |x + k * (2 * Real.pi)| ≤ Real.pi := abs_le.2 ⟨hk.1, by linarith [hk.2]⟩
  have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi hw.le h1 hc
  rw [Real.cos_abs, Real.cos_add_int_mul_two_pi] at h2
  linarith
theorem shiftB_eq_zero {θ₀ w z θ : ℝ} (hw : 0 < w) (hw1 : w < Real.pi / 4)
    (h1 : ∀ k : ℤ, w < |θ + k * (2 * Real.pi) - θ₀|) (h2 : ∀ k : ℤ, w < |θ + Real.pi + k * (2 * Real.pi) - θ₀|) :
    shiftB θ₀ w z θ = 0 := by
  have hg := shiftB_gap hw hw1
  have e1 : Real.cos (θ - θ₀) ≤ Real.cos w := by
    by_contra hc
    push Not at hc
    obtain ⟨k, hk⟩ := exists_int_of_cos_lt hw hc
    have := h1 k
    rw [show θ + k * (2 * Real.pi) - θ₀ = θ - θ₀ + k * (2 * Real.pi) by ring] at this
    linarith
  have e2 : -Real.cos (θ - θ₀) ≤ Real.cos w := by
    by_contra hc
    push Not at hc
    rw [← Real.cos_add_pi] at hc
    obtain ⟨k, hk⟩ := exists_int_of_cos_lt hw hc
    have := h2 k
    rw [show θ + Real.pi + k * (2 * Real.pi) - θ₀ = θ - θ₀ + Real.pi + k * (2 * Real.pi) by ring] at this
    linarith
  unfold shiftB
  rw [max_min_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le),
    max_min_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le)]
  ring
structure Shift {N : ℕ} (H : ℝ → ℝ) (Z : Set ℝ) (S : ℝ → Finset (Fin N)) (θ₀ w z τ : ℝ) (b : ℝ → ℝ) : Prop where
  w_pos : 0 < w
  w_lt : w < Real.pi / 4
  z_pos : 0 < z
  z_lt : z < 1 / 10
  τ_pos : 0 < τ
  τ_lt : τ < 1 / 10
  J_disj : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w), θ ∉ Z ∧ θ + Real.pi ∉ Z
  J_const : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w), S θ = S θ₀ ∧ S (θ + Real.pi) = S (θ₀ + Real.pi)
  room : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w), 1 - Real.sqrt 3 / 2 + 3 * τ ≤ H θ - Real.sqrt 3 / 2 * (S θ).card + z
  room_opp : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w),
    3 * τ ≤ H (θ + Real.pi) - Real.sqrt 3 / 2 * (S (θ + Real.pi)).card - z
  b_cont : Continuous b
  b_per : Function.Periodic b (2 * Real.pi)
  b_odd : ∀ θ, b (θ + Real.pi) = -b θ
  b_eq : ∀ θ ∈ Icc (θ₀ - w / 2) (θ₀ + w / 2), b θ = z
  b_nonneg : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w), 0 ≤ b θ
  b_abs : ∀ θ, |b θ| ≤ z
  b_zero : ∀ θ, (∀ k : ℤ, θ + k * (2 * Real.pi) ∉ Icc (θ₀ - w) (θ₀ + w)) →
    (∀ k : ℤ, θ + k * (2 * Real.pi) ∉ Icc (θ₀ + Real.pi - w) (θ₀ + Real.pi + w)) → b θ = 0
theorem exists_shift (N : ℕ) (m : ℤ) (α a b : Fin N → ℝ) (H : ℝ → ℝ) (Z : Set ℝ) (S : ℝ → Finset (Fin N))
    (hZ : (Z ∩ Set.Icc 0 (2 * Real.pi)).Finite) (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z)
    (hab : ∀ j, a j < b j) (hlo : ∀ j, α j - Real.pi / 6 ≤ a j) (hhi : ∀ j, b j ≤ α j + Real.pi / 6)
    (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z) (hHc : Continuous H) (hHper : Function.Periodic H (2 * Real.pi))
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    (hne : ∀ θ ∉ Z, (S θ).Nonempty) (hH : ∀ θ ∉ Z, H θ = ∑ j ∈ S θ, Real.cos (θ - α j))
    (hN : (N : ℤ) ≤ 2 * m + 7) (hm : (m : ℝ) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ) :
    ∃ (θ₀ w z τ : ℝ) (f : ℝ → ℝ), Shift H Z S θ₀ w z τ f := by
  obtain ⟨θ₀, h0, h1, hgap, hmore⟩ : ∃ θ, θ ∉ Z ∧ θ + Real.pi ∉ Z ∧
      1 - Real.sqrt 3 / 2 < (H θ - Real.sqrt 3 / 2 * (S θ).card) +
        (H (θ + Real.pi) - Real.sqrt 3 / 2 * (S (θ + Real.pi)).card) ∧
      H (θ + Real.pi) - Real.sqrt 3 / 2 * (S (θ + Real.pi)).card ≤ H θ - Real.sqrt 3 / 2 * (S θ).card := by
    obtain ⟨θ, h0, h1, hgap⟩ := exists_opposite_room N m α a b H Z S hZ hZper hab hlo hhi hends hHc hHper hS hne hH hN hm
    rcases le_total (H (θ + Real.pi) - Real.sqrt 3 / 2 * (S (θ + Real.pi)).card) (H θ - Real.sqrt 3 / 2 * (S θ).card) with h | h
    · exact ⟨θ, h0, h1, hgap, h⟩
    · have e : θ + Real.pi + Real.pi = θ + 2 * Real.pi := by ring
      have e1 : S (θ + 2 * Real.pi) = S θ := by simpa using S_add_int_mul hZper hS h0 1
      refine ⟨θ + Real.pi, h1, ?_, ?_, ?_⟩ <;> rw [e]
      · exact fun hc => h0 ((hZper θ).2 hc)
      · rw [e1, hHper θ]
        linarith
      · rw [e1, hHper θ]
        exact h
  have hs0 := room_pos hZper hlo hhi hends hS hne hH h0
  have hs1 := room_pos hZper hlo hhi hends hS hne hH h1
  have hh := h_gt
  have hp := Real.pi_pos
  obtain ⟨z, hz1, hz2⟩ : ∃ z, max 0 (1 - Real.sqrt 3 / 2 - (H θ₀ - Real.sqrt 3 / 2 * (S θ₀).card)) < z ∧
      z < min (1 / 10) (H (θ₀ + Real.pi) - Real.sqrt 3 / 2 * (S (θ₀ + Real.pi)).card) :=
    exists_between (max_lt (lt_min (by norm_num) hs1) (lt_min (by linarith) (by linarith)))
  obtain ⟨hz0, hz3⟩ := max_lt_iff.1 hz1
  obtain ⟨hz4, hz5⟩ := lt_min_iff.1 hz2
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ, 0 < τ ∧ τ < min (1 / 10)
      (min ((H θ₀ - Real.sqrt 3 / 2 * (S θ₀).card + z - (1 - Real.sqrt 3 / 2)) / 6)
        ((H (θ₀ + Real.pi) - Real.sqrt 3 / 2 * (S (θ₀ + Real.pi)).card - z) / 6)) :=
    exists_between (lt_min (by norm_num) (lt_min (by linarith) (by linarith)))
  obtain ⟨hτ1, hτ'⟩ := lt_min_iff.1 hτ
  obtain ⟨hτ2, hτ3⟩ := lt_min_iff.1 hτ'
  have hop : IsOpen Zᶜ := (isClosed_of_periodic hZ hZper).isOpen_compl
  have hadd : Continuous fun θ : ℝ => θ + Real.pi := by fun_prop
  have e1 : ∀ᶠ θ in 𝓝 θ₀, θ ∈ Zᶜ := hop.mem_nhds h0
  have e2 : ∀ᶠ θ in 𝓝 θ₀, θ + Real.pi ∈ Zᶜ := hadd.continuousAt.eventually (hop.mem_nhds h1)
  have e3 : ∀ᶠ θ in 𝓝 θ₀, H θ₀ - 3 * τ < H θ := hHc.continuousAt.eventually (lt_mem_nhds (by linarith))
  have e4 : ∀ᶠ θ in 𝓝 θ₀, H (θ₀ + Real.pi) - 3 * τ < H (θ + Real.pi) :=
    (hHc.comp hadd).continuousAt.eventually (lt_mem_nhds (by simp only [Function.comp]; linarith))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e3.and e4)))
  have hw0 : 0 < min (ε / 2) (Real.pi / 8) := lt_min (by linarith) (by linarith)
  have hw1 : min (ε / 2) (Real.pi / 8) < Real.pi / 4 := (min_le_right _ _).trans_lt (by linarith)
  have hwε : min (ε / 2) (Real.pi / 8) < ε := (min_le_left _ _).trans_lt (by linarith)
  set w := min (ε / 2) (Real.pi / 8) with hw
  have hJ : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w), θ ∈ Zᶜ ∧ θ + Real.pi ∈ Zᶜ ∧ H θ₀ - 3 * τ < H θ ∧
      H (θ₀ + Real.pi) - 3 * τ < H (θ + Real.pi) := fun θ hθ => by
    refine hb ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2]
  have hmem : θ₀ ∈ Icc (θ₀ - w) (θ₀ + w) := ⟨by linarith, by linarith⟩
  have habs : ∀ {θ v : ℝ}, θ ∈ Icc (θ₀ - v) (θ₀ + v) → |θ - θ₀| ≤ v := fun hθ =>
    abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hc : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w), S θ = S θ₀ ∧ S (θ + Real.pi) = S (θ₀ + Real.pi) := by
    intro θ hθ
    constructor
    · exact S_eq_of_gap hZper hends hS fun x hx => (hJ x (ordConnected_Icc.uIcc_subset hθ hmem hx)).1
    · refine S_eq_of_gap hZper hends hS fun x hx => ?_
      have hx' : x - Real.pi ∈ uIcc θ θ₀ := by
        rcases mem_uIcc.1 hx with h | h
        · exact mem_uIcc.2 (Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩)
        · exact mem_uIcc.2 (Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩)
      have := (hJ _ (ordConnected_Icc.uIcc_subset hθ hmem hx')).2.1
      rwa [sub_add_cancel] at this
  refine ⟨θ₀, w, z, τ, shiftB θ₀ w z, hw0, hw1, hz0, hz4, hτ0, hτ1, fun θ hθ => ⟨(hJ θ hθ).1, (hJ θ hθ).2.1⟩, hc, ?_, ?_,
    continuous_shiftB _ _ _, ?_, shiftB_add_pi _ _ _, fun θ hθ => shiftB_eq hw0 hw1 (habs hθ),
    fun θ hθ => shiftB_nonneg hz0.le hw0 hw1 (habs hθ), abs_shiftB_le hz0.le _ _, ?_⟩
  · intro θ hθ
    rw [(hc θ hθ).1]
    linarith [(hJ θ hθ).2.2.1]
  · intro θ hθ
    rw [(hc θ hθ).2]
    linarith [(hJ θ hθ).2.2.2]
  · intro θ
    rw [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring, shiftB_add_pi, shiftB_add_pi, neg_neg]
  · intro θ h1 h2
    refine shiftB_eq_zero hw0 hw1 (fun k => ?_) fun k => ?_
    · by_contra hcon
      push Not at hcon
      obtain ⟨h3, h4⟩ := abs_le.1 hcon
      exact h1 k ⟨by linarith, by linarith⟩
    · by_contra hcon
      push Not at hcon
      obtain ⟨h3, h4⟩ := abs_le.1 hcon
      refine h2 (k + 1) ⟨?_, ?_⟩ <;> push_cast <;> linarith
theorem shift_instance : ∃ (N : ℕ) (H : ℝ → ℝ) (Z : Set ℝ) (S : ℝ → Finset (Fin N)) (θ₀ w z τ : ℝ) (f : ℝ → ℝ),
    0 < N ∧ Shift H Z S θ₀ w z τ f := by
  obtain ⟨N, m, α, a, b, H, Z, S, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := opposite_room_instance
  obtain ⟨θ₀, w, z, τ, f, sh⟩ := exists_shift N m α a b H Z S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact ⟨N, H, Z, S, θ₀, w, z, τ, f, h0, sh⟩
theorem Shift.room_add_pos {N : ℕ} {α a b : Fin N → ℝ} {H : ℝ → ℝ} {Z : Set ℝ} {S : ℝ → Finset (Fin N)}
    {θ₀ w z τ : ℝ} {f : ℝ → ℝ} (sh : Shift H Z S θ₀ w z τ f)
    (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z)
    (hlo : ∀ j, α j - Real.pi / 6 ≤ a j) (hhi : ∀ j, b j ≤ α j + Real.pi / 6) (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z)
    (hHper : Function.Periodic H (2 * Real.pi))
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    (hne : ∀ θ ∉ Z, (S θ).Nonempty) (hH : ∀ θ ∉ Z, H θ = ∑ j ∈ S θ, Real.cos (θ - α j)) {θ : ℝ} (hθ : θ ∉ Z) :
    0 < H θ - Real.sqrt 3 / 2 * (S θ).card + f θ := by
  have hs := room_pos hZper hlo hhi hends hS hne hH hθ
  have hHk : ∀ k : ℤ, H (θ + k * (2 * Real.pi)) = H θ := fun k => by
    have := (hHper.int_mul k) θ
    simpa using this
  have hfk : ∀ k : ℤ, f (θ + k * (2 * Real.pi)) = f θ := fun k => by
    have := (sh.b_per.int_mul k) θ
    simpa using this
  by_cases h1 : ∃ k : ℤ, θ + k * (2 * Real.pi) ∈ Icc (θ₀ - w) (θ₀ + w)
  · obtain ⟨k, hk⟩ := h1
    have := sh.b_nonneg _ hk
    rw [hfk k] at this
    linarith
  by_cases h2 : ∃ k : ℤ, θ + k * (2 * Real.pi) ∈ Icc (θ₀ + Real.pi - w) (θ₀ + Real.pi + w)
  · obtain ⟨k, hk⟩ := h2
    have h3 := sh.room_opp (θ + k * (2 * Real.pi) - Real.pi) ⟨by linarith [hk.1], by linarith [hk.2]⟩
    rw [sub_add_cancel, hHk k, S_add_int_mul hZper hS hθ k] at h3
    linarith [(abs_le.1 (sh.b_abs θ)).1, sh.τ_pos]
  push Not at h1 h2
  rw [sh.b_zero θ h1 h2]
  linarith
theorem Shift.H_add_ge {N : ℕ} {α a b : Fin N → ℝ} {H : ℝ → ℝ} {Z : Set ℝ} {S : ℝ → Finset (Fin N)}
    {θ₀ w z τ : ℝ} {f : ℝ → ℝ} (sh : Shift H Z S θ₀ w z τ f)
    (hZ : (Z ∩ Set.Icc 0 (2 * Real.pi)).Finite) (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z)
    (hlo : ∀ j, α j - Real.pi / 6 ≤ a j) (hhi : ∀ j, b j ≤ α j + Real.pi / 6) (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z)
    (hHc : Continuous H) (hHper : Function.Periodic H (2 * Real.pi))
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    (hne : ∀ θ ∉ Z, (S θ).Nonempty) (hH : ∀ θ ∉ Z, H θ = ∑ j ∈ S θ, Real.cos (θ - α j)) (θ : ℝ) :
    Real.sqrt 3 / 2 ≤ H θ + f θ := by
  have hD : Dense Zᶜ := (countable_of_periodic hZ hZper).dense_compl ℝ
  have hcl : IsClosed {θ | Real.sqrt 3 / 2 ≤ H θ + f θ} := isClosed_le continuous_const (hHc.add sh.b_cont)
  have hsub : Zᶜ ⊆ {θ | Real.sqrt 3 / 2 ≤ H θ + f θ} := by
    intro x hx
    have h1 := sh.room_add_pos hZper hlo hhi hends hHper hS hne hH hx
    have h2 : (1 : ℝ) ≤ (S x).card := by exact_mod_cast (hne x hx).card_pos
    have h3 := h_gt
    show Real.sqrt 3 / 2 ≤ H x + f x
    nlinarith
  have := hcl.closure_subset_iff.2 hsub (hD θ)
  exact this
theorem exists_choices {N : ℕ} {α a b : Fin N → ℝ} {H : ℝ → ℝ} {Z : Set ℝ} {S : ℝ → Finset (Fin N)}
    {θ₀ w z τ : ℝ} {f : ℝ → ℝ} (sh : Shift H Z S θ₀ w z τ f)
    (hZ : (Z ∩ Set.Icc 0 (2 * Real.pi)).Finite) (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z)
    (hlo : ∀ j, α j - Real.pi / 6 ≤ a j) (hhi : ∀ j, b j ≤ α j + Real.pi / 6) (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z)
    (hHc : Continuous H) (hHper : Function.Periodic H (2 * Real.pi))
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    (hne : ∀ θ ∉ Z, (S θ).Nonempty) (hH : ∀ θ ∉ Z, H θ = ∑ j ∈ S θ, Real.cos (θ - α j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (O : Set ℝ) (η τ' : ℝ), 0 < η ∧ O = Metric.thickening η Z ∧ IsOpen O ∧ Z ⊆ O ∧
      (∀ (k : ℤ) (θ : ℝ), θ ∈ O ↔ θ + k * (2 * Real.pi) ∈ O) ∧
      (∀ θ ∈ Icc (θ₀ - w / 2) (θ₀ + w / 2), ∀ k : ℤ, θ + k * (2 * Real.pi) ∉ O) ∧
      volume.real (O ∩ Icc 0 (2 * Real.pi)) ≤ δ ∧
      ∫ θ in O ∩ Icc 0 (2 * Real.pi), ((S θ).card : ℝ) ≤ δ ∧
      0 < τ' ∧ τ' ≤ τ ∧ ∀ θ ∉ O, 4 * τ' ≤ H θ - Real.sqrt 3 / 2 * (S θ).card + f θ := by
  have hcl := isClosed_of_periodic hZ hZper
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have hlim : Tendsto (fun η => (volume.restrict (Icc 0 (2 * Real.pi))) (Metric.thickening η Z)) (𝓝[>] 0)
      (𝓝 ((volume.restrict (Icc 0 (2 * Real.pi))) Z)) :=
    tendsto_measure_thickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ hcl
  have hnull : (volume.restrict (Icc 0 (2 * Real.pi))) Z = 0 :=
    (countable_of_periodic hZ hZper).measure_zero _
  rw [hnull] at hlim
  have hev1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), (volume.restrict (Icc 0 (2 * Real.pi))) (Metric.thickening η Z) <
      ENNReal.ofReal (δ / (N + 1)) := hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))
  obtain ⟨η₁, hη₁, hη₁'⟩ := (isCompact_Icc (a := θ₀ - w / 2) (b := θ₀ + w / 2)).exists_thickening_subset_open hcl.isOpen_compl
    (fun θ hθ => (sh.J_disj θ ⟨by linarith [hθ.1, sh.w_pos], by linarith [hθ.2, sh.w_pos]⟩).1)
  have hev2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < η₁ := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη₁)
  obtain ⟨η, ⟨hη1, hη2⟩, hη0⟩ := ((hev1.and hev2).and self_mem_nhdsWithin).exists
  replace hη0 : 0 < η := hη0
  have hZO : Z ⊆ Metric.thickening η Z := Metric.self_subset_thickening hη0 Z
  have hper : ∀ (k : ℤ) (θ : ℝ), θ ∈ Metric.thickening η Z ↔ θ + k * (2 * Real.pi) ∈ Metric.thickening η Z := by
    intro k θ
    simp only [Metric.mem_thickening_iff]
    constructor
    · rintro ⟨y, hy, hd⟩
      exact ⟨y + k * (2 * Real.pi), (mem_add_int_mul hZper k y).1 hy, by rwa [dist_add_right]⟩
    · rintro ⟨y, hy, hd⟩
      refine ⟨y - k * (2 * Real.pi), (mem_add_int_mul hZper k _).2 (by rwa [sub_add_cancel]), ?_⟩
      rw [← dist_add_right _ _ (k * (2 * Real.pi)), sub_add_cancel]
      exact hd
  have hI : ∀ θ ∈ Icc (θ₀ - w / 2) (θ₀ + w / 2), θ ∉ Metric.thickening η Z := by
    intro θ hθ hc
    obtain ⟨y, hy, hd⟩ := Metric.mem_thickening_iff.1 hc
    exact hη₁' (Metric.mem_thickening_iff.2 ⟨θ, hθ, by rw [dist_comm]; linarith⟩) hy
  have hmeas : volume.real (Metric.thickening η Z ∩ Icc 0 (2 * Real.pi)) ≤ δ / (N + 1) := by
    rw [Measure.restrict_apply Metric.isOpen_thickening.measurableSet] at hη1
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hη1.le
  have hfin : volume (Metric.thickening η Z ∩ Icc 0 (2 * Real.pi)) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt measure_Icc_lt_top
  have hint : ∫ θ in Metric.thickening η Z ∩ Icc 0 (2 * Real.pi), ((S θ).card : ℝ) ≤ δ := by
    have h1 := norm_setIntegral_le_of_norm_le_const (f := fun θ => ((S θ).card : ℝ)) (C := N) hfin fun θ _ => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Finset.card_le_univ (S θ)).trans_eq (Fintype.card_fin N)
    refine (le_abs_self _).trans (h1.trans ?_)
    calc (N : ℝ) * volume.real (Metric.thickening η Z ∩ Icc 0 (2 * Real.pi)) ≤ (N + 1) * (δ / (N + 1)) :=
          mul_le_mul (by linarith) hmeas measureReal_nonneg hN1.le
      _ = δ := mul_div_cancel₀ _ hN1.ne'
  have hK : IsCompact (Icc 0 (2 * Real.pi) ∩ (Metric.thickening η Z)ᶜ) :=
    isCompact_Icc.inter_right Metric.isOpen_thickening.isClosed_compl
  have hco : ContinuousOn (fun θ => H θ - Real.sqrt 3 / 2 * (S θ).card + f θ)
      (Icc 0 (2 * Real.pi) ∩ (Metric.thickening η Z)ᶜ) :=
    ((hHc.continuousOn.sub (continuousOn_const.mul ((continuousOn_card hZ hZper hends hS).mono
      fun θ (hθ : θ ∈ Icc 0 (2 * Real.pi) ∩ (Metric.thickening η Z)ᶜ) hc => hθ.2 (hZO hc)))).add sh.b_cont.continuousOn)
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 < c ∧ ∀ θ ∈ Icc 0 (2 * Real.pi) ∩ (Metric.thickening η Z)ᶜ,
      c ≤ H θ - Real.sqrt 3 / 2 * (S θ).card + f θ := by
    rcases (Icc 0 (2 * Real.pi) ∩ (Metric.thickening η Z)ᶜ).eq_empty_or_nonempty with he | hne'
    · exact ⟨1, one_pos, fun θ hθ => by rw [he] at hθ; exact hθ.elim⟩
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne' hco
      exact ⟨_, sh.room_add_pos hZper hlo hhi hends hHper hS hne hH fun hc => hx.2 (hZO hc), fun θ hθ => hmin hθ⟩
  refine ⟨Metric.thickening η Z, η, min τ (c / 4), hη0, rfl, Metric.isOpen_thickening, hZO, hper,
    fun θ hθ k hk => hI θ hθ ((hper k θ).2 hk), hmeas.trans ?_, hint, lt_min sh.τ_pos (by linarith), min_le_left _ _, ?_⟩
  · exact div_le_self hδ.le (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  · intro θ hθ
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ 0
    rw [zsmul_eq_mul, zero_add] at hk
    have h1 := hc (θ + k * (2 * Real.pi)) ⟨⟨hk.1, hk.2.le⟩, fun hcon => hθ ((hper k θ).2 hcon)⟩
    have h2 : H (θ + k * (2 * Real.pi)) = H θ := by simpa using (hHper.int_mul k) θ
    have h3 : f (θ + k * (2 * Real.pi)) = f θ := by simpa using (sh.b_per.int_mul k) θ
    rw [h2, h3, S_add_int_mul hZper hS (fun hcon => hθ (hZO hcon)) k] at h1
    linarith [min_le_right τ (c / 4)]
theorem row_dist {ε : ℝ} (hε : 0 < ε) : 1 < Real.sqrt (1 / 4 + (Real.sqrt 3 / 2 + ε) ^ 2) := by
  rw [Real.lt_sqrt zero_le_one]
  nlinarith [h_sq, h_gt]
theorem two_h : 1 < 2 * (Real.sqrt 3 / 2) := by linarith [h_gt]
theorem last_row_dist {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    Real.sqrt (Real.sqrt (1 - σ ^ 2) ^ 2 + σ ^ 2) = 1 := by
  rw [Real.sq_sqrt (by nlinarith), sub_add_cancel, Real.sqrt_one]
theorem two_vs {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1 / 10) : 1 < 2 * Real.sqrt (1 - σ ^ 2) := by
  have : 1 / 2 < Real.sqrt (1 - σ ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  linarith
theorem height_theta {i r ε τ' s b : ℝ} (hε : 0 < ε) (hir : i ≤ r) (hr : ε * r ≤ τ') (hs : 4 * τ' ≤ s + b) :
    i * (Real.sqrt 3 / 2 + ε) ≤ Real.sqrt 3 / 2 * r + s + b - 3 * τ' := by
  have h1 : i * (Real.sqrt 3 / 2 + ε) ≤ r * (Real.sqrt 3 / 2 + ε) :=
    mul_le_mul_of_nonneg_right hir (by linarith [h_gt])
  nlinarith
theorem height_last {r ε τ τ' s z : ℝ} (hτ : τ' ≤ τ) (hr : ε * r ≤ τ') (hs : 1 - Real.sqrt 3 / 2 + 3 * τ ≤ s + z) :
    (r - 1) * (Real.sqrt 3 / 2 + ε) + 1 + ε + τ ≤ Real.sqrt 3 / 2 * r + s + z - τ' := by
  nlinarith
open scoped EuclideanGeometry RealInnerProductSpace
theorem inner_le_one_of_unit {u v : R2d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u, v⟫ ≤ 1 := by
  have := real_inner_le_norm u v
  rwa [hu, hv, one_mul] at this
theorem neg_one_le_inner_of_unit {u v : R2d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : -1 ≤ ⟪u, v⟫ := by
  have := neg_le_of_abs_le (abs_real_inner_le_norm u v)
  rwa [hu, hv, one_mul] at this
theorem mul_le_add_of_near_one {c t K η : ℝ} (hc : |c| ≤ K) (h1 : 1 - η ≤ t) (h2 : t ≤ 1) : c * t ≤ c + K * η := by
  have h3 : -c * (1 - t) ≤ K * η :=
    mul_le_mul (by linarith [neg_abs_le c]) (by linarith) (by linarith) ((abs_nonneg c).trans hc)
  linarith
theorem diam_step {Z Z' X X' u v v' : R2d} {D K η ε₀ a a' b₁ b₂ : ℝ} (hZ : ‖Z - Z'‖ ≤ D) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hv' : ‖v'‖ = 1) (h1 : 1 - η ≤ ⟪u, v⟫) (h2 : ⟪u, v'⟫ ≤ -1 + η) (hη : η ≤ 1) (hX : X = Z + a • v) (hX' : X' = Z' + a' • v')
    (ha : a ≤ b₁ - ε₀) (ha' : a' ≤ b₂ - ε₀) (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ K) (hb₁ : |b₁| ≤ K) (hb₂ : |b₂| ≤ K)
    (hb : b₁ + b₂ ≤ η) : ⟪u, X - X'⟫ ≤ D - 2 * ε₀ + (4 * K + 1) * η := by
  have e1 : ⟪u, X - X'⟫ = ⟪u, Z - Z'⟫ + a * ⟪u, v⟫ + a' * -⟪u, v'⟫ := by
    rw [hX, hX', show Z + a • v - (Z' + a' • v') = (Z - Z') + a • v - a' • v' by abel, inner_sub_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    ring
  have e2 : ⟪u, Z - Z'⟫ ≤ D := by
    have := real_inner_le_norm u (Z - Z')
    rw [hu, one_mul] at this
    exact this.trans hZ
  have e3 : a * ⟪u, v⟫ ≤ (b₁ - ε₀) * ⟪u, v⟫ := mul_le_mul_of_nonneg_right ha (by linarith)
  have e4 : a' * -⟪u, v'⟫ ≤ (b₂ - ε₀) * -⟪u, v'⟫ := mul_le_mul_of_nonneg_right ha' (by linarith)
  have hc : ∀ {x : ℝ}, |x| ≤ K → |x - ε₀| ≤ 2 * K := fun hx => by
    rw [abs_le] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  have e5 := mul_le_add_of_near_one (hc hb₁) h1 (inner_le_one_of_unit hu hv)
  have e6 := mul_le_add_of_near_one (hc hb₂) (show 1 - η ≤ -⟪u, v'⟫ by linarith)
    (by linarith [neg_one_le_inner_of_unit hu hv'])
  linarith
theorem diam_step_abs {Z Z' X X' u v v' : R2d} {D K η ε₀ a a' b₁ b₂ : ℝ} (hZ : ‖Z - Z'‖ ≤ D) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hv' : ‖v'‖ = 1) (h1 : 1 - η ≤ ⟪u, v⟫) (h2 : ⟪u, v'⟫ ≤ -1 + η) (hX : X = Z + a • v) (hX' : X' = Z' + a' • v')
    (ha : a ≤ b₁ - ε₀) (ha' : a' ≤ b₂ - ε₀) (haK : |a| ≤ K) (haK' : |a'| ≤ K) (hb : b₁ + b₂ ≤ η) :
    ⟪u, X - X'⟫ ≤ D - 2 * ε₀ + (2 * K + 1) * η := by
  have e1 : ⟪u, X - X'⟫ = ⟪u, Z - Z'⟫ + a * ⟪u, v⟫ + a' * -⟪u, v'⟫ := by
    rw [hX, hX', show Z + a • v - (Z' + a' • v') = (Z - Z') + a • v - a' • v' by abel, inner_sub_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    ring
  have e2 : ⟪u, Z - Z'⟫ ≤ D := by
    have := real_inner_le_norm u (Z - Z')
    rw [hu, one_mul] at this
    exact this.trans hZ
  have e5 := mul_le_add_of_near_one haK h1 (inner_le_one_of_unit hu hv)
  have e6 := mul_le_add_of_near_one haK' (show 1 - η ≤ -⟪u, v'⟫ by linarith)
    (by linarith [neg_one_le_inner_of_unit hu hv'])
  linarith
end
end E99Hoop.SecOne
end

section -- E99Hoop.Slim.S08.New.Ints
namespace E99Hoop.Slim.S07
open E99Hoop.Slim.S08
noncomputable section
def E (t : ℝ) (a b : ℕ) : ℝ := (1 - t) * a + t * b
def Nr (p q : ℕ × ℕ) (S J : ℤ) : Prop := ((p.1 : ℤ) - q.1 - S * K) ^ 2 + 3 * ((p.2 : ℤ) - q.2 - J * K) ^ 2 < 4398046511104
variable {r0 r1 M G : ℕ} {v w : Win} {t : ℝ} {p q : ℕ × ℕ} {S J : ℤ}
theorem mm {u x y : ℝ} (h : 0 ≤ u) (k : x ≤ y) : u * x ≤ u * y := mul_le_mul_of_nonneg_left k h
theorem E_mono (ht : 0 ≤ t ∧ t ≤ 1) {a b c d : ℕ} (h : a ≤ c) (h' : b ≤ d) : E t a b ≤ E t c d := add_le_add (mm (sub_nonneg.2 ht.2) (Nat.cast_le.2 h)) (mm ht.1 (Nat.cast_le.2 h'))
theorem winsOK_sound {W : List Win} (h : winsOK r0 r1 M G W = true) :
    (∀ w ∈ W, winOK r0 r1 w (pk w.P) = true ∧ selfOK r0 r1 M G w (pk w.P) = true) ∧ W.Pairwise fun w v => twoOK r0 r1 M G v w (pk w.P) = true := by
  induction W with
  | nil => simp
  | cons w W ih =>
    have h : (winOK r0 r1 w (pk w.P) && (selfOK r0 r1 M G w (pk w.P) && (W.all (fun v => twoOK r0 r1 M G v w (pk w.P)) && winsOK r0 r1 M G W))) = true := h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨List.forall_mem_cons.2 ⟨⟨h.1, h.2.1⟩, (ih h.2.2.2).1⟩, List.pairwise_cons.2 ⟨h.2.2.1, (ih h.2.2.2).2⟩⟩
theorem box {a b c d a' b' c' d' : ℕ} {X Y : Prop} (h : Nr p q S J) (hp : a * K ≤ p.1 ∧ p.1 ≤ b * K ∧ c * K ≤ p.2 ∧ p.2 ≤ d * K ∧ X)
    (hq : a' * K ≤ q.1 ∧ q.1 ≤ b' * K ∧ c' * K ≤ q.2 ∧ q.2 ≤ d' * K ∧ Y) :
    a ≤ b ∧ a' ≤ b' ∧ c ≤ d ∧ c' ≤ d' ∧ (a : ℤ) - b' - 2 < S ∧ S < b - a' + 2 ∧ (c : ℤ) - d' - 2 < J ∧ J < d - c' + 2 := by
  have k {y z : ℤ} (h : y ^ 2 + 3 * z ^ 2 < 4398046511104) : (-2097152 < y ∧ y < 2097152) ∧ -2097152 < z ∧ z < 2097152 :=
    ⟨abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith) (by simp)), abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith) (by simp))⟩
  have := k h
  unfold K at *
  omega
theorem near_sound (ht : 0 ≤ t ∧ t ≤ 1) (h0 : r0 ≤ R) (h1 : r1 ≤ R) (h : winOK r0 r1 w (pk w.P) = true) :
    ∃ Z : Finset (ℤ × ℤ), Z.card ≤ near r0 r1 w (pk w.P) ∧ ∀ x ∉ Z, ∀ p ∈ w.P, Nr p (64 * K, 64 * K) (2 * x.1 + x.2) x.2 →
      R * E t w.hi0 w.hi1 ≤ K * (E t r0 r1 * (2 * x.1 + x.2) + R * x.2) := by
  classical
  obtain ⟨⟨-, -, a1, a2, a3, a4⟩, hs, -, hP⟩ := winOK_sound h h0 h1
  have bx {p : ℕ × ℕ} (hp : p ∈ w.P) {S J : ℤ} (hd : Nr p 0 S J) :=
    box (a' := 0) (b' := 0) (c' := 0) (d' := 0) (Y := True) hd (hP p hp) (by simp)
  obtain ⟨N, hN⟩ : ∃ N, 129 = N := ⟨_, rfl⟩
  refine ⟨((Finset.range N ×ˢ Finset.range N).filter fun n => (n.1 + 1 * n.2) % 2 = 0 ∧ (∃ p ∈ w.P, Nr p 0 n.1 n.2) ∧
      ¬ R * E t w.hi0 w.hi1 ≤ K * (E t r0 r1 * (n.1 - 64) + R * (n.2 - 64))).image fun n => (((n.1 : ℤ) - n.2) / 2, (n.2 : ℤ) - 64), ?_, fun x hx p hp hd => ?_⟩
  · unfold near
    refine Finset.card_image_le.trans (card_le_rows (M := 2) (G := 1) (l := w.xa - 2) (r := w.xb + 2) (j := w.ya - 1) (n := w.yb + 3 - w.ya) two_pos _ fun n hn => ?_)
    obtain ⟨-, hn, ⟨p, hp, hd⟩, hh⟩ := Finset.mem_filter.1 hn
    have b := bx hp hd
    refine ⟨by omega, by omega, by omega, by omega, hn, fun e => hh ?_, fun e => ?_, eq_false_of_ne_true fun e => ?_⟩
    · have k {r A : ℕ} (h : (R * A + 1048575) / K + 64 * (r + R) ≤ r * n.1 + R * n.2) : R * A + K * (64 * (r + R)) ≤ K * (r * n.1 + R * n.2) := by
        unfold K at *
        omega
      have := E_mono ht (k e.1) (k e.2)
      unfold E at *
      push_cast at this
      linarith
    · have := e.1
      unfold R at this
      omega
    · have := far_sound (x := n.1 * K) (y := n.2 * K) (sep_sound hs).1 e hp
      simp only [Nr, Prod.fst_zero, Prod.snd_zero] at hd
      push_cast at *
      linarith
  · have hd : Nr p 0 (2 * x.1 + x.2 + 64) (x.2 + 64) := by
      simp only [Nr, Prod.fst_zero, Prod.snd_zero] at *
      push_cast at *
      linarith
    have b := bx hp hd
    obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 2 * x.1 + x.2 + 64 by omega)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x.2 + 64 by omega)
    by_contra hh
    refine hx (Finset.mem_image.2 ⟨(s, j), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (show s < N by omega),
      Finset.mem_range.2 (show j < N by omega)⟩, show (s + 1 * j) % 2 = 0 by omega, ⟨p, hp, by rwa [hs, hj] at hd⟩, fun e => hh ?_⟩,
      Prod.ext (show ((s : ℤ) - j) / 2 = x.1 by omega) (show (j : ℤ) - 64 = x.2 by omega)⟩)
    have hs : (2 * x.1 + x.2 + 64 : ℝ) = s := by exact_mod_cast hs
    have hj : (x.2 + 64 : ℝ) = j := by exact_mod_cast hj
    rw [← hs, ← hj] at e
    linarith
theorem pair_sound (ht : 0 ≤ t ∧ t ≤ 1) (hM : 2 ≤ M) (h0 : r0 ≤ R) (h1 : r1 ≤ R) (hv : winOK r0 r1 v (pk v.P) = true) (hw : winOK r0 r1 w (pk w.P) = true)
    (hp : p ∈ v.P) (hq : q ∈ w.P) (hd : Nr p q S J) (hc : (M : ℤ) ∣ S + G * J)
    (h : twoOK r0 r1 M G v w (pk w.P) = true ∨ v = w ∧ selfOK r0 r1 M G w (pk w.P) = true ∧ (0 < J ∨ J = 0 ∧ 0 < S)) :
    R * E t v.hi0 v.hi1 ≤ R * E t w.lo0 w.lo1 + K * (E t r0 r1 * S + R * J) ∨
      R * E t w.hi0 w.hi1 + K * (E t r0 r1 * S + R * J) ≤ R * E t v.lo0 v.lo1 := by
  obtain ⟨⟨-, -, a1, a2, a3, a4⟩, -, -, hV⟩ := winOK_sound hv h0 h1
  obtain ⟨⟨-, -, b1, b2, b3, b4⟩, hs, -, hW⟩ := winOK_sound hw h0 h1
  have x := box hd (hV p hp) (hW q hq)
  obtain ⟨s, es⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ S + 64 * M by omega)
  obtain ⟨j, ej⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ J + 64 * M by omega)
  obtain rfl : S = s - 64 * M := by omega
  obtain rfl : J = j - 64 * M := by omega
  by_contra hn
  rw [not_or] at hn
  push_cast at hn
  have key {l j0 n : ℕ} (h : pair r0 r1 M G v w (pk w.P) l j0 n = 0) (c1 : j0 ≤ j) (c2 : j < j0 + n) (c3 : l < s) : False := by
    unfold pair at h
    refine absurd (Nat.le_trans (card_le_rows (by omega) {(s, j)} fun _ e => ?_) h.le) (by simp)
    rw [Finset.mem_singleton.1 e]
    refine ⟨c1, c2, c3, show s < 64 * M + v.xb + 2 - w.xa by omega, Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.1 ?_), fun e => hn.1 ?_, fun e => hn.2 ?_,
      eq_false_of_ne_true fun e => ?_⟩
    · obtain ⟨k, hk⟩ := hc
      exact ⟨k + 64 + 64 * G, by push_cast; linear_combination hk⟩
    · have k {r A B : ℕ} (h : (R * A + (r + R) * (64 * M) * K - R * B + 1048575) / K ≤ r * s + R * j) :
          R * A + (r + R) * (64 * M) * K ≤ R * B + K * (r * s + R * j) := by
        unfold K at *
        omega
      have := E_mono ht (k e.1) (k e.2)
      unfold E at *
      push_cast at this
      linarith
    · have k {r A B : ℕ} (h : r * s + R * j ≤ (R * A + (r + R) * (64 * M) * K - R * B) / K) :
          R * B + K * (r * s + R * j) ≤ R * A + (r + R) * (64 * M) * K := by
        unfold K R at *
        omega
      have := E_mono ht (k e.1) (k e.2)
      unfold E at *
      push_cast at this
      linarith
    · have e := List.all_eq_true.1 e p hp
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at e
      have := far_sound (sep_sound hs).1 e.2.2 hq
      push_cast [Nat.cast_sub e.1, Nat.cast_sub e.2.1] at this
      unfold Nr at hd
      linarith
  simp only [twoOK, selfOK, Nat.beq_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.succ_eq_add_one, Nat.add_eq_zero_iff] at h
  rcases h with h | ⟨rfl, h, hJ | hJ⟩
  · exact key h (by omega) (by omega) (by omega)
  · exact key h.2 (by omega) (by omega) (by omega)
  · exact key h.1 (by omega) (by omega) (by omega)
end
end E99Hoop.Slim.S07
end

section -- E99Hoop.Delaunay.Ties
open scoped EuclideanGeometry
open Real Set
namespace E99Hoop
noncomputable section
def Gen (P : Finset R2d) (z : R2d) : Prop := z ∉ P ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ori p q z ≠ 0
theorem Gen.mono {P Q : Finset R2d} {z : R2d} (h : Gen P z) (hQ : Q ⊆ P) : Gen Q z :=
  ⟨fun hz => h.1 (hQ hz), fun p hp q hq hne => h.2 p (hQ hp) q (hQ hq) hne⟩
theorem exists_triple {P : Finset R2d} {z : R2d} (hz : z ∈ convexHull ℝ (P : Set R2d)) (hg : Gen P z) :
    ∃ T ⊆ P, (∃ a b c, TriOf T a b c) ∧ z ∈ convexHull ℝ (T : Set R2d) := by
  classical
  rw [convexHull_eq_union] at hz
  simp only [exists_prop, Set.mem_iUnion] at hz
  obtain ⟨t, ht, hind, hzt⟩ := hz
  have ht' : t ⊆ P := by exact_mod_cast ht
  have hcard : t.card ≤ 3 := by
    have h1 := hind.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → R2d)))
    have h3 : Module.finrank ℝ R2d = 2 := by simp
    rw [Fintype.card_coe] at h1
    omega
  have hcol : ∀ p q : R2d, ∀ S : Set R2d, (∀ x ∈ S, ori p q x = 0) → ∀ x ∈ convexHull ℝ S, ori p q x = 0 := by
    intro p q S hS x hx
    have hsub : convexHull ℝ S ⊆ {z | 0 ≤ ori p q z} ∩ {z | ori p q z ≤ 0} :=
      convexHull_min (fun y hy => ⟨(hS y hy).ge, (hS y hy).le⟩) ((convex_ori_nonneg p q).inter (convex_ori_nonpos p q))
    exact le_antisymm (hsub hx).2 (hsub hx).1
  have h03 : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases h03 with h | h | h | h
  · rw [Finset.card_eq_zero.1 h] at hzt
    simp at hzt
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h
    simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hzt
    exact absurd (hzt ▸ ht' (by simp)) hg.1
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 h
    exfalso
    refine hg.2 p (ht' (by simp)) q (ht' (by simp)) hpq (hcol p q _ ?_ z hzt)
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp
  · obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 h
    have hne : ori p q r ≠ 0 := by
      intro h0
      refine hg.2 p (ht' (by simp)) q (ht' (by simp)) hpq (hcol p q _ ?_ z hzt)
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · simp
      · simp
      · exact h0
    refine ⟨_, ht', ?_, hzt⟩
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨q, p, r, ?_, by rw [ori_swap]; linarith⟩
      ext x
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
      tauto
    · exact ⟨p, q, r, by simp, h⟩
def lift (z a b c : R2d) : ℝ :=
  ori b c z / ori a b c * (ori c a z / ori a b c) * dist a b ^ 2 + ori c a z / ori a b c * (ori a b z / ori a b c) * dist b c ^ 2
    + ori a b z / ori a b c * (ori b c z / ori a b c) * dist c a ^ 2
theorem lift_rotate (z a b c : R2d) : lift z b c a = lift z a b c := by
  unfold lift
  rw [ori_rotate a b c]
  ring
theorem lift_improve {a b c z y O : R2d} {r : ℝ} (h : 0 < ori a b c) (ha : dist a O = r) (hb : dist b O = r) (hc : dist c O = r)
    (hy : dist y O < r) (s0 : 0 < ori b c z) (hs' : 0 < ori b c y)
    (h1 : ori b c z * ori c a y ≤ ori c a z * ori b c y) (h2 : ori b c z * ori a b y ≤ ori a b z * ori b c y) :
    0 < ori y b c ∧ z ∈ convexHull ℝ ({y, b, c} : Set R2d) ∧ lift z y b c < lift z a b c := by
  have hD : ori y b c = ori b c y := (ori_rotate y b c).symm
  have hD0 : 0 < ori y b c := by rw [hD]; exact hs'
  have i1 : ori y b z * ori a b c = ori a b z * ori b c y - ori b c z * ori a b y := by
    simp only [ori_eq]
    ring
  have i2 : ori c y z * ori a b c = ori c a z * ori b c y - ori b c z * ori c a y := by
    simp only [ori_eq]
    ring
  have j1 : 0 ≤ ori y b z := nonneg_of_mul_nonneg_left (by rw [i1]; linarith) h
  have j2 : 0 ≤ ori c y z := nonneg_of_mul_nonneg_left (by rw [i2]; linarith) h
  refine ⟨hD0, (mem_convexHull_tri hD0).2 ⟨j1, s0.le, j2⟩, ?_⟩
  obtain ⟨e1, k1⟩ := eq_bary h.ne' z
  obtain ⟨e2, k2⟩ := eq_bary hD0.ne' z
  have d1 := dist_sq_comb3 O a b c k1
  have d2 := dist_sq_comb3 O y b c k2
  rw [← e1, ha, hb, hc] at d1
  rw [← e2, hb, hc] at d2
  have hμ : 0 < ori b c z / ori y b c := div_pos s0 hD0
  have hyr : dist y O ^ 2 < r ^ 2 := by
    have := dist_nonneg (x := y) (y := O)
    gcongr
  have hm := mul_pos hμ (sub_pos.2 hyr)
  unfold lift
  have w1 : ori b c z / ori a b c * r ^ 2 + ori c a z / ori a b c * r ^ 2 + ori a b z / ori a b c * r ^ 2 = r ^ 2 := by
    rw [← add_mul, ← add_mul, k1, one_mul]
  have w2 : ori b c z / ori y b c * r ^ 2 + ori c y z / ori y b c * r ^ 2 + ori y b z / ori y b c * r ^ 2 = r ^ 2 := by
    rw [← add_mul, ← add_mul, k2, one_mul]
  linarith
theorem exists_best {s t u s' t' u' : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (h : 0 < s' + t' + u') :
    (0 < s' ∧ s * t' ≤ t * s' ∧ s * u' ≤ u * s') ∨ (0 < t' ∧ t * u' ≤ u * t' ∧ t * s' ≤ s * t') ∨
      (0 < u' ∧ u * s' ≤ s * u' ∧ u * t' ≤ t * u') := by
  have key : ∀ {s t u s' t' u' : ℝ}, 0 < s → 0 < t → 0 < u → 0 < s' + t' + u' → s * t' ≤ t * s' → s * u' ≤ u * s' → 0 < s' := by
    intro s t u s' t' u' hs ht hu h h1 h2
    by_contra hle
    have h3 := not_lt.1 hle
    have h4 : s * (s' + t' + u') ≤ (s + t + u) * s' := by linarith
    have h5 : (s + t + u) * s' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h3
    have := mul_pos hs h
    linarith
  have e1 : s * t' ≤ t * s' ↔ t' / t ≤ s' / s := by rw [div_le_div_iff₀ ht hs]; constructor <;> intro h <;> linarith
  have e2 : s * u' ≤ u * s' ↔ u' / u ≤ s' / s := by rw [div_le_div_iff₀ hu hs]; constructor <;> intro h <;> linarith
  have e3 : t * u' ≤ u * t' ↔ u' / u ≤ t' / t := by rw [div_le_div_iff₀ hu ht]; constructor <;> intro h <;> linarith
  have e4 : t * s' ≤ s * t' ↔ s' / s ≤ t' / t := by rw [div_le_div_iff₀ hs ht]; constructor <;> intro h <;> linarith
  have e5 : u * s' ≤ s * u' ↔ s' / s ≤ u' / u := by rw [div_le_div_iff₀ hs hu]; constructor <;> intro h <;> linarith
  have e6 : u * t' ≤ t * u' ↔ t' / t ≤ u' / u := by rw [div_le_div_iff₀ ht hu]; constructor <;> intro h <;> linarith
  rcases le_total (t' / t) (s' / s) with h1 | h1
  · rcases le_total (u' / u) (s' / s) with h2 | h2
    · exact Or.inl ⟨key hs ht hu h (e1.2 h1) (e2.2 h2), e1.2 h1, e2.2 h2⟩
    · have h3 := h1.trans h2
      exact Or.inr (Or.inr ⟨key hu hs ht (by linarith) (e5.2 h2) (e6.2 h3), e5.2 h2, e6.2 h3⟩)
  · rcases le_total (u' / u) (t' / t) with h2 | h2
    · exact Or.inr (Or.inl ⟨key ht hu hs (by linarith) (e3.2 h2) (e4.2 h1), e3.2 h2, e4.2 h1⟩)
    · have h3 := h1.trans h2
      exact Or.inr (Or.inr ⟨key hu hs ht (by linarith) (e5.2 h3) (e6.2 h2), e5.2 h3, e6.2 h2⟩)
theorem exists_dtri {Y : Finset R2d} {z : R2d} (hz : z ∈ convexHull ℝ (Y : Set R2d)) (hg : Gen Y z) :
    ∃ T, DTri Y T ∧ z ∈ convexHull ℝ (T : Set R2d) := by
  classical
  set 𝒞 := (Y ×ˢ Y ×ˢ Y).filter (fun t => 0 < ori t.1 t.2.1 t.2.2 ∧ z ∈ convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R2d)) with h𝒞
  have hne : 𝒞.Nonempty := by
    obtain ⟨T, hT, ⟨a, b, c, h⟩, hzT⟩ := exists_triple hz hg
    refine ⟨(a, b, c), ?_⟩
    rw [h𝒞, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
    exact ⟨⟨hT h.ha, hT h.hb, hT h.hc⟩, h.2, by rw [← h.1]; exact hzT⟩
  obtain ⟨⟨a, b, c⟩, hm, hmin⟩ := 𝒞.exists_min_image (fun t => lift z t.1 t.2.1 t.2.2) hne
  rw [h𝒞, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at hm
  obtain ⟨⟨haY, hbY, hcY⟩, hD, hzT⟩ := hm
  simp only at haY hbY hcY hD hzT
  obtain ⟨T, hT⟩ := exists_triOf_of_ori hD
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos hD
  have hTY : T ⊆ Y := by
    intro t ht
    rcases hT.mem_iff.1 ht with rfl | rfl | rfl <;> assumption
  obtain ⟨O, r, hr, hO⟩ := hT.circum
  refine ⟨T, hT.dtri hTY hO ?_, by rw [hT.1]; exact hzT⟩
  intro y hy
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨z1, z2, z3⟩ := (mem_convexHull_tri hD).1 hzT
  have p1 : 0 < ori b c z := z2.lt_of_ne (hg.2 b hbY c hcY hbc).symm
  have p2 : 0 < ori c a z := z3.lt_of_ne (hg.2 c hcY a haY hca).symm
  have p3 : 0 < ori a b z := z1.lt_of_ne (hg.2 a haY b hbY hab).symm
  have hsum : 0 < ori b c y + ori c a y + ori a b y := by
    have := ori_sum a b c y
    linarith
  have hmem : ∀ u ∈ Y, ∀ v ∈ Y, 0 < ori y u v → z ∈ convexHull ℝ ({y, u, v} : Set R2d) → lift z a b c ≤ lift z y u v := by
    intro u hu v hv h1 h2
    refine hmin (y, u, v) ?_
    rw [h𝒞, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
    exact ⟨⟨hy, hu, hv⟩, h1, h2⟩
  rcases exists_best p1 p2 p3 hsum with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩
  · obtain ⟨k1, k2, k3⟩ := lift_improve hD (hO a hT.ha) (hO b hT.hb) (hO c hT.hc) hlt p1 q1 q2 q3
    exact absurd (hmem b hbY c hcY k1 k2) (not_le.2 k3)
  · obtain ⟨k1, k2, k3⟩ := lift_improve (a := b) (b := c) (c := a) (by rw [ori_rotate]; exact hD) (hO b hT.hb) (hO c hT.hc)
      (hO a hT.ha) hlt p2 q1 q2 q3
    rw [lift_rotate z a b c] at k3
    exact absurd (hmem c hcY a haY k1 k2) (not_le.2 k3)
  · obtain ⟨k1, k2, k3⟩ := lift_improve (a := c) (b := a) (c := b) (by rw [ori_rotate']; exact hD) (hO c hT.hc) (hO a hT.ha)
      (hO b hT.hb) hlt p3 q1 q2 q3
    rw [lift_rotate z b c a, lift_rotate z a b c] at k3
    exact absurd (hmem a haY b hbY k1 k2) (not_le.2 k3)
theorem inter_of_edge {S : Finset R2d} {B : Set R2d} {a b c x u : R2d} {m : ℝ} (hS : TriOf S a b c) (hm0 : 0 < m) (hm1 : m < 1)
    (hx : x = (1 - m) • a + m • b) (hB : Convex ℝ B) (hBi : (interior B).Nonempty) (hxB : x ∈ B) (huB : u ∈ B)
    (hu : 0 < ori a b u) : (interior (convexHull ℝ (S : Set R2d)) ∩ interior B).Nonempty := by
  have h1 : ori a b x = 0 := by rw [hx, ori_comb2 _ _ _ _ (by ring)]; simp
  have h2 : 0 < ori b c x := by
    rw [hx, ori_comb2 _ _ _ _ (by ring), ori_rotate, ori_left, mul_zero, add_zero]
    exact mul_pos (by linarith) hS.2
  have h3 : 0 < ori c a x := by
    rw [hx, ori_comb2 _ _ _ _ (by ring), ori_right, ori_rotate', mul_zero, zero_add]
    exact mul_pos hm0 hS.2
  obtain ⟨η, hη, hmv⟩ := exists_move ((isOpen_ori_pos b c).inter (isOpen_ori_pos c a)) (z := x) ⟨h2, h3⟩ (u - x)
  set t := min η 1 with ht
  have ht0 : 0 < t := lt_min hη one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  obtain ⟨k2, k3⟩ := hmv t (by rw [abs_of_pos ht0]; exact min_le_left _ _)
  refine interior_inter_of_mem hB hBi (w := x + t • (u - x)) (hS.mem_int.2 ⟨?_, k2, k3⟩) ?_
  · rw [ori_toward, h1, mul_zero, zero_add]
    exact mul_pos ht0 hu
  · have : x + t • (u - x) = (1 - t) • x + t • u := by module
    rw [this]
    exact hB hxB huB (by linarith) ht0.le (by ring)
theorem exists_cross {a b u v : R2d} (hu : 0 < ori a b u) (hv : ori a b v < 0) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ ori a b ((1 - l) • u + l • v) = 0 := by
  have hd : 0 < ori a b u - ori a b v := by linarith
  refine ⟨ori a b u / (ori a b u - ori a b v), by positivity, ?_, ?_⟩
  · rw [div_lt_one hd]
    linarith
  · rw [ori_comb2 _ _ _ _ (by ring)]
    field_simp
    ring
theorem inter_of_cross {S T : Finset R2d} {a b c a' b' c' O u v : R2d} {r : ℝ} (hS : TriOf S a b c) (hT : TriOf T a' b' c')
    (hSO : ∀ t ∈ S, dist t O = r) (hTO : ∀ t ∈ T, dist t O = r) (hu : u ∈ T) (hv : v ∈ T) (hu0 : 0 < ori a b u)
    (hv0 : ori a b v < 0) : (interior (convexHull ℝ (S : Set R2d)) ∩ interior (convexHull ℝ (T : Set R2d))).Nonempty := by
  obtain ⟨hab, -, -⟩ := ne_of_ori_pos hS.2
  obtain ⟨l, l0, l1, hl⟩ := exists_cross hu0 hv0
  have huv : u ≠ v := by
    rintro rfl
    linarith
  have hin := (chord_lt (m := l) huv (hTO u hu) (hTO v hv)).2 ⟨l0, l1⟩
  obtain ⟨m, hm⟩ := exists_param hab hl
  rw [hm] at hin
  obtain ⟨m0, m1⟩ := (chord_lt hab (hSO a hS.ha) (hSO b hS.hb)).1 hin
  have hsub := subset_convexHull ℝ (T : Set R2d)
  exact inter_of_edge hS m0 m1 hm (convex_convexHull ℝ _) hT.int_nonempty
    (convex_convexHull ℝ _ (hsub hu) (hsub hv) (by linarith) l0.le (by ring)) (hsub hu) hu0
theorem mem_cut {P : Finset R2d} {a b z O : R2d} {r : ℝ} [DecidablePred fun p => ori a b p ≤ 0] (hP : ∀ p ∈ P, dist p O = r)
    (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) (hz : z ∈ convexHull ℝ (P : Set R2d)) (hz0 : ori a b z < 0) :
    z ∈ convexHull ℝ ((P.filter fun p => ori a b p ≤ 0 : Finset R2d) : Set R2d) := by
  classical
  set P' := P.filter fun p => ori a b p ≤ 0 with hP'
  set Q := P.filter fun p => ¬ ori a b p ≤ 0 with hQ
  have hun : (P : Set R2d) = (P' : Set R2d) ∪ (Q : Set R2d) := by
    rw [← Finset.coe_union, Finset.filter_union_filter_not_eq]
  have haP' : a ∈ P' := by simp [hP', ha]
  have hbP' : b ∈ P' := by simp [hP', hb]
  have hr : 0 ≤ r := by rw [← hP a ha]; exact dist_nonneg
  rcases Q.eq_empty_or_nonempty with hQe | hQn
  · rw [hun, hQe, Finset.coe_empty, union_empty] at hz
    exact hz
  rw [hun, convexHull_union ⟨a, haP'⟩ (by exact_mod_cast hQn), mem_convexJoin] at hz
  obtain ⟨u, hu, v, hv, hzuv⟩ := hz
  have hu0 : ori a b u ≤ 0 := by
    refine convexHull_min ?_ (convex_ori_nonpos a b) hu
    intro x hx
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  have hv0 : 0 < ori a b v := by
    refine convexHull_min ?_ (convex_ori_pos a b) hv
    intro x hx
    exact not_le.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  rcases hu0.eq_or_lt with hu1 | hu1
  · exfalso
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hzuv
    rw [ori_comb2 _ _ _ _ hst, hu1] at hz0
    have := mul_nonneg ht hv0.le
    linarith
  obtain ⟨l, l0, l1, hl⟩ := exists_cross hv0 hu1
  set x := (1 - l) • v + l • u with hx
  have hball : ∀ p ∈ convexHull ℝ (P : Set R2d), dist p O ≤ r := by
    intro p hp
    have : convexHull ℝ (P : Set R2d) ⊆ Metric.closedBall O r :=
      convexHull_min (fun q hq => by rw [Metric.mem_closedBall]; exact (hP q hq).le) (convex_closedBall O r)
    exact this hp
  have hP'P : (P' : Set R2d) ⊆ P := by exact_mod_cast Finset.filter_subset _ _
  have hQP : (Q : Set R2d) ⊆ P := by exact_mod_cast Finset.filter_subset _ _
  have hxr : dist x O ≤ r := hball x (convex_convexHull ℝ _ (convexHull_mono hQP hv) (convexHull_mono hP'P hu) (by linarith) l0.le (by ring))
  obtain ⟨m, hm⟩ := exists_param hab hl
  have hxr2 : dist x O ^ 2 ≤ r ^ 2 := by gcongr
  rw [hm] at hxr2
  obtain ⟨m0, m1⟩ := (chord_le hab (hP a ha) (hP b hb)).1 hxr2
  have hsub := subset_convexHull ℝ (P' : Set R2d)
  have hxP' : x ∈ convexHull ℝ (P' : Set R2d) := by
    rw [hm]
    exact convex_convexHull ℝ _ (hsub haP') (hsub hbP') (by linarith) m0 (by ring)
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hzuv
  have hl1 : 0 < 1 - l := by linarith
  have e1 : (1 - l) * ori a b v + l * ori a b u = 0 := by rw [← ori_comb2 _ _ _ _ (by ring)]; exact hl
  rw [ori_comb2 _ _ _ _ hst] at hz0
  have htl : t ≤ 1 - l := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : s < l := by linarith
    have h2 := mul_pos (sub_pos.2 hlt) hv0
    have h3 := mul_pos_of_neg_of_neg (sub_neg.2 h1) hu1
    nlinarith
  have hv' : s • u + t • v = (s - t / (1 - l) * l) • u + (t / (1 - l)) • x := by
    rw [hx, smul_add, smul_smul, smul_smul, sub_smul, div_mul_cancel₀ _ hl1.ne']
    abel
  rw [hv']
  have hq1 : t / (1 - l) ≤ 1 := (div_le_one hl1).2 htl
  have hq0 : 0 ≤ t / (1 - l) := div_nonneg ht hl1.le
  have hq2 : s - t / (1 - l) * l + t / (1 - l) = 1 := by
    field_simp
    linear_combination (1 - l) * hst
  exact convex_convexHull ℝ _ hu hxP' (by linarith) hq0 hq2
theorem exists_tri_avoiding {O z : R2d} {r : ℝ} (P : Finset R2d) :
    (∀ p ∈ P, dist p O = r) → z ∈ convexHull ℝ (P : Set R2d) → Gen P z → ∀ 𝒮 : Finset (Finset R2d),
      (∀ S ∈ 𝒮, S ⊆ P ∧ ∃ a b c, TriOf S a b c) →
      (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T → Disjoint (interior (convexHull ℝ (S : Set R2d))) (interior (convexHull ℝ (T : Set R2d)))) →
      (∀ S ∈ 𝒮, z ∉ convexHull ℝ (S : Set R2d)) →
      ∃ T ⊆ P, (∃ a b c, TriOf T a b c) ∧ z ∈ convexHull ℝ (T : Set R2d) ∧
        ∀ S ∈ 𝒮, Disjoint (interior (convexHull ℝ (S : Set R2d))) (interior (convexHull ℝ (T : Set R2d))) := by
  classical
  induction P using Finset.strongInduction with
  | H P ih =>
  intro hP hz hg 𝒮 h𝒮 hdisj hz𝒮
  rcases 𝒮.eq_empty_or_nonempty with rfl | ⟨S, hS⟩
  · obtain ⟨T, h1, h2, h3⟩ := exists_triple hz hg
    exact ⟨T, h1, h2, h3, by simp⟩
  obtain ⟨hSP, a₀, b₀, c₀, hS0⟩ := h𝒮 S hS
  obtain ⟨a, b, c, hSabc, hz0⟩ : ∃ a b c, TriOf S a b c ∧ ori a b z < 0 := by
    have h1 := hz𝒮 S hS
    rw [hS0.mem_hull] at h1
    by_contra hcon
    push Not at hcon
    exact h1 ⟨hcon _ _ _ hS0, hcon _ _ _ hS0.rotate, hcon _ _ _ hS0.rotate.rotate⟩
  obtain ⟨hab, -, -⟩ := ne_of_ori_pos hSabc.2
  set P' := P.filter fun p => ori a b p ≤ 0 with hP'
  have hP'P : P' ⊆ P := Finset.filter_subset _ _
  have hcP' : c ∉ P' := by
    rw [hP', Finset.mem_filter, not_and, not_le]
    exact fun _ => hSabc.2
  have hss : P' ⊂ P := (Finset.ssubset_iff_of_subset hP'P).2 ⟨c, hSP hSabc.hc, hcP'⟩
  obtain ⟨T, hTP, ⟨a', b', c', hT⟩, hzT, hTd⟩ := ih P' hss (fun p hp => hP p (hP'P hp))
    (mem_cut hP (hSP hSabc.ha) (hSP hSabc.hb) hab hz hz0) (hg.mono hP'P) (𝒮.filter fun S => S ⊆ P')
    (fun S' hS' => ⟨(Finset.mem_filter.1 hS').2, (h𝒮 S' (Finset.mem_filter.1 hS').1).2⟩)
    (fun S' hS' T' hT' hne => hdisj S' (Finset.mem_filter.1 hS').1 T' (Finset.mem_filter.1 hT').1 hne)
    (fun S' hS' => hz𝒮 S' (Finset.mem_filter.1 hS').1)
  refine ⟨T, hTP.trans hP'P, ⟨a', b', c', hT⟩, hzT, fun S' hS' => ?_⟩
  by_cases hsub : S' ⊆ P'
  · exact hTd S' (Finset.mem_filter.2 ⟨hS', hsub⟩)
  obtain ⟨hS'P, a₁, b₁, c₁, hS1⟩ := h𝒮 S' hS'
  obtain ⟨u, huS', huP'⟩ := Finset.not_subset.1 hsub
  have hu0 : 0 < ori a b u := by
    rw [hP', Finset.mem_filter, not_and, not_le] at huP'
    exact huP' (hS'P huS')
  have hall : ∀ v ∈ S', 0 ≤ ori a b v := by
    intro v hv
    by_contra hlt
    rw [not_le] at hlt
    have hmeet := inter_of_cross hSabc hS1 (fun t ht => hP t (hSP ht)) (fun t ht => hP t (hS'P ht)) huS' hv hu0 hlt
    have hne : S ≠ S' := by
      rintro rfl
      rcases hSabc.mem_iff.1 hv with rfl | rfl | rfl
      · simp at hlt
      · simp at hlt
      · linarith [hSabc.2]
    exact Set.not_disjoint_iff_nonempty_inter.2 hmeet (hdisj S hS S' hS' hne)
  rw [Set.disjoint_left]
  intro w hw1 hw2
  have h1 : 0 < ori a b w := by
    refine ori_pos_of_mem_interior hab (fun q hq => ?_) hw1
    exact convexHull_min (fun v hv => hall v hv) (convex_ori_nonneg a b) hq
  have h2 : ori a b w ≤ 0 :=
    convexHull_min (fun v hv => (Finset.mem_filter.1 (hTP hv)).2) (convex_ori_nonpos a b) (interior_subset hw2)
  linarith
end
end E99Hoop
end

section -- E99Hoop.Interfaces.CountEnd
open scoped EuclideanGeometry Topology
open Real MeasureTheory
namespace E99Hoop
noncomputable section
theorem num_small {l y : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (h : 0.04974 * l ≤ 0.039059 * y) (hsq : y ^ 2 ≤ ((y / 2) ^ 2 + 1) * l ^ 2) : l = 0 := by
  have h1 : l ^ 2 ≤ 1 := pow_le_one₀ hl hl1
  have h2 : y ^ 2 * l ^ 2 ≤ y ^ 2 := mul_le_of_le_one_right (sq_nonneg y) h1
  have h3 : y ^ 2 ≤ 4 / 3 * l ^ 2 := by linarith [show ((y / 2) ^ 2 + 1) * l ^ 2 = y ^ 2 * l ^ 2 / 4 + l ^ 2 by ring]
  have h4 : (0.04974 * l) ^ 2 ≤ (0.039059 * y) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  have h5 : l ^ 2 ≤ 0 := by linarith [mul_pow (0.04974 : ℝ) l 2, mul_pow (0.039059 : ℝ) y 2, sq_nonneg l]
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h5 (sq_nonneg l))
theorem num_range {l y a u : ℝ} (hl : a ≤ l) (hu : l ≤ u) (hy : 0.04974 * l - 0.013258 ≤ 0.0210 * y) (hsq : y ^ 2 ≤ ((y / 2) ^ 2 + 1) * l ^ 2) (ha : 0 ≤ a)
    (h0 : 0 ≤ 0.04974 * a - 0.013258) (h1u : 0 ≤ 1 - u ^ 2 / 4)
    (hlt : 0.0210 ^ 2 * u ^ 2 < (0.04974 * a - 0.013258) ^ 2 * (1 - u ^ 2 / 4)) : False := by
  have h1 : l ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (ha.trans hl) hu 2
  have h2 : (0.04974 * a - 0.013258) ^ 2 ≤ (0.0210 * y) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
  have h3 : y ^ 2 * (1 - l ^ 2 / 4) ≤ l ^ 2 := by linarith [show ((y / 2) ^ 2 + 1) * l ^ 2 = y ^ 2 * l ^ 2 / 4 + l ^ 2 by ring]
  have h4 : (0.04974 * a - 0.013258) ^ 2 * (1 - u ^ 2 / 4) ≤ (0.0210 * y) ^ 2 * (1 - l ^ 2 / 4) :=
    mul_le_mul h2 (by linarith) h1u (sq_nonneg _)
  have h5 : (0.0210 * y) ^ 2 * (1 - l ^ 2 / 4) = 0.0210 ^ 2 * (y ^ 2 * (1 - l ^ 2 / 4)) := by ring
  have h6 : (0.0210 : ℝ) ^ 2 * (y ^ 2 * (1 - l ^ 2 / 4)) ≤ 0.0210 ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_left (h3.trans h1) (by norm_num)
  linarith
theorem num_large {l y : ℝ} (hl : 1 ≤ l) (hl1 : l ≤ 1.607) (h : 0.04974 * l - 0.013258 ≤ 0.0210 * y) (hsq : y ^ 2 ≤ ((y / 2) ^ 2 + 1) * l ^ 2) : False := by
  rcases le_total l 1.3 with h8 | h8
  · exact num_range hl h8 h hsq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total l 1.5 with h9 | h9
  · exact num_range h8 h9 h hsq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact num_range h9 hl1 h hsq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem level_le {g : ℝ → ℝ} (hg : Measurable g) {L : ℝ} (hL : ∀ x, |g x| ≤ L) {c c' : ℝ} (hcc : c ≤ c') {R : Set ℝ} (hR : R ⊆ circ) :
    ∫ α in R, max (g α - c) 0 ≤ (c' - c) * volume.real R + ∫ α in circ, max (g α - c') 0 := by
  have hfin : volume R ≠ ⊤ := ((measure_mono hR).trans_lt measure_Ioc_lt_top).ne
  have hb : ∀ d x, |max (g x - d) 0| ≤ L + |d| := fun d x => by
    have h0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self (g x), hL x, neg_abs_le d]) (by positivity)
  have hi : ∀ d, ∀ S ⊆ circ, IntegrableOn (fun α => max (g α - d) 0) S volume := fun d S hS =>
    integrableOn_bdd ((hg.sub_const d).max measurable_const) (hb d) hS
  have hc : IntegrableOn (fun _ => c' - c) R volume := integrableOn_const hfin
  have h1 : ∫ α in R, max (g α - c) 0 ≤ ∫ α in R, ((c' - c) + max (g α - c') 0) :=
    setIntegral_mono (hi c R hR) (hc.add (hi c' R hR)) fun α =>
      max_le (by linarith [le_max_left (g α - c') 0]) (by linarith [le_max_right (g α - c') 0])
  have h2 : ∫ α in R, ((c' - c) + max (g α - c') 0) = (c' - c) * volume.real R + ∫ α in R, max (g α - c') 0 := by
    rw [integral_add hc (hi c' R hR), setIntegral_const, smul_eq_mul, mul_comm]
  have h3 : ∫ α in R, max (g α - c') 0 ≤ ∫ α in circ, max (g α - c') 0 :=
    setIntegral_mono_set (hi c' circ subset_rfl) (Filter.Eventually.of_forall fun x => le_max_right _ _) (Filter.Eventually.of_forall fun _ hx => hR hx)
  linarith
namespace CountData
variable {b F : ℝ} {w : ℝ → ℝ} (D : CountData b F w)
def hat (b F : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := max b (min (w x) F)
theorem hat_meas (hw : Measurable w) : Measurable (hat b F w) := measurable_const.max (hw.min measurable_const)
theorem le_hat (x : ℝ) : b ≤ hat b F w x := le_max_left _ _
theorem hat_le (hbF : b ≤ F) (x : ℝ) : hat b F w x ≤ F := max_le hbF (min_le_right _ _)
theorem le_hat_add {f : ℝ} (x : ℝ) (h : w x ≤ f) : w x ≤ hat b F w x + max (f - F) 0 := by
  unfold hat
  rcases le_total (w x) F with h1 | h1
  · rw [min_eq_left h1]
    linarith [le_max_right b (w x), le_max_right (f - F) 0]
  · rw [min_eq_right h1]
    linarith [le_max_right b F, le_max_left (f - F) 0]
theorem keep_le (hbF : b ≤ F) (hw : Measurable w) {Lw : ℝ} (hwL : ∀ x, |w x| ≤ Lw) (hwp : Function.Periodic w (π / 3)) {f : ℝ → ℝ} (hf : Measurable f) {Lf : ℝ}
    (hfL : ∀ x, |f x| ≤ Lf) (hwf : ∀ᵐ x, w x ≤ f x) (i : D.ι) {S : Set ℝ} (hS : S = D.K i ∨ S = ∅) :
    b * D.lam ≤ √((π / 12 * (F - b)) ^ 2 + (F - b) ^ 2) * D.lam + ∫ α in circ \ S, max (f (α + D.t i) - F) 0 := by
  set g := hat b F w with hg
  have hgm : Measurable g := hat_meas hw
  have hgp : Function.Periodic g (π / 3) := fun x => by simp only [hg, hat, hwp x]
  have hgL : ∀ x, |g x| ≤ max |b| |F| := fun x => abs_le_max_abs_abs (le_hat x) (hat_le hbF x)
  have hmean := D.mean_le hbF hgm hgp le_hat (hat_le hbF)
  have hSm : MeasurableSet S := by rcases hS with rfl | rfl; exacts [D.K_meas i, MeasurableSet.empty]
  have hSK : S ⊆ D.K i := by rcases hS with rfl | rfl; exacts [subset_rfl, Set.empty_subset _]
  have h1 := D.floor
  have h2 := D.keep i S hSm hSK
  have hsa := D.hasSum_integral D.a_int
  have hAint : ∀ j, IntegrableOn (fun α => g (α + D.t j)) circ := fun j =>
    integrableOn_bdd (hgm.comp (measurable_add_const _)) (fun x => hgL _) subset_rfl
  have hsA : Summable fun j => ∫ α in D.K j ∩ circ, g (α + D.t j) := by
    refine Summable.of_norm_bounded (g := fun i => max |b| |F| * D.len i) (D.hasSum_len.summable.mul_left _) fun j => ?_
    have := D.integral_bdd_le (hgm.comp (measurable_add_const (D.t j))) (fun x => (abs_le.1 (hgL (x + D.t j))).1)
      (fun x => (abs_le.1 (hgL (x + D.t j))).2) j
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by rw [← neg_mul]; exact this.1, this.2⟩
  have hle : ∀ j, ∫ α in D.K j ∩ circ, g (α + D.t j) ≤ ∫ α in D.K j ∩ circ, D.a α := by
    intro j
    refine setIntegral_mono_on_ae ((hAint j).mono_set Set.inter_subset_right) (D.a_int.mono_set Set.inter_subset_right)
      ((D.K_meas j).inter measurableSet_Ioc) ?_
    filter_upwards [D.rim j] with α hα hm
    exact hα hm.1
  have h3 : (∑' j, ∫ α in D.K j ∩ circ, g (α + D.t j)) - (∫ α in circ ∩ S, g (α + D.t i)) ≤ (∫ α in circ, D.a α) - ∫ α in circ ∩ S, D.a α := by
    rcases hS with rfl | rfl
    · have h4 := (hsa.sub hsA.hasSum)
      have h5 := le_hasSum h4 i fun j _ => sub_nonneg.2 (hle j)
      rw [Set.inter_comm circ]
      linarith
    · have h4 := hasSum_le hle hsA.hasSum hsa
      simp only [Set.inter_empty, setIntegral_empty, sub_zero]
      exact h4
  have hwint : IntegrableOn (fun α => w (α + D.t i)) circ := integrableOn_bdd (hw.comp (measurable_add_const _)) (fun x => hwL _) subset_rfl
  have hfm : Measurable fun x => max (f x - F) 0 := (hf.sub_const F).max measurable_const
  have hfL' : ∀ x, |max (f x - F) 0| ≤ Lf + |F| := fun x => by
    have h0 : 0 ≤ Lf := (abs_nonneg _).trans (hfL 0)
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    linarith [le_abs_self (f x), hfL x, neg_abs_le F]
  have hfint : IntegrableOn (fun α => max (f (α + D.t i) - F) 0) circ := integrableOn_bdd (hfm.comp (measurable_add_const _)) (fun x => hfL' _) subset_rfl
  have h6 : ∫ α in circ \ S, w (α + D.t i) ≤ (∫ α in circ \ S, g (α + D.t i)) + ∫ α in circ \ S, max (f (α + D.t i) - F) 0 := by
    rw [← integral_add ((hAint i).mono_set Set.sdiff_subset) (hfint.mono_set Set.sdiff_subset)]
    refine setIntegral_mono_ae (hwint.mono_set Set.sdiff_subset) (((hAint i).mono_set Set.sdiff_subset).add (hfint.mono_set Set.sdiff_subset)) ?_
    have h7 := (measurePreserving_add_right volume (D.t i)).quasiMeasurePreserving.ae hwf
    filter_upwards [h7] with α hα
    exact le_hat_add _ hα
  have h8 := integral_inter_add_sdiff hSm (hAint i)
  have h9 : ∫ α in circ, g (α + D.t i) = ∫ α in circ, g α := by
    rw [integral_circ_shift hgm hgL hgp]
    have := integral_circ_shift hgm hgL hgp 0
    simp only [add_zero] at this
    exact this.symm
  linarith
theorem lam_eq_zero {w : ℝ → ℝ} (D : CountData 0.2044 0.3540 w) (hw : Measurable w) {Lw : ℝ} (hwL : ∀ x, |w x| ≤ Lw) (hwp : Function.Periodic w (π / 3))
    {f : ℝ → ℝ} (hf : Measurable f) (hfp : Function.Periodic f (π / 3)) (hwf : ∀ᵐ x, w x ≤ f x) (hf0 : ∀ x, 0 ≤ f x ∧ f x ≤ 0.393059)
    (h1 : (∫ x in Set.Ioc 0 (π / 3), max (f x - 0.3540) 0) ≤ 0.01272 * (π / 3))
    (h2 : (∫ x in Set.Ioc 0 (π / 3), max (f x - 0.3750) 0) ≤ 0.00211 * (π / 3)) : D.lam = 0 := by
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  have hlam := D.lam_nonneg
  have hfL : ∀ x, |f x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hf0 x).1], by linarith [(hf0 x).2]⟩
  have hκ : √((π / 12 * (0.3540 - 0.2044)) ^ 2 + (0.3540 - 0.2044) ^ 2) ≤ 0.15466 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  have hκ' := mul_le_mul_of_nonneg_right hκ hlam
  have key : ∀ (i : D.ι) {S : Set ℝ}, (S = D.K i ∨ S = ∅) → 0.04974 * D.lam ≤ ∫ α in circ \ S, max (f (α + D.t i) - 0.3540) 0 := by
    intro i S hS
    have := D.keep_le (by norm_num) hw hwL hwp hf hfL hwf i hS
    linarith
  have hm : ∀ c : ℝ, Measurable fun x => max (f x - c) 0 := fun c => (hf.sub_const c).max measurable_const
  have hb : ∀ c : ℝ, 0 ≤ c → ∀ x, |max (f x - c) 0| ≤ 1 := fun c hc x => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [(hf0 x).2]) zero_le_one
  have hp : ∀ c : ℝ, Function.Periodic (fun x => max (f x - c) 0) (π / 3) := fun c x => by simp only [hfp x]
  obtain ⟨α₀, i₀, -⟩ := D.K_cover.exists
  have h81 : 0.04974 * D.lam ≤ 6 * (0.01272 * (π / 3)) := by
    have h3 := key i₀ (Or.inr rfl)
    rw [Set.sdiff_empty, integral_circ_shift (hm _) (hb _ (by norm_num)) (hp _)] at h3
    linarith
  have hl1 : D.lam ≤ 1.607 := by nlinarith
  have hex : ∃ i, π ≤ D.len i := by
    by_contra hne
    push Not at hne
    have h3 := D.half_le fun i => (hne i).le
    have h4 : √((π / 2) ^ 2 + 1 ^ 2) ≤ 1.8622 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 hlam]
  obtain ⟨i, hi⟩ := hex
  have h83 := key i (Or.inl rfl)
  have h82 := D.rest_le i hi (by linarith)
  set y := 2 * π - D.len i with hy
  have hy0 : 0 ≤ y := sub_nonneg.2 (D.len_le i)
  have hvol : volume.real (circ \ D.K i) = y := by
    rw [Set.sdiff_eq, Set.inter_comm, D.len_compl i]
  have hfin : volume (circ \ D.K i) ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt measure_Ioc_lt_top).ne
  have hsq : y ^ 2 ≤ ((y / 2) ^ 2 + 1) * D.lam ^ 2 := by
    have h3 := mul_self_le_mul_self hy0 h82
    rw [show √((y / 2) ^ 2 + 1 ^ 2) * D.lam * (√((y / 2) ^ 2 + 1 ^ 2) * D.lam) = (√((y / 2) ^ 2 + 1 ^ 2) * √((y / 2) ^ 2 + 1 ^ 2)) * D.lam ^ 2 by ring,
      Real.mul_self_sqrt (by positivity)] at h3
    nlinarith
  have hlev : ∀ c c' : ℝ, c ≤ c' → 0 ≤ c' → ∫ α in circ \ D.K i, max (f (α + D.t i) - c) 0 ≤
      (c' - c) * y + 6 * ∫ x in Set.Ioc 0 (π / 3), max (f x - c') 0 := fun c c' hcc hc => by
    have h3 := level_le (g := fun α => f (α + D.t i)) (hf.comp (measurable_add_const _)) (fun x => hfL _) hcc (Set.sdiff_subset (s := circ) (t := D.K i))
    rwa [hvol, integral_circ_shift (hm c') (hb c' hc) (hp c')] at h3
  rcases le_total D.lam 1 with hle | hge
  ·
    have h3 := hlev 0.3540 0.393059 (by norm_num) (by norm_num)
    have h4 : ∫ x in Set.Ioc 0 (π / 3), max (f x - 0.393059) 0 = 0 := by
      simp_rw [fun x => max_eq_right (sub_nonpos.2 (hf0 x).2)]
      simp
    rw [h4] at h3
    exact num_small hlam hle (by linarith) hsq
  ·
    have h3 := hlev 0.3540 0.3750 (by norm_num) (by norm_num)
    exact (num_large hge hl1 (by linarith) hsq).elim
end CountData
end
end E99Hoop
end

section -- E99Hoop.Slim.S06.Count
open scoped EuclideanGeometry Topology
open Real MeasureTheory
namespace E99Hoop.Slim.S06
noncomputable section
theorem exists_stepFun_primitive {Z : Set ℝ} (hZ : MeasurableSet Z) (hper : ∀ x, x + 2 * π ∈ Z ↔ x ∈ Z) {z : ℝ} (hz : volume.real (Z ∩ circ) = z) (h1 : z ≤ π) :
    ∃ G : ℝ → ℝ, Function.Periodic G (2 * π) ∧ (∀ x, |G x| ≤ z / 2) ∧ (∀ x y, |G x - G y| ≤ |x - y|) ∧ ∀ᵐ x, HasDerivAt G (stepFun Z z x) x := by
  have hz0 : 0 ≤ z := hz ▸ measureReal_nonneg
  have hm := stepFun_meas (z := z) hZ
  have hL := abs_stepFun_le (Z := Z) hz0 h1
  have hp := stepFun_periodic (z := z) hper
  have h0 := integral_stepFun_period hZ hz h1
  have hω := abs_prim_sub_le_of_short hm hL Real.two_pi_pos hp h0 (abs_integral_stepFun_le hZ hper hz h1)
  obtain ⟨c, hc⟩ := exists_center hω
  refine ⟨fun x => prim (stepFun Z z) x - c, fun x => ?_, hc, fun x y => ?_, ?_⟩
  · simp only [prim_periodic hm hL hp h0 x]
  · have := abs_prim_sub_le hm hL x y
    rwa [one_mul, ← sub_sub_sub_cancel_right _ _ c] at this
  · filter_upwards [ae_hasDerivAt_prim hm hL] with x hx using hx.sub_const c
structure CountData (b θ : ℝ) (v : ℝ → ℝ) where
  ι : Type
  countable : Countable ι
  K : ι → Set ℝ
  K_meas : ∀ i, MeasurableSet (K i)
  K_per : ∀ i x, x + 2 * π ∈ K i ↔ x ∈ K i
  K_disj : Pairwise (Function.onFun Disjoint K)
  K_cover : ∀ᵐ α, ∃ i, α ∈ K i
  t : ι → ℝ
  a : ℝ → ℝ
  a_int : IntegrableOn a circ
  lam : ℝ
  lam_nonneg : 0 ≤ lam
  mass : ℝ
  floor : b * lam + (∫ α in circ, a α) ≤ mass
  keep : ∀ (i : ι) (S : Set ℝ), MeasurableSet S → S ⊆ K i → mass ≤ (∫ α in circ ∩ S, a α) + ∫ α in circ \ S, v (α + t i)
  rim : ∀ i, ∀ᵐ α, α ∈ K i → θ * v (α + t i) ≤ a α
  flux : ∀ (ψ : ι → R2d → ℝ) (Λ κ : NNReal), (∀ i, LipschitzWith Λ (ψ i)) → (∀ i j, LipschitzWith κ (fun z => ψ i z - ψ j z)) →
    ∑' i, ∫ α in K i ∩ circ, deriv (fun s => ψ i (e s)) α ≤ κ * lam
namespace CountData
variable {b θ : ℝ} {v : ℝ → ℝ} (D : CountData b θ v)
instance : Countable D.ι := D.countable
theorem iUnion_ae : (⋃ i, D.K i ∩ circ) =ᵐ[volume] circ := by
  filter_upwards [D.K_cover] with α hα
  obtain ⟨i, hi⟩ := hα
  change α ∈ (⋃ i, D.K i ∩ circ) ↔ α ∈ circ
  rw [Set.mem_iUnion]
  exact ⟨fun ⟨j, hj⟩ => hj.2, fun h => ⟨i, hi, h⟩⟩
theorem hasSum_integral {g : ℝ → ℝ} (hg : IntegrableOn g circ) : HasSum (fun i => ∫ α in D.K i ∩ circ, g α) (∫ α in circ, g α) := by
  have h := hasSum_integral_iUnion (μ := volume) (f := g) (s := fun i => D.K i ∩ circ) (fun i => (D.K_meas i).inter measurableSet_Ioc)
    (fun i j hij => (D.K_disj hij).mono Set.inter_subset_left Set.inter_subset_left)
    (hg.mono_set (Set.iUnion_subset fun i => Set.inter_subset_right))
  rwa [setIntegral_congr_set D.iUnion_ae] at h
def len (i : D.ι) : ℝ := volume.real (D.K i ∩ circ)
theorem hasSum_len : HasSum D.len (2 * π) := by
  have h := D.hasSum_integral (g := fun _ => (1 : ℝ)) (integrableOn_const measure_Ioc_lt_top.ne)
  have hπ := Real.pi_pos
  simp only [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (show (0 : ℝ) ≤ 2 * π by positivity), sub_zero] at h
  exact h
theorem len_nonneg (i : D.ι) : 0 ≤ D.len i := measureReal_nonneg
theorem len_le (i : D.ι) : D.len i ≤ 2 * π := by
  have hπ := Real.pi_pos
  have := measureReal_mono (μ := volume) (Set.inter_subset_right (s := D.K i) (t := circ)) measure_Ioc_lt_top.ne
  rwa [Real.volume_real_Ioc_of_le (by positivity), sub_zero] at this
theorem len_compl (i : D.ι) : volume.real ((D.K i)ᶜ ∩ circ) = 2 * π - D.len i := by
  have hπ := Real.pi_pos
  have h := measureReal_sdiff_add_inter (μ := volume) (s := circ) (D.K_meas i) measure_Ioc_lt_top.ne
  rw [Real.volume_real_Ioc_of_le (by positivity), sub_zero] at h
  rw [Set.inter_comm, ← Set.sdiff_eq, len, Set.inter_comm (D.K i)]
  linarith
theorem integral_bdd_le {g : ℝ → ℝ} (hm : Measurable g) {c₀ L : ℝ} (h0 : ∀ x, c₀ ≤ g x) (hL : ∀ x, g x ≤ L) (i : D.ι) :
    c₀ * D.len i ≤ ∫ α in D.K i ∩ circ, g α ∧ (∫ α in D.K i ∩ circ, g α) ≤ L * D.len i := by
  have hi : IntegrableOn g (D.K i ∩ circ) :=
    integrableOn_bdd hm (fun x => abs_le_max_abs_abs (h0 x) (hL x)) Set.inter_subset_right
  have hfin : volume (D.K i ∩ circ) ≠ ⊤ := ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  have hc : ∀ c : ℝ, ∫ _ in D.K i ∩ circ, c = c * D.len i := fun c => by rw [setIntegral_const, smul_eq_mul, mul_comm, len]
  constructor
  · rw [← hc]
    exact setIntegral_mono (integrableOn_const hfin) hi h0
  · rw [← hc]
    exact setIntegral_mono hi (integrableOn_const hfin) hL
theorem flux_cone (G : D.ι → ℝ → ℝ) {ω₀ L₀ ω L : ℝ} (hL₀ : 0 ≤ L₀) (hL : 0 ≤ L) (hper : ∀ i, Function.Periodic (G i) (2 * π))
    (h1 : ∀ i x, |G i x| ≤ ω₀) (h2 : ∀ i x y, |G i x - G i y| ≤ L₀ * |x - y|) (h3 : ∀ i j x, |G i x - G j x| ≤ ω)
    (h4 : ∀ i j x y, |(G i x - G j x) - (G i y - G j y)| ≤ L * |x - y|) :
    ∑' i, ∫ α in D.K i ∩ circ, deriv (G i) α ≤ √(ω ^ 2 + L ^ 2) * D.lam := by
  have h := D.flux (fun i => cone (G i)) (√(ω₀ ^ 2 + L₀ ^ 2)).toNNReal (√(ω ^ 2 + L ^ 2)).toNNReal
    (fun i => lipschitz_cone (hper i) (h1 i) (h2 i) hL₀) (fun i j => by
      have := lipschitz_cone (G := fun x => G i x - G j x) (fun x => by simp only [hper i x, hper j x]) (h3 i j) (h4 i j) hL
      rwa [show cone (fun x => G i x - G j x) = fun z => cone (G i) z - cone (G j) z from funext fun z => cone_sub _ _ z] at this)
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at h
  have he : ∀ i, (fun s => cone (G i) (e s)) = G i := fun i => funext fun s => cone_e (hper i) s
  simpa only [he] using h
theorem summable_v (hv : Measurable v) (h0 : ∀ x, 0 ≤ v x) {V : ℝ} (h1 : ∀ x, v x ≤ V) : Summable fun i => ∫ α in D.K i ∩ circ, v (α + D.t i) := by
  refine Summable.of_norm_bounded (g := fun i => V * D.len i) (D.hasSum_len.summable.mul_left _) fun i => ?_
  have : 0 * D.len i ≤ ∫ α in D.K i ∩ circ, v (α + D.t i) ∧ (∫ α in D.K i ∩ circ, v (α + D.t i)) ≤ V * D.len i :=
    D.integral_bdd_le (hv.comp (measurable_add_const (D.t i))) (fun x => h0 _) (fun x => h1 _) i
  rw [zero_mul] at this
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2
def half (i : D.ι) : ℝ := min (D.len i) (2 * π - D.len i)
theorem half_nonneg (i : D.ι) : 0 ≤ D.half i := le_min (D.len_nonneg i) (sub_nonneg.2 (D.len_le i))
theorem summable_half : Summable D.half := Summable.of_nonneg_of_le D.half_nonneg (fun _ => min_le_left _ _) D.hasSum_len.summable
theorem fin_vol (i : D.ι) : volume (D.K i ∩ circ) ≠ ⊤ := ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
theorem exists_step (i : D.ι) : ∃ G g : ℝ → ℝ, Function.Periodic G (2 * π) ∧ (∀ x, |G x| ≤ D.half i / 2) ∧ (∀ x y, |G x - G y| ≤ |x - y|) ∧
    (∀ᵐ x, HasDerivAt G (g x) x) ∧ ∃ c, (∀ x ∈ D.K i, g x = c) ∧ c * D.len i = D.half i := by
  have hπ := Real.pi_pos
  rcases le_total (D.len i) π with h | h
  · obtain ⟨G, h1, h2, h3, h4⟩ := exists_stepFun_primitive (D.K_meas i) (D.K_per i) (z := D.len i) rfl h
    have hh : D.half i = D.len i := min_eq_left (by linarith)
    refine ⟨G, _, h1, fun x => by rw [hh]; exact h2 x, h3, h4, 1, fun x hx => if_pos hx, by rw [hh, one_mul]⟩
  · obtain ⟨G, h1, h2, h3, h4⟩ := exists_stepFun_primitive (D.K_meas i).compl (fun x => not_congr (D.K_per i x)) (D.len_compl i) (by linarith)
    have hh : D.half i = 2 * π - D.len i := min_eq_right (by linarith)
    refine ⟨fun x => -G x, fun x => -stepFun (D.K i)ᶜ (2 * π - D.len i) x, fun x => by simp only [h1 x], fun x => by rw [hh, abs_neg]; exact h2 x,
      fun x y => by rw [neg_sub_neg, abs_sub_comm]; exact h3 x y, h4.mono fun x hx => hx.neg, (2 * π - D.len i) / D.len i, fun x hx => ?_, ?_⟩
    · show -stepFun (D.K i)ᶜ (2 * π - D.len i) x = _
      rw [stepFun, if_neg (fun hx' => hx' hx), neg_neg, sub_sub_cancel]
    · rw [hh, div_mul_cancel₀ _ (by linarith)]
theorem abs_integral_mean_le {v : ℝ → ℝ} (hm : Measurable v) {V P z : ℝ} (h0 : ∀ x, 0 ≤ v x) (h1 : ∀ x, v x ≤ V) (hp : Function.Periodic v P) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hz : ∫ u in (0 : ℝ)..P, v u = P * (z * V)) (s t : ℝ) (hst : s ≤ t) (hts : t ≤ s + P) : |∫ u in s..t, (z * V - v u)| ≤ P * (z * (1 - z) * V) := by
  have hL : ∀ x, |v x| ≤ V := fun x => abs_le.2 ⟨by linarith [h0 x, h1 x], h1 x⟩
  have e1 := integral_split hm hL hp s t
  have b1 := integral_bounds hm h0 h1 hst
  have b2 := integral_bounds hm h0 h1 hts
  rw [hz] at e1
  rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_of_bdd hm hL s t), intervalIntegral.integral_const, smul_eq_mul]
  have k1 := mul_nonneg hz0 (sub_nonneg.2 b1.2)
  have k2 := mul_nonneg hz0 (sub_nonneg.2 b2.2)
  have k3 := mul_nonneg (sub_nonneg.2 hz1) (show 0 ≤ ∫ u in s..t, v u by linarith [b1.1])
  have k4 := mul_nonneg (sub_nonneg.2 hz1) (show 0 ≤ ∫ u in t..(s + P), v u by linarith [b2.1])
  rw [show ∫ u in t..(s + P), v u = P * (z * V) - ∫ u in s..t, v u by linarith] at k2 k4
  rw [abs_le]
  constructor <;> nlinarith
theorem mix (hv : Measurable v) (h0 : ∀ x, 0 ≤ v x) {V : ℝ} (h1 : ∀ x, v x ≤ V) (hp : Function.Periodic v (π / 3)) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hz : ∫ u in (0 : ℝ)..(π / 3), v u = π / 3 * (z * V)) {q r m : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hm : ∀ i, D.half i ≤ m) :
    q * (2 * π * (z * V) - ∑' i, ∫ α in D.K i ∩ circ, v (α + D.t i)) + r * ∑' i, D.half i ≤
      √((q * (π / 3 * (z * (1 - z) * V)) + r * m) ^ 2 + (q * V + 2 * r) ^ 2) * D.lam := by
  have hπ := Real.pi_pos
  have hV : 0 ≤ V := (h0 0).trans (h1 0)
  choose G g hG1 hG2 hG3 hG4 c hc1 hc2 using D.exists_step
  have hvL : ∀ x, |v x| ≤ V := fun x => abs_le.2 ⟨by linarith [h0 x, h1 x], h1 x⟩
  have hzV0 : 0 ≤ z * V := mul_nonneg hz0 hV
  have hzV : z * V ≤ V := mul_le_of_le_one_left hV hz1
  set p : ℝ → ℝ := fun x => z * V - v x with hpdef
  have hpm : Measurable p := measurable_const.sub hv
  have hpL : ∀ x, |p x| ≤ V := fun x => abs_le.2 ⟨by simp only [hpdef]; linarith [h1 x], by simp only [hpdef]; linarith [h0 x]⟩
  have hpp : Function.Periodic p (π / 3) := fun x => by simp only [hpdef, hp x]
  have hp0 : ∫ u in (0 : ℝ)..(π / 3), p u = 0 := by
    simp only [hpdef]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_of_bdd hv hvL _ _), hz, intervalIntegral.integral_const, smul_eq_mul]
    ring
  set ω := π / 3 * (z * (1 - z) * V) with hωdef
  have hω : ∀ x y, |prim p x - prim p y| ≤ ω :=
    abs_prim_sub_le_of_short hpm hpL (by positivity) hpp hp0 fun s t hst hts => abs_integral_mean_le hv h0 h1 hp hz0 hz1 hz s t hst hts
  have hPer : Function.Periodic (prim p) (2 * π) := by
    have := (prim_periodic hpm hpL hpp hp0).nat_mul 6
    rwa [show ((6 : ℕ) : ℝ) * (π / 3) = 2 * π by push_cast; ring] at this
  have hp0' : prim p 0 = 0 := by simp [prim]
  have hqa : ∀ x : ℝ, |q * x| = q * |x| := fun x => by rw [abs_mul, abs_of_nonneg hq]
  have hra : ∀ x : ℝ, |r * x| = r * |x| := fun x => by rw [abs_mul, abs_of_nonneg hr]
  have hGm : ∀ i x, |G i x| ≤ m / 2 := fun i x => (hG2 i x).trans (by linarith [hm i])
  have hm0 : ∀ i : D.ι, 0 ≤ m := fun i => (D.half_nonneg i).trans (hm i)
  have key := D.flux_cone (fun i x => q * prim p (x + D.t i) + r * G i x) (ω₀ := q * ω + r * m) (L₀ := q * V + 2 * r) (ω := q * ω + r * m) (L := q * V + 2 * r)
    (by positivity) (by positivity)
    (fun i x => by
      show q * prim p (x + 2 * π + D.t i) + r * G i (x + 2 * π) = q * prim p (x + D.t i) + r * G i x
      rw [add_right_comm, hPer, hG1])
    (fun i x => by
      have k1 := hω (x + D.t i) 0
      rw [hp0', sub_zero] at k1
      refine (abs_add_le _ _).trans ?_
      rw [hqa, hra]
      exact add_le_add (mul_le_mul_of_nonneg_left k1 hq) (mul_le_mul_of_nonneg_left ((hGm i x).trans (by linarith [hm0 i])) hr))
    (fun i x y => by
      have k1 := abs_prim_sub_le hpm hpL (x + D.t i) (y + D.t i)
      rw [add_sub_add_right_eq_sub] at k1
      rw [show q * prim p (x + D.t i) + r * G i x - (q * prim p (y + D.t i) + r * G i y) = q * (prim p (x + D.t i) - prim p (y + D.t i)) + r * (G i x - G i y) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [hqa, hra]
      have k2 := mul_le_mul_of_nonneg_left k1 hq
      have k3 := mul_le_mul_of_nonneg_left (hG3 i x y) hr
      have k4 := mul_nonneg hr (abs_nonneg (x - y))
      linarith)
    (fun i j x => by
      rw [show q * prim p (x + D.t i) + r * G i x - (q * prim p (x + D.t j) + r * G j x) = q * (prim p (x + D.t i) - prim p (x + D.t j)) + r * (G i x - G j x) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [hqa, hra]
      exact add_le_add (mul_le_mul_of_nonneg_left (hω _ _) hq) (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hGm i x, hGm j x])) hr))
    (fun i j x y => by
      have hs : ∀ c : ℝ, prim p (x + c) - prim p (y + c) = ∫ u in y..x, p (u + c) := fun c => by
        rw [prim_sub hpm hpL, intervalIntegral.integral_comp_add_right (fun u => p u) c]
      have hi : ∀ c : ℝ, IntervalIntegrable (fun u => p (u + c)) volume y x := fun c => ii_of_bdd (hpm.comp (measurable_add_const c)) (fun u => hpL _) y x
      have k1 : |(prim p (x + D.t i) - prim p (y + D.t i)) - (prim p (x + D.t j) - prim p (y + D.t j))| ≤ V * |x - y| := by
        rw [hs, hs, ← intervalIntegral.integral_sub (hi _) (hi _), ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
        rw [Real.norm_eq_abs, abs_le]
        simp only [hpdef]
        constructor <;> linarith [h0 (u + D.t i), h1 (u + D.t i), h0 (u + D.t j), h1 (u + D.t j)]
      rw [show q * prim p (x + D.t i) + r * G i x - (q * prim p (x + D.t j) + r * G j x) - (q * prim p (y + D.t i) + r * G i y - (q * prim p (y + D.t j) + r * G j y)) =
        q * ((prim p (x + D.t i) - prim p (y + D.t i)) - (prim p (x + D.t j) - prim p (y + D.t j))) + r * ((G i x - G i y) - (G j x - G j y)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [hqa, hra]
      have k2 := mul_le_mul_of_nonneg_left k1 hq
      have k3 := mul_le_mul_of_nonneg_left ((abs_sub (G i x - G i y) (G j x - G j y)).trans (add_le_add (hG3 i x y) (hG3 j x y))) hr
      linarith)
  refine le_trans (le_of_eq ?_) key
  have hderiv : ∀ i, ∫ α in D.K i ∩ circ, deriv (fun x => q * prim p (x + D.t i) + r * G i x) α =
      q * (z * V * D.len i - ∫ α in D.K i ∩ circ, v (α + D.t i)) + r * D.half i := by
    intro i
    have h3 : ∀ᵐ α ∂(volume.restrict (D.K i ∩ circ)), deriv (fun x => q * prim p (x + D.t i) + r * G i x) α = q * (z * V - v (α + D.t i)) + r * c i := by
      have h4 := (measurePreserving_add_right volume (D.t i)).quasiMeasurePreserving.ae (ae_hasDerivAt_prim hpm hpL)
      filter_upwards [ae_restrict_of_ae h4, ae_restrict_of_ae (hG4 i), ae_restrict_mem ((D.K_meas i).inter measurableSet_Ioc)] with α k1 k2 k3
      rw [(((k1.comp_add_const α (D.t i)).const_mul q).fun_add (k2.const_mul r)).deriv, hc1 i α k3.1]
    rw [integral_congr_ae h3]
    have i1 : IntegrableOn (fun _ => z * V) (D.K i ∩ circ) volume := integrableOn_const (D.fin_vol i)
    have i2 : IntegrableOn (fun α => v (α + D.t i)) (D.K i ∩ circ) volume := integrableOn_bdd (hv.comp (measurable_add_const _)) (fun x => hvL _) Set.inter_subset_right
    have i3 : IntegrableOn (fun _ => r * c i) (D.K i ∩ circ) volume := integrableOn_const (D.fin_vol i)
    have i4 : IntegrableOn (fun α => q * (z * V - v (α + D.t i))) (D.K i ∩ circ) volume := (i1.sub i2).const_mul q
    rw [integral_add i4 i3, integral_const_mul, integral_sub i1 i2, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, ← hc2 i, len]
    ring
  simp_rw [hderiv]
  have hsA : Summable fun i => ∫ α in D.K i ∩ circ, v (α + D.t i) := D.summable_v hv h0 h1
  have hsH : Summable D.half := D.summable_half
  rw [Summable.tsum_add (((D.hasSum_len.summable.mul_left _).sub hsA).mul_left q) (hsH.mul_left r), tsum_mul_left, tsum_mul_left,
    (D.hasSum_len.summable.mul_left (z * V)).tsum_sub hsA, tsum_mul_left, D.hasSum_len.tsum_eq]
  ring
theorem one_class (hv : Measurable v) (h0 : ∀ x, 0 ≤ v x) {V ρ : ℝ} (h1 : ∀ x, v x ≤ V) (hp : Function.Periodic v (π / 3)) (hV : 0 < V) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hnum : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → (3.1416 * (z * (θ * (1 - z) / 3 + (1 - θ)))) ^ 2 + (θ + 2 * ((1 - θ) * z)) ^ 2 ≤ ρ ^ 2 ∧
      (3.1416 * (θ * (z * (1 - z)) / 3 + (1 - θ) / 2)) ^ 2 + 1 ≤ ρ ^ 2) (hρ0 : 0 ≤ ρ) (hρ : ρ * V < b) : ∃ i, D.len i = 2 * π := by
  classical
  have hπ := Real.pi_pos
  have hπ2 := Real.pi_lt_d4
  have hvL : ∀ x, |v x| ≤ V := fun x => abs_le.2 ⟨by linarith [h0 x, h1 x], h1 x⟩
  have hlam := D.lam_nonneg
  have hvi : ∀ i, IntegrableOn (fun α => v (α + D.t i)) circ volume := fun i => integrableOn_bdd (hv.comp (measurable_add_const _)) (fun x => hvL _) subset_rfl
  have hP : (0 : ℝ) < π / 3 := by positivity
  obtain ⟨z, hz⟩ : ∃ z, z = (∫ u in (0 : ℝ)..(π / 3), v u) / (π / 3 * V) := ⟨_, rfl⟩
  have hz' : ∫ u in (0 : ℝ)..(π / 3), v u = π / 3 * (z * V) := by rw [hz]; field_simp
  have hb := integral_bounds hv h0 h1 hP.le
  have hz0 : 0 ≤ z := by
    rw [hz]
    exact div_nonneg (by linarith [hb.1]) (by positivity)
  have hz1 : z ≤ 1 := by
    rw [hz, div_le_one (by positivity)]
    linarith [hb.2]
  obtain ⟨nA, nB⟩ := hnum z hz0 hz1
  have hcirc : ∀ i, ∫ α in circ, v (α + D.t i) = 2 * π * (z * V) := fun i => by
    rw [integral_circ_shift hv hvL hp, ← intervalIntegral.integral_of_le hP.le, hz']
    ring
  have hroot : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ∀ x' y' : ℝ, x ≤ x' * V → y ≤ y' * V → x' ^ 2 + y' ^ 2 ≤ ρ ^ 2 → √(x ^ 2 + y ^ 2) * D.lam ≤ ρ * V * D.lam := by
    intro x y hx hy x' y' h2 h3 h4
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) hlam
    calc x ^ 2 + y ^ 2 ≤ (x' * V) ^ 2 + (y' * V) ^ 2 := add_le_add (pow_le_pow_left₀ hx h2 2) (pow_le_pow_left₀ hy h3 2)
      _ = (x' ^ 2 + y' ^ 2) * V ^ 2 := by ring
      _ ≤ ρ ^ 2 * V ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg V)
      _ = (ρ * V) ^ 2 := by ring
  have hzero : b * D.lam ≤ ρ * V * D.lam → D.lam = 0 := fun h => by
    by_contra hne
    exact absurd (le_of_mul_le_mul_right h (lt_of_le_of_ne hlam (Ne.symm hne))) (not_le.2 hρ)
  have hsa := D.hasSum_integral D.a_int
  have hsv := D.summable_v hv h0 h1
  have hle : ∀ j, θ * ∫ α in D.K j ∩ circ, v (α + D.t j) ≤ ∫ α in D.K j ∩ circ, D.a α := by
    intro j
    rw [← integral_const_mul]
    refine setIntegral_mono_on_ae (((hvi j).mono_set Set.inter_subset_right).const_mul θ)
      (D.a_int.mono_set Set.inter_subset_right) ((D.K_meas j).inter measurableSet_Ioc) ?_
    filter_upwards [D.rim j] with α hα hm
    exact hα hm.1
  have hfl := D.floor
  obtain ⟨α₀, i₀, -⟩ := D.K_cover.exists
  have hmix := fun {q r m : ℝ} => D.mix hv h0 h1 hp hz0 hz1 hz' (q := q) (r := r) (m := m)
  have hzz : 0 ≤ z * (1 - z) := mul_nonneg hz0 (sub_nonneg.2 hz1)
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.2 hθ1
  have hω0 : 0 ≤ θ * (π / 3 * (z * (1 - z) * V)) := mul_nonneg hθ0 (mul_nonneg hP.le (mul_nonneg hzz hV.le))
  by_cases hbig : ∃ i, π ≤ D.len i
  ·
    obtain ⟨i, hi⟩ := hbig
    obtain ⟨y, hy⟩ : ∃ y, y = 2 * π - D.len i := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by rw [hy]; exact sub_nonneg.2 (D.len_le i)
    have hyπ : y ≤ π := by linarith
    have hlen : ∀ j, j ≠ i → D.len j ≤ y := fun j hj => by
      have := sum_le_hasSum {i, j} (fun k _ => D.len_nonneg k) D.hasSum_len
      rw [Finset.sum_pair hj.symm] at this
      linarith
    have hhalf : ∀ j, D.half j = D.len j - if j = i then D.len i - y else 0 := fun j => by
      by_cases hj : j = i
      · rw [hj, if_pos rfl, sub_sub_cancel, half, ← hy, min_eq_right (by linarith)]
      · have := hlen j hj
        rw [if_neg hj, sub_zero, half, min_eq_left (by linarith)]
    have hsum : ∑' j, D.half j = 2 * y := by
      simp_rw [hhalf]
      rw [(D.hasSum_len.sub (hasSum_ite_eq i (D.len i - y))).tsum_eq]
      linarith
    have hm : ∀ j, D.half j ≤ y := fun j => by
      by_cases hj : j = i
      · rw [hj, half, ← hy]
        exact min_le_right _ _
      · exact (min_le_left _ _).trans (hlen j hj)
    have k1 := D.keep i (D.K i) (D.K_meas i) subset_rfl
    have k2 := integral_inter_add_sdiff (D.K_meas i) (hvi i)
    have k3 := le_hasSum (hsa.sub (hsv.hasSum.mul_left θ)) i fun j _ => sub_nonneg.2 (hle j)
    have k4 : ∫ α in circ \ D.K i, v (α + D.t i) ≤ V * y := by
      have hfin : volume (circ \ D.K i) ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt measure_Ioc_lt_top).ne
      have := setIntegral_mono ((hvi i).mono_set (Set.sdiff_subset (s := circ) (t := D.K i)))
        (integrableOn_const (C := V) hfin) fun α => h1 _
      have hr : volume.real (circ \ D.K i) = y := by rw [Set.sdiff_eq, Set.inter_comm, D.len_compl i, ← hy]
      rwa [setIntegral_const, smul_eq_mul, hr, mul_comm] at this
    rw [hcirc] at k2
    rw [Set.inter_comm circ] at k1 k2
    have r0 : 0 ≤ (1 - θ) * V / 2 := div_nonneg (mul_nonneg hθ' hV.le) zero_le_two
    have k5 := hmix hθ0 r0 hm
    rw [hsum] at k5
    have k6 := hroot (θ * (π / 3 * (z * (1 - z) * V)) + (1 - θ) * V / 2 * y) (θ * V + 2 * ((1 - θ) * V / 2)) (add_nonneg hω0 (mul_nonneg r0 hy0))
      (add_nonneg (mul_nonneg hθ0 hV.le) (mul_nonneg zero_le_two r0)) (3.1416 * (θ * (z * (1 - z)) / 3 + (1 - θ) / 2)) 1 (by
      have a1 : θ * (z * (1 - z)) * V * π ≤ θ * (z * (1 - z)) * V * 3.1416 := mul_le_mul_of_nonneg_left hπ2.le (mul_nonneg (mul_nonneg hθ0 hzz) hV.le)
      have a2 : (1 - θ) * V * y ≤ (1 - θ) * V * 3.1416 := mul_le_mul_of_nonneg_left (hyπ.trans hπ2.le) (mul_nonneg hθ' hV.le)
      linarith) (by linarith) (by rw [one_pow]; exact nB)
    have k7 := mul_le_mul_of_nonneg_left k4 hθ'
    have k9 := congrArg (fun x => θ * x) k2
    simp only [mul_add] at k9
    have hl0 := hzero (by linarith)
    have k8 := hmix (q := 0) le_rfl zero_le_one hm
    rw [hsum, hl0, mul_zero] at k8
    exact ⟨i, by linarith⟩
  ·
    push Not at hbig
    exfalso
    have hhalf : ∀ j, D.half j = D.len j := fun j => min_eq_left (by linarith [hbig j])
    have hsum : ∑' j, D.half j = 2 * π := by
      simp_rw [hhalf]
      exact D.hasSum_len.tsum_eq
    have hm : ∀ j, D.half j ≤ π := fun j => by rw [hhalf]; exact (hbig j).le
    have k1 := D.keep i₀ ∅ MeasurableSet.empty (Set.empty_subset _)
    rw [Set.inter_empty, setIntegral_empty, Set.sdiff_empty, hcirc] at k1
    have k3 := hasSum_le hle (hsv.hasSum.mul_left θ) hsa
    have r0 : 0 ≤ (1 - θ) * (z * V) := mul_nonneg hθ' (mul_nonneg hz0 hV.le)
    have k5 := hmix hθ0 r0 hm
    rw [hsum] at k5
    have k6 := hroot (θ * (π / 3 * (z * (1 - z) * V)) + (1 - θ) * (z * V) * π) (θ * V + 2 * ((1 - θ) * (z * V))) (add_nonneg hω0 (mul_nonneg r0 hπ.le))
      (add_nonneg (mul_nonneg hθ0 hV.le) (mul_nonneg zero_le_two r0)) (3.1416 * (z * (θ * (1 - z) / 3 + (1 - θ)))) (θ + 2 * ((1 - θ) * z)) (by
      have a1 : (θ * (z * (1 - z)) / 3 + (1 - θ) * z) * V * π ≤ (θ * (z * (1 - z)) / 3 + (1 - θ) * z) * V * 3.1416 :=
        mul_le_mul_of_nonneg_left hπ2.le (mul_nonneg (add_nonneg (div_nonneg (mul_nonneg hθ0 hzz) (by norm_num)) (mul_nonneg hθ' hz0)) hV.le)
      linarith) (le_of_eq (by ring)) nA
    have hl0 := hzero (by linarith)
    have k8 := hmix (q := 0) le_rfl zero_le_one hm
    rw [hsum, hl0, mul_zero] at k8
    linarith
end CountData
end
end E99Hoop.Slim.S06
end

section -- E99Hoop.Lattice.Statements
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Lat
noncomputable section
def LocRigid : Prop := ∃ K : ℝ, 1 ≤ K ∧ ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (z : R2d), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 →
  CleanOn 𝒯 (Metric.closedBall z 50) → ∃ (θ : ℝ) (o : R2d), LocFit Y z θ o (K * exMeet 𝒯 (Metric.closedBall z 50))
def CoverOfClean : Prop := ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (U : Set R2d) (z : R2d), IsDelaunay Y 𝒯 → CleanOn 𝒯 U → z ∈ U →
  ∃ y ∈ Y, dist y z ≤ 1
def WavesExist : Prop := ∃ K : ℝ, 1 ≤ K ∧ ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (x : R2d) (θ : ℝ) (o : R2d) (D : ℝ), 1 ≤ D →
  Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall x (3 / 5 * D + 62)) →
  ∃ (δ : G → ℝ) (u : Fin 3 → G → ℂ) (μ : G → ℝ), WaveData D δ u μ ∧ (∀ n ∈ HX D, μ n = K * locEx 𝒯 (nd θ x n)) ∧
    (∀ n ∈ HX D, ∀ r, 0 ≤ r → LocFit Y (nd θ x n) θ o r → |δ n| ≤ K * (r + μ n) ∧ ∀ i, ‖wv δ u i n - 1‖ ≤ K * (r + μ n)) ∧
    (∀ (θ' : ℝ) (o' : R2d), |θ' - θ| ≤ 1 / 100 → ∀ n ∈ HX D, (∀ j, n + E j ∈ HX D) → ∀ t, 0 ≤ t →
      (∀ i, ‖wv δ u i n - rel θ o θ' o' i (nd θ x n)‖ ≤ t) →
      (∀ i j, ‖wv δ u i (n + E j) - rel θ o θ' o' i (nd θ x (n + E j))‖ ≤ t) → LocFit Y (nd θ x n) θ' o' (K * (t + μ n)))
def TurnLattice : Prop := ∃ K : ℝ, 0 ≤ K ∧ ∀ (θ : ℝ) (o x : R2d) (l : ℝ) (c : Fin 3 → ℂ), |l| ≤ 1 / 100 → (∀ i, ‖c i‖ = 1) → c 0 * c 1 * c 2 = 1 →
  ∃ (ω : ℝ) (o' : R2d), |ω| ≤ |l| ∧ ∀ (n : G) (i : Fin 3), ‖rel θ o (θ + ω) o' i (nd θ x n) - plane l c i n‖ ≤ K * l ^ 2 * hN n
def SumLocEx : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (x : R2d) (θ D : ℝ), 1 ≤ D → IsDelaunay Y 𝒯 →
  CleanOn 𝒯 (Metric.closedBall x (3 / 5 * D + 62)) →
  ∑ n ∈ HX D, locEx 𝒯 (nd θ x n) ≤ C * exMeet 𝒯 (Metric.closedBall x (3 / 5 * D + 62))
def Transfer : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Set R2d) (θ : ℝ) (o : R2d) (A B : Finset R2d) (m : ℝ), Sep (A : Set R2d) → Sep (B : Set R2d) →
  (∀ z ∈ B, ∀ w : R2d, dist w z ≤ 6 → ∃ a ∈ A, dist w a ≤ 1) → GoodOn Y θ o A m → GoodOn Y θ o B (C * m)
def NetFacts : Prop := ∀ (θ : ℝ) (x : R2d) (r : ℝ), Sep (net θ x r : Set R2d) ∧ (∀ w : R2d, dist w x + 1 ≤ r / 2 → ∃ a ∈ net θ x r, dist w a ≤ 1) ∧
  (∀ a ∈ net θ x r, dist a x ≤ 3 / 5 * r) ∧ Function.Injective (nd θ x)
def FitsOfGood : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Set R2d) (θ₁ θ : ℝ) (o x : R2d) (r ρ m σ : ℝ), Sep Y → 0 < σ → ρ + 1 ≤ r / 2 →
  GoodOn Y θ o (net θ₁ x r) m → Fits (unitLattice θ o) Y (Metric.closedBall x ρ) σ (C * m / σ)
def GoodCentre : Prop := ∃ c₀ > 0, ∃ H₁ : ℝ, ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (c : R2d) (H η ϑ : ℝ), H₁ ≤ H → 0 < η → 0 ≤ ϑ → ϑ ≤ c₀ * η →
  IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall c H) → exMeet 𝒯 (Metric.closedBall c H) ≤ ϑ * H →
  ∃ x : R2d, dist x c ≤ H / 20 ∧ ∀ t, 1 ≤ t → t ≤ 9 / 10 * H → exMeet 𝒯 (Metric.closedBall x t) ≤ η * t
def NearConst : Prop := ∀ τ > 0, ∃ C r₁ : ℝ, 0 ≤ C ∧ ∀ r ≥ r₁, ∀ (a : G → ℂ) (K : ℝ) (j k : Fin 3), 0 ≤ K → j ≠ k →
  (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r j t K) → (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r k t K) →
  ∃ A : ℂ, ∑ n ∈ HX (99 / 100 * r), ‖a n - A‖ ≤ C * K
def Carry : Prop := ∃ C r₁ : ℝ, 0 ≤ C ∧ ∀ r ≥ r₁, ∀ (W : Fin 3 → G → ℂ) (K K' : ℝ), 0 ≤ K → 0 ≤ K' →
  (∀ (i : Fin 3) (t : ℕ), ShiftLE (W i) (115 / 100 * r) i t K) → (∀ i, ∑ n ∈ HX (9 / 10 * r), ‖W i n - 1‖ ≤ K') →
  ∃ A : Fin 3 → Finset G, (∀ n ∈ HX (115 / 100 * r), ∃ i j, i ≠ j ∧ n ∈ A i ∧ n ∈ A j) ∧
    ∀ i, A i ⊆ HX (115 / 100 * r) ∧ ∑ n ∈ A i, ‖W i n - 1‖ ≤ C * (K + K')
def PlaneWaves : Prop := ∃ ε₂ > 0, ∃ C r₁ : ℝ, 0 ≤ C ∧ ∀ r ≥ r₁, ∀ (u : Fin 3 → G → ℂ) (K : ℝ), 0 ≤ K → K ≤ ε₂ * r ^ 2 →
  (∀ i n, ‖u i n‖ = 1) → (∀ n, u 0 n * u 1 n * u 2 n = 1) → (∀ (i : Fin 3) (t : ℕ), ShiftLE (u i) r i t K) →
  (∀ i, ∑ n ∈ HX r, ‖u i n - 1‖ ≤ ε₂ * r ^ 2) →
  ∃ (l : ℝ) (c : Fin 3 → ℂ), (∀ i, ‖c i‖ = 1) ∧ c 0 * c 1 * c 2 = 1 ∧ |l| * r ≤ 1 / 100 ∧
    ∀ i, ∑ n ∈ HX (95 / 100 * r), ‖u i n - plane l c i n‖ ≤ C * K
def LawSymbol : Prop := ∃ (g : ℝ → ℂ) (C : ℝ), (∀ δ, ‖g δ‖ ≤ C) ∧ (∀ δ δ', ‖g δ - g δ'‖ ≤ C * |δ - δ'|) ∧ (∀ δ, chi δ = 0 → g δ = 0) ∧
  ∀ δ, (chi δ : ℂ) * (zt δ 0 - 1) = (zt δ 1 - zt δ 2) ^ 2 * g δ
def geo (m : ℕ) (δ : ℝ) (k : Fin 3) : ℂ := (1 / (m : ℂ)) * ∑ t ∈ Finset.range m, zt δ k ^ t
def fm (m : ℕ) (δ : ℝ) : ℂ := (geo m δ 0 * geo m δ 1 * geo m δ 2) ^ 2
def AvgSymbol : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (δ : ℝ), 1 ≤ m → ∃ f : ℝ, fm m δ = f ∧ 0 ≤ f ∧ f ≤ 1 ∧ (1 / 2 ≤ f → |δ| ≤ 1 / 3 → |δ| ≤ C / m)
def ZtLip : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ δ' : ℝ) (k : Fin 3), ‖zt δ k - zt δ' k‖ ≤ C * |δ - δ'|
def CoreD2 : Prop := ∀ σ > 0, ∀ ε > 0, ∃ ϑ > 0, ∃ H₀ : ℝ, ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (c : R2d) (H : ℝ), H₀ ≤ H → Sep (Y : Set R2d) →
  IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall c H) → exMeet 𝒯 (Metric.closedBall c H) ≤ ϑ * H →
  ∃ (θ : ℝ) (o : R2d), Fits (unitLattice θ o) Y (Metric.closedBall c (H / 10)) σ (ε * H ^ 2)
def OneLatticeDiskLarge : Prop := ∀ σ > 0, ∀ ε > 0, ∃ ϑ > 0, ∃ H₀ : ℝ, ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (c : R2d) (H : ℝ), H₀ ≤ H →
  Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall c H) → exMeet 𝒯 (Metric.closedBall c H) ≤ ϑ * H →
  ∃ (θ : ℝ) (o : R2d), Fits (unitLattice θ o) Y (Metric.closedBall c H) σ (ε * H ^ 2)
end
end E99Hoop.Lat
end

section -- E99Hoop.Wave.Bound
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
theorem norm_smul_add_J (a b : ℝ) (v : R2d) : ‖a • v + b • J v‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖v‖ ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord]
  ring
theorem step_coef {v : R2d} (h : ‖v‖ ≤ 2) :
    ((1 / 2 : ℝ) ^ 2 + (√(1 - ‖v‖ ^ 2 / 4) / ‖v‖) ^ 2) * ‖v‖ ^ 2 ≤ 1 := by
  have h0 := norm_nonneg v
  by_cases hv : ‖v‖ = 0
  · rw [hv]; norm_num
  · have h1 : 0 ≤ 1 - ‖v‖ ^ 2 / 4 := by nlinarith
    rw [div_pow (√(1 - ‖v‖ ^ 2 / 4)), Real.sq_sqrt h1, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hv)]
    linarith
theorem norm_stepL_le {v : R2d} (h : ‖v‖ ≤ 2) : ‖stepL v‖ ≤ 1 := by
  have h1 : ‖stepL v‖ ^ 2 ≤ 1 := by rw [stepL, norm_smul_add_J]; exact step_coef h
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1
theorem norm_stepR_le {v : R2d} (h : ‖v‖ ≤ 2) : ‖stepR v‖ ≤ 1 := by
  have h1 : ‖stepR v‖ ^ 2 ≤ 1 := by
    rw [stepR, sub_eq_add_neg, ← neg_smul, norm_smul_add_J, neg_sq]; exact step_coef h
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1
theorem contDiff_J {n : WithTop ℕ∞} : ContDiff ℝ n J := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_euclidean.1 contDiff_id 1).neg
  · exact contDiff_euclidean.1 contDiff_id 0
theorem contDiffAt_stepCoef {v : R2d} (h0 : v ≠ 0) (h2 : ‖v‖ < 2) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun v : R2d => √(1 - ‖v‖ ^ 2 / 4) / ‖v‖) v := by
  have h1 : ContDiffAt ℝ n (fun v : R2d => ‖v‖) v := contDiffAt_norm ℝ h0
  have h3 : ContDiffAt ℝ n (fun v : R2d => 1 - ‖v‖ ^ 2 / 4) v := contDiffAt_const.sub ((h1.pow 2).div_const 4)
  refine (h3.sqrt ?_).div h1 (norm_ne_zero_iff.2 h0)
  have := norm_nonneg v
  nlinarith
theorem contDiffAt_stepL {v : R2d} (h0 : v ≠ 0) (h2 : ‖v‖ < 2) {n : WithTop ℕ∞} : ContDiffAt ℝ n stepL v :=
  (contDiffAt_id.const_smul (1 / 2 : ℝ)).add ((contDiffAt_stepCoef h0 h2).smul contDiff_J.contDiffAt)
theorem contDiffAt_stepR {v : R2d} (h0 : v ≠ 0) (h2 : ‖v‖ < 2) {n : WithTop ℕ∞} : ContDiffAt ℝ n stepR v :=
  (contDiffAt_id.const_smul (1 / 2 : ℝ)).sub ((contDiffAt_stepCoef h0 h2).smul contDiff_J.contDiffAt)
theorem contDiff_ofReal_comp {n : WithTop ℕ∞} {f : R2d → ℝ} (hf : ContDiff ℝ n f) : ContDiff ℝ n fun u => ((f u : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp hf
namespace WaveCoef
variable (w : WaveCoef)
theorem contDiff_inner_k {n : WithTop ℕ∞} : ContDiff ℝ n fun u : R2d => π * inner ℝ w.k u :=
  contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)
theorem contDiff_trigU {n : WithTop ℕ∞} : ContDiff ℝ n w.trigU := by
  have hz : ContDiff ℝ n fun u : R2d => (⟨u 0, u 1⟩ : ℂ) := by
    have h : (fun u : R2d => (⟨u 0, u 1⟩ : ℂ)) = fun u : R2d => ((u 0 : ℝ) : ℂ) + ((u 1 : ℝ) : ℂ) * Complex.I := by
      funext u
      apply Complex.ext <;> simp
    rw [h]
    exact (contDiff_ofReal_comp (contDiff_euclidean.1 contDiff_id 0)).add
      ((contDiff_ofReal_comp (contDiff_euclidean.1 contDiff_id 1)).mul contDiff_const)
  unfold trigU
  refine ContDiff.sum fun j _ => ?_
  have h1 : ContDiff ℝ n fun u : R2d => ((⟨u 0, u 1⟩ : ℂ) ^ (6 * (j + 1))).re := Complex.reCLM.contDiff.comp (hz.pow (6 * (j + 1)))
  have h2 : ContDiff ℝ n fun u : R2d => ((⟨u 0, u 1⟩ : ℂ) ^ (6 * (j + 1))).im := Complex.imCLM.contDiff.comp (hz.pow (6 * (j + 1)))
  exact (contDiff_const.mul (contDiff_ofReal_comp h1)).add (contDiff_const.mul (contDiff_ofReal_comp h2))
theorem contDiff_W {n : WithTop ℕ∞} : ContDiff ℝ n w.W :=
  (contDiff_const.mul (contDiff_ofReal_comp (contDiff_polK w.k))).add
    (w.contDiff_trigU.mul (contDiff_ofReal_comp (Real.contDiff_sin.comp w.contDiff_inner_k)))
theorem contDiffAt_shape {v : R2d} (h0 : v ≠ 0) (h2 : ‖v‖ < 2) {n : WithTop ℕ∞} : ContDiffAt ℝ n w.shape v := by
  have hc : ContDiff ℝ n fun u : R2d => ((Real.cos (π * inner ℝ w.k u) : ℝ) : ℂ) :=
    contDiff_ofReal_comp (Real.contDiff_cos.comp w.contDiff_inner_k)
  have hL := contDiffAt_stepL h0 h2 (n := n)
  have hR := contDiffAt_stepR h0 h2 (n := n)
  exact ((w.contDiff_W.contDiffAt.comp v hL).mul (hc.contDiffAt.comp v hR)).add
    ((w.contDiff_W.contDiffAt.comp v hR).mul (hc.contDiffAt.comp v hL))
theorem exists_W_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : R2d, ‖u‖ ≤ 1 → ‖w.W u‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : R2d) 1).exists_bound_of_continuousOn (w.contDiff_W (n := 0)).continuous.continuousOn
  have h : ∀ u : R2d, ‖u‖ ≤ 1 → ‖w.W u‖ ≤ M := fun u hu => hM u (by simpa using hu)
  exact ⟨M, (norm_nonneg _).trans (h 0 (by simp)), h⟩
theorem exists_shape_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ v : R2d, ‖v‖ ≤ 2 → ‖w.shape v‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := w.exists_W_bdd
  have hc : ∀ x : ℝ, ‖((Real.cos x : ℝ) : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one x
  have hm : ∀ (z : ℂ) (x : ℝ), ‖z‖ ≤ M → ‖z * ((Real.cos x : ℝ) : ℂ)‖ ≤ M := fun z x hz => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hc x)).trans hz
  refine ⟨M + M, by linarith, fun v hv => (norm_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · exact hm _ _ (hM _ (norm_stepL_le hv))
  · exact hm _ _ (hM _ (norm_stepR_le hv))
theorem exists_phi_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ p q : R2d, dist p q ≤ 2 → |w.phi p q| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := w.exists_shape_bdd
  refine ⟨M, hM0, fun p q h => ?_⟩
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_E, mul_one]
  exact hM _ (by rwa [← dist_eq_norm, dist_comm])
theorem norm_E_sub_le (x y : R2d) : ‖w.E x - w.E y‖ ≤ 2 * π * ‖w.k‖ * ‖x - y‖ := by
  have h1 : w.E x = w.E y * w.E (x - y) := by rw [← E_add]; congr 1; abel
  have h2 : w.E x - w.E y = w.E y * (w.E (x - y) - 1) := by rw [h1]; ring
  rw [h2, norm_mul, norm_E, one_mul, E, mul_comm ((_ : ℝ) : ℂ) Complex.I]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), mul_assoc (2 * π) ‖w.k‖]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
theorem exists_shape_lip : ∃ K : ℝ, 0 ≤ K ∧ ∀ v v' : R2d, ‖v‖ ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) → ‖v'‖ ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) →
    ‖w.shape v - w.shape v'‖ ≤ K * ‖v - v'‖ := by
  have hcomp : IsCompact {v : R2d | ‖v‖ ∈ Set.Icc (3 / 4 : ℝ) (5 / 4)} := by
    refine (isCompact_closedBall (0 : R2d) (5 / 4)).of_isClosed_subset (isClosed_Icc.preimage continuous_norm) ?_
    intro v hv
    simpa using hv.2
  have hloc : LocallyLipschitzOn {v : R2d | ‖v‖ ∈ Set.Icc (3 / 4 : ℝ) (5 / 4)} w.shape := by
    intro v hv
    have h0 : v ≠ 0 := by
      rintro rfl
      have := hv.1
      rw [norm_zero] at this
      norm_num at this
    obtain ⟨K, t, ht, hK⟩ := (w.contDiffAt_shape h0 (hv.2.trans_lt (by norm_num)) (n := 1)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact hcomp
  refine ⟨K, K.2, fun v v' hv hv' => ?_⟩
  have := hK.dist_le_mul v hv v' hv'
  rwa [dist_eq_norm, dist_eq_norm] at this
theorem exists_phi_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ p q p' q' : R2d, dist p q ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) →
    dist p' q' ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) → |w.phi p q - w.phi p' q'| ≤ C * (dist p p' + dist q q') := by
  obtain ⟨M, hM0, hM⟩ := w.exists_shape_bdd
  obtain ⟨K, hK0, hK⟩ := w.exists_shape_lip
  refine ⟨K + M * (2 * π * ‖w.k‖), add_nonneg hK0 (mul_nonneg hM0 (by positivity)), fun p q p' q' h h' => ?_⟩
  rw [dist_comm, dist_eq_norm] at h h'
  have h2 : ‖q' - p'‖ ≤ 2 := h'.2.trans (by norm_num)
  have e1 : w.phi p q - w.phi p' q' = ((w.shape (q - p) - w.shape (q' - p')) * w.E ((1 / 2 : ℝ) • (p + q)) +
      w.shape (q' - p') * (w.E ((1 / 2 : ℝ) • (p + q)) - w.E ((1 / 2 : ℝ) • (p' + q')))).re := by
    have hring : w.shape (q - p) * w.E ((1 / 2 : ℝ) • (p + q)) - w.shape (q' - p') * w.E ((1 / 2 : ℝ) • (p' + q')) =
        (w.shape (q - p) - w.shape (q' - p')) * w.E ((1 / 2 : ℝ) • (p + q)) +
          w.shape (q' - p') * (w.E ((1 / 2 : ℝ) • (p + q)) - w.E ((1 / 2 : ℝ) • (p' + q'))) := by ring
    change (w.shape (q - p) * w.E ((1 / 2 : ℝ) • (p + q))).re - (w.shape (q' - p') * w.E ((1 / 2 : ℝ) • (p' + q'))).re = _
    rw [← Complex.sub_re, hring]
  have d1 : ‖(q - p) - (q' - p')‖ ≤ dist p p' + dist q q' := by
    rw [dist_eq_norm, dist_eq_norm, show (q - p) - (q' - p') = (q - q') - (p - p') by abel, add_comm]
    exact norm_sub_le _ _
  have d2 : ‖(1 / 2 : ℝ) • (p + q) - (1 / 2 : ℝ) • (p' + q')‖ ≤ dist p p' + dist q q' := by
    rw [← smul_sub, norm_smul, show (p + q) - (p' + q') = (p - p') + (q - q') by abel, dist_eq_norm, dist_eq_norm]
    have h3 := norm_add_le (p - p') (q - q')
    have h4 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
    rw [h4]
    linarith [norm_nonneg (p - p'), norm_nonneg (q - q')]
  rw [e1]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul, norm_mul, norm_E, mul_one, add_mul]
  refine add_le_add ((hK _ _ h h').trans (mul_le_mul_of_nonneg_left d1 hK0)) ?_
  rw [mul_assoc]
  refine mul_le_mul (hM _ h2) ((w.norm_E_sub_le _ _).trans ?_) (norm_nonneg _) hM0
  exact mul_le_mul_of_nonneg_left d2 (by positivity)
end WaveCoef
end
end E99Hoop
end
