import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixConesHarmPrice :
    (∀ {Λ : Type} [Add Λ] (A c a t x y : ℝ) (P : Conjectures.Bsd.MegaC14C15.Cones.Price) (pt : ℝ × ℝ) (s s' : Finset ℕ) (j : ℕ → ℕ) (τ : ℕ → Λ) (gr : Conjectures.Bsd.MegaC14C15.Cones.Grant Λ) (sh : Conjectures.Bsd.MegaC14C15.Cones.Shape) (cell : Conjectures.Bsd.MegaC14C15.Cones.Cell) (bx : Conjectures.Bsd.SeedC04.Box) (g : Λ) (i : ℕ), Conjectures.Bsd.MegaC14C15.Cones.harm A c = A * c / (A + c) ∧ Conjectures.Bsd.MegaC14C15.Cones.harm A c = Conjectures.Bsd.MegaC14C15.Cones.harm c A ∧ (0 < A → 0 < c → 0 < Conjectures.Bsd.MegaC14C15.Cones.harm A c ∧ Conjectures.Bsd.MegaC14C15.Cones.harm A c < A ∧ Conjectures.Bsd.MegaC14C15.Cones.harm A c < c ∧ (Conjectures.Bsd.MegaC14C15.Cones.harm A c)⁻¹ = A⁻¹ + c⁻¹) ∧ Conjectures.Bsd.MegaC14C15.Cones.harm A A = A / 2 ∧ Conjectures.Bsd.MegaC14C15.Cones.harm 0 c = 0 ∧ Conjectures.Bsd.MegaC14C15.Cones.harm A 0 = 0 ∧ (∀ k : ℝ, Conjectures.Bsd.MegaC14C15.Cones.harm (k * A) (k * c) = k * Conjectures.Bsd.MegaC14C15.Cones.harm A c) ∧ (0 ≤ A → 0 ≤ c → A ≤ a → Conjectures.Bsd.MegaC14C15.Cones.harm A c ≤ Conjectures.Bsd.MegaC14C15.Cones.harm a c) ∧ Conjectures.Bsd.MegaC14C15.Cones.cap a c t = Conjectures.Bsd.MegaC14C15.Cones.harm (Real.exp t * a) c ∧ Conjectures.Bsd.MegaC14C15.Cones.cap a c 0 = Conjectures.Bsd.MegaC14C15.Cones.harm a c ∧ (0 ≤ a → 0 < c → 0 ≤ Conjectures.Bsd.MegaC14C15.Cones.cap a c t ∧ Conjectures.Bsd.MegaC14C15.Cones.cap a c t < c) ∧ (0 < a → 0 < c → Filter.Tendsto (Conjectures.Bsd.MegaC14C15.Cones.cap a c) Filter.atTop (nhds c)) ∧ (0 < a → 0 < c → Filter.Tendsto (Conjectures.Bsd.MegaC14C15.Cones.cap a c) Filter.atBot (nhds 0)) ∧ Conjectures.Bsd.MegaC14C15.Cones.Price.surplus P pt = P.level pt.1 - P.slope pt.1 * pt.2 ∧ Conjectures.Bsd.MegaC14C15.Cones.Price.q P pt = max (Conjectures.Bsd.MegaC14C15.Cones.Price.surplus P pt) 0 ∧ 0 ≤ Conjectures.Bsd.MegaC14C15.Cones.Price.q P pt ∧ Conjectures.Bsd.MegaC14C15.Cones.Price.surplus P pt ≤ Conjectures.Bsd.MegaC14C15.Cones.Price.q P pt ∧ Conjectures.Bsd.MegaC14C15.Cones.Price.frac P a c pt = min 1 (Conjectures.Bsd.MegaC14C15.Cones.Price.q P pt / Conjectures.Bsd.MegaC14C15.Cones.cap a c pt.1) ∧ (0 < Conjectures.Bsd.MegaC14C15.Cones.cap a c pt.1 → 0 ≤ Conjectures.Bsd.MegaC14C15.Cones.Price.frac P a c pt ∧ Conjectures.Bsd.MegaC14C15.Cones.Price.frac P a c pt ≤ 1) ∧ Conjectures.Bsd.MegaC14C15.Cones.Price.surplus (Conjectures.Bsd.MegaC14C15.Cones.Price.const x y) pt = x - y * pt.2 ∧ Conjectures.Bsd.MegaC14C15.Cones.Price.q (Conjectures.Bsd.MegaC14C15.Cones.Price.const x y) pt = max (x - y * pt.2) 0 ∧ (∀ band : Conjectures.Bsd.SeedC04.Band, (∀ u ∈ Set.Icc band.lo band.hi, Real.exp u ≤ y) → Conjectures.Bsd.MegaC14C15.Cones.Price.Valid (Conjectures.Bsd.MegaC14C15.Cones.Price.const x y) band) ∧ (Conjectures.Bsd.MegaC14C15.Cones.Test.const s x y).s = s ∧ (Conjectures.Bsd.MegaC14C15.Cones.Test.const s x y).price = Conjectures.Bsd.MegaC14C15.Cones.Price.const x y ∧ Conjectures.Bsd.MegaC14C15.Cones.Shape.axes sh = sh.Y.disjSum sh.Z ∧ (∀ n : ℕ, Conjectures.Bsd.MegaC14C15.Cones.Shape.width sh (Sum.inl n) = sh.a n) ∧ (∀ n : ℕ, Conjectures.Bsd.MegaC14C15.Cones.Shape.width sh (Sum.inr n) = sh.c n) ∧ (Conjectures.Bsd.MegaC14C15.Cones.Shape.axes sh).card = sh.Y.card + sh.Z.card ∧ (∀ n : ℕ, Sum.inl n ∈ Conjectures.Bsd.MegaC14C15.Cones.Shape.axes sh ↔ n ∈ sh.Y) ∧ (∀ n : ℕ, Sum.inr n ∈ Conjectures.Bsd.MegaC14C15.Cones.Shape.axes sh ↔ n ∈ sh.Z) ∧ ((Conjectures.Bsd.MegaC14C15.Cones.Pairing.same (Λ := Λ) s j)).s = s ∧ ((Conjectures.Bsd.MegaC14C15.Cones.Pairing.same (Λ := Λ) s j)).j = j ∧ (Conjectures.Bsd.MegaC14C15.Cones.Pairing.same s j).tag i g = g ∧ (Conjectures.Bsd.MegaC14C15.Cones.Pairing.offset s j τ).s = s ∧ (Conjectures.Bsd.MegaC14C15.Cones.Pairing.offset s j τ).j = j ∧ (Conjectures.Bsd.MegaC14C15.Cones.Pairing.offset s j τ).tag i g = g + τ (j i) ∧ (Conjectures.Bsd.MegaC14C15.Cones.Pairing.Valid (Conjectures.Bsd.MegaC14C15.Cones.Pairing.same (Λ := Λ) s j) sh.Y sh.Z → s ⊆ sh.Y ∧ (∀ n ∈ s, j n ∈ sh.Z) ∧ Set.InjOn j s) ∧ Conjectures.Bsd.MegaC14C15.Cones.Grant.cost gr ∅ t = 0 ∧ Conjectures.Bsd.MegaC14C15.Cones.Grant.cost gr s t = Real.exp t * (∑ n ∈ s, gr.y n) + ∑ n ∈ s, gr.z n ∧ Conjectures.Bsd.MegaC14C15.Cones.Grant.cost gr {i} t = Real.exp t * gr.y i + gr.z i ∧ (Disjoint s s' → Conjectures.Bsd.MegaC14C15.Cones.Grant.cost gr (s ∪ s') t = Conjectures.Bsd.MegaC14C15.Cones.Grant.cost gr s t + Conjectures.Bsd.MegaC14C15.Cones.Grant.cost gr s' t) ∧ (Conjectures.Bsd.MegaC14C15.Cones.Grant.Valid gr bx s → gr.b ≤ bx ∧ (∀ n ∈ s, 0 ≤ gr.y n) ∧ ∀ n ∈ s, 0 ≤ gr.z n) ∧ (Conjectures.Bsd.MegaC14C15.Cones.Test.Allows (Conjectures.Bsd.MegaC14C15.Cones.Test.const s x y) gr ↔ ∀ w ∈ (Conjectures.Bsd.MegaC14C15.Cones.boxCell gr.b).closed, Conjectures.Bsd.MegaC14C15.Cones.Grant.cost gr s w.1 ≤ x - y * w.2) ∧ (∀ w : ℝ × ℝ, w ∈ Conjectures.Bsd.MegaC14C15.Cones.Cell.closed cell ↔ cell.lo ≤ w.1 ∧ w.1 ≤ cell.hi ∧ cell.u ≤ w.2 ∧ w.2 ≤ cell.h) ∧ (∀ w : ℝ × ℝ, w ∈ Conjectures.Bsd.MegaC14C15.Cones.Cell.half cell ↔ cell.lo < w.1 ∧ w.1 ≤ cell.hi ∧ cell.u < w.2 ∧ w.2 ≤ cell.h) ∧ Conjectures.Bsd.MegaC14C15.Cones.Cell.half cell ⊆ Conjectures.Bsd.MegaC14C15.Cones.Cell.closed cell ∧ Conjectures.Bsd.MegaC14C15.Cones.Cell.area cell = cell.ell * (cell.h - cell.u) ∧ (Conjectures.Bsd.MegaC14C15.Cones.Cell.floor cell).h = cell.u ∧ (Conjectures.Bsd.MegaC14C15.Cones.boxCell bx).u = 0 ∧ Conjectures.Bsd.MegaC14C15.Cones.Cell.area (Conjectures.Bsd.MegaC14C15.Cones.boxCell bx) = (Conjectures.Bsd.MegaC14C15.Cones.boxCell bx).ell * bx.h ∧ 0 ≤ cell.u ∧ cell.u ≤ cell.h ∧ 0 ≤ bx.h) := by
  intro Λ _ A c a t x y P pt s s' j τ gr sh cell bx g i
  have hharm : ∀ u v : ℝ, Cones.harm u v = u * v / (u + v) :=
    fun u v => rfl
  have hcap : ∀ u v w : ℝ, Cones.cap u v w
      = Cones.harm (Real.exp w * u) v := fun u v w => rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, rfl, rfl,
    le_max_right _ _, le_max_left _ _, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_, cell.u_nonneg, cell.u_le,
    bx.h_nonneg⟩
  · rw [hharm, hharm]
    ring_nf
  · intro hA hc
    have hsum : 0 < A + c := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hharm]
      positivity
    · rw [hharm, div_lt_iff₀ hsum]
      nlinarith
    · rw [hharm, div_lt_iff₀ hsum]
      nlinarith
    · rw [hharm]
      field_simp
      ring
  · by_cases hA : A = 0
    · simp [hharm, hA]
    · rw [hharm]
      field_simp
      ring
  · simp [hharm]
  · simp [hharm]
  · intro k
    by_cases hk : k = 0
    · simp [hharm, hk]
    · by_cases hsum : A + c = 0
      · have : k * A + k * c = 0 := by rw [← mul_add, hsum, mul_zero]
        simp [hharm, hsum, this]
      · rw [hharm, hharm]
        field_simp
  · intro hA hc hAa
    by_cases hc0 : c = 0
    · simp [hharm, hc0]
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have h1 : 0 < A + c := by linarith
      have h2 : 0 < a + c := by linarith
      rw [hharm, hharm, div_le_div_iff₀ h1 h2]
      nlinarith [mul_le_mul_of_nonneg_right hAa hc]
  · simp [hcap, hharm]
  · intro ha hc
    have hpos : 0 < Real.exp t * a + c := by
      have : 0 ≤ Real.exp t * a :=
        mul_nonneg (Real.exp_pos t).le ha
      linarith
    constructor
    · rw [hcap, hharm]
      apply div_nonneg _ hpos.le
      exact mul_nonneg (mul_nonneg (Real.exp_pos t).le ha) hc.le
    · rw [hcap, hharm, div_lt_iff₀ hpos]
      nlinarith [mul_pos (Real.exp_pos t) hc]
  · intro ha hc
    have heq : ∀ w : ℝ, Cones.cap a c w
        = (a * c) / (a + c / Real.exp w) := by
      intro w
      rw [hcap, hharm]
      have he : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
      field_simp
    have hden : Filter.Tendsto (fun w : ℝ => a + c / Real.exp w)
        Filter.atTop (nhds a) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop Real.tendsto_exp_atTop)
    have hlim : Filter.Tendsto (fun w : ℝ => (a * c) / (a + c / Real.exp w))
        Filter.atTop (nhds ((a * c) / a)) :=
      tendsto_const_nhds.div hden ha.ne'
    have hval : (a * c) / a = c := by field_simp
    rw [Filter.tendsto_congr' (Filter.Eventually.of_forall heq)]
    rwa [hval] at hlim
  · intro ha hc
    have hcont : Filter.Tendsto (fun u : ℝ => Cones.harm u c)
        (nhds 0) (nhds (Cones.harm 0 c)) := by
      rw [hharm]
      apply Filter.Tendsto.div
        ((continuous_id.mul continuous_const).tendsto 0)
        ((continuous_id.add continuous_const).tendsto 0)
      simp [hc.ne']
    have hexp : Filter.Tendsto (fun w : ℝ => Real.exp w * a)
        Filter.atBot (nhds 0) := by
      have h := Filter.Tendsto.mul Real.tendsto_exp_atBot
        (tendsto_const_nhds (x := a))
      simpa using h
    have hcomp := hcont.comp hexp
    simp only [hharm, zero_mul, zero_div] at hcomp
    exact hcomp
  · intro hcappos
    constructor
    · rw [Cones.Price.frac]
      apply le_min (by norm_num)
      exact div_nonneg (le_max_right _ _) hcappos.le
    · rw [Cones.Price.frac]
      exact min_le_left _ _
  · rfl
  · rfl
  · intro band hle
    exact ⟨continuous_const, continuous_const, hle⟩
  · intro n
    rfl
  · intro n
    rfl
  · rw [Cones.Shape.axes, Finset.card_disjSum]
  · intro n
    simp [Cones.Shape.axes]
  · intro n
    simp [Cones.Shape.axes]
  · intro h
    exact ⟨h.left, h.right, h.inj⟩
  · simp [Cones.Grant.cost]
  · rw [Cones.Grant.cost, Finset.mul_sum, ← Finset.sum_add_distrib]
  · simp [Cones.Grant.cost]
  · intro hdisj
    rw [Cones.Grant.cost, Cones.Grant.cost, Cones.Grant.cost,
      Finset.sum_union hdisj]
  · intro h
    exact h
  · constructor
    · intro h w hw
      have := h w hw
      simpa [Cones.Test.const, Cones.Price.const, Cones.Price.surplus] using this
    · intro h w hw
      have := h w hw
      simpa [Cones.Test.const, Cones.Price.const, Cones.Price.surplus] using this
  · intro w
    simp only [Cones.Cell.closed, Set.mem_prod, Set.mem_Icc, Prod.le_def]
    tauto
  · intro w
    simp only [Cones.Cell.half, Set.mem_prod, Set.mem_Ioc, Prod.le_def]
    tauto
  · intro w hw
    simp only [Cones.Cell.half, Cones.Cell.closed, Set.mem_prod,
      Set.mem_Ioc, Set.mem_Icc] at hw ⊢
    exact ⟨⟨hw.1.1.le, hw.1.2⟩, ⟨hw.2.1.le, hw.2.2⟩⟩
  · rfl
  · simp [Cones.Cell.area, Cones.boxCell]
