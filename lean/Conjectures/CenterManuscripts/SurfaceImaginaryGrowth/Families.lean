import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.Interface

/-! Step S4 of PLAN.md, generic part. A finite set F of polynomial families (the exact words of
bounded length). Those of maximal degree j form the main term; a family with some coordinate of
degree above j only meets the box of size H at parameters with squared norm O(H^(2/(j+1))).
`countData_of` assembles `CountData` from: F, the bound for the remaining points (small parameter),
and the fibre bound. -/

namespace SurfaceImaginaryGrowth

open Filter Topology Polynomial

lemma poly_lower (q : ℂ[X]) (D : ℕ) (hD : 0 < D) (hq : q.natDegree = D) (hc : q.coeff D ≠ 0) :
    ∃ a R0 : ℝ, 0 < a ∧ 1 ≤ R0 ∧ ∀ t : ℂ, R0 ≤ ‖t‖ → a * ‖t‖ ^ D ≤ ‖q.eval t‖ := by
  have ha : 0 < ‖q.coeff D‖ := norm_pos_iff.2 hc
  obtain ⟨R0, hR0, h⟩ := two_sided q D hD hq.le (‖q.coeff D‖ / 2) (by linarith)
  refine ⟨‖q.coeff D‖ / 2, R0, by linarith, hR0, fun t ht => ?_⟩
  have := (h t ht).2
  have e : ‖q.coeff D‖ - ‖q.coeff D‖ / 2 = ‖q.coeff D‖ / 2 := by ring
  rw [e] at this
  exact this

lemma high_family (q : ℂ[X]) (j : ℕ) (hi : j < q.natDegree) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 1 ≤ H → ∀ t : ℂ, ‖q.eval t‖ ≤ H →
      ‖t‖ ^ 2 ≤ C * (H : ℝ) ^ (2 / ((j : ℝ) + 1)) := by
  set D := q.natDegree with hDdef
  have hne : q ≠ 0 := by
    intro h
    rw [hDdef, h, natDegree_zero] at hi
    exact Nat.not_lt_zero _ hi
  have hc : q.coeff D ≠ 0 := by
    rw [hDdef, coeff_natDegree]
    exact leadingCoeff_ne_zero.2 hne
  obtain ⟨a, R0, ha, hR0, hlow⟩ := poly_lower q D (by omega) rfl hc
  set e : ℝ := 2 / ((j : ℝ) + 1) with he
  have he0 : 0 ≤ e := by positivity
  refine ⟨R0 ^ 2 + (1 / a) ^ e, by positivity, fun H hH t ht => ?_⟩
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHp : 1 ≤ (H : ℝ) ^ e := Real.one_le_rpow hH1 he0
  have hae : 0 ≤ (1 / a) ^ e := by positivity
  rcases le_or_gt R0 ‖t‖ with h | h
  · have ht1 : 1 ≤ ‖t‖ := hR0.trans h
    have h1 : a * ‖t‖ ^ (j + 1) ≤ H := by
      have := hlow t h
      have hpow : ‖t‖ ^ (j + 1) ≤ ‖t‖ ^ D := pow_le_pow_right₀ ht1 (by omega)
      nlinarith
    have hT : ‖t‖ ^ (j + 1) ≤ (1 / a) * H := by
      rw [one_div_mul_eq_div, le_div_iff₀ ha]
      linarith
    have e1 : (‖t‖ ^ (j + 1)) ^ e = ‖t‖ ^ 2 := by
      rw [← Real.rpow_natCast ‖t‖ (j + 1), ← Real.rpow_mul (norm_nonneg _)]
      have : ((j + 1 : ℕ) : ℝ) * e = ((2 : ℕ) : ℝ) := by
        rw [he]
        push_cast
        field_simp
      rw [this, Real.rpow_natCast]
    calc ‖t‖ ^ 2 = (‖t‖ ^ (j + 1)) ^ e := e1.symm
      _ ≤ ((1 / a) * H) ^ e := Real.rpow_le_rpow (by positivity) hT he0
      _ = (1 / a) ^ e * (H : ℝ) ^ e :=
          Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
      _ ≤ (R0 ^ 2 + (1 / a) ^ e) * (H : ℝ) ^ e := by nlinarith [sq_nonneg R0]
  · have : ‖t‖ ^ 2 ≤ R0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h.le 2
    nlinarith [sq_nonneg R0]

/-- Uniform version over a finite set of families. -/
lemma high_families (F : Finset (Fin 4 → ℂ[X])) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 1 ≤ H → ∀ p ∈ F, ∀ i, j < (p i).natDegree → ∀ t : ℂ,
      (∀ i, ‖(p i).eval t‖ ≤ H) → ‖t‖ ^ 2 ≤ C * (H : ℝ) ^ (2 / ((j : ℝ) + 1)) := by
  classical
  have hq : ∀ q : ℂ[X], ∃ C : ℝ, 0 ≤ C ∧ (j < q.natDegree → ∀ H : ℕ, 1 ≤ H → ∀ t : ℂ,
      ‖q.eval t‖ ≤ H → ‖t‖ ^ 2 ≤ C * (H : ℝ) ^ (2 / ((j : ℝ) + 1))) := by
    intro q
    by_cases h : j < q.natDegree
    · obtain ⟨C, hC, hb⟩ := high_family q j h
      exact ⟨C, hC, fun _ => hb⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  choose Cq hCq hb using hq
  refine ⟨∑ p ∈ F, ∑ i, Cq (p i), Finset.sum_nonneg (fun p _ =>
    Finset.sum_nonneg (fun i _ => hCq _)), fun H hH p hp i hi t ht => ?_⟩
  have h1 := hb (p i) hi H hH t (ht i)
  have hHe : 0 ≤ (H : ℝ) ^ (2 / ((j : ℝ) + 1)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2 : Cq (p i) ≤ ∑ i, Cq (p i) :=
    Finset.single_le_sum (fun i _ => hCq (p i)) (Finset.mem_univ i)
  have h3 : ∑ i, Cq (p i) ≤ ∑ p ∈ F, ∑ i, Cq (p i) :=
    Finset.single_le_sum (f := fun p => ∑ i, Cq (p i))
      (fun p _ => Finset.sum_nonneg (fun i _ => hCq _)) hp
  nlinarith

/-- Assembly of `CountData` from the finite family set and the two bounds. -/
theorem countData_of (ω : ℂ) (Zs : Set (Fin 4 → ℂ)) (j : ℕ) (hj : 0 < j)
    (F : Finset (Fin 4 → ℂ[X]))
    (hF : ∀ p ∈ F, p 0 = X ∧ (∃ i, j ≤ (p i).natDegree) ∧
      ∀ t, InL ω t → (fun i => (p i).eval t) ∈ Zs ∧ ∀ i, InL ω ((p i).eval t))
    (hmin : ∃ p ∈ F, ∀ i, (p i).natDegree ≤ j)
    (α0 β Cη Cβ : ℝ) (hα0 : 0 ≤ α0) (hβ : 0 ≤ β) (hCη : 0 ≤ Cη)
    (hexp : max α0 (2 / ((j : ℝ) + 1)) + β < 2 / (j : ℝ))
    (hrest : ∀ H : ℕ, 1 ≤ H → ∀ v ∈ Zs, (∀ i, InL ω (v i) ∧ ‖v i‖ ≤ H) →
      (∃ p ∈ F, v = fun i => (p i).eval (v 0)) ∨ ‖v 0‖ ^ 2 ≤ Cη * (H : ℝ) ^ α0)
    (hmult : ∀ H : ℕ, 1 ≤ H → ∀ t : ℂ,
      ({v | (v ∈ Zs ∧ ∀ i, InL ω (v i) ∧ ‖v i‖ ≤ H) ∧ v 0 = t}.ncard : ℝ) ≤
        Cβ * (H : ℝ) ^ β) :
    CountData ω Zs j := by
  classical
  obtain ⟨C, hC0, hC⟩ := high_families F j
  set U := F.filter (fun p => ∀ i, (p i).natDegree ≤ j) with hU
  set α := max α0 (2 / ((j : ℝ) + 1)) with hα
  refine ⟨U, ?_, ?_, α, β, Cη + C, Cβ, le_max_of_le_left hα0, hβ, hexp, by linarith, ?_, hmult⟩
  · obtain ⟨p, hp, hpj⟩ := hmin
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hpj⟩⟩
  · intro p hp
    obtain ⟨hpF, hpj⟩ := Finset.mem_filter.1 hp
    obtain ⟨h0, ⟨i, hi⟩, hz⟩ := hF p hpF
    refine ⟨h0, hpj, ⟨i, ?_⟩, hz⟩
    have hdeg : (p i).natDegree = j := le_antisymm (hpj i) hi
    have hne : p i ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hdeg
      omega
    rw [← hdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.2 hne
  · intro H hH v hv hbox
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hA0 : (H : ℝ) ^ α0 ≤ (H : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hH1 (le_max_left _ _)
    have hA1 : (H : ℝ) ^ (2 / ((j : ℝ) + 1)) ≤ (H : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hH1 (le_max_right _ _)
    have hpos : 0 ≤ (H : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rcases hrest H hH v hv hbox with ⟨p, hpF, hvp⟩ | h
    · by_cases hpU : p ∈ U
      · exact Or.inl ⟨p, hpU, hvp⟩
      · right
        have : ¬ ∀ i, (p i).natDegree ≤ j := fun h' => hpU (Finset.mem_filter.2 ⟨hpF, h'⟩)
        push_neg at this
        obtain ⟨i, hi⟩ := this
        have hb : ∀ i, ‖(p i).eval (v 0)‖ ≤ H := by
          intro i'
          have := (hbox i').2
          rw [hvp] at this
          exact this
        have := hC H hH p hpF i hi (v 0) hb
        nlinarith
    · right
      nlinarith

end SurfaceImaginaryGrowth
