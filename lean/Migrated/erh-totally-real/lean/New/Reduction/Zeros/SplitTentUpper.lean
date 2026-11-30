import New.Reduction.Zeros.RayFamilyTent
import New.Reduction.Data.FixedRayLevelWindow

/-!
# An upper bound for the split-prime tent sum of a number field

For every number field `J` there is `C` with
`[J : ℚ] · levelSplitTent J V ≤ 8 (e^{1/8} - 1)² e^V + C (V + 1) e^{(125/128) V}` for `V ≥ 1`.
A prime `p` that splits completely in `J` has `[J : ℚ]` primes of degree one above it, and the
tent sum of all primes of degree one of `J` is given by the prime ideal theorem for the trivial
character of `J`. No assumption that `J` is Galois over `ℚ` is made.
-/

noncomputable section

open Complex Real Set Filter NumberField Finset
open DedekindZetaZeroFree
open scoped Classical

namespace New

/-- The trivial ray class character of a number field, as a one-member family. -/
def trivialRayFamily (J : Type) [Field J] [NumberField J] :
    Unit → RayClassCharacter J (Ideal.span {((1 : ℕ) : 𝓞 J)}) :=
  fun _ ↦ normRayClassChar J (1 : DirichletCharacter ℂ 1)

lemma isIndicatorFamily_trivialRayFamily (J : Type) [Field J] [NumberField J] :
    IsIndicatorFamily (trivialRayFamily J) {I | I ≠ ⊥} := by
  intro I
  simp only [trivialRayFamily, Finset.univ_unique, Finset.sum_singleton, Fintype.card_unit,
    Nat.cast_one, Set.mem_ofPred_eq]
  rw [normRayClassChar_apply]
  by_cases hI : I = ⊥
  · simp [hI]
  · simp only [hI, ↓reduceIte, ne_eq, not_false_eq_true]
    exact MulChar.one_apply (isUnit_of_subsingleton _)

lemma span_one_ne_bot (J : Type) [Field J] [NumberField J] :
    Ideal.span {((1 : ℕ) : 𝓞 J)} ≠ ⊥ := by
  rw [ne_eq, Ideal.span_singleton_eq_bot]
  simp

/-- The weight of the trivial family at a prime that splits completely is `[J : ℚ] log p`. -/
lemma rayFamilyWeight_trivial_of_splitsCompletely (J : Type) [Field J] [NumberField J] {p : ℕ}
    (hp : p.Prime) (hs : SplitsCompletely J p) :
    rayFamilyWeight (trivialRayFamily J) p = (Module.finrank ℚ J : ℝ) * Real.log p := by
  have : Fact p.Prime := ⟨hp⟩
  have hf : ∀ w ∈ finPlacesAbove J p,
      w.asIdeal.inertiaDeg ℤ = 1 ∧ w.asIdeal ∈ {I : Ideal (𝓞 J) | I ≠ ⊥} := fun w hw ↦
    ⟨hs.inertiaDeg_eq_one ((mem_finPlacesAbove_iff hp).1 hw), w.ne_bot⟩
  rw [(isIndicatorFamily_trivialRayFamily J).rayFamilyWeight_prime hp,
    ← hs.card_finPlacesAbove hp]
  congr 2
  apply congrArg Finset.card
  ext w
  simp only [Finset.mem_filter]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hf w h⟩⟩

/-- **Upper bound for the split-prime tent sum.** -/
theorem finrank_mul_levelSplitTent_le (J : Type) [Field J] [NumberField J] :
    ∃ C : ℝ, 0 < C ∧ ∀ V : ℝ, 1 ≤ V →
      (Module.finrank ℚ J : ℝ) * levelSplitTent J V ≤
        levelTentConstant * Real.exp V + C * (V + 1) * Real.exp (125 / 128 * V) := by
  obtain ⟨C, hC, hfam⟩ := abs_tentSum_rayFamilyWeight_sub_le J
  have hlog4 : 0 < Real.log (((Ideal.absNorm (Ideal.span {((1 : ℕ) : 𝓞 J)}) : ℕ) : ℝ) + 3) :=
    Real.log_pos (by
      have : (0 : ℝ) ≤ ((Ideal.absNorm (Ideal.span {((1 : ℕ) : 𝓞 J)}) : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      linarith)
  set Lg : ℝ := Real.log (((Ideal.absNorm (Ideal.span {((1 : ℕ) : 𝓞 J)}) : ℕ) : ℝ) + 3)
  refine ⟨C * Lg, by positivity, fun V hV ↦ ?_⟩
  have hind := isIndicatorFamily_trivialRayFamily J
  set a := rayFamilyWeight (trivialRayFamily J)
  have ha_nn (n : ℕ) : 0 ≤ a n := hind.rayFamilyWeight_nonneg n
  have hkey := hfam _ (span_one_ne_bot J) (trivialRayFamily J)
    (fun n ↦ hind.im_sum_vonMangoldtRay n) V hV
  have hshare0 : 0 ≤ rayFamilyPrincipalShare (trivialRayFamily J) := by
    rw [rayFamilyPrincipalShare]; positivity
  have hshare : rayFamilyPrincipalShare (trivialRayFamily J) ≤ 1 := by
    rw [rayFamilyPrincipalShare, div_le_one (by simp)]
    exact_mod_cast Finset.card_le_univ _
  have hc0 : 0 ≤ 8 * (Real.exp (1 / 8) - 1) ^ 2 * Real.exp V := by positivity
  -- the tent sum dominates the contribution of the primes that split completely
  have hlower : (Module.finrank ℚ J : ℝ) * levelSplitTent J V ≤ tentSum a V := by
    rw [levelSplitTent, Finset.mul_sum, tentSum]
    have hsub : levelRayWindow J V ⊆ Finset.Icc 1 ⌊Real.exp (V + 1 / 4)⌋₊ := by
      intro p hp
      obtain ⟨hpI, hprime, -, hlog⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_Icc.mpr ⟨hprime.one_lt.le, Nat.le_floor ?_⟩
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      rw [← Real.exp_log hp0]
      exact Real.exp_le_exp.mpr hlog.2.le
    calc ∑ p ∈ levelRayWindow J V, (Module.finrank ℚ J : ℝ) * levelTentWeight V p
        = ∑ p ∈ levelRayWindow J V, a p * max 0 (1 - 8 * |Real.log p - V - 1 / 8|) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          obtain ⟨-, hprime, hsplit, -⟩ := Finset.mem_filter.mp hp
          rw [levelTentWeight]
          change _ = rayFamilyWeight (trivialRayFamily J) p * _
          rw [rayFamilyWeight_trivial_of_splitsCompletely J hprime hsplit]
          ring
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp (V + 1 / 4)⌋₊,
            a n * max 0 (1 - 8 * |Real.log n - V - 1 / 8|) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
            mul_nonneg (ha_nn n) (le_max_left _ _)
  have hupper : tentSum a V ≤ 8 * (Real.exp (1 / 8) - 1) ^ 2 * Real.exp V +
      C * Lg * (V + 1) * Real.exp (125 / 128 * V) := by
    have h1 : tentSum a V - rayFamilyPrincipalShare (trivialRayFamily J) *
        (8 * (Real.exp (1 / 8) - 1) ^ 2) * Real.exp V ≤
          C * Lg * (V + 1) * Real.exp (125 / 128 * V) := (abs_le.mp hkey).2
    have h2 : rayFamilyPrincipalShare (trivialRayFamily J) * (8 * (Real.exp (1 / 8) - 1) ^ 2) *
        Real.exp V ≤ 8 * (Real.exp (1 / 8) - 1) ^ 2 * Real.exp V := by
      have h3 := mul_le_mul_of_nonneg_right hshare hc0
      rw [one_mul] at h3
      calc rayFamilyPrincipalShare (trivialRayFamily J) * (8 * (Real.exp (1 / 8) - 1) ^ 2) *
            Real.exp V
          = rayFamilyPrincipalShare (trivialRayFamily J) *
              (8 * (Real.exp (1 / 8) - 1) ^ 2 * Real.exp V) := by ring
        _ ≤ _ := h3
    linarith
  rw [levelTentConstant]
  exact hlower.trans hupper

end New

end
