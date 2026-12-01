import New.Reduction.Zeros.RayLogDerivUniform
import New.Reduction.Zeros.RayFamilyWeight
import New.Reduction.Zeros.TentSums

/-!
# The prime ideal theorem for a finite family of ray class characters, in tent form

Let `k` be a number field. There is one constant `C` such that for every nonzero modulus `m` and
every finite family `χ i` of ray class characters of modulus `m` whose summed von Mangoldt
weights are real, the tent sum on the logarithmic interval `(V, V + 1/4)` of the averaged weight
`n ↦ (∑ i, Λ_{χ i}(n)) / #ι` is the main term `(#principal / #ι) · 8 (e^{1/8} - 1)² · e^V` up to
`C · log (N m + 3) · (V + 1) · e^{(125/128) V}`, for every `V ≥ 1`.

The constant does not depend on the modulus, the family or `V`. The proof uses the half-plane
`re s > 31 / 32` without zeros through `New.norm_logDeriv_entireRayHeckeL_le_uniform` and the
Tauberian inequality `New.abs_tentSum_sub_le`.
-/

noncomputable section

open Complex Real Set Filter Topology NumberField Finset
open DedekindZetaZeroFree
open ArithmeticFunction (vonMangoldt)
open scoped Classical

namespace New

variable {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}

/-- The Dirichlet series of the averaged weight: a pole at `1` with the share of principal
characters as residue, minus the mean logarithmic derivative. -/
lemma LSeries_rayFamilyWeight (hm : m ≠ ⊥) {ι : Type} [Fintype ι] [Nonempty ι]
    (χ : ι → RayClassCharacter k m)
    (hreal : ∀ n, (∑ i, vonMangoldtRay k (χ i) n).im = 0) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (rayFamilyWeight χ n : ℂ)) s =
      (rayFamilyPrincipalShare χ : ℂ) / (s - 1) +
        -(∑ i, logDeriv (entireRayHeckeL k (χ i)) s) / Fintype.card ι := by
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcoe (n : ℕ) : (rayFamilyWeight χ n : ℂ) =
      (∑ i, vonMangoldtRay k (χ i) n) / Fintype.card ι := by
    rw [rayFamilyWeight, Complex.ofReal_div, Complex.ofReal_natCast]
    congr 1
    exact Complex.ext (by simp) (by simp [hreal n])
  have hsum : LSeriesHasSum (fun n ↦ ∑ i, vonMangoldtRay k (χ i) n) s
      (∑ i : ι, ((if (χ i).IsPrincipal then 1 else 0) / (s - 1) -
        logDeriv (entireRayHeckeL k (χ i)) s)) := by
    have h (i : ι) := (isEntireRayHeckeL_entireRayHeckeL k hm (χ i)).LSeriesHasSum_vonMangoldtRay
      (rayClassCharacter_norm_le_one' hm (χ i)) hs
    unfold LSeriesHasSum at h ⊢
    have := hasSum_sum (s := (univ : Finset ι)) fun i _ ↦ h i
    refine this.congr_fun fun n ↦ ?_
    simp only [LSeries.term]
    split_ifs with hn
    · simp
    · rw [Finset.sum_div]
  have hdiv : LSeriesHasSum (fun n ↦ (rayFamilyWeight χ n : ℂ)) s
      ((∑ i : ι, ((if (χ i).IsPrincipal then 1 else 0) / (s - 1) -
        logDeriv (entireRayHeckeL k (χ i)) s)) / Fintype.card ι) := by
    unfold LSeriesHasSum at hsum ⊢
    refine (hsum.div_const (Fintype.card ι : ℂ)).congr_fun fun n ↦ ?_
    simp only [LSeries.term, hcoe]
    split_ifs with hn
    · simp
    · ring
  rw [hdiv.LSeries_eq, rayFamilyPrincipalShare, Finset.sum_sub_distrib, sub_div,
    ← Finset.sum_div, Finset.sum_boole]
  push_cast
  field_simp
  ring

/-- **The prime ideal theorem for a finite family of ray class characters, in tent form, with a
constant that depends on the field only.** -/
theorem abs_tentSum_rayFamilyWeight_sub_le (k : Type) [Field k] [NumberField k] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : Ideal (𝓞 k)) (_ : m ≠ ⊥) {ι : Type} [Fintype ι] [Nonempty ι]
      (χ : ι → RayClassCharacter k m),
      (∀ n, (∑ i, vonMangoldtRay k (χ i) n).im = 0) → ∀ V : ℝ, 1 ≤ V →
        |tentSum (rayFamilyWeight χ) V -
            rayFamilyPrincipalShare χ * (8 * (Real.exp (1 / 8) - 1) ^ 2) * Real.exp V| ≤
          C * Real.log ((Ideal.absNorm m : ℝ) + 3) * (V + 1) * Real.exp (125 / 128 * V) := by
  obtain ⟨K, hK, hKb⟩ := norm_logDeriv_entireRayHeckeL_le_uniform k
  set d : ℝ := (Module.finrank ℚ k : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨64 * (3 * d + 1 + 153 * K), by positivity, fun m hm ι _ _ χ hreal V hV ↦ ?_⟩
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hcardC : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm m := by
    have : Ideal.absNorm m ≠ 0 := fun h ↦ hm (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  set Q : ℝ := (Ideal.absNorm m : ℝ) + 3
  have hQ : 4 ≤ Q := by dsimp only [Q]; linarith
  have hlogQ : 1 ≤ Real.log Q := by
    have h4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_gt_d9
      push_cast
      linarith
    exact h4.trans (Real.log_le_log (by norm_num) hQ)
  set G : ℂ → ℂ := fun s ↦ -(∑ i, logDeriv (entireRayHeckeL k (χ i)) s) / Fintype.card ι
  have hp0 : 0 ≤ rayFamilyPrincipalShare χ := by
    rw [rayFamilyPrincipalShare]; positivity
  have hp1 : rayFamilyPrincipalShare χ ≤ 1 := by
    rw [rayFamilyPrincipalShare, div_le_one hcard]
    exact_mod_cast (Finset.card_le_univ _)
  have hG (s : ℂ) (hs : 249 / 256 ≤ s.re) :
      DifferentiableAt ℂ G s ∧ ‖G s‖ ≤ K * Real.log (Q + |s.im|) := by
    have hnz (i : ι) : entireRayHeckeL k (χ i) s ≠ 0 :=
      entireRayHeckeL_ne_zero_of_re_gt k hm (χ i) (by linarith)
    have han (i : ι) : AnalyticAt ℂ (logDeriv (entireRayHeckeL k (χ i))) s := by
      have h1 := analyticAt_entireRayHeckeL k (χ i) s
      exact h1.deriv.div h1 (hnz i)
    refine ⟨?_, ?_⟩
    · have : AnalyticAt ℂ G s := by
        dsimp only [G]
        exact ((Finset.analyticAt_fun_sum _ fun i _ ↦ han i).neg).div analyticAt_const hcardC
      exact this.differentiableAt
    · dsimp only [G]
      rw [norm_div, norm_neg, Complex.norm_natCast, div_le_iff₀ hcard]
      calc ‖∑ i, logDeriv (entireRayHeckeL k (χ i)) s‖
          ≤ ∑ i : ι, ‖logDeriv (entireRayHeckeL k (χ i)) s‖ := norm_sum_le _ _
        _ ≤ ∑ _i : ι, K * Real.log (Q + |s.im|) :=
            Finset.sum_le_sum fun i _ ↦
              hKb m hm (χ i) (rayClassCharacter_norm_le_one' hm (χ i)) s hs
        _ = K * Real.log (Q + |s.im|) * Fintype.card ι := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have key := abs_tentSum_sub_le (a := rayFamilyWeight χ) (D := d) (K := K) (Q := Q) (G := G)
    (abs_rayFamilyWeight_le hm χ) hp0 hp1 hQ hK.le
    (fun s hs ↦ LSeries_rayFamilyWeight hm χ hreal hs) hG hV
  refine key.trans ?_
  have hexp : 0 ≤ (V + 1) * Real.exp (125 / 128 * V) := by positivity
  have hcoef : 3 * d + 1 + 153 * K * Real.log Q ≤ (3 * d + 1 + 153 * K) * Real.log Q := by
    nlinarith
  calc 64 * (3 * d + 1 + 153 * K * Real.log Q) * (V + 1) * Real.exp (125 / 128 * V)
      = 64 * (3 * d + 1 + 153 * K * Real.log Q) * ((V + 1) * Real.exp (125 / 128 * V)) := by ring
    _ ≤ 64 * ((3 * d + 1 + 153 * K) * Real.log Q) * ((V + 1) * Real.exp (125 / 128 * V)) := by
        gcongr
    _ = 64 * (3 * d + 1 + 153 * K) * Real.log Q * (V + 1) * Real.exp (125 / 128 * V) := by ring

end New

end
