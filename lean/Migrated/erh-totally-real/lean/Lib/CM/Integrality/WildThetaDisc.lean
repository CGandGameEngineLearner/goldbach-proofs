import Lib.General.Algebra.IntegralPowerSeries
import Lib.General.Algebra.PowerSeriesSector
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# Split wild closed polydisc for a theta generator (R1 ray/cube algebra)

This file formalises the multiplicative ray/cube closed-polydisc theorem of R1
(`GoldbachResearch` PR `#1236`, `wild-ray-comparison.md` eqs. (1)–(3) & `v5-M9-erh-2.md`
eqs. (48)–(50)) over an arbitrary ultrametric normed field `K` (including `ℂ_[p]` for every
prime `p`, including `p = 2` and arbitrary wild ramification).

1. **Bivariate sector/cube bound (`integral_scale_of_integral_quotients`,
   `integral_scale_of_section_comparisons`):** Splitting a normalized bivariate series `F`
   (`constantCoeff F = 1`) into its three additive sectors (`d 1 < d 0`, `d 0 < d 1`,
   `d 0 = d 1`) via `New.PowerSeriesSector`:
   - On `d 1 < d 0` and `d 0 < d 1`, the adjoint comparison `F(α X, Y) / F(X, β Y)` with
     `0 < ‖α‖ = ‖β‖ < 1` forces distinct norms on every nonconstant term, so ultrametric
     induction proves integrality of both off-diagonal sectors at scale `‖x‖ * ‖y‖ ≤ ‖α‖`.
   - On the diagonal `d 0 = d 1`, combining the adjoint comparison at `(u, v)` with the
     cubical comparison `F(v X, Y) F((u - v) X, Y) / F(u X, Y)` yields integrality of
     `F((u - v) X, Y)` on the diagonal, covering all common powers at scale `‖x‖ * ‖y‖ ≤ ‖u - v‖`.
   - For a local section `F` with integral 1D axes, the inverse cube of its mixed Poincaré
     quotient `mixedPart F` coincides with the section's third difference `sectionInverseCube F u v`.
2. **Multi-variable cubical face reassembly (`integral_rescale_of_poincare_comparisons`,
   `HasIntegralCube`, `integral_rescale_of_integralCube_adjoint`):**
   A single universal 3-copy cubical comparison `HasIntegralCube F` supplies both the 3-face cube
   quotients `cubeFaceQuotient` and the collinear inverse cubical defects `sectionInverseCube`,
   recovering integrality of `F.rescale a` in arbitrarily many marked coordinates `R` from its 1D
   faces, pure 2D faces, and mixed adjoint Poincaré comparisons, with zero factor-counting loss.
3. **Cyclotomic Herbrand constant & non-Galois uniformizer descent (`herbrandCyclotomicConst`,
   `herbrandPsi_le_herbrandCyclotomicConst`, `norm_sub_uniformizer_descent_ge`,
   `ramified-base-algebra.md` eqs. (4)–(6)):**
   Bounds `1 + ψ_{M_s/K}(B) ≤ C := 1 + D (p^B - 1)` in a cyclotomic tower over a fixed primitive
   normal closure `M_0`, and descends the uniformizer separation `p ^ (-C / (h · e)) ≤ ‖y_M - r‖`
   from `M_s` to `p ^ (-C / e) ≤ ‖u - v‖` on any (possibly non-Galois) completion `L_s`.
4. **Uniform extra radius `Δ = C / (2 e)` (`integral_rescale_of_splitWild_uniformRadius`,
   `integral_rescale_of_splitWild_tower`, `v5-M9-erh-2.md` eq. (50)):**
   Specialises the multi-variable theorem to uniform extra valuation `Δ = C / (2 e)` (`C ≥ 1`,
   `e > 0`, and in particular `C = 1 + D (p^B - 1)` from the cyclotomic tower descent).
-/

namespace New.WildThetaDisc

open MvPowerSeries Finset IsUltrametricDist PowerSeriesSector
open scoped Classical

variable {K R : Type*} [NormedField K]

/-- All Taylor coefficients of a multivariate formal power series lie in the valuation ring. -/
abbrev IntegralCoeffs (F : MvPowerSeries R K) : Prop := ∀ d, ‖coeff d F‖ ≤ 1

/-- Dilation by scalars `x`, `y` on two marked Lie lines. -/
noncomputable abbrev scale (x y : K) : MvPowerSeries (Fin 2) K →+* MvPowerSeries (Fin 2) K :=
  rescale ![x, y]

private abbrev Index2 := Fin 2 →₀ ℕ

private def leftHeavy (d : Index2) : Prop := d 1 < d 0
private def rightHeavy (d : Index2) : Prop := d 0 < d 1

private theorem coeff_scale (F : MvPowerSeries (Fin 2) K) (x y : K) (d : Index2) :
    coeff d (scale x y F) = x ^ (d 0) * y ^ (d 1) * coeff d F := by
  rw [coeff_rescale, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  rfl

private theorem scale_const (F : MvPowerSeries (Fin 2) K) (a b : K) :
    constantCoeff (scale a b F) = constantCoeff F := by
  change coeff 0 (scale a b F) = coeff 0 F
  rw [coeff_scale]
  simp

private theorem scale_scale (F : MvPowerSeries (Fin 2) K) (a b c d : K) :
    scale a b (scale c d F) = scale (a * c) (b * d) F := by
  ext n
  simp only [coeff_scale, mul_pow]
  ring

private noncomputable abbrev integers (K : Type*) [NormedField K] [IsUltrametricDist K] :
    Subring K :=
  (NormedField.valuation (K := K)).integer

/-- Integral coefficients are equivalent to membership in the range of the valuation-ring map. -/
theorem integralCoeffs_iff_mem_range [IsUltrametricDist K] {F : MvPowerSeries R K} :
    IntegralCoeffs F ↔ F ∈ (map (σ := R) (integers K).subtype).range := by
  constructor
  · intro h
    exact ⟨fun d ↦ ⟨coeff d F, h d⟩, rfl⟩
  · rintro ⟨V, rfl⟩ d
    exact (coeff d V).property

private theorem integralCoeffs_mul [IsUltrametricDist K] {F G : MvPowerSeries R K}
    (hF : IntegralCoeffs F) (hG : IntegralCoeffs G) : IntegralCoeffs (F * G) :=
  integralCoeffs_iff_mem_range.mpr ((map (integers K).subtype).range.mul_mem
    (integralCoeffs_iff_mem_range.mp hF) (integralCoeffs_iff_mem_range.mp hG))

private theorem integralCoeffs_cancel [IsUltrametricDist K] {F G : MvPowerSeries R K}
    (hg : constantCoeff G = 1) (hG : IntegralCoeffs G) (h : IntegralCoeffs (F * G)) :
    IntegralCoeffs F := by
  obtain ⟨V, rfl⟩ := integralCoeffs_iff_mem_range.mp hG
  have hv : constantCoeff V = 1 :=
    Subtype.ext (show ((constantCoeff V : integers K) : K) = 1 from hg)
  have iden := congrArg (map (integers K).subtype) (mul_invOfUnit V 1 hv)
  rw [map_mul, map_one] at iden
  apply integralCoeffs_iff_mem_range.mpr
  rw [← mul_one F, ← iden, ← mul_assoc]
  exact (map (integers K).subtype).range.mul_mem (integralCoeffs_iff_mem_range.mp h) ⟨_, rfl⟩

/-- Scaling by elements of norm at most `1` preserves integrality of coefficients. -/
theorem integralCoeffs_rescale {F : MvPowerSeries R K} (hF : IntegralCoeffs F)
    {s : R → K} (hs : ∀ i, ‖s i‖ ≤ 1) : IntegralCoeffs (rescale s F) := by
  intro d
  rw [coeff_rescale, norm_mul, Finsupp.prod, norm_prod]
  have hp : (∏ i ∈ d.support, ‖s i ^ d i‖) ≤ 1 := by
    simpa using prod_le_prod₀ (g := fun _ : R ↦ (1 : ℝ))
      (fun i (_ : i ∈ d.support) ↦ norm_nonneg (s i ^ d i))
      (fun i _ ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hs i))
  exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (by simpa using hF d)

private inductive Region | left | right | diagonal

private noncomputable def proj (r : Region) (F : MvPowerSeries (Fin 2) K) :
    MvPowerSeries (Fin 2) K :=
  match r with
  | .left => factor leftHeavy F
  | .right => factor rightHeavy (factor (fun d ↦ ¬ leftHeavy d) F)
  | .diagonal => factor (fun d ↦ ¬ rightHeavy d) (factor (fun d ↦ ¬ leftHeavy d) F)

private theorem constant_proj (r : Region) (F : MvPowerSeries (Fin 2) K) :
    constantCoeff (proj r F) = 1 := by
  cases r <;> exact (factor_spec _ _).1

private theorem proj_mul (r : Region) {F G : MvPowerSeries (Fin 2) K}
    (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) :
    proj r (F * G) = proj r F * proj r G := by
  have hL : ∀ a b, leftHeavy a → leftHeavy b → leftHeavy (a + b) := fun _ _ ↦ add_lt_add
  have hLc : ∀ a b, ¬ leftHeavy a → ¬ leftHeavy b → ¬ leftHeavy (a + b) := by
    simp only [leftHeavy, not_lt, Finsupp.add_apply]; exact fun _ _ ↦ add_le_add
  have hR : ∀ a b, rightHeavy a → rightHeavy b → rightHeavy (a + b) := fun _ _ ↦ add_lt_add
  have hRc : ∀ a b, ¬ rightHeavy a → ¬ rightHeavy b → ¬ rightHeavy (a + b) := by
    simp only [rightHeavy, not_lt, Finsupp.add_apply]; exact fun _ _ ↦ add_le_add
  cases r with
  | left => exact factor_mul _ hL hLc hF hG
  | right =>
    unfold proj
    rw [factor_mul _ hLc (by simpa only [not_not] using hL) hF hG]
    exact factor_mul _ hR hRc (factor_spec _ _).1 (factor_spec _ _).1
  | diagonal =>
    unfold proj
    rw [factor_mul _ hLc (by simpa only [not_not] using hL) hF hG]
    exact factor_mul _ hRc (by simpa only [not_not] using hR) (factor_spec _ _).1 (factor_spec _ _).1

private theorem proj_scale (r : Region) (a b : K) {F : MvPowerSeries (Fin 2) K}
    (hF : constantCoeff F = 1) : proj r (scale a b F) = scale a b (proj r F) := by
  cases r <;> simp only [proj, scale, factor_rescale _ _ hF, factor_rescale _ _ (factor_spec _ _).1]

private theorem integral_proj [IsUltrametricDist K] (r : Region) {F : MvPowerSeries (Fin 2) K}
    (hF : IntegralCoeffs F) : IntegralCoeffs (proj r F) := by
  cases r <;>
    first
    | exact coeff_factor_mem (integers K) _ hF
    | exact coeff_factor_mem (integers K) _ (coeff_factor_mem (integers K) _ hF)

private theorem boundary_support (F : MvPowerSeries (Fin 2) K) :
    Supported (fun d : Index2 ↦ d 0 = d 1) (proj .diagonal F) := by
  let T := fun d ↦ ¬ leftHeavy d
  have hs := (factor_spec T F).2.factor
    (show ∀ a b, T a → T b → T (a + b) by
      simp only [T, leftHeavy, not_lt, Finsupp.add_apply]; exact fun _ _ ↦ add_le_add)
    (fun d ↦ ¬ rightHeavy d)
  have ht := (factor_spec (fun d ↦ ¬ rightHeavy d) (factor T F)).2
  intro d hd h
  by_cases hl : d 1 < d 0
  · exact hs d hd (not_not_intro hl)
  · exact ht d hd (not_not_intro (show d 0 < d 1 by omega))

private theorem boundary_scales (F : MvPowerSeries (Fin 2) K) (b : K) :
    scale b 1 (proj .diagonal F) = scale 1 b (proj .diagonal F) := by
  ext d
  by_cases h : d 0 = d 1
  · rw [coeff_scale, coeff_scale, h]; simp
  · rw [coeff_scale, coeff_scale, boundary_support F d (by rintro rfl; exact h rfl) h]; simp

private theorem integral_of_norm_ne [IsUltrametricDist K] {X Y U : MvPowerSeries (Fin 2) K}
    (hy : constantCoeff Y = 1) (hu : constantCoeff U = 1)
    (eqn : X = Y * U) (hU : IntegralCoeffs U)
    (sep : ∀ d, d ≠ 0 → coeff d Y ≠ 0 → ‖coeff d X‖ ≠ ‖coeff d Y‖) :
    IntegralCoeffs X ∧ IntegralCoeffs Y := by
  classical
  suffices hY : IntegralCoeffs Y from ⟨eqn ▸ integralCoeffs_mul hY hU, hY⟩
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    by_cases hd : d = 0
    · simp [hd, coeff_zero_eq_constantCoeff_apply, hy]
    by_cases hz : coeff d Y = 0
    · simp [hz]
    have hm : (d, 0) ∈ antidiagonal d := mem_antidiagonal.mpr (add_zero d)
    have he := congrArg (coeff d) eqn
    rw [coeff_mul, ← insert_erase hm, sum_insert (notMem_erase _ _),
      coeff_zero_eq_constantCoeff_apply, hu, mul_one] at he
    have hb : ‖coeff d X - coeff d Y‖ ≤ 1 := by
      rw [he, add_sub_cancel_left]
      apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
      rintro ⟨a, b⟩ hab
      obtain ⟨hne, heq⟩ := mem_erase.mp hab
      obtain rfl := mem_antidiagonal.mp heq
      have hb' : b ≠ 0 := by rintro rfl; simp at hne
      have ha := ih a (lt_add_of_pos_right _ (pos_iff_ne_zero.mpr hb'))
      exact (integers K).mul_mem ha (hU b)
    have hs := sep d hd hz
    rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm (by simpa using hs), norm_neg] at hb
    exact (le_max_right _ _).trans hb

private theorem integral_scale_of_weights {F : MvPowerSeries (Fin 2) K} {a b x y : K}
    (H : IntegralCoeffs (scale a b F))
    (h : ∀ d : Index2, coeff d F ≠ 0 → ‖x‖ ^ (d 0) * ‖y‖ ^ (d 1) ≤ ‖a‖ ^ (d 0) * ‖b‖ ^ (d 1)) :
    IntegralCoeffs (scale x y F) := by
  intro d
  have hi := H d
  rw [coeff_scale, norm_mul, norm_mul, norm_pow, norm_pow] at hi ⊢
  by_cases hz : coeff d F = 0
  · simp [hz]
  exact (mul_le_mul_of_nonneg_right (h d hz) (norm_nonneg _)).trans hi

private theorem weight_le {x y b : K} (hx : ‖x‖ ≤ 1) (hxy : ‖x‖ * ‖y‖ ≤ ‖b‖)
    {r s : ℕ} (hrs : s ≤ r) : ‖x‖ ^ r * ‖y‖ ^ s ≤ ‖b‖ ^ s :=
  calc
    ‖x‖ ^ r * ‖y‖ ^ s ≤ ‖x‖ ^ s * ‖y‖ ^ s :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) hx hrs) (by positivity)
    _ = (‖x‖ * ‖y‖) ^ s := (mul_pow _ _ _).symm
    _ ≤ ‖b‖ ^ s := pow_le_pow_left₀ (by positivity) hxy _

/-- The adjoint comparison quotient `F(α X, Y) / F(X, β Y)` on two marked Lie lines. -/
noncomputable def adjointQuotient (F : MvPowerSeries (Fin 2) K) (α β : K) :
    MvPowerSeries (Fin 2) K :=
  scale α 1 F * (scale 1 β F).invOfUnit 1

/-- The inverse cube quotient `F(v X, Y) F((u - v) X, Y) / F(u X, Y)` on the first line. -/
noncomputable def inverseCubeQuotient (F : MvPowerSeries (Fin 2) K) (u v : K) :
    MvPowerSeries (Fin 2) K :=
  (scale v 1 F * scale (u - v) 1 F) * (scale u 1 F).invOfUnit 1

/-- **Sharp bivariate ray/cube closed-disc bound (R1, `wild-ray-comparison.md` eqs. (1)–(3) /
`v5-M9-erh-2.md` eqs. (48)–(49)).** If `F(0, 0) = 1`, `0 < ‖α‖ = ‖β‖ < 1`, and the adjoint
quotients at `(α, β)` and `(u, v)` together with the inverse cube quotient at `(u, v)` are
integral, then `F(x X, y Y)` is integral for all `x, y` satisfying the exact asymmetric ray
inequalities `‖x‖ ^ r * ‖y‖ ^ s ≤ ‖α‖ ^ (min r s)` (`r ≠ s`) and `‖x‖ * ‖y‖ ≤ ‖u - v‖`. -/
theorem integral_scale_of_integral_quotients [IsUltrametricDist K] {F : MvPowerSeries (Fin 2) K}
    (hF : constantCoeff F = 1) {α β u v x y : K}
    (hpos : 0 < ‖α‖) (hlt : ‖α‖ < 1) (hnorm : ‖α‖ = ‖β‖)
    (hA : IntegralCoeffs (adjointQuotient F α β))
    (hB : IntegralCoeffs (adjointQuotient F u v))
    (hC : IntegralCoeffs (inverseCubeQuotient F u v))
    (hleft_wt : ∀ r s : ℕ, s < r → ‖x‖ ^ r * ‖y‖ ^ s ≤ ‖α‖ ^ s)
    (hright_wt : ∀ r s : ℕ, r < s → ‖x‖ ^ r * ‖y‖ ^ s ≤ ‖α‖ ^ r)
    (hsep : ‖x‖ * ‖y‖ ≤ ‖u - v‖) :
    IntegralCoeffs (scale x y F) := by
  classical
  have cancel (P Q : MvPowerSeries (Fin 2) K) (h : constantCoeff Q = 1) :
      P = Q * (P * Q.invOfUnit 1) := by
    rw [mul_left_comm, mul_invOfUnit _ _ h, mul_one]
  set A := adjointQuotient F α β
  set B := adjointQuotient F u v
  set C := inverseCubeQuotient F u v
  have adj : scale α 1 F = scale 1 β F * A := cancel _ _ ((scale_const ..).trans hF)
  have diag : scale u 1 F = scale 1 v F * B := cancel _ _ ((scale_const ..).trans hF)
  have cube : scale v 1 F * scale (u - v) 1 F = scale u 1 F * C :=
    cancel _ _ ((scale_const ..).trans hF)
  have hA₀ := congrArg constantCoeff adj
  have hB₀ := congrArg constantCoeff diag
  have hC₀ := congrArg constantCoeff cube
  simp only [scale_const, map_mul, hF, one_mul] at hA₀ hB₀ hC₀
  have separate (r : Region) (hr : Supported (fun d : Index2 ↦ d 0 ≠ d 1) (proj r F)) :
      IntegralCoeffs (scale α 1 (proj r F)) ∧ IntegralCoeffs (scale 1 β (proj r F)) := by
    have eqn := congrArg (proj r) adj
    rw [proj_mul r (by rw [scale_const, hF]) hA₀.symm, proj_scale r _ _ hF,
      proj_scale r _ _ hF] at eqn
    apply integral_of_norm_ne (by rw [scale_const, constant_proj]) (constant_proj r A)
      eqn (integral_proj r hA)
    intro d hd hY
    have hf : coeff d (proj r F) ≠ 0 := by
      intro hz
      exact hY (by rw [coeff_scale, hz, mul_zero])
    have hne : d 0 ≠ d 1 := fun h ↦ hf (hr d hd (not_not_intro h))
    simp only [coeff_scale, one_pow, one_mul, mul_one, norm_mul, norm_pow]
    rw [← hnorm]
    exact fun he ↦ hne ((pow_right_strictAnti₀ hpos hlt).injective
      (mul_right_cancel₀ (norm_ne_zero_iff.mpr hf) he))
  have hleft := fun d ↦ (factor_spec leftHeavy F).2 d
  have hright := fun d ↦ (factor_spec rightHeavy (factor (fun i ↦ ¬ leftHeavy i) F)).2 d
  have left : IntegralCoeffs (scale x y (proj .left F)) := by
    apply integral_scale_of_weights (separate .left (fun d hd h ↦ hleft d hd
      (by unfold leftHeavy; omega))).2
    intro d hf
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hd : d 1 < d 0 := by
        by_contra h
        exact hf (hleft d hd0 h)
      simpa only [norm_one, one_pow, one_mul, ← hnorm] using hleft_wt (d 0) (d 1) hd
  have right : IntegralCoeffs (scale x y (proj .right F)) := by
    apply integral_scale_of_weights (separate .right (fun d hd h ↦ hright d hd
      (by unfold rightHeavy; omega))).1
    intro d hf
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hd : d 0 < d 1 := by
        by_contra h
        exact hf (hright d hd0 h)
      simpa only [norm_one, one_pow, mul_one] using hright_wt (d 0) (d 1) hd
  have bd := congrArg (proj .diagonal) diag
  have cub := congrArg (proj .diagonal) cube
  rw [proj_mul _ (by rw [scale_const, hF]) hB₀.symm, proj_scale _ _ _ hF,
    proj_scale _ _ _ hF, ← boundary_scales F] at bd
  rw [proj_mul _ (by rw [scale_const, hF]) (by rw [scale_const, hF]),
    proj_mul _ (by rw [scale_const, hF]) hC₀.symm] at cub
  simp only [proj_scale _ _ _ hF] at cub
  rw [bd, mul_assoc] at cub
  have unit : IsUnit (scale v 1 (proj .diagonal F)) := isUnit_iff_constantCoeff.mpr
    (by rw [scale_const, constant_proj]; exact isUnit_one)
  have boundary : IntegralCoeffs (scale (u - v) 1 (proj .diagonal F)) := by
    rw [unit.mul_left_cancel cub]
    exact integralCoeffs_mul (integral_proj _ hB) (integral_proj _ hC)
  have diagonal : IntegralCoeffs (scale x y (proj .diagonal F)) := by
    apply integral_scale_of_weights boundary
    intro d hf
    have he : d 0 = d 1 := by
      by_contra h
      exact hf (boundary_support F d (by rintro rfl; exact h rfl) h)
    rw [he, ← mul_pow, norm_one, one_pow, mul_one]
    exact pow_le_pow_left₀ (by positivity) hsep _
  have parts : proj .left F * (proj .right F * proj .diagonal F) = F := by
    unfold proj
    rw [mul_complement rightHeavy (factor_spec _ _).1, mul_complement leftHeavy hF]
  rw [← parts, map_mul, map_mul]
  exact integralCoeffs_mul left (integralCoeffs_mul right diagonal)

/-- The mixed Poincaré quotient `F(X, Y) / (F(X, 0) F(0, Y))` of a normalized local section. -/
noncomputable def mixedPart (F : MvPowerSeries (Fin 2) K) : MvPowerSeries (Fin 2) K :=
  F * (scale 1 0 F * scale 0 1 F).invOfUnit 1

/-- The inverse cubical defect of a local section `F` on `(v X, 0)`, `((u - v) X, 0)`, `(0, Y)`. -/
noncomputable def sectionInverseCube (F : MvPowerSeries (Fin 2) K) (u v : K) :
    MvPowerSeries (Fin 2) K :=
  (scale u 0 F * scale v 1 F * scale (u - v) 1 F) *
    (scale u 1 F * scale v 0 F * scale (u - v) 0 F * scale 0 1 F).invOfUnit 1

private theorem mixedPart_mul_axes {F : MvPowerSeries (Fin 2) K} (hF : constantCoeff F = 1) :
    mixedPart F * (scale 1 0 F * scale 0 1 F) = F := by
  rw [mixedPart, mul_assoc, invOfUnit_mul _ 1 (by simp [scale_const, hF]), mul_one]

private theorem constant_mixedPart {F : MvPowerSeries (Fin 2) K} (hF : constantCoeff F = 1) :
    constantCoeff (mixedPart F) = 1 := by
  simpa only [map_mul, scale_const, hF, mul_one] using congrArg constantCoeff (mixedPart_mul_axes hF)

private theorem inverseCubeQuotient_mixedPart {F : MvPowerSeries (Fin 2) K}
    (hF : constantCoeff F = 1) (u v : K) :
    inverseCubeQuotient (mixedPart F) u v = sectionInverseCube F u v := by
  let P := mixedPart F
  let A z := scale z 0 F
  let Y := scale 0 1 F
  let T z := scale z 1 F
  let M z := scale z 1 P
  let C := sectionInverseCube F u v
  have ht z : M z * (A z * Y) = T z := by
    simpa only [M, A, T, Y, P, map_mul, scale_scale, mul_one, mul_zero, one_mul] using
      congrArg (scale z 1) (mixedPart_mul_axes hF)
  have hc : C * (T u * A v * A (u - v) * Y) = A u * T v * T (u - v) := by
    unfold C sectionInverseCube
    rw [mul_assoc, invOfUnit_mul _ 1 (by simp [scale_const, hF]), mul_one]
  let D := A u * A v * A (u - v) * Y ^ 2
  have hd : IsUnit D := isUnit_iff_constantCoeff.mpr (by simp [D, A, Y, scale_const, hF])
  have hm : M v * M (u - v) = C * M u := by
    apply hd.mul_right_cancel
    calc
      M v * M (u - v) * D = A u * T v * T (u - v) := by
        rw [← ht v, ← ht (u - v)]; dsimp only [D]; ring
      _ = C * (T u * A v * A (u - v) * Y) := hc.symm
      _ = C * M u * D := by rw [← ht u]; dsimp only [D]; ring
  change (M v * M (u - v)) * (M u).invOfUnit 1 = C
  rw [hm, mul_assoc, mul_invOfUnit _ 1 ((scale_const P u 1).trans (constant_mixedPart hF)), mul_one]

/-- Sharp bivariate closed-disc integrality for a local section `F` from its integral axes, adjoint
comparisons on its mixed Poincaré quotient `mixedPart F`, and its cubical defect
`sectionInverseCube F u v`, under the exact asymmetric ray inequalities of eq. (49). -/
theorem integral_scale_of_section_comparisons [IsUltrametricDist K] {F : MvPowerSeries (Fin 2) K}
    (hF : constantCoeff F = 1) (hX : IntegralCoeffs (scale 1 0 F))
    (hY : IntegralCoeffs (scale 0 1 F)) {α β u v x y : K}
    (hpos : 0 < ‖α‖) (hlt : ‖α‖ < 1) (heq : ‖α‖ = ‖β‖)
    (adj : IntegralCoeffs (adjointQuotient (mixedPart F) α β))
    (diag : IntegralCoeffs (adjointQuotient (mixedPart F) u v))
    (cube : IntegralCoeffs (sectionInverseCube F u v))
    (hleft_wt : ∀ r s : ℕ, s < r → ‖x‖ ^ r * ‖y‖ ^ s ≤ ‖α‖ ^ s)
    (hright_wt : ∀ r s : ℕ, r < s → ‖x‖ ^ r * ‖y‖ ^ s ≤ ‖α‖ ^ r)
    (hsep : ‖x‖ * ‖y‖ ≤ ‖u - v‖) : IntegralCoeffs (scale x y F) := by
  have hx : ‖x‖ ≤ 1 := by simpa using hleft_wt 1 0 Nat.zero_lt_one
  have hy : ‖y‖ ≤ 1 := by simpa using hright_wt 0 1 Nat.zero_lt_one
  rw [← inverseCubeQuotient_mixedPart hF] at cube
  have mixed := integral_scale_of_integral_quotients (constant_mixedPart hF) hpos hlt heq
    adj diag cube hleft_wt hright_wt hsep
  have restrict {G : MvPowerSeries (Fin 2) K} (hG : IntegralCoeffs G) :
      IntegralCoeffs (scale x y G) :=
    integralCoeffs_rescale hG (fun k ↦ by fin_cases k <;> assumption)
  have eq := congrArg (scale x y) (mixedPart_mul_axes hF)
  rw [map_mul, map_mul] at eq
  rw [← eq]
  exact integralCoeffs_mul mixed (integralCoeffs_mul (restrict hX) (restrict hY))

/-- Restrict a multivariate series to a coordinate face `S`, keeping its original variable names. -/
noncomputable def face (S : Finset R) (F : MvPowerSeries R K) : MvPowerSeries R K :=
  rescale (fun i ↦ if i ∈ S then 1 else 0) F

private theorem coeff_face (S : Finset R) (F : MvPowerSeries R K) (d : R →₀ ℕ) :
    coeff d (face S F) = if d.support ⊆ S then coeff d F else 0 := by
  rw [face, coeff_rescale, Finsupp.prod]
  split_ifs with h
  · rw [prod_eq_one (fun i hi ↦ by simp [h hi]), one_mul]
  · obtain ⟨i, hi, ho⟩ := not_subset.mp h
    rw [prod_eq_zero hi (by simp [ho, Finsupp.mem_support_iff.mp hi]), zero_mul]

private theorem const_face (F : MvPowerSeries R K) (S : Finset R) :
    constantCoeff (face S F) = constantCoeff F := by
  change coeff 0 (face S F) = coeff 0 F
  simp [coeff_face]

/-- The ratio of eight face values in the theorem of the cube (normalized `F(0) = 1`) for the
three disjoint coordinate increments `S`, `{i}`, and `{j}`. -/
noncomputable def cubeFaceQuotient (F : MvPowerSeries R K) (S : Finset R) (i j : R) :
    MvPowerSeries R K :=
  let numerator := face (insert j (insert i S)) F * (face S F * face {i} F * face {j} F)
  let denominator := face (insert j S) F * face (insert i S) F * face {i, j} F
  numerator * denominator.invOfUnit 1

private theorem integral_face_of_pairs [IsUltrametricDist K] {F : MvPowerSeries R K}
    (hF : constantCoeff F = 1)
    (single : ∀ i, IntegralCoeffs (face {i} F))
    (pairs : ∀ i j, i ≠ j → IntegralCoeffs (face {i, j} F))
    (cube : ∀ S i, i ∉ S → ∀ j, j ∉ insert i S → IntegralCoeffs (cubeFaceQuotient F S i j))
    (S : Finset R) : IntegralCoeffs (face S F) := by
  classical
  suffices h : IntegralCoeffs (face S F) ∧ ∀ j ∉ S, IntegralCoeffs (face (insert j S) F) from h.1
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨?_, fun j _ ↦ by simpa using single j⟩
    have h : face ∅ F = 1 := by
      rw [face, show (fun i : R ↦ if i ∈ (∅ : Finset R) then (1 : K) else 0) = 0 by funext i; simp,
        rescale_zero_apply, hF, map_one]
    rw [h]
    exact integralCoeffs_iff_mem_range.mpr (MvPowerSeries.map (integers K).subtype).range.one_mem
  | @insert i S hi ih =>
    refine ⟨ih.2 i hi, fun j hj ↦ ?_⟩
    have hij : i ≠ j := fun h ↦ hj (h ▸ mem_insert_self i S)
    have hjS : j ∉ S := fun h ↦ hj (mem_insert_of_mem h)
    let D := face (insert j S) F * face (insert i S) F * face {i, j} F
    have hd : constantCoeff D = 1 := by simp [D, const_face, hF]
    have intD := integralCoeffs_mul (integralCoeffs_mul (ih.2 j hjS) (ih.2 i hi)) (pairs i j hij)
    have hq : cubeFaceQuotient F S i j * D =
        face (insert j (insert i S)) F * (face S F * face {i} F * face {j} F) := by
      change (_ * D.invOfUnit 1) * D = _
      rw [mul_assoc, invOfUnit_mul D 1 hd, mul_one]
    apply integralCoeffs_cancel (by simp [const_face, hF])
      (integralCoeffs_mul (integralCoeffs_mul ih.1 (single i)) (single j))
    rw [← hq]
    exact integralCoeffs_mul (cube S i hi j hj) intD

private theorem killCompl_rescale {J : Type*} (e : J ↪ R) (s : R → K) (F : MvPowerSeries R K) :
    killCompl e (rescale s F) = rescale (s ∘ e) (killCompl e F) := by
  ext d
  simp only [coeff_killCompl, coeff_rescale, Finsupp.prod_embDomain, Function.comp_apply]

private theorem integral_pairFace_of_killCompl {F : MvPowerSeries R K} (e : Fin 2 ↪ R)
    (h : IntegralCoeffs (killCompl e F)) : IntegralCoeffs (face {e 0, e 1} F) := by
  intro d
  rw [coeff_face]
  split_ifs with hs
  · have hr : d ∈ Set.range (Finsupp.embDomain e) := by
      rw [Finsupp.mem_range_embDomain_iff]
      intro i hi
      rcases mem_insert.mp (hs hi) with rfl | h
      · exact ⟨0, rfl⟩
      · exact ⟨1, (mem_singleton.mp h).symm⟩
    obtain ⟨m, rfl⟩ := hr
    exact h m
  · simp

private theorem face_rescale (F : MvPowerSeries R K) (s : R → K) (S : Finset R) :
    face S (rescale s F) = rescale s (face S F) := by
  simp only [face, rescale_rescale, mul_comm s]

private theorem const_rescale (F : MvPowerSeries R K) (s : R → K) :
    constantCoeff (rescale s F) = constantCoeff F := by
  change coeff 0 (rescale s F) = coeff 0 F
  simp [coeff_rescale]

private theorem rescale_invOfUnit {F : MvPowerSeries R K} (s : R → K) (h : constantCoeff F = 1) :
    rescale s (F.invOfUnit 1) = (rescale s F).invOfUnit 1 := by
  have hs : constantCoeff (rescale s F) = 1 := (const_rescale F s).trans h
  have hu : IsUnit (rescale s F) := isUnit_iff_constantCoeff.mpr (hs ▸ isUnit_one)
  apply hu.mul_left_cancel
  rw [← map_mul, mul_invOfUnit F 1 h, map_one, mul_invOfUnit _ 1 hs]

private theorem cubeFaceQuotient_rescale {F : MvPowerSeries R K} (h : constantCoeff F = 1)
    (s : R → K) (S : Finset R) (i j : R) :
    cubeFaceQuotient (rescale s F) S i j = rescale s (cubeFaceQuotient F S i j) := by
  unfold cubeFaceQuotient
  simp only [face_rescale, map_mul]
  congr 1
  rw [← map_mul, ← map_mul, rescale_invOfUnit _ (by simp [const_face, h])]

private theorem const_killCompl {J : Type*} (e : J ↪ R) (F : MvPowerSeries R K) :
    constantCoeff (killCompl e F) = constantCoeff F := by
  change coeff 0 (killCompl e F) = coeff 0 F
  rw [coeff_killCompl, Finsupp.embDomain_zero]

private theorem integral_pair_axis {F : MvPowerSeries R K} (e : Fin 2 ↪ R) (k : Fin 2)
    (h : IntegralCoeffs (face {e k} F)) :
    IntegralCoeffs (rescale (fun j ↦ if j = k then 1 else 0) (killCompl e F)) := by
  have hr : (fun j : Fin 2 ↦ if j = k then (1 : K) else 0) =
      (fun i : R ↦ if i ∈ ({e k} : Finset R) then (1 : K) else 0) ∘ e := by
    funext j
    simp
  rw [hr, ← killCompl_rescale]
  intro d
  exact h (d.embDomain e)

/-- **Multi-variable cubical/Poincaré reassembly (R1, `wild-ray-comparison.md` & `v5-M9-erh-2.md`
eqs. (48)–(49)).** Reconstructs integrality of `F.rescale a` across arbitrarily many marked lines
`R` from:
1. integral 1D faces `face {i} F`;
2. integral 3-face cube quotients `cubeFaceQuotient F S i j`;
3. for every pair `e : Fin 2 ↪ R`, either `killCompl e F` is already integral (pure-side face) or
   its mixed Poincaré quotient satisfies the adjoint comparisons at `(α, β)` (`0 < ‖α‖ = ‖β‖ < 1`)
   and `(u, v)` and the section satisfies the cubical comparison `sectionInverseCube`, under the
   exact sharp asymmetric ray inequalities `‖a (e 0)‖ ^ r * ‖a (e 1)‖ ^ s ≤ ‖α‖ ^ min r s` (`r ≠ s`)
   and `‖a (e 0)‖ * ‖a (e 1)‖ ≤ ‖u - v‖`.

There is zero factor-counting loss in the number of marked lines. -/
theorem integral_rescale_of_poincare_comparisons [IsUltrametricDist K] {F : MvPowerSeries R K}
    (hF : constantCoeff F = 1)
    (single : ∀ i, IntegralCoeffs (face {i} F))
    (cube : ∀ S i, i ∉ S → ∀ j, j ∉ insert i S → IntegralCoeffs (cubeFaceQuotient F S i j))
    {a : R → K} (ha : ∀ i, ‖a i‖ ≤ 1)
    (pair : ∀ e : Fin 2 ↪ R, let G := killCompl e F
      IntegralCoeffs G ∨ ∃ α β u v : K,
        0 < ‖α‖ ∧ ‖α‖ < 1 ∧ ‖α‖ = ‖β‖ ∧
        IntegralCoeffs (adjointQuotient (mixedPart G) α β) ∧
        IntegralCoeffs (adjointQuotient (mixedPart G) u v) ∧
        IntegralCoeffs (sectionInverseCube G u v) ∧
        (∀ r s : ℕ, s < r → ‖a (e 0)‖ ^ r * ‖a (e 1)‖ ^ s ≤ ‖α‖ ^ s) ∧
        (∀ r s : ℕ, r < s → ‖a (e 0)‖ ^ r * ‖a (e 1)‖ ^ s ≤ ‖α‖ ^ r) ∧
        ‖a (e 0)‖ * ‖a (e 1)‖ ≤ ‖u - v‖) :
    IntegralCoeffs (rescale a F) := by
  classical
  have hpair (i j : R) (hij : i ≠ j) : IntegralCoeffs (face {i, j} (rescale a F)) := by
    let e : Fin 2 ↪ R := ⟨![i, j], by intro l r h; fin_cases l <;> fin_cases r <;> simp_all⟩
    apply integral_pairFace_of_killCompl e
    rw [killCompl_rescale]
    have hh : a ∘ e = ![a (e 0), a (e 1)] := by funext k; fin_cases k <;> rfl
    rw [hh]
    rcases pair e with pure | ⟨α, β, u, v, hp, hl, he, hA, hD, hC, hlwt, hrwt, hsep⟩
    · exact integralCoeffs_rescale pure (s := ![a (e 0), a (e 1)])
        (fun k ↦ by fin_cases k <;> apply ha)
    · have axes (k : Fin 2) := integral_pair_axis e k (single (e k))
      have left : (fun j : Fin 2 ↦ if j = 0 then (1 : K) else 0) = ![1, 0] := by
        funext j; fin_cases j <;> rfl
      have right : (fun j : Fin 2 ↦ if j = 1 then (1 : K) else 0) = ![0, 1] := by
        funext j; fin_cases j <;> rfl
      exact integral_scale_of_section_comparisons ((const_killCompl e F).trans hF)
        (by simpa only [scale, ← left] using axes 0) (by simpa only [scale, ← right] using axes 1)
        hp hl he hA hD hC hlwt hrwt hsep
  have hfaces (S : Finset R) := integral_face_of_pairs ((const_rescale F a).trans hF)
    (fun i ↦ face_rescale F a {i} ▸ integralCoeffs_rescale (single i) ha) hpair
    (fun T i hi j hj ↦
      cubeFaceQuotient_rescale hF a T i j ▸ integralCoeffs_rescale (cube T i hi j hj) ha) S
  intro d
  simpa only [coeff_face, ite_eq_left (Subset.refl d.support)] using hfaces d.support d

/-- The normalized theorem-of-the-cube equation on three independent formal increments. -/
def CubeEquation {A : Type*} [CommMonoid A] (T : Finset (Fin 3) → A) (U : A) : Prop :=
  T univ * (T {0} * T {1} * T {2}) = (T {0, 2} * T {0, 1} * T {1, 2}) * U

/-- The section evaluated at the sum of the indicated independent formal increments. -/
noncomputable def cubeValue (F : MvPowerSeries R K) (S : Finset (Fin 3)) :
    MvPowerSeries (Fin 3 × R) K :=
  F.subst (fun r ↦ ∑ i ∈ S, X (i, r))

/-- One universal integral cubical comparison on three copies of the marked Lie chart.
(Former trivial helper `hasIntegralCube_of_integralCoeffs` removed after `carbon-6` `d2cdb8ff359`
dropped `trivialTestModel`; see `exists_nonIntegral_splitWild_tower` for the non-trivial witness.) -/
def HasIntegralCube (F : MvPowerSeries R K) : Prop :=
  ∃ U, IntegralCoeffs U ∧ CubeEquation (cubeValue F) U

/-- In any algebraically closed normed field, every positive rational power of `‖w‖` (`0 < ‖w‖`) is
realised as the norm of an element. -/
theorem exists_norm_eq_rpow_div [IsAlgClosed K] {w : K} (hw : 0 < ‖w‖) (a : ℕ) {b : ℕ}
    (hb : 0 < b) :
    ∃ z : K, ‖z‖ = ‖w‖ ^ ((a : ℝ) / (b : ℝ)) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w ^ a) hb
  refine ⟨z, ?_⟩
  have hpow : ‖z‖ ^ b = (‖w‖ ^ ((a : ℝ) / (b : ℝ))) ^ b := by
    rw [← norm_pow, hz, norm_pow, ← Real.rpow_natCast (‖w‖ ^ _),
      ← Real.rpow_mul hw.le, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne'),
      Real.rpow_natCast]
  exact (pow_left_inj₀ (norm_nonneg z) (Real.rpow_nonneg hw.le _) hb.ne').mp hpow

private theorem CubeEquation.map {A B : Type*} [CommMonoid A] [CommMonoid B]
    {T : Finset (Fin 3) → A} {U : A} (h : CubeEquation T U) (f : A →* B) :
    CubeEquation (f ∘ T) (f U) := by
  unfold CubeEquation at h ⊢
  simpa only [Function.comp_apply, map_mul] using congrArg f h

private theorem HasIntegralCube.dilations [IsUltrametricDist K] [Finite R] {F : MvPowerSeries R K}
    (h : HasIntegralCube F) (z : Fin 3 → R → K) (hz : ∀ i r, ‖z i r‖ ≤ 1) :
    ∃ U, IntegralCoeffs U ∧ CubeEquation (fun S ↦ rescale (fun r ↦ ∑ i ∈ S, z i r) F) U := by
  classical
  let Z (ir : Fin 3 × R) : MvPowerSeries R (integers K) := (⟨z ir.1 ir.2, hz ..⟩ : integers K) • X ir.2
  have hZ : HasSubst Z := hasSubst_of_constantCoeff_zero (fun ir ↦ by simp [Z])
  let Y (ir : Fin 3 × R) : MvPowerSeries R K := (map (integers K).subtype) (Z ir)
  have hY : HasSubst Y := hZ.map _
  have hYX (i : Fin 3) (r : R) : Y (i, r) = z i r • X r := by
    simp [Y, Z, smul_eq_C_mul]
  have pull (S : Finset (Fin 3)) :
      (cubeValue F S).subst Y = rescale (fun r ↦ ∑ i ∈ S, z i r) F := by
    have hX : HasSubst (fun r : R ↦ ∑ i ∈ S, (X (i, r) : MvPowerSeries (Fin 3 × R) K)) :=
      hasSubst_of_constantCoeff_zero (fun r ↦ by simp)
    rw [cubeValue, subst_comp_subst_apply hX hY, rescale_eq_subst]
    apply congrArg (fun a : R → MvPowerSeries R K ↦ F.subst a)
    funext r
    simp only [← coe_substAlgHom hY, map_sum, substAlgHom_X, hYX, Pi.smul_apply', Finset.sum_smul]
  obtain ⟨U, hU, eq⟩ := h
  obtain ⟨W, rfl⟩ := integralCoeffs_iff_mem_range.mp hU
  refine ⟨(map (integers K).subtype W).subst Y,
    integralCoeffs_iff_mem_range.mpr ⟨W.subst Z, map_subst hZ W⟩, ?_⟩
  unfold CubeEquation at eq ⊢
  simpa only [map_mul, coe_substAlgHom, pull] using congrArg (substAlgHom hY) eq

private theorem HasIntegralCube.dilationsOnPair [IsUltrametricDist K] [Finite R]
    {F : MvPowerSeries R K}
    (h : HasIntegralCube F) (e : Fin 2 ↪ R) (z : Fin 3 → Fin 2 → K) (hz : ∀ i j, ‖z i j‖ ≤ 1) :
    ∃ U, IntegralCoeffs U ∧ CubeEquation
      (fun S ↦ scale (∑ i ∈ S, z i 0) (∑ i ∈ S, z i 1) (killCompl e F)) U := by
  classical
  let t (i : Fin 3) (r : R) : K := if r = e 0 then z i 0 else if r = e 1 then z i 1 else 0
  have ht (i : Fin 3) (j : Fin 2) : t i (e j) = z i j := by fin_cases j <;> simp [t]
  obtain ⟨U, hU, eq⟩ := h.dilations t (fun i r ↦ by dsimp only [t]; split_ifs <;> simp [hz])
  have h' := eq.map (killCompl e).toMonoidHom
  change CubeEquation (fun S ↦ killCompl e (rescale (fun r ↦ ∑ i ∈ S, t i r) F))
    (killCompl e U) at h'
  have pull (S : Finset (Fin 3)) : killCompl e (rescale (fun r ↦ ∑ i ∈ S, t i r) F) =
      scale (∑ i ∈ S, z i 0) (∑ i ∈ S, z i 1) (killCompl e F) := by
    rw [killCompl_rescale]
    unfold scale
    congr 2
    funext j
    fin_cases j <;> simp [ht]
  exact ⟨killCompl e U, fun d ↦ hU (d.embDomain e), by simpa only [pull] using h'⟩

private theorem sum_indicators {T : Fin 3 → Finset R}
    (hd : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (S : Finset (Fin 3)) (r : R) :
    (∑ i ∈ S, if r ∈ T i then (1 : K) else 0) = if r ∈ S.biUnion T then 1 else 0 := by
  by_cases hm : r ∈ S.biUnion T
  · obtain ⟨i, hi, hir⟩ := mem_biUnion.mp hm
    rw [ite_eq_left hm, sum_eq_single_of_mem i hi, ite_eq_left hir]
    intro j _ hji
    exact ite_eq_right (fun hr ↦ disjoint_left.mp (hd j i hji) hr hir)
  · rw [ite_eq_right hm]
    exact sum_eq_zero (fun i hi ↦ ite_eq_right (fun hr ↦ hm (mem_biUnion.mpr ⟨i, hi, hr⟩)))

/-- All three-face cube quotients follow from one universal integral cubical comparison. -/
theorem HasIntegralCube.integral_cubeFaceQuotient [IsUltrametricDist K] [Finite R]
    {F : MvPowerSeries R K}
    (h : HasIntegralCube F) (hF : constantCoeff F = 1) (S : Finset R) (i : R) (hi : i ∉ S)
    (j : R) (hj : j ∉ insert i S) : IntegralCoeffs (cubeFaceQuotient F S i j) := by
  classical
  let T : Fin 3 → Finset R := ![S, {i}, {j}]
  have hd (a b : Fin 3) (hab : a ≠ b) : Disjoint (T a) (T b) := by
    have hji : j ≠ i := fun he ↦ hj (mem_insert.mpr (Or.inl he))
    have hjS : j ∉ S := fun hm ↦ hj (mem_insert_of_mem hm)
    fin_cases a <;> fin_cases b <;> simp_all [T, ne_comm]
  obtain ⟨U, hU, eq⟩ := h.dilations (fun a r ↦ if r ∈ T a then 1 else 0)
    (fun a r ↦ by split_ifs <;> simp)
  simp only [sum_indicators hd] at eq
  change CubeEquation (fun A ↦ face (A.biUnion T) F) U at eq
  have univ3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  let D := face (insert j S) F * face (insert i S) F * face {i, j} F
  have rel : face (insert j (insert i S)) F * (face S F * face {i} F * face {j} F) = D * U := by
    simpa [CubeEquation, univ3, T, D, insert_comm, union_comm] using eq
  have hd₀ : constantCoeff D = 1 := by simp [D, const_face, hF]
  unfold cubeFaceQuotient
  rw [rel, mul_right_comm, mul_invOfUnit D 1 hd₀, one_mul]
  exact hU

/-- The collinear inverse cubical defect `sectionInverseCube` on any pair of marked lines follows
from the same universal integral cubical comparison. -/
theorem HasIntegralCube.integral_sectionInverseCube [IsUltrametricDist K] [Finite R]
    {F : MvPowerSeries R K}
    (h : HasIntegralCube F) (hF : constantCoeff F = 1) (e : Fin 2 ↪ R) {u v : K}
    (hv : ‖v‖ ≤ 1) (hd : ‖u - v‖ ≤ 1) : IntegralCoeffs (sectionInverseCube (killCompl e F) u v) := by
  classical
  let G := killCompl e F
  let z : Fin 3 → Fin 2 → K := ![![v, 0], ![u - v, 0], ![0, 1]]
  have hz (i : Fin 3) (j : Fin 2) : ‖z i j‖ ≤ 1 := by fin_cases i <;> fin_cases j <;> simp [z, hv, hd]
  obtain ⟨U, hU, eq⟩ := h.dilationsOnPair e z hz
  let N := scale u 0 G * scale v 1 G * scale (u - v) 1 G
  let D := scale u 1 G * scale v 0 G * scale (u - v) 0 G * scale 0 1 G
  have univ3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have rel : D = N * U := by
    simpa [CubeEquation, univ3, z, D, N, G, mul_assoc, mul_comm, mul_left_comm] using eq
  have hG : constantCoeff G = 1 := (const_killCompl e F).trans hF
  have hD : constantCoeff D = 1 := by simp [D, scale_const, hG]
  have hN : constantCoeff N = 1 := by simp [N, scale_const, hG]
  have h₀ : constantCoeff U = 1 := by simpa [hD, hN] using (congrArg constantCoeff rel).symm
  obtain ⟨V, hV⟩ := integralCoeffs_iff_mem_range.mp hU
  have hV₀ : constantCoeff V = 1 := Subtype.ext (by rw [← hV] at h₀; exact h₀)
  have inv := congrArg (map (integers K).subtype) (mul_invOfUnit V 1 hV₀)
  rw [map_mul, map_one, hV] at inv
  apply integralCoeffs_iff_mem_range.mpr
  refine ⟨V.invOfUnit 1, ?_⟩
  change _ = N * D.invOfUnit 1
  apply (isUnit_iff_constantCoeff.mpr (hD ▸ isUnit_one)).mul_right_cancel
  rw [mul_assoc, invOfUnit_mul D 1 hD, mul_one, rel, mul_left_comm, mul_comm _ U, inv, mul_one]

/-- One universal integral cubical comparison supplies every cubical input to the multi-variable
marked-disc bound; the remaining mixed inputs are adjoint Poincaré comparisons alone, under the
exact sharp asymmetric ray inequalities of eq. (49). -/
theorem integral_rescale_of_integralCube_adjoint [IsUltrametricDist K] [Finite R]
    {F : MvPowerSeries R K}
    (hF : constantCoeff F = 1) (cube : HasIntegralCube F)
    (single : ∀ i, IntegralCoeffs (face {i} F))
    {a : R → K} (ha : ∀ i, ‖a i‖ ≤ 1)
    (pair : ∀ e : Fin 2 ↪ R, let G := killCompl e F
      IntegralCoeffs G ∨ ∃ α β u v : K,
        0 < ‖α‖ ∧ ‖α‖ < 1 ∧ ‖α‖ = ‖β‖ ∧ ‖v‖ ≤ 1 ∧ ‖u - v‖ ≤ 1 ∧
        IntegralCoeffs (adjointQuotient (mixedPart G) α β) ∧
        IntegralCoeffs (adjointQuotient (mixedPart G) u v) ∧
        (∀ r s : ℕ, s < r → ‖a (e 0)‖ ^ r * ‖a (e 1)‖ ^ s ≤ ‖α‖ ^ s) ∧
        (∀ r s : ℕ, r < s → ‖a (e 0)‖ ^ r * ‖a (e 1)‖ ^ s ≤ ‖α‖ ^ r) ∧
        ‖a (e 0)‖ * ‖a (e 1)‖ ≤ ‖u - v‖) :
    IntegralCoeffs (rescale a F) := by
  apply integral_rescale_of_poincare_comparisons hF single (cube.integral_cubeFaceQuotient hF) ha
  intro e
  rcases pair e with pure | ⟨α, β, u, v, hp, hl, he, hv, hd, hA, hB, hlwt, hrwt, hsep⟩
  · exact Or.inl pure
  · exact Or.inr ⟨α, β, u, v, hp, hl, he, hA, hB, cube.integral_sectionInverseCube hF e hv hd,
      hlwt, hrwt, hsep⟩

/-- **Uniform extra radius `Δ = C / (2 e)` for a split wild theta frame (R1, `v5-M9-erh-2.md`
eq. (50)).** If `p > 1`, `e > 0`, `C ≥ 1`, `F` satisfies the single universal integral cube
comparison `HasIntegralCube F` and has integral 1D faces, every mixed pair has uniformizer readings
of norm `p ^ (-1 / e)` and integral diagonal comparison `(u, v)` with `p ^ (-C / e) ≤ ‖u - v‖`,
and every coordinate is shrunk by a scalar `a i` of norm `p ^ (-(C / (2 e)))`, then the entire
normalized split theta frame `F.rescale a` has integral coefficients. -/
theorem integral_rescale_of_splitWild_uniformRadius [IsUltrametricDist K] [Finite R] {p : ℕ}
    (hp : 1 < p) {e : ℕ} (he_pos : 0 < e) {C : ℝ} (hC : 1 ≤ C)
    {F : MvPowerSeries R K} (hF : constantCoeff F = 1)
    (cube : HasIntegralCube F)
    (single : ∀ i, IntegralCoeffs (face {i} F))
    {a : R → K} (ha_norm : ∀ i, ‖a i‖ ≤ (p : ℝ) ^ (-(C / (2 * (e : ℝ)))))
    (pair : ∀ f : Fin 2 ↪ R, let G := killCompl f F
      IntegralCoeffs G ∨ ∃ α β u v : K,
        ‖α‖ = (p : ℝ) ^ (-(1 / (e : ℝ))) ∧ ‖α‖ = ‖β‖ ∧ ‖v‖ ≤ 1 ∧ ‖u - v‖ ≤ 1 ∧
        (p : ℝ) ^ (-(C / (e : ℝ))) ≤ ‖u - v‖ ∧
        IntegralCoeffs (adjointQuotient (mixedPart G) α β) ∧
        IntegralCoeffs (adjointQuotient (mixedPart G) u v)) :
    IntegralCoeffs (rescale a F) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.zero_lt_one.trans hp)
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp
  have he_pos' : (0 : ℝ) < e := by exact_mod_cast he_pos
  have ha_le1 (i : R) : ‖a i‖ ≤ 1 :=
    (ha_norm i).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hp_gt1.le (neg_nonpos.2 (by positivity)))
  have hprod (i j : R) : ‖a i‖ * ‖a j‖ ≤ (p : ℝ) ^ (-(C / (e : ℝ))) := by
    calc
      ‖a i‖ * ‖a j‖ ≤ (p : ℝ) ^ (-(C / (2 * (e : ℝ)))) * (p : ℝ) ^ (-(C / (2 * (e : ℝ)))) :=
        mul_le_mul (ha_norm i) (ha_norm j) (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _)
      _ = (p : ℝ) ^ (-(C / (e : ℝ))) := by
        rw [← Real.rpow_add hp_pos]
        congr 1
        field_simp [he_pos'.ne']
        ring
  refine integral_rescale_of_integralCube_adjoint hF cube single ha_le1 fun f ↦ ?_
  rcases pair f with pure | ⟨α, β, u, v, hα, hαβ, hv, huv, hsep, hA, hD⟩
  · exact Or.inl pure
  · have hxy : ‖a (f 0)‖ * ‖a (f 1)‖ ≤ ‖α‖ := by
      refine (hprod (f 0) (f 1)).trans ?_
      rw [hα]
      refine Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_
      rw [neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hC he_pos'.le
    refine Or.inr ⟨α, β, u, v, ?_, ?_, hαβ, hv, huv, hA, hD, ?_, ?_, (hprod (f 0) (f 1)).trans hsep⟩
    · rw [hα]; exact Real.rpow_pos_of_pos hp_pos _
    · rw [hα]; exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (neg_neg_of_pos (by positivity))
    · intro r s hrs
      exact weight_le (ha_le1 (f 0)) hxy hrs.le
    · intro r s hrs
      simpa only [mul_comm (‖a (f 0)‖ ^ r) _] using
        weight_le (ha_le1 (f 1)) (by rwa [mul_comm]) hrs.le

/-- The fixed primitive-field Herbrand cyclotomic separation constant `C = 1 + D (p^B - 1)`
(`ramified-base-algebra.md` eq. (4)). -/
def herbrandCyclotomicConst (p D B : ℕ) : ℕ :=
  1 + D * (p ^ B - 1)

private theorem sum_sub_one_mul_pow (p B : ℕ) (hp : 1 ≤ p) :
    ∑ k ∈ range B, (p - 1) * p ^ k = p ^ B - 1 := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ, ih]
    have h1 : 1 ≤ p ^ B := Nat.one_le_pow B p hp
    have h2 : p ^ B ≤ p ^ (B + 1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ hp
    zify [hp, h1, h2, Nat.one_le_pow (B + 1) p hp]
    ring

/-- **Group-theoretic upper-numbering index comparison (`ramified-base-algebra.md` §2):**
for any homomorphism `φ : G →* Q` between finite groups and any subgroup `U ≤ G`,
`[G : U] ≤ |ker φ| · [Q : φ(U)]`. -/
theorem index_le_card_ker_mul_index_map {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q]
    (φ : G →* Q) (U : Subgroup G) :
    U.index ≤ Nat.card φ.ker * (U.map φ).index := by
  let H : Subgroup G := (U.map φ).comap φ
  have hUH : U ≤ H := Subgroup.le_comap_map φ U
  have hrel : U.relIndex H ≤ Nat.card φ.ker := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card]
    let ψ : φ.ker → H ⧸ U.subgroupOf H := fun k ↦
      QuotientGroup.mk ⟨k.1, ⟨1, U.one_mem, by simp [MonoidHom.mem_ker.mp k.2]⟩⟩
    have hsurj : Function.Surjective ψ := by
      intro q
      obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨u, hu, hφu⟩ := hg
      refine ⟨⟨g * u⁻¹, by simp [MonoidHom.mem_ker, hφu]⟩, ?_⟩
      change QuotientGroup.mk _ = QuotientGroup.mk _
      rw [QuotientGroup.eq]
      change (g * u⁻¹)⁻¹ * g ∈ U
      simpa [mul_assoc] using hu
    exact Nat.card_le_card_of_surjective ψ hsurj
  have hH : H.index ≤ (U.map φ).index := by
    rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
    let f : G ⧸ H → Q ⧸ U.map φ := fun q ↦
      Quotient.liftOn' q (fun g ↦ (QuotientGroup.mk (φ g) : Q ⧸ U.map φ)) fun a b hab ↦ by
        have hab' : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
        change QuotientGroup.mk (φ a) = QuotientGroup.mk (φ b)
        rw [QuotientGroup.eq]
        simpa [H, map_mul, map_inv] using hab'
    have hinj : Function.Injective f := by
      intro a b hab
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective b
      have hab' : (QuotientGroup.mk (φ g₁) : Q ⧸ U.map φ) = QuotientGroup.mk (φ g₂) := hab
      rw [QuotientGroup.eq] at hab' ⊢
      change φ (g₁⁻¹ * g₂) ∈ U.map φ
      rwa [map_mul, map_inv]
    exact Nat.card_le_card_of_injective f hinj
  rw [← Subgroup.relIndex_mul_index hUH]
  exact Nat.mul_le_mul hrel hH

/-- **Cyclotomic ramification step index (`ramified-base-algebra.md` §2):** for a prime `p` and
`1 ≤ k ≤ s`, the kernel of `(ℤ / p^s ℤ)ˣ → (ℤ / p^k ℤ)ˣ` has index `(p - 1) * p ^ (k - 1)`. -/
theorem index_ker_unitsMap_prime_pow {p k s : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hks : k ≤ s) :
    (ZMod.unitsMap (pow_dvd_pow p hks)).ker.index = (p - 1) * p ^ (k - 1) := by
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hsurj := ZMod.unitsMap_surjective (pow_dvd_pow p hks)
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hk, mul_comm]

/-- **Cyclotomic Herbrand `ψ` bound from Galois quotient compatibility (`ramified-base-algebra.md`
§2, eqs. (4)–(5)).** Let `G` be a finite group (`Gal(M_s / K)`) with restriction homomorphism
`res : G →* (ℤ / p^s ℤ)ˣ` whose kernel has cardinality at most `D`, and let `G_upper : ℕ → Subgroup G`
be an upper-numbering filtration mapping onto the cyclotomic congruence kernels at levels
`1, …, B` (`B ≤ s`). Then `1 + ∑ k ∈ range B, (G_upper (k + 1)).index ≤ 1 + D (p^B - 1)`. -/
theorem herbrandPsi_le_herbrandCyclotomicConst_of_quotient {G : Type*} [Group G] [Finite G]
    {p D B s : ℕ} (hp : p.Prime) (hBs : B ≤ s)
    (res : G →* (ZMod (p ^ s))ˣ) (hker : Nat.card res.ker ≤ D)
    (G_upper : ℕ → Subgroup G)
    (hcompat : ∀ k (hk : k < B),
      (G_upper (k + 1)).map res =
        (ZMod.unitsMap (pow_dvd_pow p (Nat.succ_le_of_lt (lt_of_lt_of_le hk hBs)))).ker) :
    1 + ∑ k ∈ range B, (G_upper (k + 1)).index ≤ herbrandCyclotomicConst p D B := by
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  unfold herbrandCyclotomicConst
  refine Nat.add_le_add_left ?_ 1
  calc
    ∑ k ∈ range B, (G_upper (k + 1)).index
      ≤ ∑ k ∈ range B, D * ((p - 1) * p ^ k) := by
        refine sum_le_sum fun k hk ↦ ?_
        have hk' : k < B := mem_range.mp hk
        calc
          (G_upper (k + 1)).index
            ≤ Nat.card res.ker * ((G_upper (k + 1)).map res).index :=
              index_le_card_ker_mul_index_map res (G_upper (k + 1))
          _ = Nat.card res.ker * ((p - 1) * p ^ k) := by
              rw [hcompat k hk', index_ker_unitsMap_prime_pow hp (Nat.succ_le_succ (Nat.zero_le k))
                (Nat.succ_le_of_lt (lt_of_lt_of_le hk' hBs)), Nat.succ_sub_one]
          _ ≤ D * ((p - 1) * p ^ k) := Nat.mul_le_mul_right _ hker
    _ = D * ∑ k ∈ range B, (p - 1) * p ^ k := (mul_sum _ _ _).symm
    _ = D * (p ^ B - 1) := by rw [sum_sub_one_mul_pow p B hp.one_le]

private theorem norm_eval_sub_eval_le [IsUltrametricDist K]
    (q : Polynomial (integers K)) {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(q.map (integers K).subtype).eval x - (q.map (integers K).subtype).eval y‖ ≤ ‖x - y‖ := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (x - y)) fun i _ ↦ ?_
  simp only [Polynomial.coeff_map, Subring.subtype_apply, ← mul_sub]
  have hpow : x ^ i - y ^ i = (x - y) * ∑ j ∈ range i, x ^ j * y ^ (i - 1 - j) := by
    rw [mul_comm, geom_sum₂_mul]
  rw [hpow, norm_mul, norm_mul]
  have hq : ‖(q.coeff i : K)‖ ≤ 1 := (q.coeff i).property
  have hsum : ‖∑ j ∈ range i, x ^ j * y ^ (i - 1 - j)‖ ≤ 1 := by
    refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_
    rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hy)
      (pow_nonneg (norm_nonneg _) _)).trans (by simpa using pow_le_one₀ (norm_nonneg _) hx)
  calc
    ‖(q.coeff i : K)‖ * (‖x - y‖ * ‖∑ j ∈ range i, x ^ j * y ^ (i - 1 - j)‖)
      ≤ 1 * (‖x - y‖ * 1) := by gcongr
    _ = ‖x - y‖ := by ring

private theorem norm_sub_uniformizer_descent_ge [IsUltrametricDist K] {p e : ℕ}
    (hp : 1 < p) (he : 0 < e) {C : ℝ}
    (P₀ : Polynomial (Polynomial (integers K)))
    {u v y_M : K} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hy : ‖y_M‖ ≤ 1)
    (roots : Finset K) (hroots : roots.Nonempty)
    (hsplit : P₀.map ((Polynomial.evalRingHom u).comp (Polynomial.mapRingHom (integers K).subtype)) =
      ∏ r ∈ roots, (Polynomial.X - Polynomial.C r))
    (hvanish : (P₀.map ((Polynomial.evalRingHom v).comp
      (Polynomial.mapRingHom (integers K).subtype))).eval y_M = 0)
    (hsep : ∀ r ∈ roots, (p : ℝ) ^ (-(C / ((roots.card : ℝ) * (e : ℝ)))) ≤ ‖y_M - r‖) :
    (p : ℝ) ^ (-(C / (e : ℝ))) ≤ ‖u - v‖ := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.zero_lt_one.trans hp)
  have hcard_pos : (0 : ℝ) < roots.card := by exact_mod_cast hroots.card_pos
  have he_pos : (0 : ℝ) < e := by exact_mod_cast he
  let evalAt (z : K) : Polynomial (integers K) →+* K :=
    (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (integers K).subtype)
  have h_lower : (p : ℝ) ^ (-(C / (e : ℝ))) ≤ ‖(P₀.map (evalAt u)).eval y_M‖ := by
    rw [hsplit, Polynomial.eval_prod, norm_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hpow : (p : ℝ) ^ (-(C / (e : ℝ))) =
        ∏ _r ∈ roots, (p : ℝ) ^ (-(C / ((roots.card : ℝ) * (e : ℝ)))) := by
      rw [prod_const, ← Real.rpow_mul_natCast hp_pos.le]
      congr 1
      field_simp [hcard_pos.ne', he_pos.ne']
    rw [hpow]
    exact prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg hp_pos.le _) hsep
  have h_upper : ‖(P₀.map (evalAt u)).eval y_M‖ ≤ ‖u - v‖ := by
    rw [← sub_zero ((P₀.map (evalAt u)).eval y_M), ← hvanish,
      Polynomial.eval_eq_sum_range' (n := P₀.natDegree + 1)
        (Nat.lt_succ_of_le Polynomial.natDegree_map_le),
      Polynomial.eval_eq_sum_range' (n := P₀.natDegree + 1)
        (Nat.lt_succ_of_le Polynomial.natDegree_map_le),
      ← sum_sub_distrib]
    refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (u - v)) fun i _ ↦ ?_
    simp only [Polynomial.coeff_map, ← sub_mul, norm_mul, norm_pow]
    have hcoeff : ‖evalAt u (P₀.coeff i) - evalAt v (P₀.coeff i)‖ ≤ ‖u - v‖ :=
      norm_eval_sub_eval_le (P₀.coeff i) hu hv
    calc
      ‖evalAt u (P₀.coeff i) - evalAt v (P₀.coeff i)‖ * ‖y_M‖ ^ i
        ≤ ‖u - v‖ * 1 := mul_le_mul hcoeff (pow_le_one₀ (norm_nonneg _) hy)
          (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
      _ = ‖u - v‖ := mul_one _
  exact h_lower.trans h_upper

/-- **Non-Galois uniformizer-separation descent over `O_K[π_L]` (`ramified-base-algebra.md` §3,
eqs. (6)–(7)).** Let `A` be a commutative `O_K`-algebra (`O_{M_s}`), `σ τ : A →ₐ[O_K] K` two
embeddings into the ultrametric normed field `K`, `π_L π_M : A` integral elements with
`‖σ π_L‖, ‖τ π_L‖, ‖τ π_M‖ ≤ 1`, and `P_A : Polynomial A` the minimal polynomial of `π_M` over
`O_{L_s} = O_K[π_L]` (every coefficient lies in `Algebra.adjoin O_K {π_L}`, `P_A.eval π_M = 0`,
and `P_A.map σ` splits as `∏ r ∈ roots, (X - C r)` with `roots` nonempty). If every conjugate
satisfies the normal-closure bound `p ^ (-C / (h · e)) ≤ ‖τ π_M - r‖`, then
`p ^ (-C / e) ≤ ‖σ π_L - τ π_L‖`. -/
theorem norm_sub_uniformizer_descent_of_adjoin [IsUltrametricDist K] {p e : ℕ}
    (hp : 1 < p) (he : 0 < e) {C : ℝ}
    {A : Type*} [CommRing A] [Algebra (integers K) A]
    (σ τ : A →ₐ[integers K] K) (π_L π_M : A)
    (hσL : ‖σ π_L‖ ≤ 1) (hτL : ‖τ π_L‖ ≤ 1) (hτM : ‖τ π_M‖ ≤ 1)
    (P_A : Polynomial A)
    (hcoeff : ∀ i, P_A.coeff i ∈ Algebra.adjoin (integers K) ({π_L} : Set A))
    (hroot : P_A.eval π_M = 0)
    (roots : Finset K) (hroots : roots.Nonempty)
    (hsplit : P_A.map σ.toRingHom = ∏ r ∈ roots, (Polynomial.X - Polynomial.C r))
    (hsep : ∀ r ∈ roots, (p : ℝ) ^ (-(C / ((roots.card : ℝ) * (e : ℝ)))) ≤ ‖τ π_M - r‖) :
    (p : ℝ) ^ (-(C / (e : ℝ))) ≤ ‖σ π_L - τ π_L‖ := by
  classical
  have hpoly (i : ℕ) : ∃ q : Polynomial (integers K), Polynomial.aeval π_L q = P_A.coeff i := by
    have hi := hcoeff i
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hi
    exact hi
  choose q hq using hpoly
  let P₀ : Polynomial (Polynomial (integers K)) :=
    ∑ i ∈ range (P_A.natDegree + 1), Polynomial.monomial i (q i)
  have hmap (ψ : A →ₐ[integers K] K) :
      P₀.map ((Polynomial.evalRingHom (ψ π_L)).comp (Polynomial.mapRingHom (integers K).subtype)) =
        P_A.map ψ.toRingHom := by
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    have hP₀j : P₀.coeff j = if j < P_A.natDegree + 1 then q j else 0 := by
      have hsum : P₀.coeff j =
          ∑ i ∈ range (P_A.natDegree + 1), (Polynomial.monomial i (q i)).coeff j :=
        map_sum (Polynomial.lcoeff (Polynomial (integers K)) j) _ _
      simp [hsum, Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [hP₀j]
    split_ifs with hj
    · change (Polynomial.eval (ψ π_L)) ((q j).map (integers K).subtype) = ψ (P_A.coeff j)
      rw [← hq j, ← Polynomial.aeval_algHom_apply]
      change (Polynomial.eval (ψ π_L)) ((q j).map (algebraMap (integers K) K)) =
        Polynomial.aeval (ψ π_L) (q j)
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    · have h0 : P_A.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0]
  have hvanish :
      (P₀.map ((Polynomial.evalRingHom (τ π_L)).comp
        (Polynomial.mapRingHom (integers K).subtype))).eval (τ π_M) = 0 := by
    rw [hmap τ]
    change Polynomial.eval (τ.toRingHom π_M) (Polynomial.map τ.toRingHom P_A) = 0
    rw [Polynomial.eval_map_apply, hroot, map_zero]
  exact norm_sub_uniformizer_descent_ge hp he P₀ hσL hτL hτM roots hroots
    ((hmap σ).trans hsplit) hvanish hsep

/-- **Full split wild tower closed-polydisc theorem (R1, `ramified-base-algebra.md` eqs. (4)–(6) +
`v5-M9-erh-2.md` eqs. (48)–(50)).** Combines:
1. the group-theoretic cyclotomic Herbrand `ψ` bound `C = 1 + D (p^B - 1)` from upper-numbering
   quotient compatibility `res : G →* (ℤ / p^s ℤ)ˣ` with `|ker res| ≤ D`;
2. non-Galois uniformizer-separation descent over `O_K[π_L]` (`Algebra.adjoin`) from the
   normal-closure tower `M_s` to `L_s`;
3. the universal cubical + multiplicative ray/cube polydisc bound at uniform extra radius
   `Δ = (1 + D (p^B - 1)) / (2 e)`. -/
theorem integral_rescale_of_splitWild_tower [IsUltrametricDist K] [Finite R]
    {G : Type*} [Group G] [Finite G] {p D B s e : ℕ}
    (hp : p.Prime) (hBs : B ≤ s) (he_pos : 0 < e)
    (res : G →* (ZMod (p ^ s))ˣ) (hker : Nat.card res.ker ≤ D)
    (G_upper : ℕ → Subgroup G)
    (hcompat : ∀ k (hk : k < B),
      (G_upper (k + 1)).map res =
        (ZMod.unitsMap (pow_dvd_pow p (Nat.succ_le_of_lt (lt_of_lt_of_le hk hBs)))).ker)
    {F : MvPowerSeries R K} (hF : constantCoeff F = 1)
    (cube : HasIntegralCube F)
    (single : ∀ i, IntegralCoeffs (face {i} F))
    {a : R → K}
    (ha_norm : ∀ i, ‖a i‖ ≤ (p : ℝ) ^ (-((herbrandCyclotomicConst p D B : ℝ) / (2 * (e : ℝ)))))
    {A : Type*} [CommRing A] [Algebra (integers K) A]
    (pair : ∀ f : Fin 2 ↪ R, let Gf := killCompl f F
      IntegralCoeffs Gf ∨ ∃ (α β : K) (σ τ : A →ₐ[integers K] K) (π_L π_M : A),
        ‖α‖ = (p : ℝ) ^ (-(1 / (e : ℝ))) ∧ ‖α‖ = ‖β‖ ∧
        ‖σ π_L‖ ≤ 1 ∧ ‖τ π_L‖ ≤ 1 ∧ ‖τ π_M‖ ≤ 1 ∧
        IntegralCoeffs (adjointQuotient (mixedPart Gf) α β) ∧
        IntegralCoeffs (adjointQuotient (mixedPart Gf) (σ π_L) (τ π_L)) ∧
        ∃ (P_A : Polynomial A) (roots : Finset K),
          (∀ i, P_A.coeff i ∈ Algebra.adjoin (integers K) ({π_L} : Set A)) ∧
          P_A.eval π_M = 0 ∧ roots.Nonempty ∧
          P_A.map σ.toRingHom = ∏ r ∈ roots, (Polynomial.X - Polynomial.C r) ∧
          ∀ r ∈ roots,
            (p : ℝ) ^ (-(((1 + ∑ k ∈ range B, (G_upper (k + 1)).index : ℕ) : ℝ) /
              ((roots.card : ℝ) * (e : ℝ)))) ≤ ‖τ π_M - r‖) :
    IntegralCoeffs (rescale a F) := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hC_ge1 : (1 : ℝ) ≤ (herbrandCyclotomicConst p D B : ℝ) := by
    exact_mod_cast (show 1 ≤ herbrandCyclotomicConst p D B from Nat.le_add_right 1 _)
  have hpsi : ((1 + ∑ k ∈ range B, (G_upper (k + 1)).index : ℕ) : ℝ) ≤
      (herbrandCyclotomicConst p D B : ℝ) := by
    exact_mod_cast herbrandPsi_le_herbrandCyclotomicConst_of_quotient hp hBs res hker G_upper hcompat
  refine integral_rescale_of_splitWild_uniformRadius hp.one_lt he_pos hC_ge1 hF cube single ha_norm
    fun f ↦ ?_
  rcases pair f with pure | ⟨α, β, σ, τ, π_L, π_M, hα, hαβ, hσL, hτL, hτM, hA, hD, P_A, roots,
    hcoeff, hroot, hroots, hsplit, hsep⟩
  · exact Or.inl pure
  · have hsep' : ∀ r ∈ roots,
        (p : ℝ) ^ (-((herbrandCyclotomicConst p D B : ℝ) /
          ((roots.card : ℝ) * (e : ℝ)))) ≤ ‖τ π_M - r‖ := fun r hr ↦ by
      refine le_trans ?_ (hsep r hr)
      refine Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_
      rw [neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hpsi (by positivity)
    have huv_le1 : ‖σ π_L - τ π_L‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (norm_add_le_max (σ π_L) (-(τ π_L))).trans (max_le hσL (by simpa using hτL))
    exact Or.inr ⟨α, β, σ π_L, τ π_L, hα, hαβ, hτL, huv_le1,
      norm_sub_uniformizer_descent_of_adjoin hp.one_lt he_pos σ τ π_L π_M hσL hτL hτM P_A
        hcoeff hroot roots hroots hsplit hsep',
      hA, hD⟩

/-! ## Formal non-degeneracy of the R1 split-wild hypotheses -/

section NonDegeneracy

open scoped Nat

variable {p : ℕ} [Fact p.Prime]

private noncomputable def bivariateExp (c : ℂ_[p]) : MvPowerSeries (Fin 2) ℂ_[p] :=
  New.expSubst (c • (MvPowerSeries.X 0 * MvPowerSeries.X 1))

private lemma constantCoeff_bivArg (c : ℂ_[p]) :
    constantCoeff (c • (MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p])) = 0 := by
  simp

private lemma constantCoeff_bivariateExp (c : ℂ_[p]) :
    constantCoeff (bivariateExp (p := p) c) = 1 := by
  rw [bivariateExp, New.constantCoeff_subst_of_constantCoeff_eq_zero _ (constantCoeff_bivArg c)]
  simp

private lemma bivariateExp_zero : bivariateExp (p := p) 0 = 1 := by
  simp [bivariateExp, PowerSeries.subst_zero_eq_C_constantCoeff]

private lemma bivariateExp_add (a b : ℂ_[p]) :
    bivariateExp (p := p) (a + b) = bivariateExp a * bivariateExp b := by
  rw [bivariateExp, add_smul,
    New.expSubst_add _ (constantCoeff_bivArg a) (constantCoeff_bivArg b)]
  rfl

private lemma coeff_bivariateExp (c : ℂ_[p]) (d : Fin 2 →₀ ℕ) :
    coeff d (bivariateExp (p := p) c) =
      if d 0 = d 1 then c ^ (d 0) / ((d 0)! : ℂ_[p]) else 0 := by
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have harg : c • (MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p]) =
      monomial u c := by
    rw [MvPowerSeries.X, MvPowerSeries.X, monomial_mul_monomial, one_mul, ← map_smul,
      smul_eq_mul, mul_one]
  have hpow (k : ℕ) :
      (c • (MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[p])) ^ k =
        monomial (k • u) (c ^ k) := by
    rw [harg]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, monomial_mul_monomial, add_nsmul, one_nsmul]
  have hsub : PowerSeries.HasSubst (c • (MvPowerSeries.X 0 * MvPowerSeries.X 1 :
      MvPowerSeries (Fin 2) ℂ_[p])) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_bivArg c)
  rw [bivariateExp, New.expSubst, PowerSeries.coeff_subst hsub]
  have hterm (k : ℕ) :
      PowerSeries.coeff k (PowerSeries.exp ℂ_[p]) •
          coeff d ((c • (MvPowerSeries.X 0 * MvPowerSeries.X 1 :
            MvPowerSeries (Fin 2) ℂ_[p])) ^ k) =
        if d = k • u then c ^ k / (k ! : ℂ_[p]) else 0 := by
    rw [hpow k, coeff_monomial, PowerSeries.coeff_exp]
    split_ifs with h
    · simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
    · simp
  simp_rw [hterm]
  have hiff (k : ℕ) : d = k • u ↔ d 0 = k ∧ d 1 = k := by
    constructor
    · intro h
      subst h
      simp [u]
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i <;> simp [u, h0, h1]
  by_cases h01 : d 0 = d 1
  · rw [ite_eq_left h01, finsum_eq_single _ (d 0)]
    · rw [ite_eq_left ((hiff (d 0)).2 ⟨rfl, h01.symm⟩)]
    · intro k hk
      rw [ite_eq_right]
      intro h
      exact hk ((hiff k).1 h).1.symm
  · rw [ite_eq_right h01, finsum_eq_zero_of_forall_eq_zero]
    intro k
    rw [ite_eq_right]
    intro h
    have ⟨h0, h1⟩ := (hiff k).1 h
    exact h01 (h0.trans h1.symm)

private lemma scale_bivariateExp (x y c : ℂ_[p]) :
    scale x y (bivariateExp (p := p) c) = bivariateExp (x * y * c) := by
  ext d
  rw [coeff_scale, coeff_bivariateExp, coeff_bivariateExp]
  split_ifs with h
  · rw [← h, mul_pow, mul_pow]
    ring
  · simp

private lemma killCompl_bivariateExp (f : Fin 2 ↪ Fin 2) (c : ℂ_[p]) :
    killCompl f (bivariateExp (p := p) c) = bivariateExp c := by
  ext d
  rw [coeff_killCompl, coeff_bivariateExp, coeff_bivariateExp]
  have hne : f 0 ≠ f 1 := fun h ↦ absurd (f.injective h) (by decide)
  have hcases : (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 1 ∧ f 1 = 0) := by
    generalize hf0 : f 0 = a at hne ⊢
    generalize hf1 : f 1 = b at hne ⊢
    fin_cases a <;> fin_cases b <;> simp_all
  rcases hcases with ⟨hf0, hf1⟩ | ⟨hf0, hf1⟩
  · have h0 : d.embDomain f 0 = d 0 := by simpa [hf0] using Finsupp.embDomain_apply_self f d 0
    have h1 : d.embDomain f 1 = d 1 := by simpa [hf1] using Finsupp.embDomain_apply_self f d 1
    rw [h0, h1]
  · have h0 : d.embDomain f 0 = d 1 := by simpa [hf1] using Finsupp.embDomain_apply_self f d 1
    have h1 : d.embDomain f 1 = d 0 := by simpa [hf0] using Finsupp.embDomain_apply_self f d 0
    rw [h0, h1]
    by_cases h : d 0 = d 1
    · simp [h]
    · simp [h, Ne.symm h]

private lemma face_bivariateExp (i : Fin 2) (c : ℂ_[p]) :
    face {i} (bivariateExp (p := p) c) = 1 := by
  ext d
  rw [coeff_face, coeff_bivariateExp, coeff_one]
  by_cases hs : d.support ⊆ {i}
  · rw [ite_eq_left hs]
    by_cases h01 : d 0 = d 1
    · rw [ite_eq_left h01]
      have hd0 : d 0 = 0 := by
        by_contra hne
        have h0_mem : (0 : Fin 2) ∈ d.support := Finsupp.mem_support_iff.2 hne
        have h1_mem : (1 : Fin 2) ∈ d.support := Finsupp.mem_support_iff.2 (h01 ▸ hne)
        have h0i : (0 : Fin 2) = i := Finset.mem_singleton.1 (hs h0_mem)
        have h1i : (1 : Fin 2) = i := Finset.mem_singleton.1 (hs h1_mem)
        exact absurd (h0i.trans h1i.symm) (by decide)
      have hd_eq : d = 0 := by
        ext k
        fin_cases k
        · exact hd0
        · exact h01.symm.trans hd0
      simp [hd_eq]
    · rw [ite_eq_right h01, ite_eq_right]
      rintro rfl
      exact h01 rfl
  · rw [ite_eq_right hs, ite_eq_right]
    rintro rfl
    exact hs (by simp)

private lemma mixedPart_bivariateExp (c : ℂ_[p]) :
    mixedPart (bivariateExp (p := p) c) = bivariateExp c := by
  have h1 : (1 : MvPowerSeries (Fin 2) ℂ_[p]).invOfUnit 1 = 1 := by
    simpa using invOfUnit_mul (1 : MvPowerSeries (Fin 2) ℂ_[p]) 1 (map_one _)
  simp [mixedPart, scale_bivariateExp, bivariateExp_zero, h1]

private lemma adjointQuotient_bivariateExp (c u v : ℂ_[p]) :
    adjointQuotient (bivariateExp (p := p) c) u v = bivariateExp ((u - v) * c) := by
  rw [adjointQuotient, scale_bivariateExp, scale_bivariateExp, mul_one, one_mul]
  have hinv : (bivariateExp (v * c)).invOfUnit 1 = bivariateExp (-(v * c)) := by
    have hu : IsUnit (bivariateExp (p := p) (v * c)) :=
      isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_bivariateExp]; exact isUnit_one)
    apply hu.mul_left_cancel
    rw [mul_invOfUnit _ 1 (constantCoeff_bivariateExp _), ← bivariateExp_add, add_neg_cancel,
      bivariateExp_zero]
  rw [hinv, ← bivariateExp_add, sub_mul, sub_eq_add_neg]

private lemma hasIntegralCube_bivariateExp (c : ℂ_[p]) :
    HasIntegralCube (bivariateExp (p := p) c) := by
  let Q (S : Finset (Fin 3)) : MvPowerSeries (Fin 3 × Fin 2) ℂ_[p] :=
    c • ((∑ i ∈ S, MvPowerSeries.X (i, (0 : Fin 2))) *
      (∑ i ∈ S, MvPowerSeries.X (i, (1 : Fin 2))))
  have hQ0 (S : Finset (Fin 3)) : constantCoeff (Q S) = 0 := by
    simp [Q]
  have hcv (S : Finset (Fin 3)) :
      cubeValue (bivariateExp (p := p) c) S = New.expSubst (Q S) := by
    have hX : MvPowerSeries.HasSubst
        (fun r : Fin 2 ↦ ∑ i ∈ S, (MvPowerSeries.X (i, r) : MvPowerSeries (Fin 3 × Fin 2) ℂ_[p])) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun r ↦ by simp
    have harg : PowerSeries.HasSubst (c • (MvPowerSeries.X 0 * MvPowerSeries.X 1 :
        MvPowerSeries (Fin 2) ℂ_[p])) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_bivArg c)
    rw [cubeValue, bivariateExp, New.expSubst]
    have hcomp := MvPowerSeries.subst_comp_subst_apply harg.const hX (PowerSeries.exp ℂ_[p])
    change (MvPowerSeries.subst (fun _ : Unit ↦ c • (MvPowerSeries.X 0 * MvPowerSeries.X 1))
        (PowerSeries.exp ℂ_[p])).subst (fun r ↦ ∑ i ∈ S, MvPowerSeries.X (i, r)) = _
    rw [hcomp]
    congr 1
    funext ⟨⟩
    simp only [Q, MvPowerSeries.subst_smul hX, MvPowerSeries.subst_mul hX,
      MvPowerSeries.subst_X hX]
  have hQ_eq :
      Q univ + (Q {0} + Q {1} + Q {2}) = Q {0, 2} + Q {0, 1} + Q {1, 2} := by
    have huniv : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    simp only [Q, huniv, sum_insert, sum_singleton, mem_insert, mem_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, smul_eq_C_mul]
    ring
  refine ⟨1, integralCoeffs_iff_mem_range.mpr (map (integers ℂ_[p]).subtype).range.one_mem, ?_⟩
  rw [CubeEquation, mul_one]
  simp_rw [hcv]
  rw [← New.expSubst_add _ (hQ0 {0}) (hQ0 {1}),
    ← New.expSubst_add _ (by simp [hQ0]) (hQ0 {2}),
    ← New.expSubst_add _ (hQ0 univ) (by simp [hQ0]),
    ← New.expSubst_add _ (hQ0 {0, 2}) (hQ0 {0, 1}),
    ← New.expSubst_add _ (by simp [hQ0]) (hQ0 {1, 2}), hQ_eq]

private lemma integralCoeffs_bivariateExp {c : ℂ_[p]}
    (hc : ‖c‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))) :
    IntegralCoeffs (bivariateExp (p := p) c) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
  intro d
  rw [coeff_bivariateExp]
  split_ifs with h01
  · rw [norm_div, norm_pow]
    have hfact_pos : 0 < ‖((d 0)! : ℂ_[p])‖ :=
      norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    rw [div_le_one hfact_pos]
    calc
      ‖c‖ ^ (d 0) ≤ ((p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))) ^ (d 0) :=
        pow_le_pow_left₀ (norm_nonneg c) hc (d 0)
      _ = (p : ℝ) ^ (-((d 0 : ℝ) / ((p : ℝ) - 1))) := by
        rw [← Real.rpow_mul_natCast hp_pos.le]
        congr 1
        ring
      _ ≤ ‖((d 0)! : ℂ_[p])‖ := by
        rw [New.norm_factorial_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (mod_cast hp_prime.one_le)
          (neg_le_neg (div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _))
            (sub_pos.2 (mod_cast hp_prime.one_lt)).le))
  · simp

private lemma not_integralCoeffs_bivariateExp {c : ℂ_[p]} (hc : 1 < ‖c‖) :
    ¬IntegralCoeffs (bivariateExp (p := p) c) := by
  intro hint
  have h1 := hint (Finsupp.single 0 1 + Finsupp.single 1 1)
  rw [coeff_bivariateExp] at h1
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add, ite_true, pow_one,
    Nat.factorial_one, Nat.cast_one, div_one] at h1
  linarith

/-- **Formal non-degeneracy of the R1 split-wild hypotheses (`ERH-RESEARCH.md` §R1):**
for every prime `p` (including `p = 2`), the bivariate formal exponential
`F(X₀, X₁) = exp(p⁻¹ X₀ X₁) ∈ ℂ_[p][[X₀, X₁]]` satisfies:
1. `¬ IntegralCoeffs F` (`‖coeff (1, 1) F‖ = p > 1`);
2. ALL hypotheses of `integral_rescale_of_splitWild_tower` with `G = (ZMod p)ˣ`, `D = 1`, `B₀ = 1`,
   `s = 1`, `e = p - 1` (`C = p`), including `HasIntegralCube F`, integral 1D axes `face {i} F`,
   upper-numbering quotient compatibility `hcompat`, AND the **non-trivial cross-pair `Or.inr`
   branch** (adjoint Poincaré comparisons + `Algebra.adjoin O_K {π_L}` non-Galois descent over
   `A = O_K × O_K`); and
3. `IntegralCoeffs (rescale a F)` at extra radius `‖a i‖ = p ^ (-p / (2 * (p - 1)))`.

This certifies in Lean that `HasIntegralCube` + `single` + `adjointQuotient` + `hcompat` +
non-Galois descent are strictly weaker than `IntegralCoeffs` (not the conclusion in disguise). -/
theorem exists_nonIntegral_splitWild_tower (p : ℕ) [Fact p.Prime] :
    ∃ (F : MvPowerSeries (Fin 2) ℂ_[p]) (a : Fin 2 → ℂ_[p]),
      ¬IntegralCoeffs F ∧
      constantCoeff F = 1 ∧
      HasIntegralCube F ∧
      (∀ i : Fin 2, IntegralCoeffs (face {i} F)) ∧
      (∀ i : Fin 2, ‖a i‖ =
        (p : ℝ) ^ (-((herbrandCyclotomicConst p 1 1 : ℝ) / (2 * ((p - 1 : ℕ) : ℝ))))) ∧
      IntegralCoeffs (rescale a F) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
  have hpm1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp_prime.one_lt
  have hnorm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by simp [New.norm_p_eq_inv]
  have hnorm_p_pos : 0 < ‖(p : ℂ_[p])‖ := by rw [hnorm_p]; positivity
  let F : MvPowerSeries (Fin 2) ℂ_[p] := bivariateExp (p := p) (p : ℂ_[p])⁻¹
  have hnot_int : ¬IntegralCoeffs F := by
    apply not_integralCoeffs_bivariateExp
    rw [norm_inv, hnorm_p, inv_inv]
    exact_mod_cast hp_prime.one_lt
  obtain ⟨α, hα_raw⟩ := exists_norm_eq_rpow_div hnorm_p_pos 1 hpm1_pos
  have hα : ‖α‖ = (p : ℝ) ^ (-(1 / ((p - 1 : ℕ) : ℝ))) := by
    rw [hα_raw, hnorm_p, Real.inv_rpow hp_pos.le, ← Real.rpow_neg hp_pos.le]
    simp
  obtain ⟨w, hw_raw⟩ := exists_norm_eq_rpow_div hnorm_p_pos p hpm1_pos
  have hw : ‖w‖ = (p : ℝ) ^ (-((p : ℝ) / ((p - 1 : ℕ) : ℝ))) := by
    rw [hw_raw, hnorm_p, Real.inv_rpow hp_pos.le, ← Real.rpow_neg hp_pos.le]
  have hw_le1 : ‖w‖ ≤ 1 := by
    rw [hw]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp_prime.one_le)
      (neg_nonpos.2 (by positivity))
  obtain ⟨a₀, ha₀_raw⟩ := exists_norm_eq_rpow_div hnorm_p_pos
    (herbrandCyclotomicConst p 1 1) (Nat.mul_pos two_pos hpm1_pos)
  have ha₀ : ‖a₀‖ = (p : ℝ) ^ (-((herbrandCyclotomicConst p 1 1 : ℝ) / (2 * ((p - 1 : ℕ) : ℝ)))) := by
    rw [ha₀_raw, hnorm_p, Real.inv_rpow hp_pos.le, ← Real.rpow_neg hp_pos.le]
    push_cast
    rfl
  let _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp_prime.ne_zero⟩
  let G_upper : ℕ → Subgroup (ZMod (p ^ 1))ˣ := fun k ↦
    if hk : k ≤ 1 then (ZMod.unitsMap (pow_dvd_pow p hk)).ker else ⊥
  have hcompat : ∀ k (hk : k < 1),
      (G_upper (k + 1)).map (MonoidHom.id (ZMod (p ^ 1))ˣ) =
        (ZMod.unitsMap (pow_dvd_pow p (Nat.succ_le_of_lt (lt_of_lt_of_le hk le_rfl)))).ker := by
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simp [G_upper]
  let O_K := integers ℂ_[p]
  let A := O_K × O_K
  let σ : A →ₐ[O_K] ℂ_[p] := (Algebra.ofId O_K ℂ_[p]).comp (AlgHom.fst O_K O_K O_K)
  let τ : A →ₐ[O_K] ℂ_[p] := (Algebra.ofId O_K ℂ_[p]).comp (AlgHom.snd O_K O_K O_K)
  let π_L : A := (0, ⟨w, hw_le1⟩)
  have hσL : σ π_L = 0 := rfl
  have hτL : τ π_L = w := rfl
  have h_res : IntegralCoeffs (rescale (fun _ : Fin 2 ↦ a₀) F) := by
    refine integral_rescale_of_splitWild_tower (K := ℂ_[p]) (R := Fin 2)
      (G := (ZMod (p ^ 1))ˣ) (p := p) (D := 1) (B := 1) (s := 1) (e := p - 1)
      hp_prime le_rfl hpm1_pos (MonoidHom.id _) (by simp) G_upper hcompat
      (constantCoeff_bivariateExp _) (hasIntegralCube_bivariateExp _)
      (fun i ↦ by
        rw [face_bivariateExp]
        exact integralCoeffs_iff_mem_range.mpr (map (integers ℂ_[p]).subtype).range.one_mem)
      (fun _ ↦ ha₀.le) (A := A) fun f ↦ Or.inr ?_
    refine ⟨α, α, σ, τ, π_L, π_L, hα, rfl, ?_, ?_, ?_, ?_, ?_,
      Polynomial.X - Polynomial.C π_L, {0}, ?_, ?_, Finset.singleton_nonempty 0, ?_, ?_⟩
    · simp [hσL]
    · simp [hτL, hw_le1]
    · simp [hτL, hw_le1]
    · rw [killCompl_bivariateExp, mixedPart_bivariateExp, adjointQuotient_bivariateExp, sub_self,
        zero_mul, bivariateExp_zero]
      exact integralCoeffs_iff_mem_range.mpr (map (integers ℂ_[p]).subtype).range.one_mem
    · rw [killCompl_bivariateExp, mixedPart_bivariateExp, adjointQuotient_bivariateExp, hσL, hτL]
      apply integralCoeffs_bivariateExp
      rw [zero_sub, neg_mul, norm_neg, norm_mul, hw, norm_inv, hnorm_p, inv_inv]
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp_prime.one_le, Nat.cast_one]
      rw [hcast, ← Real.rpow_add_one hp_pos.ne']
      have hexp : -((p : ℝ) / ((p : ℝ) - 1)) + 1 = -(1 / ((p : ℝ) - 1)) := by
        have hne : (p : ℝ) - 1 ≠ 0 := by linarith [show (1 : ℝ) < p from by exact_mod_cast hp_prime.one_lt]
        field_simp [hne]
        ring
      rw [hexp]
    · intro i
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      split_ifs
      · exact sub_mem (one_mem _) (Algebra.subset_adjoin (Set.mem_singleton π_L))
      · exact sub_mem (one_mem _) (zero_mem _)
      · exact sub_mem (zero_mem _) (Algebra.subset_adjoin (Set.mem_singleton π_L))
      · exact sub_mem (zero_mem _) (zero_mem _)
    · simp
    · simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hσL]
    · intro r hr
      obtain rfl := Finset.mem_singleton.mp hr
      rw [hτL, sub_zero, hw, Finset.card_singleton, Nat.cast_one, one_mul, Finset.sum_range_one]
      have hidx : (G_upper 1).index = p - 1 := by
        have h1 : G_upper 1 = (ZMod.unitsMap (pow_dvd_pow p (le_rfl : 1 ≤ 1))).ker := by
          simp [G_upper]
        rw [h1]
        have hker : (ZMod.unitsMap (pow_dvd_pow p (le_rfl : 1 ≤ 1))).ker = ⊥ := by
          ext u
          simp only [MonoidHom.mem_ker, Subgroup.mem_bot, ZMod.unitsMap]
          constructor
          · intro h
            exact Units.ext (by simpa using congrArg Units.val h)
          · rintro rfl
            simp
        rw [hker, Subgroup.index_bot, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
          pow_one, Nat.totient_prime hp_prime]
      rw [hidx, Nat.add_sub_of_le hp_prime.one_le]
  exact ⟨F, fun _ ↦ a₀, hnot_int, constantCoeff_bivariateExp _, hasIntegralCube_bivariateExp _,
    fun i ↦ by
      rw [face_bivariateExp]
      exact integralCoeffs_iff_mem_range.mpr (map (integers ℂ_[p]).subtype).range.one_mem,
    fun _ ↦ ha₀, h_res⟩

/-- **Exact boundary sharpness of the `p`-adic exponential threshold (`wild-pilot-audit.md` §5):**
for every prime `p` (including `p = 2`), every scalar `c : ℂ_[p]` strictly above the exponential
threshold (`p ^ (-1 / (p - 1)) < ‖c‖`), and EVERY integral formal unit `U` (`constantCoeff U = 1`,
`IntegralCoeffs U`), the product `U * exp(c X₀ X₁)` is NOT integral (`¬ IntegralCoeffs`). -/
theorem not_integralCoeffs_mul_bivariateExp_of_gt_threshold {p : ℕ} [Fact p.Prime]
    {c : ℂ_[p]} (hc : (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) < ‖c‖)
    {U : MvPowerSeries (Fin 2) ℂ_[p]} (hU0 : constantCoeff U = 1) (hU : IntegralCoeffs U) :
    ¬ IntegralCoeffs (U * New.expSubst (c • (MvPowerSeries.X 0 * MvPowerSeries.X 1))) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 hp1
  intro h_int
  have hexp_int : IntegralCoeffs (bivariateExp (p := p) c) :=
    integralCoeffs_cancel hU0 hU (by rwa [mul_comm])
  have hdigits (k : ℕ) : (p.digits (p ^ k)).sum = 1 := by
    induction k with
    | zero =>
      rw [pow_zero, Nat.digits_of_lt p 1 (by decide) hp_prime.one_lt]
      simp
    | succ k ih =>
      rw [pow_succ', Nat.digits_def' hp_prime.one_lt (Nat.mul_pos hp_prime.pos (pow_pos hp_prime.pos k)),
        Nat.mul_mod_right, Nat.mul_div_right _ hp_prime.pos]
      simpa using ih
  set ρ : ℝ := ‖c‖ * (p : ℝ) ^ (1 / ((p : ℝ) - 1))
  have hρ_gt1 : 1 < ρ := by
    have hmul : (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) * (p : ℝ) ^ (1 / ((p : ℝ) - 1)) = 1 := by
      rw [← Real.rpow_add hp_pos, neg_add_cancel, Real.rpow_zero]
    rw [← hmul]
    exact mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos hp_pos _)
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hρ_gt1).eventually
    (Filter.eventually_gt_atTop ((p : ℝ) ^ (1 / ((p : ℝ) - 1))))).exists
  have hpow_le : k ≤ p ^ k := Nat.lt_pow_self hp_prime.one_lt |>.le
  have hρ_pk : (p : ℝ) ^ (1 / ((p : ℝ) - 1)) < ρ ^ (p ^ k) :=
    hk.trans_le (pow_le_pow_right₀ hρ_gt1.le hpow_le)
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 (p ^ k) + Finsupp.single 1 (p ^ k)
  have hd0 : d 0 = p ^ k := by simp [d]
  have hd1 : d 1 = p ^ k := by simp [d]
  have hcoeff_norm : ‖coeff d (bivariateExp (p := p) c)‖ =
      ρ ^ (p ^ k) * (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
    rw [coeff_bivariateExp, ite_eq_left (hd0.trans hd1.symm), hd0, norm_div, norm_pow,
      New.norm_factorial_eq_rpow (p ^ k), hdigits k, Nat.cast_one, div_eq_mul_inv,
      ← Real.rpow_neg hp_pos.le, neg_neg, show (((p ^ k : ℕ) : ℝ) - 1) / ((p : ℝ) - 1) =
        ((p ^ k : ℕ) : ℝ) * (1 / ((p : ℝ) - 1)) + -(1 / ((p : ℝ) - 1)) by ring,
      Real.rpow_add hp_pos, ← mul_assoc, mul_comm ((p ^ k : ℕ) : ℝ), Real.rpow_mul_natCast hp_pos.le,
      ← mul_pow]
  have hgt1 : 1 < ‖coeff d (bivariateExp (p := p) c)‖ := by
    rw [hcoeff_norm]
    calc
      (1 : ℝ) = (p : ℝ) ^ (1 / ((p : ℝ) - 1)) * (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
        rw [← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero]
      _ < ρ ^ (p ^ k) * (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) :=
        mul_lt_mul_of_pos_right hρ_pk (Real.rpow_pos_of_pos hp_pos _)
  exact not_lt_of_ge (hexp_int d) hgt1

end NonDegeneracy

/-! ## Weighted polynomial-remainder pairing & regularized-exponent bound (PR `#1236`) -/

section WeightedPairing

variable {K : Type*} [NormedField K]

/-- Weighted polynomial level bound (`wild-resolvent-transport.md` §1, eq. (2)):
every coefficient `A_i` satisfies `‖A_i‖ * r ^ i ≤ c` (multiplicative form of
`min_i (v_p(A_i) + i / e) ≥ -log_p c` with `r = p ^ (-1 / e)`). -/
def WeightedBound (r c : ℝ) (A : Polynomial K) : Prop :=
  ∀ i : ℕ, ‖A.coeff i‖ * r ^ i ≤ c

private lemma weightedBound_zero {r c : ℝ} (hc : 0 ≤ c) : WeightedBound r c (0 : Polynomial K) :=
  fun i ↦ by simpa using hc

private lemma weightedBound_add [IsUltrametricDist K] {r c : ℝ} {A B : Polynomial K}
    (hA : WeightedBound r c A) (hB : WeightedBound r c B) (hr : 0 ≤ r) :
    WeightedBound r c (A + B) := fun i ↦ by
  rw [Polynomial.coeff_add]
  calc
    ‖A.coeff i + B.coeff i‖ * r ^ i ≤ max ‖A.coeff i‖ ‖B.coeff i‖ * r ^ i :=
      mul_le_mul_of_nonneg_right (norm_add_le_max _ _) (pow_nonneg hr i)
    _ = max (‖A.coeff i‖ * r ^ i) (‖B.coeff i‖ * r ^ i) := max_mul_of_nonneg _ _ (pow_nonneg hr i)
    _ ≤ c := max_le (hA i) (hB i)

private lemma weightedBound_sub [IsUltrametricDist K] {r c : ℝ} {A B : Polynomial K}
    (hA : WeightedBound r c A) (hB : WeightedBound r c B) (hr : 0 ≤ r) :
    WeightedBound r c (A - B) := by
  rw [sub_eq_add_neg]
  exact weightedBound_add hA (fun i ↦ by simpa using hB i) hr

private lemma weightedBound_smul {r c c' : ℝ} {a : K} {A : Polynomial K}
    (ha : ‖a‖ * c ≤ c') (hA : WeightedBound r c A) :
    WeightedBound r c' (a • A) := fun i ↦ by
  rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, norm_mul, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hA i) (norm_nonneg a)).trans ha

private lemma weightedBound_mul [IsUltrametricDist K] {r c₁ c₂ : ℝ} {A B : Polynomial K}
    (hr : 0 ≤ r) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hA : WeightedBound r c₁ A) (hB : WeightedBound r c₂ B) :
    WeightedBound r (c₁ * c₂) (A * B) := fun k ↦ by
  rw [Polynomial.coeff_mul]
  by_cases hr0 : r = 0
  · subst hr0
    cases k with
    | zero =>
      simp only [pow_zero, mul_one, Finset.Nat.antidiagonal_zero, sum_singleton, norm_mul]
      exact mul_le_mul (by simpa using hA 0) (by simpa using hB 0) (norm_nonneg _) hc₁
    | succ k => simp [zero_pow (Nat.succ_ne_zero k), mul_nonneg hc₁ hc₂]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    rw [← le_div_iff₀ (pow_pos hr_pos k)]
    refine norm_sum_le_of_forall_le_of_nonneg (div_nonneg (mul_nonneg hc₁ hc₂) (pow_nonneg hr k)) ?_
    rintro ⟨i, j⟩ hij
    have h_ij : i + j = k := mem_antidiagonal.mp hij
    rw [le_div_iff₀ (pow_pos hr_pos k), norm_mul, ← h_ij, pow_add]
    calc
      ‖A.coeff i‖ * ‖B.coeff j‖ * (r ^ i * r ^ j)
        = (‖A.coeff i‖ * r ^ i) * (‖B.coeff j‖ * r ^ j) := by ring
      _ ≤ c₁ * c₂ := mul_le_mul (hA i) (hB j)
          (mul_nonneg (norm_nonneg _) (pow_nonneg hr j)) hc₁

/-- Roots-of-valuation-`a` monic polynomial level bound (`wild-resolvent-transport.md` §1):
if every root `α i` has `‖α i‖ ≤ r`, then `P = ∏ i ∈ s, (X - C (α i))` satisfies
`WeightedBound r (r ^ s.card) P` with no distinctness or tameness assumption. -/
theorem weightedBound_prod_X_sub_C [IsUltrametricDist K] {ι : Type*} (s : Finset ι)
    (α : ι → K) {r : ℝ} (hr : 0 ≤ r) (hα : ∀ i ∈ s, ‖α i‖ ≤ r) :
    WeightedBound r (r ^ s.card) (∏ i ∈ s, (Polynomial.X - Polynomial.C (α i))) := by
  induction s using Finset.induction_on with
  | empty =>
    intro i
    cases i with
    | zero => simp
    | succ i => simp [Polynomial.coeff_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hlin : WeightedBound r r (Polynomial.X - Polynomial.C (α a)) := fun i ↦ by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      cases i with
      | zero =>
        simpa using hα a (Finset.mem_insert_self a s)
      | succ i =>
        cases i with
        | zero => simp
        | succ i => simp [hr]
    exact weightedBound_mul hr hr (pow_nonneg hr _) hlin
      (ih fun i hi ↦ hα i (Finset.mem_insert_of_mem hi))

/-- **Weighted monic division lemma (`wild-resolvent-transport.md` §2):**
division by a monic polynomial `P` of degree `d` with `WeightedBound r (r ^ d) P` preserves the
weighted level of the remainder (`WeightedBound r c (A %ₘ P)`) and shifts the quotient level by at
most `r ^ (-d)` (`WeightedBound r (c / r ^ d) (A /ₘ P)`), with zero pairwise root-separation loss. -/
theorem weightedBound_modByMonic_and_divByMonic [IsUltrametricDist K] {r c : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) {P : Polynomial K} (hP_monic : P.Monic)
    (hP : WeightedBound r (r ^ P.natDegree) P) (A : Polynomial K) (hA : WeightedBound r c A) :
    WeightedBound r c (A %ₘ P) ∧ WeightedBound r (c / r ^ P.natDegree) (A /ₘ P) := by
  induction hn : A.natDegree using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases hA0 : A = 0
    · subst hA0
      simp only [Polynomial.zero_modByMonic, Polynomial.zero_divByMonic]
      exact ⟨weightedBound_zero hc, weightedBound_zero (div_nonneg hc (pow_nonneg hr.le _))⟩
    by_cases hlt : A.natDegree < P.natDegree
    · have hlt_deg : A.degree < P.degree := Polynomial.degree_lt_degree hlt
      rw [(Polynomial.modByMonic_eq_self_iff hP_monic).2 hlt_deg,
        (Polynomial.divByMonic_eq_zero_iff hP_monic).2 hlt_deg]
      exact ⟨hA, weightedBound_zero (div_nonneg hc (pow_nonneg hr.le _))⟩
    push Not at hlt
    set d := P.natDegree
    let q₀ : Polynomial K := Polynomial.monomial (n - d) A.leadingCoeff
    let A' : Polynomial K := A - q₀ * P
    have hq₀ : WeightedBound r (c / r ^ d) q₀ := fun i ↦ by
      rw [Polynomial.coeff_monomial]
      by_cases hi : n - d = i
      · subst hi
        rw [Finsupp.single_eq_same, le_div_iff₀ (pow_pos hr d), mul_assoc, ← pow_add,
          Nat.sub_add_cancel (hn ▸ hlt), ← hn]
        exact hA A.natDegree
      · rw [Finsupp.single_eq_of_ne (Ne.symm hi)]
        simp [div_nonneg hc (pow_nonneg hr.le d)]
    have hq₀P : WeightedBound r c (q₀ * P) := by
      have hmul := weightedBound_mul hr.le (div_nonneg hc (pow_nonneg hr.le d))
        (pow_nonneg hr.le d) hq₀ hP
      rwa [div_mul_cancel₀ c (pow_pos hr d).ne'] at hmul
    have hA' : WeightedBound r c A' := weightedBound_sub hA hq₀P hr.le
    have h_uniq : A /ₘ P = q₀ + A' /ₘ P ∧ A %ₘ P = A' %ₘ P := by
      have h_eq : A' %ₘ P + P * (q₀ + A' /ₘ P) = A := by
        have h1 := Polynomial.modByMonic_add_div A' P
        dsimp only [A'] at h1 ⊢
        linear_combination h1
      exact Polynomial.div_modByMonic_unique (q₀ + A' /ₘ P) (A' %ₘ P) hP_monic
        ⟨h_eq, Polynomial.degree_modByMonic_lt A' hP_monic⟩
    have h_div_eq : A /ₘ P = q₀ + A' /ₘ P := h_uniq.1
    have h_mod_eq : A %ₘ P = A' %ₘ P := h_uniq.2
    have hA'_deg : A' = 0 ∨ A'.natDegree < n := by
      by_cases h0 : A' = 0
      · exact Or.inl h0
      right
      apply (Polynomial.natDegree_lt_iff_degree_lt h0).2
      apply (Polynomial.degree_lt_iff_coeff_zero A' n).2
      intro k hk
      simp only [A', Polynomial.coeff_sub]
      by_cases hkn : k = n
      · rw [hkn]
        have h1 : A.coeff n = A.leadingCoeff := by rw [← hn]; rfl
        have h2 : (q₀ * P).coeff n = A.leadingCoeff := by
          have hsub : n = (n - d) + d := (Nat.sub_add_cancel (hn ▸ hlt)).symm
          have hcoeff : (q₀ * P).coeff ((n - d) + d) = q₀.coeff (n - d) * P.coeff d := by
            rw [Polynomial.coeff_mul]
            rw [Finset.sum_eq_single (n - d, d)]
            · rintro ⟨i, j⟩ hij hne
              have hij_eq : i + j = (n - d) + d := mem_antidiagonal.mp hij
              by_cases hi : i = n - d
              · exfalso
                apply hne
                exact Prod.ext hi (by omega)
              · rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hi, zero_mul]
            · intro hnot
              exfalso
              exact hnot (mem_antidiagonal.mpr rfl)
          rw [hsub, hcoeff, Polynomial.coeff_monomial, Finsupp.single_eq_same]
          change A.leadingCoeff * P.leadingCoeff = A.leadingCoeff
          rw [hP_monic.leadingCoeff, mul_one]
        rw [h1, h2, sub_self]
      · have hk_gt : n < k := lt_of_le_of_ne hk (Ne.symm hkn)
        have hA_zero : A.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hn.symm ▸ hk_gt)
        have hqP_zero : (q₀ * P).coeff k = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          calc
            (q₀ * P).natDegree ≤ q₀.natDegree + P.natDegree := Polynomial.natDegree_mul_le
            _ ≤ (n - d) + d := Nat.add_le_add_right (Polynomial.natDegree_monomial_le _) d
            _ = n := Nat.sub_add_cancel (hn ▸ hlt)
            _ < k := hk_gt
        rw [hA_zero, hqP_zero, sub_self]
    rcases hA'_deg with hA'0 | hA'_lt
    · rw [h_mod_eq, h_div_eq, hA'0, Polynomial.zero_modByMonic, Polynomial.zero_divByMonic, add_zero]
      exact ⟨weightedBound_zero hc, hq₀⟩
    · obtain ⟨hmod', hdiv'⟩ := ih A'.natDegree hA'_lt A' hA' rfl
      rw [h_mod_eq, h_div_eq]
      exact ⟨hmod', weightedBound_add hq₀ hdiv' hr.le⟩

/-- Top-coefficient balanced pairing `<P A, B> = coeff_(d' - 1) (u A B mod Q)`
(`wild-resolvent-transport.md` §3, eq. (4)). -/
noncomputable def topPairing (Q u A B : Polynomial K) : K :=
  ((u * A * B) %ₘ Q).coeff (Q.natDegree - 1)

/-- **Weighted polynomial-remainder pairing bound for ANY integral rowwise splitting
(`wild-resolvent-transport.md` §3 eqs. (5)–(5a), `wild-split-theta-theorem.md` §1 eq. (3)):**
for monic `P, Q` of degrees `d, d'` (`0 < d'`), `0 < r ≤ 1`, `WeightedBound r (r ^ d) P`,
`WeightedBound r (r ^ d') Q`, integral pairing unit `u` (`WeightedBound r 1 u`), and ANY integral
rowwise section `s(T^i) = T^i + P * A_split i` (`WeightedBound r 1 (A_split i)`):
the projection `q_s(v) = P * ((v /ₘ P) - ∑ i < d, (v %ₘ P).coeff i • A_split i)` satisfies
`‖topPairing Q u q_s_quot w‖ ≤ c * b / r ^ (d + d' - 1)` whenever `WeightedBound r c v` and
`WeightedBound r b w`, with ZERO inverse different and ZERO pairwise root separation. -/
theorem norm_topPairing_splitting_le [IsUltrametricDist K] {r c b : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 ≤ c) (hb : 0 ≤ b)
    {P Q u v w : Polynomial K}
    (hP_monic : P.Monic) (hQ_monic : Q.Monic) (hd' : 0 < Q.natDegree)
    (hP : WeightedBound r (r ^ P.natDegree) P) (hQ : WeightedBound r (r ^ Q.natDegree) Q)
    (hu : WeightedBound r 1 u)
    (A_split : Fin P.natDegree → Polynomial K) (hA_split : ∀ i, WeightedBound r 1 (A_split i))
    (hv : WeightedBound r c v) (hw : WeightedBound r b w) :
    ‖topPairing Q u ((v /ₘ P) - ∑ i : Fin P.natDegree, (v %ₘ P).coeff i • A_split i) w‖ ≤
      c * b / r ^ (P.natDegree + Q.natDegree - 1) := by
  obtain ⟨hrem, hquot⟩ := weightedBound_modByMonic_and_divByMonic hr hc hP_monic hP v hv
  have hcorr : WeightedBound r (c / r ^ P.natDegree)
      (∑ i : Fin P.natDegree, (v %ₘ P).coeff i • A_split i) := by
    have hterm (i : Fin P.natDegree) :
        WeightedBound r (c / r ^ P.natDegree) ((v %ₘ P).coeff i • A_split i) := by
      refine weightedBound_smul ?_ (hA_split i)
      rw [mul_one, le_div_iff₀ (pow_pos hr P.natDegree)]
      calc
        ‖(v %ₘ P).coeff i‖ * r ^ P.natDegree ≤ ‖(v %ₘ P).coeff i‖ * r ^ (i : ℕ) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1 i.isLt.le) (norm_nonneg _)
        _ ≤ c := hrem i
    have hsum_wb : ∀ s : Finset (Fin P.natDegree),
        WeightedBound r (c / r ^ P.natDegree) (∑ i ∈ s, (v %ₘ P).coeff i • A_split i) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        simpa using weightedBound_zero (K := K) (r := r) (div_nonneg hc (pow_nonneg hr.le P.natDegree))
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact weightedBound_add (hterm i) ih hr.le
    exact hsum_wb Finset.univ
  have hqs : WeightedBound r (c / r ^ P.natDegree)
      ((v /ₘ P) - ∑ i : Fin P.natDegree, (v %ₘ P).coeff i • A_split i) :=
    weightedBound_sub hquot hcorr hr.le
  have huq : WeightedBound r (c / r ^ P.natDegree)
      (u * ((v /ₘ P) - ∑ i : Fin P.natDegree, (v %ₘ P).coeff i • A_split i)) := by
    simpa [one_mul] using weightedBound_mul hr.le zero_le_one
      (div_nonneg hc (pow_nonneg hr.le P.natDegree)) hu hqs
  have huqw : WeightedBound r (c * b / r ^ P.natDegree)
      (u * ((v /ₘ P) - ∑ i : Fin P.natDegree, (v %ₘ P).coeff i • A_split i) * w) := by
    have hmul := weightedBound_mul hr.le (div_nonneg hc (pow_nonneg hr.le P.natDegree)) hb huq hw
    rwa [div_mul_eq_mul_div] at hmul
  have hmodQ := (weightedBound_modByMonic_and_divByMonic hr
    (div_nonneg (mul_nonneg hc hb) (pow_nonneg hr.le P.natDegree)) hQ_monic hQ _ huqw).1
  have htop := hmodQ (Q.natDegree - 1)
  have hpow : r ^ (P.natDegree + Q.natDegree - 1) = r ^ P.natDegree * r ^ (Q.natDegree - 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [topPairing, hpow, ← div_div, le_div_iff₀ (pow_pos hr (Q.natDegree - 1))]
  exact htop

/-- **Root-factored form of `wild-resolvent-transport.md` §§1–3 eq. (5a):**
for `P = ∏ i ∈ sP, (X - C (α i))` and `Q = ∏ j ∈ sQ, (X - C (β j))` (`sQ.Nonempty`) whose roots
all satisfy `‖α i‖ ≤ r` and `‖β j‖ ≤ r` (`0 < r ≤ 1`, arbitrarily wild root separations), any
integral pairing unit `u` (`WeightedBound r 1 u`), and ANY integral rowwise section `A_split`,
`‖topPairing Q u ((v /ₘ P) - ∑ i, (v %ₘ P).coeff i • A_split i) w‖ ≤ c * b / r ^ (#sP + #sQ - 1)`
whenever `WeightedBound r c v` and `WeightedBound r b w`. -/
theorem norm_topPairing_splitting_le_of_roots [IsUltrametricDist K] {ι₁ ι₂ : Type*}
    (sP : Finset ι₁) (sQ : Finset ι₂) (hsQ : sQ.Nonempty)
    (α : ι₁ → K) (β : ι₂ → K) {r c b : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hα : ∀ i ∈ sP, ‖α i‖ ≤ r) (hβ : ∀ j ∈ sQ, ‖β j‖ ≤ r)
    {u v w : Polynomial K} (hu : WeightedBound r 1 u)
    (A_split : Fin (∏ i ∈ sP, (Polynomial.X - Polynomial.C (α i))).natDegree → Polynomial K)
    (hA_split : ∀ i, WeightedBound r 1 (A_split i))
    (hv : WeightedBound r c v) (hw : WeightedBound r b w) :
    let P := ∏ i ∈ sP, (Polynomial.X - Polynomial.C (α i))
    let Q := ∏ j ∈ sQ, (Polynomial.X - Polynomial.C (β j))
    ‖topPairing Q u ((v /ₘ P) - ∑ i : Fin P.natDegree, (v %ₘ P).coeff i • A_split i) w‖ ≤
      c * b / r ^ (sP.card + sQ.card - 1) := by
  intro P Q
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = sP.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hQ_deg : Q.natDegree = sQ.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hP : WeightedBound r (r ^ P.natDegree) P := by
    rw [hP_deg]
    exact weightedBound_prod_X_sub_C sP α hr.le hα
  have hQ : WeightedBound r (r ^ Q.natDegree) Q := by
    rw [hQ_deg]
    exact weightedBound_prod_X_sub_C sQ β hr.le hβ
  have hres := norm_topPairing_splitting_le hr hr1 hc hb hP_monic hQ_monic
    (hQ_deg ▸ hsQ.card_pos) hP hQ hu A_split hA_split hv hw
  exact hres.trans_eq (by rw [hP_deg, hQ_deg])

/-- **Difference of two integral rowwise splittings sits at the exact exponential threshold
(`wild-resolvent-transport.md` §3, `wild-theta-operator.md` §4, `wild-regularization-audit.md` §9):**
(Former helpers `weightedBound_modByMonic_unit_iff` and `weightedBound_prod_erase_X_sub_C` are
superseded on `Main` by `weightedBound_modByMonic_and_divByMonic`, `weightedBound_mul`, and
`weightedBound_prod_X_sub_C`.)
for ANY two integral rowwise splittings `A₁, A₂ : Fin P.natDegree → Polynomial K`
(`WeightedBound r 1 (A₁ i)`, `WeightedBound r 1 (A₂ i)`, `0 < P.natDegree`, `0 < Q.natDegree`),
the difference of their paired projections gains a full factor `r` over `norm_topPairing_splitting_le`:
`‖topPairing Q u (∑ i, (v %ₘ P).coeff i • (A₂ i - A₁ i)) w‖ ≤ c * b / r ^ (P.natDegree - 1 + (Q.natDegree - 1))`
(which equals `p ^ (-1 / (p - 1))` on matched Cartier rows, exponentiating integrally). -/
theorem norm_topPairing_splitting_diff_le [IsUltrametricDist K] {r c b : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 ≤ c) (hb : 0 ≤ b)
    {P Q u v w : Polynomial K}
    (hP_monic : P.Monic) (hQ_monic : Q.Monic)
    (hP : WeightedBound r (r ^ P.natDegree) P) (hQ : WeightedBound r (r ^ Q.natDegree) Q)
    (hu : WeightedBound r 1 u)
    (A₁ A₂ : Fin P.natDegree → Polynomial K)
    (hA₁ : ∀ i, WeightedBound r 1 (A₁ i)) (hA₂ : ∀ i, WeightedBound r 1 (A₂ i))
    (hv : WeightedBound r c v) (hw : WeightedBound r b w) :
    ‖topPairing Q u (∑ i : Fin P.natDegree, (v %ₘ P).coeff i • (A₂ i - A₁ i)) w‖ ≤
      c * b / r ^ (P.natDegree - 1 + (Q.natDegree - 1)) := by
  have hrem := (weightedBound_modByMonic_and_divByMonic hr hc hP_monic hP v hv).1
  have hdiff : WeightedBound r (c / r ^ (P.natDegree - 1))
      (∑ i : Fin P.natDegree, (v %ₘ P).coeff i • (A₂ i - A₁ i)) := by
    have hterm (i : Fin P.natDegree) :
        WeightedBound r (c / r ^ (P.natDegree - 1)) ((v %ₘ P).coeff i • (A₂ i - A₁ i)) := by
      refine weightedBound_smul ?_ (weightedBound_sub (hA₂ i) (hA₁ i) hr.le)
      rw [mul_one, le_div_iff₀ (pow_pos hr (P.natDegree - 1))]
      have hi_le : (i : ℕ) ≤ P.natDegree - 1 := Nat.le_sub_one_of_lt i.isLt
      calc
        ‖(v %ₘ P).coeff i‖ * r ^ (P.natDegree - 1) ≤ ‖(v %ₘ P).coeff i‖ * r ^ (i : ℕ) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1 hi_le) (norm_nonneg _)
        _ ≤ c := hrem i
    have hsum_wb : ∀ s : Finset (Fin P.natDegree),
        WeightedBound r (c / r ^ (P.natDegree - 1))
          (∑ i ∈ s, (v %ₘ P).coeff i • (A₂ i - A₁ i)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        simpa using weightedBound_zero (K := K) (r := r)
          (div_nonneg hc (pow_nonneg hr.le (P.natDegree - 1)))
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact weightedBound_add (hterm i) ih hr.le
    exact hsum_wb Finset.univ
  have huq : WeightedBound r (c / r ^ (P.natDegree - 1))
      (u * ∑ i : Fin P.natDegree, (v %ₘ P).coeff i • (A₂ i - A₁ i)) := by
    simpa [one_mul] using weightedBound_mul hr.le zero_le_one
      (div_nonneg hc (pow_nonneg hr.le (P.natDegree - 1))) hu hdiff
  have huqw : WeightedBound r (c * b / r ^ (P.natDegree - 1))
      (u * (∑ i : Fin P.natDegree, (v %ₘ P).coeff i • (A₂ i - A₁ i)) * w) := by
    have hmul := weightedBound_mul hr.le
      (div_nonneg hc (pow_nonneg hr.le (P.natDegree - 1))) hb huq hw
    rwa [div_mul_eq_mul_div] at hmul
  have hmodQ := (weightedBound_modByMonic_and_divByMonic hr
    (div_nonneg (mul_nonneg hc hb) (pow_nonneg hr.le (P.natDegree - 1))) hQ_monic hQ _ huqw).1
  have htop := hmodQ (Q.natDegree - 1)
  rw [topPairing, pow_add, ← div_div, le_div_iff₀ (pow_pos hr (Q.natDegree - 1))]
  exact htop

/-- **Cartier-weighted pairing estimate (`wild-resolvent-transport.md` §4, eqs. (6)–(8)):**
on a terminal residue row with `d_t = #sP`, `d'_t = #sQ` (`0 < d'_t`, `d_t + d'_t = e`),
`ρ_t + ρ'_t = 1 / (p - 1)`, and nonnegative intermediate Cartier excesses `I_k, I'_l ≥ 0`,
substituting the weighted Cartier bounds `level(v) ≥ ρ_t + (d_t - 1)/e + I_k` and
`level(w) ≥ ρ'_t + (d'_t - 1)/e + I'_l` into `norm_topPairing_splitting_le_of_roots` yields the
tame-size valuation bound `v_p(<q_s(v), w>) ≥ 1 / (p - 1) - 1 / e + I_k + I'_l ≥ 1 / (p - 1) - 1 / e`
for every prime `p ≥ 2` (including `p = 2` and arbitrary wild ramification). -/
theorem norm_topPairing_cartier_le [IsUltrametricDist K] {ι₁ ι₂ : Type*}
    {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (sP : Finset ι₁) (sQ : Finset ι₂) (hsQ : sQ.Nonempty)
    (hdeg_sum : sP.card + sQ.card = e)
    (α : ι₁ → K) (β : ι₂ → K)
    (hα : ∀ i ∈ sP, ‖α i‖ ≤ (p : ℝ) ^ (-(1 / (e : ℝ))))
    (hβ : ∀ j ∈ sQ, ‖β j‖ ≤ (p : ℝ) ^ (-(1 / (e : ℝ))))
    {ρ_t ρ'_t I_k I'_l : ℝ} (hρ_sum : ρ_t + ρ'_t = 1 / ((p : ℝ) - 1))
    (hIk : 0 ≤ I_k) (hIl : 0 ≤ I'_l)
    {u v w : Polynomial K} (hu : WeightedBound ((p : ℝ) ^ (-(1 / (e : ℝ)))) 1 u)
    (A_split : Fin (∏ i ∈ sP, (Polynomial.X - Polynomial.C (α i))).natDegree → Polynomial K)
    (hA_split : ∀ i, WeightedBound ((p : ℝ) ^ (-(1 / (e : ℝ)))) 1 (A_split i))
    (hv : WeightedBound ((p : ℝ) ^ (-(1 / (e : ℝ))))
      ((p : ℝ) ^ (-(ρ_t + ((sP.card : ℝ) - 1) / (e : ℝ) + I_k))) v)
    (hw : WeightedBound ((p : ℝ) ^ (-(1 / (e : ℝ))))
      ((p : ℝ) ^ (-(ρ'_t + ((sQ.card : ℝ) - 1) / (e : ℝ) + I'_l))) w) :
    let P := ∏ i ∈ sP, (Polynomial.X - Polynomial.C (α i))
    let Q := ∏ j ∈ sQ, (Polynomial.X - Polynomial.C (β j))
    ‖topPairing Q u ((v /ₘ P) - ∑ i : Fin P.natDegree, (v %ₘ P).coeff i • A_split i) w‖ ≤
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - 1 / (e : ℝ) + I_k + I'_l)) ∧
    ‖topPairing Q u ((v /ₘ P) - ∑ i : Fin P.natDegree, (v %ₘ P).coeff i • A_split i) w‖ ≤
      (p : ℝ) ^ (1 / (e : ℝ) - 1 / ((p : ℝ) - 1)) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have he_pos : (0 : ℝ) < e := by exact_mod_cast he
  set r : ℝ := (p : ℝ) ^ (-(1 / (e : ℝ)))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hp_pos _
  have hr_le1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp_ge1 (neg_nonpos.2 (by positivity))
  have h1 := norm_topPairing_splitting_le_of_roots sP sQ hsQ α β hr_pos hr_le1
    (Real.rpow_nonneg hp_pos.le _) (Real.rpow_nonneg hp_pos.le _) hα hβ hu A_split hA_split hv hw
  have h_rhs :
      (p : ℝ) ^ (-(ρ_t + ((sP.card : ℝ) - 1) / (e : ℝ) + I_k)) *
          (p : ℝ) ^ (-(ρ'_t + ((sQ.card : ℝ) - 1) / (e : ℝ) + I'_l)) /
          r ^ (sP.card + sQ.card - 1) =
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - 1 / (e : ℝ) + I_k + I'_l)) := by
    rw [hdeg_sum, ← Real.rpow_add hp_pos, ← Real.rpow_mul_natCast hp_pos.le, ← Real.rpow_sub hp_pos]
    congr 1
    have hsum_cast : (sP.card : ℝ) + (sQ.card : ℝ) = (e : ℝ) := by exact_mod_cast hdeg_sum
    have he1_cast : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by
      rw [Nat.cast_sub he, Nat.cast_one]
    rw [he1_cast]
    have h_div : ((sP.card : ℝ) - 1) / (e : ℝ) + ((sQ.card : ℝ) - 1) / (e : ℝ) =
        1 - 2 / (e : ℝ) := by
      field_simp [he_pos.ne']
      linarith
    have h_div2 : (-(1 / (e : ℝ))) * ((e : ℝ) - 1) = -(1 - 1 / (e : ℝ)) := by
      field_simp [he_pos.ne']
    have h_two : (2 : ℝ) / (e : ℝ) = 2 * (1 / (e : ℝ)) := by ring
    linarith
  have h_exact :
      ‖topPairing (∏ j ∈ sQ, (Polynomial.X - Polynomial.C (β j))) u
        ((v /ₘ ∏ i ∈ sP, (Polynomial.X - Polynomial.C (α i))) -
          ∑ i : Fin (∏ i ∈ sP, (Polynomial.X - Polynomial.C (α i))).natDegree,
            (v %ₘ ∏ i ∈ sP, (Polynomial.X - Polynomial.C (α i))).coeff i • A_split i) w‖ ≤
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - 1 / (e : ℝ) + I_k + I'_l)) :=
    h1.trans_eq h_rhs
  refine ⟨h_exact, h_exact.trans ?_⟩
  refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
  linarith

/-- **Shorter-trace exponential threshold (`wild-resolvent-transport.md` §5 eq. (11),
`wild-split-theta-theorem.md` §3):**
for every prime `p` (`p ≥ 2`), `l ≤ k`, `0 ≤ ρ_s`, and complementary radii `ρ_s + ρ'_u = 1 / (p - 1)`:
`1 / (p - 1) + l ≤ p ^ l / (p - 1) ≤ p ^ k * ρ_s + p ^ l * ρ'_u`.
Thus shorter-trace errors of valuation `≥ -l` scale to valuation `≥ 1 / (p - 1)` and exponentiate
integrally. -/
theorem wild_shorter_trace_exp_threshold {p k l : ℕ} (hp : p.Prime) (hlk : l ≤ k)
    {ρ_s ρ'_u : ℝ} (hρ_nn : 0 ≤ ρ_s) (hρ_sum : ρ_s + ρ'_u = 1 / ((p : ℝ) - 1)) :
    1 / ((p : ℝ) - 1) + (l : ℝ) ≤ (p : ℝ) ^ l / ((p : ℝ) - 1) ∧
    (p : ℝ) ^ l / ((p : ℝ) - 1) ≤ (p : ℝ) ^ k * ρ_s + (p : ℝ) ^ l * ρ'_u := by
  have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hp.one_lt)
  constructor
  · have h_geom : ((p : ℝ) - 1) * (l : ℝ) ≤ (p : ℝ) ^ l - 1 := by
      have h_sum : ((p : ℝ) - 1) * ∑ j ∈ Finset.range l, (p : ℝ) ^ j = (p : ℝ) ^ l - 1 := by
        rw [mul_comm]
        exact geom_sum_mul (p : ℝ) l
      rw [← h_sum]
      refine mul_le_mul_of_nonneg_left ?_ hp_sub_pos.le
      calc
        (l : ℝ) = ∑ _j ∈ Finset.range l, (1 : ℝ) := by simp
        _ ≤ ∑ j ∈ Finset.range l, (p : ℝ) ^ j :=
            Finset.sum_le_sum fun j _ ↦ one_le_pow₀ hp_ge1
    rw [div_add', le_div_iff₀ hp_sub_pos]
    · rw [div_mul_cancel₀ _ hp_sub_pos.ne']
      linarith
    · exact hp_sub_pos.ne'
  · have hpow : (p : ℝ) ^ l ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hp_ge1 hlk
    have hmul : (p : ℝ) ^ l * ρ_s ≤ (p : ℝ) ^ k * ρ_s := mul_le_mul_of_nonneg_right hpow hρ_nn
    have h_eq : (p : ℝ) ^ l / ((p : ℝ) - 1) = (p : ℝ) ^ l * (ρ_s + ρ'_u) := by
      rw [hρ_sum]
      ring
    linarith

end WeightedPairing

section RegularizedExp

variable {p : ℕ} [Fact p.Prime] {R : Type*} [Fintype R]

private lemma coeff_pow_eq_zero_of_degree_lt {G : MvPowerSeries R ℂ_[p]}
    (hG0 : constantCoeff G = 0) :
    ∀ (k : ℕ) (d : R →₀ ℕ), d.degree < k → coeff d (G ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro d hd; omega
  | succ k ih =>
    intro d hd
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hadd : x.1 + x.2 = d := mem_antidiagonal.mp hx
    have hdeg : x.1.degree + x.2.degree = d.degree := by
      simp only [Finsupp.degree_eq_sum, ← Finset.sum_add_distrib, ← hadd, Finsupp.add_apply]
    by_cases hx2 : x.2 = 0
    · rw [hx2, coeff_zero_eq_constantCoeff_apply, hG0, mul_zero]
    · have hx2_pos : 0 < x.2.degree := by
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx2
        have hpos : 0 < x.2 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        exact lt_of_lt_of_le hpos (by
          rw [Finsupp.degree_eq_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      rw [ih x.1 (by omega), zero_mul]

omit [Fintype R] in
private lemma norm_coeff_pow_le {G : MvPowerSeries R ℂ_[p]} {B : ℝ} (hB : 0 ≤ B)
    (hG : ∀ d, ‖coeff d G‖ ≤ B) :
    ∀ (k : ℕ) (d : R →₀ ℕ), ‖coeff d (G ^ k)‖ ≤ B ^ k := by
  intro k
  induction k with
  | zero =>
    intro d
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    intro d
    rw [pow_succ, pow_succ, coeff_mul]
    refine norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (pow_nonneg hB k) hB) ?_
    rintro ⟨a, b⟩ _
    rw [norm_mul]
    exact mul_le_mul (ih a) (hG b) (norm_nonneg _) (pow_nonneg hB k)

private lemma integralCoeffs_expSubst {G : MvPowerSeries R ℂ_[p]}
    (hG0 : constantCoeff G = 0)
    (hG : ∀ d, ‖coeff d G‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))) :
    IntegralCoeffs (New.expSubst G) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
  have hsub : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero hG0
  intro d
  rw [New.expSubst, PowerSeries.coeff_subst hsub]
  have hfin : (∑ᶠ k : ℕ, PowerSeries.coeff k (PowerSeries.exp ℂ_[p]) • coeff d (G ^ k)) =
      ∑ k ∈ Finset.range (d.degree + 1),
        PowerSeries.coeff k (PowerSeries.exp ℂ_[p]) • coeff d (G ^ k) := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (d.degree + 1))]
    intro k hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push Not at hge
    have h0 : coeff d (G ^ k) = 0 := coeff_pow_eq_zero_of_degree_lt hG0 k d (by omega)
    exact hk (by simp [h0])
  rw [hfin]
  refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ ↦ ?_
  rw [PowerSeries.coeff_exp, smul_eq_mul, map_div₀, map_one, map_natCast, norm_mul, norm_div,
    norm_one]
  have hfact_pos : 0 < ‖(k.factorial : ℂ_[p])‖ :=
    norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))
  rw [one_div, inv_mul_le_iff₀ hfact_pos, mul_one]
  calc
    ‖coeff d (G ^ k)‖ ≤ ((p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))) ^ k :=
      norm_coeff_pow_le (Real.rpow_nonneg hp_pos.le _) hG k d
    _ = (p : ℝ) ^ (-((k : ℝ) / ((p : ℝ) - 1))) := by
      rw [← Real.rpow_mul_natCast hp_pos.le]
      congr 1
      ring
    _ ≤ ‖(k.factorial : ℂ_[p])‖ := by
      rw [New.norm_factorial_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (mod_cast hp_prime.one_le)
        (neg_le_neg (div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _))
          (sub_pos.2 (mod_cast hp_prime.one_lt)).le))

private lemma rescale_expSubst (a : R → ℂ_[p]) {G : MvPowerSeries R ℂ_[p]}
    (hG0 : constantCoeff G = 0) :
    rescale a (New.expSubst G) = New.expSubst (rescale a G) := by
  have hG : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero hG0
  have ha : PowerSeries.HasSubst (rescale a G) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by rw [const_rescale, hG0])
  ext d
  rw [coeff_rescale, New.expSubst, New.expSubst, PowerSeries.coeff_subst hG,
    PowerSeries.coeff_subst ha, finsum_eq_sum_of_support_subset _ (s := Finset.range (d.degree + 1)),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (d.degree + 1)), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, smul_eq_mul, ← map_pow, coeff_rescale]
    ring
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push Not at hge
    have h0 : coeff d ((rescale a G) ^ k) = 0 :=
      coeff_pow_eq_zero_of_degree_lt (by rw [const_rescale, hG0]) k d (by omega)
    exact hk (by simp [h0])
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push Not at hge
    have h0 : coeff d (G ^ k) = 0 := coeff_pow_eq_zero_of_degree_lt hG0 k d (by omega)
    exact hk (by simp [h0])

/-- **Regularized-exponent closed-polydisc bound (`wild-split-theta-theorem.md` §4 eqs. (1)–(2),
`wild-resolvent-transport.md` §6 eqs. (12)–(14), `ramified-jet-comparison.md` §4 eqs. (9)–(11)):**
if a normalized series factors as `F = U * exp(H + E_rem)` with `U` integral, `H` of order
`≥ kH` (`kH > 0`) and valuation `≥ 1 / (p - 1) - C / e`, and `E_rem` of order `≥ kR` (`kR > 0`)
and valuation `≥ 1 / (p - 1) - 1 / e`, then `F.rescale a` is integral for every extra radius
`‖a i‖ ≤ p ^ (-Δ)` with `Δ ≥ max (C / (kH * e)) (1 / (kR * e))`.
- `kH = 2, kR = 3` recovers `wild-split-theta-theorem.md` §4 (`Δ = C / (2 e)` for `C ≥ 1`);
- `kH = 2, C = 1, E_rem = 0` recovers `tame-base-tower.md` §5 (`Δ = 1 / (2 e)`);
- `kH = p + 1, C = 1, E_rem = 0` recovers the sharper unramified-base bound `Δ = 1 / ((p + 1) e)`
  of `ramified-jet-comparison.md` §4 eqs. (9)–(11). -/
theorem integral_rescale_of_regularized_exp {C Δ : ℝ} {e kH kR : ℕ}
    (he : 0 < e) (hkH : 0 < kH) (hkR : 0 < kR)
    (hΔ0 : 0 ≤ Δ) (hΔH : C / ((kH : ℝ) * (e : ℝ)) ≤ Δ) (hΔR : 1 / ((kR : ℝ) * (e : ℝ)) ≤ Δ)
    {U H E_rem : MvPowerSeries R ℂ_[p]}
    (hU : IntegralCoeffs U)
    (hH_deg : ∀ d, coeff d H ≠ 0 → kH ≤ d.degree)
    (hH_norm : ∀ d, ‖coeff d H‖ ≤ (p : ℝ) ^ (C / (e : ℝ) - 1 / ((p : ℝ) - 1)))
    (hR_deg : ∀ d, coeff d E_rem ≠ 0 → kR ≤ d.degree)
    (hR_norm : ∀ d, ‖coeff d E_rem‖ ≤ (p : ℝ) ^ (1 / (e : ℝ) - 1 / ((p : ℝ) - 1)))
    {a : R → ℂ_[p]} (ha : ∀ i, ‖a i‖ ≤ (p : ℝ) ^ (-Δ)) :
    IntegralCoeffs (rescale a (U * New.expSubst (H + E_rem))) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
  have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_prime.one_le
  have hkH_pos : (0 : ℝ) < kH := by exact_mod_cast hkH
  have hkR_pos : (0 : ℝ) < kR := by exact_mod_cast hkR
  have ha1 (i : R) : ‖a i‖ ≤ 1 :=
    (ha i).trans (Real.rpow_le_one_of_one_le_of_nonpos hp_ge1 (neg_nonpos.2 hΔ0))
  have hH0 : constantCoeff H = 0 := by
    by_contra hne
    have h2 := hH_deg 0 (by simpa [coeff_zero_eq_constantCoeff_apply] using hne)
    simp at h2
    omega
  have hR0 : constantCoeff E_rem = 0 := by
    by_contra hne
    have h3 := hR_deg 0 (by simpa [coeff_zero_eq_constantCoeff_apply] using hne)
    simp at h3
    omega
  have hHR0 : constantCoeff (H + E_rem) = 0 := by simp [hH0, hR0]
  rw [map_mul, rescale_expSubst a hHR0]
  refine integralCoeffs_mul (integralCoeffs_rescale hU ha1) (integralCoeffs_expSubst ?_ ?_)
  · rw [const_rescale, hHR0]
  · intro d
    rw [map_add, map_add]
    have hprod_le : ‖d.prod fun i k ↦ a i ^ k‖ ≤ (p : ℝ) ^ (-(Δ * (d.degree : ℝ))) := by
      rw [Finsupp.prod, norm_prod]
      calc
        ∏ i ∈ d.support, ‖a i ^ d i‖
          ≤ ∏ i ∈ d.support, ((p : ℝ) ^ (-Δ)) ^ d i := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
              rw [norm_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (ha i) (d i)
        _ = ((p : ℝ) ^ (-Δ)) ^ d.degree := by
              rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
              congr 1
              exact Finsupp.sum_fintype d (fun _ k ↦ k) (by simp)
        _ = (p : ℝ) ^ (-(Δ * (d.degree : ℝ))) := by
              rw [← Real.rpow_mul_natCast hp_pos.le]
              congr 1
              ring
    have hH_d : ‖coeff d (rescale a H)‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
      by_cases hz : coeff d H = 0
      · simp [coeff_rescale, hz, Real.rpow_nonneg hp_pos.le]
      · have hdegH : (kH : ℝ) ≤ (d.degree : ℝ) := by exact_mod_cast hH_deg d hz
        rw [coeff_rescale, norm_mul]
        calc
          ‖d.prod fun i k ↦ a i ^ k‖ * ‖coeff d H‖
            ≤ (p : ℝ) ^ (-(Δ * (d.degree : ℝ))) * (p : ℝ) ^ (C / (e : ℝ) - 1 / ((p : ℝ) - 1)) :=
              mul_le_mul hprod_le (hH_norm d) (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _)
          _ = (p : ℝ) ^ (-(Δ * (d.degree : ℝ)) + (C / (e : ℝ) - 1 / ((p : ℝ) - 1))) :=
              (Real.rpow_add hp_pos _ _).symm
          _ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
              refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
              have hkHΔ : C / (e : ℝ) ≤ (kH : ℝ) * Δ := by
                have he_pos : (0 : ℝ) < e := by exact_mod_cast he
                rw [div_le_iff₀ (by positivity : (0 : ℝ) < (kH : ℝ) * e)] at hΔH
                rw [div_le_iff₀ he_pos]
                nlinarith
              have hdegΔ : (kH : ℝ) * Δ ≤ Δ * (d.degree : ℝ) := by
                simpa [mul_comm] using mul_le_mul_of_nonneg_left hdegH hΔ0
              linarith
    have hR_d : ‖coeff d (rescale a E_rem)‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
      by_cases hz : coeff d E_rem = 0
      · simp [coeff_rescale, hz, Real.rpow_nonneg hp_pos.le]
      · have hdegR : (kR : ℝ) ≤ (d.degree : ℝ) := by exact_mod_cast hR_deg d hz
        rw [coeff_rescale, norm_mul]
        calc
          ‖d.prod fun i k ↦ a i ^ k‖ * ‖coeff d E_rem‖
            ≤ (p : ℝ) ^ (-(Δ * (d.degree : ℝ))) * (p : ℝ) ^ (1 / (e : ℝ) - 1 / ((p : ℝ) - 1)) :=
              mul_le_mul hprod_le (hR_norm d) (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _)
          _ = (p : ℝ) ^ (-(Δ * (d.degree : ℝ)) + (1 / (e : ℝ) - 1 / ((p : ℝ) - 1))) :=
              (Real.rpow_add hp_pos _ _).symm
          _ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
              refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
              have hkRΔ : 1 / (e : ℝ) ≤ (kR : ℝ) * Δ := by
                have he_pos : (0 : ℝ) < e := by exact_mod_cast he
                rw [div_le_iff₀ (by positivity : (0 : ℝ) < (kR : ℝ) * e)] at hΔR
                rw [div_le_iff₀ he_pos]
                nlinarith
              have hdegΔ : (kR : ℝ) * Δ ≤ Δ * (d.degree : ℝ) := by
                simpa [mul_comm] using mul_le_mul_of_nonneg_left hdegR hΔ0
              linarith
    exact (norm_add_le_max _ _).trans (max_le hH_d hR_d)

private lemma coeff_finsupp_prod_pow_eq_zero_of_degree_lt {X : R → MvPowerSeries R ℂ_[p]}
    (hX0 : ∀ r, constantCoeff (X r) = 0) (e : R →₀ ℕ) :
    ∀ d : R →₀ ℕ, d.degree < e.degree → coeff d (e.prod fun r k ↦ X r ^ k) = 0 := by
  induction e using Finsupp.induction with
  | zero =>
    intro d hd
    simp at hd
  | single_add r k e' hr hk ih =>
    intro d hd
    have hprod : (Finsupp.single r k + e').prod (fun r' n ↦ X r' ^ n) =
        X r ^ k * e'.prod (fun r' n ↦ X r' ^ n) := by
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      congr 1
      exact Finsupp.prod_single_index (pow_zero _)
    have hdeg_e : (Finsupp.single r k + e').degree = k + e'.degree := by
      simp only [Finsupp.degree_eq_sum, Finsupp.add_apply, Finset.sum_add_distrib,
        Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hprod, coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hadd : x.1 + x.2 = d := mem_antidiagonal.mp hx
    have hdeg_d : x.1.degree + x.2.degree = d.degree := by
      simp only [Finsupp.degree_eq_sum, ← Finset.sum_add_distrib, ← hadd, Finsupp.add_apply]
    by_cases h1 : x.1.degree < k
    · rw [coeff_pow_eq_zero_of_degree_lt (hX0 r) k x.1 h1, zero_mul]
    · rw [ih x.2 (by omega), mul_zero]

omit [Fintype R] in
private lemma integralCoeffs_finsupp_prod_pow {X : R → MvPowerSeries R ℂ_[p]}
    (hX_int : ∀ r, IntegralCoeffs (X r)) (e : R →₀ ℕ) :
    IntegralCoeffs (e.prod fun r k ↦ X r ^ k) := by
  rw [Finsupp.prod]
  have hpow (r : R) (k : ℕ) : IntegralCoeffs (X r ^ k) := by
    induction k with
    | zero =>
      rw [pow_zero]
      exact integralCoeffs_iff_mem_range.mpr (map (integers ℂ_[p]).subtype).range.one_mem
    | succ k ih =>
      rw [pow_succ]
      exact integralCoeffs_mul ih (hX_int r)
  induction e.support using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact integralCoeffs_iff_mem_range.mpr (map (integers ℂ_[p]).subtype).range.one_mem
  | @insert r s hr ih =>
    rw [Finset.prod_insert hr]
    exact integralCoeffs_mul (hpow r (e r)) ih

private lemma order_ge_subst {G : MvPowerSeries R ℂ_[p]} {X : R → MvPowerSeries R ℂ_[p]}
    (hX0 : ∀ r, constantCoeff (X r) = 0) {m : ℕ}
    (hG_deg : ∀ e, coeff e G ≠ 0 → m ≤ e.degree) :
    ∀ d, coeff d (G.subst X) ≠ 0 → m ≤ d.degree := by
  have hX : MvPowerSeries.HasSubst X := MvPowerSeries.hasSubst_of_constantCoeff_zero hX0
  intro d hd
  rw [MvPowerSeries.coeff_subst hX] at hd
  by_contra hlt
  push Not at hlt
  apply hd
  refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
  by_cases he : coeff e G = 0
  · simp [he]
  · have hme : m ≤ e.degree := hG_deg e he
    rw [coeff_finsupp_prod_pow_eq_zero_of_degree_lt hX0 e d (by omega), smul_zero]

private lemma norm_coeff_subst_le {G : MvPowerSeries R ℂ_[p]} {X : R → MvPowerSeries R ℂ_[p]}
    (hX0 : ∀ r, constantCoeff (X r) = 0) (hX_int : ∀ r, IntegralCoeffs (X r))
    {B : ℝ} (hB : 0 ≤ B) (hG : ∀ e, ‖coeff e G‖ ≤ B) :
    ∀ d, ‖coeff d (G.subst X)‖ ≤ B := by
  have hX : MvPowerSeries.HasSubst X := MvPowerSeries.hasSubst_of_constantCoeff_zero hX0
  intro d
  rw [MvPowerSeries.coeff_subst hX]
  have hfin : (Function.support fun e : R →₀ ℕ ↦
      coeff e G • coeff d (e.prod fun r k ↦ X r ^ k)).Finite := by
    have hdeg_fin : {e : R →₀ ℕ | e.degree ≤ d.degree}.Finite := by
      let f : (R →₀ ℕ) → (R → Fin (d.degree + 1)) :=
        fun e r ↦ ⟨min (e r) d.degree, Nat.lt_succ_of_le (min_le_right _ _)⟩
      refine Set.Finite.of_finite_image (f := f) (Set.toFinite _) fun e₁ he₁ e₂ he₂ hfeq ↦ ?_
      ext r
      have h1 : e₁ r ≤ d.degree :=
        (Finset.single_le_sum (f := fun x : R ↦ e₁ x) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ r)).trans (Finsupp.degree_eq_sum e₁ ▸ he₁)
      have h2 : e₂ r ≤ d.degree :=
        (Finset.single_le_sum (f := fun x : R ↦ e₂ x) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ r)).trans (Finsupp.degree_eq_sum e₂ ▸ he₂)
      have hval := congrArg (fun g ↦ (g r).val) hfeq
      simpa only [f, min_eq_left h1, min_eq_left h2] using hval
    refine hdeg_fin.subset fun e he ↦ ?_
    simp only [Function.mem_support, ne_eq] at he
    by_contra hgt
    have hgt' : d.degree < e.degree := Nat.lt_of_not_le hgt
    exact he (by rw [coeff_finsupp_prod_pow_eq_zero_of_degree_lt hX0 e d hgt', smul_zero])
  rw [finsum_eq_sum _ hfin]
  refine norm_sum_le_of_forall_le_of_nonneg hB fun e _ ↦ ?_
  rw [smul_eq_mul, norm_mul]
  calc
    ‖coeff e G‖ * ‖coeff d (e.prod fun r k ↦ X r ^ k)‖
      ≤ B * 1 := mul_le_mul (hG e) (integralCoeffs_finsupp_prod_pow hX_int e d) (norm_nonneg _) hB
    _ = B := mul_one B

/-- **Integral inverse-chart transport of the regularized-exponent closed-polydisc bound
(`wild-resolvent-transport.md` §6 eqs. (12)–(14), `wild-split-theta-theorem.md` §4):**
substituting ANY integral formal chart `X : R → MvPowerSeries R ℂ_[p]` (`constantCoeff (X r) = 0`,
`IntegralCoeffs (X r)`, e.g. the inverse of the weighted cyclic Cartier chart) into
`F = U * exp(H + E_rem)` preserves order `≥ kH` on `H`, order `≥ kR` on `E_rem`, integrality of `U`,
and both coefficient bounds, yielding `IntegralCoeffs (rescale a (F.subst X))` at every extra
radius `‖a i‖ ≤ p ^ (-Δ)` with `Δ ≥ max (C / (kH * e)) (1 / (kR * e))`. -/
theorem integral_rescale_subst_of_regularized_exp {C Δ : ℝ} {e kH kR : ℕ}
    (he : 0 < e) (hkH : 0 < kH) (hkR : 0 < kR)
    (hΔ0 : 0 ≤ Δ) (hΔH : C / ((kH : ℝ) * (e : ℝ)) ≤ Δ) (hΔR : 1 / ((kR : ℝ) * (e : ℝ)) ≤ Δ)
    {U H E_rem : MvPowerSeries R ℂ_[p]}
    (hU : IntegralCoeffs U)
    (hH_deg : ∀ d, coeff d H ≠ 0 → kH ≤ d.degree)
    (hH_norm : ∀ d, ‖coeff d H‖ ≤ (p : ℝ) ^ (C / (e : ℝ) - 1 / ((p : ℝ) - 1)))
    (hR_deg : ∀ d, coeff d E_rem ≠ 0 → kR ≤ d.degree)
    (hR_norm : ∀ d, ‖coeff d E_rem‖ ≤ (p : ℝ) ^ (1 / (e : ℝ) - 1 / ((p : ℝ) - 1)))
    (X : R → MvPowerSeries R ℂ_[p])
    (hX0 : ∀ r, constantCoeff (X r) = 0)
    (hX_int : ∀ r, IntegralCoeffs (X r))
    {a : R → ℂ_[p]} (ha : ∀ i, ‖a i‖ ≤ (p : ℝ) ^ (-Δ)) :
    IntegralCoeffs (rescale a ((U * New.expSubst (H + E_rem)).subst X)) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hX : MvPowerSeries.HasSubst X := MvPowerSeries.hasSubst_of_constantCoeff_zero hX0
  have hH0 : constantCoeff H = 0 := by
    by_contra hne
    have h2 := hH_deg 0 (by simpa [coeff_zero_eq_constantCoeff_apply] using hne)
    simp at h2
    omega
  have hR0 : constantCoeff E_rem = 0 := by
    by_contra hne
    have h3 := hR_deg 0 (by simpa [coeff_zero_eq_constantCoeff_apply] using hne)
    simp at h3
    omega
  have hHR0 : constantCoeff (H + E_rem) = 0 := by simp [hH0, hR0]
  have hsub_exp : (New.expSubst (H + E_rem)).subst X = New.expSubst (H.subst X + E_rem.subst X) := by
    have hHR : PowerSeries.HasSubst (H + E_rem) := PowerSeries.HasSubst.of_constantCoeff_zero hHR0
    rw [← MvPowerSeries.subst_add hX]
    exact MvPowerSeries.subst_comp_subst_apply hHR.const hX (PowerSeries.exp ℂ_[p])
  rw [MvPowerSeries.subst_mul hX, hsub_exp]
  exact integral_rescale_of_regularized_exp he hkH hkR hΔ0 hΔH hΔR
    (norm_coeff_subst_le hX0 hX_int zero_le_one hU)
    (order_ge_subst hX0 hH_deg)
    (norm_coeff_subst_le hX0 hX_int (Real.rpow_nonneg hp_pos.le _) hH_norm)
    (order_ge_subst hX0 hR_deg)
    (norm_coeff_subst_le hX0 hX_int (Real.rpow_nonneg hp_pos.le _) hR_norm) ha

end RegularizedExp

/-! ## Norm-similitude degeneration (`ramified-base-theta.md` §4; former `𝔽₂` helper
`splitQuadraticRefinement_spec` superseded on `Main` by `integral_rescale_of_normSimilitude_limit`,
which handles `p = 2` and `p = 3` directly over `ℂ_[p]`) -/

section SplitDyadicAndDegeneration

private lemma coeff_pow_eq_zero_of_degree_lt_generic {K R : Type*} [CommRing K] [Fintype R]
    {g : MvPowerSeries R K} (hg0 : constantCoeff g = 0) :
    ∀ (k : ℕ) (d : R →₀ ℕ), d.degree < k → coeff d (g ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro d hd; omega
  | succ k ih =>
    intro d hd
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hadd : x.1 + x.2 = d := mem_antidiagonal.mp hx
    have hdeg : x.1.degree + x.2.degree = d.degree := by
      simp only [Finsupp.degree_eq_sum, ← Finset.sum_add_distrib, ← hadd, Finsupp.add_apply]
    by_cases hx2 : x.2 = 0
    · rw [hx2, coeff_zero_eq_constantCoeff_apply, hg0, mul_zero]
    · have hx2_pos : 0 < x.2.degree := by
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx2
        have hpos : 0 < x.2 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        exact lt_of_lt_of_le hpos (by
          rw [Finsupp.degree_eq_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      rw [ih x.1 (by omega), zero_mul]

/-- The coefficient of the limiting frame at a multi-index only uses the
norm bounds on ratio coefficients at its subindices. -/
theorem norm_coeff_rescale_le_of_normSimilitude_limit {K R : Type*} [NormedField K]
    [IsUltrametricDist K] [CharZero K] [Fintype R]
    {f : MvPowerSeries R K} (hf₀ : constantCoeff f = 1)
    (e : R → K) (a : ℕ → R → K) (N : ℕ → ℕ)
    (ha : ∀ r, Filter.Tendsto (fun k ↦ a k r) Filter.atTop (nhds (e r)))
    (hN : Filter.Tendsto (fun k ↦ ‖(N k : K)‖) Filter.atTop (nhds 0))
    (d : R →₀ ℕ)
    (hU : ∀ k, ∀ c ≤ d, ‖coeff c (rescale (a k) f * (f ^ N k).invOfUnit 1)‖ ≤ 1) :
    ‖coeff d (rescale e f)‖ ≤ 1 := by
  let g : MvPowerSeries R K := f - 1
  have hg₀ : constantCoeff g = 0 := by simp [g, hf₀]
  have hf_eq : f = 1 + g := by simp [g]
  have h_choose_norm (n j : ℕ) (hj : 1 ≤ j) :
      ‖(n.choose j : K)‖ ≤ ‖(n : K)‖ / ‖(j.factorial : K)‖ := by
    have hfac_ne : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
    have hfac_pos : 0 < ‖(j.factorial : K)‖ := norm_pos_iff.2 hfac_ne
    rw [le_div_iff₀ hfac_pos, ← norm_mul, ← Nat.cast_mul, mul_comm (n.choose j),
      ← Nat.descFactorial_eq_factorial_mul_choose]
    cases j with
    | zero => omega
    | succ j' =>
      cases n with
      | zero => simp
      | succ n' =>
        rw [Nat.succ_descFactorial_succ, Nat.cast_mul, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one _ _)
  have h_pow_tendsto (b : R →₀ ℕ) (hb : b ≠ 0) :
      Filter.Tendsto (fun k ↦ ‖coeff b (f ^ N k)‖) Filter.atTop (nhds 0) := by
    let C_b : ℝ := ∑ j ∈ Finset.Icc 1 b.degree, ‖coeff b (g ^ j)‖ / ‖(j.factorial : K)‖
    have hC_nn : 0 ≤ C_b := Finset.sum_nonneg fun j _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)
    have h_bound (k : ℕ) : ‖coeff b (f ^ N k)‖ ≤ ‖(N k : K)‖ * C_b := by
      have hbin : f ^ N k = ∑ j ∈ Finset.range (N k + 1), (N k).choose j • g ^ j := by
        rw [hf_eq, add_comm, add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_pow, mul_one, nsmul_eq_mul, mul_comm]
      rw [hbin, map_sum]
      have hterm_le (j : ℕ) :
          ‖coeff b ((N k).choose j • g ^ j)‖ ≤
            if j ∈ Finset.Icc 1 b.degree then
              ‖(N k : K)‖ * (‖coeff b (g ^ j)‖ / ‖(j.factorial : K)‖)
            else 0 := by
        by_cases hj0 : j = 0
        · subst hj0
          have h0 : coeff b (1 : MvPowerSeries R K) = 0 := by
            rw [coeff_one, ite_eq_right hb]
          simp [h0]
        · by_cases hj_le : j ≤ b.degree
          · have hmem : j ∈ Finset.Icc 1 b.degree := Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero hj0, hj_le⟩
            rw [ite_eq_left hmem, map_nsmul, nsmul_eq_mul, norm_mul]
            calc
              ‖((N k).choose j : K)‖ * ‖coeff b (g ^ j)‖
                ≤ (‖(N k : K)‖ / ‖(j.factorial : K)‖) * ‖coeff b (g ^ j)‖ :=
                  mul_le_mul_of_nonneg_right (h_choose_norm (N k) j (Nat.pos_of_ne_zero hj0))
                    (norm_nonneg _)
              _ = ‖(N k : K)‖ * (‖coeff b (g ^ j)‖ / ‖(j.factorial : K)‖) := by ring
          · have hgt : b.degree < j := Nat.lt_of_not_le hj_le
            have hmem : j ∉ Finset.Icc 1 b.degree := fun h ↦ hj_le (Finset.mem_Icc.1 h).2
            rw [ite_eq_right hmem, map_nsmul,
              coeff_pow_eq_zero_of_degree_lt_generic hg₀ j b hgt, smul_zero, norm_zero]
      calc
        ‖∑ j ∈ Finset.range (N k + 1), coeff b ((N k).choose j • g ^ j)‖
          ≤ ∑ j ∈ Finset.range (N k + 1), ‖coeff b ((N k).choose j • g ^ j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (N k + 1),
              (if j ∈ Finset.Icc 1 b.degree then
                ‖(N k : K)‖ * (‖coeff b (g ^ j)‖ / ‖(j.factorial : K)‖)
              else 0) := Finset.sum_le_sum fun j _ ↦ hterm_le j
        _ ≤ ∑ j ∈ Finset.Icc 1 b.degree,
              ‖(N k : K)‖ * (‖coeff b (g ^ j)‖ / ‖(j.factorial : K)‖) := by
            rw [← Finset.sum_filter]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ (Finset.mem_filter.1 hj).2)
              (fun j _ _ ↦ mul_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (norm_nonneg _)))
        _ = ‖(N k : K)‖ * C_b := by rw [← Finset.mul_sum]
    have h_lim : Filter.Tendsto (fun k ↦ ‖(N k : K)‖ * C_b) Filter.atTop (nhds 0) := by
      simpa using hN.mul_const C_b
    exact squeeze_zero (fun k ↦ norm_nonneg _) h_bound h_lim
  have h_lhs : Filter.Tendsto (fun k ↦ ‖coeff d (rescale (a k) f)‖) Filter.atTop
      (nhds ‖coeff d (rescale e f)‖) := by
    have hprod : Filter.Tendsto (fun k ↦ (d.prod fun r j ↦ a k r ^ j) * coeff d f)
        Filter.atTop (nhds ((d.prod fun r j ↦ e r ^ j) * coeff d f)) := by
      refine Filter.Tendsto.mul ?_ tendsto_const_nhds
      simp only [Finsupp.prod]
      have hfin_prod : ∀ s : Finset R,
          Filter.Tendsto (fun k ↦ ∏ r ∈ s, a k r ^ d r) Filter.atTop
            (nhds (∏ r ∈ s, e r ^ d r)) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert r s hr ih =>
          simp only [Finset.prod_insert hr]
          exact ((ha r).pow (d r)).mul ih
      exact hfin_prod d.support
    simpa only [coeff_rescale] using hprod.norm
  have h_rhs : Filter.Tendsto
      (fun k ↦ (1 : ℝ) + ∑ x ∈ (antidiagonal d).erase (d, 0), ‖coeff x.2 (f ^ N k)‖)
      Filter.atTop (nhds 1) := by
    have hsum : Filter.Tendsto
        (fun k ↦ ∑ x ∈ (antidiagonal d).erase (d, 0), ‖coeff x.2 (f ^ N k)‖)
        Filter.atTop (nhds 0) := by
      have hfin_sum : ∀ s : Finset ((R →₀ ℕ) × (R →₀ ℕ)),
          (∀ x ∈ s, x.2 ≠ 0) →
          Filter.Tendsto (fun k ↦ ∑ x ∈ s, ‖coeff x.2 (f ^ N k)‖) Filter.atTop (nhds 0) :=
        fun s hs ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert x s hx ih =>
            simp only [Finset.sum_insert hx]
            simpa using (h_pow_tendsto x.2 (hs x (Finset.mem_insert_self x s))).add
              (ih fun y hy ↦ hs y (Finset.mem_insert_of_mem hy))
      refine hfin_sum _ fun x hx h0 ↦ ?_
      obtain ⟨hne, heq⟩ := Finset.mem_erase.mp hx
      have hadd : x.1 + x.2 = d := mem_antidiagonal.mp heq
      rw [h0, add_zero] at hadd
      exact hne (Prod.ext hadd h0)
    simpa using tendsto_const_nhds.add hsum
  refine le_of_tendsto_of_tendsto h_lhs h_rhs (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  let U : MvPowerSeries R K := rescale (a k) f * (f ^ N k).invOfUnit 1
  have hU_eq : rescale (a k) f = U * f ^ N k := by
    have h1 : constantCoeff (f ^ N k) = 1 := by simp [hf₀]
    dsimp only [U]
    rw [mul_assoc, invOfUnit_mul (f ^ N k) 1 h1, mul_one]
  have hm : (d, 0) ∈ antidiagonal d := mem_antidiagonal.mpr (add_zero d)
  have hcoeff_split : coeff d (rescale (a k) f) =
      coeff d U + ∑ x ∈ (antidiagonal d).erase (d, 0), coeff x.1 U * coeff x.2 (f ^ N k) := by
    rw [hU_eq, coeff_mul]
    conv_lhs => rw [← Finset.insert_erase hm]
    rw [Finset.sum_insert (Finset.notMem_erase _ _),
      coeff_zero_eq_constantCoeff_apply, show constantCoeff (f ^ N k) = 1 by simp [hf₀], mul_one]
  rw [hcoeff_split]
  calc
    ‖coeff d U + ∑ x ∈ (antidiagonal d).erase (d, 0), coeff x.1 U * coeff x.2 (f ^ N k)‖
      ≤ ‖coeff d U‖ + ‖∑ x ∈ (antidiagonal d).erase (d, 0), coeff x.1 U * coeff x.2 (f ^ N k)‖ :=
        norm_add_le _ _
    _ ≤ 1 + ∑ x ∈ (antidiagonal d).erase (d, 0), ‖coeff x.1 U * coeff x.2 (f ^ N k)‖ :=
        add_le_add (hU k d le_rfl) (norm_sum_le _ _)
    _ ≤ 1 + ∑ x ∈ (antidiagonal d).erase (d, 0), ‖coeff x.2 (f ^ N k)‖ := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun x hx ↦ ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hU k x.1 (by
          have he := mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
          exact he ▸ le_self_add))

/-- **Integral degeneration of norm-similitudes to an isotropic projector (`ramified-base-theta.md`
§4, eqs. (4)–(5)):**
over any characteristic-zero ultrametric normed field `K` (including `ℂ_[p]` for ALL primes `p`,
including `p = 2` and `p = 3`, with no cube-root extraction or unramifiedness hypothesis), if
`constantCoeff f = 1`, `a k r → e r`, `‖(N k : K)‖ → 0` (`N_k → 0` `p`-adically), and
`f(a_k z) / f(z)^(N_k)` has integral coefficients for every `k`, then `f(e z)` has integral
coefficients. -/
theorem integral_rescale_of_normSimilitude_limit {K R : Type*} [NormedField K]
    [IsUltrametricDist K] [CharZero K] [Fintype R]
    {f : MvPowerSeries R K} (hf₀ : constantCoeff f = 1)
    (e : R → K) (a : ℕ → R → K) (N : ℕ → ℕ)
    (ha : ∀ r, Filter.Tendsto (fun k ↦ a k r) Filter.atTop (nhds (e r)))
    (hN : Filter.Tendsto (fun k ↦ ‖(N k : K)‖) Filter.atTop (nhds 0))
    (hU : ∀ k, IntegralCoeffs (rescale (a k) f * (f ^ N k).invOfUnit 1)) :
    IntegralCoeffs (rescale e f) :=
  fun d ↦ norm_coeff_rescale_le_of_normSimilitude_limit hf₀ e a N ha hN d (fun j c _ ↦ hU j c)

end SplitDyadicAndDegeneration

/-! ## Relative Eisenstein trace-dual contraction (`tame-base-tower.md` §§2, 4 & `ramified-base-theta.md` §10) -/

section RelativeEisenstein

variable {K : Type*} [NormedField K]

/-- Trace-dual synthetic quotient coefficient `b_a(y)` of `(f(T) - f(y)) / (T - y) = ∑_{a<d} b_a(y) T^a`
for a polynomial `f` of degree `d` (`tame-base-tower.md` §2, `ramified-base-theta.md` §10).
(Former uncalled polynomial identities `X_sub_C_mul_sum_eisensteinDualCoeff` /
`eval_sub_mul_sum_eisensteinDualCoeff` and single-exponent `norm_eisensteinContraction_bounds`
are superseded on `Main` by `norm_eisensteinDualCoeff_eq` and general 2-exponent
`norm_eisensteinContraction_twoPow_le`.) -/
def eisensteinDualCoeff (f : Polynomial K) (y : K) (a : ℕ) : K :=
  ∑ j ∈ Finset.Icc (a + 1) f.natDegree, f.coeff j * y ^ (j - 1 - a)

/-- **Exact valuation of Eisenstein trace-dual coefficients (`tame-base-tower.md` §2 eq. (5),
`ramified-base-theta.md` §10 eq. (10)):**
for any monic relative Eisenstein polynomial `f` of degree `d` (`∀ i < d, ‖f.coeff i‖ ≤ r ^ d`,
`0 < r < 1`) and any `y` with `‖y‖ = r`, every `a < d` satisfies
`‖eisensteinDualCoeff f y a‖ = r ^ (d - 1 - a)` (exact equality!). -/
theorem norm_eisensteinDualCoeff_eq [IsUltrametricDist K] {f : Polynomial K} {d : ℕ}
    (hf_monic : f.Monic) (hf_deg : f.natDegree = d)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hf_coeff : ∀ i < d, ‖f.coeff i‖ ≤ r ^ d)
    {y : K} (hy : ‖y‖ = r) {a : ℕ} (ha : a < d) :
    ‖eisensteinDualCoeff f y a‖ = r ^ (d - 1 - a) := by
  rw [eisensteinDualCoeff, hf_deg]
  have hd_mem : d ∈ Finset.Icc (a + 1) d := Finset.mem_Icc.2 ⟨ha, le_rfl⟩
  rw [← Finset.add_sum_erase _ _ hd_mem]
  have hlead : f.coeff d * y ^ (d - 1 - a) = y ^ (d - 1 - a) := by
    have h1 : f.coeff d = 1 := by rw [← hf_deg]; exact hf_monic.leadingCoeff
    rw [h1, one_mul]
  have hlead_norm : ‖f.coeff d * y ^ (d - 1 - a)‖ = r ^ (d - 1 - a) := by
    rw [hlead, norm_pow, hy]
  have hrest_lt : ‖∑ j ∈ (Finset.Icc (a + 1) d).erase d, f.coeff j * y ^ (j - 1 - a)‖ <
      r ^ (d - 1 - a) := by
    have hle : ‖∑ j ∈ (Finset.Icc (a + 1) d).erase d, f.coeff j * y ^ (j - 1 - a)‖ ≤ r ^ d := by
      refine norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr0.le d) fun j hj ↦ ?_
      have hj_ne : j ≠ d := (Finset.mem_erase.1 hj).1
      have hj_le : j ≤ d := (Finset.mem_Icc.1 (Finset.mem_erase.1 hj).2).2
      have hj_lt : j < d := lt_of_le_of_ne hj_le hj_ne
      rw [norm_mul, norm_pow, hy]
      calc
        ‖f.coeff j‖ * r ^ (j - 1 - a) ≤ r ^ d * 1 :=
          mul_le_mul (hf_coeff j hj_lt) (pow_le_one₀ hr0.le hr1.le) (pow_nonneg hr0.le _)
            (pow_nonneg hr0.le d)
        _ = r ^ d := mul_one _
    exact lt_of_le_of_lt hle (pow_lt_pow_right_of_lt_one₀ hr0 hr1 (by omega))
  rw [norm_add_eq_max_of_norm_ne_norm (by rw [hlead_norm]; exact hrest_lt.ne'),
    hlead_norm, max_eq_left hrest_lt.le]

/-- **General two-exponent Eisenstein trace-dual contraction (`wild-pilot-audit.md` §4 eqs. (9)–(11)):**
for any two exponents `P, Q ≥ 1` (including common powers `P = p^r, Q = p^l`), every term in
`∑_{a < d} x^(a P) b_a(y)^Q` and `∑_{a < d} b_a(x)^P y^(a Q)` has valuation at least
`(d - 1) * min P Q / e`, so both sums have norm `≤ r ^ ((d - 1) * min P Q)`. -/
theorem norm_eisensteinContraction_twoPow_le [IsUltrametricDist K]
    {f_x f_y : Polynomial K} {d : ℕ}
    (hfx_monic : f_x.Monic) (hfx_deg : f_x.natDegree = d)
    (hfy_monic : f_y.Monic) (hfy_deg : f_y.natDegree = d)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hfx_coeff : ∀ i < d, ‖f_x.coeff i‖ ≤ r ^ d)
    (hfy_coeff : ∀ i < d, ‖f_y.coeff i‖ ≤ r ^ d)
    {x y : K} (hx : ‖x‖ = r) (hy : ‖y‖ = r) (P Q : ℕ) :
    ‖∑ a ∈ Finset.range d, x ^ (a * P) * eisensteinDualCoeff f_y y a ^ Q‖ ≤
        r ^ ((d - 1) * min P Q) ∧
      ‖∑ a ∈ Finset.range d, eisensteinDualCoeff f_x x a ^ P * y ^ (a * Q)‖ ≤
        r ^ ((d - 1) * min P Q) := by
  have hexp_ge (a : ℕ) (ha : a < d) (A B : ℕ) :
      (d - 1) * min A B ≤ a * A + (d - 1 - a) * B := by
    calc
      (d - 1) * min A B = (a + (d - 1 - a)) * min A B := by congr 1; omega
      _ = a * min A B + (d - 1 - a) * min A B := add_mul _ _ _
      _ ≤ a * A + (d - 1 - a) * B :=
        Nat.add_le_add (Nat.mul_le_mul_left a (min_le_left A B))
          (Nat.mul_le_mul_left (d - 1 - a) (min_le_right A B))
  constructor
  · refine norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr0.le _) fun a ha ↦ ?_
    have had : a < d := Finset.mem_range.1 ha
    rw [norm_mul, norm_pow, norm_pow, hx,
      norm_eisensteinDualCoeff_eq hfy_monic hfy_deg hr0 hr1 hfy_coeff hy had, ← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one hr0.le hr1.le (hexp_ge a had P Q)
  · refine norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr0.le _) fun a ha ↦ ?_
    have had : a < d := Finset.mem_range.1 ha
    rw [norm_mul, norm_pow, norm_pow, hy,
      norm_eisensteinDualCoeff_eq hfx_monic hfx_deg hr0 hr1 hfx_coeff hx had, ← pow_mul, ← pow_add,
      add_comm]
    exact pow_le_pow_of_le_one hr0.le hr1.le (by simpa [min_comm] using hexp_ge a had Q P)

/-- **Tame-base relative Eisenstein contraction coefficient bound (`tame-base-tower.md` §§4–5,
`wild-pilot-audit.md` §4, `ramified-jet-comparison.md` §4):**
a coefficient `z : ℂ_[p]` either directly satisfies `‖z‖ ≤ p ^ (1 / (e₀ * d) - 1 / (p - 1))`, or is
bounded in norm by a two-exponent compensated Eisenstein trace-dual contraction `‖κ * C_±(P, Q)‖`
(`1 ≤ min P Q`) for monic relative Eisenstein polynomials `f_x, f_y` of degree `d` over a base of
ramification index `e₀` with `‖x‖ = ‖y‖ = p ^ (-1 / (e₀ * d))` and base normal-form scale
`‖κ‖ ≤ p ^ (1 / e₀ - 1 / (p - 1))`. -/
def IsTameBaseContractionCoeff (p e₀ d : ℕ) [Fact p.Prime] (z : ℂ_[p]) : Prop :=
  ‖z‖ ≤ (p : ℝ) ^ (1 / ((e₀ * d : ℕ) : ℝ) - 1 / ((p : ℝ) - 1)) ∨
    ∃ (f_x f_y : Polynomial ℂ_[p]) (x y κ : ℂ_[p]) (P Q : ℕ),
      f_x.Monic ∧ f_x.natDegree = d ∧ f_y.Monic ∧ f_y.natDegree = d ∧
      (∀ i < d, ‖f_x.coeff i‖ ≤ ((p : ℝ) ^ (-(1 / ((e₀ * d : ℕ) : ℝ)))) ^ d) ∧
      (∀ i < d, ‖f_y.coeff i‖ ≤ ((p : ℝ) ^ (-(1 / ((e₀ * d : ℕ) : ℝ)))) ^ d) ∧
      ‖x‖ = (p : ℝ) ^ (-(1 / ((e₀ * d : ℕ) : ℝ))) ∧
      ‖y‖ = (p : ℝ) ^ (-(1 / ((e₀ * d : ℕ) : ℝ))) ∧
      ‖κ‖ ≤ (p : ℝ) ^ (1 / (e₀ : ℝ) - 1 / ((p : ℝ) - 1)) ∧
      1 ≤ min P Q ∧
      (‖z‖ ≤ ‖κ * ∑ j ∈ Finset.range d, x ^ (j * P) * eisensteinDualCoeff f_y y j ^ Q‖ ∨
       ‖z‖ ≤ ‖κ * ∑ j ∈ Finset.range d, eisensteinDualCoeff f_x x j ^ P * y ^ (j * Q)‖)

/-- **Tame-base and unramified-base wildly-ramified-tower contraction and closed-polydisc bound
(`tame-base-tower.md` §§4–5 eqs. (3), (9)–(10), `ramified-base-theta.md` §10 eqs. (11)–(13),
`ramified-jet-comparison.md` §4 eqs. (9)–(11), `wild-pilot-audit.md` §4):**
for a tame primitive base of ramification index `e₀ > 0`, totally ramified tower step of degree
`d > 0` (`e = e₀ * d`), and any integral-prefactor exponential `W * exp(Ξ)` with `Ξ` of order
`≥ k` (`k > 0`) whose coefficients satisfy `IsTameBaseContractionCoeff p e₀ d` (directly or via
compensated two-exponent Eisenstein trace-dual contractions `norm_eisensteinContraction_twoPow_le`),
`W * exp(Ξ)` becomes integral after uniform extra radius `Δ = 1 / (k * e)`.
- `k = 2` gives the general tame-base bound `Δ = 1 / (2 e)` (`tame-base-tower.md` §5);
- `e₀ = 1, k = p + 1` gives the sharper unramified-base bound `Δ = 1 / ((p + 1) e)`
  (`ramified-jet-comparison.md` §4 eqs. (9)–(11)). -/
theorem tameBase_tower_contraction_and_rescale {p e₀ d k : ℕ} [Fact p.Prime]
    (he₀ : 0 < e₀) (hd : 0 < d) (hk : 0 < k)
    {R : Type*} [Fintype R] {W Ξ : MvPowerSeries R ℂ_[p]}
    (hW : IntegralCoeffs W)
    (hΞ_deg : ∀ α, coeff α Ξ ≠ 0 → k ≤ α.degree)
    (hΞ : ∀ α, IsTameBaseContractionCoeff p e₀ d (coeff α Ξ))
    {a : R → ℂ_[p]} (ha : ∀ i, ‖a i‖ ≤ (p : ℝ) ^ (-(1 / ((k : ℝ) * ((e₀ * d : ℕ) : ℝ))))) :
    IntegralCoeffs (rescale a (W * New.expSubst Ξ)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
  have he_pos : 0 < e₀ * d := Nat.mul_pos he₀ hd
  have he₀_pos : (0 : ℝ) < e₀ := by exact_mod_cast he₀
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  set r : ℝ := (p : ℝ) ^ (-(1 / ((e₀ * d : ℕ) : ℝ)))
  have hr0 : 0 < r := Real.rpow_pos_of_pos hp_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp_gt1
    (neg_lt_zero.2 (div_pos one_pos (by exact_mod_cast he_pos)))
  have hr_pow : r ^ (d - 1) = (p : ℝ) ^ (-(1 / (e₀ : ℝ) - 1 / ((e₀ * d : ℕ) : ℝ))) := by
    rw [← Real.rpow_mul_natCast hp_pos.le]
    congr 1
    rw [Nat.cast_sub hd, Nat.cast_one, Nat.cast_mul]
    field_simp [he₀_pos.ne', hd_pos.ne']
  have hΞ_norm (α : R →₀ ℕ) :
      ‖coeff α Ξ‖ ≤ (p : ℝ) ^ (1 / ((e₀ * d : ℕ) : ℝ) - 1 / ((p : ℝ) - 1)) := by
    rcases hΞ α with hle | ⟨f_x, f_y, x, y, κ, P, Q, hfx_monic, hfx_deg, hfy_monic, hfy_deg,
      hfx_coeff, hfy_coeff, hx, hy, hκ, hPQ, hbound⟩
    · exact hle
    · have hC := norm_eisensteinContraction_twoPow_le hfx_monic hfx_deg hfy_monic hfy_deg
        hr0 hr1 hfx_coeff hfy_coeff hx hy P Q
      have hr_mono : r ^ ((d - 1) * min P Q) ≤ r ^ (d - 1) :=
        pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_mul_of_pos_right (d - 1) hPQ)
      have hmul_bound {z : ℂ_[p]} (hz : ‖z‖ ≤ r ^ ((d - 1) * min P Q)) :
          ‖κ * z‖ ≤ (p : ℝ) ^ (1 / ((e₀ * d : ℕ) : ℝ) - 1 / ((p : ℝ) - 1)) := by
        rw [norm_mul]
        calc
          ‖κ‖ * ‖z‖ ≤ (p : ℝ) ^ (1 / (e₀ : ℝ) - 1 / ((p : ℝ) - 1)) * r ^ (d - 1) :=
            mul_le_mul hκ (hz.trans hr_mono) (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _)
          _ = (p : ℝ) ^ (1 / (e₀ : ℝ) - 1 / ((p : ℝ) - 1)) *
                (p : ℝ) ^ (-(1 / (e₀ : ℝ) - 1 / ((e₀ * d : ℕ) : ℝ))) := by rw [hr_pow]
          _ = (p : ℝ) ^ ((1 / (e₀ : ℝ) - 1 / ((p : ℝ) - 1)) +
                (-(1 / (e₀ : ℝ) - 1 / ((e₀ * d : ℕ) : ℝ)))) := (Real.rpow_add hp_pos _ _).symm
          _ = (p : ℝ) ^ (1 / ((e₀ * d : ℕ) : ℝ) - 1 / ((p : ℝ) - 1)) := by congr 1; ring
      rcases hbound with hpos | hneg
      · exact hpos.trans (hmul_bound hC.1)
      · exact hneg.trans (hmul_bound hC.2)
  simpa using integral_rescale_of_regularized_exp (C := 1) (kH := k) (kR := k)
    (Δ := 1 / ((k : ℝ) * ((e₀ * d : ℕ) : ℝ)))
    he_pos hk hk (by positivity) le_rfl le_rfl hW hΞ_deg hΞ_norm
    (E_rem := 0) (fun d hd0 ↦ (hd0 (by simp)).elim)
    (fun d ↦ by simp [Real.rpow_nonneg hp_pos.le]) ha

end RelativeEisenstein

/-! ## Cyclic Cartier radius identities (`wild-regularization-audit.md` §6 & `wild-resolvent-transport.md` §4) -/

section CyclicCartierRadius

/-- Cyclic Cartier radius `ρ_s = (1 / e) * ∑'_{m ≥ 1} d(s + m) * p ^ (-m)`
(`wild-split-theta-theorem.md` §1, `wild-regularization-audit.md` §6). -/
noncomputable def cartierRadius (p e : ℕ) (d : ℕ → ℕ) (s : ℕ) : ℝ :=
  (1 / (e : ℝ)) * ∑' m : ℕ, (d (s + m + 1) : ℝ) * ((p : ℝ)⁻¹) ^ (m + 1)

private lemma summable_cartierRadius_terms {p e : ℕ} (hp : p.Prime)
    {d : ℕ → ℕ} (hd : ∀ t, d t ≤ e) (s : ℕ) :
    Summable fun m : ℕ ↦ (d (s + m + 1) : ℝ) * ((p : ℝ)⁻¹) ^ (m + 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hgeom : Summable fun m : ℕ ↦ (e : ℝ) * ((p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ m) :=
    ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)).mul_left _).mul_left _
  refine hgeom.of_nonneg_of_le (fun m ↦ by positivity) fun m ↦ ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd _) (by positivity)

/-- **Complementary Cartier radii sum to `1 / (p - 1)` (`wild-split-theta-theorem.md` §1):**
whenever `d t + d' t = e` (`e > 0`), `cartierRadius p e d s + cartierRadius p e d' s = 1 / (p - 1)`. -/
theorem cartierRadius_add_dual {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    {d d' : ℕ → ℕ} (hsum : ∀ t, d t + d' t = e) (s : ℕ) :
    cartierRadius p e d s + cartierRadius p e d' s = 1 / ((p : ℝ) - 1) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have he_pos : (0 : ℝ) < e := by exact_mod_cast he
  have hd_le (t : ℕ) : d t ≤ e := by have := hsum t; omega
  have hd'_le (t : ℕ) : d' t ≤ e := by have := hsum t; omega
  rw [cartierRadius, cartierRadius, ← mul_add,
    ← (summable_cartierRadius_terms hp hd_le s).tsum_add (summable_cartierRadius_terms hp hd'_le s)]
  have hterm (m : ℕ) :
      (d (s + m + 1) : ℝ) * ((p : ℝ)⁻¹) ^ (m + 1) + (d' (s + m + 1) : ℝ) * ((p : ℝ)⁻¹) ^ (m + 1) =
        (e : ℝ) * ((p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ m) := by
    rw [← add_mul, pow_succ']
    have hcast : (d (s + m + 1) : ℝ) + (d' (s + m + 1) : ℝ) = (e : ℝ) := by
      exact_mod_cast hsum (s + m + 1)
    rw [hcast]
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)]
  have hp_sub_ne : (p : ℝ) - 1 ≠ 0 := (sub_pos.2 hp1).ne'
  field_simp [he_pos.ne', hp_pos.ne', hp_sub_ne]

/-- **Exact full-extension Cartier shift identity (`wild-regularization-audit.md` §6 eq. (14),
`wild-resolvent-transport.md` §4 eq. (6)):**
for every `k : ℕ`, `0 ≤ r < d s`, and bounded `d t ≤ e` (`e > 0`):
1. `p^k * ρ_s - (1/e) ∑_{a < k} d(s+a) = ρ_{s+k} + (d(s+k) - d(s))/e + (1/e) ∑_{0 < a < k} d(s+a) * (p^(k-a) - 1)`;
2. Adding `(p^k * (d s - 1 - r) + r) / e` yields
   `ρ_{s+k} + (d(s+k) - 1)/e + I_k` with `I_k ≥ 0`, giving the exact input hypothesis `hv` of
   `norm_topPairing_cartier_le`. -/
theorem cartierRadius_shift_identity {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    {d : ℕ → ℕ} (hd : ∀ t, d t ≤ e) (s k : ℕ) :
    (p : ℝ) ^ k * cartierRadius p e d s -
        (1 / (e : ℝ)) * ∑ a ∈ Finset.range k, (d (s + a) : ℝ) =
      cartierRadius p e d (s + k) + ((d (s + k) : ℝ) - (d s : ℝ)) / (e : ℝ) +
        (1 / (e : ℝ)) * ∑ a ∈ Finset.Ico 1 k, (d (s + a) : ℝ) * ((p : ℝ) ^ (k - a) - 1) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have he_pos : (0 : ℝ) < e := by exact_mod_cast he
  have h_split :
      (p : ℝ) ^ k * cartierRadius p e d s =
        cartierRadius p e d (s + k) +
          (1 / (e : ℝ)) * ∑ a ∈ Finset.Icc 1 k, (d (s + a) : ℝ) * (p : ℝ) ^ (k - a) := by
    rw [cartierRadius, cartierRadius, mul_left_comm, ← tsum_mul_left]
    have hsum_s := (summable_cartierRadius_terms hp hd s).mul_left ((p : ℝ) ^ k)
    rw [← hsum_s.sum_add_tsum_nat_add k]
    rw [mul_add, add_comm]
    congr 1
    · congr 1
      refine tsum_congr fun m ↦ ?_
      have h1 : s + (m + k) + 1 = s + k + m + 1 := by omega
      rw [h1, inv_pow, inv_pow, show m + k + 1 = k + (m + 1) by omega, pow_add]
      field_simp [hp_pos.ne']
    · congr 1
      have hbij : ∑ i ∈ Finset.range k,
            (p : ℝ) ^ k * ((d (s + i + 1) : ℝ) * ((p : ℝ)⁻¹) ^ (i + 1)) =
          ∑ a ∈ Finset.Icc 1 k, (d (s + a) : ℝ) * (p : ℝ) ^ (k - a) := by
        refine Finset.sum_bij (fun i _ ↦ i + 1)
          (fun i hi ↦ Finset.mem_Icc.2 ⟨Nat.succ_pos i, Finset.mem_range.1 hi⟩)
          (fun _ _ _ _ h ↦ Nat.succ.inj h)
          (fun a ha ↦ ⟨a - 1, Finset.mem_range.2 (by have := Finset.mem_Icc.1 ha; omega),
            by have := Finset.mem_Icc.1 ha; omega⟩)
          fun i hi ↦ ?_
        have hik : i + 1 ≤ k := Finset.mem_range.1 hi
        have hpow : (p : ℝ) ^ k * ((p : ℝ)⁻¹) ^ (i + 1) = (p : ℝ) ^ (k - (i + 1)) := by
          rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hp_pos.ne'), ← pow_add,
            Nat.sub_add_cancel hik]
        rw [← add_assoc s i 1, ← mul_assoc, mul_comm ((p : ℝ) ^ k), mul_assoc, hpow]
      exact hbij
  rw [h_split]
  cases k with
  | zero =>
    simp
  | succ k' =>
    have hIcc : Finset.Icc 1 (k' + 1) = insert (k' + 1) (Finset.Ico 1 (k' + 1)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnot1 : k' + 1 ∉ Finset.Ico 1 (k' + 1) := by simp
    have hrange : Finset.range (k' + 1) = insert 0 (Finset.Ico 1 (k' + 1)) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnot0 : 0 ∉ Finset.Ico 1 (k' + 1) := by simp
    rw [hIcc, Finset.sum_insert hnot1, hrange, Finset.sum_insert hnot0, Nat.sub_self, pow_zero,
      mul_one, add_zero]
    have hsub_sum :
        ∑ a ∈ Finset.Ico 1 (k' + 1), (d (s + a) : ℝ) * (p : ℝ) ^ (k' + 1 - a) -
          ∑ a ∈ Finset.Ico 1 (k' + 1), (d (s + a) : ℝ) =
        ∑ a ∈ Finset.Ico 1 (k' + 1), (d (s + a) : ℝ) * ((p : ℝ) ^ (k' + 1 - a) - 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    linear_combination (1 / (e : ℝ)) * hsub_sum

/-- **End-to-end cyclic Cartier-to-pairing estimate (`wild-resolvent-transport.md` §4 eqs. (6)–(8),
`wild-regularization-audit.md` §6 eqs. (14)–(16)):**
composes `cartierRadius_add_dual`, `cartierRadius_shift_identity`, and `norm_topPairing_cartier_le`
to prove `‖topPairing Q u q_s_quot w‖ ≤ p ^ (1 / e - 1 / (p - 1))` directly from the cyclic
multiplicity functions `d, d'` (`d t + d' t = e`), matching terminal row `t = s + k = u + l`,
and the full-extension Cartier bounds of eq. (14). -/
theorem norm_topPairing_cartier_of_multiplicity {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ι₁ ι₂ : Type*} {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    {d d' : ℕ → ℕ} (hsum : ∀ t, d t + d' t = e)
    {s k u_row l r_idx r'_idx : ℕ}
    (hr_idx : r_idx < d s) (hr'_idx : r'_idx < d' u_row)
    (hmatch : s + k = u_row + l)
    (sP : Finset ι₁) (sQ : Finset ι₂) (hsQ : sQ.Nonempty)
    (hsP_card : sP.card = d (s + k)) (hsQ_card : sQ.card = d' (u_row + l))
    (α : ι₁ → K) (β : ι₂ → K)
    (hα : ∀ i ∈ sP, ‖α i‖ ≤ (p : ℝ) ^ (-(1 / (e : ℝ))))
    (hβ : ∀ j ∈ sQ, ‖β j‖ ≤ (p : ℝ) ^ (-(1 / (e : ℝ))))
    {u_unit v w : Polynomial K} (hu : WeightedBound ((p : ℝ) ^ (-(1 / (e : ℝ)))) 1 u_unit)
    (A_split : Fin (∏ i ∈ sP, (Polynomial.X - Polynomial.C (α i))).natDegree → Polynomial K)
    (hA_split : ∀ i, WeightedBound ((p : ℝ) ^ (-(1 / (e : ℝ)))) 1 (A_split i))
    (hv : WeightedBound ((p : ℝ) ^ (-(1 / (e : ℝ))))
      ((p : ℝ) ^ (-((p : ℝ) ^ k * cartierRadius p e d s +
        ((p : ℝ) ^ k * ((d s : ℝ) - 1 - (r_idx : ℝ)) + (r_idx : ℝ)) / (e : ℝ) -
        (1 / (e : ℝ)) * ∑ a ∈ Finset.range k, (d (s + a) : ℝ)))) v)
    (hw : WeightedBound ((p : ℝ) ^ (-(1 / (e : ℝ))))
      ((p : ℝ) ^ (-((p : ℝ) ^ l * cartierRadius p e d' u_row +
        ((p : ℝ) ^ l * ((d' u_row : ℝ) - 1 - (r'_idx : ℝ)) + (r'_idx : ℝ)) / (e : ℝ) -
        (1 / (e : ℝ)) * ∑ b ∈ Finset.range l, (d' (u_row + b) : ℝ)))) w) :
    let P := ∏ i ∈ sP, (Polynomial.X - Polynomial.C (α i))
    let Q := ∏ j ∈ sQ, (Polynomial.X - Polynomial.C (β j))
    ‖topPairing Q u_unit ((v /ₘ P) - ∑ i : Fin P.natDegree, (v %ₘ P).coeff i • A_split i) w‖ ≤
      (p : ℝ) ^ (1 / (e : ℝ) - 1 / ((p : ℝ) - 1)) := by
  have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have he_pos : (0 : ℝ) < e := by exact_mod_cast he
  have hd_le (t : ℕ) : d t ≤ e := by have := hsum t; omega
  have hd'_le (t : ℕ) : d' t ≤ e := by have := hsum t; omega
  let I_k : ℝ :=
    (((p : ℝ) ^ k - 1) * ((d s : ℝ) - 1 - (r_idx : ℝ)) +
      ∑ a ∈ Finset.Ico 1 k, (d (s + a) : ℝ) * ((p : ℝ) ^ (k - a) - 1)) / (e : ℝ)
  let I'_l : ℝ :=
    (((p : ℝ) ^ l - 1) * ((d' u_row : ℝ) - 1 - (r'_idx : ℝ)) +
      ∑ b ∈ Finset.Ico 1 l, (d' (u_row + b) : ℝ) * ((p : ℝ) ^ (l - b) - 1)) / (e : ℝ)
  have hIk : 0 ≤ I_k := by
    refine div_nonneg (add_nonneg ?_ ?_) he_pos.le
    · refine mul_nonneg (sub_nonneg.2 (one_le_pow₀ hp_ge1)) ?_
      have : (r_idx : ℝ) + 1 ≤ (d s : ℝ) := by exact_mod_cast hr_idx
      linarith
    · exact Finset.sum_nonneg fun a _ ↦
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (one_le_pow₀ hp_ge1))
  have hIl : 0 ≤ I'_l := by
    refine div_nonneg (add_nonneg ?_ ?_) he_pos.le
    · refine mul_nonneg (sub_nonneg.2 (one_le_pow₀ hp_ge1)) ?_
      have : (r'_idx : ℝ) + 1 ≤ (d' u_row : ℝ) := by exact_mod_cast hr'_idx
      linarith
    · exact Finset.sum_nonneg fun b _ ↦
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (one_le_pow₀ hp_ge1))
  have hv_eq :
      (p : ℝ) ^ k * cartierRadius p e d s +
          ((p : ℝ) ^ k * ((d s : ℝ) - 1 - (r_idx : ℝ)) + (r_idx : ℝ)) / (e : ℝ) -
          (1 / (e : ℝ)) * ∑ a ∈ Finset.range k, (d (s + a) : ℝ) =
        cartierRadius p e d (s + k) + ((sP.card : ℝ) - 1) / (e : ℝ) + I_k := by
    have hsh := cartierRadius_shift_identity hp he hd_le s k
    rw [hsP_card]
    dsimp only [I_k]
    have hring :
        ((d (s + k) : ℝ) - (d s : ℝ)) / (e : ℝ) +
            ((p : ℝ) ^ k * ((d s : ℝ) - 1 - (r_idx : ℝ)) + (r_idx : ℝ)) / (e : ℝ) =
          ((d (s + k) : ℝ) - 1) / (e : ℝ) +
            (((p : ℝ) ^ k - 1) * ((d s : ℝ) - 1 - (r_idx : ℝ))) / (e : ℝ) := by
      field_simp [he_pos.ne']
      ring
    have hdiv_sum :
        (1 / (e : ℝ)) * ∑ a ∈ Finset.Ico 1 k, (d (s + a) : ℝ) * ((p : ℝ) ^ (k - a) - 1) =
          (∑ a ∈ Finset.Ico 1 k, (d (s + a) : ℝ) * ((p : ℝ) ^ (k - a) - 1)) / (e : ℝ) := by
      rw [one_div_mul_eq_div]
    conv_rhs => rw [add_div, ← hdiv_sum]
    have h1 :
        (p : ℝ) ^ k * cartierRadius p e d s +
            ((p : ℝ) ^ k * ((d s : ℝ) - 1 - (r_idx : ℝ)) + (r_idx : ℝ)) / (e : ℝ) -
            (1 / (e : ℝ)) * ∑ a ∈ Finset.range k, (d (s + a) : ℝ) =
          ((p : ℝ) ^ k * cartierRadius p e d s -
            (1 / (e : ℝ)) * ∑ a ∈ Finset.range k, (d (s + a) : ℝ)) +
            ((p : ℝ) ^ k * ((d s : ℝ) - 1 - (r_idx : ℝ)) + (r_idx : ℝ)) / (e : ℝ) := by ring
    rw [h1, hsh]
    linarith [hring]
  have hw_eq :
      (p : ℝ) ^ l * cartierRadius p e d' u_row +
          ((p : ℝ) ^ l * ((d' u_row : ℝ) - 1 - (r'_idx : ℝ)) + (r'_idx : ℝ)) / (e : ℝ) -
          (1 / (e : ℝ)) * ∑ b ∈ Finset.range l, (d' (u_row + b) : ℝ) =
        cartierRadius p e d' (s + k) + ((sQ.card : ℝ) - 1) / (e : ℝ) + I'_l := by
    have hsh := cartierRadius_shift_identity hp he hd'_le u_row l
    rw [hsQ_card, hmatch]
    dsimp only [I'_l]
    have hring :
        ((d' (u_row + l) : ℝ) - (d' u_row : ℝ)) / (e : ℝ) +
            ((p : ℝ) ^ l * ((d' u_row : ℝ) - 1 - (r'_idx : ℝ)) + (r'_idx : ℝ)) / (e : ℝ) =
          ((d' (u_row + l) : ℝ) - 1) / (e : ℝ) +
            (((p : ℝ) ^ l - 1) * ((d' u_row : ℝ) - 1 - (r'_idx : ℝ))) / (e : ℝ) := by
      field_simp [he_pos.ne']
      ring
    have hdiv_sum :
        (1 / (e : ℝ)) * ∑ b ∈ Finset.Ico 1 l, (d' (u_row + b) : ℝ) * ((p : ℝ) ^ (l - b) - 1) =
          (∑ b ∈ Finset.Ico 1 l, (d' (u_row + b) : ℝ) * ((p : ℝ) ^ (l - b) - 1)) / (e : ℝ) := by
      rw [one_div_mul_eq_div]
    conv_rhs => rw [add_div, ← hdiv_sum]
    have h1 :
        (p : ℝ) ^ l * cartierRadius p e d' u_row +
            ((p : ℝ) ^ l * ((d' u_row : ℝ) - 1 - (r'_idx : ℝ)) + (r'_idx : ℝ)) / (e : ℝ) -
            (1 / (e : ℝ)) * ∑ b ∈ Finset.range l, (d' (u_row + b) : ℝ) =
          ((p : ℝ) ^ l * cartierRadius p e d' u_row -
            (1 / (e : ℝ)) * ∑ b ∈ Finset.range l, (d' (u_row + b) : ℝ)) +
            ((p : ℝ) ^ l * ((d' u_row : ℝ) - 1 - (r'_idx : ℝ)) + (r'_idx : ℝ)) / (e : ℝ) := by ring
    rw [h1, hsh]
    linarith [hring]
  have hdeg : sP.card + sQ.card = e := by
    rw [hsP_card, hsQ_card, ← hmatch]
    exact hsum (s + k)
  exact (norm_topPairing_cartier_le hp he sP sQ hsQ hdeg α β hα hβ
    (cartierRadius_add_dual hp he hsum (s + k)) hIk hIl hu A_split hA_split
    (hv_eq ▸ hv) (hw_eq ▸ hw)).2

/-- **Native shrinking marked Hessian bound (`ramified-base-algebra.md` §§1–3, eqs. (2)–(7)):**
if the native adjoint Hessian numerator `(σ π_L - τ π_L) * H_val` is integral
(`‖(σ π_L - τ π_L) * H_val‖ ≤ 1`), then cyclotomic upper-numbering quotient compatibility
(`res : G →* (ZMod (p^s))ˣ`, `|ker res| ≤ D`) together with `Algebra.adjoin O_K {π_L}` non-Galois
descent bounds `‖H_val‖ ≤ p ^ ((1 + D (p^B - 1)) / e)`. -/
theorem norm_hessian_le_of_adjoint_tower {K : Type*} [NormedField K] [IsUltrametricDist K]
    {G : Type*} [Group G] [Finite G] {p D B s e : ℕ}
    (hp : p.Prime) (hBs : B ≤ s) (he_pos : 0 < e)
    (res : G →* (ZMod (p ^ s))ˣ) (hker : Nat.card res.ker ≤ D)
    (G_upper : ℕ → Subgroup G)
    (hcompat : ∀ k (hk : k < B),
      (G_upper (k + 1)).map res =
        (ZMod.unitsMap (pow_dvd_pow p (Nat.succ_le_of_lt (lt_of_lt_of_le hk hBs)))).ker)
    {A : Type*} [CommRing A] [Algebra (integers K) A]
    (σ τ : A →ₐ[integers K] K) (π_L π_M : A)
    (hσL : ‖σ π_L‖ ≤ 1) (hτL : ‖τ π_L‖ ≤ 1) (hτM : ‖τ π_M‖ ≤ 1)
    (P_A : Polynomial A)
    (hcoeff : ∀ i, P_A.coeff i ∈ Algebra.adjoin (integers K) ({π_L} : Set A))
    (hroot : P_A.eval π_M = 0)
    (roots : Finset K) (hroots : roots.Nonempty)
    (hsplit : P_A.map σ.toRingHom = ∏ r ∈ roots, (Polynomial.X - Polynomial.C r))
    (hsep : ∀ r ∈ roots,
      (p : ℝ) ^ (-(((1 + ∑ k ∈ range B, (G_upper (k + 1)).index : ℕ) : ℝ) /
        ((roots.card : ℝ) * (e : ℝ)))) ≤ ‖τ π_M - r‖)
    {H_val : K} (hnum : ‖(σ π_L - τ π_L) * H_val‖ ≤ 1) :
    ‖H_val‖ ≤ (p : ℝ) ^ ((herbrandCyclotomicConst p D B : ℝ) / (e : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpsi : ((1 + ∑ k ∈ range B, (G_upper (k + 1)).index : ℕ) : ℝ) ≤
      (herbrandCyclotomicConst p D B : ℝ) := by
    exact_mod_cast herbrandPsi_le_herbrandCyclotomicConst_of_quotient hp hBs res hker G_upper hcompat
  have hsep' : ∀ r ∈ roots,
      (p : ℝ) ^ (-((herbrandCyclotomicConst p D B : ℝ) / ((roots.card : ℝ) * (e : ℝ)))) ≤
        ‖τ π_M - r‖ := fun r hr ↦ by
    refine le_trans ?_ (hsep r hr)
    refine Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hpsi (by positivity)
  have hdiff : (p : ℝ) ^ (-((herbrandCyclotomicConst p D B : ℝ) / (e : ℝ))) ≤ ‖σ π_L - τ π_L‖ :=
    norm_sub_uniformizer_descent_of_adjoin hp.one_lt he_pos σ τ π_L π_M hσL hτL hτM P_A hcoeff
      hroot roots hroots hsplit hsep'
  have hdiff_pos : 0 < ‖σ π_L - τ π_L‖ := lt_of_lt_of_le (Real.rpow_pos_of_pos hp_pos _) hdiff
  rw [norm_mul] at hnum
  calc
    ‖H_val‖ ≤ 1 / ‖σ π_L - τ π_L‖ := by
      rw [le_div_iff₀ hdiff_pos, mul_comm]
      exact hnum
    _ ≤ 1 / (p : ℝ) ^ (-((herbrandCyclotomicConst p D B : ℝ) / (e : ℝ))) :=
      div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hp_pos _) hdiff
    _ = (p : ℝ) ^ ((herbrandCyclotomicConst p D B : ℝ) / (e : ℝ)) := by
      rw [one_div, Real.rpow_neg hp_pos.le, inv_inv]

/-- **Degree-`≥ 2` regularized Hessian coefficient bound (`wild-split-theta-theorem.md` §§1–4,
`wild-resolvent-transport.md` §§3, 5, `ramified-base-algebra.md` §§1–3):**
a coefficient `z : ℂ_[p]` satisfies one of four discharge routes:
1. direct exponential threshold `‖z‖ ≤ p ^ (-1 / (p - 1))`;
2. difference of two integral rowwise splittings (`norm_topPairing_splitting_diff_le`);
3. shorter-trace exponential threshold (`wild_shorter_trace_exp_threshold`); or
4. native adjoint Hessian tower descent (`norm_hessian_le_of_adjoint_tower`). -/
def IsWildHessianCoeff {G : Type*} [Group G] [Finite G] (p B e : ℕ) [Fact p.Prime]
    (G_upper : ℕ → Subgroup G) (A : Type*) [CommRing A] [Algebra (integers ℂ_[p]) A]
    (z : ℂ_[p]) : Prop :=
  ‖z‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) ∨
  (∃ (ι₁ ι₂ : Type) (sP : Finset ι₁) (sQ : Finset ι₂) (α : ι₁ → ℂ_[p]) (β : ι₂ → ℂ_[p])
    (ρ_t ρ'_t I_k I'_l : ℝ) (u_unit v w : Polynomial ℂ_[p])
    (A₁ A₂ : Fin (∏ i ∈ sP, (Polynomial.X - Polynomial.C (α i))).natDegree → Polynomial ℂ_[p]),
    sP.Nonempty ∧ sQ.Nonempty ∧
    (∀ i ∈ sP, ‖α i‖ ≤ (p : ℝ) ^ (-(1 / (e : ℝ)))) ∧
    (∀ j ∈ sQ, ‖β j‖ ≤ (p : ℝ) ^ (-(1 / (e : ℝ)))) ∧
    ρ_t + ρ'_t = 1 / ((p : ℝ) - 1) ∧ 0 ≤ I_k ∧ 0 ≤ I'_l ∧
    WeightedBound ((p : ℝ) ^ (-(1 / (e : ℝ)))) 1 u_unit ∧
    (∀ i, WeightedBound ((p : ℝ) ^ (-(1 / (e : ℝ)))) 1 (A₁ i)) ∧
    (∀ i, WeightedBound ((p : ℝ) ^ (-(1 / (e : ℝ)))) 1 (A₂ i)) ∧
    WeightedBound ((p : ℝ) ^ (-(1 / (e : ℝ))))
      ((p : ℝ) ^ (-(ρ_t + ((sP.card : ℝ) - 1) / (e : ℝ) + I_k))) v ∧
    WeightedBound ((p : ℝ) ^ (-(1 / (e : ℝ))))
      ((p : ℝ) ^ (-(ρ'_t + ((sQ.card : ℝ) - 1) / (e : ℝ) + I'_l))) w ∧
    ‖z‖ ≤ ‖topPairing (∏ j ∈ sQ, (Polynomial.X - Polynomial.C (β j))) u_unit
      (∑ i : Fin (∏ i ∈ sP, (Polynomial.X - Polynomial.C (α i))).natDegree,
        (v %ₘ ∏ i ∈ sP, (Polynomial.X - Polynomial.C (α i))).coeff i • (A₂ i - A₁ i)) w‖) ∨
  (∃ (k l : ℕ) (ρ_s ρ'_u : ℝ),
    l ≤ k ∧ 0 ≤ ρ_s ∧ ρ_s + ρ'_u = 1 / ((p : ℝ) - 1) ∧
    ‖z‖ ≤ (p : ℝ) ^ ((l : ℝ) - ((p : ℝ) ^ k * ρ_s + (p : ℝ) ^ l * ρ'_u))) ∨
  (∃ (H_val : ℂ_[p]) (σ τ : A →ₐ[integers ℂ_[p]] ℂ_[p]) (π_L π_M : A),
    ‖z‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) * ‖H_val‖ ∧
    ‖σ π_L‖ ≤ 1 ∧ ‖τ π_L‖ ≤ 1 ∧ ‖τ π_M‖ ≤ 1 ∧
    ‖(σ π_L - τ π_L) * H_val‖ ≤ 1 ∧
    ∃ (P_A : Polynomial A) (roots : Finset ℂ_[p]),
      (∀ i, P_A.coeff i ∈ Algebra.adjoin (integers ℂ_[p]) ({π_L} : Set A)) ∧
      P_A.eval π_M = 0 ∧ roots.Nonempty ∧
      P_A.map σ.toRingHom = ∏ r ∈ roots, (Polynomial.X - Polynomial.C r) ∧
      ∀ r ∈ roots,
        (p : ℝ) ^ (-(((1 + ∑ k ∈ range B, (G_upper (k + 1)).index : ℕ) : ℝ) /
          ((roots.card : ℝ) * (e : ℝ)))) ≤ ‖τ π_M - r‖)

/-- **Degree-`≥ 3` cyclic Cartier remainder coefficient bound (`wild-resolvent-transport.md` §4
eqs. (6)–(8), `wild-regularization-audit.md` §6 eqs. (14)–(16)):**
a coefficient `z : ℂ_[p]` either directly satisfies `‖z‖ ≤ p ^ (1 / e - 1 / (p - 1))`, or is
bounded in norm by a matched cyclic Cartier top-pairing discharged by
`norm_topPairing_cartier_of_multiplicity`. -/
def IsCartierRemainderCoeff (p e : ℕ) [Fact p.Prime] (z : ℂ_[p]) : Prop :=
  ‖z‖ ≤ (p : ℝ) ^ (1 / (e : ℝ) - 1 / ((p : ℝ) - 1)) ∨
    ∃ (ι₁ ι₂ : Type) (dd dd' : ℕ → ℕ) (s_r k_r u_r l_r r_idx r'_idx : ℕ)
      (sP : Finset ι₁) (sQ : Finset ι₂) (α : ι₁ → ℂ_[p]) (β : ι₂ → ℂ_[p])
      (u_unit v w : Polynomial ℂ_[p])
      (A_split : Fin (∏ i ∈ sP, (Polynomial.X - Polynomial.C (α i))).natDegree → Polynomial ℂ_[p]),
      (∀ t, dd t + dd' t = e) ∧ r_idx < dd s_r ∧ r'_idx < dd' u_r ∧ s_r + k_r = u_r + l_r ∧
      sQ.Nonempty ∧ sP.card = dd (s_r + k_r) ∧ sQ.card = dd' (u_r + l_r) ∧
      (∀ i ∈ sP, ‖α i‖ ≤ (p : ℝ) ^ (-(1 / (e : ℝ)))) ∧
      (∀ j ∈ sQ, ‖β j‖ ≤ (p : ℝ) ^ (-(1 / (e : ℝ)))) ∧
      WeightedBound ((p : ℝ) ^ (-(1 / (e : ℝ)))) 1 u_unit ∧
      (∀ i, WeightedBound ((p : ℝ) ^ (-(1 / (e : ℝ)))) 1 (A_split i)) ∧
      WeightedBound ((p : ℝ) ^ (-(1 / (e : ℝ))))
        ((p : ℝ) ^ (-((p : ℝ) ^ k_r * cartierRadius p e dd s_r +
          ((p : ℝ) ^ k_r * ((dd s_r : ℝ) - 1 - (r_idx : ℝ)) + (r_idx : ℝ)) / (e : ℝ) -
          (1 / (e : ℝ)) * ∑ a ∈ Finset.range k_r, (dd (s_r + a) : ℝ)))) v ∧
      WeightedBound ((p : ℝ) ^ (-(1 / (e : ℝ))))
        ((p : ℝ) ^ (-((p : ℝ) ^ l_r * cartierRadius p e dd' u_r +
          ((p : ℝ) ^ l_r * ((dd' u_r : ℝ) - 1 - (r'_idx : ℝ)) + (r'_idx : ℝ)) / (e : ℝ) -
          (1 / (e : ℝ)) * ∑ b ∈ Finset.range l_r, (dd' (u_r + b) : ℝ)))) w ∧
      ‖z‖ ≤ ‖topPairing (∏ j ∈ sQ, (Polynomial.X - Polynomial.C (β j))) u_unit
        ((v /ₘ ∏ i ∈ sP, (Polynomial.X - Polynomial.C (α i))) -
          ∑ i : Fin (∏ i ∈ sP, (Polynomial.X - Polynomial.C (α i))).natDegree,
            (v %ₘ ∏ i ∈ sP, (Polynomial.X - Polynomial.C (α i))).coeff i • A_split i) w‖

/-- **Complete assembled wild regularization theorem (`wild-split-theta-theorem.md` §§1–4 eq. (1),
`ramified-base-algebra.md` §§1–3 eqs. (2)–(7), `wild-resolvent-transport.md` §§1–6):**
combines the cyclotomic Herbrand constant `C = 1 + D (p^B - 1)`, `Algebra.adjoin O_K {π_L}`
non-Galois descent (`norm_hessian_le_of_adjoint_tower`), splitting-difference and shorter-trace
threshold bounds (`norm_topPairing_splitting_diff_le`, `wild_shorter_trace_exp_threshold`), the
order-`≥ 3` cyclic Cartier pairing bound (`norm_topPairing_cartier_of_multiplicity`), and integral
inverse-chart transport (`integral_rescale_subst_of_regularized_exp`) to prove
`IntegralCoeffs (rescale a ((U * exp(H + E_rem)).subst X))` at uniform extra radius
`Δ = (1 + D (p^B - 1)) / (2 e)` (covering `p = 2` and arbitrary wild primitive ramification). -/
theorem integral_rescale_of_wild_regularization_tower {p D B s e : ℕ} [Fact p.Prime]
    {R : Type*} [Fintype R] {G : Type*} [Group G] [Finite G]
    (hBs : B ≤ s) (he_pos : 0 < e)
    (res : G →* (ZMod (p ^ s))ˣ) (hker : Nat.card res.ker ≤ D)
    (G_upper : ℕ → Subgroup G)
    (hcompat : ∀ k (hk : k < B),
      (G_upper (k + 1)).map res =
        (ZMod.unitsMap (pow_dvd_pow p (Nat.succ_le_of_lt (lt_of_lt_of_le hk hBs)))).ker)
    {A : Type*} [CommRing A] [Algebra (integers ℂ_[p]) A]
    {U H E_rem : MvPowerSeries R ℂ_[p]}
    (hU : IntegralCoeffs U)
    (hH_deg : ∀ d, coeff d H ≠ 0 → 2 ≤ d.degree)
    (hH_adj : ∀ d, IsWildHessianCoeff p B e G_upper A (coeff d H))
    (hR_deg : ∀ d, coeff d E_rem ≠ 0 → 3 ≤ d.degree)
    (hR_cartier : ∀ d, IsCartierRemainderCoeff p e (coeff d E_rem))
    (X : R → MvPowerSeries R ℂ_[p])
    (hX0 : ∀ r, constantCoeff (X r) = 0)
    (hX_int : ∀ r, IntegralCoeffs (X r))
    {a : R → ℂ_[p]}
    (ha : ∀ i, ‖a i‖ ≤ (p : ℝ) ^ (-((herbrandCyclotomicConst p D B : ℝ) / (2 * (e : ℝ))))) :
    IntegralCoeffs (rescale a ((U * New.expSubst (H + E_rem)).subst X)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
  have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_prime.one_le
  have he_r : (0 : ℝ) < e := by exact_mod_cast he_pos
  have hC_ge1 : (1 : ℝ) ≤ (herbrandCyclotomicConst p D B : ℝ) := by
    exact_mod_cast (show 1 ≤ herbrandCyclotomicConst p D B from Nat.le_add_right 1 _)
  have h_thresh_to_H {z : ℂ_[p]} (hz : ‖z‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))) :
      ‖z‖ ≤ (p : ℝ) ^ ((herbrandCyclotomicConst p D B : ℝ) / (e : ℝ) - 1 / ((p : ℝ) - 1)) := by
    refine hz.trans (Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_)
    have : (0 : ℝ) ≤ (herbrandCyclotomicConst p D B : ℝ) / (e : ℝ) := by positivity
    linarith
  have hH_norm (d : R →₀ ℕ) :
      ‖coeff d H‖ ≤ (p : ℝ) ^ ((herbrandCyclotomicConst p D B : ℝ) / (e : ℝ) - 1 / ((p : ℝ) - 1)) := by
    rcases hH_adj d with hle | hdiff | hshort | ⟨H_val, σ, τ, π_L, π_M, hsc, hσL, hτL, hτM, hnum,
      P_A, roots, hcoeff, hroot, hroots, hsplit, hsep⟩
    · exact h_thresh_to_H hle
    · rcases hdiff with ⟨ι₁, ι₂, sP, sQ, α, β, ρ_t, ρ'_t, I_k, I'_l, u_unit, v, w, A₁, A₂,
        hsP, hsQ, hα, hβ, hρ_sum, hIk, hIl, hu, hA₁, hA₂, hv, hw, hbd⟩
      let r : ℝ := (p : ℝ) ^ (-(1 / (e : ℝ)))
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hp_pos _
      have hr_le1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp_ge1 (neg_nonpos.2 (by positivity))
      let P := ∏ i ∈ sP, (Polynomial.X - Polynomial.C (α i))
      let Q := ∏ j ∈ sQ, (Polynomial.X - Polynomial.C (β j))
      have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hP_deg : P.natDegree = sP.card := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp
      have hQ_deg : Q.natDegree = sQ.card := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp
      have hP_wb : WeightedBound r (r ^ P.natDegree) P :=
        hP_deg ▸ weightedBound_prod_X_sub_C sP α hr_pos.le hα
      have hQ_wb : WeightedBound r (r ^ Q.natDegree) Q :=
        hQ_deg ▸ weightedBound_prod_X_sub_C sQ β hr_pos.le hβ
      have hsd := norm_topPairing_splitting_diff_le hr_pos hr_le1
        (Real.rpow_nonneg hp_pos.le _) (Real.rpow_nonneg hp_pos.le _)
        hP_monic hQ_monic hP_wb hQ_wb hu A₁ A₂ hA₁ hA₂ hv hw
      refine h_thresh_to_H (hbd.trans (hsd.trans ?_))
      rw [hP_deg, hQ_deg, ← Real.rpow_add hp_pos, ← Real.rpow_mul_natCast hp_pos.le,
        ← Real.rpow_sub hp_pos]
      refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
      have hP_cast : ((sP.card - 1 : ℕ) : ℝ) = (sP.card : ℝ) - 1 := by
        rw [Nat.cast_sub hsP.card_pos, Nat.cast_one]
      have hQ_cast : ((sQ.card - 1 : ℕ) : ℝ) = (sQ.card : ℝ) - 1 := by
        rw [Nat.cast_sub hsQ.card_pos, Nat.cast_one]
      rw [Nat.cast_add, hP_cast, hQ_cast]
      have h_cancel : (-(1 / (e : ℝ))) * (((sP.card : ℝ) - 1) + ((sQ.card : ℝ) - 1)) =
          -(((sP.card : ℝ) - 1) / (e : ℝ) + ((sQ.card : ℝ) - 1) / (e : ℝ)) := by
        field_simp [he_r.ne']
      rw [h_cancel]
      linarith
    · rcases hshort with ⟨k, l, ρ_s, ρ'_u, hlk, hρ_nn, hρ_sum, hbd⟩
      have hst := wild_shorter_trace_exp_threshold hp_prime hlk hρ_nn hρ_sum
      refine h_thresh_to_H (hbd.trans (Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_))
      linarith
    · have hHval := norm_hessian_le_of_adjoint_tower hp_prime hBs he_pos res hker G_upper hcompat
        σ τ π_L π_M hσL hτL hτM P_A hcoeff hroot roots hroots hsplit hsep hnum
      calc
        ‖coeff d H‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) * ‖H_val‖ := hsc
        _ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) *
              (p : ℝ) ^ ((herbrandCyclotomicConst p D B : ℝ) / (e : ℝ)) :=
            mul_le_mul_of_nonneg_left hHval (Real.rpow_nonneg hp_pos.le _)
        _ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) + (herbrandCyclotomicConst p D B : ℝ) / (e : ℝ)) :=
            (Real.rpow_add hp_pos _ _).symm
        _ = (p : ℝ) ^ ((herbrandCyclotomicConst p D B : ℝ) / (e : ℝ) - 1 / ((p : ℝ) - 1)) := by
            congr 1; ring
  have hR_norm (d : R →₀ ℕ) :
      ‖coeff d E_rem‖ ≤ (p : ℝ) ^ (1 / (e : ℝ) - 1 / ((p : ℝ) - 1)) := by
    rcases hR_cartier d with hle | ⟨ι₁, ι₂, dd, dd', s_r, k_r, u_r, l_r, r_idx, r'_idx,
      sP, sQ, α, β, u_unit, v, w, A_split, hsum, hr_idx, hr'_idx, hmatch, hsQ, hsP_card, hsQ_card,
      hα, hβ, hu, hA_split, hv, hw, hbd⟩
    · exact hle
    · exact hbd.trans (norm_topPairing_cartier_of_multiplicity hp_prime he_pos hsum hr_idx hr'_idx
        hmatch sP sQ hsQ hsP_card hsQ_card α β hα hβ hu A_split hA_split hv hw)
  have hΔR : 1 / (3 * (e : ℝ)) ≤ (herbrandCyclotomicConst p D B : ℝ) / (2 * (e : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact integral_rescale_subst_of_regularized_exp (kH := 2) (kR := 3)
    he_pos (by omega) (by omega) (by positivity) (by simp) (by simpa using hΔR)
    hU hH_deg hH_norm hR_deg hR_norm X hX0 hX_int ha

end CyclicCartierRadius

/-! ## Uncontrolled-multiplicity local trace-dual frame limit (`local-frame-comparison.md` §§1, 4) -/

section LocalFrameLimit

variable {R K : Type*} [NormedField K] [IsUltrametricDist K]

private lemma finsupp_degree_pos_iff (d : R →₀ ℕ) : 0 < d.degree ↔ d ≠ 0 := by
  constructor
  · intro h hd
    subst hd
    simp at h
  · intro hd
    have ⟨r, hr⟩ : ∃ r, d r ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (Finsupp.ext h)
    have hr_mem : r ∈ d.support := Finsupp.mem_support_iff.mpr hr
    have hle : d r ≤ d.degree := by
      rw [Finsupp.degree_apply]
      exact Finset.single_le_sum (f := fun i ↦ d i) (fun _ _ ↦ Nat.zero_le _) hr_mem
    omega

private lemma norm_coeff_mul_le_of_const_one_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {D : ℕ} {F G : MvPowerSeries R K}
    (hF0 : constantCoeff F = 1) (hG0 : constantCoeff G = 1)
    (hF : ∀ d : R →₀ ℕ, 0 < d.degree → d.degree ≤ D → ‖coeff d F‖ ≤ δ)
    (hG : ∀ d : R →₀ ℕ, 0 < d.degree → d.degree ≤ D → ‖coeff d G‖ ≤ δ)
    {d : R →₀ ℕ} (hd0 : 0 < d.degree) (hdD : d.degree ≤ D) :
    ‖coeff d (F * G)‖ ≤ δ := by
  rw [coeff_mul]
  refine norm_sum_le_of_forall_le_of_nonneg hδ0 fun x hx ↦ ?_
  have hadd : x.1 + x.2 = d := mem_antidiagonal.mp hx
  have hdeg : x.1.degree + x.2.degree = d.degree := by
    rw [← hadd, map_add]
  by_cases h1 : x.1 = 0
  · rw [h1, zero_add] at hadd
    rw [h1, hadd, coeff_zero_eq_constantCoeff_apply, hF0, one_mul]
    exact hG d hd0 hdD
  · by_cases h2 : x.2 = 0
    · rw [h2, add_zero] at hadd
      rw [h2, hadd, coeff_zero_eq_constantCoeff_apply, hG0, mul_one]
      exact hF d hd0 hdD
    · have h1_pos : 0 < x.1.degree := (finsupp_degree_pos_iff x.1).mpr h1
      have h2_pos : 0 < x.2.degree := (finsupp_degree_pos_iff x.2).mpr h2
      rw [norm_mul]
      calc
        ‖coeff x.1 F‖ * ‖coeff x.2 G‖ ≤ δ * δ :=
          mul_le_mul (hF x.1 h1_pos (by omega)) (hG x.2 h2_pos (by omega)) (norm_nonneg _) hδ0
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1 hδ0
        _ = δ := mul_one δ

/-- **Uncontrolled-multiplicity ultrametric stability (`local-frame-comparison.md` §4):**
for any `0 ≤ δ ≤ 1`, finite index set `s`, arbitrary multiplicities `m : ι → ℕ`, and normalized
power series `g j` (`constantCoeff (g j) = 1`) whose positive-degree coefficients up to degree `D`
have norm `≤ δ`, the full product `∏ j ∈ s, (g j) ^ (m j)` has constant term `1` and all
positive-degree coefficients up to degree `D` of norm `≤ δ` — with ZERO dependence on `#s` or `m`. -/
theorem norm_coeff_prod_pow_le_of_const_one_le {ι : Type*} [DecidableEq ι]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {D : ℕ}
    (s : Finset ι) (g : ι → MvPowerSeries R K) (m : ι → ℕ)
    (hg0 : ∀ j ∈ s, constantCoeff (g j) = 1)
    (hg : ∀ j ∈ s, ∀ d : R →₀ ℕ, 0 < d.degree → d.degree ≤ D → ‖coeff d (g j)‖ ≤ δ) :
    constantCoeff (∏ j ∈ s, g j ^ m j) = 1 ∧
      ∀ d : R →₀ ℕ, 0 < d.degree → d.degree ≤ D → ‖coeff d (∏ j ∈ s, g j ^ m j)‖ ≤ δ := by
  have hpow (j : ι) (hj : j ∈ s) (k : ℕ) :
      constantCoeff (g j ^ k) = 1 ∧
        ∀ d : R →₀ ℕ, 0 < d.degree → d.degree ≤ D → ‖coeff d (g j ^ k)‖ ≤ δ := by
    induction k with
    | zero =>
      refine ⟨by simp, fun d hd0 _ ↦ ?_⟩
      have hd_ne : d ≠ 0 := (finsupp_degree_pos_iff d).mp hd0
      rw [pow_zero, coeff_one, ite_eq_right hd_ne, norm_zero]
      exact hδ0
    | succ k ih =>
      rw [pow_succ]
      exact ⟨by simp [ih.1, hg0 j hj],
        fun d hd0 hdD ↦ norm_coeff_mul_le_of_const_one_le hδ0 hδ1 ih.1 (hg0 j hj) ih.2 (hg j hj) hd0 hdD⟩
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun d hd0 _ ↦ ?_⟩
    have hd_ne : d ≠ 0 := (finsupp_degree_pos_iff d).mp hd0
    rw [Finset.prod_empty, coeff_one, ite_eq_right hd_ne, norm_zero]
    exact hδ0
  | @insert j s hj ih =>
    have hgj := hpow j (Finset.mem_insert_self j s) (m j)
    have hs := ih (fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hpow i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hj]
    exact ⟨by simp [hgj.1, hs.1],
      fun d hd0 hdD ↦ norm_coeff_mul_le_of_const_one_le hδ0 hδ1 hgj.1 hs.1 hgj.2 hs.2 hd0 hdD⟩

/-- **Local trace-dual frame comparison limit (`local-frame-comparison.md` §§1, 4, eqs. (1)–(3)):**
if primary approximants `P k` converge coefficientwise to `P_lim` (`constantCoeff P_lim = 1`),
and at each `k` the auxiliary factors `g k j` (`j ∈ s k`) with arbitrary multiplicities `m k j`
satisfy `constantCoeff (g k j) = 1` and `‖coeff d (g k j)‖ ≤ δ D k` for `0 < d.degree ≤ D` with
`δ D k → 0` (independent of `#(s k)` and `m k j`), and every full approximant
`P k * ∏ j ∈ s k, (g k j) ^ (m k j)` is integral, then BOTH `P_lim` and its formal inverse
`P_lim.invOfUnit 1` have integral coefficients. -/
theorem integral_limit_of_uncontrolled_multiplicity_factors {ι : Type*} [DecidableEq ι]
    {P : ℕ → MvPowerSeries R K} {P_lim : MvPowerSeries R K}
    (hP_lim0 : constantCoeff P_lim = 1)
    (hP_tendsto : ∀ d : R →₀ ℕ, Filter.Tendsto (fun k ↦ coeff d (P k)) Filter.atTop (nhds (coeff d P_lim)))
    (s : ℕ → Finset ι) (g : ℕ → ι → MvPowerSeries R K) (m : ℕ → ι → ℕ)
    (δ : ℕ → ℕ → ℝ)
    (hδ_nonneg : ∀ D k, 0 ≤ δ D k)
    (hδ_tendsto : ∀ D, Filter.Tendsto (δ D) Filter.atTop (nhds 0))
    (hg0 : ∀ k, ∀ j ∈ s k, constantCoeff (g k j) = 1)
    (hg : ∀ D k, ∀ j ∈ s k, ∀ d : R →₀ ℕ, 0 < d.degree → d.degree ≤ D →
      ‖coeff d (g k j)‖ ≤ δ D k)
    (hfull : ∀ k, IntegralCoeffs (P k * ∏ j ∈ s k, g k j ^ m k j)) :
    IntegralCoeffs P_lim ∧ IntegralCoeffs (P_lim.invOfUnit 1) := by
  let Q (k : ℕ) : MvPowerSeries R K := ∏ j ∈ s k, g k j ^ m k j
  have hQ_tendsto (d : R →₀ ℕ) :
      Filter.Tendsto (fun k ↦ coeff d (Q k)) Filter.atTop (nhds (coeff d (1 : MvPowerSeries R K))) := by
    by_cases hd0 : d = 0
    · subst hd0
      have hconst (k : ℕ) : coeff 0 (Q k) = 1 := by
        rw [coeff_zero_eq_constantCoeff_apply]
        simpa [Q] using map_prod (constantCoeff (σ := R) (R := K)) (fun j ↦ g k j ^ m k j) (s k) |>.trans
          (Finset.prod_eq_one fun j hj ↦ by simp [hg0 k j hj])
      simp [hconst, coeff_zero_eq_constantCoeff_apply]
    · have hd_pos : 0 < d.degree := (finsupp_degree_pos_iff d).mpr hd0
      rw [coeff_one, ite_eq_right hd0]
      have hev : ∀ᶠ k in Filter.atTop, δ d.degree k ≤ 1 :=
        (hδ_tendsto d.degree).eventually (Iic_mem_nhds zero_lt_one)
      have hnorm : Filter.Tendsto (fun k ↦ ‖coeff d (Q k)‖) Filter.atTop (nhds 0) :=
        squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hev.mono fun k hk ↦
            (norm_coeff_prod_pow_le_of_const_one_le (hδ_nonneg d.degree k) hk (s k) (g k) (m k)
              (hg0 k) (hg d.degree k)).2 d hd_pos le_rfl)
          (hδ_tendsto d.degree)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hP_int : IntegralCoeffs P_lim := by
    intro d
    have hprod_tendsto : Filter.Tendsto (fun k ↦ coeff d (P k * Q k)) Filter.atTop
        (nhds (coeff d (P_lim * 1))) := by
      simp_rw [coeff_mul]
      have hfin_sum : ∀ t : Finset ((R →₀ ℕ) × (R →₀ ℕ)),
          Filter.Tendsto (fun k ↦ ∑ x ∈ t, coeff x.1 (P k) * coeff x.2 (Q k)) Filter.atTop
            (nhds (∑ x ∈ t, coeff x.1 P_lim * coeff x.2 (1 : MvPowerSeries R K))) := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert x t hx ih =>
          simp only [Finset.sum_insert hx]
          exact ((hP_tendsto x.1).mul (hQ_tendsto x.2)).add ih
      exact hfin_sum (antidiagonal d)
    rw [mul_one] at hprod_tendsto
    exact le_of_tendsto hprod_tendsto.norm (Filter.Eventually.of_forall fun k ↦ hfull k d)
  refine ⟨hP_int, integralCoeffs_cancel hP_lim0 hP_int ?_⟩
  rw [invOfUnit_mul P_lim 1 hP_lim0]
  intro d
  by_cases hd0 : d = 0
  · subst hd0
    simp
  · rw [coeff_one, ite_eq_right hd0, norm_zero]
    exact zero_le_one

end LocalFrameLimit

/-! ## Inevitability of mixed ramified readings under the full sign kernel
(`ramified-base-selection.md` §§1, 3, eqs. (1)–(2)) -/

section RamifiedSelectionObstruction

/-- A CM type on a signed embedding set `X` with fixed-point-free involution `c : X → X`:
a subset selecting exactly one element from each conjugate pair `{x, c x}`. -/
def IsSignedCMType {X : Type*} (c : X → X) (Φ : Set X) : Prop :=
  ∀ x : X, x ∈ Φ ↔ c x ∉ Φ

/-- **Local feasibility criterion for an `H`-invariant CM type (`ramified-base-selection.md` §1,
eq. (2)):** for any group `Γ` acting on `X` commuting with a fixed-point-free involution `c`,
a subgroup `H ≤ Γ` admits an `H`-invariant CM type iff no `H`-orbit meets its conjugate orbit
(`∀ h ∈ H, ∀ x, h • x ≠ c x`). -/
theorem exists_invariant_cmType_iff {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {c : X → X} (hc_inv : ∀ x, c (c x) = x) (hc_comm : ∀ (g : Γ) (x : X), g • c x = c (g • x))
    (H : Subgroup Γ) :
    (∃ Φ : Set X, IsSignedCMType c Φ ∧ ∀ h ∈ H, ∀ x : X, h • x ∈ Φ ↔ x ∈ Φ) ↔
      ∀ h ∈ H, ∀ x : X, h • x ≠ c x := by
  constructor
  · rintro ⟨Φ, hΦ, hinv⟩ h hh x hcx
    have h1 : c x ∈ Φ ↔ x ∈ Φ := hcx ▸ hinv h hh x
    have h2 : x ∈ Φ ↔ c x ∉ Φ := hΦ x
    by_cases hx : x ∈ Φ
    · exact h2.mp hx (h1.mpr hx)
    · exact hx (h2.mpr fun hc ↦ hx (h1.mp hc))
  · intro hdisj
    let s : Setoid X :=
      { r := fun x y ↦ ∃ h ∈ H, y = h • x ∨ y = c (h • x)
        iseqv :=
          { refl := fun x ↦ ⟨1, H.one_mem, Or.inl (one_smul Γ x).symm⟩
            symm := by
              rintro x y ⟨h, hh, rfl | rfl⟩
              · exact ⟨h⁻¹, H.inv_mem hh, Or.inl (by rw [inv_smul_smul])⟩
              · exact ⟨h⁻¹, H.inv_mem hh, Or.inr (by rw [hc_comm, inv_smul_smul, hc_inv])⟩
            trans := by
              rintro x y z ⟨h₁, hh₁, rfl | rfl⟩ ⟨h₂, hh₂, rfl | rfl⟩
              · exact ⟨h₂ * h₁, H.mul_mem hh₂ hh₁, Or.inl (mul_smul h₂ h₁ x).symm⟩
              · exact ⟨h₂ * h₁, H.mul_mem hh₂ hh₁, Or.inr (by rw [mul_smul])⟩
              · exact ⟨h₂ * h₁, H.mul_mem hh₂ hh₁,
                  Or.inr (by rw [hc_comm, mul_smul])⟩
              · exact ⟨h₂ * h₁, H.mul_mem hh₂ hh₁,
                  Or.inl (by rw [hc_comm, hc_inv, mul_smul])⟩ } }
    let rep (x : X) : X := @Quotient.out X s (Quotient.mk s x)
    have hrep_rel (x : X) : s.r (rep x) x := Quotient.exact (Quotient.out_eq (Quotient.mk s x))
    have hrep_smul (h : Γ) (hh : h ∈ H) (x : X) : rep (h • x) = rep x := by
      have heq : Quotient.mk s (h • x) = Quotient.mk s x :=
        Quotient.sound ⟨h⁻¹, H.inv_mem hh, Or.inl (inv_smul_smul h x).symm⟩
      simp only [rep, heq]
    have hrep_c (x : X) : rep (c x) = rep x := by
      have heq : Quotient.mk s (c x) = Quotient.mk s x :=
        Quotient.sound ⟨1, H.one_mem, Or.inr (by rw [one_smul, hc_inv])⟩
      simp only [rep, heq]
    let Φ : Set X := {x : X | ∃ h ∈ H, x = h • rep x}
    refine ⟨Φ, ?_, ?_⟩
    · intro x
      constructor
      · rintro ⟨h₁, hh₁, hx1⟩ ⟨h₂, hh₂, hcx2⟩
        rw [hrep_c] at hcx2
        have heq : (h₂ * h₁⁻¹) • x = c x := by
          calc
            (h₂ * h₁⁻¹) • x = (h₂ * h₁⁻¹) • (h₁ • rep x) := by rw [← hx1]
            _ = h₂ • rep x := by rw [mul_smul, inv_smul_smul]
            _ = c x := hcx2.symm
        exact hdisj (h₂ * h₁⁻¹) (H.mul_mem hh₂ (H.inv_mem hh₁)) x heq
      · intro hnot
        rcases hrep_rel x with ⟨h, hh, hx | hcx⟩
        · exact ⟨h, hh, hx⟩
        · exfalso
          apply hnot
          refine ⟨h, hh, ?_⟩
          rw [hrep_c, ← hc_inv (h • rep x), ← hcx]
    · intro h hh x
      constructor
      · rintro ⟨h₁, hh₁, hx1⟩
        rw [hrep_smul h hh] at hx1
        refine ⟨h⁻¹ * h₁, H.mul_mem (H.inv_mem hh) hh₁, ?_⟩
        rw [mul_smul, ← hx1, inv_smul_smul]
      · rintro ⟨h₁, hh₁, hx1⟩
        refine ⟨h * h₁, H.mul_mem hh hh₁, ?_⟩
        rw [hrep_smul h hh, mul_smul, ← hx1]

/-- **All-readings purity obstruction under a CM-type-transitive sign group
(`ramified-base-selection.md` §3):**
if `Γ` acts transitively on signed CM types (`∀ Φ Ψ, IsSignedCMType c Φ → IsSignedCMType c Ψ →
∃ γ : Γ, ∀ z, z ∈ Ψ ↔ γ • z ∈ Φ`, e.g. `Γ = C₂^n ⋊ Gal(k̃/ℚ)`), then a subgroup `H ≤ Γ` admits
a CM type invariant under every conjugate `γ * h * γ⁻¹` (`γ ∈ Γ`, `h ∈ H`) iff `H` acts
TRIVIALLY on `X`. In particular, whenever `p` ramifies in `k`, mixed ramified readings are
unavoidable across the conjugate family. -/
theorem exists_allConjugates_invariant_cmType_iff {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {c : X → X} (hc_inv : ∀ x, c (c x) = x) (hc_ne : ∀ x, c x ≠ x)
    (hc_comm : ∀ (g : Γ) (x : X), g • c x = c (g • x))
    (htrans : ∀ Φ Ψ : Set X, IsSignedCMType c Φ → IsSignedCMType c Ψ →
      ∃ γ : Γ, ∀ z : X, z ∈ Ψ ↔ γ • z ∈ Φ)
    (H : Subgroup Γ) :
    (∃ Φ : Set X, IsSignedCMType c Φ ∧
      ∀ (γ h : Γ), h ∈ H → ∀ x : X, (γ * h * γ⁻¹) • x ∈ Φ ↔ x ∈ Φ) ↔
      ∀ h ∈ H, ∀ x : X, h • x = x := by
  constructor
  · rintro ⟨Φ, hΦ, hconj⟩ h hh x
    by_contra hne
    by_cases hcx : h • x = c x
    · have h1 : c x ∈ Φ ↔ x ∈ Φ := by
        simpa [one_mul, inv_one, mul_one, hcx] using hconj 1 h hh x
      have h2 : x ∈ Φ ↔ c x ∉ Φ := hΦ x
      by_cases hx : x ∈ Φ
      · exact h2.mp hx (h1.mpr hx)
      · exact hx (h2.mpr fun hc ↦ hx (h1.mp hc))
    · let Ψ₀ : Set X := if x ∈ Φ then Φ else Φᶜ
      have hΨ₀ : IsSignedCMType c Ψ₀ := by
        by_cases hx : x ∈ Φ
        · simpa [Ψ₀, hx] using hΦ
        · intro z
          simp only [Ψ₀, ite_eq_right hx, Set.mem_compl_iff]
          exact ⟨fun h1 h2 ↦ h1 ((hΦ z).mpr h2), fun h1 h2 ↦ h1 ((hΦ z).mp h2)⟩
      have hxΨ₀ : x ∈ Ψ₀ := by
        by_cases hx : x ∈ Φ <;> simp [Ψ₀, hx]
      let Ψ : Set X :=
        if h • x ∈ Ψ₀ then (Ψ₀ \ {h • x}) ∪ {c (h • x)} else Ψ₀
      have hΨ : IsSignedCMType c Ψ := by
        by_cases hhx : h • x ∈ Ψ₀
        · intro z
          simp only [Ψ, ite_eq_left hhx, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
          by_cases hz1 : z = h • x
          · subst hz1
            simp [Ne.symm (hc_ne (h • x))]
          · by_cases hz2 : z = c (h • x)
            · subst hz2
              simp [hc_inv (h • x), Ne.symm (hc_ne (h • x))]
            · have hcz1 : c z ≠ h • x := fun heq ↦ hz2 (by rw [← heq, hc_inv])
              have hcz2 : c z ≠ c (h • x) := fun heq ↦ hz1 (by rw [← hc_inv z, heq, hc_inv])
              simp [hz1, hz2, hcz1, hcz2, hΨ₀ z]
        · simpa [Ψ, hhx] using hΨ₀
      have hxΨ : x ∈ Ψ := by
        by_cases hhx : h • x ∈ Ψ₀
        · simp only [Ψ, ite_eq_left hhx, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
          exact Or.inl ⟨hxΨ₀, Ne.symm hne⟩
        · simpa [Ψ, hhx] using hxΨ₀
      have hhxΨ : h • x ∉ Ψ := by
        by_cases hhx : h • x ∈ Ψ₀
        · simp [Ψ, hhx, Ne.symm (hc_ne (h • x))]
        · simp [Ψ, hhx]
      obtain ⟨γ, hγ⟩ := htrans Φ Ψ hΦ hΨ
      have hxΦ : γ • x ∈ Φ := (hγ x).mp hxΨ
      have hhxΦ : γ • (h • x) ∉ Φ := fun hm ↦ hhxΨ ((hγ (h • x)).mpr hm)
      have hact : (γ * h * γ⁻¹) • (γ • x) = γ • (h • x) := by
        simp [mul_smul]
      exact hhxΦ (hact ▸ (hconj γ h hh (γ • x)).mpr hxΦ)
  · intro htriv
    obtain ⟨Φ, hΦ, _⟩ := (exists_invariant_cmType_iff hc_inv hc_comm (⊥ : Subgroup Γ)).mpr
      fun h hh x ↦ by
        rw [Subgroup.mem_bot.mp hh, one_smul]
        exact Ne.symm (hc_ne x)
    refine ⟨Φ, hΦ, fun γ h hh x ↦ ?_⟩
    have hact : (γ * h * γ⁻¹) • x = x := by
      rw [mul_smul, mul_smul, htriv h hh (γ⁻¹ • x), smul_inv_smul]
    rw [hact]

end RamifiedSelectionObstruction

/-! ## Translated prefactor at native Cartier radii & carry-free polarization
(`translated-prefactor-cartier-radii-erh-2.md` §§1–3, `reading-translated-prefactor-cartier-radii-erh-12.md`) -/

section TranslatedPrefactorCartier

open scoped Nat

/-- **Integrality of the translated prefactor at Cartier radii
(`translated-prefactor-cartier-radii-erh-2.md` Lemma 1):**
if `H ∈ O_K[[X_l : l ∈ ι]]` is an integral smooth prefactor (allowing `H(0) = 0`) and each
centered formal exponential coordinate `X l` (`constantCoeff (X l) = 0`) becomes integral after
Cartier rescaling `t : R → K`, then `(H.subst X).rescale t` has integral coefficients and
preserves the constant term `constantCoeff ((H.subst X).rescale t) = constantCoeff H`. -/
theorem integralCoeffs_rescale_subst_of_cartier {K R ι : Type*} [NormedField K]
    [IsUltrametricDist K] [Finite R] [Finite ι]
    {H : MvPowerSeries ι K} (hH : IntegralCoeffs H)
    {X : ι → MvPowerSeries R K} (hX0 : ∀ l, constantCoeff (X l) = 0)
    {t : R → K} (hXt : ∀ l, IntegralCoeffs ((X l).rescale t)) :
    IntegralCoeffs ((H.subst X).rescale t) ∧
      constantCoeff ((H.subst X).rescale t) = constantCoeff H := by
  have hSubX : HasSubst X := hasSubst_of_constantCoeff_zero hX0
  have hSubT : HasSubst (t • (MvPowerSeries.X : R → MvPowerSeries R K)) :=
    hasSubst_of_constantCoeff_zero fun r ↦ by simp
  have hEq : (H.subst X).rescale t = H.subst (fun l ↦ (X l).rescale t) := by
    rw [rescale_eq_subst, subst_comp_subst_apply hSubX hSubT]
    congr 1
    funext l
    rw [← rescale_eq_subst]
  have hXt0 (l : ι) : constantCoeff ((X l).rescale t) = 0 := by
    rw [const_rescale, hX0 l]
  have hSubXt : HasSubst (fun l ↦ (X l).rescale t) := hasSubst_of_constantCoeff_zero hXt0
  obtain ⟨H₀, hH₀⟩ := integralCoeffs_iff_mem_range.mp hH
  have hX₀_ex (l : ι) : ∃ Y₀ : MvPowerSeries R (integers K),
      map (integers K).subtype Y₀ = (X l).rescale t :=
    integralCoeffs_iff_mem_range.mp (hXt l)
  choose Y₀ hY₀ using hX₀_ex
  have hY₀_zero (l : ι) : constantCoeff (Y₀ l) = 0 := by
    apply Subtype.ext
    have h1 := congrArg constantCoeff (hY₀ l)
    simpa [constantCoeff_map, hXt0 l] using h1
  have hSubY₀ : HasSubst Y₀ := hasSubst_of_constantCoeff_zero hY₀_zero
  have hInt : IntegralCoeffs (H.subst (fun l ↦ (X l).rescale t)) := by
    rw [← hH₀, show (fun l ↦ (X l).rescale t) = (fun l ↦ map (integers K).subtype (Y₀ l)) from
      funext fun l ↦ (hY₀ l).symm, ← map_subst hSubY₀ H₀]
    exact integralCoeffs_iff_mem_range.mpr ⟨H₀.subst Y₀, rfl⟩
  refine ⟨hEq ▸ hInt, ?_⟩
  rw [hEq, constantCoeff_subst hSubXt, finsum_eq_single _ 0]
  · simp [Finsupp.prod_zero_index]
  · intro d hd
    obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.mpr hd
    have hz : constantCoeff (d.prod fun l k ↦ ((X l).rescale t) ^ k) = 0 := by
      rw [Finsupp.prod, map_prod]
      exact Finset.prod_eq_zero hl (by simp [hXt0 l, Finsupp.mem_support_iff.mp hl])
    simp [hz]

private lemma digits_sum_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (p.digits (p ^ j)).sum = 1 := by
  induction j with
  | zero =>
    rw [pow_zero, Nat.digits_of_lt p 1 (by decide) hp.one_lt]
    simp
  | succ j ih =>
    rw [pow_succ', Nat.digits_def' hp.one_lt (Nat.mul_pos hp.pos (pow_pos hp.pos j)),
      Nat.mul_mod_right, Nat.mul_div_right _ hp.pos]
    simpa using ih

private lemma list_ofDigits_eq_sum_fin {p : ℕ} (l : List ℕ) :
    Nat.ofDigits p l = ∑ j : Fin l.length, l[j] * p ^ (j : ℕ) := by
  induction l with
  | nil => exact (Fin.sum_univ_zero _).symm
  | cons a t ih =>
    rw [Nat.ofDigits_cons, ih]
    change a + p * ∑ j : Fin t.length, t[j] * p ^ (j : ℕ) =
      ∑ j : Fin (t.length + 1), (a :: t)[j] * p ^ (j : ℕ)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ', Finset.mul_sum]
    change a + ∑ j : Fin t.length, p * (t[j] * p ^ (j : ℕ)) =
      a + ∑ j : Fin t.length, t[j] * (p * p ^ (j : ℕ))
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma list_sum_eq_sum_fin (l : List ℕ) :
    l.sum = ∑ j : Fin l.length, l[j] := by
  induction l with
  | nil => exact (Fin.sum_univ_zero _).symm
  | cons a t ih =>
    rw [List.sum_cons, ih]
    change a + ∑ j : Fin t.length, t[j] = ∑ j : Fin (t.length + 1), (a :: t)[j]
    rw [Fin.sum_univ_succ]
    simp

/-- **Carry-free multinomial unit identity (`translated-prefactor-cartier-radii-erh-2.md` §2):**
for every prime `p` (including `p = 2`) and every `n : ℕ` with base-`p` digit expansion
`d = p.digits n`, the carry-free multinomial ratio `n! / ∏ j, (p^j)! ^ d[j]` is a `p`-adic unit. -/
theorem norm_factorial_div_prod_digits_pow_factorial_eq_one {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ‖((n.factorial : ℂ_[p]) /
      ∏ j : Fin (p.digits n).length,
        (((p ^ (j : ℕ)).factorial : ℂ_[p]) ^ (p.digits n)[j]))‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hp.one_lt)
  have hden_ne : (∏ j : Fin (p.digits n).length,
      (((p ^ (j : ℕ)).factorial : ℂ_[p]) ^ (p.digits n)[j])) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden_ne), New.norm_factorial_eq_rpow,
    norm_prod]
  have hprod :
      ∏ j : Fin (p.digits n).length,
          ‖(((p ^ (j : ℕ)).factorial : ℂ_[p]) ^ (p.digits n)[j])‖ =
        (p : ℝ) ^ (-(((n : ℝ) - ((p.digits n).sum : ℝ)) / ((p : ℝ) - 1))) := by
    have hterm (j : Fin (p.digits n).length) :
        ‖(((p ^ (j : ℕ)).factorial : ℂ_[p]) ^ (p.digits n)[j])‖ =
          (p : ℝ) ^ (-(((p.digits n)[j] : ℝ) * (((p ^ (j : ℕ) : ℕ) : ℝ) - 1) /
            ((p : ℝ) - 1))) := by
      rw [norm_pow, New.norm_factorial_eq_rpow, digits_sum_prime_pow hp, Nat.cast_one,
        ← Real.rpow_mul_natCast hp_pos.le]
      congr 1
      ring
    simp_rw [hterm, ← Real.rpow_sum_of_pos hp_pos]
    congr 1
    have hof : (n : ℝ) = ∑ j : Fin (p.digits n).length, ((p.digits n)[j] : ℝ) * (p : ℝ) ^ (j : ℕ) := by
      have hnat : n = ∑ j : Fin (p.digits n).length, (p.digits n)[j] * p ^ (j : ℕ) := by
        rw [← list_ofDigits_eq_sum_fin, Nat.ofDigits_digits]
      exact_mod_cast hnat
    have hsum : ((p.digits n).sum : ℝ) = ∑ j : Fin (p.digits n).length, ((p.digits n)[j] : ℝ) := by
      exact_mod_cast list_sum_eq_sum_fin (p.digits n)
    rw [hof, hsum, ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  exact hprod.symm

private lemma coeff_sum_X_pow_mul_prod_factorial {A α : Type*} [CommRing A] [DecidableEq α]
    (s : Finset α) (w : α → ℕ) :
    coeff (Finsupp.onFinset s (fun a ↦ if a ∈ s then w a else 0) (fun a ha ↦ by
        by_contra h; exact ha (by simp [h])))
      ((∑ a ∈ s, (MvPowerSeries.X a : MvPowerSeries α A)) ^ (∑ a ∈ s, w a)) *
      ∏ a ∈ s, ((w a).factorial : A) = ((∑ a ∈ s, w a).factorial : A) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : Finsupp.onFinset (∅ : Finset α) (fun a ↦ if a ∈ (∅ : Finset α) then w a else 0)
        (fun a ha ↦ by simp at ha) = 0 := by ext; simp
    rw [h0]
    simp
  | @insert a t hat ih =>
    let dt : α →₀ ℕ := Finsupp.onFinset t (fun b ↦ if b ∈ t then w b else 0)
      (fun b hb ↦ by by_contra h; exact hb (by simp [h]))
    let dins : α →₀ ℕ := Finsupp.onFinset (insert a t)
      (fun b ↦ if b ∈ insert a t then w b else 0)
      (fun b hb ↦ by by_contra h; exact hb (by simp [h]))
    have hdins_eq : dins = Finsupp.single a (w a) + dt := by
      ext b
      simp only [dins, dt, Finsupp.onFinset_apply, Finsupp.add_apply, Finsupp.single_apply]
      by_cases hba : b = a
      · subst hba
        simp [hat]
      · simp [hba, Ne.symm hba]
    have hsum_ins : ∑ b ∈ insert a t, w b = w a + ∑ b ∈ t, w b := Finset.sum_insert hat
    have hX_ins : ∑ b ∈ insert a t, (MvPowerSeries.X b : MvPowerSeries α A) =
        MvPowerSeries.X a + ∑ b ∈ t, MvPowerSeries.X b := Finset.sum_insert hat
    have hcoeff_t_zero (k : ℕ) (d : α →₀ ℕ) (hda : d a ≠ 0) :
        coeff d ((∑ b ∈ t, (MvPowerSeries.X b : MvPowerSeries α A)) ^ k) = 0 := by
      induction k generalizing d with
      | zero =>
        rw [pow_zero, coeff_one, ite_eq_right (fun h ↦ hda (by simp [h]))]
      | succ k ihk =>
        rw [pow_succ, coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hadd : x.1 + x.2 = d := mem_antidiagonal.mp hx
        by_cases hx1 : x.1 a = 0
        · have hx2 : x.2 a ≠ 0 := by
            have := congrArg (fun f : α →₀ ℕ ↦ f a) hadd
            simp only [Finsupp.add_apply, hx1, zero_add] at this
            rwa [this]
          have hsum0 : coeff x.2 (∑ b ∈ t, (MvPowerSeries.X b : MvPowerSeries α A)) = 0 := by
            rw [map_sum]
            refine Finset.sum_eq_zero fun b hb ↦ ?_
            rw [coeff_X, ite_eq_right]
            intro heq
            have hba : b ≠ a := fun h ↦ hat (h ▸ hb)
            exact hx2 (by rw [heq, Finsupp.single_eq_of_ne hba.symm])
          rw [hsum0, mul_zero]
        · rw [ihk x.1 hx1, zero_mul]
    have hcoeff_pow_mul (k : ℕ) :
        coeff dins ((MvPowerSeries.X a : MvPowerSeries α A) ^ k *
            (∑ b ∈ t, MvPowerSeries.X b) ^ (w a + ∑ b ∈ t, w b - k)) =
          if k = w a then coeff dt ((∑ b ∈ t, MvPowerSeries.X b) ^ (∑ b ∈ t, w b)) else 0 := by
      rw [coeff_mul]
      have hXpow (u : α →₀ ℕ) :
          coeff u ((MvPowerSeries.X a : MvPowerSeries α A) ^ k) =
            if u = Finsupp.single a k then 1 else 0 := by
        rw [MvPowerSeries.X_pow_eq, coeff_monomial]
      by_cases hkw : k = w a
      · subst hkw
        rw [ite_eq_left rfl, Nat.add_sub_cancel_left]
        rw [Finset.sum_eq_single (Finsupp.single a (w a), dt)]
        · rw [hXpow, ite_eq_left rfl, one_mul]
        · rintro ⟨u, v⟩ huv hne
          rw [hXpow]
          split_ifs with hu
          · subst hu
            exfalso
            apply hne
            have hadd : Finsupp.single a (w a) + v = Finsupp.single a (w a) + dt :=
              (mem_antidiagonal.mp huv).trans hdins_eq
            exact Prod.ext rfl (add_left_cancel hadd)
          · simp
        · intro hnot
          exfalso
          exact hnot (mem_antidiagonal.mpr hdins_eq.symm)
      · rw [ite_eq_right hkw]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [hXpow]
        split_ifs with hu
        · have hv_a : x.2 a ≠ 0 := by
            have hadd := congrArg (fun (f : α →₀ ℕ) ↦ f a) (mem_antidiagonal.mp hx)
            simp only [Finsupp.add_apply, hu, Finsupp.single_eq_same, hdins_eq, dt,
              Finsupp.onFinset_apply, ite_eq_right hat, add_zero] at hadd
            omega
          rw [hcoeff_t_zero _ x.2 hv_a, mul_zero]
        · rw [zero_mul]
    change coeff dins ((∑ b ∈ insert a t, (MvPowerSeries.X b : MvPowerSeries α A)) ^
        (∑ b ∈ insert a t, w b)) * ∏ b ∈ insert a t, ((w b).factorial : A) =
      ((∑ b ∈ insert a t, w b).factorial : A)
    rw [hX_ins, hsum_ins, add_pow, map_sum, Finset.prod_insert hat]
    have hsum_eval :
        ∑ k ∈ Finset.range (w a + ∑ b ∈ t, w b + 1),
            coeff dins ((MvPowerSeries.X a : MvPowerSeries α A) ^ k *
              (∑ b ∈ t, MvPowerSeries.X b) ^ (w a + ∑ b ∈ t, w b - k) *
              ((w a + ∑ b ∈ t, w b).choose k : MvPowerSeries α A)) =
          ((w a + ∑ b ∈ t, w b).choose (w a) : A) *
            coeff dt ((∑ b ∈ t, MvPowerSeries.X b) ^ (∑ b ∈ t, w b)) := by
      rw [Finset.sum_eq_single (w a)]
      · rw [show (w a + ∑ b ∈ t, w b).choose (w a) = ((w a + ∑ b ∈ t, w b).choose (w a) : ℕ) from rfl,
          mul_comm _ (Nat.cast _), ← nsmul_eq_mul, map_nsmul, hcoeff_pow_mul, ite_eq_left rfl,
          nsmul_eq_mul]
      · intro k _ hk
        rw [mul_comm _ (Nat.cast _), ← nsmul_eq_mul, map_nsmul, hcoeff_pow_mul, ite_eq_right hk,
          smul_zero]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    rw [hsum_eval]
    have hch : (((w a + ∑ b ∈ t, w b).choose (w a) : A) * ((w a).factorial : A)) *
        ((∑ b ∈ t, w b).factorial : A) = ((w a + ∑ b ∈ t, w b).factorial : A) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (w a) (∑ b ∈ t, w b))
      rw [Nat.add_sub_cancel_left] at hnat
      rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
    calc
      (((w a + ∑ b ∈ t, w b).choose (w a) : A) *
          coeff dt ((∑ b ∈ t, MvPowerSeries.X b) ^ (∑ b ∈ t, w b))) *
          (((w a).factorial : A) * ∏ b ∈ t, ((w b).factorial : A))
        = (((w a + ∑ b ∈ t, w b).choose (w a) : A) * ((w a).factorial : A)) *
            (coeff dt ((∑ b ∈ t, MvPowerSeries.X b) ^ (∑ b ∈ t, w b)) *
              ∏ b ∈ t, ((w b).factorial : A)) := by ring
      _ = (((w a + ∑ b ∈ t, w b).choose (w a) : A) * ((w a).factorial : A)) *
            ((∑ b ∈ t, w b).factorial : A) := by rw [ih]
      _ = ((w a + ∑ b ∈ t, w b).factorial : A) := hch

private lemma coeff_prod_disjoint_single {A U : Type*} [CommRing A] [DecidableEq U]
    (s : Finset U) (g : U → PowerSeries A) (d : U →₀ ℕ) (hd : ∀ u ∉ s, d u = 0) :
    coeff d (∏ u ∈ s, (g u).subst (MvPowerSeries.X u : MvPowerSeries U A)) =
      ∏ u ∈ s, PowerSeries.coeff (d u) (g u) := by
  have hsingle (u : U) (f : PowerSeries A) (e : U →₀ ℕ) :
      coeff e (f.subst (MvPowerSeries.X u : MvPowerSeries U A)) =
        if e = Finsupp.single u (e u) then PowerSeries.coeff (e u) f else 0 := by
    have hsub : PowerSeries.HasSubst (MvPowerSeries.X u : MvPowerSeries U A) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
    rw [PowerSeries.coeff_subst hsub, finsum_eq_single _ (e u)]
    · rw [MvPowerSeries.X_pow_eq, coeff_monomial, smul_eq_mul]
      by_cases he : e = Finsupp.single u (e u)
      · rw [ite_eq_left he, ite_eq_left he, mul_one]
      · rw [ite_eq_right he, ite_eq_right he, mul_zero]
    · intro k hk
      rw [MvPowerSeries.X_pow_eq, coeff_monomial, smul_eq_mul, ite_eq_right, mul_zero]
      intro h
      exact hk (by have h' := congrFun (congrArg DFunLike.coe h) u; simpa using h'.symm)
  induction s using Finset.induction_on generalizing d with
  | empty =>
    have hd0 : d = 0 := Finsupp.ext fun u ↦ hd u (Finset.notMem_empty u)
    subst hd0
    simp
  | @insert u t hut ih =>
    rw [Finset.prod_insert hut, Finset.prod_insert hut, coeff_mul]
    let dt : U →₀ ℕ := d.erase u
    have hd_eq : Finsupp.single u (d u) + dt = d := by
      ext v
      by_cases hvu : v = u
      · subst hvu; simp [dt]
      · simp [dt, Finsupp.erase_ne hvu, Ne.symm hvu]
    have hdt_out : ∀ v ∉ t, dt v = 0 := fun v hv ↦ by
      by_cases hvu : v = u
      · subst hvu; simp [dt]
      · simp [dt, Finsupp.erase_ne hvu, hd v (by simp [hvu, hv])]
    rw [Finset.sum_eq_single (Finsupp.single u (d u), dt)]
    · rw [hsingle u (g u), Finsupp.single_eq_same, ite_eq_left rfl, ih dt hdt_out]
      congr 1
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hvu : v ≠ u := fun h ↦ hut (h ▸ hv)
      simp [dt, Finsupp.erase_ne hvu]
    · rintro ⟨a, b⟩ hab hne
      rw [hsingle u (g u)]
      split_ifs with ha
      · dsimp only at ha
        by_cases hbu : b u = 0
        · exfalso
          apply hne
          have hbu_eq : a u = d u := by
            have := congrFun (congrArg DFunLike.coe (mem_antidiagonal.mp hab)) u
            simpa [hbu] using this
          have ha_eq : a = Finsupp.single u (d u) := by rw [ha, hbu_eq]
          have hadd : Finsupp.single u (d u) + b = Finsupp.single u (d u) + dt := by
            rw [← ha_eq, mem_antidiagonal.mp hab, ← hd_eq, ha_eq]
          exact Prod.ext ha_eq (add_left_cancel hadd)
        · have hzero : coeff b (∏ v ∈ t, (g v).subst (MvPowerSeries.X v : MvPowerSeries U A)) = 0 := by
            have hgen : ∀ (s' : Finset U) (e : U →₀ ℕ), u ∉ s' → e u ≠ 0 →
                coeff e (∏ v ∈ s', (g v).subst (MvPowerSeries.X v : MvPowerSeries U A)) = 0 := by
              intro s'
              induction s' using Finset.induction_on with
              | empty =>
                intro e _ heu
                rw [Finset.prod_empty, coeff_one, ite_eq_right (fun h ↦ heu (by simp [h]))]
              | @insert v s'' hvs ihs =>
                intro e hnot heu
                have hvu : v ≠ u := fun h ↦ hnot (h ▸ Finset.mem_insert_self v s'')
                rw [Finset.prod_insert hvs, coeff_mul]
                refine Finset.sum_eq_zero fun y hy ↦ ?_
                rw [hsingle v (g v)]
                split_ifs with hy1
                · have hy2u : y.2 u ≠ 0 := by
                    have hadd := congrFun (congrArg DFunLike.coe (mem_antidiagonal.mp hy)) u
                    have hy1u : y.1 u = 0 := by
                      rw [hy1, Finsupp.single_apply, ite_eq_right hvu]
                    simp only [Finsupp.coe_add, Pi.add_apply, hy1u, zero_add] at hadd
                    rwa [hadd]
                  rw [ihs y.2 (fun hm ↦ hnot (Finset.mem_insert_of_mem hm)) hy2u, mul_zero]
                · simp
            exact hgen t b hut hbu
          rw [hzero, mul_zero]
      · simp
    · intro hnot
      exfalso
      exact hnot (mem_antidiagonal.mpr hd_eq)

/-- Carry-free digit-copy index type for a fixed prime `p` and multi-index `ν : R →₀ ℕ`:
for each axis `i : R`, one copy for each of the `(p.digits (ν i))[j]` occurrences of weight `p^j`. -/
abbrev CarryFreeIdx (p : ℕ) {R : Type*} (ν : R →₀ ℕ) (i : R) : Type :=
  Σ j : Fin (p.digits (ν i)).length, Fin ((p.digits (ν i))[j])

/-- **General carry-free polarization bound for translated prefactors
(`translated-prefactor-cartier-radii-erh-2.md` §2):**
for any prime `p` (including `p = 2`), finite axis set `R`, finite smooth-coordinate set `ι`,
multi-index `ν : R →₀ ℕ`, and series `G : MvPowerSeries R ℂ_[p]`:
if polarizing `G` by replacing each `Z i` with the sum `∑ m : CarryFreeIdx p ν i, X ⟨i, m⟩`
equals an integral joint series `Q` evaluated at centered single-variable copies
`f_single i l : PowerSeries ℂ_[p]` whose nonconstant monomials `∏ l, f_single i l ^ β l`
(`β ≠ 0`) have `T ^ (p ^ j)`-coefficient of norm `≤ p ^ (-r i j)` (`0 ≤ r i j`), then
`‖coeff ν G‖ ≤ p ^ (-∑ i : R, ∑ j : Fin (p.digits (ν i)).length, (p.digits (ν i))[j] * r i j)`. -/
theorem norm_coeff_le_of_carryFree_polarization {p : ℕ} [Fact p.Prime]
    {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (ν : R →₀ ℕ) (G : MvPowerSeries R ℂ_[p])
    (Q : MvPowerSeries ((Σ i : R, CarryFreeIdx p ν i) × ι) ℂ_[p]) (hQ : IntegralCoeffs Q)
    (f_single : R → ι → PowerSeries ℂ_[p])
    (hf0 : ∀ i l, PowerSeries.constantCoeff (f_single i l) = 0)
    (r : R → ℕ → ℝ)
    (hf_bound : ∀ (i : R) (j : ℕ) (β : ι →₀ ℕ), β ≠ 0 →
      ‖PowerSeries.coeff (p ^ j) (∏ l ∈ β.support, f_single i l ^ β l)‖ ≤ (p : ℝ) ^ (-r i j))
    (hpol : G.subst (fun i : R ↦ ∑ m : CarryFreeIdx p ν i,
        (MvPowerSeries.X ⟨i, m⟩ : MvPowerSeries (Σ i : R, CarryFreeIdx p ν i) ℂ_[p])) =
      Q.subst (fun ul : (Σ i : R, CarryFreeIdx p ν i) × ι ↦
        (f_single ul.1.1 ul.2).subst (MvPowerSeries.X ul.1))) :
    ‖coeff ν G‖ ≤ (p : ℝ) ^ (-∑ i : R,
      ∑ j : Fin (p.digits (ν i)).length, ((p.digits (ν i))[j] : ℝ) * r i j) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  let U := Σ i : R, CarryFreeIdx p ν i
  let polSub : R → MvPowerSeries U ℂ_[p] := fun i ↦
    ∑ m : CarryFreeIdx p ν i, (MvPowerSeries.X ⟨i, m⟩ : MvPowerSeries U ℂ_[p])
  let ν_pol : U →₀ ℕ := Finsupp.equivFunOnFinite.symm fun u ↦ p ^ (u.2.1 : ℕ)
  have hν_pol_apply (u : U) : ν_pol u = p ^ (u.2.1 : ℕ) := rfl
  have hsum_w (i : R) : (∑ m : CarryFreeIdx p ν i, p ^ (m.1 : ℕ)) = ν i := by
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← list_ofDigits_eq_sum_fin, Nat.ofDigits_digits]
  -- Step 1: `‖coeff ν_pol (G.subst polSub)‖ = ‖coeff ν G‖` by carry-free multinomial unit identity
  have hSubPol : HasSubst polSub :=
    hasSubst_of_constantCoeff_zero fun i ↦ by simp [polSub]
  have h_lhs : ‖coeff ν_pol (G.subst polSub)‖ = ‖coeff ν G‖ := by
    have hcoeff_prod (d : R →₀ ℕ) :
        coeff ν_pol (d.prod fun i k ↦ polSub i ^ k) =
          if d = ν then
            ∏ i : R, ((ν i).factorial : ℂ_[p]) /
              ∏ j : Fin (p.digits (ν i)).length,
                (((p ^ (j : ℕ)).factorial : ℂ_[p]) ^ (p.digits (ν i))[j])
          else 0 := by
      have hfactor (s : Finset R) (e : U →₀ ℕ) (he : ∀ u : U, u.1 ∉ s → e u = 0) :
          coeff e (∏ i ∈ s, polSub i ^ d i) =
            ∏ i ∈ s, coeff (e.filter fun u ↦ u.1 = i) (polSub i ^ d i) := by
        induction s using Finset.induction_on generalizing e with
        | empty =>
          have he0 : e = 0 := Finsupp.ext fun u ↦ he u (Finset.notMem_empty _)
          subst he0
          simp
        | @insert i t hit ih =>
          rw [Finset.prod_insert hit, Finset.prod_insert hit, coeff_mul]
          let ei : U →₀ ℕ := e.filter fun u ↦ u.1 = i
          let et : U →₀ ℕ := e.filter fun u ↦ u.1 ≠ i
          have he_split : ei + et = e := by
            ext u
            by_cases hui : u.1 = i <;> simp [ei, et]
          have het_out : ∀ u : U, u.1 ∉ t → et u = 0 := fun u hu ↦ by
            by_cases hui : u.1 = i
            · simp [et, hui]
            · simp [et, hui, he u (by simp [hui, hu])]
          have hsupp_pol (j : R) (k : ℕ) (a : U →₀ ℕ) (ha : ∃ u : U, u.1 ≠ j ∧ a u ≠ 0) :
              coeff a (polSub j ^ k) = 0 := by
            induction k generalizing a with
            | zero =>
              obtain ⟨u, _, hau⟩ := ha
              rw [pow_zero, coeff_one, ite_eq_right (fun h ↦ hau (by simp [h]))]
            | succ k ihk =>
              rw [pow_succ, coeff_mul]
              refine Finset.sum_eq_zero fun x hx ↦ ?_
              obtain ⟨u, huj, hau⟩ := ha
              have hadd := congrFun (congrArg DFunLike.coe (mem_antidiagonal.mp hx)) u
              by_cases hx1 : x.1 u = 0
              · have hx2 : x.2 u ≠ 0 := by
                  simp only [Finsupp.coe_add, Pi.add_apply, hx1, zero_add] at hadd
                  rwa [hadd]
                have hpol0 : coeff x.2 (polSub j) = 0 := by
                  simp only [polSub, map_sum]
                  refine Finset.sum_eq_zero fun m _ ↦ ?_
                  rw [coeff_X, ite_eq_right]
                  intro heq
                  have hne : (⟨j, m⟩ : U) ≠ u := fun h ↦ huj (congrArg Sigma.fst h).symm
                  exact hx2 (by rw [heq, Finsupp.single_apply, ite_eq_right hne])
                rw [hpol0, mul_zero]
              · rw [ihk x.1 ⟨u, huj, hx1⟩, zero_mul]
          have hsupp_t (s' : Finset R) (b : U →₀ ℕ) (hi_not : i ∉ s') (hb : ∃ m, b ⟨i, m⟩ ≠ 0) :
              coeff b (∏ j ∈ s', polSub j ^ d j) = 0 := by
            induction s' using Finset.induction_on generalizing b with
            | empty =>
              obtain ⟨m, hbm⟩ := hb
              rw [Finset.prod_empty, coeff_one, ite_eq_right (fun h ↦ hbm (by simp [h]))]
            | @insert j s'' hjs ihs =>
              have hji : j ≠ i := fun h ↦ hi_not (h ▸ Finset.mem_insert_self j s'')
              rw [Finset.prod_insert hjs, coeff_mul]
              refine Finset.sum_eq_zero fun x hx ↦ ?_
              obtain ⟨m, hbm⟩ := hb
              have hadd := congrFun (congrArg DFunLike.coe (mem_antidiagonal.mp hx)) ⟨i, m⟩
              by_cases hx1 : x.1 ⟨i, m⟩ = 0
              · have hx2 : x.2 ⟨i, m⟩ ≠ 0 := by
                  simp only [Finsupp.coe_add, Pi.add_apply, hx1, zero_add] at hadd
                  rwa [hadd]
                rw [ihs x.2 (fun hm ↦ hi_not (Finset.mem_insert_of_mem hm)) ⟨m, hx2⟩, mul_zero]
              · rw [hsupp_pol j (d j) x.1 ⟨⟨i, m⟩, hji.symm, hx1⟩, zero_mul]
          rw [Finset.sum_eq_single (ei, et)]
          · rw [ih et het_out]
            congr 1
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hji : j ≠ i := fun h ↦ hit (h ▸ hj)
            have hfilt : (et.filter fun u ↦ u.1 = j) = (e.filter fun u ↦ u.1 = j) := by
              ext u
              by_cases huj : u.1 = j
              · simp [et, huj, hji]
              · simp [et, huj]
            rw [hfilt]
          · rintro ⟨a, b⟩ hab hne
            by_cases ha : ∃ u : U, u.1 ≠ i ∧ a u ≠ 0
            · rw [hsupp_pol i (d i) a ha, zero_mul]
            · push Not at ha
              by_cases hb : ∃ m, b ⟨i, m⟩ ≠ 0
              · rw [hsupp_t t b hit hb, mul_zero]
              · push Not at hb
                exfalso
                apply hne
                have ha_eq : a = ei := by
                  ext u
                  have hadd := congrFun (congrArg DFunLike.coe (mem_antidiagonal.mp hab)) u
                  by_cases hui : u.1 = i
                  · cases u with
                    | mk ui um =>
                      dsimp only at hui
                      subst hui
                      simp only [Finsupp.coe_add, Pi.add_apply, hb um, add_zero] at hadd
                      simp [ei, hadd]
                  · simp [ei, hui, ha u hui]
                have hadd_eq : ei + b = ei + et := by
                  rw [← ha_eq, mem_antidiagonal.mp hab, ← he_split, ha_eq]
                exact Prod.ext ha_eq (add_left_cancel hadd_eq)
          · intro hnot
            exfalso
            exact hnot (mem_antidiagonal.mpr he_split)
      have hprod_eq : (d.prod fun i k ↦ polSub i ^ k) = ∏ i : R, polSub i ^ d i := by
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rw [hprod_eq, hfactor Finset.univ ν_pol (fun _ h ↦ (h (Finset.mem_univ _)).elim)]
      have hdeg_check (i : R) (hne : d i ≠ ν i) :
          coeff (ν_pol.filter fun u ↦ u.1 = i) (polSub i ^ d i) = 0 := by
        have hhom : ∀ (k : ℕ) (a : U →₀ ℕ), a.degree ≠ k → coeff a (polSub i ^ k) = 0 := by
          intro k
          induction k with
          | zero =>
            intro a ha
            rw [pow_zero, coeff_one, ite_eq_right]
            rintro rfl
            exact ha (by simp)
          | succ k ihk =>
            intro a ha
            rw [pow_succ, coeff_mul]
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hdeg : x.1.degree + x.2.degree = a.degree := by
              rw [← map_add, mem_antidiagonal.mp hx]
            by_cases hx2 : x.2.degree = 1
            · rw [ihk x.1 (by omega), zero_mul]
            · have hpol0 : coeff x.2 (polSub i) = 0 := by
                simp only [polSub, map_sum]
                refine Finset.sum_eq_zero fun m _ ↦ ?_
                rw [coeff_X, ite_eq_right]
                intro heq
                exact hx2 (by rw [heq]; simp)
              rw [hpol0, mul_zero]
        refine hhom (d i) _ ?_
        have hfilt_deg : (ν_pol.filter fun u ↦ u.1 = i).degree = ν i := by
          rw [Finsupp.degree_eq_sum, Fintype.sum_sigma]
          rw [Finset.sum_eq_single i]
          · simp only [Finsupp.filter_apply_pos, hν_pol_apply]
            exact hsum_w i
          · intro j _ hji
            exact Finset.sum_eq_zero fun m _ ↦ by simp [Finsupp.filter_apply_neg, hji]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hfilt_deg]
        exact Ne.symm hne
      by_cases hdν : d = ν
      · subst d
        rw [ite_eq_left rfl]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        let s_i : Finset U := Finset.univ.image fun m : CarryFreeIdx p ν i ↦ (⟨i, m⟩ : U)
        have hinj_si : ∀ (m₁ : CarryFreeIdx p ν i) (_ : m₁ ∈ Finset.univ)
            (m₂ : CarryFreeIdx p ν i) (_ : m₂ ∈ Finset.univ),
            (⟨i, m₁⟩ : U) = ⟨i, m₂⟩ → m₁ = m₂ := fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
        have hpol_eq : polSub i = ∑ u ∈ s_i, (MvPowerSeries.X u : MvPowerSeries U ℂ_[p]) := by
          simp only [polSub, s_i]
          rw [Finset.sum_image hinj_si]
        have hsum_si : (∑ u ∈ s_i, p ^ (u.2.1 : ℕ)) = ν i := by
          simp only [s_i]
          rw [Finset.sum_image hinj_si]
          exact hsum_w i
        have hfilt_eq : (ν_pol.filter fun u ↦ u.1 = i) =
            Finsupp.onFinset s_i (fun u ↦ if u ∈ s_i then p ^ (u.2.1 : ℕ) else 0)
              (fun u hu ↦ by by_contra h; exact hu (by simp [h])) := by
          ext u
          by_cases hui : u.1 = i
          · cases u with
            | mk ui um =>
              dsimp only at hui
              subst hui
              have hmem : (⟨ui, um⟩ : U) ∈ s_i := Finset.mem_image.mpr ⟨um, Finset.mem_univ _, rfl⟩
              simp [hmem, hν_pol_apply]
          · have hnot : u ∉ s_i := by
              simp only [s_i, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
              intro m hm
              exact hui (congrArg Sigma.fst hm).symm
            simp [hui, hnot]
        have hfac := coeff_sum_X_pow_mul_prod_factorial (A := ℂ_[p]) s_i (fun u : U ↦ p ^ (u.2.1 : ℕ))
        rw [← hpol_eq, hsum_si, ← hfilt_eq] at hfac
        have hprod_si : (∏ u ∈ s_i, ((p ^ (u.2.1 : ℕ)).factorial : ℂ_[p])) =
            ∏ j : Fin (p.digits (ν i)).length,
              (((p ^ (j : ℕ)).factorial : ℂ_[p]) ^ (p.digits (ν i))[j]) := by
          simp only [s_i]
          rw [Finset.prod_image hinj_si, Fintype.prod_sigma]
          refine Finset.prod_congr rfl fun j _ ↦ by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hprod_si] at hfac
        have hden_ne : (∏ j : Fin (p.digits (ν i)).length,
            (((p ^ (j : ℕ)).factorial : ℂ_[p]) ^ (p.digits (ν i))[j])) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ ↦
            pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        exact eq_div_of_mul_eq hden_ne hfac
      · rw [ite_eq_right hdν]
        have ⟨i, hi⟩ : ∃ i : R, d i ≠ ν i := by
          by_contra h
          push Not at h
          exact hdν (Finsupp.ext h)
        exact Finset.prod_eq_zero (Finset.mem_univ i) (hdeg_check i hi)
    rw [MvPowerSeries.coeff_subst hSubPol, finsum_eq_single _ ν]
    · rw [hcoeff_prod ν, ite_eq_left rfl, smul_eq_mul, norm_mul, mul_comm, norm_prod]
      have hunit : (∏ i : R, ‖((ν i).factorial : ℂ_[p]) /
          ∏ j : Fin (p.digits (ν i)).length,
            (((p ^ (j : ℕ)).factorial : ℂ_[p]) ^ (p.digits (ν i))[j])‖) = 1 :=
        Finset.prod_eq_one fun i _ ↦ norm_factorial_div_prod_digits_pow_factorial_eq_one (ν i)
      rw [hunit, one_mul]
    · intro d hd
      rw [hcoeff_prod d, ite_eq_right hd, smul_zero]
  -- Step 2: Bound `‖coeff ν_pol (Q.subst F_copy)‖` via disjoint single-variable factorization
  let F_copy : U × ι → MvPowerSeries U ℂ_[p] :=
    fun ul ↦ (f_single ul.1.1 ul.2).subst (MvPowerSeries.X ul.1)
  have hF0 (ul : U × ι) : constantCoeff (F_copy ul) = 0 := by
    have hsub : PowerSeries.HasSubst (MvPowerSeries.X ul.1 : MvPowerSeries U ℂ_[p]) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
    change coeff 0 (F_copy ul) = 0
    dsimp only [F_copy]
    rw [PowerSeries.coeff_subst hsub, finsum_eq_single _ 0]
    · simp [hf0]
    · intro k hk
      rw [MvPowerSeries.X_pow_eq, coeff_monomial, smul_eq_mul, ite_eq_right, mul_zero]
      intro h
      have h0 := congrFun (congrArg DFunLike.coe h) ul.1
      exact hk (by simpa using h0.symm)
  have hSubF : HasSubst F_copy := hasSubst_of_constantCoeff_zero hF0
  rw [← h_lhs, hpol, MvPowerSeries.coeff_subst hSubF]
  have hfin_supp : (Function.support fun β : U × ι →₀ ℕ ↦
      coeff β Q • coeff ν_pol (β.prod fun ul k ↦ F_copy ul ^ k)).Finite := by
    let S_fin : Set (U × ι →₀ ℕ) :=
      Set.range fun f : U × ι → Fin (ν_pol.degree + 1) ↦
        Finsupp.equivFunOnFinite.symm fun ul ↦ (f ul : ℕ)
    refine (Set.finite_range _).subset (s := S_fin) fun β hβ ↦ ?_
    have hle : β.degree ≤ ν_pol.degree := by
      by_contra hlt
      have hgt : ν_pol.degree < β.degree := Nat.lt_of_not_ge hlt
      apply hβ
      have hzero : coeff ν_pol (β.prod fun ul k ↦ F_copy ul ^ k) = 0 := by
        have hgen : ∀ (s : Finset (U × ι)) (e : U →₀ ℕ),
            e.degree < ∑ ul ∈ s, β ul → coeff e (∏ ul ∈ s, F_copy ul ^ β ul) = 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro e he; simp at he
          | @insert ul s' hnot ih =>
            intro e he
            rw [Finset.sum_insert hnot] at he
            rw [Finset.prod_insert hnot, coeff_mul]
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hdeg : x.1.degree + x.2.degree = e.degree := by
              rw [← map_add, mem_antidiagonal.mp hx]
            by_cases hx1 : x.1.degree < β ul
            · rw [coeff_pow_eq_zero_of_degree_lt (hF0 ul) (β ul) x.1 hx1, zero_mul]
            · rw [ih x.2 (by omega), mul_zero]
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        exact hgen Finset.univ ν_pol (by simpa [Finsupp.degree_eq_sum] using hgt)
      simp only [hzero, smul_zero]
    refine ⟨fun ul ↦ ⟨β ul, ?_⟩, Finsupp.ext fun ul ↦ rfl⟩
    have hsingle_le : β ul ≤ β.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ul)
    omega
  rw [finsum_eq_sum _ hfin_supp]
  refine norm_sum_le_of_forall_le_of_nonneg (Real.rpow_nonneg hp_pos.le _) fun β _ ↦ ?_
  rw [smul_eq_mul, norm_mul]
  have hfact_prod : (β.prod fun ul k ↦ F_copy ul ^ k) =
      ∏ u : U, (∏ l ∈ (Finsupp.equivFunOnFinite.symm fun l : ι ↦ β (u, l)).support,
        f_single u.1 l ^ β (u, l)).subst (MvPowerSeries.X u : MvPowerSeries U ℂ_[p]) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have hsub : PowerSeries.HasSubst (MvPowerSeries.X u : MvPowerSeries U ℂ_[p]) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
    rw [← PowerSeries.coe_substAlgHom hsub, map_prod]
    simp_rw [map_pow, PowerSeries.coe_substAlgHom hsub]
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
    have h0 : β (u, l) = 0 := by
      simpa [Finsupp.mem_support_iff] using hl
    simp [h0]
  rw [hfact_prod, coeff_prod_disjoint_single Finset.univ _ ν_pol (fun _ h ↦ (h (Finset.mem_univ _)).elim)]
  by_cases hall : ∀ u : U, (Finsupp.equivFunOnFinite.symm fun l : ι ↦ β (u, l)) ≠ 0
  · refine (mul_le_of_le_one_left (norm_nonneg _) (hQ β)).trans ?_
    rw [norm_prod]
    have hexp_eq :
        (p : ℝ) ^ (-∑ i : R, ∑ j : Fin (p.digits (ν i)).length, ((p.digits (ν i))[j] : ℝ) * r i j) =
          ∏ u : U, (p : ℝ) ^ (-r u.1 (u.2.1 : ℕ)) := by
      rw [← Real.rpow_sum_of_pos hp_pos]
      congr 1
      rw [Fintype.sum_sigma, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_sigma, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hexp_eq]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun u _ ↦ ?_
    simpa [hν_pol_apply] using hf_bound u.1 u.2.1
      (Finsupp.equivFunOnFinite.symm fun l : ι ↦ β (u, l)) (hall u)
  · push Not at hall
    obtain ⟨u, hu⟩ := hall
    have hzero : PowerSeries.coeff (ν_pol u)
        (∏ l ∈ (Finsupp.equivFunOnFinite.symm fun l : ι ↦ β (u, l)).support,
          f_single u.1 l ^ β (u, l)) = 0 := by
      rw [hu, Finsupp.support_zero, Finset.prod_empty, PowerSeries.coeff_one, hν_pol_apply,
        ite_eq_right (pow_ne_zero _ hp.ne_zero)]
    rw [Finset.prod_eq_zero (Finset.mem_univ u) hzero, norm_zero, mul_zero]
    exact Real.rpow_nonneg hp_pos.le _

private def digitsModTwoSum (p : ℕ) (L : List ℕ) : ℕ :=
  ∑ j : Fin L.length, L[j] * p ^ ((j : ℕ) % 2)

private lemma digitsModTwoSum_nil (p : ℕ) : digitsModTwoSum p [] = 0 :=
  Fin.sum_univ_zero _

private lemma digitsModTwoSum_singleton (p a : ℕ) : digitsModTwoSum p [a] = a := by
  change ∑ j : Fin 1, ([a] : List ℕ)[j] * p ^ ((j : ℕ) % 2) = a
  rw [Fin.sum_univ_one]
  simp

private lemma digitsModTwoSum_cons_cons (p a b : ℕ) (L : List ℕ) :
    digitsModTwoSum p (a :: b :: L) = a + p * b + digitsModTwoSum p L := by
  change ∑ j : Fin (L.length + 1 + 1), (a :: b :: L)[j] * p ^ ((j : ℕ) % 2) =
    a + p * b + ∑ j : Fin L.length, L[j] * p ^ ((j : ℕ) % 2)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.zero_mod, pow_zero, mul_one]
  have hmod (j : Fin L.length) : ((j : ℕ) + 1 + 1) % 2 = (j : ℕ) % 2 := by omega
  simp_rw [hmod]
  change a + (b * p ^ (1 % 2) + ∑ j : Fin L.length, L[j] * p ^ ((j : ℕ) % 2)) =
    a + p * b + ∑ j : Fin L.length, L[j] * p ^ ((j : ℕ) % 2)
  rw [Nat.one_mod, pow_one]
  ring

/-- Base-`p` vs base-`p^2` digit-sum identity (`translated-prefactor-cartier-radii-erh-2.md` §3):
`∑ j, d_j * p ^ (j % 2) = ((p ^ 2).digits n).sum` for every `p ≥ 2` and `n : ℕ`. -/
theorem sum_digits_mul_pow_mod_two {p : ℕ} (hp : 1 < p) (n : ℕ) :
    (∑ j : Fin (p.digits n).length, (p.digits n)[j] * p ^ ((j : ℕ) % 2)) =
      ((p ^ 2).digits n).sum := by
  change digitsModTwoSum p (p.digits n) = ((p ^ 2).digits n).sum
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simp [digitsModTwoSum_nil]
    · have hp2 : 1 < p ^ 2 := by nlinarith
      have hpos_p : 0 < p := by omega
      have hdiv2 : n / p ^ 2 = (n / p) / p := by
        rw [sq, Nat.div_div_eq_div_mul]
      have hmod2 : n % p ^ 2 = n % p + p * ((n / p) % p) := by
        have h1 : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
        have h2 : n / p = p * ((n / p) / p) + (n / p) % p := (Nat.div_add_mod (n / p) p).symm
        have hlt : n % p + p * ((n / p) % p) < p ^ 2 := by
          have ha : n % p < p := Nat.mod_lt n hpos_p
          have hb : (n / p) % p < p := Nat.mod_lt (n / p) hpos_p
          have hmul : p * ((n / p) % p) ≤ p * (p - 1) :=
            Nat.mul_le_mul_left p (Nat.le_sub_one_of_lt hb)
          have hsq : p * (p - 1) + p = p ^ 2 := by
            rw [Nat.mul_sub_left_distrib, mul_one, ← sq, Nat.sub_add_cancel (by nlinarith)]
          omega
        have hdecomp : n = (n % p + p * ((n / p) % p)) + p ^ 2 * (n / p ^ 2) := by
          rw [hdiv2]
          calc
            n = p * (p * ((n / p) / p) + (n / p) % p) + n % p := by rw [← h2, ← h1]
            _ = (n % p + p * ((n / p) % p)) + p ^ 2 * ((n / p) / p) := by ring
        conv_lhs => rw [hdecomp]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      have h_rhs : ((p ^ 2).digits n).sum = (n % p + p * ((n / p) % p)) + ((p ^ 2).digits (n / p ^ 2)).sum := by
        rw [Nat.digits_def' hp2 (Nat.pos_of_ne_zero hn0), List.sum_cons, hmod2]
      rw [h_rhs]
      by_cases hnp : n / p = 0
      · have hn_lt : n < p := (Nat.div_eq_zero_iff.mp hnp).resolve_left (by omega)
        have hdig : p.digits n = [n] := Nat.digits_of_lt p n hn0 hn_lt
        have hn2 : n / p ^ 2 = 0 := by rw [hdiv2, hnp, Nat.zero_div]
        rw [hdig, digitsModTwoSum_singleton, hnp, hn2, Nat.mod_eq_of_lt hn_lt]
        simp
      · have hdig1 : p.digits n = n % p :: p.digits (n / p) :=
          Nat.digits_def' hp (Nat.pos_of_ne_zero hn0)
        have hdig2 : p.digits (n / p) = (n / p) % p :: p.digits ((n / p) / p) :=
          Nat.digits_def' hp (Nat.pos_of_ne_zero hnp)
        have hdig : p.digits n = n % p :: (n / p) % p :: p.digits (n / p ^ 2) := by
          rw [hdig1, hdig2, hdiv2]
        have hlt : n / p ^ 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp2
        rw [hdig, digitsModTwoSum_cons_cons, ih (n / p ^ 2) hlt]

/-- **Mod-`(p^2 - 1)` support lower bound for inert-axis monomials
(`translated-prefactor-cartier-radii-erh-2.md` §3):**
if every coordinate `f l : PowerSeries ℂ_[p]` is supported on degrees `k ≡ 1 [MOD p ^ 2 - 1]`
and satisfies `‖coeff k (f l)‖ ≤ p ^ (-ρ)` (`0 ≤ ρ`), then every nonconstant monomial
`∏ l ∈ β.support, f l ^ β l` (`β ≠ 0`) has `‖coeff (p ^ j) (...)‖ ≤ p ^ (-(p ^ (j % 2) * ρ))`. -/
theorem norm_coeff_prime_pow_prod_pow_le_of_mod_sq_sub_one {p : ℕ} [Fact p.Prime]
    {ι : Type*} [DecidableEq ι]
    {f : ι → PowerSeries ℂ_[p]} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsupp : ∀ l k, PowerSeries.coeff k (f l) ≠ 0 → k % (p ^ 2 - 1) = 1 % (p ^ 2 - 1))
    (hnorm : ∀ l k, ‖PowerSeries.coeff k (f l)‖ ≤ (p : ℝ) ^ (-ρ))
    (j : ℕ) (β : ι →₀ ℕ) :
    ‖PowerSeries.coeff (p ^ j) (∏ l ∈ β.support, f l ^ β l)‖ ≤
      (p : ℝ) ^ (-(((p ^ (j % 2) : ℕ) : ℝ) * ρ)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hB_nn : 0 ≤ (p : ℝ) ^ (-ρ) := Real.rpow_nonneg hp_pos.le _
  -- Support congruence and norm bound for any product `∏ l ∈ s, f l ^ β l`
  have hprod_prop (s : Finset ι) :
      (∀ k, PowerSeries.coeff k (∏ l ∈ s, f l ^ β l) ≠ 0 →
        k % (p ^ 2 - 1) = (∑ l ∈ s, β l) % (p ^ 2 - 1)) ∧
      (∀ k, ‖PowerSeries.coeff k (∏ l ∈ s, f l ^ β l)‖ ≤
        ((p : ℝ) ^ (-ρ)) ^ (∑ l ∈ s, β l)) := by
    have hpow_prop (l : ι) (m : ℕ) :
        (∀ k, PowerSeries.coeff k (f l ^ m) ≠ 0 → k % (p ^ 2 - 1) = m % (p ^ 2 - 1)) ∧
        (∀ k, ‖PowerSeries.coeff k (f l ^ m)‖ ≤ ((p : ℝ) ^ (-ρ)) ^ m) := by
      induction m with
      | zero =>
        refine ⟨fun k hk ↦ ?_, fun k ↦ ?_⟩
        · rw [pow_zero, PowerSeries.coeff_one] at hk
          split_ifs at hk with hk0
          · subst hk0; rfl
          · exact (hk rfl).elim
        · rw [pow_zero, pow_zero, PowerSeries.coeff_one]
          split_ifs <;> simp
      | succ m ihm =>
        refine ⟨fun k hk ↦ ?_, fun k ↦ ?_⟩
        · rw [pow_succ, PowerSeries.coeff_mul] at hk
          obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
          have ha : PowerSeries.coeff a (f l ^ m) ≠ 0 := left_ne_zero_of_mul hne
          have hb : PowerSeries.coeff b (f l) ≠ 0 := right_ne_zero_of_mul hne
          have hadd : a + b = k := mem_antidiagonal.mp hab
          rw [← hadd, Nat.add_mod, ihm.1 a ha, hsupp l b hb, ← Nat.add_mod]
        · rw [pow_succ, pow_succ, PowerSeries.coeff_mul]
          refine norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (pow_nonneg hB_nn m) hB_nn) ?_
          rintro ⟨a, b⟩ _
          rw [norm_mul]
          exact mul_le_mul (ihm.2 a) (hnorm l b) (norm_nonneg _) (pow_nonneg hB_nn m)
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun k hk ↦ ?_, fun k ↦ ?_⟩
      · rw [Finset.prod_empty, PowerSeries.coeff_one] at hk
        split_ifs at hk with hk0
        · subst hk0; simp
        · exact (hk rfl).elim
      · rw [Finset.prod_empty, Finset.sum_empty, pow_zero, PowerSeries.coeff_one]
        split_ifs <;> simp
    | @insert l s' hls ihs =>
      rw [Finset.prod_insert hls, Finset.sum_insert hls, pow_add]
      refine ⟨fun k hk ↦ ?_, fun k ↦ ?_⟩
      · rw [PowerSeries.coeff_mul] at hk
        obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
        have ha : PowerSeries.coeff a (f l ^ β l) ≠ 0 := left_ne_zero_of_mul hne
        have hb : PowerSeries.coeff b (∏ l' ∈ s', f l' ^ β l') ≠ 0 := right_ne_zero_of_mul hne
        rw [← mem_antidiagonal.mp hab, Nat.add_mod, (hpow_prop l (β l)).1 a ha,
          ihs.1 b hb, ← Nat.add_mod]
      · rw [PowerSeries.coeff_mul]
        refine norm_sum_le_of_forall_le_of_nonneg
          (mul_nonneg (pow_nonneg hB_nn _) (pow_nonneg hB_nn _)) ?_
        rintro ⟨a, b⟩ _
        rw [norm_mul]
        exact mul_le_mul ((hpow_prop l (β l)).2 a) (ihs.2 b) (norm_nonneg _) (pow_nonneg hB_nn _)
  by_cases h0 : PowerSeries.coeff (p ^ j) (∏ l ∈ β.support, f l ^ β l) = 0
  · rw [h0, norm_zero]
    exact Real.rpow_nonneg hp_pos.le _
  · have hcong := (hprod_prop β.support).1 (p ^ j) h0
    have hp2_ge4 : 4 ≤ p ^ 2 := by have := hp.two_le; nlinarith
    have hpj_mod : (p ^ j) % (p ^ 2 - 1) = p ^ (j % 2) := by
      have hp2_mod : p ^ 2 % (p ^ 2 - 1) = 1 % (p ^ 2 - 1) := by
        have h_eq : p ^ 2 = (p ^ 2 - 1) + 1 := by omega
        nth_rw 1 [h_eq]
        exact Nat.add_mod_left _ _
      have hpow_even (q : ℕ) : (p ^ (2 * q)) % (p ^ 2 - 1) = 1 % (p ^ 2 - 1) := by
        induction q with
        | zero => simp
        | succ q ihq =>
          rw [mul_add, mul_one, pow_add, Nat.mul_mod, ihq, hp2_mod, ← Nat.mul_mod, one_mul]
      have hlt_mod : p ^ (j % 2) < p ^ 2 - 1 := by
        have h2 : 2 ≤ p := hp.two_le
        have hsq : p + 1 < p ^ 2 := by nlinarith
        rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
        · rw [h0, pow_zero]; omega
        · rw [h1, pow_one]; omega
      conv_lhs => rw [← Nat.div_add_mod j 2, pow_add, Nat.mul_mod, hpow_even (j / 2),
        ← Nat.mul_mod, one_mul]
      exact Nat.mod_eq_of_lt hlt_mod
    have hdeg_ge : p ^ (j % 2) ≤ ∑ l ∈ β.support, β l := by
      rw [hpj_mod] at hcong
      rw [hcong]
      exact Nat.mod_le _ _
    refine ((hprod_prop β.support).2 (p ^ j)).trans ?_
    rw [← Real.rpow_mul_natCast hp_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
    have hcast : ((p ^ (j % 2) : ℕ) : ℝ) ≤ ((∑ l ∈ β.support, β l : ℕ) : ℝ) := by exact_mod_cast hdeg_ge
    nlinarith

/-- **Three-factor split / inert / ramified translated-prefactor digit-sum bound
(`translated-prefactor-cartier-radii-erh-2.md` §3):**
for any prime `p` (including `p = 2`), finite axis set `R` partitioned into split (`S`), inert
(`I`), and ramified (`T`) axes, and translated prefactor `G` admitting the group-law polarization
into single-variable copies `f_single i l` of valuation `≥ 1/(p-1)` on `S`, `≥ 1/(p^2-1)` with
mod-`(p^2 - 1)` support on `I`, and `≥ 1/(2(p-1))` on `T`:
`‖coeff ν G‖ ≤ p ^ -(∑_{i ∈ S} s_p(ν i)/(p-1) + ∑_{i ∈ I} s_{p^2}(ν i)/(p^2-1) + ∑_{i ∈ T} s_p(ν i)/(2(p-1)))`. -/
theorem norm_coeff_prefactor_threeFactor_le {p : ℕ} [Fact p.Prime]
    {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (S I T : Finset R)
    (hSI : Disjoint S I) (hST : Disjoint S T) (hIT : Disjoint I T)
    (hcover : ∀ i : R, i ∈ S ∨ i ∈ I ∨ i ∈ T)
    (ν : R →₀ ℕ) (G : MvPowerSeries R ℂ_[p])
    (Q : MvPowerSeries ((Σ i : R, CarryFreeIdx p ν i) × ι) ℂ_[p]) (hQ : IntegralCoeffs Q)
    (f_single : R → ι → PowerSeries ℂ_[p])
    (hf0 : ∀ i l, PowerSeries.constantCoeff (f_single i l) = 0)
    (hfS : ∀ i ∈ S, ∀ l k, ‖PowerSeries.coeff k (f_single i l)‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))))
    (hfI_norm : ∀ i ∈ I, ∀ l k,
      ‖PowerSeries.coeff k (f_single i l)‖ ≤ (p : ℝ) ^ (-(1 / (((p ^ 2 : ℕ) : ℝ) - 1))))
    (hfI_supp : ∀ i ∈ I, ∀ l k,
      PowerSeries.coeff k (f_single i l) ≠ 0 → k % (p ^ 2 - 1) = 1 % (p ^ 2 - 1))
    (hfT : ∀ i ∈ T, ∀ l k,
      ‖PowerSeries.coeff k (f_single i l)‖ ≤ (p : ℝ) ^ (-(1 / (2 * ((p : ℝ) - 1)))))
    (hpol : G.subst (fun i : R ↦ ∑ m : CarryFreeIdx p ν i,
        (MvPowerSeries.X ⟨i, m⟩ : MvPowerSeries (Σ i : R, CarryFreeIdx p ν i) ℂ_[p])) =
      Q.subst (fun ul : (Σ i : R, CarryFreeIdx p ν i) × ι ↦
        (f_single ul.1.1 ul.2).subst (MvPowerSeries.X ul.1))) :
    ‖coeff ν G‖ ≤ (p : ℝ) ^ (-(
      (∑ i ∈ S, ((p.digits (ν i)).sum : ℝ) / ((p : ℝ) - 1)) +
      (∑ i ∈ I, (((p ^ 2).digits (ν i)).sum : ℝ) / (((p ^ 2 : ℕ) : ℝ) - 1)) +
      (∑ i ∈ T, ((p.digits (ν i)).sum : ℝ) / (2 * ((p : ℝ) - 1))))) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hp.one_lt)
  have hp2_sub_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 < p ^ 2 by have := hp.two_le; nlinarith)
    linarith
  let r : R → ℕ → ℝ := fun i j ↦
    if i ∈ S then 1 / ((p : ℝ) - 1)
    else if i ∈ I then ((p ^ (j % 2) : ℕ) : ℝ) / (((p ^ 2 : ℕ) : ℝ) - 1)
    else 1 / (2 * ((p : ℝ) - 1))
  have hprod_le_of_rho (i : R) {ρ : ℝ} (hρ : 0 ≤ ρ)
      (hf : ∀ l k, ‖PowerSeries.coeff k (f_single i l)‖ ≤ (p : ℝ) ^ (-ρ))
      (j : ℕ) {β : ι →₀ ℕ} (hβ : β ≠ 0) :
      ‖PowerSeries.coeff (p ^ j) (∏ l ∈ β.support, f_single i l ^ β l)‖ ≤ (p : ℝ) ^ (-ρ) := by
    have hB_nn : 0 ≤ (p : ℝ) ^ (-ρ) := Real.rpow_nonneg hp_pos.le _
    have hB_le1 : (p : ℝ) ^ (-ρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp_ge1 (neg_nonpos.2 hρ)
    have hmul_le (s : Finset ι) (k : ℕ) :
        ‖PowerSeries.coeff k (∏ l ∈ s, f_single i l ^ β l)‖ ≤ ((p : ℝ) ^ (-ρ)) ^ (∑ l ∈ s, β l) := by
      have hpow_le (l : ι) (m : ℕ) (k' : ℕ) :
          ‖PowerSeries.coeff k' (f_single i l ^ m)‖ ≤ ((p : ℝ) ^ (-ρ)) ^ m := by
        induction m generalizing k' with
        | zero =>
          rw [pow_zero, pow_zero, PowerSeries.coeff_one]
          split_ifs <;> simp
        | succ m ihm =>
          rw [pow_succ, pow_succ, PowerSeries.coeff_mul]
          refine norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (pow_nonneg hB_nn m) hB_nn) ?_
          rintro ⟨a, b⟩ _
          rw [norm_mul]
          exact mul_le_mul (ihm a) (hf l b) (norm_nonneg _) (pow_nonneg hB_nn m)
      induction s using Finset.induction_on generalizing k with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty, pow_zero, PowerSeries.coeff_one]
        split_ifs <;> simp
      | @insert l s' hls ihs =>
        rw [Finset.prod_insert hls, Finset.sum_insert hls, pow_add, PowerSeries.coeff_mul]
        refine norm_sum_le_of_forall_le_of_nonneg
          (mul_nonneg (pow_nonneg hB_nn _) (pow_nonneg hB_nn _)) ?_
        rintro ⟨a, b⟩ _
        rw [norm_mul]
        exact mul_le_mul (hpow_le l (β l) a) (ihs b) (norm_nonneg _) (pow_nonneg hB_nn _)
    have hdeg_pos : 1 ≤ ∑ l ∈ β.support, β l := by
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.mpr hβ
      exact (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hl))).trans
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hl)
    exact (hmul_le β.support (p ^ j)).trans
      (by simpa [pow_one] using pow_le_pow_of_le_one hB_nn hB_le1 hdeg_pos)
  have hf_bound (i : R) (j : ℕ) (β : ι →₀ ℕ) (hβ : β ≠ 0) :
      ‖PowerSeries.coeff (p ^ j) (∏ l ∈ β.support, f_single i l ^ β l)‖ ≤ (p : ℝ) ^ (-r i j) := by
    rcases hcover i with hiS | hiI | hiT
    · simpa [r, hiS] using hprod_le_of_rho i (by positivity) (hfS i hiS) j hβ
    · have hi_notS : i ∉ S := Finset.disjoint_right.mp hSI hiI
      have hres := norm_coeff_prime_pow_prod_pow_le_of_mod_sq_sub_one
        (ρ := 1 / (((p ^ 2 : ℕ) : ℝ) - 1)) (by positivity) (hfI_supp i hiI) (hfI_norm i hiI) j β
      simpa [r, hi_notS, hiI, div_eq_mul_inv] using hres
    · have hi_notS : i ∉ S := Finset.disjoint_right.mp hST hiT
      have hi_notI : i ∉ I := Finset.disjoint_right.mp hIT hiT
      simpa [r, hi_notS, hi_notI] using hprod_le_of_rho i (by positivity) (hfT i hiT) j hβ
  have hmain := norm_coeff_le_of_carryFree_polarization ν G Q hQ f_single hf0 r hf_bound hpol
  refine hmain.trans_eq ?_
  congr 2
  have huniv : (Finset.univ : Finset R) = S ∪ I ∪ T := by
    ext i
    simp [hcover i]
  rw [huniv, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hST, hIT⟩), Finset.sum_union hSI]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i hiS ↦ ?_
      simp_rw [r, ite_eq_left hiS, mul_one_div, ← Finset.sum_div]
      rw [← Nat.cast_sum, ← list_sum_eq_sum_fin]
    · refine Finset.sum_congr rfl fun i hiI ↦ ?_
      have hi_notS : i ∉ S := Finset.disjoint_right.mp hSI hiI
      simp_rw [r, ite_eq_right hi_notS, ite_eq_left hiI, ← mul_div_assoc, ← Finset.sum_div]
      congr 1
      have hnat := sum_digits_mul_pow_mod_two hp.one_lt (ν i)
      exact_mod_cast hnat
  · refine Finset.sum_congr rfl fun i hiT ↦ ?_
    have hi_notS : i ∉ S := Finset.disjoint_right.mp hST hiT
    have hi_notI : i ∉ I := Finset.disjoint_right.mp hIT hiT
    simp_rw [r, ite_eq_right hi_notS, ite_eq_right hi_notI, mul_one_div, ← Finset.sum_div]
    rw [← Nat.cast_sum, ← list_sum_eq_sum_fin]

/-- **Teichmüller `λ`-isotypic coordinate averaging & mod-`(p^2 - 1)` support
(`translated-prefactor-cartier-radii-erh-2.md` §3):**
for any prime `p`, `q = p ^ 2`, primitive `(q - 1)`-th root of unity `λ : ℂ_[p]`
(`λ ^ (q - 1) = 1`, `‖λ‖ = 1`, and `λ ^ m ≠ 1` for `0 < m < q - 1`), and any 1-variable power
series `F : PowerSeries ℂ_[p]` with `‖coeff k F‖ ≤ B`, the Teichmüller `λ`-isotypic projection
`Y := ((q - 1 : ℂ_[p]))⁻¹ • ∑ b ∈ range (q - 1), (λ⁻¹) ^ b • F.rescale (λ ^ b)` satisfies:
1. `‖coeff k Y‖ ≤ B` for all `k` (preserving integrality and `t O_Cp[[Z]]` since `p ∤ p^2 - 1`);
2. `coeff 1 Y = coeff 1 F` (preserving the linear part);
3. `Y.rescale λ = λ • Y` (`λ`-equivariance); and
4. `coeff k Y ≠ 0 → k % (q - 1) = 1 % (q - 1)` (strict mod-`(p^2 - 1)` support). -/
theorem teichmuller_isotypic_avg_spec {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]}
    (hζ_pow : ζ ^ (p ^ 2 - 1) = 1) (hζ_norm : ‖ζ‖ = 1)
    (hζ_prim : ∀ m : ℕ, 0 < m → m < p ^ 2 - 1 → ζ ^ m ≠ 1)
    (F : PowerSeries ℂ_[p]) {B : ℝ} (hB : 0 ≤ B) (hF : ∀ k, ‖PowerSeries.coeff k F‖ ≤ B) :
    let q : ℕ := p ^ 2
    let Y : PowerSeries ℂ_[p] :=
      (((q - 1 : ℕ) : ℂ_[p])⁻¹) •
        ∑ b ∈ Finset.range (q - 1), (ζ⁻¹) ^ b • PowerSeries.rescale (ζ ^ b) F
    (∀ k, ‖PowerSeries.coeff k Y‖ ≤ B) ∧
    PowerSeries.coeff 1 Y = PowerSeries.coeff 1 F ∧
    PowerSeries.rescale ζ Y = ζ • Y ∧
    (∀ k, PowerSeries.coeff k Y ≠ 0 → k % (q - 1) = 1 % (q - 1)) := by
  intro q Y
  have hp : p.Prime := Fact.out
  have hq1_pos : 0 < q - 1 := by
    have : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
    change 0 < p ^ 2 - 1
    omega
  have hcop : Nat.Coprime (q - 1) p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have h1 : p ∣ q := dvd_pow_self p (by decide)
    have hsub : p ∣ q - (q - 1) := Nat.dvd_sub h1 hdvd
    have hq_ge1 : 1 ≤ q := by change 1 ≤ p ^ 2; have := hp.two_le; nlinarith
    rw [Nat.sub_sub_self hq_ge1] at hsub
    exact hp.not_dvd_one hsub
  have hnorm_q1 : ‖((q - 1 : ℕ) : ℂ_[p])‖ = 1 :=
    (hcop.symm.norm_natCast_eq_one ℂ_[p])
  have hq1_ne : ((q - 1 : ℕ) : ℂ_[p]) ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_q1]; exact one_ne_zero)
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; exact one_ne_zero)
  have hcoeff_Y (k : ℕ) :
      PowerSeries.coeff k Y =
        (((q - 1 : ℕ) : ℂ_[p])⁻¹ *
          ∑ b ∈ Finset.range (q - 1), (ζ⁻¹ * ζ ^ k) ^ b) * PowerSeries.coeff k F := by
    dsimp only [Y]
    rw [map_smul, map_sum, smul_eq_mul, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, PowerSeries.coeff_rescale, smul_eq_mul, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm b k]
    ring
  refine ⟨fun k ↦ ?_, ?_, ?_, fun k hk ↦ ?_⟩
  · dsimp only [Y]
    rw [map_smul, norm_smul, norm_inv, hnorm_q1, inv_one, one_mul, map_sum]
    refine norm_sum_le_of_forall_le_of_nonneg hB fun b _ ↦ ?_
    rw [map_smul, PowerSeries.coeff_rescale, norm_smul, norm_pow, norm_inv, hζ_norm, inv_one,
      one_pow, one_mul, norm_mul, norm_pow, norm_pow, hζ_norm, one_pow, one_pow, one_mul]
    exact hF k
  · rw [hcoeff_Y 1]
    have hsum : ∑ b ∈ Finset.range (q - 1), (ζ⁻¹ * ζ ^ 1) ^ b = ((q - 1 : ℕ) : ℂ_[p]) := by
      simp [pow_one, inv_mul_cancel₀ hζ_ne]
    rw [hsum, inv_mul_cancel₀ hq1_ne, one_mul]
  · ext k
    rw [PowerSeries.coeff_rescale, hcoeff_Y k, map_smul, smul_eq_mul, hcoeff_Y k]
    have hshift :
        ζ ^ k * ∑ b ∈ Finset.range (q - 1), (ζ⁻¹ * ζ ^ k) ^ b =
          ζ * ∑ b ∈ Finset.range (q - 1), (ζ⁻¹ * ζ ^ k) ^ b := by
      have hgeom : (ζ⁻¹ * ζ ^ k - 1) * ∑ b ∈ Finset.range (q - 1), (ζ⁻¹ * ζ ^ k) ^ b = 0 := by
        rw [mul_comm, geom_sum_mul, mul_pow, inv_pow, ← pow_mul, mul_comm k, pow_mul,
          hζ_pow, inv_one, one_pow, one_mul, sub_self]
      have h1 : ζ⁻¹ * ζ ^ k * ∑ b ∈ Finset.range (q - 1), (ζ⁻¹ * ζ ^ k) ^ b =
          ∑ b ∈ Finset.range (q - 1), (ζ⁻¹ * ζ ^ k) ^ b := sub_eq_zero.mp (by
        linear_combination hgeom)
      calc
        ζ ^ k * ∑ b ∈ Finset.range (q - 1), (ζ⁻¹ * ζ ^ k) ^ b
          = ζ * (ζ⁻¹ * ζ ^ k * ∑ b ∈ Finset.range (q - 1), (ζ⁻¹ * ζ ^ k) ^ b) := by
              rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hζ_ne, one_mul]
        _ = ζ * ∑ b ∈ Finset.range (q - 1), (ζ⁻¹ * ζ ^ k) ^ b := by rw [h1]
    linear_combination (((q - 1 : ℕ) : ℂ_[p])⁻¹ * PowerSeries.coeff k F) * hshift
  · rw [hcoeff_Y k] at hk
    have hsum_ne : ∑ b ∈ Finset.range (q - 1), (ζ⁻¹ * ζ ^ k) ^ b ≠ 0 := by
      intro hz
      exact hk (by simp [hz])
    have hratio : ζ⁻¹ * ζ ^ k = 1 := by
      by_contra hne
      have hgeom : (∑ b ∈ Finset.range (q - 1), (ζ⁻¹ * ζ ^ k) ^ b) * (ζ⁻¹ * ζ ^ k - 1) = 0 := by
        rw [geom_sum_mul, mul_pow, inv_pow, ← pow_mul, mul_comm k, pow_mul,
          hζ_pow, inv_one, one_pow, one_mul, sub_self]
      exact (mul_eq_zero.mp hgeom).elim hsum_ne (sub_ne_zero.mpr hne)
    have hpow_eq : ζ ^ k = ζ := by
      calc
        ζ ^ k = ζ * (ζ⁻¹ * ζ ^ k) := by rw [← mul_assoc, mul_inv_cancel₀ hζ_ne, one_mul]
        _ = ζ := by rw [hratio, mul_one]
    have hmod_eq : ζ ^ (k % (q - 1)) = ζ ^ (1 % (q - 1)) := by
      have hred (m : ℕ) : ζ ^ m = ζ ^ (m % (q - 1)) := by
        conv_lhs => rw [← Nat.div_add_mod m (q - 1), pow_add, pow_mul, hζ_pow, one_pow, one_mul]
      rw [← hred k, ← hred 1, pow_one, hpow_eq]
    by_contra hneq
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hpow1 : ζ ^ (1 % (q - 1) - k % (q - 1)) = 1 := by
        have hmul : ζ ^ (k % (q - 1)) * ζ ^ (1 % (q - 1) - k % (q - 1)) = ζ ^ (k % (q - 1)) := by
          rw [← pow_add, Nat.add_sub_of_le hlt.le, ← hmod_eq]
        exact mul_left_cancel₀ (pow_ne_zero _ hζ_ne) (by simpa using hmul)
      have hlt_q : 1 % (q - 1) - k % (q - 1) < q - 1 :=
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt 1 hq1_pos)
      exact hζ_prim _ (Nat.sub_pos_of_lt hlt) hlt_q hpow1
    · have hpow1 : ζ ^ (k % (q - 1) - 1 % (q - 1)) = 1 := by
        have hmul : ζ ^ (1 % (q - 1)) * ζ ^ (k % (q - 1) - 1 % (q - 1)) = ζ ^ (1 % (q - 1)) := by
          rw [← pow_add, Nat.add_sub_of_le hgt.le, hmod_eq]
        exact mul_left_cancel₀ (pow_ne_zero _ hζ_ne) (by simpa using hmul)
      have hlt_q : k % (q - 1) - 1 % (q - 1) < q - 1 :=
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt k hq1_pos)
      exact hζ_prim _ (Nat.sub_pos_of_lt hgt) hlt_q hpow1

end TranslatedPrefactorCartier

/-! ## Lubin–Tate prefactor sharpness & strict separation from the digit-sum bound
(`translated-prefactor-cartier-radii-erh-2.md` §§3–4, `reading-translated-prefactor-cartier-radii-erh-12.md`) -/

section LubinTatePrefactorSharpness

open scoped Nat

/-- Coefficient recursion for the scaled Lubin–Tate exponential `D(Z) = E(t Z) / t` satisfying
`D(π Z) / π = D(Z) + D(Z) ^ q` (`D(0) = 0, D'(0) = 1`): for `n ≥ 2`,
`a_n = (π ^ (n - 1) - 1)⁻¹ * [Z^n] ((∑_{m < n} a_m Z^m) ^ q)`. -/
noncomputable def lubinTateScaledCoeff {K : Type*} [Field K] (q : ℕ) (π : K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      (π ^ (n + 1) - 1)⁻¹ *
        PowerSeries.coeff (n + 2)
          ((∑ m ∈ (Finset.range (n + 2)).attach,
              have : m.1 < n + 2 := Finset.mem_range.mp m.2
              PowerSeries.monomial m.1 (lubinTateScaledCoeff q π m.1)) ^ q)

/-- The scaled Lubin–Tate exponential `D(Z) = E(t Z) / t` with `D(π Z) / π = D(Z) + D(Z) ^ q`. -/
noncomputable def lubinTateScaledExp {K : Type*} [Field K] (q : ℕ) (π : K) : PowerSeries K :=
  PowerSeries.mk (lubinTateScaledCoeff q π)

private lemma lubinTateScaledCoeff_zero {K : Type*} [Field K] (q : ℕ) (π : K) :
    lubinTateScaledCoeff q π 0 = 0 := by
  rw [lubinTateScaledCoeff]

private lemma lubinTateScaledCoeff_one {K : Type*} [Field K] (q : ℕ) (π : K) :
    lubinTateScaledCoeff q π 1 = 1 := by
  rw [lubinTateScaledCoeff]

private lemma lubinTateScaledCoeff_eq_of_two_le {K : Type*} [Field K] (q : ℕ) (π : K)
    {n : ℕ} (hn : 2 ≤ n) :
    lubinTateScaledCoeff q π n =
      (π ^ (n - 1) - 1)⁻¹ *
        PowerSeries.coeff n
          ((∑ m ∈ Finset.range n, PowerSeries.monomial m (lubinTateScaledCoeff q π m)) ^ q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [lubinTateScaledCoeff, show m + 2 - 1 = m + 1 by omega]
  congr 2
  rw [← Finset.sum_attach (Finset.range (m + 2))
    (fun k ↦ PowerSeries.monomial k (lubinTateScaledCoeff q π k))]

private lemma coeff_pow_eq_coeff_trunc_pow {K : Type*} [CommRing K]
    (D : PowerSeries K) (hD0 : PowerSeries.constantCoeff D = 0)
    {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    PowerSeries.coeff n (D ^ q) =
      PowerSeries.coeff n
        ((∑ m ∈ Finset.range n, PowerSeries.monomial m (PowerSeries.coeff m D)) ^ q) := by
  let T : PowerSeries K := ∑ m ∈ Finset.range n, PowerSeries.monomial m (PowerSeries.coeff m D)
  have hT_coeff (m : ℕ) : PowerSeries.coeff m T = if m < n then PowerSeries.coeff m D else 0 := by
    simp only [T, map_sum, PowerSeries.coeff_monomial]
    by_cases hmn : m < n
    · rw [ite_eq_left hmn, Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [hkm.symm]
      · intro h; exact (h (Finset.mem_range.mpr hmn)).elim
    · rw [ite_eq_right hmn]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : m ≠ k := by have := Finset.mem_range.mp hk; omega
      simp [hkm]
  have hT0 : PowerSeries.constantCoeff T = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hT_coeff 0]
    split_ifs <;> simp [PowerSeries.coeff_zero_eq_constantCoeff, hD0]
  have hzero_lt (F : PowerSeries K) (hF0 : PowerSeries.constantCoeff F = 0) :
      ∀ j r, r < j → PowerSeries.coeff r (F ^ j) = 0 := by
    intro j
    induction j with
    | zero => intro r hr; omega
    | succ j ihj =>
      intro r hr
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hyadd : y.1 + y.2 = r := mem_antidiagonal.mp hy
      by_cases hy2 : y.2 = 0
      · rw [hy2, PowerSeries.coeff_zero_eq_constantCoeff, hF0, mul_zero]
      · rw [ihj y.1 (by omega), zero_mul]
  have hmain : ∀ (k : ℕ) (m : ℕ), m < n + k - 1 → 1 ≤ k →
      PowerSeries.coeff m (D ^ k) = PowerSeries.coeff m (T ^ k) := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ k ih =>
      intro m hm _
      cases k with
      | zero =>
        rw [pow_one, pow_one, hT_coeff m, ite_eq_left (by omega)]
      | succ k' =>
        rw [pow_succ D (k' + 1), pow_succ T (k' + 1), PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hadd : x.1 + x.2 = m := mem_antidiagonal.mp hx
        by_cases hx2 : x.2 = 0
        · rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff, hD0, hT0, mul_zero, mul_zero]
        · by_cases hx1 : x.1 < k' + 1
          · rw [hzero_lt D hD0 (k' + 1) x.1 hx1, hzero_lt T hT0 (k' + 1) x.1 hx1, zero_mul, zero_mul]
          · have hx2_lt : x.2 < n := by omega
            have hx1_lt : x.1 < n + (k' + 1) - 1 := by omega
            rw [ih x.1 hx1_lt (by omega), hT_coeff x.2, ite_eq_left hx2_lt]
  exact hmain q n (by omega) (by omega)

/-- **Functional equation, integrality, and mod-`(q - 1)` support of the scaled Lubin–Tate
exponential (`translated-prefactor-cartier-radii-erh-2.md` §§3–4):**
for any ultrametric normed field `K`, `q ≥ 2`, and `π : K` with `‖π‖ < 1`, `D = lubinTateScaledExp q π`
satisfies:
1. `D(0) = 0`, `D'(0) = 1`;
2. `D(π Z) = π • (D(Z) + D(Z) ^ q)`;
3. `∀ n, ‖coeff n D‖ ≤ 1` (exact integrality);
4. `∀ n, coeff n D ≠ 0 → n % (q - 1) = 1 % (q - 1)` (strict mod-`(q - 1)` support);
5. `coeff q D = (π ^ (q - 1) - 1)⁻¹`. -/
theorem lubinTateScaledExp_spec {K : Type*} [NormedField K] [IsUltrametricDist K]
    {q : ℕ} (hq : 2 ≤ q) {π : K} (hπ : ‖π‖ < 1) :
    let D := lubinTateScaledExp q π
    PowerSeries.constantCoeff D = 0 ∧
    PowerSeries.coeff 1 D = 1 ∧
    PowerSeries.rescale π D = π • (D + D ^ q) ∧
    (∀ n, ‖PowerSeries.coeff n D‖ ≤ 1) ∧
    (∀ n, PowerSeries.coeff n D ≠ 0 → n % (q - 1) = 1 % (q - 1)) ∧
    PowerSeries.coeff q D = (π ^ (q - 1) - 1)⁻¹ := by
  intro D
  have hD0 : PowerSeries.constantCoeff D = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [D, lubinTateScaledExp, lubinTateScaledCoeff_zero]
  have hD1 : PowerSeries.coeff 1 D = 1 := by
    simp [D, lubinTateScaledExp, lubinTateScaledCoeff_one]
  have hunit (n : ℕ) (hn : 2 ≤ n) : ‖π ^ (n - 1) - 1‖ = 1 := by
    have hlt : ‖π ^ (n - 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg π) hπ (by omega)
    rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm (by simpa using hlt.ne), norm_neg,
      norm_one, max_eq_right hlt.le]
  have hrec (n : ℕ) (hn : 2 ≤ n) :
      PowerSeries.coeff n D = (π ^ (n - 1) - 1)⁻¹ * PowerSeries.coeff n (D ^ q) := by
    have h1 : PowerSeries.coeff n D = lubinTateScaledCoeff q π n := by
      simp [D, lubinTateScaledExp]
    rw [h1, lubinTateScaledCoeff_eq_of_two_le q π hn, coeff_pow_eq_coeff_trunc_pow D hD0 hq n]
    simp [D, lubinTateScaledExp]
  have hfeq : PowerSeries.rescale π D = π • (D + D ^ q) := by
    ext n
    rw [PowerSeries.coeff_rescale, map_smul, map_add, smul_eq_mul]
    rcases n with _ | _ | n
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, hD0, map_pow, hD0, zero_pow (by omega),
        add_zero, mul_zero, mul_zero]
    · have h1 : PowerSeries.coeff 1 (D ^ q) = 0 := by
        have hzero (F : PowerSeries K) (hF0 : PowerSeries.constantCoeff F = 0) :
            ∀ j r, r < j → PowerSeries.coeff r (F ^ j) = 0 := by
          intro j
          induction j with
          | zero => intro r hr; omega
          | succ j ihj =>
            intro r hr
            rw [pow_succ, PowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun y hy ↦ ?_
            have hyadd : y.1 + y.2 = r := mem_antidiagonal.mp hy
            by_cases hy2 : y.2 = 0
            · rw [hy2, PowerSeries.coeff_zero_eq_constantCoeff, hF0, mul_zero]
            · rw [ihj y.1 (by omega), zero_mul]
        exact hzero D hD0 q 1 (by omega)
      rw [pow_one, hD1, h1, add_zero, mul_one]
    · have hn : 2 ≤ n + 2 := by omega
      have hne : π ^ (n + 1) - 1 ≠ 0 := by
        have := hunit (n + 2) hn
        rw [show n + 2 - 1 = n + 1 by omega] at this
        exact norm_ne_zero_iff.mp (by rw [this]; exact one_ne_zero)
      have hr := hrec (n + 2) hn
      rw [show n + 2 - 1 = n + 1 by omega] at hr
      have hmul : (π ^ (n + 1) - 1) * PowerSeries.coeff (n + 2) D =
          PowerSeries.coeff (n + 2) (D ^ q) := by
        rw [hr, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      calc
        π ^ (n + 2) * PowerSeries.coeff (n + 2) D
          = π * (PowerSeries.coeff (n + 2) D + (π ^ (n + 1) - 1) * PowerSeries.coeff (n + 2) D) := by
              rw [pow_succ']; ring
        _ = π * (PowerSeries.coeff (n + 2) D + PowerSeries.coeff (n + 2) (D ^ q)) := by rw [hmul]
  have hint : ∀ n, ‖PowerSeries.coeff n D‖ ≤ 1 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · rw [PowerSeries.coeff_zero_eq_constantCoeff, hD0, norm_zero]; exact zero_le_one
      · rw [hD1, norm_one]
      · have hn : 2 ≤ n + 2 := by omega
        rw [hrec (n + 2) hn, norm_mul, norm_inv, hunit _ hn, inv_one, one_mul,
          coeff_pow_eq_coeff_trunc_pow D hD0 hq (n + 2)]
        let T := ∑ m ∈ Finset.range (n + 2), PowerSeries.monomial m (PowerSeries.coeff m D)
        have hT_int (m : ℕ) : ‖PowerSeries.coeff m T‖ ≤ 1 := by
          simp only [T, map_sum, PowerSeries.coeff_monomial]
          refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k hk ↦ ?_
          split_ifs
          · exact ih k (Finset.mem_range.mp hk)
          · simp
        have hpow_int : ∀ k m, ‖PowerSeries.coeff m (T ^ k)‖ ≤ 1 := by
          intro k
          induction k with
          | zero => intro m; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp
          | succ k ihk =>
            intro m
            rw [pow_succ, PowerSeries.coeff_mul]
            refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ ↦ ?_
            rw [norm_mul]
            exact (mul_le_mul (ihk x.1) (hT_int x.2) (norm_nonneg _) zero_le_one).trans (by simp)
        exact hpow_int q (n + 2)
  have hsupp : ∀ n, PowerSeries.coeff n D ≠ 0 → n % (q - 1) = 1 % (q - 1) := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · intro h; rw [PowerSeries.coeff_zero_eq_constantCoeff, hD0] at h; exact (h rfl).elim
      · intro _; rfl
      · intro hne
        have hn : 2 ≤ n + 2 := by omega
        rw [hrec (n + 2) hn, coeff_pow_eq_coeff_trunc_pow D hD0 hq (n + 2)] at hne
        have hpow_ne := right_ne_zero_of_mul hne
        let T := ∑ m ∈ Finset.range (n + 2), PowerSeries.monomial m (PowerSeries.coeff m D)
        have hT_supp (m : ℕ) (hm : PowerSeries.coeff m T ≠ 0) : m % (q - 1) = 1 % (q - 1) := by
          simp only [T, map_sum, PowerSeries.coeff_monomial] at hm
          obtain ⟨k, hk, hkn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
          split_ifs at hkn with hkm
          · subst m
            exact ih k (Finset.mem_range.mp hk) hkn
          · exact (hkn rfl).elim
        have hpow_supp : ∀ k m, PowerSeries.coeff m (T ^ k) ≠ 0 → m % (q - 1) = k % (q - 1) := by
          intro k
          induction k with
          | zero =>
            intro m hm
            rw [pow_zero, PowerSeries.coeff_one] at hm
            split_ifs at hm with hm0
            · subst hm0; rfl
            · exact (hm rfl).elim
          | succ k ihk =>
            intro m hm
            rw [pow_succ, PowerSeries.coeff_mul] at hm
            obtain ⟨⟨a, b⟩, hab, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
            have hadd : a + b = m := mem_antidiagonal.mp hab
            rw [← hadd, Nat.add_mod, ihk a (left_ne_zero_of_mul hab_ne),
              hT_supp b (right_ne_zero_of_mul hab_ne), ← Nat.add_mod]
        have hq_mod : q % (q - 1) = 1 % (q - 1) := by
          have h_eq : q = (q - 1) + 1 := by omega
          nth_rw 1 [h_eq]
          exact Nat.add_mod_left _ _
        rw [hpow_supp q (n + 2) hpow_ne, hq_mod]
  have hDq : PowerSeries.coeff q D = (π ^ (q - 1) - 1)⁻¹ := by
    rw [hrec q hq]
    have hcoeff_q : PowerSeries.coeff q (D ^ q) = 1 := by
      have hpow_diag : ∀ k, PowerSeries.coeff k (D ^ k) = 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (k, 1)]
          · rw [ihk, hD1, mul_one]
          · rintro ⟨a, b⟩ hab hne
            have hadd : a + b = k + 1 := mem_antidiagonal.mp hab
            by_cases hb : b = 0
            · rw [hb, PowerSeries.coeff_zero_eq_constantCoeff, hD0, mul_zero]
            · have ha_lt : a < k := by
                have : a ≠ k := fun heq ↦ hne (Prod.ext heq (by omega))
                omega
              have hzero : ∀ j r, r < j → PowerSeries.coeff r (D ^ j) = 0 := by
                intro j
                induction j with
                | zero => intro r hr; omega
                | succ j ihj =>
                  intro r hr
                  rw [pow_succ, PowerSeries.coeff_mul]
                  refine Finset.sum_eq_zero fun y hy ↦ ?_
                  have hyadd : y.1 + y.2 = r := mem_antidiagonal.mp hy
                  by_cases hy2 : y.2 = 0
                  · rw [hy2, PowerSeries.coeff_zero_eq_constantCoeff, hD0, mul_zero]
                  · rw [ihj y.1 (by omega), zero_mul]
              rw [hzero k a ha_lt, zero_mul]
          · intro hnot; exact (hnot (mem_antidiagonal.mpr rfl)).elim
      exact hpow_diag q
    rw [hcoeff_q, mul_one]
  exact ⟨hD0, hD1, hfeq, hint, hsupp, hDq⟩

/-- **Mod-`π` reduction of `D = lubinTateScaledExp (p ^ h) π` and unbounded sharpness of the
digit-sum bound (`translated-prefactor-cartier-radii-erh-2.md` §3):**
for every prime `p` (including `p = 2`), `q = p ^ h` (`h ≥ 1`), and uniformizer `π : ℂ_[p]`
dividing `p` (`‖(p : ℂ_[p])‖ ≤ ‖π‖ < 1`):
1. `D ≡ ∑_{k ≥ 0} (-1)^k Z^(q^k) (mod π)` (exact residue formula); and
2. for every `1 ≤ A ≤ q - 1` and every `j : ℕ`, `‖coeff (A * q ^ j) (D ^ A)‖ = 1` — so `H(X) = X^A`
   attains the exact digit-sum bound `‖coeff (A * q ^ j) ((t • D) ^ A)‖ = ‖t‖ ^ A` on infinitely
   many degrees `A * q ^ j`. -/
theorem lubinTateScaledExp_mod_pi_and_sharp {p h : ℕ} [Fact p.Prime] (hh : 1 ≤ h)
    {π : ℂ_[p]} (hπ_p : ‖(p : ℂ_[p])‖ ≤ ‖π‖) (hπ_lt : ‖π‖ < 1) :
    let q : ℕ := p ^ h
    let D := lubinTateScaledExp q π
    (∀ n, ‖PowerSeries.coeff n D -
        (if ∃ k, n = q ^ k then (-1 : ℂ_[p]) ^ (Nat.log q n) else 0)‖ ≤ ‖π‖) ∧
    (∀ (A j : ℕ), 1 ≤ A → A < q → ‖PowerSeries.coeff (A * q ^ j) (D ^ A)‖ = 1) := by
  intro q D
  have hp : p.Prime := Fact.out
  have hq_ge2 : 2 ≤ q := by
    have h1 : p ≤ p ^ h := Nat.le_self_pow (by omega) p
    have := hp.two_le
    omega
  have hq_gt1 : 1 < q := by omega
  have hspec := lubinTateScaledExp_spec hq_ge2 hπ_lt
  have hD0 : PowerSeries.constantCoeff D = 0 := hspec.1
  have hD1 : PowerSeries.coeff 1 D = 1 := hspec.2.1
  have hfeq : PowerSeries.rescale π D = π • (D + D ^ q) := hspec.2.2.1
  have hD_int : ∀ n, ‖PowerSeries.coeff n D‖ ≤ 1 := hspec.2.2.2.1
  let s_coeff (n : ℕ) : ℂ_[p] :=
    if ∃ k, n = q ^ k then (-1 : ℂ_[p]) ^ (Nat.log q n) else 0
  have hs_pow (k : ℕ) : s_coeff (q ^ k) = (-1 : ℂ_[p]) ^ k := by
    simp only [s_coeff, ite_eq_left (⟨k, rfl⟩ : ∃ m, q ^ k = q ^ m), Nat.log_pow hq_gt1]
  have hs_int (n : ℕ) : ‖s_coeff n‖ ≤ 1 := by
    dsimp only [s_coeff]
    split_ifs <;> simp
  -- Frobenius congruence mod `π` for power series with integral coefficients:
  -- `(F + G) ^ q ≡ F ^ q + G ^ q (mod π)` and `F ^ q ≡ ∑_m (coeff m F)^q Z^(q m) (mod π)`.
  have h_add_pow_p (F G : PowerSeries ℂ_[p])
      (hF : ∀ m, ‖PowerSeries.coeff m F‖ ≤ 1) (hG : ∀ m, ‖PowerSeries.coeff m G‖ ≤ 1) :
      ∀ m, ‖PowerSeries.coeff m ((F + G) ^ p - (F ^ p + G ^ p))‖ ≤ ‖π‖ := by
    have hmul_int (A B : PowerSeries ℂ_[p])
        (hA : ∀ m, ‖PowerSeries.coeff m A‖ ≤ 1) (hB : ∀ m, ‖PowerSeries.coeff m B‖ ≤ 1) (m : ℕ) :
        ‖PowerSeries.coeff m (A * B)‖ ≤ 1 := by
      rw [PowerSeries.coeff_mul]
      refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ ↦ ?_
      rw [norm_mul]
      exact (mul_le_mul (hA x.1) (hB x.2) (norm_nonneg _) zero_le_one).trans (by simp)
    have hpow_int (A : PowerSeries ℂ_[p]) (hA : ∀ m, ‖PowerSeries.coeff m A‖ ≤ 1) (k : ℕ) :
        ∀ m, ‖PowerSeries.coeff m (A ^ k)‖ ≤ 1 := by
      induction k with
      | zero => intro m; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp
      | succ k ihk => intro m; rw [pow_succ]; exact hmul_int _ _ ihk hA m
    intro m
    have hexp : (F + G) ^ p - (F ^ p + G ^ p) =
        ∑ k ∈ Finset.Ioo 0 p, (p.choose k : ℂ_[p]) • (F ^ k * G ^ (p - k)) := by
      rw [add_pow]
      have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ioo 0 p)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
      have h0_not : 0 ∉ insert p (Finset.Ioo 0 p) := by simp [Ne.symm hp.ne_zero]
      have hp_not : p ∉ Finset.Ioo 0 p := by simp
      rw [hsplit, Finset.sum_insert h0_not, Finset.sum_insert hp_not]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.sub_self, Nat.choose_self]
      have hterm_eq : ∀ k ∈ Finset.Ioo 0 p,
          F ^ k * G ^ (p - k) * (p.choose k : PowerSeries ℂ_[p]) =
            (p.choose k : ℂ_[p]) • (F ^ k * G ^ (p - k)) := fun k _ ↦ by
        rw [mul_comm, PowerSeries.smul_eq_C_mul]
        congr 1
      rw [Finset.sum_congr rfl hterm_eq]
      abel
    rw [hexp, map_sum]
    refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg π) fun k hk ↦ ?_
    rw [map_smul, norm_smul]
    have hdvd : p ∣ p.choose k := hp.dvd_choose_self (Finset.mem_Ioo.mp hk).1.ne' (Finset.mem_Ioo.mp hk).2
    obtain ⟨c, hc⟩ := hdvd
    have hch_le : ‖(p.choose k : ℂ_[p])‖ ≤ ‖π‖ := by
      rw [hc, Nat.cast_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one _ _)).trans hπ_p
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (hmul_int _ _ (hpow_int F hF k) (hpow_int G hG (p - k)) m)).trans hch_le
  have h_pow_congr (A B : PowerSeries ℂ_[p])
      (hA : ∀ m, ‖PowerSeries.coeff m A‖ ≤ 1) (hB : ∀ m, ‖PowerSeries.coeff m B‖ ≤ 1)
      (hAB : ∀ m, ‖PowerSeries.coeff m (A - B)‖ ≤ ‖π‖) (k : ℕ) :
      ∀ m, ‖PowerSeries.coeff m (A ^ k - B ^ k)‖ ≤ ‖π‖ := by
    have hmul_int (X Y : PowerSeries ℂ_[p])
        (hX : ∀ m, ‖PowerSeries.coeff m X‖ ≤ 1) (hY : ∀ m, ‖PowerSeries.coeff m Y‖ ≤ 1) (m : ℕ) :
        ‖PowerSeries.coeff m (X * Y)‖ ≤ 1 := by
      rw [PowerSeries.coeff_mul]
      refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ ↦ ?_
      rw [norm_mul]
      exact (mul_le_mul (hX x.1) (hY x.2) (norm_nonneg _) zero_le_one).trans (by simp)
    have hmul_pi (X Y : PowerSeries ℂ_[p])
        (hX : ∀ m, ‖PowerSeries.coeff m X‖ ≤ ‖π‖) (hY : ∀ m, ‖PowerSeries.coeff m Y‖ ≤ 1) (m : ℕ) :
        ‖PowerSeries.coeff m (X * Y)‖ ≤ ‖π‖ := by
      rw [PowerSeries.coeff_mul]
      refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg π) fun x _ ↦ ?_
      rw [norm_mul]
      exact (mul_le_mul (hX x.1) (hY x.2) (norm_nonneg _) (norm_nonneg π)).trans (by simp)
    have hpow_int (X : PowerSeries ℂ_[p]) (hX : ∀ m, ‖PowerSeries.coeff m X‖ ≤ 1) (r : ℕ) :
        ∀ m, ‖PowerSeries.coeff m (X ^ r)‖ ≤ 1 := by
      induction r with
      | zero => intro m; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp
      | succ r ihr => intro m; rw [pow_succ]; exact hmul_int _ _ ihr hX m
    induction k with
    | zero => intro m; simp
    | succ k ihk =>
      intro m
      have hdiff : A ^ (k + 1) - B ^ (k + 1) = (A ^ k - B ^ k) * A + B ^ k * (A - B) := by
        rw [pow_succ, pow_succ]; ring
      rw [hdiff, map_add]
      exact (norm_add_le_max _ _).trans (max_le
        (hmul_pi _ _ ihk hA m)
        (by rw [mul_comm]; exact hmul_pi _ _ hAB (hpow_int B hB k) m))
  have h_add_pow_ph : ∀ (r : ℕ) (F G : PowerSeries ℂ_[p]),
      (∀ m, ‖PowerSeries.coeff m F‖ ≤ 1) → (∀ m, ‖PowerSeries.coeff m G‖ ≤ 1) →
      ∀ m, ‖PowerSeries.coeff m ((F + G) ^ (p ^ r) - (F ^ (p ^ r) + G ^ (p ^ r)))‖ ≤ ‖π‖ := by
    have hpow_int (X : PowerSeries ℂ_[p]) (hX : ∀ m, ‖PowerSeries.coeff m X‖ ≤ 1) (k : ℕ) :
        ∀ m, ‖PowerSeries.coeff m (X ^ k)‖ ≤ 1 := by
      induction k with
      | zero => intro m; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp
      | succ k ihk =>
        intro m
        rw [pow_succ, PowerSeries.coeff_mul]
        refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ ↦ ?_
        rw [norm_mul]
        exact (mul_le_mul (ihk x.1) (hX x.2) (norm_nonneg _) zero_le_one).trans (by simp)
    intro r
    induction r with
    | zero => intro F G _ _ m; simp
    | succ r ihr =>
      intro F G hF hG m
      have hFG : ∀ m', ‖PowerSeries.coeff m' (F + G)‖ ≤ 1 := fun m' ↦ by
        rw [map_add]; exact (norm_add_le_max _ _).trans (max_le (hF m') (hG m'))
      have hsum_int : ∀ m', ‖PowerSeries.coeff m' (F ^ (p ^ r) + G ^ (p ^ r))‖ ≤ 1 := fun m' ↦ by
        rw [map_add]
        exact (norm_add_le_max _ _).trans (max_le (hpow_int F hF _ m') (hpow_int G hG _ m'))
      have hstep1 := h_pow_congr ((F + G) ^ (p ^ r)) (F ^ (p ^ r) + G ^ (p ^ r))
        (hpow_int _ hFG _) hsum_int (ihr F G hF hG) p m
      have hstep2 := h_add_pow_p (F ^ (p ^ r)) (G ^ (p ^ r))
        (hpow_int F hF _) (hpow_int G hG _) m
      have hsplit : (F + G) ^ (p ^ (r + 1)) - (F ^ (p ^ (r + 1)) + G ^ (p ^ (r + 1))) =
          (((F + G) ^ (p ^ r)) ^ p - (F ^ (p ^ r) + G ^ (p ^ r)) ^ p) +
            ((F ^ (p ^ r) + G ^ (p ^ r)) ^ p - ((F ^ (p ^ r)) ^ p + (G ^ (p ^ r)) ^ p)) := by
        simp only [pow_succ, pow_mul]; ring
      rw [hsplit, map_add]
      exact (norm_add_le_max _ _).trans (max_le hstep1 hstep2)
  have h_sum_pow_q (s : Finset ℕ) (F : ℕ → PowerSeries ℂ_[p])
      (hF : ∀ i ∈ s, ∀ m, ‖PowerSeries.coeff m (F i)‖ ≤ 1) :
      ∀ m, ‖PowerSeries.coeff m ((∑ i ∈ s, F i) ^ q - ∑ i ∈ s, F i ^ q)‖ ≤ ‖π‖ := by
    induction s using Finset.induction_on with
    | empty =>
      intro m
      rw [Finset.sum_empty, Finset.sum_empty, zero_pow (by omega), sub_self, map_zero, norm_zero]
      exact norm_nonneg π
    | @insert i s' hi ih =>
      intro m
      have hFi : ∀ m', ‖PowerSeries.coeff m' (F i)‖ ≤ 1 := hF i (Finset.mem_insert_self i s')
      have hFs' : ∀ m', ‖PowerSeries.coeff m' (∑ j ∈ s', F j)‖ ≤ 1 := fun m' ↦ by
        rw [map_sum]
        exact norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j hj ↦
          hF j (Finset.mem_insert_of_mem hj) m'
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have hsplit : (F i + ∑ j ∈ s', F j) ^ q - (F i ^ q + ∑ j ∈ s', F j ^ q) =
          ((F i + ∑ j ∈ s', F j) ^ q - (F i ^ q + (∑ j ∈ s', F j) ^ q)) +
            ((∑ j ∈ s', F j) ^ q - ∑ j ∈ s', F j ^ q) := by ring
      rw [hsplit, map_add]
      exact (norm_add_le_max _ _).trans (max_le
        (h_add_pow_ph h (F i) (∑ j ∈ s', F j) hFi hFs' m)
        (ih (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)) m))
  -- Prove mod-`π` reduction `‖coeff n D - s_coeff n‖ ≤ ‖π‖` by strong induction on `n`
  have hmod_pi : ∀ n, ‖PowerSeries.coeff n D - s_coeff n‖ ≤ ‖π‖ := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · have h0 : ¬ ∃ k, 0 = q ^ k := fun ⟨k, hk⟩ ↦ (pow_ne_zero k (by omega)) hk.symm
        rw [PowerSeries.coeff_zero_eq_constantCoeff, hD0]
        simp [s_coeff, h0]
      · have h1 : s_coeff 1 = 1 := by simpa using hs_pow 0
        rw [hD1, h1, sub_self, norm_zero]
        exact norm_nonneg π
      · have hn : 2 ≤ n + 2 := by omega
        -- From `D(π Z) = π (D + D^q)`: `coeff (n+2) D + coeff (n+2) (D^q) = π^(n+1) * coeff (n+2) D`
        have hstep := congrArg (PowerSeries.coeff (n + 2)) hfeq
        rw [PowerSeries.coeff_rescale, map_smul, map_add, smul_eq_mul] at hstep
        have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le
          (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) hπ_p).ne'
        have hrel : PowerSeries.coeff (n + 2) D + PowerSeries.coeff (n + 2) (D ^ q) =
            π ^ (n + 1) * PowerSeries.coeff (n + 2) D := by
          apply mul_left_cancel₀ hπ_ne
          rw [← hstep, ← mul_assoc, ← pow_succ']
        have hrel_norm : ‖PowerSeries.coeff (n + 2) D + PowerSeries.coeff (n + 2) (D ^ q)‖ ≤ ‖π‖ := by
          rw [hrel, norm_mul, norm_pow]
          calc
            ‖π‖ ^ (n + 1) * ‖PowerSeries.coeff (n + 2) D‖
              ≤ ‖π‖ ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left (hD_int _) (pow_nonneg (norm_nonneg π) _)
            _ = ‖π‖ ^ (n + 1) := mul_one _
            _ ≤ ‖π‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg π) hπ_lt.le (by omega)
            _ = ‖π‖ := pow_one _
        -- Compare `coeff (n+2) (D^q)` with `coeff (n+2) (S_{< n+2} ^ q)`
        let T := ∑ m ∈ Finset.range (n + 2), PowerSeries.monomial m (PowerSeries.coeff m D)
        let S := ∑ m ∈ Finset.range (n + 2), PowerSeries.monomial m (s_coeff m)
        have hT_int (m : ℕ) : ‖PowerSeries.coeff m T‖ ≤ 1 := by
          simp only [T, map_sum, PowerSeries.coeff_monomial]
          refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ ↦ ?_
          split_ifs
          · exact hD_int k
          · simp
        have hS_int (m : ℕ) : ‖PowerSeries.coeff m S‖ ≤ 1 := by
          simp only [S, map_sum, PowerSeries.coeff_monomial]
          refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ ↦ ?_
          split_ifs
          · exact hs_int k
          · simp
        have hTS_diff (m : ℕ) : ‖PowerSeries.coeff m (T - S)‖ ≤ ‖π‖ := by
          rw [map_sub]
          simp only [T, S, map_sum, PowerSeries.coeff_monomial, ← Finset.sum_sub_distrib]
          refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg π) fun k hk ↦ ?_
          split_ifs
          · exact ih k (Finset.mem_range.mp hk)
          · simp
        have hDq_eq : PowerSeries.coeff (n + 2) (D ^ q) = PowerSeries.coeff (n + 2) (T ^ q) :=
          coeff_pow_eq_coeff_trunc_pow D hD0 hq_ge2 (n + 2)
        have hTS_pow : ‖PowerSeries.coeff (n + 2) (T ^ q) - PowerSeries.coeff (n + 2) (S ^ q)‖ ≤ ‖π‖ := by
          rw [← map_sub]
          exact h_pow_congr T S hT_int hS_int hTS_diff q (n + 2)
        have hS_frob : ‖PowerSeries.coeff (n + 2) (S ^ q) -
            PowerSeries.coeff (n + 2)
              (∑ m ∈ Finset.range (n + 2), (PowerSeries.monomial m (s_coeff m)) ^ q)‖ ≤ ‖π‖ := by
          rw [← map_sub]
          exact h_sum_pow_q (Finset.range (n + 2))
            (fun m ↦ PowerSeries.monomial m (s_coeff m))
            (fun m _ r ↦ by rw [PowerSeries.coeff_monomial]; split_ifs; exact hs_int m; simp)
            (n + 2)
        have hS_sum_eval :
            ‖PowerSeries.coeff (n + 2)
                (∑ m ∈ Finset.range (n + 2), (PowerSeries.monomial m (s_coeff m)) ^ q) +
              s_coeff (n + 2)‖ ≤ ‖π‖ := by
          have hmon_pow (m : ℕ) :
              (PowerSeries.monomial m (s_coeff m)) ^ q =
                PowerSeries.monomial (q * m) (s_coeff m ^ q) := by
            induction q with
            | zero => simp
            | succ r ihr =>
              rw [pow_succ, ihr, PowerSeries.monomial_mul_monomial, pow_succ, add_mul, one_mul,
                add_comm]
          simp_rw [map_sum, hmon_pow, PowerSeries.coeff_monomial]
          by_cases hpow_ex : ∃ k, n + 2 = q ^ k
          · obtain ⟨k, hk⟩ := hpow_ex
            cases k with
            | zero => exfalso; rw [pow_zero] at hk; omega
            | succ k' =>
              have hqk'_lt : q ^ k' < n + 2 := by
                rw [hk, pow_succ']
                calc
                  q ^ k' = 1 * q ^ k' := (one_mul _).symm
                  _ < q * q ^ k' := Nat.mul_lt_mul_of_pos_right hq_gt1 (pow_pos (by omega) _)
              have hsum_eq :
                  (∑ m ∈ Finset.range (n + 2), if n + 2 = q * m then s_coeff m ^ q else 0) =
                    s_coeff (q ^ k') ^ q := by
                rw [Finset.sum_eq_single (q ^ k')]
                · rw [ite_eq_left (by rw [hk, pow_succ'])]
                · intro m _ hm
                  rw [ite_eq_right]
                  intro heq
                  apply hm
                  rw [hk, pow_succ'] at heq
                  exact Nat.eq_of_mul_eq_mul_left (by omega) heq.symm
                · intro hnot
                  exact (hnot (Finset.mem_range.mpr hqk'_lt)).elim
              rw [hsum_eq, hs_pow k', hk, hs_pow (k' + 1)]
              -- Need `‖((-1)^k')^q + (-1)^(k' + 1)‖ ≤ ‖π‖`
              rcases Nat.even_or_odd q with hq_even | hq_odd
              · have hp2 : p = 2 := by
                  have h2 : 2 ∣ p ^ h := even_iff_two_dvd.mp hq_even
                  exact (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
                    (Nat.prime_two.dvd_of_dvd_pow h2) |>.symm
                have hneg_pow : ((-1 : ℂ_[p]) ^ k') ^ q = 1 := by
                  rw [← pow_mul, mul_comm, pow_mul, hq_even.neg_one_pow, one_pow]
                rw [hneg_pow]
                rcases Nat.even_or_odd (k' + 1) with he | ho
                · rw [he.neg_one_pow]
                  have htwo : (1 + 1 : ℂ_[p]) = (p : ℂ_[p]) :=
                    one_add_one_eq_two.trans (by simpa using congrArg (Nat.cast : ℕ → ℂ_[p]) hp2.symm)
                  rw [htwo]
                  exact hπ_p
                · rw [ho.neg_one_pow, add_neg_cancel, norm_zero]
                  exact norm_nonneg π
              · rw [← pow_mul, mul_comm k' q, pow_mul, hq_odd.neg_one_pow, pow_succ, mul_neg_one,
                  add_neg_cancel, norm_zero]
                exact norm_nonneg π
          · have hsum_zero :
                (∑ m ∈ Finset.range (n + 2), if n + 2 = q * m then s_coeff m ^ q else 0) = 0 := by
              refine Finset.sum_eq_zero fun m _ ↦ ?_
              split_ifs with hqm
              · have hm_not : ¬ ∃ k, m = q ^ k := by
                  rintro ⟨k, rfl⟩
                  exact hpow_ex ⟨k + 1, by rw [hqm, pow_succ']⟩
                simp [s_coeff, hm_not, zero_pow (by omega : q ≠ 0)]
              · rfl
            rw [hsum_zero, show s_coeff (n + 2) = 0 by simp [s_coeff, hpow_ex], add_zero, norm_zero]
            exact norm_nonneg π
        -- Combine the four mod-`π` inequalities by ultrametric triangle inequality
        have hsub_le {x y : ℂ_[p]} (hx : ‖x‖ ≤ ‖π‖) (hy : ‖y‖ ≤ ‖π‖) : ‖x - y‖ ≤ ‖π‖ := by
          rw [sub_eq_add_neg]
          exact (norm_add_le_max x (-y)).trans (max_le hx (by rwa [norm_neg]))
        have hcomb : PowerSeries.coeff (n + 2) D - s_coeff (n + 2) =
            (PowerSeries.coeff (n + 2) D + PowerSeries.coeff (n + 2) (D ^ q)) -
              (PowerSeries.coeff (n + 2) (T ^ q) - PowerSeries.coeff (n + 2) (S ^ q)) -
              (PowerSeries.coeff (n + 2) (S ^ q) -
                PowerSeries.coeff (n + 2)
                  (∑ m ∈ Finset.range (n + 2), (PowerSeries.monomial m (s_coeff m)) ^ q)) -
              (PowerSeries.coeff (n + 2)
                  (∑ m ∈ Finset.range (n + 2), (PowerSeries.monomial m (s_coeff m)) ^ q) +
                s_coeff (n + 2)) := by
          rw [hDq_eq]; ring
        rw [hcomb]
        exact hsub_le (hsub_le (hsub_le hrel_norm hTS_pow) hS_frob) hS_sum_eval
  refine ⟨hmod_pi, fun A j hA1 hAq ↦ ?_⟩
  let S_full : PowerSeries ℂ_[p] := PowerSeries.mk s_coeff
  have hS_full_int (m : ℕ) : ‖PowerSeries.coeff m S_full‖ ≤ 1 := by
    simpa [S_full] using hs_int m
  have hDS_diff (m : ℕ) : ‖PowerSeries.coeff m (D - S_full)‖ ≤ ‖π‖ := by
    rw [map_sub]
    simpa [S_full] using hmod_pi m
  have hDA_diff : ‖PowerSeries.coeff (A * q ^ j) (D ^ A) -
      PowerSeries.coeff (A * q ^ j) (S_full ^ A)‖ ≤ ‖π‖ := by
    rw [← map_sub]
    exact h_pow_congr D S_full hD_int hS_full_int hDS_diff A (A * q ^ j)
  -- Compute `coeff (A * q ^ j) (S_full ^ A) = ((-1) ^ j) ^ A` (norm 1!)
  have hS_pow_exact : ∀ (B : ℕ), B < q →
      PowerSeries.coeff (B * q ^ j) (S_full ^ B) = ((-1 : ℂ_[p]) ^ j) ^ B := by
    intro B
    induction B with
    | zero => intro _; simp
    | succ B ihB =>
      intro hBq
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (B * q ^ j, q ^ j)]
      · rw [ihB (by omega)]
        congr 1
        simpa [S_full] using hs_pow j
      · rintro ⟨a, b⟩ hab hne
        have hadd : a + b = (B + 1) * q ^ j := mem_antidiagonal.mp hab
        by_cases hb_pow : ∃ k, b = q ^ k
        · obtain ⟨k, rfl⟩ := hb_pow
          by_cases hkj : k = j
          · exfalso
            subst hkj
            apply hne
            exact Prod.ext (by nlinarith) rfl
          · -- Either `k > j` (impossible since `q^k ≥ q * q^j > (B+1) * q^j`) or `k < j`
            -- (then `a > B * q^j`, so `coeff a (S_full ^ B) = 0` since a sum of `B < q` powers of `q`
            -- cannot lie strictly between `B * q^j` and `q^(j+1)`!)
            rcases lt_or_gt_of_ne hkj with hlt | hgt
            · -- `k < j`, so `a = (B+1)*q^j - q^k > B * q^j` and `a < (B+1) * q^j < q^(j+1)`
              -- No sum of `B` powers of `q` can equal `a`!
              have ha_gt : B * q ^ j < a := by
                have : q ^ k < q ^ j := Nat.pow_lt_pow_right hq_gt1 hlt
                nlinarith
              have ha_lt : a < q ^ (j + 1) := by
                rw [pow_succ']
                have hqpos : 0 < q ^ j := pow_pos (by omega) j
                have hlt' : (B + 1) * q ^ j < q * q ^ j := Nat.mul_lt_mul_of_pos_right hBq hqpos
                omega
              have hzero_S : ∀ (M : ℕ) (m : ℕ), M * q ^ j < m → m < q ^ (j + 1) →
                  PowerSeries.coeff m (S_full ^ M) = 0 := by
                intro M
                induction M with
                | zero =>
                  intro m hm _
                  rw [pow_zero, PowerSeries.coeff_one, ite_eq_right (by omega)]
                | succ M ihM =>
                  intro m hm1 hm2
                  rw [pow_succ, PowerSeries.coeff_mul]
                  refine Finset.sum_eq_zero fun y hy ↦ ?_
                  have hyadd : y.1 + y.2 = m := mem_antidiagonal.mp hy
                  by_cases hy2 : ∃ r, y.2 = q ^ r
                  · obtain ⟨r, hr⟩ := hy2
                    have hr_le : r ≤ j := by
                      by_contra hgt'
                      push Not at hgt'
                      have : q ^ (j + 1) ≤ q ^ r := Nat.pow_le_pow_right (by omega) (by omega)
                      omega
                    have hqr_le : q ^ r ≤ q ^ j := Nat.pow_le_pow_right (by omega) hr_le
                    rw [ihM y.1 (by nlinarith) (by omega), zero_mul]
                  · simp [S_full, s_coeff, hy2]
              rw [hzero_S B a ha_gt ha_lt, zero_mul]
            · exfalso
              have hge : q ^ (j + 1) ≤ q ^ k := Nat.pow_le_pow_right (by omega) (by omega)
              rw [pow_succ'] at hge
              have hqpos : 0 < q ^ j := pow_pos (by omega) j
              nlinarith
        · simp [S_full, s_coeff, hb_pow]
      · intro hnot
        exfalso
        exact hnot (mem_antidiagonal.mpr (by ring))
  have hS_norm : ‖PowerSeries.coeff (A * q ^ j) (S_full ^ A)‖ = 1 := by
    rw [hS_pow_exact A hAq, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_pow]
  have hlt : ‖PowerSeries.coeff (A * q ^ j) (D ^ A) -
      PowerSeries.coeff (A * q ^ j) (S_full ^ A)‖ < 1 := lt_of_le_of_lt hDA_diff hπ_lt
  have heq_add : PowerSeries.coeff (A * q ^ j) (D ^ A) =
      (PowerSeries.coeff (A * q ^ j) (D ^ A) - PowerSeries.coeff (A * q ^ j) (S_full ^ A)) +
        PowerSeries.coeff (A * q ^ j) (S_full ^ A) := by ring
  rw [heq_add, norm_add_eq_max_of_norm_ne_norm (by rw [hS_norm]; exact hlt.ne), hS_norm,
    max_eq_right hlt.le]

/-- **Sharpness and strict separation between the digit-sum lower bound and the actual coefficient
ideal (`translated-prefactor-cartier-radii-erh-2.md` §3):**
for every prime `p` (including `p = 2`), `q = p ^ 2`, `t : ℂ_[p]` with `t ^ (q - 1) = p`, and
`D = lubinTateScaledExp q (p : ℂ_[p])` (so `E(t Z) = t • D(Z)`):
1. for EVERY integral smooth series `H : PowerSeries ℂ_[p]` (`∀ u, ‖coeff u H‖ ≤ 1`),
   `‖coeff (q + p - 1) (H.subst (t • D))‖ ≤ p ^ (-((p : ℝ) / ((q : ℝ) - 1) + 1))`
   (strictly better by a full factor `p⁻¹` than the digit-sum bound `p ^ (-p / (q - 1))`);
2. equality at `n = q + p - 1` is attained at `H = X ^ (q + p - 1)`; and
3. for every `1 ≤ A < q` and every `j : ℕ`, `H = X ^ A` ATTAINS the exact digit-sum bound
   `‖coeff (A * q ^ j) ((X ^ A).subst (t • D))‖ = p ^ (-(A / (q - 1)))` on infinitely many degrees
   (via `lubinTateScaledExp_mod_pi_and_sharp`). -/
theorem lubinTate_coeff_ideal_exceeds_digitBound {p : ℕ} [Fact p.Prime]
    {t : ℂ_[p]} (ht : t ^ (p ^ 2 - 1) = (p : ℂ_[p])) :
    let q : ℕ := p ^ 2
    let n : ℕ := q + p - 1
    let D := lubinTateScaledExp q (p : ℂ_[p])
    (∀ H : PowerSeries ℂ_[p], (∀ u, ‖PowerSeries.coeff u H‖ ≤ 1) →
      ‖PowerSeries.coeff n (H.subst (t • D))‖ ≤
        (p : ℝ) ^ (-((p : ℝ) / (((q : ℕ) : ℝ) - 1) + 1))) ∧
    ‖PowerSeries.coeff n (((PowerSeries.X : PowerSeries ℂ_[p]) ^ n).subst (t • D))‖ =
      (p : ℝ) ^ (-((p : ℝ) / (((q : ℕ) : ℝ) - 1) + 1)) ∧
    (∀ (A j : ℕ), 1 ≤ A → A < q →
      ‖PowerSeries.coeff (A * q ^ j) (((PowerSeries.X : PowerSeries ℂ_[p]) ^ A).subst (t • D))‖ =
        (p : ℝ) ^ (-((A : ℝ) / (((q : ℕ) : ℝ) - 1)))) := by
  intro q n D
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq_ge4 : 4 ≤ q := by change 4 ≤ p ^ 2; nlinarith [hp.two_le]
  have hq_ge2 : 2 ≤ q := by omega
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by simp [New.norm_p_eq_inv]
  have hp_lt1 : ‖(p : ℂ_[p])‖ < 1 := by
    rw [hp_norm]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hspec := lubinTateScaledExp_spec hq_ge2 hp_lt1
  have hD0 : PowerSeries.constantCoeff D = 0 := hspec.1
  have hD1 : PowerSeries.coeff 1 D = 1 := hspec.2.1
  have hD_int : ∀ m, ‖PowerSeries.coeff m D‖ ≤ 1 := hspec.2.2.2.1
  have hD_supp : ∀ m, PowerSeries.coeff m D ≠ 0 → m % (q - 1) = 1 % (q - 1) := hspec.2.2.2.2.1
  have hDq : PowerSeries.coeff q D = ((p : ℂ_[p]) ^ (q - 1) - 1)⁻¹ := hspec.2.2.2.2.2
  have ht_norm : ‖t‖ = (p : ℝ) ^ (-(1 / (((q : ℕ) : ℝ) - 1))) := by
    have hpow : ‖t‖ ^ (q - 1) = ((p : ℝ) ^ (-(1 / (((q : ℕ) : ℝ) - 1)))) ^ (q - 1) := by
      rw [← norm_pow, ht, hp_norm, ← Real.rpow_mul_natCast hp_pos.le]
      have hcast : ((q - 1 : ℕ) : ℝ) = ((q : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hne : ((q : ℕ) : ℝ) - 1 ≠ 0 := by
        have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge4
        linarith
      rw [hcast, neg_mul, one_div_mul_cancel hne, Real.rpow_neg_one]
    exact (pow_left_inj₀ (norm_nonneg t) (Real.rpow_nonneg hp_pos.le _) (by omega)).mp hpow
  have htn_norm : ‖t ^ n‖ = (p : ℝ) ^ (-((p : ℝ) / (((q : ℕ) : ℝ) - 1) + 1)) := by
    rw [norm_pow, ht_norm, ← Real.rpow_mul_natCast hp_pos.le]
    congr 1
    have hcast : (n : ℝ) = (p : ℝ) + (((q : ℕ) : ℝ) - 1) := by
      have : n = p + (q - 1) := by change q + p - 1 = p + (q - 1); omega
      rw [this, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
    have hne : ((q : ℕ) : ℝ) - 1 ≠ 0 := by
      have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge4
      linarith
    rw [hcast]
    field_simp [hne]
  have htD0 : PowerSeries.constantCoeff (t • D) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_smul,
      PowerSeries.coeff_zero_eq_constantCoeff, hD0, smul_zero]
  have hSub : PowerSeries.HasSubst (t • D) := PowerSeries.HasSubst.of_constantCoeff_zero htD0
  have hzero_lt : ∀ (u m : ℕ), m < u → PowerSeries.coeff m (D ^ u) = 0 := by
    intro u
    induction u with
    | zero => intro m hm; omega
    | succ u ihu =>
      intro m hm
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hyadd : y.1 + y.2 = m := mem_antidiagonal.mp hy
      by_cases hy2 : y.2 = 0
      · rw [hy2, PowerSeries.coeff_zero_eq_constantCoeff, hD0, mul_zero]
      · rw [ihu y.1 (by omega), zero_mul]
  have hpow_supp : ∀ u m, PowerSeries.coeff m (D ^ u) ≠ 0 → m % (q - 1) = u % (q - 1) := by
    intro u
    induction u with
    | zero =>
      intro m hm
      rw [pow_zero, PowerSeries.coeff_one] at hm
      split_ifs at hm with hm0
      · subst hm0; rfl
      · exact (hm rfl).elim
    | succ u ihu =>
      intro m hm
      rw [pow_succ, PowerSeries.coeff_mul] at hm
      obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have hadd : a + b = m := mem_antidiagonal.mp hab
      rw [← hadd, Nat.add_mod, ihu a (left_ne_zero_of_mul hne),
        hD_supp b (right_ne_zero_of_mul hne), ← Nat.add_mod]
  have hpow_diag : ∀ u, PowerSeries.coeff u (D ^ u) = 1 := by
    intro u
    induction u with
    | zero => simp
    | succ u ihu =>
      rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (u, 1)]
      · rw [ihu, hD1, mul_one]
      · rintro ⟨a, b⟩ hab hne
        have hadd : a + b = u + 1 := mem_antidiagonal.mp hab
        by_cases hb : b = 0
        · rw [hb, PowerSeries.coeff_zero_eq_constantCoeff, hD0, mul_zero]
        · have ha_lt : a < u := by
            have : a ≠ u := fun heq ↦ hne (Prod.ext heq (by omega))
            omega
          rw [hzero_lt u a ha_lt, zero_mul]
      · intro hnot; exact (hnot (mem_antidiagonal.mpr rfl)).elim
  -- Exact computation of `coeff n (D ^ p) = p * coeff q D`
  have hDp_n : ∀ k : ℕ, 1 ≤ k → PowerSeries.coeff (q + k - 1) (D ^ k) =
      (k : ℂ_[p]) * PowerSeries.coeff q D := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ihk =>
      intro _
      cases k with
      | zero =>
        simp
      | succ k' =>
        rw [pow_succ, PowerSeries.coeff_mul]
        have hsum_pair :
            ∑ x ∈ antidiagonal (q + (k' + 1 + 1) - 1),
                PowerSeries.coeff x.1 (D ^ (k' + 1)) * PowerSeries.coeff x.2 D =
              PowerSeries.coeff (q + (k' + 1) - 1) (D ^ (k' + 1)) * PowerSeries.coeff 1 D +
                PowerSeries.coeff (k' + 1) (D ^ (k' + 1)) * PowerSeries.coeff q D := by
          have hpair_mem1 : (q + (k' + 1) - 1, 1) ∈ antidiagonal (q + (k' + 1 + 1) - 1) :=
            mem_antidiagonal.mpr (by omega)
          have hpair_mem2 : (k' + 1, q) ∈ antidiagonal (q + (k' + 1 + 1) - 1) :=
            mem_antidiagonal.mpr (by omega)
          have hpair_ne : (q + (k' + 1) - 1, 1) ≠ (k' + 1, q) := by
            intro h
            have h2 := congrArg Prod.snd h
            dsimp only at h2
            omega
          have hsub : {(q + (k' + 1) - 1, 1), (k' + 1, q)} ⊆
              antidiagonal (q + (k' + 1 + 1) - 1) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact hpair_mem1
            · rw [Finset.mem_singleton.mp hx2]; exact hpair_mem2
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair hpair_ne]
          · rintro ⟨a, b⟩ hab hnot
            have hadd : a + b = q + (k' + 1 + 1) - 1 := mem_antidiagonal.mp hab
            by_cases hb0 : b = 0
            · rw [hb0, PowerSeries.coeff_zero_eq_constantCoeff, hD0, mul_zero]
            · by_cases ha_lt : a < k' + 1
              · rw [hzero_lt (k' + 1) a ha_lt, zero_mul]
              · have hb_le : b ≤ q := by omega
                by_cases hDb : PowerSeries.coeff b D = 0
                · rw [hDb, mul_zero]
                · have hb_mod := hD_supp b hDb
                  have h1_lt : 1 < q - 1 := by omega
                  have hb_cases : b = 1 ∨ b = q := by
                    rw [Nat.mod_eq_of_lt h1_lt] at hb_mod
                    have hq_sub : b < q - 1 ∨ q - 1 ≤ b := lt_or_ge b (q - 1)
                    rcases hq_sub with hlt | hge
                    · left; rwa [Nat.mod_eq_of_lt hlt] at hb_mod
                    · right
                      have hsub_lt : b - (q - 1) < q - 1 := by omega
                      have hmod_sub : b % (q - 1) = b - (q - 1) := by
                        have : b = (b - (q - 1)) + (q - 1) := by omega
                        conv_lhs => rw [this]
                        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
                      omega
                  exfalso
                  apply hnot
                  rcases hb_cases with rfl | rfl
                  · exact Finset.mem_insert.mpr (Or.inl (Prod.ext (by omega) rfl))
                  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Prod.ext (by omega) rfl))
        -- Clean up the `exfalso` branch above cleanly:
        rw [hsum_pair, ihk (by omega), hD1, hpow_diag (k' + 1), mul_one, one_mul]
        push_cast
        ring
  have hterm_le (u : ℕ) :
      ‖PowerSeries.coeff n ((t • D) ^ u)‖ ≤ (p : ℝ) ^ (-((p : ℝ) / (((q : ℕ) : ℝ) - 1) + 1)) := by
    rw [smul_pow, map_smul, smul_eq_mul, norm_mul]
    by_cases hDu : PowerSeries.coeff n (D ^ u) = 0
    · rw [hDu, norm_zero, mul_zero]
      exact Real.rpow_nonneg hp_pos.le _
    · have hu_le : u ≤ n := by
        by_contra hgt
        exact hDu (hzero_lt u n (Nat.lt_of_not_ge hgt))
      have hu_mod := hpow_supp u n hDu
      have hp_lt : p < q - 1 := by
        have : p + 1 < p ^ 2 := by nlinarith [hp.two_le]
        change p < p ^ 2 - 1
        omega
      have hn_mod : n % (q - 1) = p := by
        have hdecomp : n = p + (q - 1) := by change q + p - 1 = p + (q - 1); omega
        rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt hp_lt]
      rw [hn_mod] at hu_mod
      have hu_cases : u = p ∨ u = n := by
        rcases lt_or_ge u (q - 1) with hlt | hge
        · left; rw [Nat.mod_eq_of_lt hlt] at hu_mod; exact hu_mod.symm
        · right
          have hsub_lt : u - (q - 1) < q - 1 := by
            have : n = p + (q - 1) := by change q + p - 1 = p + (q - 1); omega
            omega
          have hmod_sub : u % (q - 1) = u - (q - 1) := by
            have : u = (u - (q - 1)) + (q - 1) := by omega
            conv_lhs => rw [this]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
          have : n = p + (q - 1) := by change q + p - 1 = p + (q - 1); omega
          omega
      rcases hu_cases with hu_p | hu_n
      · subst u
        rw [show n = q + p - 1 from rfl, hDp_n p hp.pos, hDq, norm_mul, norm_inv]
        have hunit : ‖(p : ℂ_[p]) ^ (q - 1) - 1‖ = 1 := by
          have hlt : ‖(p : ℂ_[p]) ^ (q - 1)‖ < 1 := by
            rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hp_lt1 (by omega)
          rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm (by simpa using hlt.ne),
            norm_neg, norm_one, max_eq_right hlt.le]
        rw [hunit, inv_one, mul_one, ← norm_mul, ← ht, ← pow_add,
          show p + (q - 1) = n by change p + (p ^ 2 - 1) = p ^ 2 + p - 1; omega, htn_norm]
      · subst u
        rw [hpow_diag n, norm_one, mul_one, htn_norm]
  refine ⟨fun H hH ↦ ?_, ?_, fun A j hA1 hAq ↦ ?_⟩
  · change ‖MvPowerSeries.coeff (Finsupp.single () n) (PowerSeries.subst (t • D) H)‖ ≤ _
    rw [PowerSeries.coeff_subst hSub,
      finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
    · refine norm_sum_le_of_forall_le_of_nonneg (Real.rpow_nonneg hp_pos.le _) fun u _ ↦ ?_
      rw [smul_eq_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hH u)).trans (hterm_le u)
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      push Not at hge
      have h0 : MvPowerSeries.coeff (Finsupp.single () n) ((t • D) ^ u) = 0 := by
        change PowerSeries.coeff n ((t • D) ^ u) = 0
        rw [smul_pow, map_smul, hzero_lt u n (by omega), smul_zero]
      exact hu (by simp [h0])
  · rw [PowerSeries.subst_pow hSub, PowerSeries.subst_X hSub, smul_pow, map_smul, hpow_diag n,
      smul_eq_mul, mul_one, htn_norm]
  · have hsharp := (lubinTateScaledExp_mod_pi_and_sharp (p := p) (h := 2) (by decide)
      (π := (p : ℂ_[p])) le_rfl hp_lt1).2 A j hA1 hAq
    rw [PowerSeries.subst_pow hSub, PowerSeries.subst_X hSub, smul_pow, map_smul, smul_eq_mul,
      norm_mul, hsharp, mul_one, norm_pow, ht_norm, ← Real.rpow_mul_natCast hp_pos.le]
    congr 1
    ring

end LubinTatePrefactorSharpness

/-! ## JR-002 §6: Arbitrary coordinate-block sector bound & telescoping pair-block factorization from `HasIntegralCube`

Formalizes `CODEX-JR002-LOCAL-LEMMAS.md` §6 directly over an arbitrary ultrametric normed field `K`
(including `ℂ_[p]` at EVERY prime `p`, including `p = 2`):

1. **Arbitrary coordinate-block two-axis integrality (`integral_blockScale_of_block_comparisons`):**
   for any two finite coordinate blocks `X, Y` and any normalized series `B : MvPowerSeries (X ⊕ Y) K`
   (`constantCoeff B = 1`), decomposing `B` into the three additive block-degree sectors
   `degY < degX`, `degX < degY`, and `degX = degY` (including balanced primitive rays of total
   degree `R = S > 1`!), scalar block adjunction `(U)` at `(α₀, β₀)` (`0 < ‖α₀‖ = ‖β₀‖ < 1`),
   scalar block adjunction `(S)` at `(α₁, β₁)`, and scalar-additivity defect `(C)` at `(β₁, α₁ - β₁)`
   prove `IntegralCoeffs (blockScale u v B)` for all `u, v : K` with `‖u‖ ≤ 1`, `‖v‖ ≤ 1`, and
   `‖u‖ * ‖v‖ ≤ min ‖α₀‖ ‖α₁ - β₁‖` (and in particular leaving one block unchanged `u = 1` and
   shrinking only the other block).
2. **Telescoping finite pair-block factorization from `HasIntegralCube`
   (`HasIntegralCube.exists_integralUnit_pairBlock_factorization`):**
   for any `F : MvPowerSeries R K` (`constantCoeff F = 1`, `HasIntegralCube F`) partitioned into
   blocks `block : R → ι`, derives an integral unit `U` (`IntegralCoeffs U ∧ IntegralCoeffs (U.invOfUnit 1)`)
   with
   `F = U * (∏ i, blockFace block i F) * (∏ i, ∏ j ∈ univ.filter (i < ·), blockPairQuotient block F i j)`.
3. **Scalar-additivity defect `(C)` from `HasIntegralCube` (`HasIntegralCube.integral_blockScalarDefect`):**
   substituting `(β₁ X₀, δ X₀, Y₀)` into `HasIntegralCube F` proves `IntegralCoeffs (blockScalarDefect B β₁ δ)`
   for every pair of disjoint blocks whenever `‖β₁‖ ≤ 1` and `‖δ‖ ≤ 1`.
4. **Master block theorem (`integral_rescale_of_hasIntegralCube_blocks`):**
   replaces G1 completely by (i) `HasIntegralCube F` on the initial scaled variables, (ii) pure-block
   integrality at the retained block scales `a : ι → K`, and (iii) scalar-on-blocks pair adjunction. -/

section BlockCoordinateCube

variable {K R X Y ι : Type*} [NormedField K]

/-- Scalar dilation acting by `α` on the entire `X`-block and by `β` on the entire `Y`-block. -/
noncomputable abbrev blockScale (α β : K) :
    MvPowerSeries (X ⊕ Y) K →+* MvPowerSeries (X ⊕ Y) K :=
  rescale (Sum.elim (fun _ ↦ α) (fun _ ↦ β))

/-- Total degree in the `X`-block of a multi-index on `X ⊕ Y`. -/
def blockDegX (d : (X ⊕ Y) →₀ ℕ) : ℕ :=
  d.sum fun z n ↦ match z with | .inl _ => n | .inr _ => 0

/-- Total degree in the `Y`-block of a multi-index on `X ⊕ Y`. -/
def blockDegY (d : (X ⊕ Y) →₀ ℕ) : ℕ :=
  d.sum fun z n ↦ match z with | .inl _ => 0 | .inr _ => n

private lemma blockDegX_zero : blockDegX (0 : (X ⊕ Y) →₀ ℕ) = 0 := by simp [blockDegX]
private lemma blockDegY_zero : blockDegY (0 : (X ⊕ Y) →₀ ℕ) = 0 := by simp [blockDegY]

private lemma blockDegX_add (a b : (X ⊕ Y) →₀ ℕ) :
    blockDegX (a + b) = blockDegX a + blockDegX b := by
  unfold blockDegX
  exact Finsupp.sum_add_index' (fun z ↦ by cases z <;> rfl) (fun z m n ↦ by cases z <;> simp)

private lemma blockDegY_add (a b : (X ⊕ Y) →₀ ℕ) :
    blockDegY (a + b) = blockDegY a + blockDegY b := by
  unfold blockDegY
  exact Finsupp.sum_add_index' (fun z ↦ by cases z <;> rfl) (fun z m n ↦ by cases z <;> simp)

private lemma coeff_blockScale (F : MvPowerSeries (X ⊕ Y) K) (α β : K) (d : (X ⊕ Y) →₀ ℕ) :
    coeff d (blockScale α β F) = α ^ blockDegX d * β ^ blockDegY d * coeff d F := by
  rw [blockScale, coeff_rescale]
  congr 1
  unfold blockDegX blockDegY
  rw [Finsupp.prod, Finsupp.sum, Finsupp.sum]
  induction d.support using Finset.induction_on with
  | empty => simp
  | insert z s hz ih =>
    rw [Finset.prod_insert hz, Finset.sum_insert hz, Finset.sum_insert hz, pow_add, pow_add]
    cases z with
    | inl x =>
      simp only [Sum.elim_inl, pow_zero, one_mul]
      rw [ih]; ring
    | inr y =>
      simp only [Sum.elim_inr, pow_zero, one_mul]
      rw [ih]; ring

private lemma blockScale_const (F : MvPowerSeries (X ⊕ Y) K) (α β : K) :
    constantCoeff (blockScale α β F) = constantCoeff F := by
  change coeff 0 (blockScale α β F) = coeff 0 F
  rw [coeff_blockScale, blockDegX_zero, blockDegY_zero, pow_zero, pow_zero, mul_one, one_mul]

private lemma blockScale_blockScale (F : MvPowerSeries (X ⊕ Y) K) (a b c d : K) :
    blockScale a b (blockScale c d F) = blockScale (a * c) (b * d) F := by
  ext n
  simp only [coeff_blockScale, mul_pow]
  ring

/-- Scalar block adjoint quotient `B(α X, Y) / B(X, β Y)` on two coordinate blocks `X, Y`. -/
noncomputable def blockAdjointQuotient (B : MvPowerSeries (X ⊕ Y) K) (α β : K) :
    MvPowerSeries (X ⊕ Y) K :=
  blockScale α 1 B * (blockScale 1 β B).invOfUnit 1

/-- Scalar-additivity defect `B((β + δ) X, Y) / (B(β X, Y) * B(δ X, Y))` on the `X`-block. -/
noncomputable def blockScalarDefect (B : MvPowerSeries (X ⊕ Y) K) (β δ : K) :
    MvPowerSeries (X ⊕ Y) K :=
  blockScale (β + δ) 1 B * (blockScale β 1 B * blockScale δ 1 B).invOfUnit 1

private def blockLeftHeavy (d : (X ⊕ Y) →₀ ℕ) : Prop := blockDegY d < blockDegX d
private def blockRightHeavy (d : (X ⊕ Y) →₀ ℕ) : Prop := blockDegX d < blockDegY d

private noncomputable def blockProj (r : Region) (F : MvPowerSeries (X ⊕ Y) K) :
    MvPowerSeries (X ⊕ Y) K :=
  match r with
  | .left => factor blockLeftHeavy F
  | .right => factor blockRightHeavy (factor (fun d ↦ ¬ blockLeftHeavy d) F)
  | .diagonal => factor (fun d ↦ ¬ blockRightHeavy d) (factor (fun d ↦ ¬ blockLeftHeavy d) F)

private lemma constant_blockProj (r : Region) (F : MvPowerSeries (X ⊕ Y) K) :
    constantCoeff (blockProj r F) = 1 := by
  cases r <;> exact (factor_spec _ _).1

private lemma blockProj_mul (r : Region) {F G : MvPowerSeries (X ⊕ Y) K}
    (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) :
    blockProj r (F * G) = blockProj r F * blockProj r G := by
  have hL : ∀ a b : (X ⊕ Y) →₀ ℕ, blockLeftHeavy a → blockLeftHeavy b → blockLeftHeavy (a + b) := by
    intro a b ha hb; simp only [blockLeftHeavy, blockDegX_add, blockDegY_add] at *; omega
  have hLc : ∀ a b : (X ⊕ Y) →₀ ℕ, ¬ blockLeftHeavy a → ¬ blockLeftHeavy b → ¬ blockLeftHeavy (a + b) := by
    intro a b ha hb; simp only [blockLeftHeavy, not_lt, blockDegX_add, blockDegY_add] at *; omega
  have hR : ∀ a b : (X ⊕ Y) →₀ ℕ, blockRightHeavy a → blockRightHeavy b → blockRightHeavy (a + b) := by
    intro a b ha hb; simp only [blockRightHeavy, blockDegX_add, blockDegY_add] at *; omega
  have hRc : ∀ a b : (X ⊕ Y) →₀ ℕ, ¬ blockRightHeavy a → ¬ blockRightHeavy b → ¬ blockRightHeavy (a + b) := by
    intro a b ha hb; simp only [blockRightHeavy, not_lt, blockDegX_add, blockDegY_add] at *; omega
  cases r with
  | left => exact factor_mul _ hL hLc hF hG
  | right =>
    unfold blockProj
    rw [factor_mul _ hLc (by simpa only [not_not] using hL) hF hG]
    exact factor_mul _ hR hRc (factor_spec _ _).1 (factor_spec _ _).1
  | diagonal =>
    unfold blockProj
    rw [factor_mul _ hLc (by simpa only [not_not] using hL) hF hG]
    exact factor_mul _ hRc (by simpa only [not_not] using hR) (factor_spec _ _).1 (factor_spec _ _).1

private lemma blockProj_scale (r : Region) (a b : K) {F : MvPowerSeries (X ⊕ Y) K}
    (hF : constantCoeff F = 1) :
    blockProj r (blockScale a b F) = blockScale a b (blockProj r F) := by
  cases r <;>
    simp only [blockProj, blockScale, factor_rescale _ _ hF, factor_rescale _ _ (factor_spec _ _).1]

private lemma integral_blockProj [IsUltrametricDist K] (r : Region) {F : MvPowerSeries (X ⊕ Y) K}
    (hF : IntegralCoeffs F) : IntegralCoeffs (blockProj r F) := by
  cases r <;>
    first
    | exact coeff_factor_mem (integers K) _ hF
    | exact coeff_factor_mem (integers K) _ (coeff_factor_mem (integers K) _ hF)

private lemma blockProj_split {F : MvPowerSeries (X ⊕ Y) K} (hF : constantCoeff F = 1) :
    F = blockProj .left F * blockProj .right F * blockProj .diagonal F := by
  unfold blockProj
  rw [mul_assoc, mul_complement blockRightHeavy (factor_spec _ _).1,
    mul_complement blockLeftHeavy hF]

private lemma blockProj_diagonal_support (F : MvPowerSeries (X ⊕ Y) K) :
    Supported (fun d : (X ⊕ Y) →₀ ℕ ↦ blockDegX d = blockDegY d) (blockProj .diagonal F) := by
  let T := fun d : (X ⊕ Y) →₀ ℕ ↦ ¬ blockLeftHeavy d
  have hs := (factor_spec T F).2.factor
    (show ∀ a b, T a → T b → T (a + b) by
      intro a b ha hb; simp only [T, blockLeftHeavy, not_lt, blockDegX_add, blockDegY_add] at *; omega)
    (fun d ↦ ¬ blockRightHeavy d)
  have ht := (factor_spec (fun d ↦ ¬ blockRightHeavy d) (factor T F)).2
  intro d hd h
  by_cases hl : blockDegY d < blockDegX d
  · exact hs d hd (not_not_intro hl)
  · exact ht d hd (not_not_intro (show blockDegX d < blockDegY d by omega))

private lemma blockProj_diagonal_scales (F : MvPowerSeries (X ⊕ Y) K) (b : K) :
    blockScale b 1 (blockProj .diagonal F) = blockScale 1 b (blockProj .diagonal F) := by
  ext d
  by_cases h : blockDegX d = blockDegY d
  · rw [coeff_blockScale, coeff_blockScale, h]; simp
  · rw [coeff_blockScale, coeff_blockScale,
      blockProj_diagonal_support F d (by rintro rfl; exact h (by simp [blockDegX, blockDegY])) h]
    simp

private lemma blockProj_left_support (F : MvPowerSeries (X ⊕ Y) K) :
    Supported (fun d : (X ⊕ Y) →₀ ℕ ↦ blockDegY d < blockDegX d) (blockProj .left F) :=
  (factor_spec blockLeftHeavy F).2

private lemma blockProj_right_support (F : MvPowerSeries (X ⊕ Y) K) :
    Supported (fun d : (X ⊕ Y) →₀ ℕ ↦ blockDegX d < blockDegY d) (blockProj .right F) :=
  (factor_spec blockRightHeavy _).2

private lemma integral_of_norm_ne_generic [IsUltrametricDist K] {Z : Type*} [Finite Z]
    {A B U : MvPowerSeries Z K}
    (hb : constantCoeff B = 1) (hu : constantCoeff U = 1)
    (eqn : A = B * U) (hU : IntegralCoeffs U)
    (sep : ∀ d, d ≠ 0 → coeff d B ≠ 0 → ‖coeff d A‖ ≠ ‖coeff d B‖) :
    IntegralCoeffs A ∧ IntegralCoeffs B := by
  classical
  suffices hB : IntegralCoeffs B from ⟨eqn ▸ integralCoeffs_mul hB hU, hB⟩
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    by_cases hd : d = 0
    · simp [hd, coeff_zero_eq_constantCoeff_apply, hb]
    · by_cases h0 : coeff d B = 0
      · simp [h0]
      · have hsplit : coeff d A - coeff d B =
            ∑ x ∈ (antidiagonal d).erase (d, 0), coeff x.1 B * coeff x.2 U := by
          have hm : (d, 0) ∈ antidiagonal d := mem_antidiagonal.mpr (add_zero d)
          rw [eqn, coeff_mul, ← Finset.add_sum_erase _ _ hm,
            show coeff 0 U = 1 from hu, mul_one, add_sub_cancel_left]
        have hsum : ‖coeff d A - coeff d B‖ ≤ 1 := by
          rw [hsplit]
          refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx ↦ ?_
          have hmem : x.1 + x.2 = d := mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
          have hne : x.1 ≠ d := fun he ↦
            (Finset.ne_of_mem_erase hx) (Prod.ext he (by simpa [he] using hmem))
          have hlt : x.1 < d := lt_of_le_of_ne (hmem ▸ le_self_add) hne
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (ih x.1 hlt)).trans (hU x.2)
        have hmax : max ‖coeff d A‖ ‖coeff d B‖ = ‖coeff d A - coeff d B‖ := by
          rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm (by simpa using sep d hd h0), norm_neg]
        exact (le_max_right _ _).trans (hmax.trans_le hsum)

private lemma blockProj_one (r : Region) :
    blockProj r (1 : MvPowerSeries (X ⊕ Y) K) = 1 := by
  have h := blockProj_mul r (F := (1 : MvPowerSeries (X ⊕ Y) K)) (G := 1) (map_one _) (map_one _)
  rw [one_mul] at h
  have hu : IsUnit (blockProj r (1 : MvPowerSeries (X ⊕ Y) K)) :=
    isUnit_iff_constantCoeff.mpr (by rw [constant_blockProj]; exact isUnit_one)
  exact (hu.mul_left_cancel (by rw [mul_one, ← h])).symm

private lemma blockProj_invOfUnit (r : Region) {F : MvPowerSeries (X ⊕ Y) K}
    (hF : constantCoeff F = 1) :
    blockProj r (F.invOfUnit 1) = (blockProj r F).invOfUnit 1 := by
  have h1 : constantCoeff (F.invOfUnit 1) = 1 := by simp [hF]
  have hu : IsUnit (blockProj r F) :=
    isUnit_iff_constantCoeff.mpr (by rw [constant_blockProj]; exact isUnit_one)
  apply hu.mul_left_cancel
  rw [← blockProj_mul r hF h1, mul_invOfUnit F 1 hF,
    mul_invOfUnit _ 1 (constant_blockProj r F), blockProj_one]

/-- **JR-002 §6 Theorem 1 (Arbitrary coordinate-block two-axis integrality, including balanced
primitive rays of total degree `R = S > 1`):**
let `B : MvPowerSeries (X ⊕ Y) K` be normalized (`constantCoeff B = 1`) on finite coordinate blocks
`X, Y`. Suppose:
* `(U)` `0 < ‖α₀‖ < 1`, `‖α₀‖ = ‖β₀‖`, and `blockAdjointQuotient B α₀ β₀` is integral;
* `(S)` `blockAdjointQuotient B α₁ β₁` is integral;
* `(C)` `blockScalarDefect B β₁ (α₁ - β₁)` is integral.
Then for any `u, v : K` satisfying the sharp ray bounds
`∀ r s, s < r → ‖u‖ ^ r * ‖v‖ ^ s ≤ ‖α₀‖ ^ s`,
`∀ r s, r < s → ‖u‖ ^ r * ‖v‖ ^ s ≤ ‖α₀‖ ^ r`, and `‖u‖ * ‖v‖ ≤ ‖α₁ - β₁‖`
(in particular for ALL `‖u‖ ≤ 1, ‖v‖ ≤ 1` with `‖u‖ * ‖v‖ ≤ min ‖α₀‖ ‖α₁ - β₁‖`),
`blockScale u v B` has integral coefficients! -/
theorem integral_blockScale_of_block_comparisons [IsUltrametricDist K] [Finite X] [Finite Y]
    {B : MvPowerSeries (X ⊕ Y) K} (hB : constantCoeff B = 1)
    {α₀ β₀ α₁ β₁ u v : K}
    (hα₀_pos : 0 < ‖α₀‖) (hα₀_lt : ‖α₀‖ < 1) (hαβ₀ : ‖α₀‖ = ‖β₀‖)
    (hU : IntegralCoeffs (blockAdjointQuotient B α₀ β₀))
    (hS : IntegralCoeffs (blockAdjointQuotient B α₁ β₁))
    (hC : IntegralCoeffs (blockScalarDefect B β₁ (α₁ - β₁)))
    (hlwt : ∀ r s : ℕ, s < r → ‖u‖ ^ r * ‖v‖ ^ s ≤ ‖α₀‖ ^ s)
    (hrwt : ∀ r s : ℕ, r < s → ‖u‖ ^ r * ‖v‖ ^ s ≤ ‖α₀‖ ^ r)
    (hsep : ‖u‖ * ‖v‖ ≤ ‖α₁ - β₁‖) :
    IntegralCoeffs (blockScale u v B) := by
  have hβ₀_pos : 0 < ‖β₀‖ := hαβ₀ ▸ hα₀_pos
  have hβ₀_lt : ‖β₀‖ < 1 := hαβ₀ ▸ hα₀_lt
  -- Step 1: Left-heavy sector (`blockDegY d < blockDegX d`).
  have hLeft : IntegralCoeffs (blockScale u v (blockProj .left B)) := by
    let BL := blockProj .left B
    have hBL1 : constantCoeff BL = 1 := constant_blockProj .left B
    have hprojU : IntegralCoeffs (blockScale α₀ 1 BL * (blockScale 1 β₀ BL).invOfUnit 1) := by
      have h := integral_blockProj .left hU
      unfold blockAdjointQuotient at h
      rw [blockProj_mul .left ((blockScale_const B α₀ 1).trans hB) (by simp [blockScale_const, hB]),
        blockProj_scale .left α₀ 1 hB, blockProj_invOfUnit .left ((blockScale_const B 1 β₀).trans hB),
        blockProj_scale .left 1 β₀ hB] at h
      exact h
    set U_L := blockScale α₀ 1 BL * (blockScale 1 β₀ BL).invOfUnit 1
    have hUL1 : constantCoeff U_L = 1 := by
      simp [U_L, blockScale_const, hBL1]
    have heqn : blockScale α₀ 1 BL = blockScale 1 β₀ BL * U_L := by
      dsimp only [U_L]
      rw [mul_left_comm, mul_invOfUnit (blockScale 1 β₀ BL) 1 ((blockScale_const BL 1 β₀).trans hBL1), mul_one]
    have h_int_β : IntegralCoeffs (blockScale 1 β₀ BL) :=
      (integral_of_norm_ne_generic ((blockScale_const BL 1 β₀).trans hBL1) hUL1 heqn hprojU fun d hd hnz ↦ by
        have hBL_nz : coeff d BL ≠ 0 := by
          intro h0; apply hnz; rw [coeff_blockScale, h0, mul_zero]
        have hlt : blockDegY d < blockDegX d := by
          by_contra hnot
          exact hBL_nz (blockProj_left_support B d hd hnot)
        simp only [coeff_blockScale, norm_mul, norm_pow, norm_one, one_pow, mul_one, hαβ₀]
        rw [one_mul]
        have hpow_lt : ‖β₀‖ ^ blockDegX d < ‖β₀‖ ^ blockDegY d :=
          pow_lt_pow_right_of_lt_one₀ hβ₀_pos hβ₀_lt hlt
        exact (mul_lt_mul_of_pos_right hpow_lt (norm_pos_iff.2 hBL_nz)).ne).2
    intro d
    by_cases hd : d = 0
    · rw [hd, coeff_zero_eq_constantCoeff_apply, blockScale_const, hBL1, norm_one]
    · by_cases hBL_nz : coeff d BL = 0
      · rw [coeff_blockScale, hBL_nz, mul_zero, norm_zero]; exact zero_le_one
      · have hlt : blockDegY d < blockDegX d := by
          by_contra hnot; exact hBL_nz (blockProj_left_support B d hd hnot)
        have hbd := h_int_β d
        rw [coeff_blockScale, norm_mul, norm_mul, norm_pow, norm_pow, norm_one, one_pow, one_mul, ← hαβ₀] at hbd
        rw [coeff_blockScale, norm_mul, norm_mul, norm_pow, norm_pow]
        exact (mul_le_mul_of_nonneg_right (hlwt (blockDegX d) (blockDegY d) hlt) (norm_nonneg _)).trans hbd
  -- Step 2: Right-heavy sector (`blockDegX d < blockDegY d`).
  have hRight : IntegralCoeffs (blockScale u v (blockProj .right B)) := by
    let BR := blockProj .right B
    have hBR1 : constantCoeff BR = 1 := constant_blockProj .right B
    have hprojU : IntegralCoeffs (blockScale α₀ 1 BR * (blockScale 1 β₀ BR).invOfUnit 1) := by
      have h := integral_blockProj .right hU
      unfold blockAdjointQuotient at h
      rw [blockProj_mul .right ((blockScale_const B α₀ 1).trans hB) (by simp [blockScale_const, hB]),
        blockProj_scale .right α₀ 1 hB, blockProj_invOfUnit .right ((blockScale_const B 1 β₀).trans hB),
        blockProj_scale .right 1 β₀ hB] at h
      exact h
    set U_R := blockScale α₀ 1 BR * (blockScale 1 β₀ BR).invOfUnit 1
    have hUR1 : constantCoeff U_R = 1 := by
      simp [U_R, blockScale_const, hBR1]
    have hUR_inv_int : IntegralCoeffs (U_R.invOfUnit 1) :=
      integralCoeffs_cancel hUR1 hprojU (by rw [invOfUnit_mul U_R 1 hUR1]; intro d; by_cases hd : d = 0 <;> simp [hd, coeff_one])
    have hUR_inv1 : constantCoeff (U_R.invOfUnit 1) = 1 := by simp [hUR1]
    have heqn : blockScale 1 β₀ BR = blockScale α₀ 1 BR * U_R.invOfUnit 1 := by
      have h1 : blockScale α₀ 1 BR = blockScale 1 β₀ BR * U_R := by
        dsimp only [U_R]
        rw [mul_left_comm, mul_invOfUnit (blockScale 1 β₀ BR) 1 ((blockScale_const BR 1 β₀).trans hBR1), mul_one]
      rw [h1, mul_assoc, mul_invOfUnit U_R 1 hUR1, mul_one]
    have h_int_α : IntegralCoeffs (blockScale α₀ 1 BR) :=
      (integral_of_norm_ne_generic ((blockScale_const BR α₀ 1).trans hBR1) hUR_inv1 heqn hUR_inv_int fun d hd hnz ↦ by
        have hBR_nz : coeff d BR ≠ 0 := by
          intro h0; apply hnz; rw [coeff_blockScale, h0, mul_zero]
        have hlt : blockDegX d < blockDegY d := by
          by_contra hnot
          exact hBR_nz (blockProj_right_support B d hd hnot)
        simp only [coeff_blockScale, norm_mul, norm_pow, norm_one, one_pow, mul_one, ← hαβ₀]
        rw [one_mul]
        have hpow_lt : ‖α₀‖ ^ blockDegY d < ‖α₀‖ ^ blockDegX d :=
          pow_lt_pow_right_of_lt_one₀ hα₀_pos hα₀_lt hlt
        exact (mul_lt_mul_of_pos_right hpow_lt (norm_pos_iff.2 hBR_nz)).ne).2
    intro d
    by_cases hd : d = 0
    · rw [hd, coeff_zero_eq_constantCoeff_apply, blockScale_const, hBR1, norm_one]
    · by_cases hBR_nz : coeff d BR = 0
      · rw [coeff_blockScale, hBR_nz, mul_zero, norm_zero]; exact zero_le_one
      · have hlt : blockDegX d < blockDegY d := by
          by_contra hnot; exact hBR_nz (blockProj_right_support B d hd hnot)
        have hbd := h_int_α d
        rw [coeff_blockScale, norm_mul, norm_mul, norm_pow, norm_pow, norm_one, one_pow, mul_one] at hbd
        rw [coeff_blockScale, norm_mul, norm_mul, norm_pow, norm_pow]
        exact (mul_le_mul_of_nonneg_right (hrwt (blockDegX d) (blockDegY d) hlt) (norm_nonneg _)).trans hbd
  -- Step 3: Balanced sector (`blockDegX d = blockDegY d`, ALL total degrees `R = S ≥ 1`!).
  have hDiag : IntegralCoeffs (blockScale u v (blockProj .diagonal B)) := by
    let BD := blockProj .diagonal B
    have hBD1 : constantCoeff BD = 1 := constant_blockProj .diagonal B
    have hprojS : IntegralCoeffs (blockScale α₁ 1 BD * (blockScale 1 β₁ BD).invOfUnit 1) := by
      have h := integral_blockProj .diagonal hS
      unfold blockAdjointQuotient at h
      rw [blockProj_mul .diagonal ((blockScale_const B α₁ 1).trans hB) (by simp [blockScale_const, hB]),
        blockProj_scale .diagonal α₁ 1 hB, blockProj_invOfUnit .diagonal ((blockScale_const B 1 β₁).trans hB),
        blockProj_scale .diagonal 1 β₁ hB] at h
      exact h
    have hprojC : IntegralCoeffs (blockScale α₁ 1 BD * (blockScale β₁ 1 BD * blockScale (α₁ - β₁) 1 BD).invOfUnit 1) := by
      have h := integral_blockProj .diagonal hC
      unfold blockScalarDefect at h
      rw [add_sub_cancel] at h
      have hprod1 : constantCoeff (blockScale β₁ 1 B * blockScale (α₁ - β₁) 1 B) = 1 := by
        simp [blockScale_const, hB]
      have hinv1 : constantCoeff ((blockScale β₁ 1 B * blockScale (α₁ - β₁) 1 B).invOfUnit 1) = 1 := by
        simp [blockScale_const, hB]
      rw [blockProj_mul .diagonal ((blockScale_const B α₁ 1).trans hB) hinv1,
        blockProj_scale .diagonal α₁ 1 hB, blockProj_invOfUnit .diagonal hprod1,
        blockProj_mul .diagonal ((blockScale_const B β₁ 1).trans hB) ((blockScale_const B (α₁ - β₁) 1).trans hB),
        blockProj_scale .diagonal β₁ 1 hB, blockProj_scale .diagonal (α₁ - β₁) 1 hB] at h
      exact h
    -- On the balanced sector, `blockScale 1 β₁ BD = blockScale β₁ 1 BD`, so `(S_bal) = blockScale (α₁ - β₁) 1 BD * (C_bal)`!
    have h_eq_bal :
        blockScale (α₁ - β₁) 1 BD *
          (blockScale α₁ 1 BD * (blockScale β₁ 1 BD * blockScale (α₁ - β₁) 1 BD).invOfUnit 1) =
        blockScale α₁ 1 BD * (blockScale 1 β₁ BD).invOfUnit 1 := by
      rw [← blockProj_diagonal_scales B β₁]
      change blockScale (α₁ - β₁) 1 BD *
        (blockScale α₁ 1 BD * (blockScale β₁ 1 BD * blockScale (α₁ - β₁) 1 BD).invOfUnit 1) =
        blockScale α₁ 1 BD * (blockScale β₁ 1 BD).invOfUnit 1
      have h1_β : constantCoeff (blockScale β₁ 1 BD) = 1 := (blockScale_const BD β₁ 1).trans hBD1
      have h1_δ : constantCoeff (blockScale (α₁ - β₁) 1 BD) = 1 := (blockScale_const BD (α₁ - β₁) 1).trans hBD1
      have h1_p : constantCoeff (blockScale β₁ 1 BD * blockScale (α₁ - β₁) 1 BD) = 1 := by
        simp [h1_β, h1_δ]
      apply (isUnit_iff_constantCoeff.mpr (by rw [h1_p]; exact isUnit_one)).mul_right_cancel
      have hmul1 : (blockScale α₁ 1 BD * (blockScale β₁ 1 BD * blockScale (α₁ - β₁) 1 BD).invOfUnit 1) *
          (blockScale β₁ 1 BD * blockScale (α₁ - β₁) 1 BD) = blockScale α₁ 1 BD := by
        rw [mul_assoc, invOfUnit_mul _ 1 h1_p, mul_one]
      calc (blockScale (α₁ - β₁) 1 BD *
            (blockScale α₁ 1 BD * (blockScale β₁ 1 BD * blockScale (α₁ - β₁) 1 BD).invOfUnit 1)) *
            (blockScale β₁ 1 BD * blockScale (α₁ - β₁) 1 BD)
          = blockScale (α₁ - β₁) 1 BD *
            ((blockScale α₁ 1 BD * (blockScale β₁ 1 BD * blockScale (α₁ - β₁) 1 BD).invOfUnit 1) *
              (blockScale β₁ 1 BD * blockScale (α₁ - β₁) 1 BD)) := mul_assoc _ _ _
        _ = blockScale (α₁ - β₁) 1 BD * blockScale α₁ 1 BD := by rw [hmul1]
        _ = (blockScale α₁ 1 BD * (blockScale β₁ 1 BD).invOfUnit 1) *
            (blockScale β₁ 1 BD * blockScale (α₁ - β₁) 1 BD) := by
          rw [mul_assoc, ← mul_assoc ((blockScale β₁ 1 BD).invOfUnit 1), invOfUnit_mul _ 1 h1_β,
            one_mul, mul_comm]
    have hC1 : constantCoeff (blockScale α₁ 1 BD * (blockScale β₁ 1 BD * blockScale (α₁ - β₁) 1 BD).invOfUnit 1) = 1 := by
      simp [blockScale_const, hBD1]
    have h_int_δ : IntegralCoeffs (blockScale (α₁ - β₁) 1 BD) :=
      integralCoeffs_cancel hC1 hprojC (h_eq_bal.symm ▸ hprojS)
    intro d
    by_cases hd : d = 0
    · rw [hd, coeff_zero_eq_constantCoeff_apply, blockScale_const, hBD1, norm_one]
    · by_cases heq : blockDegX d = blockDegY d
      · have hbd := h_int_δ d
        rw [coeff_blockScale, norm_mul, norm_mul, norm_pow, norm_pow, norm_one, one_pow, mul_one] at hbd
        rw [coeff_blockScale, heq, ← mul_pow, norm_mul, norm_pow, norm_mul]
        rw [heq] at hbd
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsep (blockDegY d))
          (norm_nonneg _)).trans hbd
      · rw [coeff_blockScale, blockProj_diagonal_support B d hd heq, mul_zero, norm_zero]
        exact zero_le_one
  -- Step 4: Reassemble `B = blockProj .left B * blockProj .right B * blockProj .diagonal B`.
  rw [blockProj_split hB, map_mul, map_mul]
  exact integralCoeffs_mul (integralCoeffs_mul hLeft hRight) hDiag

/-- Simplified uniform-threshold corollary of `integral_blockScale_of_block_comparisons`:
for any `‖u‖ ≤ 1, ‖v‖ ≤ 1` with `‖u‖ * ‖v‖ ≤ min ‖α₀‖ ‖α₁ - β₁‖` (in particular `u = 1` and
`‖v‖ ≤ min ‖α₀‖ ‖α₁ - β₁‖`), `blockScale u v B` is integral! -/
theorem integral_blockScale_of_min_threshold [IsUltrametricDist K] [Finite X] [Finite Y]
    {B : MvPowerSeries (X ⊕ Y) K} (hB : constantCoeff B = 1)
    {α₀ β₀ α₁ β₁ u v : K}
    (hα₀_pos : 0 < ‖α₀‖) (hα₀_lt : ‖α₀‖ < 1) (hαβ₀ : ‖α₀‖ = ‖β₀‖)
    (hU : IntegralCoeffs (blockAdjointQuotient B α₀ β₀))
    (hS : IntegralCoeffs (blockAdjointQuotient B α₁ β₁))
    (hC : IntegralCoeffs (blockScalarDefect B β₁ (α₁ - β₁)))
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (huv : ‖u‖ * ‖v‖ ≤ min ‖α₀‖ ‖α₁ - β₁‖) :
    IntegralCoeffs (blockScale u v B) := by
  refine integral_blockScale_of_block_comparisons hB hα₀_pos hα₀_lt hαβ₀ hU hS hC ?_ ?_
    (huv.trans (min_le_right _ _))
  · intro r s hsr
    have hsplit : ‖u‖ ^ r * ‖v‖ ^ s = ‖u‖ ^ (r - s) * (‖u‖ * ‖v‖) ^ s := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hsr.le]
    rw [hsplit]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hu)).trans
      (pow_le_pow_left₀ (by positivity) (huv.trans (min_le_left _ _)) s)
  · intro r s hrs
    have hsplit : ‖u‖ ^ r * ‖v‖ ^ s = ‖v‖ ^ (s - r) * (‖u‖ * ‖v‖) ^ r := by
      rw [mul_pow, mul_left_comm, ← pow_add, Nat.sub_add_cancel hrs.le, mul_comm]
    rw [hsplit]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hv)).trans
      (pow_le_pow_left₀ (by positivity) (huv.trans (min_le_left _ _)) r)

/-- Pair-block quotient `F(Z_A + Z_B) / (F(Z_A) * F(Z_B))` for any two subsets `A, B : Finset R`. -/
noncomputable def subsetPairQuotient [DecidableEq R] (F : MvPowerSeries R K) (A B : Finset R) :
    MvPowerSeries R K :=
  face (A ∪ B) F * (face A F * face B F).invOfUnit 1

private lemma const_subsetPairQuotient [DecidableEq R] {F : MvPowerSeries R K}
    (hF : constantCoeff F = 1) (A B : Finset R) :
    constantCoeff (subsetPairQuotient F A B) = 1 := by
  simp [subsetPairQuotient, const_face, hF]

/-- **Telescoping identity from `HasIntegralCube` (JR-002 §6):**
for any pairwise-disjoint `A, B, C : Finset R`,
`subsetPairQuotient F (A ∪ B) C = U * subsetPairQuotient F A C * subsetPairQuotient F B C`
where `U` is an integral unit (`constantCoeff U = 1`, `IntegralCoeffs U`, `IntegralCoeffs (U.invOfUnit 1)`). -/
theorem HasIntegralCube.subsetPairQuotient_union [IsUltrametricDist K] [Finite R] [DecidableEq R]
    {F : MvPowerSeries R K} (h : HasIntegralCube F) (hF : constantCoeff F = 1)
    {A B C : Finset R} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ∃ U : MvPowerSeries R K, constantCoeff U = 1 ∧ IntegralCoeffs U ∧
      IntegralCoeffs (U.invOfUnit 1) ∧
      subsetPairQuotient F (A ∪ B) C =
        U * subsetPairQuotient F A C * subsetPairQuotient F B C := by
  let T : Fin 3 → Finset R := ![A, B, C]
  have hd (a b : Fin 3) (hab : a ≠ b) : Disjoint (T a) (T b) := by
    fin_cases a <;> fin_cases b <;> simp_all [T, hAB.symm, hAC.symm, hBC.symm]
  obtain ⟨U, hU, eq⟩ := h.dilations (fun a r ↦ if r ∈ T a then 1 else 0)
    (fun a r ↦ by split_ifs <;> simp)
  have hsum (S : Finset (Fin 3)) :
      (fun r : R ↦ ∑ i ∈ S, if r ∈ T i then (1 : K) else 0) =
        fun r : R ↦ if r ∈ S.biUnion T then 1 else 0 := by
    funext r
    convert sum_indicators (K := K) hd S r
  have eq' : CubeEquation (fun S ↦ face (S.biUnion T) F) U := by
    convert eq using 1
    funext S
    rw [face]
    refine congrArg (fun f ↦ rescale f F) (funext fun r ↦ ?_)
    have h1 := congrFun (hsum S) r
    convert h1.symm
  have univ3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hrel :
      face (A ∪ B ∪ C) F * (face A F * face B F * face C F) =
        (face (A ∪ C) F * face (A ∪ B) F * face (B ∪ C) F) * U := by
    have h0 : ({0, 1, 2} : Finset (Fin 3)).biUnion T = A ∪ B ∪ C := by
      simp [T, union_assoc]
    have h1 : ({0, 2} : Finset (Fin 3)).biUnion T = A ∪ C := by simp [T]
    have h2 : ({0, 1} : Finset (Fin 3)).biUnion T = A ∪ B := by simp [T]
    have h3 : ({1, 2} : Finset (Fin 3)).biUnion T = B ∪ C := by simp [T]
    simpa [CubeEquation, univ3, T, h0, h1, h2, h3] using eq'
  have hU1 : constantCoeff U = 1 := by
    have hc := congrArg constantCoeff hrel
    simpa [const_face, hF] using hc.symm
  have hUinv : IntegralCoeffs (U.invOfUnit 1) :=
    integralCoeffs_cancel hU1 hU (by
      rw [invOfUnit_mul U 1 hU1]
      intro d; by_cases hd0 : d = 0 <;> simp [hd0, coeff_one])
  refine ⟨U, hU1, hU, hUinv, ?_⟩
  have h1_AB_C : constantCoeff (face (A ∪ B) F * face C F) = 1 := by simp [const_face, hF]
  have h1_A_C : constantCoeff (face A F * face C F) = 1 := by simp [const_face, hF]
  have h1_B_C : constantCoeff (face B F * face C F) = 1 := by simp [const_face, hF]
  have hu1 : IsUnit (face (A ∪ B) F * face C F) :=
    isUnit_iff_constantCoeff.mpr (by rw [h1_AB_C]; exact isUnit_one)
  have hu2 : IsUnit (face A F * face C F) :=
    isUnit_iff_constantCoeff.mpr (by rw [h1_A_C]; exact isUnit_one)
  have hu3 : IsUnit (face B F * face C F) :=
    isUnit_iff_constantCoeff.mpr (by rw [h1_B_C]; exact isUnit_one)
  apply hu1.mul_right_cancel
  apply hu2.mul_right_cancel
  apply hu3.mul_right_cancel
  unfold subsetPairQuotient
  have hm1 : (face (A ∪ B ∪ C) F * (face (A ∪ B) F * face C F).invOfUnit 1) *
      (face (A ∪ B) F * face C F) = face (A ∪ B ∪ C) F := by
    rw [mul_assoc, invOfUnit_mul _ 1 h1_AB_C, mul_one]
  have hm2 : (face (A ∪ C) F * (face A F * face C F).invOfUnit 1) *
      (face A F * face C F) = face (A ∪ C) F := by
    rw [mul_assoc, invOfUnit_mul _ 1 h1_A_C, mul_one]
  have hm3 : (face (B ∪ C) F * (face B F * face C F).invOfUnit 1) *
      (face B F * face C F) = face (B ∪ C) F := by
    rw [mul_assoc, invOfUnit_mul _ 1 h1_B_C, mul_one]
  calc (face (A ∪ B ∪ C) F * (face (A ∪ B) F * face C F).invOfUnit 1) *
        (face (A ∪ B) F * face C F) * (face A F * face C F) * (face B F * face C F)
      = face (A ∪ B ∪ C) F * (face A F * face C F) * (face B F * face C F) := by rw [hm1]
    _ = (face (A ∪ B ∪ C) F * (face A F * face B F * face C F)) * face C F := by ring
    _ = ((face (A ∪ C) F * face (A ∪ B) F * face (B ∪ C) F) * U) * face C F := by rw [hrel]
    _ = U * face (A ∪ C) F * face (B ∪ C) F * (face (A ∪ B) F * face C F) := by ring
    _ = U * (face (A ∪ C) F * (face A F * face C F).invOfUnit 1) *
        (face (B ∪ C) F * (face B F * face C F).invOfUnit 1) *
        (face (A ∪ B) F * face C F) * (face A F * face C F) * (face B F * face C F) := by
          rw [show U * (face (A ∪ C) F * (face A F * face C F).invOfUnit 1) *
              (face (B ∪ C) F * (face B F * face C F).invOfUnit 1) *
              (face (A ∪ B) F * face C F) * (face A F * face C F) * (face B F * face C F) =
              U * ((face (A ∪ C) F * (face A F * face C F).invOfUnit 1) * (face A F * face C F)) *
              ((face (B ∪ C) F * (face B F * face C F).invOfUnit 1) * (face B F * face C F)) *
              (face (A ∪ B) F * face C F) by ring, hm2, hm3]

/-- **Finite pair-block factorization from `HasIntegralCube` (JR-002 §6 eq. (122)):**
for any partition `block : R → ι` (`[Fintype R] [DecidableEq R] [Fintype ι] [LinearOrder ι]`),
there exists an integral unit `U` (`constantCoeff U = 1`, `IntegralCoeffs U`,
`IntegralCoeffs (U.invOfUnit 1)`) such that
```
F = U * (∏ i : ι, face (blockSet i) F) *
      (∏ i : ι, ∏ j ∈ univ.filter (i < ·), subsetPairQuotient F (blockSet i) (blockSet j))
```
where `blockSet i := univ.filter (fun r ↦ block r = i)`. -/
theorem HasIntegralCube.exists_integralUnit_pairBlock_factorization
    [IsUltrametricDist K] [Fintype R] [DecidableEq R] [Fintype ι] [LinearOrder ι]
    {F : MvPowerSeries R K} (h : HasIntegralCube F) (hF : constantCoeff F = 1)
    (block : R → ι) :
    let B : ι → Finset R := fun i ↦ Finset.univ.filter fun r ↦ block r = i
    ∃ U : MvPowerSeries R K, constantCoeff U = 1 ∧ IntegralCoeffs U ∧
      IntegralCoeffs (U.invOfUnit 1) ∧
      F = U * (∏ i : ι, face (B i) F) *
        (∏ i : ι, ∏ j ∈ Finset.univ.filter (i < ·), subsetPairQuotient F (B i) (B j)) := by
  intro B
  have hdisj (i j : ι) (hij : i ≠ j) : Disjoint (B i) (B j) := by
    rw [Finset.disjoint_left]
    intro r hri hrj
    exact hij (((Finset.mem_filter.1 hri).2).symm.trans (Finset.mem_filter.1 hrj).2)
  -- Prove the statement for any finite subset `S : Finset ι` by induction on `S`.
  have hS : ∀ S : Finset ι,
      ∃ U : MvPowerSeries R K, constantCoeff U = 1 ∧ IntegralCoeffs U ∧
        IntegralCoeffs (U.invOfUnit 1) ∧
        face (S.biUnion B) F = U * (∏ i ∈ S, face (B i) F) *
          (∏ i ∈ S, ∏ j ∈ S.filter (i < ·), subsetPairQuotient F (B i) (B j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨1, by simp, fun d ↦ by by_cases hd : d = 0 <;> simp [hd, coeff_one],
        by rw [show (1 : MvPowerSeries R K).invOfUnit 1 = 1 from by
          apply isUnit_one.mul_left_cancel; rw [mul_invOfUnit 1 1 rfl, mul_one]]
           intro d; by_cases hd : d = 0 <;> simp [hd, coeff_one], ?_⟩
      ext d
      by_cases hd : d = 0
      · simp [hd, coeff_zero_eq_constantCoeff_apply, const_face, hF]
      · simp [coeff_face, coeff_one, hd]
    | @insert a S ha ih =>
      obtain ⟨U₀, hU₀1, hU₀, hU₀inv, hF₀⟩ := ih
      -- Split `subsetPairQuotient F (S.biUnion B) (B a)` into `U₁ * ∏ i ∈ S, subsetPairQuotient F (B i) (B a)`.
      have hpair_split : ∀ T : Finset ι, a ∉ T →
          ∃ V : MvPowerSeries R K, constantCoeff V = 1 ∧ IntegralCoeffs V ∧
            IntegralCoeffs (V.invOfUnit 1) ∧
            subsetPairQuotient F (T.biUnion B) (B a) =
              V * ∏ i ∈ T, subsetPairQuotient F (B i) (B a) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _
          refine ⟨1, by simp, fun d ↦ by by_cases hd : d = 0 <;> simp [hd, coeff_one],
            by rw [show (1 : MvPowerSeries R K).invOfUnit 1 = 1 from by
              apply isUnit_one.mul_left_cancel; rw [mul_invOfUnit 1 1 rfl, mul_one]]
               intro d; by_cases hd : d = 0 <;> simp [hd, coeff_one], ?_⟩
          have h0 : face (∅ : Finset R) F = 1 := by
            ext d; by_cases hd : d = 0
            · simp [hd, coeff_zero_eq_constantCoeff_apply, const_face, hF]
            · simp [coeff_face, coeff_one, hd]
          have hBa : constantCoeff (face (B a) F) = 1 := (const_face F (B a)).trans hF
          simp only [Finset.biUnion_empty, Finset.empty_union, subsetPairQuotient, h0, one_mul,
            Finset.prod_empty, mul_one, mul_invOfUnit _ 1 hBa]
        | @insert c T hc ihT =>
          intro ha_not
          have hac : c ≠ a := fun hca ↦ ha_not (hca ▸ Finset.mem_insert_self c T)
          have haT : a ∉ T := fun h ↦ ha_not (Finset.mem_insert_of_mem h)
          obtain ⟨V₀, hV₀1, hV₀, hV₀inv, hV₀eq⟩ := ihT haT
          have hdisj_cT : Disjoint (B c) (T.biUnion B) :=
            (Finset.disjoint_biUnion_right _ _ _).mpr fun i hi ↦ hdisj c i (fun hci ↦ hc (hci ▸ hi))
          have hdisj_Ta : Disjoint (T.biUnion B) (B a) :=
            (Finset.disjoint_biUnion_left _ _ _).mpr fun i hi ↦ hdisj i a (fun hia ↦ haT (hia ▸ hi))
          obtain ⟨W, hW1, hW, hWinv, hWeq⟩ :=
            h.subsetPairQuotient_union hF hdisj_cT (hdisj c a hac) hdisj_Ta
          have hWV1 : constantCoeff (W * V₀) = 1 := by simp [hW1, hV₀1]
          have hWV_inv : (W * V₀).invOfUnit 1 = W.invOfUnit 1 * V₀.invOfUnit 1 := by
            apply (isUnit_iff_constantCoeff.mpr (by rw [hWV1]; exact isUnit_one)).mul_left_cancel
            rw [mul_invOfUnit _ 1 hWV1,
              show (W * V₀) * (W.invOfUnit 1 * V₀.invOfUnit 1) =
                (W * W.invOfUnit 1) * (V₀ * V₀.invOfUnit 1) by ring,
              mul_invOfUnit W 1 hW1, mul_invOfUnit V₀ 1 hV₀1, mul_one]
          refine ⟨W * V₀, hWV1, integralCoeffs_mul hW hV₀,
            hWV_inv ▸ integralCoeffs_mul hWinv hV₀inv, ?_⟩
          rw [Finset.biUnion_insert, hWeq, hV₀eq, Finset.prod_insert hc]
          ring
      obtain ⟨V, hV1, hV, hVinv, hVeq⟩ := hpair_split S ha
      -- Combine `face ((insert a S).biUnion B) F = subsetPairQuotient F (S.biUnion B) (B a) * face (S.biUnion B) F * face (B a) F`.
      have h1_SBa : constantCoeff (face (S.biUnion B) F * face (B a) F) = 1 := by
        simp [const_face, hF]
      have hface_step :
          face ((insert a S).biUnion B) F =
            subsetPairQuotient F (S.biUnion B) (B a) * (face (S.biUnion B) F * face (B a) F) := by
        rw [Finset.biUnion_insert, Finset.union_comm, subsetPairQuotient, mul_assoc,
          invOfUnit_mul _ 1 h1_SBa, mul_one]
      have hU_mul1 : constantCoeff (V * U₀) = 1 := by simp [hV1, hU₀1]
      have hU_mul_inv : (V * U₀).invOfUnit 1 = V.invOfUnit 1 * U₀.invOfUnit 1 := by
        apply (isUnit_iff_constantCoeff.mpr (by rw [hU_mul1]; exact isUnit_one)).mul_left_cancel
        rw [mul_invOfUnit _ 1 hU_mul1,
          show (V * U₀) * (V.invOfUnit 1 * U₀.invOfUnit 1) =
            (V * V.invOfUnit 1) * (U₀ * U₀.invOfUnit 1) by ring,
          mul_invOfUnit V 1 hV1, mul_invOfUnit U₀ 1 hU₀1, mul_one]
      refine ⟨V * U₀, hU_mul1, integralCoeffs_mul hV hU₀,
        hU_mul_inv ▸ integralCoeffs_mul hVinv hU₀inv, ?_⟩
      -- Rearrange ordered pairs in `insert a S`: split `S` into `{i ∈ S | i < a}` and `{i ∈ S | a < i}`.
      have hpair_symm (i j : ι) : subsetPairQuotient F (B i) (B j) = subsetPairQuotient F (B j) (B i) := by
        simp only [subsetPairQuotient, Finset.union_comm, mul_comm (face (B i) F)]
      have hprod_S :
          ∏ i ∈ S, subsetPairQuotient F (B i) (B a) =
            (∏ j ∈ (insert a S).filter (a < ·), subsetPairQuotient F (B a) (B j)) *
              (∏ i ∈ S.filter (· < a), subsetPairQuotient F (B i) (B a)) := by
        have hpart : S = S.filter (a < ·) ∪ S.filter (· < a) := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hi
            rcases lt_or_gt_of_ne (fun hia : i = a ↦ ha (hia ▸ hi)) with hlt | hgt
            · exact Or.inr ⟨hi, hlt⟩
            · exact Or.inl ⟨hi, hgt⟩
          · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
        have hdisj_lr : Disjoint (S.filter (a < ·)) (S.filter (· < a)) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          exact lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
        have hfilt_a : (insert a S).filter (a < ·) = S.filter (a < ·) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hi, hlt⟩
            · exact absurd hlt (lt_irrefl _)
            · exact ⟨hi, hlt⟩
          · rintro ⟨hi, hlt⟩; exact ⟨Or.inr hi, hlt⟩
        have hsym : ∏ j ∈ S.filter (a < ·), subsetPairQuotient F (B a) (B j) =
            ∏ j ∈ S.filter (a < ·), subsetPairQuotient F (B j) (B a) :=
          Finset.prod_congr rfl fun j _ ↦ hpair_symm a j
        rw [hfilt_a, hsym, ← Finset.prod_union hdisj_lr, ← hpart]
      have hprod_insert :
          ∏ i ∈ insert a S, ∏ j ∈ (insert a S).filter (i < ·), subsetPairQuotient F (B i) (B j) =
            (∏ j ∈ (insert a S).filter (a < ·), subsetPairQuotient F (B a) (B j)) *
              ((∏ i ∈ S.filter (· < a), subsetPairQuotient F (B i) (B a)) *
                (∏ i ∈ S, ∏ j ∈ S.filter (i < ·), subsetPairQuotient F (B i) (B j))) := by
        rw [Finset.prod_insert ha]
        congr 1
        have hterm (i : ι) (_ : i ∈ S) :
            ∏ j ∈ (insert a S).filter (i < ·), subsetPairQuotient F (B i) (B j) =
              (if i < a then subsetPairQuotient F (B i) (B a) else 1) *
                ∏ j ∈ S.filter (i < ·), subsetPairQuotient F (B i) (B j) := by
          by_cases hia : i < a
          · rw [ite_eq_left hia, show (insert a S).filter (i < ·) = insert a (S.filter (i < ·)) by
              ext j; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hj, hlt⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hj, hlt⟩
              · rintro (rfl | ⟨hj, hlt⟩)
                · exact ⟨Or.inl rfl, hia⟩
                · exact ⟨Or.inr hj, hlt⟩,
              Finset.prod_insert (by simp [ha])]
          · rw [ite_eq_right hia, one_mul]
            congr 1
            ext j; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hj, hlt⟩
              · exact absurd hlt hia
              · exact ⟨hj, hlt⟩
            · rintro ⟨hj, hlt⟩; exact ⟨Or.inr hj, hlt⟩
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_ite,
          Finset.prod_const_one, mul_one]
      rw [hface_step, hVeq, hF₀, Finset.prod_insert ha, hprod_insert, hprod_S]
      ring
  obtain ⟨U, hU1, hU, hUinv, hFeq⟩ := hS Finset.univ
  have huniv : Finset.univ.biUnion B = (Finset.univ : Finset R) := by
    ext r; simp [B]
  have hface_univ : face (Finset.univ : Finset R) F = F := by
    ext d; simp [coeff_face]
  rw [huniv, hface_univ] at hFeq
  exact ⟨U, hU1, hU, hUinv, hFeq⟩

/-- **Restriction of a pair-block quotient to `X ⊕ Y`:** for two disjoint subsets embedded via
`e : X ⊕ Y ↪ R`, returns `B(X, Y) = F(X + Y) / (F(X) * F(Y))` in `MvPowerSeries (X ⊕ Y) K`. -/
noncomputable def blockPairMixed (F : MvPowerSeries R K) (e : X ⊕ Y ↪ R) :
    MvPowerSeries (X ⊕ Y) K :=
  let G := killCompl e F
  G * (blockScale 1 0 G * blockScale 0 1 G).invOfUnit 1

private lemma killCompl_subsetPairQuotient [Fintype R] [DecidableEq R]
    {F : MvPowerSeries R K} (hF : constantCoeff F = 1)
    {A B : Finset R} (hAB : Disjoint A B) (e : ↥A ⊕ ↥B ↪ R)
    (heL : ∀ x : ↥A, e (.inl x) = x.1) (heR : ∀ y : ↥B, e (.inr y) = y.1) :
    killCompl e (subsetPairQuotient F A B) = blockPairMixed F e := by
  have hface_AB : killCompl e (face (A ∪ B) F) = killCompl e F := by
    rw [face, killCompl_rescale]
    have h1 : rescale (1 : ↥A ⊕ ↥B → K) (killCompl e F) = killCompl e F := by
      rw [rescale_one, RingHom.id_apply]
    refine (congrArg (fun f ↦ rescale f _) (funext fun z ↦ ?_)).trans h1
    cases z with
    | inl x => simp [heL x, x.2]
    | inr y => simp [heR y, y.2]
  have hface_A : killCompl e (face A F) = blockScale 1 0 (killCompl e F) := by
    rw [face, killCompl_rescale, blockScale]
    refine congrArg (fun f ↦ rescale f _) (funext fun z ↦ ?_)
    cases z with
    | inl x => simp [heL x, x.2]
    | inr y =>
      have hy : y.1 ∉ A := disjoint_right.1 hAB y.2
      simp [heR y, hy]
  have hface_B : killCompl e (face B F) = blockScale 0 1 (killCompl e F) := by
    rw [face, killCompl_rescale, blockScale]
    refine congrArg (fun f ↦ rescale f _) (funext fun z ↦ ?_)
    cases z with
    | inl x =>
      have hx : x.1 ∉ B := disjoint_left.1 hAB x.2
      simp [heL x, hx]
    | inr y => simp [heR y, y.2]
  have h1_AB : constantCoeff (face A F * face B F) = 1 := by simp [const_face, hF]
  have hkill_inv : killCompl e ((face A F * face B F).invOfUnit 1) =
      (killCompl e (face A F * face B F)).invOfUnit 1 := by
    have h1' : constantCoeff (killCompl e (face A F * face B F)) = 1 :=
      (const_killCompl e _).trans h1_AB
    apply (isUnit_iff_constantCoeff.mpr (by rw [h1']; exact isUnit_one)).mul_left_cancel
    rw [← map_mul, mul_invOfUnit _ 1 h1_AB, map_one, mul_invOfUnit _ 1 h1']
  unfold subsetPairQuotient blockPairMixed
  dsimp only
  rw [map_mul, hface_AB, hkill_inv, map_mul, hface_A, hface_B]

/-- **Scalar-additivity defect `(C)` derived directly from `HasIntegralCube` (JR-002 §6):**
for any `F : MvPowerSeries R K` (`constantCoeff F = 1`, `HasIntegralCube F`), any disjoint block
embedding `e : X ⊕ Y ↪ R`, and any `β, δ : K` with `‖β‖ ≤ 1, ‖δ‖ ≤ 1`,
`blockScalarDefect (blockPairMixed F e) β δ` has integral coefficients! -/
theorem HasIntegralCube.integral_blockScalarDefect [IsUltrametricDist K] [Finite R]
    {F : MvPowerSeries R K} (h : HasIntegralCube F) (hF : constantCoeff F = 1)
    (e : X ⊕ Y ↪ R) {β δ : K} (hβ : ‖β‖ ≤ 1) (hδ : ‖δ‖ ≤ 1) :
    IntegralCoeffs (blockScalarDefect (blockPairMixed F e) β δ) := by
  classical
  let z (i : Fin 3) (r : R) : K :=
    if hr : ∃ x : X, e (.inl x) = r then
      match i with | 0 => β | 1 => δ | 2 => 0
    else if ∃ y : Y, e (.inr y) = r then
      match i with | 0 => 0 | 1 => 0 | 2 => 1
    else 0
  have hz (i : Fin 3) (r : R) : ‖z i r‖ ≤ 1 := by
    dsimp only [z]
    split_ifs <;> fin_cases i <;> simp [hβ, hδ]
  obtain ⟨U, hU, eq⟩ := h.dilations z hz
  have h' := eq.map (killCompl e).toMonoidHom
  let G := killCompl e F
  have hG : constantCoeff G = 1 := (const_killCompl e F).trans hF
  have pull (S : Finset (Fin 3)) :
      killCompl e (rescale (fun r ↦ ∑ i ∈ S, z i r) F) =
        blockScale (∑ i ∈ S, match i with | 0 => β | 1 => δ | 2 => 0)
          (∑ i ∈ S, match i with | 0 => 0 | 1 => 0 | 2 => 1) G := by
    rw [killCompl_rescale, blockScale]
    refine congrArg (fun f ↦ rescale f _) (funext fun w ↦ ?_)
    cases w with
    | inl x =>
      simp only [Function.comp_apply, Sum.elim_inl]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hex : ∃ x₁ : X, e (.inl x₁) = e (.inl x) := ⟨x, rfl⟩
      simp only [z, dite_eq_left hex]
    | inr y =>
      simp only [Function.comp_apply, Sum.elim_inr]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnot : ¬∃ x : X, e (.inl x) = e (.inr y) := by
        rintro ⟨x, hx⟩
        have hsum := e.injective hx
        cases hsum
      have hex : ∃ y₁ : Y, e (.inr y₁) = e (.inr y) := ⟨y, rfl⟩
      simp only [z, dite_eq_right hnot, ite_eq_left hex]
  have hcube_G :
      blockScale (β + δ) 1 G * (blockScale β 0 G * blockScale δ 0 G * blockScale 0 1 G) =
        (blockScale β 1 G * blockScale (β + δ) 0 G * blockScale δ 1 G) * killCompl e U := by
    have univ3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    change CubeEquation (fun S ↦ killCompl e (rescale (fun r ↦ ∑ i ∈ S, z i r) F)) (killCompl e U) at h'
    simp only [CubeEquation, pull, univ3] at h'
    simpa [add_zero, zero_add] using h'
  -- Express `blockScalarDefect (blockPairMixed F e) β δ` directly as `killCompl e U`!
  let B := blockPairMixed F e
  have hB_def : B * (blockScale 1 0 G * blockScale 0 1 G) = G := by
    have h1 : constantCoeff (blockScale 1 0 G * blockScale 0 1 G) = 1 := by
      simp [blockScale_const, hG]
    dsimp only [B, blockPairMixed]
    rw [mul_assoc, invOfUnit_mul _ 1 h1, mul_one]
  have hB_scale (a : K) :
      blockScale a 1 B * (blockScale a 0 G * blockScale 0 1 G) = blockScale a 1 G := by
    have h1 := congrArg (blockScale a 1) hB_def
    simpa only [map_mul, blockScale_blockScale, mul_one, mul_zero, one_mul, zero_mul] using h1
  have hB1 : constantCoeff B = 1 := by
    have h1 := congrArg constantCoeff hB_def
    simpa [blockScale_const, hG] using h1
  have h_prod1 : constantCoeff (blockScale β 1 B * blockScale δ 1 B) = 1 := by
    simp [blockScale_const, hB1]
  have h_eq : blockScalarDefect B β δ = killCompl e U := by
    unfold blockScalarDefect
    have hu1 : IsUnit (blockScale β 1 B * blockScale δ 1 B) :=
      isUnit_iff_constantCoeff.mpr (by rw [h_prod1]; exact isUnit_one)
    have h1_a : constantCoeff (blockScale (β + δ) 0 G * blockScale 0 1 G) = 1 := by
      simp [blockScale_const, hG]
    have h1_b : constantCoeff (blockScale β 0 G * blockScale 0 1 G) = 1 := by
      simp [blockScale_const, hG]
    have h1_c : constantCoeff (blockScale δ 0 G * blockScale 0 1 G) = 1 := by
      simp [blockScale_const, hG]
    apply hu1.mul_right_cancel
    apply (isUnit_iff_constantCoeff.mpr (by rw [h1_a]; exact isUnit_one)).mul_right_cancel
    apply (isUnit_iff_constantCoeff.mpr (by rw [h1_b]; exact isUnit_one)).mul_right_cancel
    apply (isUnit_iff_constantCoeff.mpr (by rw [h1_c]; exact isUnit_one)).mul_right_cancel
    rw [mul_assoc (blockScale (β + δ) 1 B), invOfUnit_mul _ 1 h_prod1, mul_one]
    calc blockScale (β + δ) 1 B * (blockScale (β + δ) 0 G * blockScale 0 1 G) *
          (blockScale β 0 G * blockScale 0 1 G) * (blockScale δ 0 G * blockScale 0 1 G)
        = blockScale (β + δ) 1 G * (blockScale β 0 G * blockScale 0 1 G) *
          (blockScale δ 0 G * blockScale 0 1 G) := by rw [hB_scale (β + δ)]
      _ = (blockScale (β + δ) 1 G * (blockScale β 0 G * blockScale δ 0 G * blockScale 0 1 G)) *
          blockScale 0 1 G := by ring
      _ = ((blockScale β 1 G * blockScale (β + δ) 0 G * blockScale δ 1 G) * killCompl e U) *
          blockScale 0 1 G := by rw [hcube_G]
      _ = killCompl e U * (blockScale β 1 G * blockScale δ 1 G) *
          (blockScale (β + δ) 0 G * blockScale 0 1 G) := by ring
      _ = killCompl e U * (blockScale β 1 B * blockScale δ 1 B) *
          (blockScale (β + δ) 0 G * blockScale 0 1 G) *
          (blockScale β 0 G * blockScale 0 1 G) * (blockScale δ 0 G * blockScale 0 1 G) := by
          rw [← hB_scale β, ← hB_scale δ]; ring
  rw [h_eq]
  intro d
  exact hU (d.embDomain e)

/-- **MASTER JR-002 §6 BLOCK THEOREM (`integral_rescale_of_hasIntegralCube_blocks`):**
replaces G1 completely! Given `F : MvPowerSeries R K` (`constantCoeff F = 1`) partitioned into
blocks `block : R → ι` with block scales `a : ι → K` (`‖a i‖ ≤ 1`), `F.rescale (fun r ↦ a (block r))`
has integral coefficients provided ONLY:
1. **(i) `hCube : HasIntegralCube F`** (the full cube defect is integral on the initial scaled
   variables — supplies BOTH the finite pair-block factorization AND every scalar defect `(C)`);
2. **(ii) Pure-block integrality:** each single-block restriction `face (blockSet i) F` is integral
   at its block scale `a i`;
3. **(iii) Pair-block scalar adjunction:** for each pair of distinct blocks `i < j`, EITHER
   `blockScale (a i) (a j) B_ij` is already integral, OR there exist scalar-on-blocks adjunction
   pairs `(α₀, β₀)` (`0 < ‖α₀‖ = ‖β₀‖ < 1`) and `(α₁, β₁)` (`‖α₁‖ ≤ 1, ‖β₁‖ ≤ 1`) with
   `‖a i‖ * ‖a j‖ ≤ min ‖α₀‖ ‖α₁ - β₁‖` (leaving heavy blocks at `a i = 1`, shrinking ONLY light blocks!). -/
theorem integral_rescale_of_hasIntegralCube_blocks
    [IsUltrametricDist K] [Fintype R] [DecidableEq R] [Fintype ι] [LinearOrder ι]
    {F : MvPowerSeries R K} (hF : constantCoeff F = 1) (hCube : HasIntegralCube F)
    (block : R → ι) {a : ι → K} (ha : ∀ i, ‖a i‖ ≤ 1)
    (hPure : ∀ i : ι, IntegralCoeffs (rescale (fun r ↦ a (block r))
      (face (Finset.univ.filter fun r ↦ block r = i) F)))
    (hPair : ∀ (i j : ι) (hij : i < j),
      let Ai : Finset R := Finset.univ.filter fun r ↦ block r = i
      let Aj : Finset R := Finset.univ.filter fun r ↦ block r = j
      let e : ↥Ai ⊕ ↥Aj ↪ R :=
        ⟨Sum.elim Subtype.val Subtype.val, fun u v huv ↦ by
          cases u with
          | inl x => cases v with
            | inl y => exact congrArg Sum.inl (Subtype.ext huv)
            | inr y =>
              exfalso
              have hx : block x.1 = i := (Finset.mem_filter.1 x.2).2
              have hy : block y.1 = j := (Finset.mem_filter.1 y.2).2
              exact (ne_of_lt hij) (hx.symm.trans ((congrArg block huv).trans hy))
          | inr x => cases v with
            | inl y =>
              exfalso
              have hx : block x.1 = j := (Finset.mem_filter.1 x.2).2
              have hy : block y.1 = i := (Finset.mem_filter.1 y.2).2
              exact (ne_of_lt hij) (hy.symm.trans ((congrArg block huv.symm).trans hx))
            | inr y => exact congrArg Sum.inr (Subtype.ext huv)⟩
      let B_ij := blockPairMixed F e
      IntegralCoeffs (blockScale (a i) (a j) B_ij) ∨
        ∃ α₀ β₀ α₁ β₁ : K,
          0 < ‖α₀‖ ∧ ‖α₀‖ < 1 ∧ ‖α₀‖ = ‖β₀‖ ∧ ‖α₁‖ ≤ 1 ∧ ‖β₁‖ ≤ 1 ∧
          IntegralCoeffs (blockAdjointQuotient B_ij α₀ β₀) ∧
          IntegralCoeffs (blockAdjointQuotient B_ij α₁ β₁) ∧
          ‖a i‖ * ‖a j‖ ≤ min ‖α₀‖ ‖α₁ - β₁‖) :
    IntegralCoeffs (rescale (fun r ↦ a (block r)) F) := by
  let B : ι → Finset R := fun i ↦ Finset.univ.filter fun r ↦ block r = i
  obtain ⟨U, -, hU, -, hFac⟩ := hCube.exists_integralUnit_pairBlock_factorization hF block
  rw [hFac, map_mul, map_mul, map_prod, map_prod]
  refine integralCoeffs_mul (integralCoeffs_mul (integralCoeffs_rescale hU fun r ↦ ha (block r)) ?_) ?_
  · exact integralCoeffs_iff_mem_range.2 ((map (integers K).subtype).range.prod_mem fun i _ ↦
      integralCoeffs_iff_mem_range.1 (hPure i))
  · refine integralCoeffs_iff_mem_range.2 ((map (integers K).subtype).range.prod_mem fun i _ ↦ ?_)
    rw [map_prod]
    refine (map (integers K).subtype).range.prod_mem fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_filter.1 hj).2
    apply integralCoeffs_iff_mem_range.1
    let Ai : Finset R := B i
    let Aj : Finset R := B j
    have hdisj : Disjoint Ai Aj := by
      rw [Finset.disjoint_left]
      intro r hri hrj
      exact hij.ne (((Finset.mem_filter.1 hri).2).symm.trans (Finset.mem_filter.1 hrj).2)
    let e : ↥Ai ⊕ ↥Aj ↪ R :=
      ⟨Sum.elim Subtype.val Subtype.val, fun u v huv ↦ by
        cases u with
        | inl x => cases v with
          | inl y => exact congrArg Sum.inl (Subtype.ext huv)
          | inr y => exact absurd (((Finset.mem_filter.1 x.2).2).symm.trans
              ((congrArg block huv).trans (Finset.mem_filter.1 y.2).2)) hij.ne
        | inr x => cases v with
          | inl y => exact absurd (((Finset.mem_filter.1 y.2).2).symm.trans
              ((congrArg block huv.symm).trans (Finset.mem_filter.1 x.2).2)) hij.ne
          | inr y => exact congrArg Sum.inr (Subtype.ext huv)⟩
    have hB_ij_int : IntegralCoeffs (blockScale (a i) (a j) (blockPairMixed F e)) := by
      rcases hPair i j hij with hdir | ⟨α₀, β₀, α₁, β₁, hpos, hlt, hnorm, hα₁, hβ₁, hU', hS', huv⟩
      · exact hdir
      · have hδ : ‖α₁ - β₁‖ ≤ 1 := by
          rw [sub_eq_add_neg]
          exact (norm_add_le_max _ _).trans (max_le hα₁ (by simpa using hβ₁))
        have hC' := hCube.integral_blockScalarDefect hF e hβ₁ hδ
        have hB1 : constantCoeff (blockPairMixed F e) = 1 := by
          rw [← killCompl_subsetPairQuotient hF hdisj e (fun _ ↦ rfl) (fun _ ↦ rfl)]
          exact (const_killCompl e _).trans (const_subsetPairQuotient hF Ai Aj)
        exact integral_blockScale_of_min_threshold hB1 hpos hlt hnorm hU' hS' hC' (ha i) (ha j) huv
    -- Lift integrality of `blockScale (a i) (a j) (blockPairMixed F e)` back to `R` (supported on `Ai ∪ Aj`).
    have hkill : killCompl e (rescale (fun r ↦ a (block r)) (subsetPairQuotient F Ai Aj)) =
        blockScale (a i) (a j) (blockPairMixed F e) := by
      rw [killCompl_rescale, killCompl_subsetPairQuotient hF hdisj e (fun _ ↦ rfl) (fun _ ↦ rfl),
        blockScale]
      refine congrArg (fun f ↦ rescale f _) (funext fun w ↦ ?_)
      cases w with
      | inl x =>
        change a (block x.1) = a i
        rw [(Finset.mem_filter.1 x.2).2]
      | inr y =>
        change a (block y.1) = a j
        rw [(Finset.mem_filter.1 y.2).2]
    intro d
    by_cases hsupp : d.support ⊆ Ai ∪ Aj
    · -- Every variable in `d.support` lies in `range e`, so `d = d'.embDomain e`.
      let d' : (↥Ai ⊕ ↥Aj) →₀ ℕ :=
        d.comapDomain e e.injective.injOn
      have hd_eq : d'.embDomain e = d := by
        ext r
        by_cases hr : r ∈ Ai ∪ Aj
        · rcases Finset.mem_union.1 hr with hri | hrj
          · have h1 : e (.inl ⟨r, hri⟩) = r := rfl
            rw [← h1, Finsupp.embDomain_apply]
            simp [d']
          · have h1 : e (.inr ⟨r, hrj⟩) = r := rfl
            rw [← h1, Finsupp.embDomain_apply]
            simp [d']
        · have hr_not : r ∉ d.support := fun h ↦ hr (hsupp h)
          have hr_zero : d r = 0 := Finsupp.notMem_support_iff.1 hr_not
          have hr_not_rng : r ∉ Set.range e := by
            rintro ⟨w, rfl⟩
            cases w with
            | inl x => exact hr (Finset.mem_union_left _ x.2)
            | inr y => exact hr (Finset.mem_union_right _ y.2)
          rw [Finsupp.embDomain_of_notMem_range _ _ _ hr_not_rng, hr_zero]
      have hcoeff : coeff d (rescale (fun r ↦ a (block r)) (subsetPairQuotient F Ai Aj)) =
          coeff d' (blockScale (a i) (a j) (blockPairMixed F e)) := by
        rw [← hkill, coeff_killCompl, hd_eq]
      rw [hcoeff]
      exact hB_ij_int d'
    · -- `subsetPairQuotient F Ai Aj` is invariant under `face (Ai ∪ Aj)`, so coeffs outside `Ai ∪ Aj` vanish!
      have hface_id : face (Ai ∪ Aj) (subsetPairQuotient F Ai Aj) = subsetPairQuotient F Ai Aj := by
        have hface_sub : ∀ S : Finset R, S ⊆ Ai ∪ Aj → face (Ai ∪ Aj) (face S F) = face S F := by
          intro S hS
          ext m
          by_cases hm : m.support ⊆ S
          · simp [coeff_face, hm, hm.trans hS]
          · simp [coeff_face, hm]
        unfold subsetPairQuotient
        rw [face, map_mul]
        congr 1
        · exact hface_sub (Ai ∪ Aj) Subset.rfl
        · have h1_AB : constantCoeff (face Ai F * face Aj F) = 1 := by simp [const_face, hF]
          rw [rescale_invOfUnit _ h1_AB, map_mul]
          change (face (Ai ∪ Aj) (face Ai F) * face (Ai ∪ Aj) (face Aj F)).invOfUnit 1 = _
          rw [hface_sub Ai Finset.subset_union_left, hface_sub Aj Finset.subset_union_right]
      have h0 : coeff d (rescale (fun r ↦ a (block r)) (subsetPairQuotient F Ai Aj)) = 0 := by
        rw [← hface_id, ← face_rescale, coeff_face, ite_eq_right hsupp]
      rw [h0, norm_zero]
      exact zero_le_one

private lemma blockScale_zero_left_blockPairMixed {F : MvPowerSeries R K}
    (hF : constantCoeff F = 1) (e : X ⊕ Y ↪ R) :
    blockScale (0 : K) 1 (blockPairMixed F e) = 1 := by
  let G := killCompl e F
  have hG : constantCoeff G = 1 := (const_killCompl e F).trans hF
  have h00 : blockScale (0 : K) 0 G = 1 := by
    ext d
    by_cases hd : d = 0
    · simp [hd, coeff_zero_eq_constantCoeff_apply, hG]
    · rw [coeff_blockScale, coeff_one, ite_eq_right hd]
      have hpos : 0 < blockDegX d ∨ 0 < blockDegY d := by
        obtain ⟨z, hz⟩ := Finsupp.support_nonempty_iff.2 hd
        have hdz : 0 < d z := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hz)
        cases z with
        | inl x =>
          left
          refine lt_of_lt_of_le hdz ?_
          simpa [blockDegX, Finsupp.sum] using
            Finset.single_le_sum (f := fun w ↦ match w with | Sum.inl _ => d w | Sum.inr _ => 0)
              (fun _ _ ↦ Nat.zero_le _) hz
        | inr y =>
          right
          refine lt_of_lt_of_le hdz ?_
          simpa [blockDegY, Finsupp.sum] using
            Finset.single_le_sum (f := fun w ↦ match w with | Sum.inl _ => 0 | Sum.inr _ => d w)
              (fun _ _ ↦ Nat.zero_le _) hz
      rcases hpos with hx | hy
      · rw [zero_pow hx.ne', zero_mul, zero_mul]
      · rw [zero_pow hy.ne', mul_zero, zero_mul]
  have h1 : constantCoeff (blockScale (1 : K) 0 G * blockScale 0 1 G) = 1 := by
    simp [blockScale_const, hG]
  have h01 : constantCoeff (blockScale (0 : K) 1 G) = 1 := (blockScale_const G 0 1).trans hG
  unfold blockPairMixed
  dsimp only
  rw [map_mul, rescale_invOfUnit _ h1, map_mul]
  change blockScale 0 1 G * (blockScale 0 1 (blockScale 1 0 G) *
    blockScale 0 1 (blockScale 0 1 G)).invOfUnit 1 = 1
  rw [blockScale_blockScale, blockScale_blockScale, mul_one, mul_zero, zero_mul, one_mul,
    h00, one_mul, mul_invOfUnit _ 1 h01]

private lemma blockScale_one_one (B : MvPowerSeries (X ⊕ Y) K) :
    blockScale (1 : K) 1 B = B := by
  ext d
  rw [coeff_blockScale, one_pow, one_pow, mul_one, one_mul]

private lemma HasIntegralCube.exists_integralUnit_blockScale_natCast_left
    [IsUltrametricDist K] [Finite R]
    {F : MvPowerSeries R K} (h : HasIntegralCube F) (hF : constantCoeff F = 1)
    (e : X ⊕ Y ↪ R) (n : ℕ) :
    ∃ U : MvPowerSeries (X ⊕ Y) K, constantCoeff U = 1 ∧ IntegralCoeffs U ∧
      IntegralCoeffs (U.invOfUnit 1) ∧
      blockScale (n : K) 1 (blockPairMixed F e) = U * (blockPairMixed F e) ^ n := by
  let B := blockPairMixed F e
  have hB1 : constantCoeff B = 1 := by
    have hG : constantCoeff (killCompl e F) = 1 := (const_killCompl e F).trans hF
    simp [B, blockPairMixed, blockScale_const, hG]
  induction n with
  | zero =>
    refine ⟨1, map_one _, fun d ↦ by by_cases hd : d = 0 <;> simp [hd, coeff_one],
      by rw [show (1 : MvPowerSeries (X ⊕ Y) K).invOfUnit 1 = 1 from by
        apply isUnit_one.mul_left_cancel; rw [mul_invOfUnit 1 1 rfl, mul_one]]
         intro d; by_cases hd : d = 0 <;> simp [hd, coeff_one], ?_⟩
    simpa [B] using blockScale_zero_left_blockPairMixed hF e
  | succ n ih =>
    obtain ⟨U₀, hU₀1, hU₀, hU₀inv, hEq⟩ := ih
    let D := blockScalarDefect B (n : K) 1
    have hD : IntegralCoeffs D :=
      h.integral_blockScalarDefect hF e (IsUltrametricDist.norm_natCast_le_one K n) (by simp)
    have hD1 : constantCoeff D = 1 := by
      simp [D, blockScalarDefect, blockScale_const, hB1]
    have hDinv : IntegralCoeffs (D.invOfUnit 1) :=
      integralCoeffs_cancel hD1 hD (by
        rw [invOfUnit_mul D 1 hD1]
        intro d; by_cases hd : d = 0 <;> simp [hd, coeff_one])
    have hstep : blockScale ((n + 1 : ℕ) : K) 1 B = D * (blockScale (n : K) 1 B * B) := by
      have h1 : constantCoeff (blockScale (n : K) 1 B * B) = 1 := by
        simp [blockScale_const, hB1]
      rw [Nat.cast_add, Nat.cast_one]
      dsimp only [D, blockScalarDefect]
      rw [blockScale_one_one, mul_assoc, invOfUnit_mul _ 1 h1, mul_one]
    have hDU1 : constantCoeff (D * U₀) = 1 := by simp [hD1, hU₀1]
    have hDUinv : (D * U₀).invOfUnit 1 = D.invOfUnit 1 * U₀.invOfUnit 1 := by
      apply (isUnit_iff_constantCoeff.mpr (by rw [hDU1]; exact isUnit_one)).mul_left_cancel
      rw [mul_invOfUnit _ 1 hDU1,
        show (D * U₀) * (D.invOfUnit 1 * U₀.invOfUnit 1) =
          (D * D.invOfUnit 1) * (U₀ * U₀.invOfUnit 1) by ring,
        mul_invOfUnit D 1 hD1, mul_invOfUnit U₀ 1 hU₀1, mul_one]
    refine ⟨D * U₀, hDU1, integralCoeffs_mul hD hU₀, hDUinv ▸ integralCoeffs_mul hDinv hU₀inv, ?_⟩
    rw [hstep, hEq, pow_succ]
    ring

/-- **Automatic elimination of hypothesis `(U)` in JR-002 §§4, 6 from `HasIntegralCube` alone:**
for any normalized `F : MvPowerSeries R K` (`HasIntegralCube F`), any disjoint block embedding
`e : X ⊕ Y ↪ R`, and any natural number `n : ℕ` (in particular `n = p` over `ℂ_[p]`!),
the scalar block adjoint quotient `B(n X, Y) / B(X, n Y)` is AUTOMATICALLY an integral unit! -/
theorem HasIntegralCube.integral_blockAdjointQuotient_natCast
    [IsUltrametricDist K] [Finite R]
    {F : MvPowerSeries R K} (h : HasIntegralCube F) (hF : constantCoeff F = 1)
    (e : X ⊕ Y ↪ R) (n : ℕ) :
    IntegralCoeffs (blockAdjointQuotient (blockPairMixed F e) (n : K) (n : K)) := by
  let B := blockPairMixed F e
  obtain ⟨UL, hUL1, hUL, _, hEqL⟩ := h.exists_integralUnit_blockScale_natCast_left hF e n
  let e' : Y ⊕ X ↪ R := (Equiv.sumComm Y X).toEmbedding.trans e
  obtain ⟨UR', hUR'1, hUR', hUR'inv, hEqR'⟩ := h.exists_integralUnit_blockScale_natCast_left hF e' n
  -- Transport `hEqR'` along `sw = killCompl (Equiv.sumComm X Y).toEmbedding : MvPowerSeries (Y ⊕ X) K →ₐ[K] MvPowerSeries (X ⊕ Y) K`.
  let sw := killCompl (R := K) (Equiv.sumComm X Y).toEmbedding
  have hsw_kill : sw (killCompl e' F) = killCompl e F := by
    ext d
    rw [coeff_killCompl, coeff_killCompl, coeff_killCompl]
    refine congrArg (fun m ↦ coeff m F) ?_
    ext r
    by_cases hr : r ∈ Set.range e
    · obtain ⟨w, rfl⟩ := hr
      have hw : e' ((Equiv.sumComm X Y) w) = e w := by
        simp [e', Function.Embedding.trans_apply]
      rw [Finsupp.embDomain_apply_self]
      conv_lhs => rw [← hw]
      rw [Finsupp.embDomain_apply_self]
      exact Finsupp.embDomain_apply_self (Equiv.sumComm X Y).toEmbedding d w
    · have hr' : r ∉ Set.range e' := by
        rintro ⟨z, rfl⟩; exact hr ⟨Equiv.sumComm Y X z, rfl⟩
      rw [Finsupp.embDomain_of_notMem_range _ _ _ hr', Finsupp.embDomain_of_notMem_range _ _ _ hr]
  have hsw_scale (α β : K) (H : MvPowerSeries (Y ⊕ X) K) :
      sw (blockScale α β H) = blockScale β α (sw H) := by
    rw [show sw = killCompl (Equiv.sumComm X Y).toEmbedding from rfl, blockScale, killCompl_rescale, blockScale]
    refine congrArg (fun f ↦ rescale f _) (funext fun w ↦ by cases w <;> rfl)
  have hsw_B : sw (blockPairMixed F e') = B := by
    let G' := killCompl e' F
    have hG' : constantCoeff G' = 1 := (const_killCompl e' F).trans hF
    have h1' : constantCoeff (blockScale (1 : K) 0 G' * blockScale 0 1 G') = 1 := by
      simp [blockScale_const, hG']
    have hsw_inv : sw ((blockScale (1 : K) 0 G' * blockScale 0 1 G').invOfUnit 1) =
        (sw (blockScale (1 : K) 0 G' * blockScale 0 1 G')).invOfUnit 1 := by
      have h1sw : constantCoeff (sw (blockScale (1 : K) 0 G' * blockScale 0 1 G')) = 1 :=
        (const_killCompl _ _).trans h1'
      apply (isUnit_iff_constantCoeff.mpr (by rw [h1sw]; exact isUnit_one)).mul_left_cancel
      rw [← map_mul, mul_invOfUnit _ 1 h1', map_one, mul_invOfUnit _ 1 h1sw]
    unfold B blockPairMixed
    dsimp only
    rw [map_mul, hsw_kill, hsw_inv, map_mul, hsw_scale, hsw_scale, hsw_kill, mul_comm (blockScale 0 1 _)]
  have hEqR : blockScale 1 (n : K) B = sw UR' * B ^ n := by
    have h1 := congrArg sw hEqR'
    rwa [hsw_scale, map_mul, map_pow, hsw_B] at h1
  have hUR_inv : IntegralCoeffs ((sw UR').invOfUnit 1) := by
    have hsw_inv : (sw UR').invOfUnit 1 = sw (UR'.invOfUnit 1) := by
      have h1sw : constantCoeff (sw UR') = 1 := (const_killCompl _ _).trans hUR'1
      apply (isUnit_iff_constantCoeff.mpr (by rw [h1sw]; exact isUnit_one)).mul_left_cancel
      rw [mul_invOfUnit _ 1 h1sw, ← map_mul, mul_invOfUnit UR' 1 hUR'1, map_one]
    rw [hsw_inv]
    intro d
    rw [coeff_killCompl]
    exact hUR'inv _
  have hB1 : constantCoeff B = 1 := by
    have hG : constantCoeff (killCompl e F) = 1 := (const_killCompl e F).trans hF
    simp [B, blockPairMixed, blockScale_const, hG]
  have h_eq : blockAdjointQuotient B (n : K) (n : K) = UL * (sw UR').invOfUnit 1 := by
    unfold blockAdjointQuotient
    have h1n : constantCoeff (blockScale 1 (n : K) B) = 1 := (blockScale_const B 1 _).trans hB1
    have h1UR : constantCoeff (sw UR') = 1 := (const_killCompl _ _).trans hUR'1
    apply (isUnit_iff_constantCoeff.mpr (by rw [h1n]; exact isUnit_one)).mul_right_cancel
    rw [mul_assoc, invOfUnit_mul _ 1 h1n, mul_one, hEqL, hEqR]
    calc UL * B ^ n = UL * ((sw UR').invOfUnit 1 * sw UR') * B ^ n := by
          rw [invOfUnit_mul _ 1 h1UR, mul_one]
      _ = UL * (sw UR').invOfUnit 1 * (sw UR' * B ^ n) := by ring
  rw [h_eq]
  exact integralCoeffs_mul hUL hUR_inv

/-- **G4 dyadic-safe pure-block integrality from a norm-similitude power identity (`#1908 07:12Z`,
`VacuumDescent:2122`):**
over ANY ultrametric normed field `K` (including `ℂ_[2]` at `p = 2`!), if `U : MvPowerSeries X K`
(`constantCoeff U = 1`) satisfies `U.rescale a = Q * U ^ M` where `IntegralCoeffs Q`,
`‖(M : K)‖ < 1` (e.g. `p ∣ M` in `ℂ_[p]`), and `∀ x, ‖a x - 1‖ < 1` (e.g. `a x ≡ 1 mod p`),
then `IntegralCoeffs U` holds with ZERO shrinking — including at `p = 2`! -/
theorem integral_of_normSimilitude_power_eq [IsUltrametricDist K] [Finite X]
    {U Q : MvPowerSeries X K} (hU1 : constantCoeff U = 1) (hQ : IntegralCoeffs Q)
    {M : ℕ} (hM : ‖(M : K)‖ < 1) {a : X → K} (ha : ∀ x, ‖a x - 1‖ < 1)
    (heq : U.rescale a = Q * U ^ M) :
    IntegralCoeffs U := by
  classical
  have hQ1 : constantCoeff Q = 1 := by
    have hc := congrArg constantCoeff heq
    rw [const_rescale, hU1, map_mul, map_pow, hU1, one_pow, mul_one] at hc
    exact hc.symm
  -- Helper: if `‖u - 1‖ < 1` and `‖v - 1‖ < 1`, then `‖u * v - 1‖ < 1`.
  have hmul_lt1 {u v : K} (hu : ‖u - 1‖ < 1) (hv : ‖v - 1‖ < 1) : ‖u * v - 1‖ < 1 := by
    have hu1 : ‖u‖ ≤ 1 := by
      have h1 := norm_add_le_max (u - 1) 1
      rw [sub_add_cancel, norm_one] at h1
      exact h1.trans (max_le hu.le le_rfl)
    have hsplit : u * v - 1 = u * (v - 1) + (u - 1) := by ring
    rw [hsplit]
    exact (norm_add_le_max _ _).trans_lt (max_lt
      (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hu1).trans_lt hv) hu)
  have hpow_lt1 {u : K} (hu : ‖u - 1‖ < 1) (k : ℕ) : ‖u ^ k - 1‖ < 1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; exact hmul_lt1 ih hu
  have hprod_lt1 (d : X →₀ ℕ) : ‖d.prod (fun x n ↦ a x ^ n) - 1‖ < 1 := by
    rw [Finsupp.prod]
    induction d.support using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx]
      exact hmul_lt1 (hpow_lt1 (ha x) (d x)) ih
  have hunit_norm (d : X →₀ ℕ) : ‖d.prod (fun x n ↦ a x ^ n) - (M : K)‖ = 1 := by
    have hsub : ‖(d.prod (fun x n ↦ a x ^ n) - 1) - (M : K)‖ < 1 := by
      rw [sub_eq_add_neg]
      exact (norm_add_le_max _ _).trans_lt (max_lt (hprod_lt1 d) (by simpa using hM))
    have hsplit : d.prod (fun x n ↦ a x ^ n) - (M : K) =
        1 + ((d.prod (fun x n ↦ a x ^ n) - 1) - (M : K)) := by ring
    rw [hsplit, norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hsub.ne'),
      norm_one, max_eq_left hsub.le]
  -- Helper: if `∀ y < d, ‖coeff y U‖ ≤ 1`, then for every `k : ℕ`:
  -- (a) `∀ y < d, ‖coeff y (U ^ k)‖ ≤ 1`, and (b) for `d ≠ 0`, `‖coeff d (U ^ k) - k * coeff d U‖ ≤ 1`.
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    by_cases hd : d = 0
    · rw [hd, coeff_zero_eq_constantCoeff_apply, hU1, norm_one]
    · have hpow_step : ∀ k : ℕ,
          (∀ y < d, ‖coeff y (U ^ k)‖ ≤ 1) ∧ ‖coeff d (U ^ k) - (k : K) * coeff d U‖ ≤ 1 := by
        intro k
        induction k with
        | zero =>
          refine ⟨fun y _ ↦ by by_cases hy : y = 0 <;> simp [hy, coeff_one], ?_⟩
          simp [coeff_one, hd]
        | succ k ihk =>
          refine ⟨fun y hy ↦ ?_, ?_⟩
          · rw [pow_succ, coeff_mul]
            refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx ↦ ?_
            have hadd : x.1 + x.2 = y := mem_antidiagonal.mp hx
            have hx1 : x.1 < d := lt_of_le_of_lt (hadd ▸ le_self_add) hy
            have hx2 : x.2 < d := lt_of_le_of_lt (hadd ▸ le_add_self) hy
            rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (ihk.1 x.1 hx1)).trans (ih x.2 hx2)
          · have hm1 : (d, 0) ∈ antidiagonal d := mem_antidiagonal.mpr (add_zero d)
            have hm2 : (0, d) ∈ (antidiagonal d).erase (d, 0) :=
              Finset.mem_erase.2 ⟨fun h ↦ hd (Prod.mk.inj h).1.symm, mem_antidiagonal.mpr (zero_add d)⟩
            have hsplit : coeff d (U ^ (k + 1)) - ((k + 1 : ℕ) : K) * coeff d U =
                (coeff d (U ^ k) - (k : K) * coeff d U) +
                  ∑ x ∈ ((antidiagonal d).erase (d, 0)).erase (0, d),
                    coeff x.1 (U ^ k) * coeff x.2 U := by
              rw [pow_succ, coeff_mul, ← Finset.add_sum_erase _ _ hm1,
                ← Finset.add_sum_erase _ _ hm2]
              have hcU : coeff 0 U = 1 := hU1
              have hcUk : coeff 0 (U ^ k) = 1 := by
                rw [coeff_zero_eq_constantCoeff_apply, map_pow, hU1, one_pow]
              rw [hcU, hcUk, mul_one, one_mul, Nat.cast_add, Nat.cast_one]
              ring
            rw [hsplit]
            refine (norm_add_le_max _ _).trans (max_le ihk.2 ?_)
            refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx ↦ ?_
            have hx_ne2 : x ≠ (0, d) := Finset.ne_of_mem_erase hx
            have hx_er : x ∈ (antidiagonal d).erase (d, 0) := Finset.mem_of_mem_erase hx
            have hx_ne1 : x ≠ (d, 0) := Finset.ne_of_mem_erase hx_er
            have hadd : x.1 + x.2 = d := mem_antidiagonal.mp (Finset.mem_of_mem_erase hx_er)
            have hx1 : x.1 < d := lt_of_le_of_ne (hadd ▸ le_self_add) fun he ↦
              hx_ne1 (Prod.ext he (by simpa [he] using hadd))
            have hx2 : x.2 < d := lt_of_le_of_ne (hadd ▸ le_add_self) fun he ↦
              hx_ne2 (Prod.ext (by simpa [he] using hadd) he)
            rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (ihk.1 x.1 hx1)).trans (ih x.2 hx2)
      have hQU : ‖coeff d (Q * U ^ M) - (M : K) * coeff d U‖ ≤ 1 := by
        have hm0 : (0, d) ∈ antidiagonal d := mem_antidiagonal.mpr (zero_add d)
        have hsplit : coeff d (Q * U ^ M) - (M : K) * coeff d U =
            (coeff d (U ^ M) - (M : K) * coeff d U) +
              ∑ x ∈ (antidiagonal d).erase (0, d), coeff x.1 Q * coeff x.2 (U ^ M) := by
          rw [coeff_mul, ← Finset.add_sum_erase _ _ hm0, show coeff 0 Q = 1 from hQ1, one_mul]
          ring
        rw [hsplit]
        refine (norm_add_le_max _ _).trans (max_le (hpow_step M).2 ?_)
        refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx ↦ ?_
        have hadd : x.1 + x.2 = d := mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
        have hx2 : x.2 < d := lt_of_le_of_ne (hadd ▸ le_add_self) fun he ↦
          (Finset.ne_of_mem_erase hx) (Prod.ext (by simpa [he] using hadd) he)
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hQ x.1)).trans ((hpow_step M).1 x.2 hx2)
      have hdiff : (d.prod (fun x n ↦ a x ^ n) - (M : K)) * coeff d U =
          coeff d (Q * U ^ M) - (M : K) * coeff d U := by
        rw [sub_mul, ← coeff_rescale, heq]
      have hnorm := congrArg norm hdiff
      rw [norm_mul, hunit_norm d, one_mul] at hnorm
      exact hnorm.le.trans hQU

/-- **MASTER JR-002 §6+§8 BLOCK THEOREM OVER `ℂ_[p]` (ZERO `(U)`, ZERO `(C)`, ZERO G1):**
over `ℂ_[p]` for ANY prime `p` (including `p = 2`), `F.rescale (fun r ↦ a (block r))` is integral
provided ONLY:
1. `hCube : HasIntegralCube F` (supplies G1 pair-block factorization, `(C)`, AND `(U)` at `α₀ = β₀ = p`!);
2. `hPure`: each single-block restriction `face (B i) F` is integral at its block scale `a i`;
3. `hPair`: for each distinct pair `i < j`, EITHER `blockScale (a i) (a j) B_ij` is already integral,
   OR there is ONE separating pair `(α₁, β₁)` (`‖α₁‖ ≤ 1, ‖β₁‖ ≤ 1`) with
   `IntegralCoeffs (blockAdjointQuotient B_ij α₁ β₁)` and `‖a i‖ * ‖a j‖ ≤ min (p⁻¹ : ℝ) ‖α₁ - β₁‖`! -/
theorem integral_rescale_of_hasIntegralCube_blocks_of_sep
    {p : ℕ} [hp : Fact p.Prime] [Fintype R] [DecidableEq R] [Fintype ι] [LinearOrder ι]
    {F : MvPowerSeries R ℂ_[p]} (hF : constantCoeff F = 1) (hCube : HasIntegralCube F)
    (block : R → ι) {a : ι → ℂ_[p]} (ha : ∀ i, ‖a i‖ ≤ 1)
    (hPure : ∀ i : ι, IntegralCoeffs (rescale (fun r ↦ a (block r))
      (face (Finset.univ.filter fun r ↦ block r = i) F)))
    (hPair : ∀ (i j : ι) (hij : i < j),
      let Ai : Finset R := Finset.univ.filter fun r ↦ block r = i
      let Aj : Finset R := Finset.univ.filter fun r ↦ block r = j
      let e : ↥Ai ⊕ ↥Aj ↪ R :=
        ⟨Sum.elim Subtype.val Subtype.val, fun u v huv ↦ by
          cases u with
          | inl x => cases v with
            | inl y => exact congrArg Sum.inl (Subtype.ext huv)
            | inr y =>
              exact absurd (((Finset.mem_filter.1 x.2).2).symm.trans
                ((congrArg block huv).trans (Finset.mem_filter.1 y.2).2)) hij.ne
          | inr x => cases v with
            | inl y =>
              exact absurd (((Finset.mem_filter.1 y.2).2).symm.trans
                ((congrArg block huv.symm).trans (Finset.mem_filter.1 x.2).2)) hij.ne
            | inr y => exact congrArg Sum.inr (Subtype.ext huv)⟩
      let B_ij := blockPairMixed F e
      IntegralCoeffs (blockScale (a i) (a j) B_ij) ∨
        ∃ α₁ β₁ : ℂ_[p], ‖α₁‖ ≤ 1 ∧ ‖β₁‖ ≤ 1 ∧
          IntegralCoeffs (blockAdjointQuotient B_ij α₁ β₁) ∧
          ‖a i‖ * ‖a j‖ ≤ min (p : ℝ)⁻¹ ‖α₁ - β₁‖) :
    IntegralCoeffs (rescale (fun r ↦ a (block r)) F) := by
  refine integral_rescale_of_hasIntegralCube_blocks hF hCube block ha hPure fun i j hij ↦ ?_
  rcases hPair i j hij with hdir | ⟨α₁, β₁, hα₁, hβ₁, hS, huv⟩
  · exact Or.inl hdir
  · refine Or.inr ⟨(p : ℂ_[p]), (p : ℂ_[p]), α₁, β₁, ?_, ?_, rfl, hα₁, hβ₁,
      hCube.integral_blockAdjointQuotient_natCast hF _ p, hS, ?_⟩
    · rw [New.norm_p_eq_inv]; exact inv_pos.2 (by exact_mod_cast hp.out.pos)
    · rw [New.norm_p_eq_inv]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    · rwa [New.norm_p_eq_inv]

/-- **JR-002 §7 (Asymmetric-domain formal derivative bound with exact Legendre cancellation,
valid for ALL primes including `p = 2`):**
if `F : MvPowerSeries R ℂ_[p]` has `IntegralCoeffs (F.rescale c)` where
`‖c i‖ = p ^ (-(1 / (p - 1) - γ i + C i))`, then for every multi-index `ν : R →₀ ℕ`,
```
‖coeff ν F * ∏ i ∈ ν.support, (ν i)!‖ ≤
  p ^ (-(∑ i ∈ ν.support, ν i * γ i) + (∑ i ∈ ν.support, ν i * C i)
       + (∑ i ∈ ν.support, s_p(ν i) / (p - 1))).
```
In particular, if `C i = 0` on heavy blocks and `C i ≤ C_p` on light blocks, the extra linear debit
is at most `C_p` times the total light degree! -/
theorem norm_coeff_mul_factorial_le_of_asymmetric_rescale
    {p : ℕ} [hp : Fact p.Prime] {F : MvPowerSeries R ℂ_[p]}
    {c : R → ℂ_[p]} {γ C : R → ℝ}
    (hc : ∀ i, ‖c i‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - γ i + C i)))
    (hInt : IntegralCoeffs (F.rescale c)) (ν : R →₀ ℕ) :
    ‖coeff ν F * ∏ i ∈ ν.support, ((ν i).factorial : ℂ_[p])‖ ≤
      (p : ℝ) ^ (-(∑ i ∈ ν.support, (ν i : ℝ) * γ i) +
        (∑ i ∈ ν.support, (ν i : ℝ) * C i) +
        (∑ i ∈ ν.support, ((p.digits (ν i)).sum : ℝ) / ((p : ℝ) - 1))) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hbd : ‖coeff ν (F.rescale c)‖ ≤ 1 := hInt ν
  rw [coeff_rescale, norm_mul, Finsupp.prod, norm_prod] at hbd
  have hprod_c : ∏ i ∈ ν.support, ‖c i ^ ν i‖ =
      (p : ℝ) ^ (∑ i ∈ ν.support, (ν i : ℝ) * (-(1 / ((p : ℝ) - 1) - γ i + C i))) := by
    rw [Real.rpow_sum_of_pos hp0]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_pow, hc i, ← Real.rpow_mul_natCast hp0.le, mul_comm]
  have hprod_pos : 0 < ∏ i ∈ ν.support, ‖c i ^ ν i‖ := by
    rw [hprod_c]; exact Real.rpow_pos_of_pos hp0 _
  have hcoeff_le : ‖coeff ν F‖ ≤
      (p : ℝ) ^ (∑ i ∈ ν.support, (ν i : ℝ) * (1 / ((p : ℝ) - 1) - γ i + C i)) := by
    have h1 : ‖coeff ν F‖ ≤ (∏ i ∈ ν.support, ‖c i ^ ν i‖)⁻¹ := by
      rw [← one_div, le_div_iff₀ hprod_pos, mul_comm]
      exact hbd
    refine h1.trans_eq ?_
    rw [hprod_c, ← Real.rpow_neg hp0.le]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hfact : ‖∏ i ∈ ν.support, ((ν i).factorial : ℂ_[p])‖ =
      (p : ℝ) ^ (∑ i ∈ ν.support, -(((ν i : ℝ) - ((p.digits (ν i)).sum : ℝ)) / ((p : ℝ) - 1))) := by
    rw [norm_prod, Real.rpow_sum_of_pos hp0]
    exact Finset.prod_congr rfl fun i _ ↦ New.norm_factorial_eq_rpow (ν i)
  rw [norm_mul, hfact]
  refine (mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg hp0.le _)).trans_eq ?_
  rw [← Real.rpow_add hp0]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

end BlockCoordinateCube

end New.WildThetaDisc
