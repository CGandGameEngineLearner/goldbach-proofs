import New.Derivatives.Vacuum.CubicalConjugateHeight

/-!
# Bounded conjugate readings at one stage, from uniformisations of the conjugate fibres

`New.Parameters.hasIntegralVacuum_of_stage_bound` and
`New.Parameters.exists_linear_mean_table_of_stage_bound` rest on one hypothesis at one stage of the
tower: all conjugates of all rational readings of the vacuum are bounded by one number. This file
derives that bound from the geometric data of the one stage that `CubicalConjugateHeight.lean`
already uses at every stage:

* an integral cubical model `M` over the integers of a number field `L`, a section `S` of its line
  and an integral basis `b` of the sections;
* signed charts `C` of `M` at the given embedding `ι` of `L`;
* an `ArchUniformization` of the fibre of `M` at every infinite place of `L`.

No rate, no equality of dimensions and no condition on the mean is asked: each of the finitely
many fibres has its own positive rate (the least of `π Im (Φ v ȷ)` over its finitely many places),
and the bound is the sum over the infinite places of `L` of the bounds of
`norm_ratShift_le_vacuumMetric`.

* `exists_norm_conjugate_ratShift_le_of_archUniformization`: the bound for the section function of
  a section in signed charts;
* `exists_stage_bound_of_archUniformization`: the same for the vacuum of a theta model of the
  stage, the hypothesis `h_arch` of `hasIntegralVacuum_of_stage_bound`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

variable {L : Type} [Field L] [NumberField L] {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
variable {E : Type} [Field E] [CMType E] [WeilData E]
variable {ι : L →+* ℂ} {S : M.chart → PointFn M.X}

/-- A CM field with Weil data has a positive rate: a positive lower bound of `π Im (Φ v ȷ)` over
its infinite places. -/
theorem exists_pos_le_pi_mul_im_weilData_j (E' : Type) [Field E'] [CMType E'] [WeilData E'] :
    ∃ r : ℝ, 0 < r ∧ ∀ v : InfinitePlace E', r ≤ Real.pi * (New.Φ v (WeilData.j : E')).im := by
  obtain ⟨v₀, hv₀⟩ := Finite.exists_min fun v : InfinitePlace E' ↦
    Real.pi * (New.Φ v (WeilData.j : E')).im
  exact ⟨_, mul_pos Real.pi_pos (WeilData.im_pos v₀), hv₀⟩

/-- **Bounded conjugate readings from uniformisations of the conjugate fibres.** Let `M` be an
integral cubical model over the integers of a number field `L`, with a section `S`, an integral
basis `b` of its sections, signed charts `C` at the embedding `ι`, and a uniformisation of the
fibre at every infinite place of `L`. Then all conjugates of all rational readings of the section
function of `S` are bounded by one number. -/
theorem exists_norm_conjugate_ratShift_le_of_archUniformization
    (C : SignedCharts ι M E) (b : Module.Basis Unit (𝓞 L) (M.line.H0 (𝓞 L)))
    (U : ∀ w : InfinitePlace L, ArchUniformization w.embedding M) (hS : M.line.IsSection S) :
    ∃ M₀ : ℝ, ∀ (τ : ℂ ≃+* ℂ) (γ : Unit → E),
      ‖τ (ratShift γ (C.sectionFunction S) 0)‖ ≤ M₀ := by
  have h_rate (w : InfinitePlace L) := exists_pos_le_pi_mul_im_weilData_j (U w).field
  choose r hr_pos hr_le using h_rate
  let B : InfinitePlace L → ℝ := fun w ↦
    Real.exp ((vacuumMetric b U).logNorm hS w + ((Core.numInfPlaces (U w).field : ℝ) + 1 / 2) *
      Real.log (1 / (1 - Real.exp (-r w / 4))))
  refine ⟨∑ w : InfinitePlace L, B w, fun τ γ ↦ ?_⟩
  let w := InfinitePlace.mk (τ.toRingHom.comp ι)
  have h_le : B w ≤ ∑ w : InfinitePlace L, B w :=
    Finset.single_le_sum (fun w _ ↦ (Real.exp_pos _).le) (Finset.mem_univ w)
  have atPlace (ρ : ℂ →+* ℂ) (he : ρ.comp ι = w.embedding) :
      ‖ρ (ratShift γ (C.sectionFunction S) 0)‖ ≤ B w := by
    obtain ⟨δ, hδ⟩ := (U w).exists_label C ρ he γ
    rw [(C.torsionCharts hS).norm_map_ratShift_eq ρ he ((U w).chart.torsionCharts hS) hS γ δ hδ]
    exact norm_ratShift_le_vacuumMetric b U hS w (hr_pos w) (hr_le w) δ
  rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding w) with h | h
  · exact (atPlace τ.toRingHom h.symm).trans h_le
  · have he : ((starRingEnd ℂ).comp τ.toRingHom).comp ι = w.embedding := by
      ext x
      have hx := RingHom.congr_fun h x
      change star (w.embedding x) = τ (ι x) at hx
      change star (τ (ι x)) = w.embedding x
      rw [← hx, star_star]
    exact ((Complex.norm_conj (τ (ratShift γ (C.sectionFunction S) 0))).ge.trans
      (atPlace ((starRingEnd ℂ).comp τ.toRingHom) he)).trans h_le

/-- **The hypothesis at one stage of `hasIntegralVacuum_of_stage_bound`, from the geometry of that
stage.** Let `T` be a theta model of the stage `s₀` whose vacuum is the section function of a
section `S` of an integral cubical model `M` over the integers of a number field `L`, in signed
charts `C` at an embedding `ι` of `L`. If the sections of `M` have an integral basis and the fibre
of `M` at every infinite place of `L` has a uniformisation, then all conjugates of all rational
readings of the vacuum of `T` are bounded by one number. -/
theorem exists_stage_bound_of_archUniformization
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k} {s₀ : ℕ}
    (T : ERH.ThetaModel P s₀) (C : SignedCharts ι M (P.E s₀))
    (b : Module.Basis Unit (𝓞 L) (M.line.H0 (𝓞 L)))
    (U : ∀ w : InfinitePlace L, ArchUniformization w.embedding M) (hS : M.line.IsSection S)
    (h_vac : C.sectionFunction S = T.F_vac) :
    ∃ M₀ : ℝ, ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s₀), ‖σ (ratShift γ T.F_vac 0)‖ ≤ M₀ :=
  h_vac ▸ exists_norm_conjugate_ratShift_le_of_archUniformization C b U hS

end ERH.VacuumDescent.CubicalFibreModel

end
