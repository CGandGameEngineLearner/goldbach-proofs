import New.Derivatives.Vacuum.MarkedEtalePresentation
import New.Derivatives.Vacuum.MarkedRosatiHessian
import New.Derivatives.Vacuum.PhysicalEndpointJets
import New.Derivatives.Vacuum.ProductGerms

/-!
# Marked Endpoint Sections (`HasMarkedEndpointSections`) from One Integral CM Model

Discharges the live divisibility endpoint field `ERH.ThetaModel.HasMarkedEndpointSections (p := p) δ`
(`PhysicalEndpointJets.lean:251`, ledger item `C/END-11` on `ERH.main_of_thetaModel_cubicalSections`,
as well as `δ = 1` for `SplitWildExitFraction.lean`) for **every nonzero level `δ : 𝓞 (P.E s)`**
(without any inertness or coprimality restriction on `p` or `δ`, covering both split primes and
odd powers of the ramified prime above `P.d`) directly from ONE integral CM abelian scheme `A` over
`Spec ⟨embValRing⟩` with `L.picClass.ParallelogramLaw` (ZERO `L.picClass.CubeLaw`, ZERO four-fold
product `A⁴`, ZERO `Comparisons`, ZERO `HasSmoothMarkedTranslates`):

1. `ERH.ThetaModel.HasOneChartPresentation.hasMarkedEndpointSections`: from ONE `MatchedFormalPoint`,
2. `ERH.ThetaModel.HasEtalePresentation.hasMarkedEndpointSections`: from ONE affine étale chart
   `(V_et, z)` at `0` on `A` with `p`-integral directional derivatives along `M.s_upper τ • e_τ`,
3. `ERH.ThetaModel.HasIntegralLiePresentation.hasMarkedEndpointSections`: completely chart-free
   from `SmoothOfRelativeDimension` + `IsIntegralLieVector` at `M.s_upper τ • e_τ`.

The cubical unit `Comparisons.cubeUnit` (`WildThetaDisc.CubeEquation`) is constructed directly from
the centered logarithmic Hessian (`MarkedRosatiHessian.centeredHessian_mem_of_trace_one`, using the
trace-one CM element `ω + star ω = 1, ω * star ω = 2` on `A ⊗ A`) via the logarithmic differential-ring
closure (`exists_cubeUnit_of_centered`, following Team E `erh-22` `MarkedCubeGerms`).

Next consumers: `grh/src/New/Derivatives/Divisibility/All.lean`,
`grh/src/New/Derivatives/Divisibility/SplitWildExitFraction.lean`, and
`grh/src/New/Reduction/EndpointInputs.lean`.
-/

noncomputable section

namespace New

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory NumberField MvPowerSeries Space Variety Finset

namespace MarkedFrame

section CubeUnitOfCentered

open scoped Classical

variable {p : ℕ} [Fact p.Prime] {X : Type}

private theorem gradient_mul {R : Type} [CommRing R] (f g : (MvPowerSeries X R)ˣ) (i : X) :
    gradient (f * g) i = gradient f i + gradient g i := by
  apply (f * g).isUnit.mul_left_cancel
  rw [← pderiv_eq_mul_gradient, Units.val_mul, Derivation.leibniz, mul_add,
    pderiv_eq_mul_gradient f, pderiv_eq_mul_gradient g]
  ring

private theorem gradient_div {R : Type} [CommRing R] (f g : (MvPowerSeries X R)ˣ) (i : X) :
    gradient (f / g) i = gradient f i - gradient g i := by
  have h := gradient_mul (f / g) g i
  rw [div_mul_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem hessian_mul {R : Type} [CommRing R] (f g : (MvPowerSeries X R)ˣ) (i j : X) :
    hessian (f * g) i j = hessian f i j + hessian g i j := by
  simp only [hessian, gradient_mul, map_add]

private theorem hessian_div {R : Type} [CommRing R] (f g : (MvPowerSeries X R)ˣ) (i j : X) :
    hessian (f / g) i j = hessian f i j - hessian g i j := by
  simp only [hessian, gradient_div, map_sub]

private theorem gradient_pull {I R : Type} [CommRing R] [Fintype X] [Fintype I]
    (a : I → X → R) (f : (MvPowerSeries X R)ˣ) (t : I) (i : X) :
    gradient (pullUnit a f) (t, i) = a t i • pull a (gradient f i) := by
  change pull a (↑f⁻¹) * pderiv (t, i) (pull a (f : MvPowerSeries X R)) = _
  rw [pderiv_pull, gradient, map_mul, mul_smul_comm]

private theorem hessian_pull {I R : Type} [CommRing R] [Fintype X] [Fintype I]
    (a : I → X → R) (f : (MvPowerSeries X R)ˣ) (t v : I) (i j : X) :
    hessian (pullUnit a f) (t, i) (v, j) = (a t i * a v j) • pull a (hessian f i j) := by
  rw [hessian, gradient_pull, Derivation.map_smul, pderiv_pull, smul_smul]
  rfl

private theorem mem_maximal_of_stable (V : Set (MvPowerSeries X ℂ_[p]))
    (hv : ∀ f ∈ V, ‖constantCoeff f‖ ≤ 1)
    (hd : ∀ f ∈ V, ∀ i, pderiv i f ∈ Subring.closure (((SmoothChart.maximal p X).ring : Set _) ∪ V))
    {f : MvPowerSeries X ℂ_[p]} (hf : f ∈ V) : f ∈ (SmoothChart.maximal p X).ring := by
  let A := SmoothChart.maximal p X
  let S := Subring.closure ((A.ring : Set _) ∪ V)
  have ha {g} (hg : g ∈ A.ring) : g ∈ S := Subring.subset_closure (.inl hg)
  refine ⟨{ ring := S
            const_mem := fun c hc ↦ ha (A.const_mem c hc)
            eval_integral := ?_
            deriv_mem := ?_ }, Subring.subset_closure (.inr hf)⟩
  · have h : S ≤ (valRingCp p).comap constantCoeff := Subring.closure_le.mpr fun g hg ↦
      hg.elim (fun a ↦ A.eval_integral g a) (hv g)
    exact fun _ hg ↦ h hg
  · intro g hg i
    induction hg using Subring.closure_induction with
    | mem b hb => exact hb.elim (fun u ↦ ha (A.deriv_mem b u i)) (fun u ↦ hd b u i)
    | zero => simp
    | one => simp
    | add _ _ _ _ h k => simpa only [map_add] using S.add_mem h k
    | neg _ _ h => simpa only [map_neg] using S.neg_mem h
    | mul a b ha hb h k =>
      rw [Derivation.leibniz]
      exact S.add_mem (S.mul_mem ha k) (S.mul_mem hb h)

private theorem mem_maximal_of_derivatives {F : MvPowerSeries X ℂ_[p]} (h₀ : ‖constantCoeff F‖ ≤ 1)
    (h : ∀ i, pderiv i F ∈ (SmoothChart.maximal p X).ring) : F ∈ (SmoothChart.maximal p X).ring :=
  mem_maximal_of_stable {F} (by rintro _ rfl; exact h₀)
    (by rintro _ rfl i; exact Subring.subset_closure (.inl (h i))) rfl

private theorem frame_mem_of_gradient (u : (MvPowerSeries X ℂ_[p])ˣ)
    (h₀ : ‖constantCoeff (u : MvPowerSeries X ℂ_[p])‖ ≤ 1)
    (h : ∀ i, gradient u i ∈ (SmoothChart.maximal p X).ring) :
    (u : MvPowerSeries X ℂ_[p]) ∈ (SmoothChart.maximal p X).ring := by
  refine mem_maximal_of_stable {(u : MvPowerSeries X ℂ_[p])} (by rintro _ rfl; exact h₀) ?_ rfl
  rintro _ rfl i
  rw [pderiv_eq_mul_gradient]
  exact Subring.mul_mem _ (Subring.subset_closure (.inr rfl)) (Subring.subset_closure (.inl (h i)))

private theorem smooth_unit_of_log (u : (MvPowerSeries X ℂ_[p])ˣ)
    (hu : constantCoeff (u : MvPowerSeries X ℂ_[p]) = 1)
    (hg : ∀ i, constantCoeff (gradient u i) = 0)
    (hh : ∀ i j, hessian u i j ∈ (SmoothChart.maximal p X).ring) :
    (SmoothChart.maximal p X).unitMem u := by
  have h (i : X) := mem_maximal_of_derivatives (F := gradient u i) (by simp [hg]) (hh i)
  refine ⟨frame_mem_of_gradient u (by simp [hu]) h, frame_mem_of_gradient u⁻¹ ?_ ?_⟩
  · have he := congrArg constantCoeff u.inv_mul
    simp only [map_mul, hu, mul_one, map_one] at he
    simp [he]
  · intro i
    have hneg : gradient u⁻¹ i = -gradient u i := by
      apply eq_neg_iff_add_eq_zero.mpr
      rw [← gradient_mul, inv_mul_cancel]
      simp [gradient]
    rw [hneg]
    exact (SmoothChart.maximal p X).ring.neg_mem (h i)

variable [Fintype X]

private theorem pull_mem_maximal {I : Type} [Fintype I] (a : I → X → ℂ_[p])
    (ha : ∀ j i, ‖a j i‖ ≤ 1) {F : MvPowerSeries X ℂ_[p]}
    (hF : F ∈ (SmoothChart.maximal p X).ring) :
    pull a F ∈ (SmoothChart.maximal p (I × X)).ring := by
  let B := SmoothChart.maximal p X
  refine ⟨{ ring := B.ring.map (pull a).toRingHom
            const_mem := ?_
            eval_integral := ?_
            deriv_mem := ?_ }, F, hF, rfl⟩
  · intro c hc
    exact ⟨C c, B.const_mem _ hc, by simp [pull, substAlgHom_apply]⟩
  · rintro _ ⟨G, hG, rfl⟩
    exact (origin_pull a G) ▸ B.eval_integral G hG
  · rintro _ ⟨G, hG, rfl⟩ ⟨j, i⟩
    refine ⟨C (a j i) * pderiv i G,
      B.ring.mul_mem (B.const_mem _ (ha j i)) (B.deriv_mem _ hG i), ?_⟩
    change pull a _ = pderiv (j, i) (pull a G)
    rw [map_mul, pderiv_pull, smul_eq_C_mul]
    simp [pull, substAlgHom_apply]

private def faceWeight (S : Finset (Fin 3)) (r : Fin 3) (_ : X) : ℂ_[p] :=
  if r ∈ S then 1 else 0

omit [Fintype X] in
private theorem faceWeight_bound (S : Finset (Fin 3)) (r : Fin 3) (x : X) :
    ‖faceWeight (p := p) S r x‖ ≤ 1 := by
  by_cases h : r ∈ S <;> simp [faceWeight, h]

/-- **Cubical comparison unit from centered logarithmic Hessians:** the 7-term cube ratio of a
normalized unit `f` is automatically a unit in `SmoothChart.maximal p (Fin 3 × X)` as soon as every
centered Hessian `hessian f i j - C (constantCoeff (hessian f i j))` lies in
`SmoothChart.maximal p X`. -/
theorem exists_cubeUnit_of_centered (f : (MvPowerSeries X ℂ_[p])ˣ)
    (hf : constantCoeff (f : MvPowerSeries X ℂ_[p]) = 1)
    (hcent : ∀ i j, hessian f i j - C (constantCoeff (hessian f i j)) ∈
      (SmoothChart.maximal p X).ring) :
    ∃ U : (MvPowerSeries (Fin 3 × X) ℂ_[p])ˣ,
      WildThetaDisc.CubeEquation (WildThetaDisc.cubeValue (f : MvPowerSeries X ℂ_[p]))
        (U : MvPowerSeries (Fin 3 × X) ℂ_[p]) ∧
      (SmoothChart.maximal p (Fin 3 × X)).unitMem U := by
  let w := faceWeight (X := X) (p := p)
  let T (S : Finset (Fin 3)) := pullUnit (w S) f
  let U := (T univ * (T {0} * T {1} * T {2})) / (T {0, 2} * T {0, 1} * T {1, 2})
  have ht (S : Finset (Fin 3)) : (T S : MvPowerSeries (Fin 3 × X) ℂ_[p]) =
      WildThetaDisc.cubeValue (f : MvPowerSeries X ℂ_[p]) S := by
    simp [T, w, faceWeight, pullUnit, pull, substAlgHom_apply, WildThetaDisc.cubeValue]
  refine ⟨U, ?_, smooth_unit_of_log U ?_ ?_ ?_⟩
  · simp only [WildThetaDisc.CubeEquation, ← ht]
    have eq : T univ * (T {0} * T {1} * T {2}) = (T {0, 2} * T {0, 1} * T {1, 2}) * U := by
      simp [U]
    exact congrArg Units.val eq
  · have hc (S : Finset (Fin 3)) : constantCoeff (T S : MvPowerSeries (Fin 3 × X) ℂ_[p]) = 1 :=
      (origin_pull (w S) (f : MvPowerSeries X ℂ_[p])).trans hf
    change ((Units.map constantCoeff.toMonoidHom U : ℂ_[p]ˣ) : ℂ_[p]) = 1
    have hc' (S : Finset (Fin 3)) : Units.map constantCoeff.toMonoidHom (T S) = 1 := Units.ext (hc S)
    have hU : Units.map constantCoeff.toMonoidHom U = 1 := by
      simp only [U, map_div, map_mul, hc', one_mul, div_one]
    rw [hU, Units.val_one]
  · rintro ⟨r, i⟩
    have hg (S : Finset (Fin 3)) : constantCoeff (gradient (T S) (r, i)) =
        w S r i * constantCoeff (gradient f i) := by
      simp only [T, gradient_pull, constantCoeff_smul, origin_pull, smul_eq_mul]
    simp only [U, gradient_div, gradient_mul, map_sub, map_add, hg]
    fin_cases r <;> simp [w, faceWeight]
  · rintro ⟨r, i⟩ ⟨v, j⟩
    let A := SmoothChart.maximal p (Fin 3 × X)
    let H := hessian f i j
    let m (S : Finset (Fin 3)) := w S r i * w S v j
    have hs (S : Finset (Fin 3)) :
        hessian (T S) (r, i) (v, j) - C (m S * constantCoeff H) ∈ A.ring := by
      have hm : ‖m S‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (faceWeight_bound S v j)).trans
          (faceWeight_bound S r i)
      have h := A.ring.mul_mem (A.const_mem _ hm)
        (pull_mem_maximal (w S) (faceWeight_bound S) (hcent i j))
      have hc (c : ℂ_[p]) : pull (w S) (C c) = C c := by rw [pull, substAlgHom_apply, subst_C]
      simpa only [T, hessian_pull, m, smul_eq_C_mul, map_mul, map_sub, mul_sub, hc, H] using h
    have hm : m univ + (m {0} + m {1} + m {2}) = m {0, 2} + m {0, 1} + m {1, 2} := by
      fin_cases r <;> fin_cases v <;> simp [m, w, faceWeight]
    have hm' := congrArg (fun x : ℂ_[p] ↦ MvPowerSeries.C (σ := Fin 3 × X) (x * constantCoeff H)) hm
    simp only [add_mul, map_add] at hm'
    have h := A.ring.sub_mem
      (A.ring.add_mem (hs univ) (A.ring.add_mem (A.ring.add_mem (hs {0}) (hs {1})) (hs {2})))
      (A.ring.add_mem (A.ring.add_mem (hs {0, 2}) (hs {0, 1})) (hs {1, 2}))
    convert h using 1
    simp only [U, hessian_div, hessian_mul]
    linear_combination hm'

end CubeUnitOfCentered

end MarkedFrame

namespace Parameters

open MarkedFrame Variety Space

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
  {s p : ℕ} [Fact p.Prime] [PadicPlace p]

private lemma dilate_div_const {X R : Type} [CommRing R] [Fintype X]
    (a : X → R) (F : (MvPowerSeries X R)ˣ) (c : Rˣ) :
    let G := F / Units.map (MvPowerSeries.C (σ := X)).toMonoidHom c
    dilate a G / G = dilate a F / F := by
  have hc : dilate a (Units.map (MvPowerSeries.C (σ := X)).toMonoidHom c) =
      Units.map (MvPowerSeries.C (σ := X)).toMonoidHom c := by
    apply Units.ext
    change rescale a (MvPowerSeries.C (c : R)) = MvPowerSeries.C (c : R)
    rw [rescale_eq_subst, subst_C]
  dsimp only
  have hdiv : dilate a (F / Units.map (MvPowerSeries.C (σ := X)).toMonoidHom c) =
      dilate a F / dilate a (Units.map (MvPowerSeries.C (σ := X)).toMonoidHom c) :=
    map_div (Units.map (rescale a).toMonoidHom) _ _
  rw [hdiv, hc, div_div_div_cancel_right]

private lemma poincare_div_const {X R : Type} [CommRing R] [Fintype X]
    (F : (MvPowerSeries X R)ˣ) (c : Rˣ) (a b : X → R) :
    let G := F / Units.map (MvPowerSeries.C (σ := X)).toMonoidHom c
    poincare G a 1 / poincare G 1 b = poincare F a 1 / poincare F 1 b := by
  let v := Units.map (MvPowerSeries.C (σ := Fin 2 × X)).toMonoidHom c
  have hp (l : Fin 2 → X → R) : pullUnit l (Units.map (MvPowerSeries.C (σ := X)).toMonoidHom c) = v := by
    apply Units.ext
    change pull l (MvPowerSeries.C (c : R)) = MvPowerSeries.C (c : R)
    rw [pull, substAlgHom_apply, subst_C]
  have hdiv (l : Fin 2 → X → R) :
      pullUnit l (F / Units.map (MvPowerSeries.C (σ := X)).toMonoidHom c) = pullUnit l F / v := by
    rw [← hp l]
    exact map_div (Units.map (pull l).toMonoidHom) _ _
  have hcancel {G : Type} [CommGroup G] (x₁ x₂ x₃ y₁ y₂ y₃ u : G) :
      ((x₁ / u) / ((x₂ / u) * (x₃ / u))) / ((y₁ / u) / ((y₂ / u) * (y₃ / u))) =
        (x₁ / (x₂ * x₃)) / (y₁ / (y₂ * y₃)) := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    calc x₁ * u⁻¹ * (x₂⁻¹ * u * (x₃⁻¹ * u)) * (y₁⁻¹ * u * (y₂ * u⁻¹ * (y₃ * u⁻¹)))
        = x₁ * (x₂⁻¹ * x₃⁻¹) * (y₁⁻¹ * (y₂ * y₃)) * ((u⁻¹ * u) * (u * u⁻¹) * (u * u⁻¹)) := by ac_rfl
      _ = x₁ * (x₂⁻¹ * x₃⁻¹) * (y₁⁻¹ * (y₂ * y₃)) := by
          rw [inv_mul_cancel, mul_inv_cancel, mul_one, mul_one, mul_one]
  dsimp only
  simp only [poincare, hdiv]
  exact hcancel (pullUnit ![a, 1] F) (pullUnit ![a, 0] F) (pullUnit ![0, 1] F)
    (pullUnit ![1, b] F) (pullUnit ![1, 0] F) (pullUnit ![0, b] F) v

private lemma rescale_div_const_mul {X R : Type} [CommRing R] [Fintype X]
    (a : X → R) (F : (MvPowerSeries X R)ˣ) (c : Rˣ) (H : MvPowerSeries X R) :
    rescale a ((F / Units.map (MvPowerSeries.C (σ := X)).toMonoidHom c : (MvPowerSeries X R)ˣ) :
          MvPowerSeries X R) * (MvPowerSeries.C (c : R) * H) =
      rescale a (F : MvPowerSeries X R) * H := by
  have hval : ((F / Units.map (MvPowerSeries.C (σ := X)).toMonoidHom c : (MvPowerSeries X R)ˣ) :
      MvPowerSeries X R) = (F : MvPowerSeries X R) * MvPowerSeries.C ((c⁻¹ : Rˣ) : R) := by
    rw [div_eq_mul_inv, Units.val_mul]
    rfl
  have hC : rescale a (MvPowerSeries.C ((c⁻¹ : Rˣ) : R)) = MvPowerSeries.C ((c⁻¹ : Rˣ) : R) := by
    rw [rescale_eq_subst, subst_C]
  rw [hval, map_mul, hC]
  calc (rescale a (F : MvPowerSeries X R) * MvPowerSeries.C ((c⁻¹ : Rˣ) : R)) * (MvPowerSeries.C (c : R) * H)
      = (MvPowerSeries.C ((c⁻¹ : Rˣ) : R) * MvPowerSeries.C (c : R)) * (rescale a (F : MvPowerSeries X R) * H) := by ring
    _ = rescale a (F : MvPowerSeries X R) * H := by
        rw [← map_mul, Units.inv_mul, map_one, one_mul]

private lemma hasSmoothMarkedTranslates_div_const
    {ε : Unit → ℤˣ} {W : Space (P.E s) Unit ε} {t : P.Φ s → ℂ} {δ : 𝓞 (P.E s)}
    {f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ} {c₀ : ℂ_[p]ˣ} (hc₀ : ‖(c₀ : ℂ_[p])‖ ≤ 1)
    (hsmooth : HasSmoothMarkedTranslates W t δ f (SmoothChart.maximal p (P.Φ s × Unit))) :
    HasSmoothMarkedTranslates W t δ
      (f / Units.map (MvPowerSeries.C (σ := P.Φ s × Unit)).toMonoidHom c₀)
      (SmoothChart.maximal p (P.Φ s × Unit)) := by
  intro x hx
  obtain ⟨H_tr, hH_mem, hH_eq⟩ := hsmooth x hx
  refine ⟨MvPowerSeries.C (c₀ : ℂ_[p]) * H_tr,
    (SmoothChart.maximal p _).ring.mul_mem ((SmoothChart.maximal p _).const_mem _ hc₀) hH_mem, ?_⟩
  rw [hH_eq]
  exact (rescale_div_const_mul _ f c₀ H_tr).symm

private lemma constantCoeff_div_const {X R : Type} [CommRing R] [Fintype X]
    (f : (MvPowerSeries X R)ˣ) (c₀ : Rˣ) (hf0 : constantCoeff (f : MvPowerSeries X R) = c₀) :
    constantCoeff ((f / Units.map (MvPowerSeries.C (σ := X)).toMonoidHom c₀ : (MvPowerSeries X R)ˣ) :
      MvPowerSeries X R) = 1 := by
  have hval : ((f / Units.map (MvPowerSeries.C (σ := X)).toMonoidHom c₀ : (MvPowerSeries X R)ˣ) :
      MvPowerSeries X R) = (f : MvPowerSeries X R) * MvPowerSeries.C ((c₀⁻¹ : Rˣ) : R) := by
    rw [div_eq_mul_inv, Units.val_mul]
    rfl
  rw [hval, map_mul, constantCoeff_C, hf0, Units.mul_inv]

/-- Smooth translates of the physical section in a frame with the CM comparisons,
at the prescribed scales and level. -/
def HasComparedMarkedTranslates (t : P.Φ s → ℂ) (δ : 𝓞 (P.E s)) : Prop :=
  ∃ frame : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ,
    Nonempty (Comparisons P s p (fun z : P.Φ s × Unit ↦ Φ z.1) frame) ∧
    HasSmoothMarkedTranslates (stdSpace (P.E s) Unit) t δ frame (SmoothChart.maximal p _)

private lemma comparedMarkedTranslates_of_rosati_parts
    (t : P.Φ s → ℂ) {δ : 𝓞 (P.E s)}
    (f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ) (c₀ : ℂ_[p]ˣ)
    (hf0 : constantCoeff (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) = c₀)
    (hc₀_norm : ‖(c₀ : ℂ_[p])‖ ≤ 1)
    {r : 𝓞 (P.E s)} (hr1 : IsUnit (r - 1))
    (hrot_f : (SmoothChart.maximal p (P.Φ s × Unit)).unitMem
      (dilate (fun j ↦ ιₚ (Φ j.1 (r : P.E s))) f / f))
    (hadj_E : ∀ b : 𝓞 (P.E s),
      (SmoothChart.maximal p (Fin 2 × (P.Φ s × Unit))).unitMem
        (poincare f (fun j ↦ ιₚ (Φ j.1 (b : P.E s))) 1 /
          poincare f 1 (fun j ↦ ιₚ (Φ j.1 ((star b : 𝓞 (P.E s)) : P.E s)))))
    (hsmooth_f : HasSmoothMarkedTranslates (stdSpace (P.E s) Unit) t δ f
      (SmoothChart.maximal p (P.Φ s × Unit))) :
    HasComparedMarkedTranslates (P := P) (p := p) t δ := by
  let f₀ := f / Units.map (MvPowerSeries.C (σ := P.Φ s × Unit)).toMonoidHom c₀
  have hf₀_0 : constantCoeff (f₀ : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) = 1 :=
    constantCoeff_div_const f c₀ hf0
  have hadj_E₀ (b : 𝓞 (P.E s)) :
      (SmoothChart.maximal p (Fin 2 × (P.Φ s × Unit))).unitMem
        (poincare f₀ (fun j ↦ ιₚ (Φ j.1 (b : P.E s))) 1 /
          poincare f₀ 1 (fun j ↦ ιₚ (Φ j.1 ((star b : 𝓞 (P.E s)) : P.E s)))) := by
    simpa only [f₀, poincare_div_const] using hadj_E b
  let χ (j : P.Φ s × Unit) := ιₚ.comp (Φ j.1)
  let act (b : 𝓞 (P.E s)) (j : P.Φ s × Unit) := χ j (b : P.E s)
  have hb (b : 𝓞 (P.E s)) (j) : ‖act b j‖ ≤ 1 := norm_ringOfIntegers_le (χ j) b
  obtain ⟨ω, htrace, hn⟩ := HasPrimitiveRoot5040.exists_add_star_eq_one_mul_star_eq_two (E := P.E s)
  have ht : act ω + act (star ω) = 1 := by
    funext j
    exact (map_add ((χ j).comp (algebraMap (𝓞 (P.E s)) (P.E s))) _ _).symm.trans
      (by rw [htrace, map_one]; rfl)
  have hm : act ω * act (star ω) = 2 := by
    funext j
    exact (map_mul ((χ j).comp (algebraMap (𝓞 (P.E s)) (P.E s))) _ _).symm.trans
      (by rw [hn, map_ofNat]; rfl)
  have hω := hadj_E₀ ω
  have hωs := hadj_E₀ (star ω)
  rw [star_star] at hωs
  have hcent := centeredHessian_mem_of_trace_one (SmoothChart.maximal p _) f₀ (act ω) (act (star ω))
    (hb ω) (hb (star ω)) ht hm hω hωs
  obtain ⟨cubeUnit, hcube_eq, hcube_int⟩ := exists_cubeUnit_of_centered f₀ hf₀_0 hcent
  have hadj_F (b : 𝓞 P.F) :
      (SmoothChart.maximal p (Fin 2 × (P.Φ s × Unit))).unitMem
        (poincare f₀ (fun j ↦ ιₚ (Φ j.1 (algebraMap P.F (P.E s) (b : P.F)))) 1 /
          poincare f₀ 1 (fun j ↦ ιₚ (star (Φ j.1 (algebraMap P.F (P.E s) (b : P.F)))))) := by
    let v : 𝓞 (P.E s) := ⟨algebraMap P.F (P.E s) (b : P.F),
      b.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ P.F (P.E s))⟩
    have hstar_eq : (fun j : P.Φ s × Unit ↦ ιₚ (star (Φ j.1 (algebraMap P.F (P.E s) (b : P.F))))) =
        fun j : P.Φ s × Unit ↦ ιₚ (Φ j.1 ((star v : 𝓞 (P.E s)) : P.E s)) := by
      funext j
      rw [coe_star_ringOfIntegers, map_star_complex]
      rfl
    rw [hstar_eq]
    exact hadj_E₀ v
  refine ⟨f₀, ⟨{
    normalized := hf₀_0
    singleChart := SmoothChart.maximal p (P.Φ s × Unit)
    pairChart := SmoothChart.maximal p (Fin 2 × (P.Φ s × Unit))
    cubeChart := SmoothChart.maximal p (Fin 3 × (P.Φ s × Unit))
    cubeUnit := cubeUnit
    cube_eq := hcube_eq
    cube_integral := hcube_int
    rotation := ⟨r, hr1, by simpa only [f₀, dilate_div_const] using hrot_f⟩
    adjoint := hadj_F
    separated := fun j₁ j₂ _ ↦ P.marked_ne_conjugate s j₁.1 j₂.1 }⟩,
    hasSmoothMarkedTranslates_div_const hc₀_norm hsmooth_f⟩

/-- A pointed formal chart on the tame projective system supplies the compared
translates at the same scales, without choosing ordinary coordinates. -/
theorem comparedMarkedTranslates_of_one_chart_presentation
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    [ModuleObj (𝓞 (P.E s)) A] {U : Uniformisation A (P.Φ s × Unit → ℂ)}
    {κ ι Y : Type} {L : LineBundle A.left κ} [Finite ι] [Fintype Y] {q : ℕ}
    (t : P.Φ s → ℂ) (hVac : P.HasIntegralVacuum)
    {N : LineBundle A.left ι} {θ : (P.Φ s × Unit → ℂ) → ι → ℂ} {χ : (P.Φ s × Unit → ℂ) → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (hΛ : U.lattice = realLattice (P.E s) Unit) (hq : p.Coprime q)
    (hemb : N.IsProjEmbedding A.hom)
    (hpull : N.picClass = (L.pull (q • 𝟙 A).left).picClass)
    (hpar : L.picClass.ParallelogramLaw)
    (hχ : ∀ γ ∈ idealLattice (P.E s) Unit,
      χ (realImage γ) = (stdLattice.semichar (finiteImage (q • γ)))⁻¹)
    (he : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) Unit b z) = b • U.expMap z)
    (hclass : ∀ {B : Over (Spec (CommRingCat.of (embValRing (p := p))))} (b : 𝓞 (P.E s)) (x y : B ⟶ A),
      L.picClass.pairing (b • x) y = L.picClass.pairing x (star b • y))
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) (fun j ↦ t j.1) p Y)
    (hc₁ : CenteredAtIdentity M₁.complexPoint)
    (baseHom : embValRing (p := p) →+* valRingCp p)
    (h_base_int : M₁.integralPoint ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := Y)).comp baseHom))
    (h_origin_int : specMap (MvPowerSeries.constantCoeff (σ := Y)) ≫ M₁.integralPoint =
      specMap baseHom ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left)
    {δ : 𝓞 (P.E s)} (hδ : δ ≠ 0) :
    HasComparedMarkedTranslates (P := P) (p := p) t δ := by
  have hq0 : q ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hq)
  have hqO : IsUnit (q : embValRing (p := p)) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨(q : ℂ)⁻¹, ?_⟩, ?_⟩
    · change ‖ιₚ (q : ℂ)⁻¹‖ ≤ 1
      simp only [map_inv₀, map_natCast, norm_inv, hq.norm_natCast_eq_one ℂ_[p], inv_one, le_refl]
    · apply Subtype.ext
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq0)
  have hi₁ : CenteredAtIdentity M₁.integralPoint := by
    refine ⟨(specMap baseHom) (IsLocalRing.closedPoint (valRingCp p)), ?_⟩
    have hloc : IsLocalHom (MvPowerSeries.constantCoeff (σ := Y) (R := valRingCp p)) :=
      ⟨fun f hf ↦ (MvPowerSeries.isUnit_iff_constantCoeff).2 hf⟩
    have hcp : (specMap (MvPowerSeries.constantCoeff (σ := Y) (R := valRingCp p)))
        (IsLocalRing.closedPoint (valRingCp p)) = IsLocalRing.closedPoint (MvPowerSeries Y (valRingCp p)) := by
      apply PrimeSpectrum.ext
      exact ((IsLocalRing.local_hom_tfae (MvPowerSeries.constantCoeff (σ := Y) (R := valRingCp p))).out 1 5).mp hloc
    change (0 : 𝟙_ _ ⟶ A).left ((specMap baseHom) (IsLocalRing.closedPoint _)) =
      M₁.integralPoint (IsLocalRing.closedPoint _)
    rw [← hcp]
    exact congrArg (fun f : Spec ⟨valRingCp p⟩ ⟶ A.left ↦ f (IsLocalRing.closedPoint _))
      h_origin_int.symm
  obtain ⟨θ', H', hsec, hbound⟩ :=
    exists_primitive_vacuum_presentation H hΛ hq0 hqO hpull hpar hχ hVac
  obtain ⟨i, hW⟩ := N.exists_landsIn (U.expMap 0).left
  have hW₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left (N.opens i) := by
    simpa only [map_zero] using hW
  have hθ : θ' 0 i ≠ 0 := ((H'.hasFieldCoords 0 i).1.mp (hW.comp _)).ne_zero
  have hnorm : ‖ιₚ (θ' 0 i)‖ ≤ 1 := hbound i hW
  let W := stdSpace (P.E s) Unit
  have hvac : W.entireTheta (intVacuum W) = P.vacuumScale s • W.entireTheta W.vacElem := by
    rw [intVacuum, Fintype.card_unique, pow_one, ← W.entireThetaHom_apply, map_smul,
      W.entireThetaHom_apply]
  have hθ_fn : IsThetaFunction (idealLattice (P.E s) Unit) (W.entireTheta (intVacuum W)) :=
    W.isThetaFunction_iff.mpr ⟨_, hvac.symm⟩
  have hθ_ne : W.entireTheta (intVacuum W) ≠ 0 := by
    rw [hvac]; exact smul_ne_zero (P.vacuumScale_ne_zero s) W.entireTheta_vacElem_ne_zero
  obtain ⟨G, C, hM, hN, hG0, hG⟩ := exists_clearedThetaChart H' hΛ hq0 hpull hsec hθ_fn hθ_ne
    M₁ i hθ (by simpa using hc₁.landsIn_of_comp_zero (𝟙 _) (by simp) hW₀)
    (by simpa using hi₁.landsIn_of_comp_zero (𝟙 _) (by simp) hW₀)
  let f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ :=
    Units.map (MvPowerSeries.map ιₚ).toMonoidHom G
  let c₀ : ℂ_[p]ˣ := Units.mk0 (ιₚ (θ' 0 i)) (by simp [hθ])
  have hf0 : constantCoeff (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) = c₀ := by
    change constantCoeff (MvPowerSeries.map ιₚ (G : MvPowerSeries (P.Φ s × Unit) ℂ)) = ιₚ (θ' 0 i)
    rw [constantCoeff_map, hG0]
  obtain ⟨r, hr, hr1⟩ := exists_norm_one_rotation (E := P.E s)
  have hrot_f := C.rotation_mem (hM ▸ hc₁) (hM ▸ hi₁) hΛ hq hqO (hN ▸ hemb) hpar hθ_fn hθ_ne r hr
  let : IsAbelianScheme (A ⊗ A) := IsAbelianScheme.prod
  have hq_norm : ‖ιₚ (q : ℂ)⁻¹‖ ≤ 1 := by
    simp only [map_inv₀, map_natCast, norm_inv, hq.norm_natCast_eq_one ℂ_[p], inv_one, le_refl]
  let M₂ := (M₁.square hemb hc₁ baseHom h_base_int).rescaleUnit (q : ℂ)⁻¹ hq_norm
  have hc₂ : CenteredAtIdentity M₂.complexPoint :=
    (CenteredAtIdentity.square_complexPoint M₁ hemb hc₁ baseHom h_base_int).rescaleUnit (q : ℂ)⁻¹ hq_norm
  have hi₂ : CenteredAtIdentity M₂.integralPoint :=
    CenteredAtIdentity.square_integralPoint M₁ hemb hc₁ baseHom h_base_int h_origin_int
  have hx₀ : (0 : 𝟙_ _ ⟶ A ⊗ A) ≫ fst A A = 0 := AddMonObj.zero_comp (fst A A)
  have hy₀ : (0 : 𝟙_ _ ⟶ A ⊗ A) ≫ snd A A = 0 := AddMonObj.zero_comp (snd A A)
  have hz₀ (a b : 𝓞 (P.E s)) : (0 : 𝟙_ _ ⟶ A ⊗ A) ≫ (a • fst A A + b • snd A A) = 0 := by
    simp [comp_add, ModuleObj.comp_smul, hx₀, hy₀]
  have hadj_E (v : 𝓞 (P.E s)) :
      (SmoothChart.maximal p (Fin 2 × (P.Φ s × Unit))).unitMem
        (poincare f (fun j ↦ ιₚ (Φ j.1 (v : P.E s))) 1 /
          poincare f 1 (fun j ↦ ιₚ (Φ j.1 ((star v : 𝓞 (P.E s)) : P.E s)))) := by
    have hpair : N.picClass.pairing (v • fst A A) (snd A A) =
        N.picClass.pairing (fst A A) (star v • snd A A) := by
      rw [hpull, ← Pic.pull_picClass, pull_nsmul_eq_sq_smul hpar]
      rw [hpar.nsmul_pairing_eq_pairing_nsmul, hpar.nsmul_pairing_eq_pairing_nsmul,
        hpar.pairing_nsmul_left, hpar.pairing_nsmul_left, hclass]
    exact rosati_unitMem_of_pairing_raw (E := P.E s) (n := Unit) (q := q)
      (t := fun j ↦ (q : ℂ)⁻¹ * t j.1) H' M₂ (fst A A) (snd A A)
      (U.square_expMap_fst hemb) (U.square_expMap_snd hemb) he v hpair i hθ
      (fun a c ↦ hc₂.landsIn_of_comp_zero _ (hz₀ a c) hW₀)
      (fun a c ↦ hi₂.landsIn_of_comp_zero _ (hz₀ a c) hW₀) G hG
  have hsmooth_f := hasSmoothMarkedTranslates_of_cm_chart W C (hM ▸ hc₁) (hM ▸ hi₁) hΛ hpar he hq
    hδ (fun x y ↦ (hclass δ x y).symm)
  exact comparedMarkedTranslates_of_rosati_parts t f c₀ hf0 hnorm hr1 hrot_f hadj_E hsmooth_f

/-- **Direct constructor of the live divisibility endpoint field `M.HasMarkedEndpointSections δ`**
(`PhysicalEndpointJets.lean:251`, ledger item `C/END-11`) for **every nonzero level `δ : 𝓞 (P.E s)`**
(including `δ = 1` for `SplitWildExitFraction` and all `algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ₀` for
`ERH.main_of_thetaModel_cubicalSections`) from ONE pointed `MatchedFormalPoint M₁` on `A` and
`L.picClass.ParallelogramLaw` (ZERO `L.picClass.CubeLaw`, ZERO four-fold scheme `A⁴`). -/
theorem hasMarkedEndpointSections_of_one_chart_presentation
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    [ModuleObj (𝓞 (P.E s)) A] {U : Uniformisation A (P.Φ s × Unit → ℂ)}
    {κ ι Y : Type} {L : LineBundle A.left κ} [Finite ι] [Fintype Y] {q : ℕ}
    (M : ERH.ThetaModel P s) (hVac : P.HasIntegralVacuum)
    {N : LineBundle A.left ι} {θ : (P.Φ s × Unit → ℂ) → ι → ℂ} {χ : (P.Φ s × Unit → ℂ) → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (hΛ : U.lattice = realLattice (P.E s) Unit) (hq : p.Coprime q)
    (hemb : N.IsProjEmbedding A.hom)
    (hpull : N.picClass = (L.pull (q • 𝟙 A).left).picClass)
    (hpar : L.picClass.ParallelogramLaw)
    (hχ : ∀ γ ∈ idealLattice (P.E s) Unit,
      χ (realImage γ) = (stdLattice.semichar (finiteImage (q • γ)))⁻¹)
    (he : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) Unit b z) = b • U.expMap z)
    (hclass : ∀ {B : Over (Spec (CommRingCat.of (embValRing (p := p))))} (b : 𝓞 (P.E s)) (x y : B ⟶ A),
      L.picClass.pairing (b • x) y = L.picClass.pairing x (star b • y))
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) (fun j ↦ M.s_upper j.1) p Y)
    (hc₁ : CenteredAtIdentity M₁.complexPoint)
    (baseHom : embValRing (p := p) →+* valRingCp p)
    (h_base_int : M₁.integralPoint ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := Y)).comp baseHom))
    (h_origin_int : specMap (MvPowerSeries.constantCoeff (σ := Y)) ≫ M₁.integralPoint =
      specMap baseHom ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left)
    {δ : 𝓞 (P.E s)} (hδ : δ ≠ 0) :
    M.HasMarkedEndpointSections (p := p) δ := by
  obtain ⟨f, G, h⟩ := comparedMarkedTranslates_of_one_chart_presentation M.s_upper hVac
    H hΛ hq hemb hpull hpar hχ he hclass M₁ hc₁ baseHom h_base_int h_origin_int hδ
  exact Or.inr ⟨1, δ, (one_mul δ).symm, isCoprime_one_right, f, SmoothChart.maximal p _, G, h⟩

/-- **One-chart presentation directly discharges live `M.HasMarkedEndpointSections δ`** for EVERY
nonzero `δ : 𝓞 (P.E s)` (including `δ = 1` and all `algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ₀`). -/
theorem _root_.ERH.ThetaModel.HasOneChartPresentation.hasMarkedEndpointSections
    {M : ERH.ThetaModel P s} (h : M.HasOneChartPresentation p) (hVac : P.HasIntegralVacuum)
    {δ : 𝓞 (P.E s)} (hδ : δ ≠ 0) :
    M.HasMarkedEndpointSections (p := p) δ := by
  obtain ⟨A, _, _, U, κ, ι, Y, L, _, _, q, N, θ, χ, H, hΛ, hq, hemb, hpull, hpar, hχ, he, hclass,
    M₁, hc₁, baseHom, h_base_int, h_origin_int⟩ := h
  exact hasMarkedEndpointSections_of_one_chart_presentation M hVac H hΛ hq hemb hpull hpar
    hχ he hclass M₁ hc₁ baseHom h_base_int h_origin_int hδ

/-- **Étale-chart presentation directly discharges live `M.HasMarkedEndpointSections δ`** for EVERY
nonzero `δ : 𝓞 (P.E s)` (eliminating `MatchedFormalPoint`, `IsTaylorPoint`, formal group laws,
`Comparisons`, `HasSmoothMarkedTranslates`, `L.picClass.CubeLaw`, and all product schemes). -/
theorem _root_.ERH.ThetaModel.HasEtalePresentation.hasMarkedEndpointSections
    {M : ERH.ThetaModel P s} (h : M.HasEtalePresentation p) (hVac : P.HasIntegralVacuum)
    {δ : 𝓞 (P.E s)} (hδ : δ ≠ 0) :
    M.HasMarkedEndpointSections (p := p) δ :=
  h.hasOneChartPresentation.hasMarkedEndpointSections hVac hδ

/-- **Chart-free integral-Lie presentation directly discharges live `M.HasMarkedEndpointSections δ`**
for EVERY nonzero `δ : 𝓞 (P.E s)` from `SmoothOfRelativeDimension` + `IsIntegralLieVector`
(ZERO étale chart `(V_et, z)`, ZERO `MatchedFormalPoint`, ZERO `Comparisons`, ZERO `CubeLaw`). -/
theorem _root_.ERH.ThetaModel.HasIntegralLiePresentation.hasMarkedEndpointSections
    {M : ERH.ThetaModel P s} (h : M.HasIntegralLiePresentation p) (hVac : P.HasIntegralVacuum)
    {δ : 𝓞 (P.E s)} (hδ : δ ≠ 0) :
    M.HasMarkedEndpointSections (p := p) δ :=
  h.hasEtalePresentation.hasMarkedEndpointSections hVac hδ

/-! ### Embedding-free `Uniformisation.square`, rotation, and `HasMarkedEndpointSections` (`ZERO IsProjEmbedding`) -/

section EmbeddingFree

open Filter
open scoped Topology

private abbrev pairToFin2' (X : Type) : ((X → ℂ) × (X → ℂ)) ≃L[ℂ] (Fin 2 × X → ℂ) where
  toFun p ij := if ij.1 = 0 then p.1 ij.2 else p.2 ij.2
  invFun z := (fun x ↦ z (0, x), fun x ↦ z (1, x))
  left_inv p := by ext x <;> simp
  right_inv z := by ext ⟨i, x⟩; fin_cases i <;> simp
  map_add' p q := by ext ⟨i, x⟩; fin_cases i <;> simp
  map_smul' c p := by ext ⟨i, x⟩; fin_cases i <;> simp
  continuous_toFun := by
    refine continuous_pi fun ⟨i, x⟩ ↦ ?_
    fin_cases i
    · exact (continuous_apply x).comp continuous_fst
    · exact (continuous_apply x).comp continuous_snd
  continuous_invFun :=
    Continuous.prodMk (continuous_pi fun x ↦ continuous_apply (0, x))
      (continuous_pi fun x ↦ continuous_apply (1, x))

/-- **Embedding-free product uniformisation on `A ⊗ A`:** replaces `HasGermAt.of_jointly_mono`
(which required a projective embedding `hemb : N.IsProjEmbedding A.hom`) with
`New.HasGermAt.of_isPullback` (`ProductGerms.lean`) over the affine base `Spec ⟨O⟩`. -/
noncomputable def uniformisationSquareNoEmb {O X : Type} [CommRing O] [ValuativeArc O] [Fintype X]
    {A : Over (Spec ⟨O⟩)} [AddObj A] (U : Uniformisation A (X → ℂ)) :
    Uniformisation (A ⊗ A) (Fin 2 × X → ℂ) := by
  let e₀ : (Fin 2 × X → ℂ) →L[ℂ] (X → ℂ) :=
    (ContinuousLinearMap.fst ℂ _ _).comp (pairToFin2' X).symm.toContinuousLinearMap
  let e₁ : (Fin 2 × X → ℂ) →L[ℂ] (X → ℂ) :=
    (ContinuousLinearMap.snd ℂ _ _).comp (pairToFin2' X).symm.toContinuousLinearMap
  let expSq : (Fin 2 × X → ℂ) →+ (𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A) :=
    { toFun := fun z ↦ CartesianMonoidalCategory.lift (U.expMap (fun x ↦ z (0, x)))
        (U.expMap (fun x ↦ z (1, x)))
      map_zero' := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [lift_fst, AddMonObj.zero_comp]; exact map_zero U.expMap
        · simp only [lift_snd, AddMonObj.zero_comp]; exact map_zero U.expMap
      map_add' := fun z w ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [lift_fst, add_comp]; exact map_add U.expMap (fun x ↦ z (0, x)) (fun x ↦ w (0, x))
        · simp only [lift_snd, add_comp]; exact map_add U.expMap (fun x ↦ z (1, x)) (fun x ↦ w (1, x)) }
  let L_sq : Submodule ℤ (Fin 2 × X → ℂ) :=
    (U.lattice.prod U.lattice).map ((pairToFin2' X).toLinearEquiv.restrictScalars ℤ).toLinearMap
  have hmem_L (z : Fin 2 × X → ℂ) :
      z ∈ L_sq ↔ (fun x ↦ z (0, x)) ∈ U.lattice ∧ (fun x ↦ z (1, x)) ∈ U.lattice := by
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨by simpa [pairToFin2'] using ha, by simpa [pairToFin2'] using hb⟩
    · rintro ⟨h0, h1⟩
      exact ⟨(fun x ↦ z (0, x), fun x ↦ z (1, x)), ⟨h0, h1⟩, (pairToFin2' X).apply_symm_apply z⟩
  have h_disc : DiscreteTopology (L_sq : Set (Fin 2 × X → ℂ)) := by
    have hU_disc : DiscreteTopology (U.lattice : Set (X → ℂ)) :=
      inferInstanceAs (DiscreteTopology U.lattice)
    have h_prod : DiscreteTopology ((U.lattice.prod U.lattice : Submodule ℤ ((X → ℂ) × (X → ℂ))) :
        Set ((X → ℂ) × (X → ℂ))) := by
      have hset : ((U.lattice.prod U.lattice : Submodule ℤ ((X → ℂ) × (X → ℂ))) :
          Set ((X → ℂ) × (X → ℂ))) = (U.lattice : Set (X → ℂ)) ×ˢ (U.lattice : Set (X → ℂ)) := rfl
      rw [hset]
      exact (Homeomorph.Set.prod (U.lattice : Set (X → ℂ)) (U.lattice : Set (X → ℂ))).discreteTopology_iff.2
        inferInstance
    let h_homeo : ((U.lattice.prod U.lattice : Submodule ℤ ((X → ℂ) × (X → ℂ))) :
        Set ((X → ℂ) × (X → ℂ))) ≃ₜ (L_sq : Set (Fin 2 × X → ℂ)) :=
      (pairToFin2' X).toHomeomorph.image _ |>.trans (Homeomorph.setCongr rfl)
    exact h_homeo.discreteTopology_iff.1 h_prod
  have h_span : Submodule.span ℝ (L_sq : Set (Fin 2 × X → ℂ)) = ⊤ := by
    have h_prod_span : Submodule.span ℝ ((U.lattice.prod U.lattice : Submodule ℤ ((X → ℂ) × (X → ℂ))) :
        Set ((X → ℂ) × (X → ℂ))) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨a, b⟩ _
      have ha : a ∈ Submodule.span ℝ (U.lattice : Set (X → ℂ)) := by
        rw [IsZLattice.span_top (K := ℝ) (L := U.lattice)]; trivial
      have hb : b ∈ Submodule.span ℝ (U.lattice : Set (X → ℂ)) := by
        rw [IsZLattice.span_top (K := ℝ) (L := U.lattice)]; trivial
      have h1 : (a, (0 : X → ℂ)) ∈ Submodule.span ℝ ((U.lattice.prod U.lattice : Submodule ℤ _) : Set _) := by
        have h_img := Submodule.apply_mem_span_image_of_mem_span (LinearMap.inl ℝ (X → ℂ) (X → ℂ)) ha
        refine Submodule.span_mono ?_ h_img
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨hv, U.lattice.zero_mem⟩
      have h2 : ((0 : X → ℂ), b) ∈ Submodule.span ℝ ((U.lattice.prod U.lattice : Submodule ℤ _) : Set _) := by
        have h_img := Submodule.apply_mem_span_image_of_mem_span (LinearMap.inr ℝ (X → ℂ) (X → ℂ)) hb
        refine Submodule.span_mono ?_ h_img
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨U.lattice.zero_mem, hv⟩
      simpa using Submodule.add_mem _ h1 h2
    let fR : ((X → ℂ) × (X → ℂ)) →ₗ[ℝ] (Fin 2 × X → ℂ) :=
      ((pairToFin2' X).toLinearEquiv.restrictScalars ℝ).toLinearMap
    have h_eq_set : (L_sq : Set (Fin 2 × X → ℂ)) =
        fR '' ((U.lattice.prod U.lattice : Submodule ℤ _) : Set _) := rfl
    rw [h_eq_set, ← Submodule.map_span, h_prod_span, Submodule.map_top]
    exact LinearMap.range_eq_top.2 (pairToFin2' X).surjective
  haveI : IsZLattice ℝ L_sq := ⟨h_span⟩
  have h_fst_at (w : Fin 2 × X → ℂ) :
      atGeneric expSq w ≫ (fst A A).left = atGeneric U.expMap (e₀ w) := by
    change (toUnit (Over.mk ValuativeArc.genericPt) ≫ (expSq w ≫ fst A A)).left = _
    have h1 : expSq w ≫ fst A A = U.expMap (e₀ w) := lift_fst _ _
    rw [h1]; rfl
  have h_snd_at (w : Fin 2 × X → ℂ) :
      atGeneric expSq w ≫ (snd A A).left = atGeneric U.expMap (e₁ w) := by
    change (toUnit (Over.mk ValuativeArc.genericPt) ≫ (expSq w ≫ snd A A)).left = _
    have h1 : expSq w ≫ snd A A = U.expMap (e₁ w) := lift_snd _ _
    rw [h1]; rfl
  have h_hol : ∀ z : Fin 2 × X → ℂ, HolomorphicAt (atGeneric expSq) z := by
    intro z
    refine HasGermAt.of_isPullback (IsPullback.of_hasPullback A.hom A.hom) ?_ ?_
    · have h0 : (fun w ↦ atGeneric expSq w ≫ pullback.fst A.hom A.hom) = fun w ↦ atGeneric U.expMap (e₀ w) :=
        funext h_fst_at
      exact h0 ▸ (U.holomorphicAt (e₀ z)).comp (e₀.analyticAt z)
    · have h1 : (fun w ↦ atGeneric expSq w ≫ pullback.snd A.hom A.hom) = fun w ↦ atGeneric U.expMap (e₁ w) :=
        funext h_snd_at
      exact h1 ▸ (U.holomorphicAt (e₁ z)).comp (e₁.analyticAt z)
  exact
    { expMap := expSq
      lattice := L_sq
      surjective := fun f ↦ by
        obtain ⟨z₀, hz₀⟩ := U.surjective (f ≫ fst A A)
        obtain ⟨z₁, hz₁⟩ := U.surjective (f ≫ snd A A)
        refine ⟨pairToFin2' X (z₀, z₁), CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
        · simpa [expSq, pairToFin2', lift_fst] using hz₀
        · simpa [expSq, pairToFin2', lift_snd] using hz₁
      eq_zero_iff := fun z ↦ by
        rw [hmem_L]
        constructor
        · rintro ⟨h0, h1⟩
          apply CartesianMonoidalCategory.hom_ext
          · simp [expSq, lift_fst, (U.eq_zero_iff _).1 h0]
          · simp [expSq, lift_snd, (U.eq_zero_iff _).1 h1]
        · intro hz
          exact ⟨(U.eq_zero_iff _).2 (by simpa [expSq, lift_fst] using congrArg (· ≫ fst A A) hz),
            (U.eq_zero_iff _).2 (by simpa [expSq, lift_snd] using congrArg (· ≫ snd A A) hz)⟩
      immersive := fun z ↦ ⟨h_hol z, fun v hv ↦ by
        have h0 : IsFirstOrderConst (atGeneric U.expMap) (e₀ z) (e₀ v) := by
          have hc := hv.comp_hom (fst A A).left
          intro U_op s hU
          have hc' := hc U_op s (by dsimp only; rw [h_fst_at z]; exact hU)
          refine ⟨by rw [Category.assoc, h_fst_at z] at hc'; exact hc'.1, ?_⟩
          have h_fderiv : fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric expSq w ≫ (fst A A).left)) z v =
              fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap w)) (e₀ z) (e₀ v) := by
            have hcomp : (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric expSq w ≫ (fst A A).left)) =
                (fun u ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap u)) ∘ e₀ :=
              funext fun w ↦ congrArg (PointFn.ofSection s ⟨ℂ⟩) (h_fst_at w)
            rw [hcomp]
            have hdiff : DifferentiableAt ℂ (fun u ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap u)) (e₀ z) :=
              ((U.holomorphicAt (e₀ z) (PointFn.isRegularOn_ofSection s) hU).2).differentiableAt
            rw [fderiv_comp z hdiff (e₀.differentiableAt), ContinuousLinearMap.comp_apply, e₀.fderiv]
          have h2 := hc'.2; dsimp only at h2; rw [Category.assoc, h_fst_at z] at h2
          exact (h_fderiv ▸ h2)
        have h1 : IsFirstOrderConst (atGeneric U.expMap) (e₁ z) (e₁ v) := by
          have hc := hv.comp_hom (snd A A).left
          intro U_op s hU
          have hc' := hc U_op s (by dsimp only; rw [h_snd_at z]; exact hU)
          refine ⟨by rw [Category.assoc, h_snd_at z] at hc'; exact hc'.1, ?_⟩
          have h_fderiv : fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric expSq w ≫ (snd A A).left)) z v =
              fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap w)) (e₁ z) (e₁ v) := by
            have hcomp : (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric expSq w ≫ (snd A A).left)) =
                (fun u ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap u)) ∘ e₁ :=
              funext fun w ↦ congrArg (PointFn.ofSection s ⟨ℂ⟩) (h_snd_at w)
            rw [hcomp]
            have hdiff : DifferentiableAt ℂ (fun u ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap u)) (e₁ z) :=
              ((U.holomorphicAt (e₁ z) (PointFn.isRegularOn_ofSection s) hU).2).differentiableAt
            rw [fderiv_comp z hdiff (e₁.differentiableAt), ContinuousLinearMap.comp_apply, e₁.fderiv]
          have h2 := hc'.2; dsimp only at h2; rw [Category.assoc, h_snd_at z] at h2
          exact (h_fderiv ▸ h2)
        have hv0 : e₀ v = 0 := (U.immersive (e₀ z)).2 _ h0
        have hv1 : e₁ v = 0 := (U.immersive (e₁ z)).2 _ h1
        ext ⟨i, x⟩
        fin_cases i
        · exact congrFun hv0 x
        · exact congrFun hv1 x⟩
      universal := fun {W} _ γ hγ ↦ by
        let γ₀ : W →+ (𝟙_ (Over (Spec ⟨O⟩)) ⟶ A) :=
          { toFun := fun w ↦ γ w ≫ fst A A
            map_zero' := by simp
            map_add' := fun w₁ w₂ ↦ by simp [add_comp] }
        let γ₁ : W →+ (𝟙_ (Over (Spec ⟨O⟩)) ⟶ A) :=
          { toFun := fun w ↦ γ w ≫ snd A A
            map_zero' := by simp
            map_add' := fun w₁ w₂ ↦ by simp [add_comp] }
        have hγ₀ : HolomorphicAt (atGeneric γ₀) 0 := by
          intro U_op f hf hU
          have h_eq : ∀ w, atGeneric γ₀ w = atGeneric γ w ≫ (fst A A).left := fun w ↦ by
            change (toUnit (Over.mk ValuativeArc.genericPt) ≫ (γ w ≫ fst A A)).left = _
            rw [← Category.assoc]; rfl
          have hf_pull : PointFn.IsRegularOn (fun B t ↦ f B (t ≫ (fst A A).left))
              ((fst A A).left ⁻¹ᵁ U_op) := fun {_ _} φ t ht ↦ by
            change f _ ((Spec.map φ ≫ t) ≫ (fst A A).left) = _
            rw [Category.assoc]; exact hf φ (t ≫ (fst A A).left) (landsIn_preimage.1 ht)
          have h := hγ hf_pull (landsIn_preimage.2 (by rwa [← h_eq 0]))
          exact ⟨h.1.mono fun w hw ↦ by rw [h_eq w]; exact landsIn_preimage.1 hw,
            by simpa only [h_eq] using h.2⟩
        have hγ₁ : HolomorphicAt (atGeneric γ₁) 0 := by
          intro U_op f hf hU
          have h_eq : ∀ w, atGeneric γ₁ w = atGeneric γ w ≫ (snd A A).left := fun w ↦ by
            change (toUnit (Over.mk ValuativeArc.genericPt) ≫ (γ w ≫ snd A A)).left = _
            rw [← Category.assoc]; rfl
          have hf_pull : PointFn.IsRegularOn (fun B t ↦ f B (t ≫ (snd A A).left))
              ((snd A A).left ⁻¹ᵁ U_op) := fun {_ _} φ t ht ↦ by
            change f _ ((Spec.map φ ≫ t) ≫ (snd A A).left) = _
            rw [Category.assoc]; exact hf φ (t ≫ (snd A A).left) (landsIn_preimage.1 ht)
          have h := hγ hf_pull (landsIn_preimage.2 (by rwa [← h_eq 0]))
          exact ⟨h.1.mono fun w hw ↦ by rw [h_eq w]; exact landsIn_preimage.1 hw,
            by simpa only [h_eq] using h.2⟩
        obtain ⟨F₀, hF₀⟩ := U.universal γ₀ hγ₀
        obtain ⟨F₁, hF₁⟩ := U.universal γ₁ hγ₁
        refine ⟨(pairToFin2' X).toContinuousLinearMap.comp (F₀.prod F₁), fun w ↦ ?_⟩
        apply CartesianMonoidalCategory.hom_ext
        · simpa [expSq, pairToFin2', lift_fst, γ₀] using hF₀ w
        · simpa [expSq, pairToFin2', lift_snd, γ₁] using hF₁ w }

lemma uniformisationSquareNoEmb_expMap_fst {O X : Type} [CommRing O] [ValuativeArc O] [Fintype X]
    {A : Over (Spec ⟨O⟩)} [AddObj A] (U : Uniformisation A (X → ℂ)) (z : Fin 2 × X → ℂ) :
    (uniformisationSquareNoEmb U).expMap z ≫ fst A A = U.expMap (fun x ↦ z (0, x)) :=
  lift_fst _ _

lemma uniformisationSquareNoEmb_expMap_snd {O X : Type} [CommRing O] [ValuativeArc O] [Fintype X]
    {A : Over (Spec ⟨O⟩)} [AddObj A] (U : Uniformisation A (X → ℂ)) (z : Fin 2 × X → ℂ) :
    (uniformisationSquareNoEmb U).expMap z ≫ snd A A = U.expMap (fun x ↦ z (1, x)) :=
  lift_snd _ _

private lemma isIntegralLieVector_squareNoEmb {X : Type} [Fintype X]
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    (U : Uniformisation A (X → ℂ)) {w : X → ℂ} (hw : IsIntegralLieVector U w) :
    ∀ a : Fin 2, IsIntegralLieVector (uniformisationSquareNoEmb U)
      (fun ij : Fin 2 × X ↦ if ij.1 = a then w ij.2 else 0) := by
  intro a
  obtain ⟨v, hv_inf, hv_der⟩ := hw
  let zeroA : Over.mk (specMap (TrivSqZeroExt.inlHom (embValRing (p := p)) (embValRing (p := p)))) ⟶ A := 0
  let v_sq : Over.mk (specMap (TrivSqZeroExt.inlHom (embValRing (p := p)) (embValRing (p := p)))) ⟶ A ⊗ A :=
    if a = 0 then lift v zeroA else lift zeroA v
  let incl : A ⟶ A ⊗ A := if a = 0 then lift (𝟙 A) (toUnit A ≫ 0) else lift (toUnit A ≫ 0) (𝟙 A)
  have hv_eq : v_sq = v ≫ incl := by
    fin_cases a
    · apply CartesianMonoidalCategory.hom_ext <;> simp [v_sq, incl, zeroA]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [v_sq, incl, zeroA]
  have h0_incl : (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A) ≫ incl = 0 := by
    fin_cases a
    · apply CartesianMonoidalCategory.hom_ext <;> simp [incl]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [incl]
  have hexp_incl (c : ℂ) :
      (uniformisationSquareNoEmb U).expMap
        (c • fun ij : Fin 2 × X ↦ if ij.1 = a then w ij.2 else 0) =
      U.expMap (c • w) ≫ incl := by
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl | rfl
    · apply CartesianMonoidalCategory.hom_ext
      · rw [uniformisationSquareNoEmb_expMap_fst]
        simp [incl]; rfl
      · have h0 : (fun x : X ↦ (c • fun ij : Fin 2 × X ↦ if ij.1 = (0 : Fin 2) then w ij.2 else 0) (1, x)) = 0 := by
          ext x; simp
        rw [uniformisationSquareNoEmb_expMap_snd, h0, map_zero]
        simp [incl]
    · apply CartesianMonoidalCategory.hom_ext
      · have h0 : (fun x : X ↦ (c • fun ij : Fin 2 × X ↦ if ij.1 = (1 : Fin 2) then w ij.2 else 0) (0, x)) = 0 := by
          ext x; simp
        rw [uniformisationSquareNoEmb_expMap_fst, h0, map_zero]
        simp [incl]
      · rw [uniformisationSquareNoEmb_expMap_snd]
        simp [incl]; rfl
  refine ⟨v_sq, ?_, fun V hV s ↦ ?_⟩
  · rw [hv_eq]
    change _ ≫ (v ≫ incl) = 0
    rw [← Category.assoc, hv_inf]
    have h0_eq : (0 : Over.mk (specMap (TrivSqZeroExt.fstHom (embValRing (p := p))
        (embValRing (p := p)) (embValRing (p := p))).toRingHom ≫
        specMap (TrivSqZeroExt.inlHom (embValRing (p := p)) (embValRing (p := p)))) ⟶ A) =
        toUnit _ ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A) :=
      (AddMonObj.comp_zero (toUnit _)).symm
    rw [h0_eq, Category.assoc, h0_incl, AddMonObj.comp_zero]
  · let V₀ : A.left.Opens := incl.left ⁻¹ᵁ V
    have hV₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V₀ := by
      refine landsIn_preimage.2 ?_
      have h0_eq : (0 : 𝟙_ _ ⟶ A).left ≫ incl.left = (0 : 𝟙_ _ ⟶ A ⊗ A).left :=
        congrArg Over.Hom.left h0_incl
      rwa [h0_eq]
    let s₀ : Γ(A.left, V₀) := incl.left.appLE V V₀ le_rfl s
    have h_app_eq {R_pt : CommRingCat} (x : Spec R_pt ⟶ A.left) (hx : LandsIn x V₀) :
        PointFn.ofSection s R_pt (x ≫ incl.left) = PointFn.ofSection s₀ R_pt x :=
      (PointFn.ofSection_appLE incl.left le_rfl s hx).symm
    have hv_lands : LandsIn v.left V₀ := by
      have hsq : IsSqZeroExt (CommRingCat.ofHom
          (TrivSqZeroExt.fstHom (embValRing (p := p)) (embValRing (p := p)) (embValRing (p := p))).toRingHom) :=
        ⟨fun r ↦ ⟨TrivSqZeroExt.inl r, rfl⟩, fun {x y} hx hy ↦ by
          have hx0 : x.fst = 0 := hx
          have hy0 : y.fst = 0 := hy
          ext <;> simp [hx0, hy0]⟩
      have h0_v : specMap (TrivSqZeroExt.fstHom (embValRing (p := p)) (embValRing (p := p))
          (embValRing (p := p))).toRingHom ≫ v.left =
          (toUnit (Over.mk (specMap (TrivSqZeroExt.fstHom (embValRing (p := p))
            (embValRing (p := p)) (embValRing (p := p))).toRingHom ≫
            specMap (TrivSqZeroExt.inlHom (embValRing (p := p)) (embValRing (p := p))))) ≫
            (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A)).left := by
        have h1 := congrArg Over.Hom.left hv_inf
        rw [AddMonObj.comp_zero]
        simpa only [Over.comp_left, Over.homMk_left] using h1
      exact hsq.landsIn_of_comp (h0_v.symm ▸ (hV₀.comp _))
    have hv_sec : PointFn.ofSection s _ v_sq.left = PointFn.ofSection s₀ _ v.left := by
      rw [hv_eq, Over.comp_left]
      exact h_app_eq v.left hv_lands
    have hnear : ∀ᶠ c : ℂ in 𝓝 (0 : ℂ), LandsIn (atGeneric U.expMap (c • w)) V₀ := by
      have h0U : LandsIn (atGeneric U.expMap 0) V₀ := by
        have h0_at : atGeneric U.expMap 0 =
            ValuativeArc.genericPt ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left := by
          change (toUnit (Over.mk ValuativeArc.genericPt) ≫ U.expMap 0).left = _
          rw [map_zero]; rfl
        rw [h0_at]; exact hV₀.comp _
      have hhol := (U.holomorphicAt 0 (PointFn.isRegularOn_ofSection s₀) h0U).1
      have hcont : Continuous (fun c : ℂ ↦ c • w) := continuous_id.smul continuous_const
      exact (hcont.continuousAt (x := (0 : ℂ))).eventually (by simpa only [zero_smul] using hhol)
    have hev_eq :
        (fun c : ℂ ↦ PointFn.ofSection s ⟨ℂ⟩
          (atGeneric (uniformisationSquareNoEmb U).expMap
            (c • fun ij : Fin 2 × X ↦ if ij.1 = a then w ij.2 else 0))) =ᶠ[𝓝 (0 : ℂ)]
        (fun c : ℂ ↦ PointFn.ofSection s₀ ⟨ℂ⟩ (atGeneric U.expMap (c • w))) := by
      filter_upwards [hnear] with c hc
      have hat : atGeneric (uniformisationSquareNoEmb U).expMap
          (c • fun ij : Fin 2 × X ↦ if ij.1 = a then w ij.2 else 0) =
          atGeneric U.expMap (c • w) ≫ incl.left := by
        change (toUnit (Over.mk ValuativeArc.genericPt) ≫ _).left = _
        rw [hexp_incl c, ← Category.assoc]; rfl
      rw [hat]
      exact h_app_eq _ hc
    rw [hv_sec, hev_eq.deriv_eq]
    exact hv_der V₀ hV₀ s₀

omit [PadicPlace p] in
private lemma rotation_of_cleared_local {X : Type} [Fintype X]
    {A B : SmoothChart p X} {u g f : (MvPowerSeries X ℂ_[p])ˣ}
    {a b : X → ℂ_[p]} (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hu : A.unitMem u) (hg : B.unitMem (dilate b g / g)) (heq : g = dilate a f * u) :
    (SmoothChart.maximal p X).unitMem (dilate b f / f) := by
  let T := SmoothChart.maximal p X
  have unitMem_div {C : SmoothChart p X} {x y : (MvPowerSeries X ℂ_[p])ˣ}
      (hx : C.unitMem x) (hy : C.unitMem y) : C.unitMem (x / y) :=
    ⟨C.ring.mul_mem hx.1 hy.2, by simpa [div_eq_mul_inv] using C.ring.mul_mem hy.1 hx.2⟩
  have maximal_dilate {c : X → ℂ_[p]} (hc : ∀ i, ‖c i‖ ≤ 1)
      {C : SmoothChart p X} {x : (MvPowerSeries X ℂ_[p])ˣ} (hx : C.unitMem x) :
      T.unitMem (dilate c x) :=
    ⟨⟨C.rescaled c hc, _, hx.1, rfl⟩, ⟨C.rescaled c hc, _, hx.2, rfl⟩⟩
  have dilate_dilate (c d : X → ℂ_[p]) (x : (MvPowerSeries X ℂ_[p])ˣ) :
      dilate c (dilate d x) = dilate (c * d) x :=
    Units.ext (by simp [dilate, rescale_rescale, mul_comm])
  have hu' : T.unitMem u := ⟨⟨A, hu.1⟩, ⟨A, hu.2⟩⟩
  have hg' : T.unitMem (dilate b g / g) := ⟨⟨B, hg.1⟩, ⟨B, hg.2⟩⟩
  have h := unitMem_div hg' (unitMem_div (maximal_dilate hb hu) hu')
  have hfactor : (dilate b g / g) / (dilate b u / u) = dilate a (dilate b f / f) := by
    rw [heq]
    change (Units.map _ _ / _) / _ = Units.map _ _
    rw [map_mul, map_div]
    change (_ * _ / _) / _ = dilate a (dilate b f) / _
    rw [dilate_dilate a b, mul_comm a b, ← dilate_dilate b a]
    simp only [dilate]
    rw [mul_div_mul_comm, mul_div_cancel_right]
  rw [hfactor] at h
  have hi : ∀ i, ‖a⁻¹ i‖ ≤ 1 := fun i ↦ by simp [ha]
  have h' := maximal_dilate hi h
  have hae : a⁻¹ * a = 1 := funext fun i ↦ inv_mul_cancel₀ (norm_ne_zero_iff.mp ((ha i).trans_ne one_ne_zero))
  rw [dilate_dilate, hae] at h'
  simpa [dilate] using h'

/-- **Embedding-free CM rotation comparison on a `ClearedThetaChart`:** replaces
`ClearedThetaChart.rotation_mem` (which required `C.line.IsProjEmbedding A.hom` solely to
construct `R`) by taking the given CM endomorphism `R : A ⟶ A` and `(C.line.pull R.left).picClass = C.line.picClass`. -/
private theorem rotation_mem_of_endomorphism {E n O κ ι Y : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype Y] [CommRing O] [ValuativeArc O]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] {U : Uniformisation A (InfinitePlace E × n → ℂ)}
    {L : LineBundle A.left κ} {W : Space E n 1} {φ : 𝒮 W} {q : ℕ}
    {t : InfinitePlace E → ℂ} {f : (MvPowerSeries (InfinitePlace E × n) ℂ_[p])ˣ}
    (C : ClearedThetaChart W φ U L q t f ι Y)
    (hc : CenteredAtIdentity C.point.complexPoint) (hi : CenteredAtIdentity C.point.integralPoint)
    (hΛ : U.lattice = realLattice E n) (hq : p.Coprime q)
    (r : 𝓞 E) (hr : r * star r = 1)
    (R : A ⟶ A) (hR : IsAdditive R)
    (hE : ∀ z, U.expMap z ≫ R = U.expMap (cmActionFock E n r z))
    (hL : (C.line.pull R.left).picClass = C.line.picClass) :
    (SmoothChart.maximal p _).unitMem (dilate (fun i ↦ ιₚ (Φ i.1 (r : E))) f / f) := by
  let X := InfinitePlace E × n
  let b (x : X) := Φ x.1 (r : E)
  let Q := cmActionFock E n r
  have he (z) : atGeneric U.expMap (Q z) = atGeneric U.expMap z ≫ R.left := by
    simp [atGeneric, Q, ← hE]
  have hB : pullForm Q (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) =
      pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _) := pullForm_rotation q r hr
  let d := C.theta 0 C.index
  have hd : d ≠ 0 := C.nonzero
  have h0 : constantCoeff C.series = d := by
    have h := congrArg PowerSeries.constantCoeff (C.readsFrame 0)
    simp [alongLine] at h
    exact (constantCoeff_C _).symm.trans h
  let G := (isUnit_iff_constantCoeff.mpr (h0 ▸ hd.isUnit)).unit
  let c := Units.map (MvPowerSeries.C (σ := X)).toMonoidHom (Units.mk0 d hd)
  let F := G / c
  have hF : ReadsNormalizedCoord (fun z ↦ C.theta z C.index) (fun x ↦ t x.1) F :=
    readsNormalizedCoord_div_const (differentiable_of_mem_thetaSpace (C.coords.mem_thetaSpace C.index))
      hd G C.readsFrame
  have hθ := C.point.rotation_unitMem C.coords U.holomorphicAt U.atGeneric_add_of_mem R.left Q b
    (fun _ ↦ rfl) he (hΛ ▸ (isHermitianAction_realLattice E n).map_mem r) hB hL _ C.nonzero
    (landsIn_inf.mpr ⟨C.complexOpen, hc.landsIn_endomorphism C.complexOpen R⟩)
    (landsIn_inf.mpr ⟨C.integralOpen, hi.landsIn_endomorphism C.integralOpen R⟩) F hF
  let I := (MvPowerSeries.map (σ := X) ιₚ).toMonoidHom
  let a (_ : X) := (q : ℂ_[p])
  let v := Units.map (coordinatePullback C.point.param C.point.centered).toMonoidHom C.frameUnit
  have hv := SmoothChart.ofGroupLaw_unitMem C.point.param C.point.centered C.point.law C.point.addition
    C.point.tangent C.frameUnit
  have heq : Units.map I G = dilate a f * v := Units.ext C.frame_eq
  have hconst : dilate (ιₚ ∘ b) (Units.map I c) = Units.map I c := by
    apply Units.ext
    change rescale _ ((MvPowerSeries.map ιₚ) (MvPowerSeries.C d)) = (MvPowerSeries.map ιₚ) (MvPowerSeries.C d)
    rw [map_C, rescale_eq_subst, subst_C]
  have hr' : dilate (ιₚ ∘ b) (Units.map I F) / Units.map I F =
      dilate (ιₚ ∘ b) (Units.map I G) / Units.map I G := by
    dsimp only [F]
    rw [map_div]
    change Units.map _ _ / _ = _
    rw [map_div]
    change (dilate _ _ / dilate _ (Units.map I c)) / _ = _
    rw [hconst, div_div_div_cancel_right]
  change (SmoothChart.ofGroupLaw _ _ _ _ _).unitMem (dilate (ιₚ ∘ b) (Units.map I F) / Units.map I F) at hθ
  rw [hr'] at hθ
  exact rotation_of_cleared_local (fun _ ↦ hq.norm_natCast_eq_one ℂ_[p])
    (fun i ↦ norm_ringOfIntegers_le (ιₚ.comp (Φ i.1)) r) hv hθ heq

/-- Helper: constructs a centered `MatchedFormalPoint` from `SmoothOfRelativeDimension d` and
`IsIntegralLieVector` (ZERO projective embedding). -/
private theorem exists_matchedFormalPoint_of_integralLie {X : Type} [Fintype X] [DecidableEq X]
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    (U : Uniformisation A (X → ℂ)) {d : ℕ} (hsmooth : SmoothOfRelativeDimension d A.hom)
    (t : X → ℂ) (hlie : ∀ i : X, IsIntegralLieVector U (Pi.single i (t i))) :
    ∃ M₁ : MatchedFormalPoint (atGeneric U.expMap) t p (Fin d),
      CenteredAtIdentity M₁.complexPoint ∧
      M₁.integralPoint ≫ A.hom =
        specMap ((MvPowerSeries.C (σ := Fin d)).comp (embValRingToValRingCp (p := p))) ∧
      specMap (MvPowerSeries.constantCoeff (σ := Fin d)) ≫ M₁.integralPoint =
        specMap (embValRingToValRingCp (p := p)) ≫
          (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left := by
  obtain ⟨V_et, z, hV, hz, h₀⟩ := exists_isAffineOpen_isEtaleChart_zero hsmooth
  have htan (i : X) (y : Fin d) :
      ‖ιₚ (deriv (fun c : ℂ ↦ PointFn.ofSection (z y) ⟨ℂ⟩
        (atGeneric U.expMap (c • Pi.single i (t i)))) 0)‖ ≤ 1 := by
    obtain ⟨v, -, hv⟩ := hlie i
    rw [← hv V_et h₀ (z y)]
    exact (PointFn.ofSection (z y) _ v.left).snd.property
  obtain ⟨M₀, hx, hparam⟩ :=
    exists_matchedFormalPoint (U := U) (t := t) (β := embValRingToValRingCp) hV hz h₀
      embValRingToValRingCp_spec
      (fun x hx i y ↦ by
        rw [constantCoeff_pderiv_chartParam_eq_deriv embValRingToValRingCp h₀ hx i y]
        exact htan i y)
  have hz_f : integralZero (A := A) embValRingToValRingCp ≫ A.hom =
      Spec.map (CommRingCat.ofHom embValRingToValRingCp) := by
    rw [integralZero, Category.assoc, Over.w]; exact Category.comp_id _
  have hz_V : LandsIn (integralZero (A := A) embValRingToValRingCp) V_et := h₀.comp _
  obtain ⟨I, ⟨hI_f, hI_V, hI_coords, hI_const⟩, -⟩ :=
    existsUnique_formalPoint (ι := Fin d) hV hz hz_f hz_V
  have hI_f' : I ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := Fin d) (R := valRingCp p)).comp embValRingToValRingCp) := hI_f
  obtain ⟨centered, hcmp⟩ :=
    exists_compare_chartParam (U := U) (t := t) (β := embValRingToValRingCp) hV hz h₀
      embValRingToValRingCp_spec hx hI_f' hI_V hI_coords hI_const
  let M₁ : MatchedFormalPoint (atGeneric U.expMap) t p (Fin d) :=
    { M₀ with
      integralPoint := I
      compare := by
        have hcp : coordinatePullback M₀.param M₀.centered =
            coordinatePullback (chartParam z embValRingToValRingCp M₀.complexPoint) centered := by
          congr 1
        rw [hcp]; exact hcmp }
  exact ⟨M₁, CenteredAtIdentity.of_isTaylorPoint hx, hI_f', hI_const⟩

/-- **ZERO-`IsProjEmbedding` discharge of `M.HasMarkedEndpointSections δ` (`C/END-11`):**
for ANY integral CM abelian scheme `A` over `Spec ⟨embValRing p⟩` with `SmoothOfRelativeDimension d A.hom`,
a basepoint-free linear system `N` (NOT a projective embedding!) of `(L.pull (q • 𝟙 A).left)` with
`p.Coprime q` and `r`-rotation Picard invariance, and `IsIntegralLieVector` along each marked direction,
discharges `M.HasMarkedEndpointSections (p := p) δ` for EVERY nonzero `δ : 𝓞 (P.E s)`! -/
theorem hasMarkedEndpointSections_of_linearSystem_and_integralLie
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    [ModuleObj (𝓞 (P.E s)) A] {U : Uniformisation A (P.Φ s × Unit → ℂ)}
    {κ ι : Type} {L : LineBundle A.left κ} [Finite ι] {q d : ℕ}
    (M : ERH.ThetaModel P s) (hVac : P.HasIntegralVacuum)
    {N : LineBundle A.left ι} {θ : (P.Φ s × Unit → ℂ) → ι → ℂ} {χ : (P.Φ s × Unit → ℂ) → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (hΛ : U.lattice = realLattice (P.E s) Unit) (hq : p.Coprime q)
    (hpull : N.picClass = (L.pull (q • 𝟙 A).left).picClass)
    (hpar : L.picClass.ParallelogramLaw)
    (hχ : ∀ γ ∈ idealLattice (P.E s) Unit,
      χ (realImage γ) = (stdLattice.semichar (finiteImage (q • γ)))⁻¹)
    (he : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) Unit b z) = b • U.expMap z)
    (hclass : ∀ {B : Over (Spec (CommRingCat.of (embValRing (p := p))))} (b : 𝓞 (P.E s)) (x y : B ⟶ A),
      L.picClass.pairing (b • x) y = L.picClass.pairing x (star b • y))
    (hrot_pic : ∀ r : 𝓞 (P.E s), r * star r = 1 → (N.pull (r • 𝟙 A).left).picClass = N.picClass)
    (hsmooth : SmoothOfRelativeDimension d A.hom)
    (hlie : ∀ j : P.Φ s × Unit, IsIntegralLieVector U (Pi.single j (M.s_upper j.1)))
    {δ : 𝓞 (P.E s)} (hδ : δ ≠ 0) :
    M.HasMarkedEndpointSections (p := p) δ := by
  have hq0 : q ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hq)
  have hqO : IsUnit (q : embValRing (p := p)) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨(q : ℂ)⁻¹, ?_⟩, ?_⟩
    · change ‖ιₚ (q : ℂ)⁻¹‖ ≤ 1
      simp only [map_inv₀, map_natCast, norm_inv, hq.norm_natCast_eq_one ℂ_[p], inv_one, le_refl]
    · exact Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq0))
  obtain ⟨M₁, hc₁, h_base_int, h_origin_int⟩ :=
    exists_matchedFormalPoint_of_integralLie U hsmooth (fun j ↦ M.s_upper j.1) hlie
  have hi_of {Y : Type} [Fintype Y] {B : Over (Spec (CommRingCat.of (embValRing (p := p))))}
      [IsAbelianScheme B]
      {pt : Spec (CommRingCat.of (MvPowerSeries Y (valRingCp p))) ⟶ B.left}
      (horig : specMap (MvPowerSeries.constantCoeff (σ := Y)) ≫ pt =
        specMap (embValRingToValRingCp (p := p)) ≫
          (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ B).left) :
      CenteredAtIdentity pt := by
    refine ⟨(specMap (embValRingToValRingCp (p := p))) (IsLocalRing.closedPoint (valRingCp p)), ?_⟩
    have hloc : IsLocalHom (MvPowerSeries.constantCoeff (σ := Y) (R := valRingCp p)) :=
      ⟨fun f hf ↦ (MvPowerSeries.isUnit_iff_constantCoeff).2 hf⟩
    have hcp : (specMap (MvPowerSeries.constantCoeff (σ := Y) (R := valRingCp p)))
        (IsLocalRing.closedPoint (valRingCp p)) = IsLocalRing.closedPoint (MvPowerSeries Y (valRingCp p)) := by
      apply PrimeSpectrum.ext
      exact ((IsLocalRing.local_hom_tfae (MvPowerSeries.constantCoeff (σ := Y) (R := valRingCp p))).out 1 5).mp hloc
    change (0 : 𝟙_ _ ⟶ B).left ((specMap (embValRingToValRingCp (p := p))) (IsLocalRing.closedPoint _)) =
      pt (IsLocalRing.closedPoint _)
    rw [← hcp]
    exact congrArg (fun f : Spec ⟨valRingCp p⟩ ⟶ B.left ↦ f (IsLocalRing.closedPoint _)) horig.symm
  have hi₁ : CenteredAtIdentity M₁.integralPoint := hi_of h_origin_int
  obtain ⟨θ', H', hsec, hbound⟩ :=
    exists_primitive_vacuum_presentation H hΛ hq0 hqO hpull hpar hχ hVac
  obtain ⟨i, hW⟩ := N.exists_landsIn (U.expMap 0).left
  have hW₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left (N.opens i) := by
    simpa only [map_zero] using hW
  have hθ : θ' 0 i ≠ 0 := ((H'.hasFieldCoords 0 i).1.mp (hW.comp _)).ne_zero
  have hnorm : ‖ιₚ (θ' 0 i)‖ ≤ 1 := hbound i hW
  let W := stdSpace (P.E s) Unit
  have hvac : W.entireTheta (intVacuum W) = P.vacuumScale s • W.entireTheta W.vacElem := by
    rw [intVacuum, Fintype.card_unique, pow_one, ← W.entireThetaHom_apply, map_smul,
      W.entireThetaHom_apply]
  have hθ_fn : IsThetaFunction (idealLattice (P.E s) Unit) (W.entireTheta (intVacuum W)) :=
    W.isThetaFunction_iff.mpr ⟨_, hvac.symm⟩
  have hθ_ne : W.entireTheta (intVacuum W) ≠ 0 := by
    rw [hvac]; exact smul_ne_zero (P.vacuumScale_ne_zero s) W.entireTheta_vacElem_ne_zero
  obtain ⟨G, C, hM, hN, hG0, hG⟩ := exists_clearedThetaChart H' hΛ hq0 hpull hsec hθ_fn hθ_ne
    M₁ i hθ (by simpa using hc₁.landsIn_of_comp_zero (𝟙 _) (by simp) hW₀)
    (by simpa using hi₁.landsIn_of_comp_zero (𝟙 _) (by simp) hW₀)
  let f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ :=
    Units.map (MvPowerSeries.map ιₚ).toMonoidHom G
  let c₀ : ℂ_[p]ˣ := Units.mk0 (ιₚ (θ' 0 i)) (by simp [hθ])
  have hf0 : constantCoeff (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) = c₀ := by
    change constantCoeff (MvPowerSeries.map ιₚ (G : MvPowerSeries (P.Φ s × Unit) ℂ)) = ιₚ (θ' 0 i)
    rw [constantCoeff_map, hG0]
  obtain ⟨r, hr, hr1⟩ := exists_norm_one_rotation (E := P.E s)
  have hrot_f : (SmoothChart.maximal p (P.Φ s × Unit)).unitMem
      (dilate (fun j ↦ ιₚ (Φ j.1 (r : P.E s))) f / f) := by
    have hR_add : IsAdditive (r • 𝟙 A) := isAdditive_of_universal (by simp [ModuleObj.comp_smul, smul_add])
    refine rotation_mem_of_endomorphism C (hM ▸ hc₁) (hM ▸ hi₁) hΛ hq r hr (r • 𝟙 A)
      hR_add (fun z ↦ ?_) (by rw [hN]; exact hrot_pic r hr)
    rw [ModuleObj.comp_smul, Category.comp_id, ← he r z]
  let : IsAbelianScheme (A ⊗ A) := IsAbelianScheme.prod
  have hsmooth_sq : SmoothOfRelativeDimension (d + d) (A ⊗ A).hom :=
    inferInstanceAs (SmoothOfRelativeDimension (d + d) (pullback.fst A.hom A.hom ≫ A.hom))
  let U_sq := uniformisationSquareNoEmb U
  have hlie_sq : ∀ j : Fin 2 × (P.Φ s × Unit), IsIntegralLieVector U_sq (Pi.single j (M.s_upper j.2.1)) := by
    rintro ⟨a, j⟩
    have hvec : (Pi.single (a, j) (M.s_upper j.1) : Fin 2 × (P.Φ s × Unit) → ℂ) =
        fun ij : Fin 2 × (P.Φ s × Unit) ↦
          if ij.1 = a then (Pi.single j (M.s_upper j.1) : P.Φ s × Unit → ℂ) ij.2 else 0 := by
      ext ⟨b, k⟩
      by_cases hba : b = a <;> by_cases hkj : k = j <;> simp [hba, hkj]
    rw [hvec]
    exact isIntegralLieVector_squareNoEmb U (hlie j) a
  obtain ⟨M₂_raw, hc₂_raw, -, h_origin_int₂⟩ :=
    exists_matchedFormalPoint_of_integralLie U_sq hsmooth_sq (fun j ↦ M.s_upper j.2.1) hlie_sq
  have hq_norm : ‖ιₚ (q : ℂ)⁻¹‖ ≤ 1 := by
    simp only [map_inv₀, map_natCast, norm_inv, hq.norm_natCast_eq_one ℂ_[p], inv_one, le_refl]
  let M₂ := M₂_raw.rescaleUnit (q : ℂ)⁻¹ hq_norm
  have hc₂ : CenteredAtIdentity M₂.complexPoint := hc₂_raw.rescaleUnit (q : ℂ)⁻¹ hq_norm
  have hi₂ : CenteredAtIdentity M₂.integralPoint := hi_of h_origin_int₂
  have hx₀ : (0 : 𝟙_ _ ⟶ A ⊗ A) ≫ fst A A = 0 := AddMonObj.zero_comp (fst A A)
  have hy₀ : (0 : 𝟙_ _ ⟶ A ⊗ A) ≫ snd A A = 0 := AddMonObj.zero_comp (snd A A)
  have hz₀ (a b : 𝓞 (P.E s)) : (0 : 𝟙_ _ ⟶ A ⊗ A) ≫ (a • fst A A + b • snd A A) = 0 := by
    simp [comp_add, ModuleObj.comp_smul, hx₀, hy₀]
  have hadj_E (v : 𝓞 (P.E s)) :
      (SmoothChart.maximal p (Fin 2 × (P.Φ s × Unit))).unitMem
        (poincare f (fun j ↦ ιₚ (Φ j.1 (v : P.E s))) 1 /
          poincare f 1 (fun j ↦ ιₚ (Φ j.1 ((star v : 𝓞 (P.E s)) : P.E s)))) := by
    have hpair : N.picClass.pairing (v • fst A A) (snd A A) =
        N.picClass.pairing (fst A A) (star v • snd A A) := by
      rw [hpull, ← Pic.pull_picClass, pull_nsmul_eq_sq_smul hpar]
      rw [hpar.nsmul_pairing_eq_pairing_nsmul, hpar.nsmul_pairing_eq_pairing_nsmul,
        hpar.pairing_nsmul_left, hpar.pairing_nsmul_left, hclass]
    exact rosati_unitMem_of_pairing_raw (E := P.E s) (n := Unit) (q := q)
      (t := fun j ↦ (q : ℂ)⁻¹ * M.s_upper j.1) H' M₂ (fst A A) (snd A A)
      (uniformisationSquareNoEmb_expMap_fst U) (uniformisationSquareNoEmb_expMap_snd U) he v hpair i hθ
      (fun a c ↦ hc₂.landsIn_of_comp_zero _ (hz₀ a c) hW₀)
      (fun a c ↦ hi₂.landsIn_of_comp_zero _ (hz₀ a c) hW₀) G hG
  have hsmooth_f := hasSmoothMarkedTranslates_of_cm_chart W C (hM ▸ hc₁) (hM ▸ hi₁) hΛ hpar he hq
    hδ (fun x y ↦ (hclass δ x y).symm)
  obtain ⟨frame, comparisons, translates⟩ :=
    comparedMarkedTranslates_of_rosati_parts M.s_upper f c₀ hf0 hnorm hr1 hrot_f hadj_E hsmooth_f
  exact Or.inr ⟨1, δ, (one_mul δ).symm, isCoprime_one_right, frame,
    SmoothChart.maximal p _, comparisons, translates⟩

end EmbeddingFree

end Parameters

end New
