import New.Derivatives.Vacuum.TaylorPoint
import New.Derivatives.Vacuum.MarkedFrameComparisons
import New.Derivatives.Vacuum.PhysicalThetaTransport

/-! # The quadratic coefficient of the trace-one graph

The pullbacks along β and 1+β occur on one copy of the abelian variety.
Comparing them detects every quadratic monomial of the normalized basis
on the induced CM type, including mixed directions.
-/

noncomputable section

open New New.Space New.MarkedFrame MvPowerSeries NumberField

namespace ERH.VacuumDescent.CubicalFibreModel

variable {I : Type} [Fintype I]

/-- The quotient of two rigidified frames with the same doubling and
trace-one comparisons is constant when the graph separates each pair of axes. -/
theorem eq_one_of_traceOneGraph {q : MvPowerSeries I ℂ} {b : I → ℂ}
    (h₀ : constantCoeff q = 1)
    (double : q ^ 4 = rescale (fun _ : I ↦ (2 : ℂ)) q)
    (graph : rescale (1 + b) q = q ^ 2 * rescale b q)
    (separate : ∀ i j, b i + b j ≠ 1) : q = 1 := by
  let d (i : I) (f : MvPowerSeries I ℂ) := constantCoeff (pderiv i f)
  let h (i j : I) (f : MvPowerSeries I ℂ) := constantCoeff (pderiv j (pderiv i f))
  have dm (i : I) (f g : MvPowerSeries I ℂ) :
      d i (f * g) = constantCoeff f * d i g + constantCoeff g * d i f := by
    simp [d, Derivation.leibniz, smul_eq_mul]
  have dr (i : I) (a : I → ℂ) (f : MvPowerSeries I ℂ) :
      d i (rescale a f) = a i * d i f := by
    simp [d, pderiv_rescale, smul_eq_C_mul, origin_rescale]
  have hr (i j : I) (a : I → ℂ) (f : MvPowerSeries I ℂ) :
      h i j (rescale a f) = a i * a j * h i j f := by
    simp [h, pderiv_rescale, smul_eq_C_mul, origin_rescale, mul_assoc]
  have hm (i j : I) (f g : MvPowerSeries I ℂ) :
      h i j (f * g) = constantCoeff f * h i j g + d j f * d i g +
        constantCoeff g * h i j f + d j g * d i f := by
    simp [d, h, Derivation.leibniz, smul_eq_mul]
    ring
  have linear (i : I) : d i q = 0 := by
    have e := congrArg (d i) graph
    simp only [pow_two, dm, dr, map_mul, origin_rescale, h₀, Pi.add_apply, Pi.one_apply] at e
    linear_combination -e
  apply ERH.PhysicalTransport.mvPowerSeries_eq_one_of_pow_four_eq_rescale_two h₀ double
  intro i j
  have e := congrArg (h i j) graph
  simp only [pow_two, hm, dm, dr, hr, map_mul, origin_rescale, h₀, linear, Pi.add_apply, Pi.one_apply] at e
  apply (mul_eq_zero.mp (show (b i + b j - 1) * h i j q = 0 by linear_combination e)).resolve_left
    (sub_ne_zero.mpr (separate i j))

/-- Reading the same doubling frame and the same trace-one Picard frame
on two normalized units determines their full Taylor series. -/
theorem eq_of_cubical_traceOne {f g : (MvPowerSeries I ℂ)ˣ} {b : I → ℂ}
    (ct : constantCoeff f.val = constantCoeff g.val)
    (double : f ^ 4 / dilate (fun _ : I ↦ (2 : ℂ)) f =
      g ^ 4 / dilate (fun _ : I ↦ (2 : ℂ)) g)
    (graph : dilate (1 + b) f / (f ^ 2 * dilate b f) =
      dilate (1 + b) g / (g ^ 2 * dilate b g))
    (separate : ∀ i j, b i + b j ≠ 1) : f = g := by
  let q := f / g
  have q₀ : constantCoeff q.val = 1 := by
    have eq := congrArg (fun u : (MvPowerSeries I ℂ)ˣ ↦ constantCoeff u.val) (div_mul_cancel f g)
    change constantCoeff (q.val * g.val) = constantCoeff f.val at eq
    rw [map_mul, ct] at eq
    exact mul_right_cancel₀ (g.isUnit.map constantCoeff).ne_zero (eq.trans (one_mul _).symm)
  have quot (a : I → ℂ) : dilate a q = dilate a f / dilate a g :=
    map_div (Units.map (rescale a).toMonoidHom) f g
  have dbl : q ^ 4 = dilate (fun _ : I ↦ (2 : ℂ)) q := by
    rw [quot]
    dsimp only [q]
    rw [div_pow, div_eq_div_iff_mul_eq_mul]
    simpa only [mul_comm] using div_eq_div_iff_mul_eq_mul.mp double
  have gr : dilate (1 + b) q = q ^ 2 * dilate b q := by
    rw [quot, quot, show q ^ 2 = f ^ 2 / g ^ 2 from div_pow .., div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
    simpa only [mul_comm] using div_eq_div_iff_mul_eq_mul.mp graph
  have val := eq_one_of_traceOneGraph q₀ (congrArg Units.val dbl) (congrArg Units.val gr) separate
  exact div_eq_one.mp (Units.ext val : q = 1)

/-- A normalized analytic germ gives a unit whose restriction to each line is
its ordinary Taylor series. -/
theorem exists_lineTaylor_unit {F : (I → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) (h₀ : F 0 = 1) :
    ∃ f : (MvPowerSeries I ℂ)ˣ, constantCoeff f.val = 1 ∧ ∀ v : I → ℂ,
      alongLine v f.val = taylorAtZero fun z : ℂ ↦ F (z • v) := by
  obtain ⟨s,read⟩ := exists_lineTaylor hF
  have h := congrArg PowerSeries.constantCoeff (read 0)
  rw [constantCoeff_alongLine, constantCoeff_taylorAtZero, zero_smul, h₀] at h
  obtain ⟨f,hf⟩ := (MvPowerSeries.isUnit_iff_constantCoeff.mpr (h ▸ isUnit_one))
  exact ⟨f,hf.symm ▸ h,hf.symm ▸ read⟩

/-- A coefficient automorphism changes a line of a formal series by applying
the same automorphism to its direction vector. -/
theorem alongLine_map_conjugate (σ : ℂ ≃+* ℂ) (w : I → ℂ) (s : MvPowerSeries I ℂ) :
    alongLine (σ ∘ w) (MvPowerSeries.map σ.toRingHom s) =
      PowerSeries.map σ.toRingHom (alongLine w s) := by
  change rename _ (rescale _ (MvPowerSeries.map σ.toRingHom s)) =
    MvPowerSeries.map σ.toRingHom (rename _ (rescale w s))
  rw [← rename_map, map_rescale]
  rfl

/-- Two normalized frame germs agree on every line if doubling and the
trace-one endomorphism have common algebraic Taylor multipliers on all lines. -/
theorem eq_of_traceOne_ray_readings (f g : (MvPowerSeries I ℂ)ˣ)
    (ct : constantCoeff f.val = constantCoeff g.val) (b : I → ℂ)
    (double : ∀ v : I → ℂ, ∃ r : PowerSeries ℂ, ∀ u ∈ ({f,g} : Set (MvPowerSeries I ℂ)ˣ),
      alongLine (2 • v) u.val = alongLine v u.val ^ 4 * r)
    (graph : ∀ v : I → ℂ, ∃ r : PowerSeries ℂ, ∀ u ∈ ({f,g} : Set (MvPowerSeries I ℂ)ˣ),
      alongLine ((1+b)*v) u.val = alongLine v u.val ^ 2 * alongLine (b*v) u.val * r)
    (separate : ∀ i j, b i + b j ≠ 1) : f = g := by
  have scale (x v : I → ℂ) (u : (MvPowerSeries I ℂ)ˣ) :
      alongLine v (dilate x u).val = alongLine (x*v) u.val := by
    simp [alongLine, dilate, rescale_rescale]
  have two (v : I → ℂ) : (fun _ : I ↦ (2 : ℂ)) * v = 2 • v := by
    ext i
    simp [two_mul]
  apply eq_of_cubical_traceOne ct _ _ separate
  · apply div_eq_div_iff_mul_eq_mul.mpr
    apply Units.ext
    apply eq_of_forall_alongLine
    intro v
    obtain ⟨r,hr⟩ := double v
    change alongLine v (f.val ^ 4 * (dilate _ g).val) = alongLine v (g.val ^ 4 * (dilate _ f).val)
    rw [map_mul,map_mul,map_pow,map_pow,scale,scale,two,hr f (by simp),hr g (by simp)]
    ring
  · apply div_eq_div_iff_mul_eq_mul.mpr
    apply Units.ext
    apply eq_of_forall_alongLine
    intro v
    obtain ⟨r,hr⟩ := graph v
    change alongLine v ((dilate _ f).val * (g.val ^ 2 * (dilate _ g).val)) =
      alongLine v ((dilate _ g).val * (f.val ^ 2 * (dilate _ f).val))
    simp only [map_mul,map_pow,scale,hr f (by simp),hr g (by simp)]
    ring

/-- Compare analytic frame germs in marked coordinates. The coefficient
automorphism acts on Taylor series and on tangent labels, so no continuity
of the automorphism is used. -/
theorem map_taylor_of_traceOne_factors (σ : ℂ ≃+* ℂ) {F G : (I → ℂ) → ℂ}
    (hf : AnalyticAt ℂ F 0) (hg : AnalyticAt ℂ G 0) (f₀ : F 0 = 1) (g₀ : G 0 = 1)
    (b : I → ℂ) (sep : ∀ i j, b i + b j ≠ 1) :
    let S := fun w : I → ℂ ↦ taylorAtZero fun z : ℂ ↦ F (z • w)
    let T := fun w : I → ℂ ↦ taylorAtZero fun z : ℂ ↦ G (z • (σ ∘ w))
    (∀ w, ∃ r : PowerSeries ℂ, S (2 • w) = S w ^ 4 * r ∧
      T (2 • w) = T w ^ 4 * PowerSeries.map σ.toRingHom r) →
    (∀ w, ∃ r : PowerSeries ℂ, S ((1+b)*w) = S w ^ 2 * S (b*w) * r ∧
      T ((1+b)*w) = T w ^ 2 * T (b*w) * PowerSeries.map σ.toRingHom r) →
    ∀ w, PowerSeries.map σ.toRingHom (S w) = T w := by
  intro S T dbl gr
  obtain ⟨f,hf₀,rf⟩ := exists_lineTaylor_unit hf f₀
  obtain ⟨g,hg₀,rg⟩ := exists_lineTaylor_unit hg g₀
  let g' := Units.map (MvPowerSeries.map (σ := I) σ.symm.toRingHom).toMonoidHom g
  let m := PowerSeries.map σ.symm.toRingHom
  have inv (q : PowerSeries ℂ) : m (PowerSeries.map σ.toRingHom q) = q := by
    ext n
    simp [m,PowerSeries.coeff_map]
  have read (w : I → ℂ) : alongLine w g'.val = m (T w) := by
    have h := alongLine_map_conjugate σ.symm (σ ∘ w) g.val
    rw [rg] at h
    rw [show (σ.symm ∘ σ ∘ w) = w from funext fun i ↦ σ.symm_apply_apply (w i)] at h
    exact h
  have hct : constantCoeff f.val = constantCoeff g'.val := by
    change _ = constantCoeff (MvPowerSeries.map σ.symm.toRingHom g.val)
    rw [constantCoeff_map,hf₀,hg₀,map_one]
  have eq : f = g' := by
    apply eq_of_traceOne_ray_readings f g' hct b _ _ sep
    · intro v
      obtain ⟨r,hs,ht⟩ := dbl v
      refine ⟨r,fun u hu ↦ ?_⟩
      rcases hu with rfl | rfl
      · simpa only [rf] using hs
      · simpa only [read, map_mul, map_pow, inv] using congrArg m ht
    · intro v
      obtain ⟨r,hs,ht⟩ := gr v
      refine ⟨r,fun u hu ↦ ?_⟩
      rcases hu with rfl | rfl
      · simpa only [rf] using hs
      · simpa only [read, map_mul, map_pow, inv] using congrArg m ht
  intro v
  have e := congrArg (fun u : (MvPowerSeries I ℂ)ˣ ↦ alongLine v u.val) eq
  change alongLine v f.val = alongLine v g'.val at e
  rw [rf,read] at e
  change PowerSeries.map σ.toRingHom (taylorAtZero _) = _
  rw [e]
  ext n
  simp [m,PowerSeries.coeff_map]

/-- The trace-one operator in the physical projective graph separates the
quadratic monomials on every totally real base. -/
theorem markedTraceOne_separates {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (i j : P.Φ s) :
    Φ i (traceOneStarInt (P.E s) : P.E s) + Φ j (traceOneStarInt (P.E s) : P.E s) ≠ 1 := by
  have beta : (P.betaFInE s : P.E s) = (1 + P.rE s) / 2 := by
    change algebraMap P.F (P.E s) ((1 + P.rF) / 2) = (1 + P.rE s) / 2
    simp [Parameters.rE, map_ofNat]
  have neg (v : P.Φ s) : (Φ v (traceOneStarInt (P.E s) : P.E s)).im < 0 := by
    rw [coe_traceOneStarInt, P.traceOne_eq_betaFInE, map_star_complex, beta]
    simp only [map_div₀, map_add, map_one, map_ofNat, Complex.star_def, Complex.conj_im,
      Complex.div_ofNat_im, Complex.add_im, Complex.one_im, zero_add]
    linarith [P.phi_rE_im_pos s v]
  intro e
  have h := congrArg Complex.im e
  simp only [Complex.add_im, Complex.one_im] at h
  linarith [neg i, neg j]

end ERH.VacuumDescent.CubicalFibreModel
