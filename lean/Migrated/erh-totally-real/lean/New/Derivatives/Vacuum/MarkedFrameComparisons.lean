import New.Derivatives.Vacuum.MarkedFrameHessian
import Lib.CM.Integrality.WildThetaDisc

/-! # Differentiation of the cubical and Rosati comparisons in marked Lie coordinates

A smooth integral germ pulls back to a differential ring in Lie coordinates.
We differentiate the comparison units there before restricting to the identity
faces. The resulting identities involve no logarithm denominators.
-/

noncomputable section

namespace New.MarkedFrame

open MvPowerSeries Finset
open scoped Classical

variable {R X I : Type} [CommRing R]

/-- Logarithmic derivative of a local frame. Only its inverse as a unit occurs. -/
def gradient (f : (MvPowerSeries X R)ˣ) (i : X) : MvPowerSeries X R :=
  (↑f⁻¹ : MvPowerSeries X R) * pderiv i (f : MvPowerSeries X R)

theorem pderiv_eq_mul_gradient (f : (MvPowerSeries X R)ˣ) (i : X) :
    pderiv i (f : MvPowerSeries X R) = f * gradient f i := by
  simp [gradient, ← mul_assoc]

private theorem gradient_mul (f g : (MvPowerSeries X R)ˣ) (i : X) :
    gradient (f * g) i = gradient f i + gradient g i := by
  apply (f * g).isUnit.mul_left_cancel
  rw [← pderiv_eq_mul_gradient, Units.val_mul, Derivation.leibniz, mul_add]
  rw [pderiv_eq_mul_gradient f, pderiv_eq_mul_gradient g]
  ring

/-- Mixed second logarithmic derivative in the specified order. -/
def hessian (f : (MvPowerSeries X R)ˣ) (i j : X) : MvPowerSeries X R :=
  pderiv j (gradient f i)

private theorem hessian_mul (f g : (MvPowerSeries X R)ˣ) (i j : X) :
    hessian (f * g) i j = hessian f i j + hessian g i j := by
  simp only [hessian, gradient_mul, map_add]

variable [Fintype X] [Fintype I]

/-- Pull back by a sum of marked increments with independent diagonal actions. -/
def pull (a : I → X → R) : MvPowerSeries X R →ₐ[R] MvPowerSeries (I × X) R :=
  substAlgHom (a := fun x ↦ ∑ t : I, a t x • MvPowerSeries.X (t, x))
    (hasSubst_of_constantCoeff_zero (by simp))

private theorem hasSubst_pull (a : I → X → R) :
    HasSubst fun x ↦ ∑ t : I, a t x • (MvPowerSeries.X (t,x) : MvPowerSeries (I × X) R) :=
  hasSubst_of_constantCoeff_zero (by simp)

theorem pderiv_pull (a : I → X → R) (F : MvPowerSeries X R) (t : I) (i : X) :
    pderiv (t,i) (pull a F) = a t i • pull a (pderiv i F) := by
  classical
  have hform (y : X) : pderiv (t,i) (∑ r : I, a r y •
      (MvPowerSeries.X (r,y) : MvPowerSeries (I × X) R)) =
      if y = i then a t i • 1 else 0 := by
    by_cases h : y = i <;> simp [h, pderiv_X, Pi.single_apply, Prod.ext_iff]
  simp [pull, substAlgHom_apply, pderiv_subst (hasSubst_pull a),
    hform, -map_sum]

abbrev pullUnit (a : I → X → R) := Units.map (pull a).toMonoidHom

private theorem gradient_pull (a : I → X → R) (f : (MvPowerSeries X R)ˣ) (t : I) (i : X) :
    gradient (pullUnit a f) (t,i) = a t i • pull a (gradient f i) := by
  change pull a (↑f⁻¹) * pderiv (t,i) (pull a (f : MvPowerSeries X R)) = _
  rw [pderiv_pull, gradient, map_mul, mul_smul_comm]

private theorem hessian_pull (a : I → X → R) (f : (MvPowerSeries X R)ˣ) (t v : I) (i j : X) :
    hessian (pullUnit a f) (t,i) (v,j) = (a t i * a v j) • pull a (hessian f i j) := by
  rw [hessian, gradient_pull, Derivation.map_smul, pderiv_pull, smul_smul]
  rfl

theorem origin_pull (a : I → X → R) (F : MvPowerSeries X R) :
    constantCoeff (pull a F) = constantCoeff F := by
  classical
  rw [pull, substAlgHom_apply, constantCoeff_subst (hasSubst_pull a),
    finsum_eq_single _ 0 fun d hd ↦ ?_]
  · simp
  obtain ⟨i, hi⟩ : ∃ i : X, d i ≠ 0 := Finsupp.ne_iff.1 hd
  simp [Finsupp.prod_fintype, prod_eq_zero (mem_univ i), hi]

theorem restrict_pull (a : I → X → R) (F : MvPowerSeries X R) (t : I) :
    killCompl (Function.Embedding.sectR t X) (pull a F) = rescale (a t) F := by
  classical
  let e := Function.Embedding.sectR t X
  have hform (x : X) : killCompl e (∑ r : I, a r x •
      (MvPowerSeries.X (r,x) : MvPowerSeries (I × X) R)) = a t x • MvPowerSeries.X x := by
    rw [map_sum, sum_eq_single_of_mem t (mem_univ t), map_smul]
    · exact congrArg (a t x • ·) (killCompl_X x)
    exact fun r _ hr ↦ by simp [e, killCompl_X_eq_zero, Prod.ext_iff, hr.symm]
  dsimp only [e] at hform
  ext d
  rw [coeff_killCompl, pull, substAlgHom_apply, coeff_subst (hasSubst_of_constantCoeff_zero (by simp)),
    rescale_eq_subst, coeff_subst (HasSubst.smul_X _)]
  refine finsum_congr fun n ↦ ?_
  simp only [← coeff_killCompl, map_finsuppProd, map_pow, hform, Pi.smul_apply']

omit [Fintype X] in
private theorem gradient_div (f g : (MvPowerSeries X R)ˣ) (i : X) :
    gradient (f / g) i = gradient f i - gradient g i := by
  have h := gradient_mul (f / g) g i
  rw [div_mul_cancel] at h
  exact eq_sub_of_add_eq h.symm

omit [Fintype X] in
private theorem hessian_div (f g : (MvPowerSeries X R)ˣ) (i j : X) :
    hessian (f / g) i j = hessian f i j - hessian g i j := by
  simp only [hessian, gradient_div, map_sub]

private def cubeWeights (S : Finset (Fin 3)) (t : Fin 3) (_ : X) : R :=
  if t ∈ S then 1 else 0

/-- Differentiating the two independent increments in the cube and then restricting
to the first axis gives the log Hessian minus its value at the identity. -/
theorem centeredHessian_eq_cube (K : Type) [NormedField K] (f : (MvPowerSeries X K)ˣ)
    (U : (MvPowerSeries (Fin 3 × X) K)ˣ)
    (hc : WildThetaDisc.CubeEquation (WildThetaDisc.cubeValue (f : MvPowerSeries X K)) (U : _))
    (i j : X) :
    hessian f i j - C (constantCoeff (hessian f i j)) =
      killCompl (Function.Embedding.sectR (0 : Fin 3) X) (hessian U (1,i) (2,j)) := by
  classical
  let T (S : Finset (Fin 3)) := pullUnit (cubeWeights (X := X) (R := K) S) f
  have hT (S : Finset (Fin 3)) : (T S : MvPowerSeries (Fin 3 × X) K) =
      WildThetaDisc.cubeValue (f : MvPowerSeries X K) S := by
    change pull _ _ = _
    simp [pull, substAlgHom_apply, cubeWeights, WildThetaDisc.cubeValue]
  have hu : WildThetaDisc.CubeEquation T U := by
    apply Units.ext
    simpa only [WildThetaDisc.CubeEquation, Units.val_mul, hT] using hc
  let L (g : (MvPowerSeries (Fin 3 × X) K)ˣ) :=
    killCompl (Function.Embedding.sectR (0 : Fin 3) X) (hessian g (1,i) (2,j))
  have hmul (g h) : L (g * h) = L g + L h := by simp [L, hessian_mul]
  have hface (S : Finset (Fin 3)) : L (T S) =
      (cubeWeights (R := K) S 1 i * cubeWeights S 2 j) • rescale (cubeWeights S 0) (hessian f i j) := by
    simp only [L, T, hessian_pull, map_smul, restrict_pull]
  unfold WildThetaDisc.CubeEquation at hu
  have h := congrArg L hu
  simp only [hmul, hface] at h
  simp [cubeWeights] at h
  rw [show cubeWeights (X := X) (R := K) univ 0 = 1 by ext; simp [cubeWeights],
    show cubeWeights (X := X) (R := K) {1,2} 0 = 0 by ext; simp [cubeWeights],
    rescale_one, RingHom.id_apply, rescale_zero_apply] at h
  exact sub_eq_of_eq_add (h.trans (add_comm _ _))

/-- The Poincaré quotient on two independently scaled sets of marked increments.
The constant frame value cancels from the comparison of two such quotients. -/
def poincare (f : (MvPowerSeries X R)ˣ) (a b : X → R) :
    (MvPowerSeries (Fin 2 × X) R)ˣ :=
  pullUnit ![a,b] f / (pullUnit ![a,0] f * pullUnit ![0,b] f)

/-- The mixed Hessian of the two Rosati pullbacks as a series on the whole product. -/
theorem hessian_adjoint (f : (MvPowerSeries X R)ˣ) (a b : X → R) (i j : X) :
    hessian (poincare f a 1 / poincare f 1 b) (0,i) (1,j) =
      a i • pull ![a,1] (hessian f i j) - b j • pull ![1,b] (hessian f i j) := by
  simp [poincare, hessian_div, hessian_mul, hessian_pull]

private theorem origin_hessian_poincare (f : (MvPowerSeries X R)ˣ) (a b : X → R) (i j : X) :
    constantCoeff (hessian (poincare f a b) (0,i) (1,j)) =
      (a i * b j) * constantCoeff (hessian f i j) := by
  simp [poincare, hessian_div, hessian_mul, hessian_pull, origin_pull, smul_eq_mul]

/-- The mixed logarithmic derivative of the Rosati comparison gives exactly the
difference of the two eigencharacters times the original Hessian entry. -/
theorem origin_hessian_adjoint (f : (MvPowerSeries X R)ˣ) (a b : X → R) (i j : X) :
    constantCoeff (hessian (poincare f a 1 / poincare f 1 b) (0,i) (1,j)) =
      constantCoeff (hessian f i j) * (a i - b j) := by
  simp [hessian_div, origin_hessian_poincare]
  ring

/-- The unit in marked coordinates after diagonal dilation. -/
def dilate (a : X → R) (f : (MvPowerSeries X R)ˣ) : (MvPowerSeries X R)ˣ :=
  Units.map (rescale a).toMonoidHom f

theorem pderiv_rescale (a : X → R) (F : MvPowerSeries X R) (i : X) :
    pderiv i (rescale a F) = a i • rescale a (pderiv i F) := by
  classical
  have hform (y : X) : pderiv i (a y • (MvPowerSeries.X y : MvPowerSeries X R)) =
      if y = i then a i • 1 else 0 := by
    by_cases h : y = i <;> simp [h]
  simp [rescale_eq_subst, pderiv_subst (HasSubst.smul_X _), hform, -Derivation.map_smul]

theorem gradient_dilate (a : X → R) (f : (MvPowerSeries X R)ˣ) (i : X) :
    gradient (dilate a f) i = a i • rescale a (gradient f i) := by
  change rescale a (↑f⁻¹) * pderiv i (rescale a (f : MvPowerSeries X R)) = _
  rw [pderiv_rescale, gradient, map_mul, mul_smul_comm]

theorem hessian_dilate (a : X → R) (f : (MvPowerSeries X R)ˣ) (i j : X) :
    hessian (dilate a f) i j = (a i * a j) • rescale a (hessian f i j) := by
  rw [hessian, gradient_dilate, Derivation.map_smul, pderiv_rescale, smul_smul]
  rfl

omit [Fintype X] in
private theorem gradient_pow (f : (MvPowerSeries X R)ˣ) (n : ℕ) (i : X) :
    gradient (f ^ n) i = n • gradient f i := by
  induction n with
  | zero => simp [gradient]
  | succ n ih => rw [pow_succ, gradient_mul, ih, succ_nsmul]

omit [Fintype X] in
theorem origin_rescale (a : X → R) (F : MvPowerSeries X R) :
    constantCoeff (rescale a F) = constantCoeff F := by
  change coeff 0 (rescale a F) = coeff 0 F
  simp [coeff_rescale]

/-- The rigidified similitude quotient gives the linear derivative, including
at 2 when the selected eigenvalue is a unit and the similitude norm is even. -/
theorem origin_gradient_similitude (f : (MvPowerSeries X R)ˣ) (a : X → R) (N : ℕ) (i : X) :
    constantCoeff (gradient (dilate a f / f ^ N) i) =
      (a i - N) * constantCoeff (gradient f i) := by
  simp [gradient_div, gradient_dilate, gradient_pow, origin_rescale, nsmul_eq_mul, sub_mul]

variable {p : ℕ} [Fact p.Prime]

/-- Integral functions on a smooth formal chart as read in the marked Lie coordinates. -/
structure SmoothChart (p : ℕ) [Fact p.Prime] (X : Type) where
  ring : Subring (MvPowerSeries X ℂ_[p])
  const_mem : ∀ c : ℂ_[p], ‖c‖ ≤ 1 → C c ∈ ring
  eval_integral : ∀ F ∈ ring, ‖constantCoeff F‖ ≤ 1
  deriv_mem : ∀ F ∈ ring, ∀ i, pderiv i F ∈ ring

/-- Coordinate presentation of the smooth formal ring. Only derivatives of the
coordinate functions themselves have to be supplied by the invariant vector fields. -/
def SmoothChart.ofCoordinates {Y : Type} [Fintype Y] (T : Y → MvPowerSeries X ℂ_[p])
    (hT : ∀ y, constantCoeff (T y) = 0)
    (dT : ∀ y i, ∃ G : MvPowerSeries Y (valRingCp p),
      (seriesToCp G).subst T = pderiv i (T y)) : SmoothChart p X := by
  classical
  let hsub := hasSubst_of_constantCoeff_zero hT
  let φ := (substAlgHom hsub).toRingHom.comp (seriesToCp (p := p))
  have hap (G) : φ G = (seriesToCp G).subst T := by simp [φ]
  refine ⟨φ.range, ?_, ?_, ?_⟩
  · intro c hc
    refine ⟨C (⟨c,hc⟩ : valRingCp p), ?_⟩
    rw [hap, seriesToCp, map_C, subst_C, Subring.subtype_apply]
  · rintro _ ⟨G,rfl⟩
    have h := constantCoeff_subst_eq_zero hsub hT (f := seriesToCp G - C (constantCoeff (seriesToCp G)))
      (by simp)
    rw [subst_sub hsub, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at h
    rw [hap, h, seriesToCp, constantCoeff_map]
    exact (constantCoeff G).property
  · rintro _ ⟨G,rfl⟩ i
    rw [hap, pderiv_subst hsub]
    apply φ.range.sum_mem
    intro y _
    obtain ⟨H, hH⟩ := dT y i
    apply φ.range.mul_mem _ ⟨H, (hap _).trans hH⟩
    refine ⟨pderiv y G, ?_⟩
    rw [hap, seriesToCp, map_pderiv]

/-- Both local representatives of a comparison isomorphism are smooth and integral. -/
def SmoothChart.unitMem (A : SmoothChart p X) (U : (MvPowerSeries X ℂ_[p])ˣ) : Prop :=
  (U : MvPowerSeries X ℂ_[p]) ∈ A.ring ∧ (↑U⁻¹ : MvPowerSeries X ℂ_[p]) ∈ A.ring

omit [Fintype X] in
theorem SmoothChart.gradient_mem (A : SmoothChart p X) {U : (MvPowerSeries X ℂ_[p])ˣ}
    (hU : A.unitMem U) (i : X) : gradient U i ∈ A.ring :=
  A.ring.mul_mem hU.2 (A.deriv_mem _ hU.1 i)

omit [Fintype X] in
theorem SmoothChart.hessian_mem (A : SmoothChart p X) {U : (MvPowerSeries X ℂ_[p])ˣ}
    (hU : A.unitMem U) (i j : X) : hessian U i j ∈ A.ring :=
  A.deriv_mem _ (A.gradient_mem hU i) j

/-- On the unscaled chart one integral cubical comparison supplies every centered
Hessian. Restriction is along the identity in the second and third factors. -/
theorem SmoothChart.centeredHessian_mem (A : SmoothChart p X) (B : SmoothChart p (Fin 3 × X))
    (hface : ∀ G ∈ B.ring, killCompl (Function.Embedding.sectR (0 : Fin 3) X) G ∈ A.ring)
    (f : (MvPowerSeries X ℂ_[p])ˣ) (U : (MvPowerSeries (Fin 3 × X) ℂ_[p])ˣ)
    (hc : WildThetaDisc.CubeEquation (WildThetaDisc.cubeValue (f : MvPowerSeries X ℂ_[p])) (U : _))
    (hU : B.unitMem U) (i j : X) :
    hessian f i j - C (constantCoeff (hessian f i j)) ∈ A.ring := by
  rw [centeredHessian_eq_cube _ _ _ hc]
  exact hface _ (B.hessian_mem hU _ _)

theorem SmoothChart.norm_adjoint_mul_hessian_le_one (B : SmoothChart p (Fin 2 × X))
    (f : (MvPowerSeries X ℂ_[p])ˣ) (a b : X → ℂ_[p])
    (hU : B.unitMem (poincare f a 1 / poincare f 1 b)) (i j : X) :
    ‖constantCoeff (hessian f i j) * (a i - b j)‖ ≤ 1 := by
  rw [← origin_hessian_adjoint]
  exact B.eval_integral _ (B.hessian_mem hU _ _)

theorem SmoothChart.norm_gradient_le_one_of_similitude (A : SmoothChart p X)
    (f : (MvPowerSeries X ℂ_[p])ˣ) (a : X → ℂ_[p]) (N : ℕ) (i : X)
    (hU : A.unitMem (dilate a f / f ^ N)) (hsep : 1 ≤ ‖a i - N‖) :
    ‖constantCoeff (gradient f i)‖ ≤ 1 := by
  have h := A.eval_integral _ (A.gradient_mem hU i)
  rw [origin_gradient_similitude, norm_mul] at h
  exact (le_mul_of_one_le_left (norm_nonneg _) hsep).trans h

open NumberField

/-- One norm-one rotation works on all axes and in every residue characteristic.
For a primitive cube root η, take r = -η. Then r - 1 = η² is itself a unit. -/
theorem exists_norm_one_rotation {E : Type} [Field E] [NumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] :
    ∃ r : 𝓞 E, r * star r = 1 ∧ IsUnit (r - 1) := by
  obtain ⟨η, hη⟩ := HasPrimitiveRoot5040.exists_isPrimitiveRoot_of_dvd (E := E)
    (n := 3) (by decide)
  have hsum : 1 + η + η ^ 2 = 0 := by
    simpa [sum_range_succ] using hη.geom_sum_eq_zero (by decide)
  refine ⟨-η, ?_, ?_⟩
  · simpa [mul_comm] using star_mul_self_of_isPrimitiveRoot (by decide) hη
  · rw [show -η - 1 = η ^ 2 by linear_combination -hsum]
    exact (hη.isUnit (by decide)).pow _

/-- The comparison for a norm-one rotation with integral inverse to r−1 supplies
the gradient of the very same frame at all marks, including opposite signed blocks. -/
theorem SmoothChart.norm_gradient_le_one_of_rotation {E : Type} [Field E] [NumberField E]
    (A : SmoothChart p X) (f : (MvPowerSeries X ℂ_[p])ˣ)
    (χ : X → E →+* ℂ_[p]) (r : 𝓞 E) (hr : IsUnit (r - 1))
    (hU : A.unitMem (dilate (fun i ↦ χ i (r : E)) f / f)) (i : X) :
    ‖constantCoeff (gradient f i)‖ ≤ 1 := by
  apply A.norm_gradient_le_one_of_similitude f (fun j ↦ χ j (r : E)) 1 i (by simpa using hU)
  obtain ⟨u, hu⟩ := hr
  have hprod := congrArg ((χ i).comp (algebraMap (𝓞 E) E))
    (show (u : 𝓞 E) * ↑u⁻¹ = 1 from u.mul_inv)
  rw [map_mul, map_one, hu] at hprod
  have hinv := norm_ringOfIntegers_le (χ i) (↑u⁻¹ : 𝓞 E)
  have hnorm := congrArg norm hprod
  rw [norm_mul, norm_one] at hnorm
  change ‖χ i ((r : E) - 1)‖ * ‖χ i ((↑u⁻¹ : 𝓞 E) : E)‖ = 1 at hnorm
  rw [map_sub, map_one] at hnorm
  simpa only [Nat.cast_one] using
    hnorm.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) hinv)

end New.MarkedFrame
