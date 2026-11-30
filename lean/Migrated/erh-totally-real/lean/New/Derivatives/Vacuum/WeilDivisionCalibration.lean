import New.Derivatives.Sharpness.TameResidueDisplacements
import New.Derivatives.Vacuum.MarkedCMTorsion

/-! # Calibration of the signed Weil labels against the chosen division generator -/

noncomputable section
open NumberField New New.Variety ERH.CMReciprocity
open scoped Classical
namespace New.LevelPrimeJetImage

variable {E : Type} [Field E] [CMType E] (𝔪 : Modulus E)

/-- The ratio of a global generator of the modulus to its chosen finite idele
is an integral adelic unit, with its actual value at every finite place. -/
theorem exists_integralUnit_modulusGenerator (b : 𝓞 E) (h : 𝔪.ideal = Ideal.span {b}) :
    ∃ u : (Ô E)ˣ, 𝔪.generator.val * ((u : Ô E) : 𝔸f E) = algebraMap E (𝔸f E) (b : E) := by
  let t : Ô E := ⟨𝔪.generator.val, 𝔪.generator_mem⟩
  let a := algebraMap (𝓞 E) (Ô E) b
  have ha : 𝔪.reduction a = 0 := by
    rw [Modulus.reduction_algebraMap, Ideal.Quotient.eq_zero_iff_mem, h]
    exact Ideal.subset_span (Set.mem_singleton _)
  let y : Ô E := ⟨𝔪.generator⁻¹.val * a, (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem _).1 ha⟩
  have val : t*y = a := Subtype.ext (Units.mul_inv_cancel_left _ _)
  have ht : 𝔪.reduction t = 0 := (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem _).2 (by simp [t])
  have mem := 𝔪.reduction_eq_zero_iff.mp ht
  rw [h, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at mem
  obtain ⟨v, hv⟩ := mem
  have inv : (y : 𝔸f E) * (v : 𝔸f E) = 1 := by
    apply 𝔪.generator.isUnit.mul_left_cancel
    change ((t : 𝔸f E) * ((y : 𝔸f E) * (v : 𝔸f E))) = (t : 𝔸f E) * 1
    rw [← mul_assoc, mul_one]
    exact (congrArg (fun d : Ô E ↦ ((d : 𝔸f E) * (v : 𝔸f E))) val).trans (congrArg Subtype.val hv).symm
  let u : (Ô E)ˣ := Units.mkOfMulEqOne y v (Subtype.ext inv)
  exact ⟨u, congrArg Subtype.val val⟩

/-- Dropping the support idempotent changes the displacement by an integral
period since the modulus idele equals one away from its support. -/
theorem tameResidueClass_full_lift {N : Type} (u : N → Ô E) :
    tameResidueClass 𝔪 (fun i ↦ 𝔪.reduction (u i)) =
      torsionClass (fun i ↦ star (𝔪.generator⁻¹.val * (u i : 𝔸f E))) := by
  rw [tameResidueClass_of_lift 𝔪 _ u (fun _ ↦ rfl)]
  apply torsionClass_eq_iff.mpr
  intro i
  let c := idem (E := E) 𝔪.placesᶜ
  have eqn : c * 𝔪.generator.val = c := by
    ext w
    by_cases hw : w ∈ 𝔪.places <;> simp [c, hw, 𝔪.generator_apply_of_notMem]
  have cancel : c * 𝔪.generator⁻¹.val = c := by
    calc
      _ = (c * 𝔪.generator.val) * 𝔪.generator⁻¹.val := congrArg (· * 𝔪.generator⁻¹.val) eqn.symm
      _ = c := Units.mul_inv_cancel_right _ _
  have diff : idem 𝔪.places * (𝔪.generator⁻¹.val * (u i : 𝔸f E)) - 𝔪.generator⁻¹.val * (u i : 𝔸f E) =
      -(c * (u i : 𝔸f E)) := by
    calc
      _ = -((c * 𝔪.generator⁻¹.val) * (u i : 𝔸f E)) := by dsimp [c]; rw [idem_compl]; ring
      _ = _ := by rw [cancel]
  rw [← star_sub, diff]
  exact star_mem_Ô (neg_mem (mul_mem (idem_mem_Ô _) (u i).property))

/-- The unit connecting the two labelings is determined by the actual modulus
idele. For this input label the Weil shift gives exactly the chosen global
division point, including its sign. -/
theorem exists_signed_divisionCalibration (b : 𝓞 E) (h : 𝔪.ideal = Ideal.span {b}) :
    ∃ u : (Ô E)ˣ, 𝔪.generator.val * ((u : Ô E) : 𝔸f E) = algebraMap E (𝔸f E) (b : E) ∧
      ∀ a : 𝓞 E,
        -tameResidueClass 𝔪 (fun _ : Unit ↦ 𝔪.reduction (-(↑(u⁻¹) : Ô E) * algebraMap (𝓞 E) (Ô E) a)) =
          star a • divisionGenerator (star b) := by
  obtain ⟨u, fact⟩ := exists_integralUnit_modulusGenerator 𝔪 b h
  have hb : b ≠ 0 := fun hz ↦ 𝔪.ne_bot (by rw [h, hz, Ideal.span_singleton_zero])
  have nz : (b : E) ≠ 0 := by exact_mod_cast hb
  let B : (𝔸f E)ˣ := Units.map (algebraMap E (𝔸f E)).toMonoidHom (Units.mk0 (b : E) nz)
  let U := Units.map (Ô E).subtype.toMonoidHom u
  have units : 𝔪.generator * U = B := Units.ext fact
  have inverse := congrArg (fun z : (𝔸f E)ˣ ↦ (↑z⁻¹ : 𝔸f E)) units
  have ratio : 𝔪.generator⁻¹.val * (((u⁻¹ : (Ô E)ˣ) : Ô E) : 𝔸f E) = algebraMap E (𝔸f E) (b : E)⁻¹ := by
    rw [mul_comm]
    exact inverse
  refine ⟨u, fact, fun a ↦ ?_⟩
  rw [tameResidueClass_full_lift 𝔪 (fun _ : Unit ↦ -(↑(u⁻¹) : Ô E) * algebraMap (𝓞 E) (Ô E) a)]
  have gen : divisionGenerator (star b) = torsionClass (fun _ : Unit ↦ algebraMap E (𝔸f E) (star (b : E))⁻¹) := by
    simp [divisionGenerator, frameTorsionClass, frameCoords, LinearMap.compLeft]
    rfl
  rw [gen, ← map_smul, ← map_neg]
  apply congrArg torsionClass
  funext i
  change -star (𝔪.generator⁻¹.val * (-(((u⁻¹ : (Ô E)ˣ) : Ô E) : 𝔸f E) * algebraMap E (𝔸f E) (a : E))) =
    algebraMap E (𝔸f E) (star (a : E)) * algebraMap E (𝔸f E) (star (b : E))⁻¹
  rw [neg_mul, mul_neg, star_neg, neg_neg, ← mul_assoc, ratio, star_mul', star_algebraMap_finAdele,
    star_algebraMap_finAdele, star_inv₀, mul_comm]

/-- A raw Weil label in the first CRT factor determines a global division
point. The first component of the negative modulus unit changes the marking,
and conjugation acts on the CM multiplier in that component. -/
theorem signedDivisionCalibration_firstFactor {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z]
    (e : 𝔪.ResidueRing ≃+* (X × Y) × Z) {b : 𝓞 E} (u : (Ô E)ˣ)
    (calibration : ∀ d : 𝓞 E,
      -tameResidueClass 𝔪 (fun _ : Unit ↦ 𝔪.reduction (-(↑(u⁻¹) : Ô E) * algebraMap (𝓞 E) (Ô E) d)) =
        star d • divisionGenerator (star b)) :
    ∃ κ : Xˣ, (κ : X) = -(e (𝔪.reduction (u : Ô E))).1.1 ∧
      ∀ (a : 𝓞 E) (x : X), ∃ d : 𝓞 E,
        e (Ideal.Quotient.mk 𝔪.ideal d) =
          (((κ : X) * (e (Ideal.Quotient.mk 𝔪.ideal (star a))).1.1 * x, 0), 0) ∧
        star d • divisionGenerator (star b) =
          a • (-tameResidueClass 𝔪 (fun _ : Unit ↦ e.symm ((x,0),0))) := by
  let proj := (RingHom.fst X Y).comp ((RingHom.fst (X × Y) Z).comp (e.toRingHom.comp 𝔪.reduction))
  let κ := Units.map proj.toMonoidHom (-u)
  refine ⟨κ, by change proj (- (u : Ô E)) = _; rw [map_neg]; rfl, ?_⟩
  intro a x
  let r := e.symm ((x,0),0)
  let m := Ideal.Quotient.mk 𝔪.ideal
  obtain ⟨d,hd⟩ := Ideal.Quotient.mk_surjective (-(𝔪.reduction (u : Ô E)) * (m (star a) * r))
  refine ⟨d, ?_, ?_⟩
  · rw [hd, map_mul, map_neg, map_mul, show e r = ((x,0),0) from e.apply_symm_apply _]
    change ((- (e (𝔪.reduction (u : Ô E))).1.1 * ((e (m (star a))).1.1 * x), _), _) = _
    change _ = (((proj (-(u : Ô E))) * (e (m (star a))).1.1 * x, 0), 0)
    simp [proj, mul_assoc]
  · rw [← calibration d, map_mul, map_neg, Modulus.reduction_algebraMap, hd, ← mul_assoc,
      neg_mul_neg, ← map_mul, Units.inv_mul, map_one, one_mul]
    change -tameResidueClass 𝔪 (fun _ : Unit ↦ m (star a) * r) = _
    rw [tameResidueClass_mul 𝔪 (star a) (fun _ : Unit ↦ r), star_star, smul_neg]

end New.LevelPrimeJetImage
