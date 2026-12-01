import Lib.CM.ReflexIdeals
import New.Derivatives.Vacuum.MarkedScaledConjugation

/-! # The CM field multiplier read on the marked division points of a comparison

Integrates `erh-23`'s marked division-period action (`E-23784`) and `erh-22`'s two-reading
character transport (`PolarizedReading.characters_of_divisionReframe`, consuming `q202`
`SignedCharts.MatchesDivisionCentres.map_characters`) with zero edits to non-owned files.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField New New.Variety New.Space New.Arakelov
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical nonZeroDivisors

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.Periods

section IntegralDivisorHelpers

open FractionalIdeal Ideal IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F

/-- An idele is integral precisely when its divisor is an integral ideal. -/
private theorem integral_idele_iff (u : (𝔸f F)ˣ) :
    u.val ∈ Ô F ↔ (CMType.ideleDivisor F u).val ≤ 1 := by
  let A := (CMType.ideleDivisor F u).val
  have ha : A ≠ 0 := (CMType.ideleDivisor F u).ne_zero
  have hc (v : FinPlace F) := (exists_idele_divisor_hom (K := F)).choose_spec.1 u v
  rw [mem_Ô]
  constructor
  · intro h
    have h0 (v : FinPlace F) : 0 ≤ count F v A := (hc v).mp (h v)
    have he : A = (↑(∏ᶠ v : FinPlace F, v.asIdeal ^ (count F v A).toNat) : FI) := by
      calc
        A = ∏ᶠ v : FinPlace F, (v.asIdeal : FI) ^ ((count F v A).toNat : ℤ) := by
          simp only [Int.toNat_of_nonneg (h0 _), finprod_heightOneSpectrum_factorization' F ha]
        _ = _ := by simp [↓zpow_natCast, ← coeIdeal_pow, ← coeIdeal_finprod]
    change A ≤ 1
    rw [he]
    exact coeIdeal_le_one
  · intro h v
    apply (hc v).mpr
    change 0 ≤ count F v A
    simpa only [count_one] using count_mono F v ha h

/-- The rational points of an adelic fractional ideal are its divisor as a fractional ideal. -/
private theorem inverse_idele_mem (t : (𝔸f F)ˣ) (A : FIˣ) (ht : CMType.ideleDivisor F t = A) (a : F) :
    algebraMap F (𝔸f F) a * t⁻¹.val ∈ Ô F ↔ a ∈ A.val := by
  by_cases ha : a = 0
  · simp [ha, show (0 : F) ∈ A.val from Submodule.zero_mem _]
  let x := Units.mk0 a ha
  change (principalIdele x * t⁻¹).val ∈ Ô F ↔ _
  have hspan_iff : spanSingleton (𝓞 F)⁰ a ≤ A.val ↔ a ∈ A.val := by
    constructor
    · intro h
      exact h (mem_spanSingleton_self (𝓞 F)⁰ a)
    · intro h y hy
      obtain ⟨r, rfl⟩ := (mem_spanSingleton (𝓞 F)⁰).mp hy
      exact A.val.coeToSubmodule.smul_mem r h
  rw [integral_idele_iff, map_mul, map_inv, ht, CMType.ideleDivisor_principal, Units.val_mul,
    Units.val_inv_eq_inv_val, coe_toPrincipalIdeal, ← hspan_iff]
  change spanSingleton (𝓞 F)⁰ a * A.val⁻¹ ≤ 1 ↔ spanSingleton (𝓞 F)⁰ a ≤ A.val
  constructor
  · intro h
    simpa only [mul_assoc, inv_mul_cancel₀ A.ne_zero, mul_one, one_mul] using mul_le_mul_left h A.val
  · intro h
    simpa only [mul_inv_cancel₀ A.ne_zero] using mul_le_mul_left h A.val⁻¹

/-- A CM period multiplier carries one entire rational period ideal into another
exactly when its relative idele is integral. -/
private theorem periodIdeal_inclusion_iff (t v : (𝔸f F)ˣ) (r : Fˣ) :
    (∀ x : F, t.inv * algebraMap F (𝔸f F) x ∈ Ô F →
      v.inv * algebraMap F (𝔸f F) (r.val * x) ∈ Ô F) ↔
    (CMType.ideleDivisor F (principalIdele r * t / v)).val ≤ 1 := by
  have chart (a : (𝔸f F)ˣ) (x : F) : a.inv * algebraMap F (𝔸f F) x ∈ Ô F ↔
      x ∈ (CMType.ideleDivisor F a).val := by
    simpa only [Units.inv_eq_val_inv, mul_comm] using
      inverse_idele_mem a (CMType.ideleDivisor F a) rfl x
  simp_rw [chart]
  have hmul_le_iff :
      (∀ x ∈ (CMType.ideleDivisor F t).val, r.val * x ∈ (CMType.ideleDivisor F v).val) ↔
        spanSingleton (𝓞 F)⁰ r.val * (CMType.ideleDivisor F t).val ≤ (CMType.ideleDivisor F v).val := by
    constructor
    · intro h
      rw [FractionalIdeal.mul_le]
      intro a ha b hb
      obtain ⟨c, rfl⟩ := (mem_spanSingleton (𝓞 F)⁰).mp ha
      rw [Algebra.smul_def, mul_assoc]
      exact (CMType.ideleDivisor F v).val.coeToSubmodule.smul_mem c (h b hb)
    · intro h x hx
      exact h (FractionalIdeal.mul_mem_mul (mem_spanSingleton_self (𝓞 F)⁰ r.val) hx)
  rw [hmul_le_iff, map_div, map_mul, CMType.ideleDivisor_principal]
  simp only [Units.val_div_eq_div_val, Units.val_mul, coe_toPrincipalIdeal]
  rw [div_eq_mul_inv]
  constructor
  · intro h
    exact (mul_le_mul_left h _).trans_eq (mul_inv_cancel₀ (CMType.ideleDivisor F v).ne_zero)
  · intro h
    simpa only [mul_assoc, inv_mul_cancel₀ (CMType.ideleDivisor F v).ne_zero, mul_one, one_mul] using
      mul_le_mul_left h (CMType.ideleDivisor F v).val

end IntegralDivisorHelpers

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
  {TM : ThetaModel P s} {S : MarkedPrincipalCMStage P s TM.K}
  {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left,U)}
  {η ξ : TM.K →+* ℂ} {l₁ l₂ : ℂ ≃+* ℂ} {m₁ m₂ : Matrix (P.Φ s) (P.Φ s) ℂ}

private def comparisonFibreEquiv :
    letI := S.action
    ComplexPoint ((Over.pullback (complexBase η)).obj S.principal.group) ≃ₗ[𝓞 (P.E s)]
      (Over.mk (complexBase η) ⟶ S.principal.group) := by
  letI := S.action
  let h := isGroupBaseChange_counit (A := S.principal.group) (O := 𝓞 (P.E s)) (complexBase η)
  let i := complexBaseIso η
  exact h.pointEquiv.trans
    { toFun := (i.hom ≫ ·), invFun := (i.inv ≫ ·)
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      map_add' := fun _ _ ↦ comp_add .., map_smul' := fun _ _ ↦ ModuleObj.comp_smul .. }

/-- The order-linear division marking on this complex fibre. -/
def comparisonDivisionPoint (T : S.Periods (TM := TM) w η l₁ m₁) :
    letI := S.action
    AdelicTorsion (P.E s) Unit →ₗ[𝓞 (P.E s)] ComplexPoint ((Over.pullback (complexBase η)).obj S.principal.group) :=
  letI := S.action
  (comparisonFibreEquiv (S := S) (η := η)).symm.toLinearMap.comp T.idealTorsion

/-- Injectivity of the order-linear division marking on the complex fibre. -/
theorem comparisonDivisionPoint_injective (T : S.Periods (TM := TM) w η l₁ m₁) :
    Function.Injective T.comparisonDivisionPoint :=
  (comparisonFibreEquiv (S := S) (η := η)).symm.injective.comp T.idealTorsion_injective

private theorem division_injective (T : S.Periods (TM := TM) w η l₁ m₁) :
    Function.Injective T.comparisonDivisionPoint :=
  T.comparisonDivisionPoint_injective

/-- A division-marked complex point vanishes iff its finite-adèle label lies in `stdLattice`. -/
theorem comparisonDivisionPoint_eq_zero_iff (T : S.Periods (TM := TM) w η l₁ m₁)
    (x : Unit → 𝔸f (P.E s)) :
    T.comparisonDivisionPoint (torsionClass x) = 0 ↔ x ∈ stdLattice (P.E s) Unit := by
  let := S.action
  rw [← T.comparisonDivisionPoint.map_zero, T.comparisonDivisionPoint_injective.eq_iff,
    torsionClass_eq_zero]
  rfl

private theorem comparisonDivisionPoint_period (T : S.Periods (TM := TM) w η l₁ m₁) (y : Unit → P.E s) :
    T.comparisonDivisionPoint (frameTorsionClass T.idealFrame y) =
      T.uniformisation.expMap (fun j ↦ l₁ (Φ j (y ())) * T.vector j) := by
  let := S.action
  exact (comparisonFibreEquiv (S := S) (η := η)).symm_apply_eq.mpr (T.idealTorsion_apply y)

/-- A single CM field unit reads the differential on all rational period vectors
and acts by multiplication on every division label in the two specified frames. -/
theorem existsUnique_comparisonPeriodUnit (T : S.Periods (TM := TM) w η l₁ m₁)
    (V : S.Periods (TM := TM) w ξ l₂ m₂) (π : Equiv.Perm (P.Φ s)) (d : P.Φ s → ℂ)
    (hd : ∀ i, d i ≠ 0) (aligned : ∀ j b, l₁ (Φ (π j) b) = l₂ (Φ j b))
    (f : (Over.pullback (complexBase η)).obj S.principal.group ⟶
         (Over.pullback (complexBase ξ)).obj S.principal.group) [IsAdditive f]
    (exp : ∀ z : P.Φ s → ℂ, V.uniformisation.expMap (fun j ↦ z (π j) * d (π j)) =
      T.uniformisation.expMap z ≫ f) :
    ∃! r : (P.E s)ˣ, let K := principalIdele r * T.idele / V.idele
      (∀ j, T.vector (π j) * d (π j) = l₂ (Φ j r.val) * V.vector j) ∧ K.val ∈ Ô (P.E s) ∧
      ∀ x : Unit → 𝔸f (P.E s), T.comparisonDivisionPoint (torsionClass x) ≫ f =
        V.comparisonDivisionPoint (torsionClass (K.val • x)) := by
  obtain ⟨n, hn, clears⟩ := exists_forall_mul_mem_Ô (fun _ : Unit ↦ T.idele.inv)
  let z (i : P.Φ s) := l₁ (Φ i (n : P.E s)) * T.vector i
  have hz : z ∈ T.uniformisation.lattice := (T.periods _).mpr
    ⟨n, by simpa [mul_comm] using clears (), rfl⟩
  have target := (V.uniformisation.eq_zero_iff _).mpr
    ((exp z).trans (by rw [(T.uniformisation.eq_zero_iff _).mp hz, AddMonObj.zero_comp]))
  obtain ⟨a, _, image⟩ := (V.periods _).mp target
  let b : P.E s := a / n
  have coeff (j : P.Φ s) : T.vector (π j) * d (π j) = l₂ (Φ j b) * V.vector j := by
    have hj := congrFun image j
    change (l₁ (Φ (π j) (n : P.E s)) * T.vector (π j)) * d (π j) = l₂ (Φ j a) * V.vector j at hj
    simp only [map_natCast] at hj
    simp only [b, map_div₀, map_natCast]
    field_simp [Nat.cast_ne_zero.mpr hn]
    linear_combination hj
  have nz : b ≠ 0 := by
    intro h
    let j := Classical.arbitrary (P.Φ s)
    exact (mul_ne_zero (T.vector_ne (π j)) (hd _)) (by simpa [h] using coeff j)
  let r : (P.E s)ˣ := Units.mk0 b nz
  let K := principalIdele r * T.idele / V.idele
  have integral : K.val ∈ Ô (P.E s) := (integral_idele_iff K).mpr
    ((periodIdeal_inclusion_iff T.idele V.idele r).mp (by
      intro x hx
      let q (i : P.Φ s) := l₁ (Φ i x) * T.vector i
      have hq : q ∈ T.uniformisation.lattice := (T.periods _).mpr ⟨x, hx, rfl⟩
      obtain ⟨v, hv, eqn⟩ := (V.periods _).mp ((V.uniformisation.eq_zero_iff _).mpr
        ((exp q).trans (by rw [(T.uniformisation.eq_zero_iff _).mp hq, AddMonObj.zero_comp])))
      let j := Classical.arbitrary (P.Φ s)
      have ec := congrFun eqn j
      change (l₁ (Φ (π j) x) * T.vector (π j)) * d (π j) = l₂ (Φ j v) * V.vector j at ec
      rw [mul_assoc, coeff, aligned, ← mul_assoc, ← map_mul, ← map_mul] at ec
      have same := (Φ j).injective (l₂.injective (mul_right_cancel₀ (V.vector_ne j) ec))
      simpa only [show r.val * x = v from (mul_comm _ _).trans same] using hv))
  refine ⟨r, ⟨coeff, integral, fun x ↦ ?_⟩, fun t ht ↦ ?_⟩
  · obtain ⟨y, hy⟩ := frameTorsionClass_surjective (g := T.idealFrame) (torsionClass x)
    let z : Unit → P.E s := r.val • y
    have mapLabel : frameTorsionClass V.idealFrame z = torsionClass (K.val • x) := by
      apply torsionClass_eq_iff.mpr
      intro i
      have diff := (torsionClass_eq_iff.mp hy) i
      change frameCoords T.idealFrame y i - x i ∈ _ at diff
      change frameCoords V.idealFrame z i - K.val * x i ∈ _
      rw [T.idealCoords] at diff
      rw [V.idealCoords]
      have prod := (Ô (P.E s)).mul_mem integral diff
      have eqn : K.val * (T.idele.inv * algebraMap (P.E s) (𝔸f (P.E s)) (y i)) =
          V.idele.inv * algebraMap (P.E s) (𝔸f (P.E s)) (z i) := by
        change ((algebraMap _ _ r.val * T.idele.val) * V.idele.inv) * _ = _ * algebraMap _ _ (r.val * y i)
        rw [map_mul]
        linear_combination (norm := ring) (algebraMap (P.E s) (𝔸f (P.E s)) r.val * V.idele.inv *
          algebraMap (P.E s) (𝔸f (P.E s)) (y i)) * T.idele.val_inv
      rw [mul_sub, eqn] at prod
      exact prod
    rw [← hy, ← mapLabel, comparisonDivisionPoint_period, comparisonDivisionPoint_period, ← exp]
    apply congrArg V.uniformisation.expMap
    funext j
    change (l₁ (Φ (π j) (y ())) * T.vector (π j)) * d (π j) =
      l₂ (Φ j (b * y ())) * V.vector j
    rw [mul_assoc, coeff, aligned, map_mul, map_mul]
    ring
  · let j := Classical.arbitrary (P.Φ s)
    exact Units.ext ((Φ j).injective (l₂.injective
      (mul_right_cancel₀ (V.vector_ne j) ((ht.1 j).symm.trans (coeff j)))))

/-- Test the two inverse ideles on the rank-one marking. Two such kernels
are equal precisely when the multiplier has the specified integral divisor. -/
theorem divisor_eq_kernelIdeal (T : S.Periods (TM := TM) w η l₁ m₁)
    (V : S.Periods (TM := TM) w ξ l₂ m₂) (I : Ideal (𝓞 (P.E s))) (hI : I ≠ ⊥)
    (K : (𝔸f (P.E s))ˣ)
    (f : (Over.pullback (complexBase η)).obj S.principal.group ⟶ (Over.pullback (complexBase ξ)).obj S.principal.group)
    (ker : letI := S.action
      ∀ x : ComplexPoint ((Over.pullback (complexBase η)).obj S.principal.group),
        x ≫ f = 0 ↔ x ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ I)
    (labels : ∀ x : Unit → 𝔸f (P.E s), T.comparisonDivisionPoint (torsionClass x) ≫ f =
      V.comparisonDivisionPoint (torsionClass (K.val • x))) :
    (CMType.ideleDivisor (P.E s) K).val = (I : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) := by
  let := S.action
  let E := P.E s
  let D := CMType.ideleDivisor E
  have test (u : (𝔸f E)ˣ) : K.val * u.inv ∈ Ô E ↔
      ∀ c : I, (c.val : E) ∈ (D u).val := by
    let x : Unit → 𝔸f E := fun _ ↦ u.inv
    have zero (y : Unit → 𝔸f E) : V.comparisonDivisionPoint (torsionClass y) = 0 ↔ y () ∈ Ô E := by
      rw [← V.comparisonDivisionPoint.map_zero, V.division_injective.eq_iff, torsionClass_eq_zero]
      exact ⟨fun h ↦ h (), fun h ⟨⟩ ↦ h⟩
    have act (c : 𝓞 E) : c • T.comparisonDivisionPoint (torsionClass x) = 0 ↔ (c : E) ∈ (D u).val := by
      rw [← map_smul, ← T.comparisonDivisionPoint.map_zero, T.division_injective.eq_iff, ← map_smul, torsionClass_eq_zero]
      exact (show (∀ i : Unit, (c • x) i ∈ Ô E) ↔ algebraMap E (𝔸f E) (c : E) * u.inv ∈ Ô E from
        ⟨fun h ↦ h (), fun h ⟨⟩ ↦ h⟩).trans (inverse_idele_mem u _ rfl c)
    change (K.val • x) () ∈ Ô E ↔ _
    rw [← zero, ← labels, ker, Submodule.mem_torsionBySet_iff]
    exact forall_congr' fun c ↦ act c.val
  have inj (c : I) : (c.val : E) ∈ (D K).val :=
    (test K).mp (K.val_inv ▸ (Ô E).one_mem) c
  apply le_antisymm
  · let A := Units.mk0 (I : FractionalIdeal (𝓞 E)⁰ E) (FractionalIdeal.coeIdeal_ne_zero.mpr hI)
    obtain ⟨u, hu⟩ := CMType.ideleDivisor_surjective E A
    have mult := (test u).mpr (fun c ↦ (show D u = A from hu) ▸
      (FractionalIdeal.mem_coeIdeal _).mpr ⟨c.val, c.property, rfl⟩)
    have le := (integral_idele_iff (K / u)).mp mult
    rw [map_div, Units.val_div_eq_div_val, div_eq_mul_inv] at le
    have h := mul_le_mul_left le (D u).val
    rw [mul_assoc, inv_mul_cancel₀ (D u).ne_zero, mul_one, one_mul] at h
    exact h.trans_eq (congrArg Units.val hu)
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp ha
    exact inj ⟨b, hb⟩

/-- Projection of a division label to the integral model. -/
theorem comparisonDivisionPoint_fst (T : S.Periods (TM := TM) w η l₁ m₁) (x : AdelicTorsion (P.E s) Unit) :
    (T.comparisonDivisionPoint x).left ≫ ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left =
      (T.idealTorsion x).left := by
  let : ModuleObj ℤ S.principal.group := New.instModuleObjInt
  let h := isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (complexBase η)
  let e := complexPointEquiv (M := S.principal.model S.parallelogram) h
  exact (complexPointEquiv_left h _).symm.trans
    (congrArg Over.Hom.left (e.apply_symm_apply (T.idealTorsion x)))

/-- A signed Weil presentation of the analytic periods labels precisely the same
points of the integral scheme. Its principal correction acts on a rational
representative in the exponential and cancels in the finite frame. -/
theorem WeilPresentation.fibreTorsion_eq_idealTorsion
    {T : S.Periods (TM := TM) w η l₁ m₁} (W : T.WeilPresentation) (h : W.HasSignedDivisor)
    (x : AdelicTorsion (P.E s) Unit) :
    letI := W.weil
    let C := (W.signed h).fibre
    markedTorsionPoint (M := S.principal.model S.parallelogram) C.uniformization C.lattice_eq x =
      T.idealTorsion x := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy l₁).toPlaceEmbedding
  let := W.weil
  let C := (W.signed h).fibre
  obtain ⟨y, hy⟩ := exists_markedLabel (E := E') x
  let z : Unit → P.E s := fun i ↦ W.correction.val * (show P.E s from y i)
  have coords : frameCoords T.idealFrame z = finiteImage (E := E') y := by
    funext i
    rw [T.idealCoords]
    change T.idele.inv * algebraMap (P.E s) (𝔸f (P.E s)) (W.correction.val * (show P.E s from y i)) =
      (show (𝔸f (P.E s))ˣ from W.weil.α).inv * algebraMap (P.E s) (𝔸f (P.E s)) (show P.E s from y i)
    rw [W.finiteFrame, map_mul]
    change _ = (T.idele.inv * algebraMap (P.E s) (𝔸f (P.E s)) W.correction.val) * _
    rw [mul_assoc]
  have frame : frameTorsionClass T.idealFrame z = x := (congrArg torsionClass coords).trans hy
  change markedTorsionPoint (M := S.principal.model S.parallelogram) C.uniformization C.lattice_eq x = _
  refine ((congrArg _ hy.symm).trans (markedTorsionPoint_apply (E := E') (M := S.principal.model S.parallelogram)
    C.uniformization C.lattice_eq y)).trans ?_
  refine Eq.trans ?_ ((T.idealTorsion_apply z).symm.trans (congrArg T.idealTorsion frame))
  change markedExpMap (M := S.principal.model S.parallelogram) T.uniformisation
    (T.fockCoordinates W.correction (realImage (E := E') y)) = _
  exact congrArg _ (funext (T.fockCoordinates_realImage W.correction y))

/-- Composing two comparison maps multiplies their division-point multipliers. -/
theorem comparisonDivisionPoint_comp
    {ζ : TM.K →+* ℂ} {l₃ : ℂ ≃+* ℂ} {m₃ : Matrix (P.Φ s) (P.Φ s) ℂ}
    (T : S.Periods (TM := TM) w η l₁ m₁)
    (V : S.Periods (TM := TM) w ξ l₂ m₂)
    (W : S.Periods (TM := TM) w ζ l₃ m₃)
    {f : (Over.pullback (complexBase η)).obj S.principal.group ⟶
         (Over.pullback (complexBase ξ)).obj S.principal.group}
    {g : (Over.pullback (complexBase ξ)).obj S.principal.group ⟶
         (Over.pullback (complexBase ζ)).obj S.principal.group}
    {K₁ K₂ : (𝔸f (P.E s))ˣ}
    (hf : ∀ x : Unit → 𝔸f (P.E s),
      T.comparisonDivisionPoint (torsionClass x) ≫ f =
        V.comparisonDivisionPoint (torsionClass (K₁.val • x)))
    (hg : ∀ x : Unit → 𝔸f (P.E s),
      V.comparisonDivisionPoint (torsionClass x) ≫ g =
        W.comparisonDivisionPoint (torsionClass (K₂.val • x)))
    (x : Unit → 𝔸f (P.E s)) :
    T.comparisonDivisionPoint (torsionClass x) ≫ (f ≫ g) =
      W.comparisonDivisionPoint (torsionClass ((K₂ * K₁).val • x)) := by
  rw [← Category.assoc, hf x, hg (K₁.val • x), ← mul_smul]
  rfl

/-- Composing two relative period idèles multiplies their CM field units. -/
theorem comparisonPeriodIdele_comp
    {ζ : TM.K →+* ℂ} {l₃ : ℂ ≃+* ℂ} {m₃ : Matrix (P.Φ s) (P.Φ s) ℂ}
    (T : S.Periods (TM := TM) w η l₁ m₁)
    (V : S.Periods (TM := TM) w ξ l₂ m₂)
    (W : S.Periods (TM := TM) w ζ l₃ m₃)
    (r₁ r₂ : (P.E s)ˣ) :
    (principalIdele r₂ * V.idele / W.idele) * (principalIdele r₁ * T.idele / V.idele) =
      principalIdele (r₂ * r₁) * T.idele / W.idele := by
  rw [map_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc
    principalIdele r₂ * V.idele * W.idele⁻¹ * (principalIdele r₁ * T.idele * V.idele⁻¹)
        = principalIdele r₂ * principalIdele r₁ * T.idele * W.idele⁻¹ * (V.idele * V.idele⁻¹) := by ac_rfl
    _ = principalIdele r₂ * principalIdele r₁ * T.idele * W.idele⁻¹ := by simp

/-- A finite adèle whose product with every finite adèle is integral must vanish. -/
theorem finAdele_eq_zero_of_mul_mem_Ô {E : Type} [Field E] [NumberField E]
    (a : 𝔸f E) (h : ∀ z : 𝔸f E, a * z ∈ Ô E) : a = 0 := by
  by_contra ha
  have hex : ∃ v : FinPlace E, a v ≠ 0 := by
    by_contra! hall
    exact ha (Subtype.ext (funext hall))
  obtain ⟨v, hv⟩ := hex
  obtain ⟨m, hm_mem, hm_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have hm_neE : (m : E) ≠ 0 := fun h0 ↦ hm_ne (RingOfIntegers.coe_injective h0)
  have hvm_lt : Valued.v (algebraMap E (v.adicCompletion E) (m : E)) < 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (m : E)).trans_lt
      ((v.valuation_lt_one_iff_mem (K := E) m).2 hm_mem)
  have hvm_ne : Valued.v (algebraMap E (v.adicCompletion E) (m : E)) ≠ 0 :=
    (Valuation.ne_zero_iff Valued.v).2 ((map_ne_zero _).2 hm_neE)
  have hva_ne : Valued.v (a v) ≠ 0 := (Valuation.ne_zero_iff Valued.v).2 hv
  obtain ⟨xm, hxm⟩ := WithZero.ne_zero_iff_exists.1 hvm_ne
  obtain ⟨xa, hxa⟩ := WithZero.ne_zero_iff_exists.1 hva_ne
  have hxm_lt : Multiplicative.toAdd xm < 0 := by
    have hlt : (xm : WithZero (Multiplicative ℤ)) < (1 : WithZero (Multiplicative ℤ)) :=
      hxm.symm ▸ hvm_lt
    exact (WithZero.coe_lt_coe.1 hlt)
  let N : ℕ := Int.toNat (max (-Multiplicative.toAdd xa) 0) + 1
  have hN : Valued.v (algebraMap E (v.adicCompletion E) (m : E)) ^ N < Valued.v (a v) := by
    rw [← hxm, ← hxa, ← WithZero.coe_pow]
    apply WithZero.coe_lt_coe.2
    change (N : ℤ) * Multiplicative.toAdd xm < Multiplicative.toAdd xa
    have h1 : Multiplicative.toAdd xm ≤ -1 := by omega
    have h2 : (N : ℤ) * Multiplicative.toAdd xm ≤ -(N : ℤ) := by nlinarith
    have h3 : -(N : ℤ) < Multiplicative.toAdd xa := by
      dsimp only [N]
      omega
    linarith
  have hmN_ne : (m : E) ^ N ≠ 0 := pow_ne_zero N hm_neE
  have hprod : (a * algebraMap E (𝔸f E) ((m : E) ^ N)⁻¹) * algebraMap E (𝔸f E) ((m : E) ^ N) = a := by
    rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hmN_ne, map_one, mul_one]
  have hle : Valued.v (a v) ≤ Valued.v (algebraMap E (v.adicCompletion E) (m : E)) ^ N := by
    have hv_eq : a v = (a * algebraMap E (𝔸f E) ((m : E) ^ N)⁻¹) v *
        (algebraMap E (v.adicCompletion E) (m : E)) ^ N := by
      have h1 := congrArg (fun x : 𝔸f E ↦ x v) hprod.symm
      rw [finAdele_mul_apply] at h1
      have h_alg : (algebraMap E (𝔸f E) ((m : E) ^ N)) v =
          (algebraMap E (v.adicCompletion E) (m : E)) ^ N := by
        rw [map_pow]
        rfl
      rw [h_alg] at h1
      exact h1
    rw [hv_eq, map_mul, map_pow]
    have hmem_v : Valued.v ((a * algebraMap E (𝔸f E) ((m : E) ^ N)⁻¹) v) ≤ 1 :=
      mem_Ô.1 (h (algebraMap E (𝔸f E) ((m : E) ^ N)⁻¹)) v
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hmem_v zero_le
  exact not_lt_of_ge hle hN

private theorem uniformisation_lift_unique {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A]
    {V W : Type} [FinComplexSpace V] [FinComplexSpace W]
    (u : Uniformisation A V) (F₁ F₂ : W →L[ℂ] V)
    (h : ∀ z : W, u.expMap (F₁ z) = u.expMap (F₂ z)) : F₁ = F₂ := by
  ext z
  have hmem (t : ℝ) : F₁ (t • z) - F₂ (t • z) ∈ u.lattice := by
    rw [u.eq_zero_iff, map_sub, h (t • z), sub_self]
  let φ : ℝ → u.lattice := fun t ↦ ⟨F₁ (t • z) - F₂ (t • z), hmem t⟩
  have hcont : Continuous φ := Continuous.subtype_mk
    (((F₁.continuous.sub F₂.continuous).comp (continuous_id.smul continuous_const))) _
  have hconst := isPreconnected_univ.constant (s := Set.univ) (f := φ)
    (by
      let := u.isFullRankLattice.toDiscreteTopology
      exact hcont.continuousOn)
    (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ))
  have hval : F₁ z - F₂ z = 0 := by
    have h0 := congrArg Subtype.val hconst
    simpa [φ] using h0
  exact sub_eq_zero.1 hval

/-- At the native embedding `TM.K.val`, any period datum whose lift acts trivially on `P.E s`
has finite idèle equal to a principal multiple of `P.α s` divided by its exact torsion-calibration
unit `u₀`. -/
theorem exists_principal_idele_eq_of_trivial_aut
    (T : S.Periods (TM := TM) w TM.K.val.toRingHom l₁ m₁)
    (hphi : ∀ (i : P.Φ s) (x : P.E s), l₁ (Φ i x) = Φ i x)
    (u₀ : (Ô (P.E s))ˣ)
    (hu₀ : ∀ x : Unit → 𝔸f (P.E s),
      (markedTorsionPoint (M := S.principal.model S.parallelogram)
        S.uniformisation S.lattice (torsionClass x)).left =
        (T.idealTorsion (torsionClass (u₀.val.val • x))).left) :
    ∃ lam₀ : (P.E s)ˣ,
      T.idele = principalIdele lam₀ * (u₀.map (Ô (P.E s)).subtype.toMonoidHom)⁻¹ * P.α s := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  let u := S.uniformisation
  let v := T.uniformisation
  obtain ⟨Q, hQ⟩ := v.universal u.expMap (u.holomorphicAt 0)
  have hbase_inj : Function.Injective (comparisonFibreEquiv (S := S) (η := TM.K.val.toRingHom)) :=
    (comparisonFibreEquiv (S := S) (η := TM.K.val.toRingHom)).injective
  let : ModuleObj ℤ S.principal.group := New.instModuleObjInt
  have hbase_eq (x : ComplexPoint ((Over.pullback (complexBase TM.K.val.toRingHom)).obj S.principal.group)) :
      comparisonFibreEquiv (S := S) (η := TM.K.val.toRingHom) x =
        complexPointEquiv (M := S.principal.model S.parallelogram)
          (isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (complexBase TM.K.val.toRingHom)) x := by
    rfl
  have hcm_u (a : 𝓞 (P.E s)) (z : P.Φ s × Unit → ℂ) :
      u.expMap (cmActionFock (P.E s) Unit a z) = a • u.expMap z := by
    apply hbase_inj
    rw [map_smul, hbase_eq, hbase_eq]
    exact S.cm_marked a z
  have hcm_v (a : 𝓞 (P.E s)) (z : P.Φ s → ℂ) :
      v.expMap (fun i ↦ Φ i (a : P.E s) * z i) = a • v.expMap z := by
    apply hbase_inj
    rw [map_smul, hbase_eq, hbase_eq]
    have h1 := T.cm a z
    simp_rw [hphi] at h1
    exact h1
  have hQ_cm (a : 𝓞 (P.E s)) (z : P.Φ s × Unit → ℂ) :
      Q (cmActionFock (P.E s) Unit a z) = fun i ↦ Φ i (a : P.E s) * Q z i := by
    let actSrc : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
      ContinuousLinearMap.pi fun p ↦ Φ p.1 (a : P.E s) • ContinuousLinearMap.proj p
    let actDst : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
      ContinuousLinearMap.pi fun i ↦ Φ i (a : P.E s) • ContinuousLinearMap.proj i
    have heq : Q.comp actSrc = actDst.comp Q :=
      uniformisation_lift_unique v (Q.comp actSrc) (actDst.comp Q) fun z ↦ by
        change v.expMap (Q (cmActionFock (P.E s) Unit a z)) = v.expMap (fun i ↦ Φ i (a : P.E s) * Q z i)
        rw [hQ, hcm_u, hcm_v, hQ]
    exact congrArg (fun f ↦ f z) heq
  let d (i : P.Φ s) : ℂ := Q (Pi.single (i, ()) 1) i
  have hQ_diag (z : P.Φ s × Unit → ℂ) (i : P.Φ s) : Q z i = d i * z (i, ()) := by
    have hbasis (j : P.Φ s) (hj : j ≠ i) : Q (Pi.single (j, ()) 1) i = 0 := by
      have hne : Φ j ≠ Φ i := fun h ↦ hj (by
        have := congrArg InfinitePlace.mk h
        simpa only [PlaceEmbedding.mk_Φ] using this)
      obtain ⟨x, hx⟩ : ∃ x : P.E s, Φ j x ≠ Φ i x := by
        by_contra! hall
        exact hne (RingHom.ext hall)
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 (P.E s)) x
      have hex_int : ∃ c : 𝓞 (P.E s), Φ j (c : P.E s) ≠ Φ i (c : P.E s) := by
        by_contra! hall
        apply hx
        simp only [map_div₀, hall a, hall b]
      obtain ⟨c, hc⟩ := hex_int
      have h1 := congrFun (hQ_cm c (Pi.single (j, ()) 1)) i
      have hsrc : cmActionFock (P.E s) Unit c (Pi.single (j, ()) 1) =
          Φ j (c : P.E s) • (Pi.single (j, ()) 1 : P.Φ s × Unit → ℂ) := by
        ext ⟨k, ⟨⟩⟩
        by_cases hk : k = j
        · subst hk; simp [cmActionFock_apply]
        · simp [cmActionFock_apply, hk]
      rw [hsrc, map_smul, Pi.smul_apply, smul_eq_mul] at h1
      have hsub : (Φ j (c : P.E s) - Φ i (c : P.E s)) * Q (Pi.single (j, ()) 1) i = 0 := by
        linear_combination h1
      exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hc)
    have hsum : z = ∑ j : P.Φ s, z (j, ()) • (Pi.single (j, ()) 1 : P.Φ s × Unit → ℂ) := by
      ext ⟨k, ⟨⟩⟩
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hsum]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp [d, mul_comm]
    · intro j _ hji
      simp [map_smul, hbasis j hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hd_ne (i : P.Φ s) : d i ≠ 0 := by
    obtain ⟨Q', hQ'⟩ := u.universal v.expMap (v.holomorphicAt 0)
    have hid : Q'.comp Q = ContinuousLinearMap.id ℂ _ :=
      uniformisation_lift_unique u (Q'.comp Q) (ContinuousLinearMap.id ℂ _) fun z ↦ by
        change u.expMap (Q' (Q z)) = u.expMap z
        rw [hQ', hQ]
    intro hdi
    have hz : Q (Pi.single (i, ()) 1) = 0 := by
      ext j
      rw [hQ_diag]
      by_cases hji : j = i
      · subst hji; simp [hdi]
      · simp [hji]
    have h1 := congrFun (congrArg (fun f ↦ f (Pi.single (i, ()) 1)) hid) (i, ())
    simp [hz] at h1
  obtain ⟨n, hn, hclear⟩ := exists_forall_mul_mem_Ô (fun _ : Unit ↦ (P.α s).inv)
  let γn : Unit → P.E s := fun _ ↦ (n : P.E s)
  have hγn_mem : realImage (E := P.E s) γn ∈ u.lattice := by
    rw [S.lattice]
    refine ⟨γn, ?_, rfl⟩
    intro _
    change (P.α s).inv * algebraMap (P.E s) (𝔸f (P.E s)) (n : P.E s) ∈ Ô (P.E s)
    simpa [mul_comm] using hclear ()
  have hQγn : Q (realImage (E := P.E s) γn) ∈ v.lattice := by
    rw [v.eq_zero_iff, hQ, ← u.eq_zero_iff]
    exact hγn_mem
  obtain ⟨a, _, ha_eq⟩ := (T.periods _).1 hQγn
  let b : P.E s := a / n
  have hcoeff (i : P.Φ s) :
      d i / (WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 i = Φ i b * T.vector i := by
    have hi := congrFun ha_eq i
    rw [hQ_diag, realImage_apply, hphi] at hi
    change d i * (Φ i (n : P.E s) / (WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 i) =
      Φ i a * T.vector i at hi
    simp only [map_natCast] at hi
    simp only [b, map_div₀, map_natCast]
    field_simp [Nat.cast_ne_zero.2 hn, scaleIdele_fst_ne_zero (E := P.E s) i] at hi ⊢
    linear_combination hi
  have hb_ne : b ≠ 0 := by
    intro hb
    let i := Classical.arbitrary (P.Φ s)
    have h0 := hcoeff i
    rw [hb, map_zero, zero_mul] at h0
    exact div_ne_zero (hd_ne i) (scaleIdele_fst_ne_zero (E := P.E s) i) h0
  let lam₀ : (P.E s)ˣ := Units.mk0 b hb_ne
  let c_id : (𝔸f (P.E s))ˣ := T.idele⁻¹ * principalIdele lam₀ * P.α s
  have hQ_real (y : Unit → P.E s) :
      Q (realImage (E := P.E s) y) = fun i ↦ l₁ (Φ i (lam₀.val * y ())) * T.vector i := by
    ext i
    rw [hQ_diag, realImage_apply, hphi, map_mul]
    have hc := hcoeff i
    calc
      d i * (Φ i (y ()) / (WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 i)
          = (d i / (WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 i) * Φ i (y ()) := by ring
      _ = (Φ i lam₀.val * T.vector i) * Φ i (y ()) := by rw [hc]; rfl
      _ = Φ i lam₀.val * Φ i (y ()) * T.vector i := by ring
  have htor_eq (x : Unit → 𝔸f (P.E s)) :
      torsionClass (u₀.val.val • x) = torsionClass (c_id.val • x) := by
    obtain ⟨y, hy⟩ := exists_markedLabel (E := P.E s) (torsionClass x)
    have hleft : (T.idealTorsion (torsionClass (u₀.val.val • x))).left =
        (T.idealTorsion (torsionClass (c_id.val • x))).left := by
      have h1 := (hu₀ x).symm
      rw [← hy] at h1
      rw [markedTorsionPoint_apply (E := P.E s) (M := S.principal.model S.parallelogram)
        S.uniformisation S.lattice y] at h1
      have h2 : markedExpMap (M := S.principal.model S.parallelogram) u (realImage (E := P.E s) y) =
          markedExpMap (M := S.principal.model S.parallelogram) v (Q (realImage (E := P.E s) y)) :=
        congrArg (comparisonFibreEquiv (S := S) (η := TM.K.val.toRingHom)) (hQ (realImage y)).symm
      rw [hQ_real y] at h2
      have h3 := T.idealTorsion_apply (lam₀.val • y)
      have hcoords : frameTorsionClass T.idealFrame (lam₀.val • y) =
          torsionClass (c_id.val • finiteImage (E := P.E s) y) := by
        apply congrArg torsionClass
        funext j
        change frameCoords T.idealFrame (lam₀.val • y) j = _
        rw [T.idealCoords]
        change T.idele.inv * algebraMap (P.E s) (𝔸f (P.E s)) (lam₀.val * y j) =
          (T.idele.inv * algebraMap (P.E s) (𝔸f (P.E s)) lam₀.val * (P.α s).val) *
            ((P.α s).inv * algebraMap (P.E s) (𝔸f (P.E s)) (y j))
        rw [map_mul]
        linear_combination (norm := ring)
          -(T.idele.inv * algebraMap (P.E s) (𝔸f (P.E s)) lam₀.val *
            algebraMap (P.E s) (𝔸f (P.E s)) (y j)) * (P.α s).val_inv
      have h4 : torsionClass (c_id.val • finiteImage (E := P.E s) y) = torsionClass (c_id.val • x) := by
        have hdiff := torsionClass_eq_iff.1 hy
        have hmem_c : c_id.val ∈ Ô (P.E s) := by
          have hlat_c : ∀ z : P.E s, (P.α s).inv * algebraMap (P.E s) (𝔸f (P.E s)) z ∈ Ô (P.E s) →
              T.idele.inv * algebraMap (P.E s) (𝔸f (P.E s)) (lam₀.val * z) ∈ Ô (P.E s) := by
            intro z hz
            have hzm : realImage (E := P.E s) (fun _ ↦ z) ∈ u.lattice := by
              rw [S.lattice]
              exact ⟨fun _ ↦ z, fun _ ↦ hz, rfl⟩
            have hQz : Q (realImage (E := P.E s) (fun _ ↦ z)) ∈ v.lattice := by
              rw [v.eq_zero_iff, hQ, ← u.eq_zero_iff]
              exact hzm
            obtain ⟨w, hw, hweq⟩ := (T.periods _).1 hQz
            rw [hQ_real] at hweq
            let i := Classical.arbitrary (P.Φ s)
            have hi := congrFun hweq i
            rw [hphi, hphi] at hi
            have hsame : lam₀.val * z = w :=
              (Φ i).injective (mul_right_cancel₀ (T.vector_ne i) hi)
            exact hsame.symm ▸ hw
          have hdiv_le := (periodIdeal_inclusion_iff (P.α s) T.idele lam₀).1 hlat_c
          have hc_eq : principalIdele lam₀ * P.α s / T.idele = c_id := by
            simp only [c_id, div_eq_mul_inv]
            ac_rfl
          rw [hc_eq] at hdiv_le
          exact (integral_idele_iff c_id).2 hdiv_le
        apply torsionClass_eq_iff.2
        intro j
        simpa only [Pi.smul_apply, smul_eq_mul, ← mul_sub] using (Ô (P.E s)).mul_mem hmem_c (hdiff j)
      exact h1.trans ((congrArg Over.Hom.left (h2.trans h3.symm)).trans
        (congrArg (fun t ↦ (T.idealTorsion t).left) (hcoords.trans h4)))
    exact T.idealTorsion_injective (Over.OverMorphism.ext hleft)
  have heq_val : u₀.val.val = c_id.val := by
    apply sub_eq_zero.1
    apply finAdele_eq_zero_of_mul_mem_Ô
    intro z
    have h1 := torsionClass_eq_iff.1 (htor_eq (fun _ ↦ z)) ()
    simpa only [Pi.smul_apply, smul_eq_mul, ← sub_mul] using h1
  have hu_eq : u₀.map (Ô (P.E s)).subtype.toMonoidHom = c_id := Units.ext heq_val
  refine ⟨lam₀, ?_⟩
  rw [hu_eq]
  simp only [c_id, mul_inv, inv_inv]
  calc
    T.idele = T.idele * (principalIdele lam₀ * (principalIdele lam₀)⁻¹) * (P.α s * (P.α s)⁻¹) := by
      simp
    _ = principalIdele lam₀ * (T.idele * (principalIdele lam₀)⁻¹ * (P.α s)⁻¹) * P.α s := by ac_rfl

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.Periods

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.PolarizedReading

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ThetaModel P s} {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left,U)}
    {η ξ : TM.K →+* ℂ} {M N : Matrix (P.Φ s) (P.Φ s) ℂ} {t v : P.Φ s → ℂ}

/-- The signed fibre of a polarized period reading carries both characters on the
finite generator determined by its division points. -/
private theorem characters_on_periodFrame (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (σ : ℂ ≃+* ℂ)
    (B : S.PolarizedReading (TM := TM) w (σ.toRingHom.comp TM.K.val.toRingHom) N v) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy B.lift).toPlaceEmbedding
    let u := (B.periods.existsUnique_conjugateIdealTorsionUnit σ).choose
    let W := B.weil.weil.reframe u
    (∀ z : 𝔸f (P.E s), σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W z) ∧
      ∀ {n : Type*} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W _ x := by
  intro E' u W
  let G := S.geometricChart (TM := TM)
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  let div := B.weil.signedDivisor powers B.calibrated
  let Q := B.weil.signed div
  let := B.weil.weil
  let C := Q.fibre
  let a := (existsUnique_conjugateTorsionUnit σ G C S.cm_marked Q.cm).choose
  have eq : a = u := (B.periods.existsUnique_conjugateIdealTorsionUnit σ).choose_spec.2 a fun x ↦
    ((existsUnique_conjugateTorsionUnit σ G C S.cm_marked Q.cm).choose_spec.1 x).trans
      (congrArg Over.Hom.left (B.weil.fibreTorsion_eq_idealTorsion div _))
  have chars := SignedCharts.MatchesDivisionCentres.map_characters
    (E := P.E s) (pe := (CMType.conjBy B.lift).toPlaceEmbedding) (W := B.weil.weil.reframe a)
    G σ (C.reframe a) (calibrated_division_centres (W := B.weil.weil) σ G C S.cm_marked Q.cm) S.parallelogram
  constructor
  · intro z
    exact (chars.1 z).trans (congrArg
      (fun b ↦ @stdLattice.selfDualAddChar E' _ _ (B.weil.weil.reframe b) z) eq)
  · intro n _ x hx
    exact (chars.2 x hx).trans (congrArg
      (fun b ↦ @stdLattice.semichar E' n _ _ (B.weil.weil.reframe b) _ x) eq)

/-- The relative unit between the two period readings of the comparison is the
quotient of their units relative to the original marking. On these same two
reframings the prescribed automorphism carries both finite characters. -/
theorem characters_of_divisionReframe
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (σ : ℂ ≃+* ℂ)
    (A : S.PolarizedReading (TM := TM) w TM.K.val.toRingHom M t)
    (B : S.PolarizedReading (TM := TM) w (σ.toRingHom.comp TM.K.val.toRingHom) N v)
    (u : (Ô (P.E s))ˣ) (labels : ∀ x : Unit → 𝔸f (P.E s),
      specMap σ.toRingHom ≫ (A.periods.idealTorsion (torsionClass x)).left =
        (B.periods.idealTorsion (torsionClass (u.val.val • x))).left) :
    let u₀ := (A.periods.existsUnique_conjugateIdealTorsionUnit (RingEquiv.refl ℂ)).choose
    let u₁ := (B.periods.existsUnique_conjugateIdealTorsionUnit σ).choose
    let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy A.lift).toPlaceEmbedding
    let E₁ := WithPlaceEmbedding (P.E s) (CMType.conjBy B.lift).toPlaceEmbedding
    let W₀ := A.weil.weil.reframe u₀
    let W₁ := B.weil.weil.reframe u₁
    u * u₀ = u₁ ∧
      (∀ z : 𝔸f (P.E s), σ (@stdLattice.selfDualAddChar E₀ _ _ W₀ z) =
        @stdLattice.selfDualAddChar E₁ _ _ W₁ z) ∧
      ∀ {n : Type*} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ (@stdLattice.semichar E₀ n _ _ W₀ _ x) = @stdLattice.semichar E₁ n _ _ W₁ _ x := by
  intro u₀ u₁ E₀ E₁ W₀ W₁
  have src := characters_on_periodFrame powers (RingEquiv.refl ℂ) A
  have dst := characters_on_periodFrame powers σ B
  refine ⟨?_, fun z ↦ (congrArg σ (src.1 z).symm).trans (dst.1 z),
    fun {_} _ x hx ↦ (congrArg σ (src.2 x hx).symm).trans (dst.2 x hx)⟩
  apply (B.periods.existsUnique_conjugateIdealTorsionUnit σ).choose_spec.2
  intro x
  have read := (A.periods.existsUnique_conjugateIdealTorsionUnit (RingEquiv.refl ℂ)).choose_spec.1 x
  let z := (markedTorsionPoint (M := S.principal.model S.parallelogram)
    S.uniformisation S.lattice (torsionClass x)).left
  have one : specMap (RingEquiv.refl ℂ).toRingHom = 𝟙 _ := Spec.map_id _
  have source : z = (A.periods.idealTorsion (torsionClass (u₀.val.val • x))).left :=
    (Category.id_comp z).symm.trans ((congrArg (· ≫ z) one).symm.trans read)
  refine (congrArg (specMap σ.toRingHom ≫ ·) source).trans ?_
  change _ = (B.periods.idealTorsion (torsionClass ((u.val.val * u₀.val.val) • x))).left
  rw [mul_smul]
  exact labels _

/-- The action of any prescribed lift between the two model embeddings has a unique
integral unit in the fixed period coordinates. This unit depends only on the two
readings and the lift and applies to the entire division group. -/
theorem existsUnique_divisionReframe
    (A : S.PolarizedReading (TM := TM) w η M t) (B : S.PolarizedReading (TM := TM) w ξ N v)
    (τ : ℂ ≃+* ℂ) (onBase : τ.toRingHom.comp η = ξ) :
    ∃! u : (Ô (P.E s))ˣ, ∀ x : Unit → 𝔸f (P.E s),
      specMap τ.toRingHom ≫ (A.periods.idealTorsion (torsionClass x)).left =
        (B.periods.idealTorsion (torsionClass (u.val.val • x))).left := by
  let g := A.lift.trans τ
  have hg : g.toRingHom.comp TM.K.val.toRingHom = ξ := by
    change (τ.toRingHom.comp A.lift.toRingHom).comp TM.K.val.toRingHom = ξ
    rw [RingHom.comp_assoc, A.periods.onBase, onBase]
  clear onBase
  subst ξ
  have projected (x : Unit → 𝔸f (P.E s)) :
      specMap τ.toRingHom ≫ (A.periods.idealTorsion (torsionClass x)).left =
        specMap g.toRingHom ≫ (markedTorsionPoint (M := S.principal.model S.parallelogram)
          S.uniformisation S.lattice (torsionClass x)).left := by
    rw [← A.calibrated, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  obtain ⟨u, hu, unique⟩ := B.periods.existsUnique_conjugateIdealTorsionUnit g
  exact ⟨u, fun x ↦ (projected x).trans (hu x), fun a ha ↦
    unique a fun x ↦ (projected x).symm.trans (ha x)⟩

/-- On the integral model, the corrected finite multiplier acts before the prescribed
lift. The first identity fixes the unit from the two markings alone. -/
def ReadsDivisionAction
    (A : S.PolarizedReading (TM := TM) w η M t) (B : S.PolarizedReading (TM := TM) w ξ N v)
    (f : (Over.pullback (complexBase η)).obj S.principal.group ⟶ (Over.pullback (complexBase ξ)).obj S.principal.group)
    (K : (𝔸f (P.E s))ˣ) (τ : ℂ ≃+* ℂ) (u : (Ô (P.E s))ˣ) : Prop :=
    let c := u.map (Ô (P.E s)).subtype.toMonoidHom
    (∀ x : Unit → 𝔸f (P.E s), specMap τ.toRingHom ≫ (A.periods.idealTorsion (torsionClass x)).left =
      (B.periods.idealTorsion (torsionClass (u.val.val • x))).left) ∧
    CMType.ideleDivisor (P.E s) (K / c) = CMType.ideleDivisor (P.E s) K ∧
    ∀ x : Unit → 𝔸f (P.E s), (A.periods.comparisonDivisionPoint (torsionClass x) ≫ f).left ≫
      ((Over.mapPullbackAdj (complexBase ξ)).counit.app S.principal.group).left =
      specMap τ.toRingHom ≫ (A.periods.idealTorsion (torsionClass ((K / c).val • x))).left

/-- Every prescribed lift reads the same isogeny. The correction is a unit at
every finite place, so the corrected multiplier has the original kernel divisor. -/
theorem comparisonDivisionAction_of_lift
    (A : S.PolarizedReading (TM := TM) w η M t) (B : S.PolarizedReading (TM := TM) w ξ N v)
    (f : (Over.pullback (complexBase η)).obj S.principal.group ⟶ (Over.pullback (complexBase ξ)).obj S.principal.group)
    (K : (𝔸f (P.E s))ˣ) (labels : ∀ x : Unit → 𝔸f (P.E s),
      A.periods.comparisonDivisionPoint (torsionClass x) ≫ f = B.periods.comparisonDivisionPoint (torsionClass (K.val • x)))
    (τ : ℂ ≃+* ℂ) (onBase : τ.toRingHom.comp η = ξ) :
    ∃! u, A.ReadsDivisionAction B f K τ u := by
  obtain ⟨u, hu, unique⟩ := A.existsUnique_divisionReframe B τ onBase
  let c := u.map (Ô (P.E s)).subtype.toMonoidHom
  have hc : CMType.ideleDivisor (P.E s) c = 1 := by
    change c ∈ (CMType.ideleDivisor (P.E s)).ker
    rw [CMType.ideleDivisor_ker, idelesUnitOff_empty]
    exact ⟨u.val.property, u.inv.property⟩
  refine ⟨u, ⟨hu, (map_div _ K c).trans (by rw [hc, div_one]), fun x ↦ ?_⟩, fun a ha ↦ unique a ha.1⟩
  rw [labels, B.periods.comparisonDivisionPoint_fst, hu, ← mul_smul]
  have cancel : u.val.val * (K / c).val = K.val := by
    change c.val * (K.val * c.inv) = K.val
    rw [mul_left_comm, c.val_inv, mul_one]
  rw [cancel]

/-- The quotient of the two calibration lifts extends the change of model embedding.
It reads the isogeny on the integral scheme by one automorphism on every division label. -/
theorem comparisonDivisionAction
    (A : S.PolarizedReading (TM := TM) w η M t) (B : S.PolarizedReading (TM := TM) w ξ N v)
    (f : (Over.pullback (complexBase η)).obj S.principal.group ⟶ (Over.pullback (complexBase ξ)).obj S.principal.group)
    (K : (𝔸f (P.E s))ˣ) (labels : ∀ x : Unit → 𝔸f (P.E s),
      A.periods.comparisonDivisionPoint (torsionClass x) ≫ f = B.periods.comparisonDivisionPoint (torsionClass (K.val • x))) :
    let σ := A.lift.symm.trans B.lift
    σ.toRingHom.comp η = ξ ∧ ∀ x : Unit → 𝔸f (P.E s),
      (A.periods.comparisonDivisionPoint (torsionClass x) ≫ f).left ≫
        ((Over.mapPullbackAdj (complexBase ξ)).counit.app S.principal.group).left =
        specMap σ.toRingHom ≫ (A.periods.idealTorsion (torsionClass (K.val • x))).left := by
  intro σ
  have lifts : σ.toRingHom.comp A.lift.toRingHom = B.lift.toRingHom := RingHom.ext fun y ↦ by
    change B.lift (A.lift.symm (A.lift y)) = B.lift y
    rw [RingEquiv.symm_apply_apply]
  constructor
  · rw [← A.periods.onBase, ← RingHom.comp_assoc, lifts, B.periods.onBase]
  · intro x
    rw [labels, B.periods.comparisonDivisionPoint_fst, ← B.calibrated, ← A.calibrated,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, lifts]

/-- The identity comparison map reads the trivial division action on any polarized reading. -/
theorem ReadsDivisionAction.id
    (A : S.PolarizedReading (TM := TM) w η M t) :
    A.ReadsDivisionAction A (𝟙 _) 1 (RingEquiv.refl ℂ) 1 := by
  refine ⟨fun x ↦ ?_, by simp, fun x ↦ ?_⟩
  · have h1 : specMap (RingEquiv.refl ℂ).toRingHom = 𝟙 _ := Spec.map_id _
    rw [h1, Category.id_comp]
    simp
  · have h1 : specMap (RingEquiv.refl ℂ).toRingHom = 𝟙 _ := Spec.map_id _
    rw [Category.comp_id, h1, Category.id_comp, A.periods.comparisonDivisionPoint_fst]
    simp only [map_one, div_one, Units.val_one, one_smul]
    rfl

/-- Two-step cocycle composition of `ReadsDivisionAction` across three polarized readings:
composing comparison isogenies `f : X_η ⟶ X_ξ` and `g : X_ξ ⟶ X_ζ` multiplies the finite
idèles `K₂ * K₁`, lifts `τ₂ * τ₁`, and integral torsion-calibration units `u₂ * u₁`. -/
theorem ReadsDivisionAction.comp
    {ζ : TM.K →+* ℂ} {P_mat : Matrix (P.Φ s) (P.Φ s) ℂ} {r_sc : P.Φ s → ℂ}
    {A : S.PolarizedReading (TM := TM) w η M t}
    {B : S.PolarizedReading (TM := TM) w ξ N v}
    {C : S.PolarizedReading (TM := TM) w ζ P_mat r_sc}
    {f : (Over.pullback (complexBase η)).obj S.principal.group ⟶
         (Over.pullback (complexBase ξ)).obj S.principal.group}
    {g : (Over.pullback (complexBase ξ)).obj S.principal.group ⟶
         (Over.pullback (complexBase ζ)).obj S.principal.group}
    {K₁ K₂ : (𝔸f (P.E s))ˣ} {τ₁ τ₂ : ℂ ≃+* ℂ} {u₁ u₂ : (Ô (P.E s))ˣ}
    (h₁ : A.ReadsDivisionAction B f K₁ τ₁ u₁)
    (h₂ : B.ReadsDivisionAction C g K₂ τ₂ u₂)
    (labels₁ : ∀ x : Unit → 𝔸f (P.E s),
      A.periods.comparisonDivisionPoint (torsionClass x) ≫ f =
        B.periods.comparisonDivisionPoint (torsionClass (K₁.val • x))) :
    A.ReadsDivisionAction C (f ≫ g) (K₂ * K₁) (τ₂ * τ₁) (u₂ * u₁) := by
  let c₁ := u₁.map (Ô (P.E s)).subtype.toMonoidHom
  let c₂ := u₂.map (Ô (P.E s)).subtype.toMonoidHom
  have hc_mul : (u₂ * u₁).map (Ô (P.E s)).subtype.toMonoidHom = c₂ * c₁ := map_mul _ u₂ u₁
  have hspec : specMap (τ₂ * τ₁ : ℂ ≃+* ℂ).toRingHom =
      specMap τ₂.toRingHom ≫ specMap τ₁.toRingHom := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  refine ⟨fun x ↦ ?_, ?_, fun x ↦ ?_⟩
  · rw [hspec, Category.assoc, h₁.1 x, h₂.1 (u₁.val.val • x), ← mul_smul]
    rfl
  · rw [hc_mul, mul_div_mul_comm, map_mul, h₂.2.1, h₁.2.1, ← map_mul]
  · rw [← Category.assoc, labels₁ x, h₂.2.2 (K₁.val • x), hspec, Category.assoc]
    have hmul : (K₂ / c₂).val • (K₁.val • x) =
        u₁.val.val • (((K₂ * K₁) / (c₂ * c₁)).val • x) := by
      rw [← mul_smul, ← mul_smul]
      congr 1
      change (K₂ / c₂ * K₁).val = (c₁ * ((K₂ * K₁) / (c₂ * c₁))).val
      congr 1
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      calc
        K₂ * c₂⁻¹ * K₁ = K₂ * K₁ * c₂⁻¹ * (c₁ * c₁⁻¹) := by
          rw [mul_inv_cancel, mul_one]; ac_rfl
        _ = c₁ * (K₂ * K₁ * (c₂⁻¹ * c₁⁻¹)) := by ac_rfl
    rw [hc_mul, hmul, ← h₁.1 (((K₂ * K₁) / (c₂ * c₁)).val • x)]

/-- Two-step composition of `characters_of_divisionReframe` across three polarized readings,
matching `CMExistentialCocycle.{selfDualAddChar_comp, semichar_comp}`. -/
theorem characters_of_divisionReframe_comp
    {P_mat : Matrix (P.Φ s) (P.Φ s) ℂ} {r_sc : P.Φ s → ℂ}
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (σ₁ σ₂ : ℂ ≃+* ℂ)
    (A : S.PolarizedReading (TM := TM) w TM.K.val.toRingHom M t)
    (B : S.PolarizedReading (TM := TM) w (σ₁.toRingHom.comp TM.K.val.toRingHom) N v)
    (C : S.PolarizedReading (TM := TM) w ((σ₂ * σ₁ : ℂ ≃+* ℂ).toRingHom.comp TM.K.val.toRingHom) P_mat r_sc)
    (u₁ u₂ : (Ô (P.E s))ˣ)
    (labels₁ : ∀ x : Unit → 𝔸f (P.E s),
      specMap σ₁.toRingHom ≫ (A.periods.idealTorsion (torsionClass x)).left =
        (B.periods.idealTorsion (torsionClass (u₁.val.val • x))).left)
    (labels₂ : ∀ x : Unit → 𝔸f (P.E s),
      specMap σ₂.toRingHom ≫ (B.periods.idealTorsion (torsionClass x)).left =
        (C.periods.idealTorsion (torsionClass (u₂.val.val • x))).left) :
    let u₀ := (A.periods.existsUnique_conjugateIdealTorsionUnit (RingEquiv.refl ℂ)).choose
    let u_C := (C.periods.existsUnique_conjugateIdealTorsionUnit (σ₂ * σ₁)).choose
    let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy A.lift).toPlaceEmbedding
    let E₂ := WithPlaceEmbedding (P.E s) (CMType.conjBy C.lift).toPlaceEmbedding
    let W₀ := A.weil.weil.reframe u₀
    let W₂ := C.weil.weil.reframe u_C
    (u₂ * u₁) * u₀ = u_C ∧
      (∀ z : 𝔸f (P.E s), (σ₂ * σ₁ : ℂ ≃+* ℂ) (@stdLattice.selfDualAddChar E₀ _ _ W₀ z) =
        @stdLattice.selfDualAddChar E₂ _ _ W₂ z) ∧
      ∀ {n : Type*} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        (σ₂ * σ₁ : ℂ ≃+* ℂ) (@stdLattice.semichar E₀ n _ _ W₀ _ x) =
          @stdLattice.semichar E₂ n _ _ W₂ _ x := by
  have hlabels : ∀ x : Unit → 𝔸f (P.E s),
      specMap (σ₂ * σ₁ : ℂ ≃+* ℂ).toRingHom ≫ (A.periods.idealTorsion (torsionClass x)).left =
        (C.periods.idealTorsion (torsionClass ((u₂ * u₁).val.val • x))).left := by
    intro x
    have hspec : specMap (σ₂ * σ₁ : ℂ ≃+* ℂ).toRingHom =
        specMap σ₂.toRingHom ≫ specMap σ₁.toRingHom := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    rw [hspec, Category.assoc, labels₁ x, labels₂ (u₁.val.val • x), ← mul_smul]
    rfl
  exact characters_of_divisionReframe powers (σ₂ * σ₁) A C (u₂ * u₁) hlabels

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.PolarizedReading
