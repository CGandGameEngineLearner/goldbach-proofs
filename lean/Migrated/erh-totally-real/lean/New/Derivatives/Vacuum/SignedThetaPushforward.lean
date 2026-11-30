import New.Derivatives.Vacuum.ThetaPushforward
import New.Derivatives.Vacuum.CubicalConjugateHeight
import New.Derivatives.Vacuum.SignedThetaDivisor

/-! # The fractional ideal of sections on the marked principal theta line -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.Variety
open scoped Classical nonZeroDivisors MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
  {E : Type} [Field E] [CMType E] [WeilData E]
  (C : SignedCharts K.val.toRingHom M E)

/-- The exponential of the marked complex fibre separates integral sections on the whole scheme. -/
private theorem separating (h : Function.Surjective C.expMap) : IsSeparatingFamily C.point := by
  have hd : IsDominant (complexBase K.val.toRingHom) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr (by
      have inj : Function.Injective (K.val.toRingHom.comp (algebraMap (𝓞 K) K)) :=
        fun _ _ eq ↦ RingOfIntegers.ext (Subtype.ext eq)
      change RingHom.ker (K.val.toRingHom.comp (algebraMap (𝓞 K) K)) ≤ _
      rw [(RingHom.injective_iff_ker_eq_bot _).mp inj]
      exact bot_le)⟩
  have base : IsDenseFamily (fun _ : Spec (CommRingCat.of ℂ) ↦ complexBase K.val.toRingHom) := by
    convert hd.denseRange
    exact congrArg _ (by subsingleton)
  refine ⟨GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian M.group.hom, base.of_fibres M.group.hom ?_⟩
  intro _ y hy
  obtain ⟨z, hz⟩ := h (Over.homMk y hy)
  exact ⟨z, congrArg CommaMorphism.left hz⟩

omit [NumberField K] in
private theorem SignedCharts.expansion (s : M.line.H0 (𝓞 K)) :
    C.vacuumCoefficient s • (stdSpace E Unit).entireTheta (stdSpace E Unit).vacElem = C.sectionFunction s.val :=
  ((stdSpace E Unit).isThetaFunction_iff.mp (C.isThetaFunction s.property.1)).choose_spec

private theorem coeff_injective (h : Function.Surjective C.expMap) : Function.Injective C.vacuumCoefficient := by
  intro s t eq
  have hs := C.expansion s
  rw [eq, C.expansion t] at hs
  apply H0_ext
  intro i hi hj
  apply (separating C h).pointFn_ext hi hj
  intro z hz
  have he := congrFun hs.symm z
  rw [C.sectionFunction_eq s.property.1 hz, C.sectionFunction_eq t.property.1 hz] at he
  exact mul_left_cancel₀ (C.nonzero z i hz) he

/-- The coefficient is linear over the integers embedded through the specified complex place. -/
private def SignedCharts.coefficient : M.line.H0 (𝓞 K) →ₗ[𝓞 K] ℂ where
  toFun := C.vacuumCoefficient
  map_add' s t := by
    apply smul_left_injective ℂ (stdSpace E Unit).entireTheta_vacElem_ne_zero
    dsimp only
    rw [add_smul, C.expansion, C.expansion, C.expansion]
    funext z
    obtain ⟨i, hi⟩ := M.line.exists_landsIn (C.point z)
    rw [C.sectionFunction_eq (s + t).property.1 hi, Pi.add_apply,
      C.sectionFunction_eq s.property.1 hi, C.sectionFunction_eq t.property.1 hi]
    exact mul_add _ _ _
  map_smul' a s := by
    change C.vacuumCoefficient (a • s) = (a : ℂ) * C.vacuumCoefficient s
    apply smul_left_injective ℂ (stdSpace E Unit).entireTheta_vacElem_ne_zero
    dsimp only
    rw [mul_smul, C.expansion, C.expansion]
    funext z
    obtain ⟨i, hi⟩ := M.line.exists_landsIn (C.point z)
    rw [C.sectionFunction_eq (a • s).property.1 hi, Pi.smul_apply, C.sectionFunction_eq s.property.1 hi,
      H0_smul, Over.w (C.expMap z)]
    change C.basis z i * ((Spec.preimage (complexBase K.val.toRingHom)).hom a * _) = (a : ℂ) * _
    simp [complexBase, specMap, mul_left_comm]

omit [NumberField K] in
/-- Reading an integral multiple of a section multiplies its entire function
by the image of the same coefficient at the chosen complex place. -/
theorem SignedCharts.sectionFunction_smul (a : 𝓞 K) (v : M.line.H0 (𝓞 K)) :
    C.sectionFunction (a • v).val = (a : ℂ) • C.sectionFunction v.val := by
  rw [← C.expansion (a • v), ← C.expansion v]
  have coeff : C.vacuumCoefficient (a • v) = (a : ℂ) * C.vacuumCoefficient v := C.coefficient.map_smul a v
  rw [coeff, mul_smul]

/-- A nonzero integral section on the surjectively marked signed line has
the signed theta divisor at that exponential. -/
theorem SignedCharts.hasSignedThetaDivisor_of_nonzeroSection {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    (C : SignedCharts K.val.toRingHom M (P.E n)) (surj : Function.Surjective C.expMap)
    (s : M.line.H0 (𝓞 K)) (hs : s ≠ 0) :
    HasSignedThetaDivisor (P := P) (n := n) (M := M) C.expMap s.val := by
  apply C.hasSignedThetaDivisor s.property.1
  rw [← C.expansion s]
  have hn : C.coefficient s ≠ 0 := (map_ne_zero_iff C.coefficient (coeff_injective C surj)).2 hs
  exact smul_ne_zero hn (stdSpace (P.E n) Unit).entireTheta_vacElem_ne_zero

private theorem in_field_of_fixed {r : ℂ} (hr : IsIntegral K r) (fixed : ∀ τ : ℂ ≃ₐ[K] ℂ, τ r = r) :
    r ∈ K := by
  let A := algebraicClosure K ℂ
  have : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  have : Countable A := by
    let T : Set ℂ := {r | IsAlgebraic K r}
    have : Countable T := (Algebraic.countable K ℂ).to_subtype
    let incl (a : A) : T := ⟨a.val, mem_algebraicClosure_iff.mp a.property⟩
    exact (show Function.Injective incl from fun _ _ eq ↦ Subtype.ext (congrArg (fun z : T ↦ (z : ℂ)) eq)).countable
  let x : A := ⟨r, mem_algebraicClosure_iff'.mpr hr⟩
  obtain ⟨y, hy⟩ : x ∈ Set.range (algebraMap K A) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr
    intro g
    let f := A.val.toRingHom
    obtain ⟨σ, hs⟩ := New.exists_ringEquiv_extend rfl f (f.comp g.toRingHom) f.injective (f.injective.comp g.injective)
    let τ : ℂ ≃ₐ[K] ℂ := { σ with commutes' := fun a ↦ by simpa [f] using hs (algebraMap K A a) }
    exact Subtype.ext ((hs x).symm.trans (fixed τ))
  have eq : (y : ℂ) = r := congrArg ((↑) : A → ℂ) hy
  exact eq ▸ y.property

omit [NumberField K] in
/-- If two sections are proportional on the complex fibre, their coefficient ratio
is fixed by every automorphism over the field of definition. This uses the same
algebraic sections on the conjugated point, without conjugating an analytic chart. -/
private theorem ratio_fixed (surj : Function.Surjective C.expMap) (s t : M.line.H0 (𝓞 K))
    (ht : C.coefficient t ≠ 0) (τ : ℂ ≃ₐ[K] ℂ) :
    τ (C.coefficient s / C.coefficient t) = C.coefficient s / C.coefficient t := by
  let r := C.coefficient s / C.coefficient t
  have prop : C.sectionFunction s.val = r • C.sectionFunction t.val := by
    rw [← C.expansion s, ← C.expansion t, smul_smul]
    exact congrArg (· • _) (div_mul_cancel₀ (C.coefficient s) ht).symm
  have localEq (z) (i : M.chart) (hi : LandsIn (C.point z) (M.line.opens i)) :
      s.val i _ (C.point z) = r * t.val i _ (C.point z) := by
    have ha := congrFun prop z
    rw [C.sectionFunction_eq s.property.1 hi, Pi.smul_apply, C.sectionFunction_eq t.property.1 hi, smul_eq_mul,
      mul_left_comm] at ha
    exact mul_left_cancel₀ (C.nonzero z i hi) ha
  have ne : C.sectionFunction t.val ≠ 0 := C.expansion t ▸ smul_ne_zero ht (stdSpace E Unit).entireTheta_vacElem_ne_zero
  obtain ⟨z, hz⟩ := Function.ne_iff.mp ne
  obtain ⟨i, hi⟩ := M.line.exists_landsIn (C.point z)
  have htval : t.val i _ (C.point z) ≠ 0 := by
    intro h
    exact hz (by rw [C.sectionFunction_eq t.property.1 hi, h, mul_zero]; rfl)
  let f := specMap τ.toRingHom
  have hbase : f ≫ complexBase K.val.toRingHom = complexBase K.val.toRingHom := by
    rw [complexBase, ← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    exact τ.commutes (a : K)
  obtain ⟨w, hw⟩ := surj (Over.homMk (f ≫ C.point z) (by rw [Category.assoc, Over.w]; exact hbase))
  have eqpt : C.point w = f ≫ C.point z := congrArg CommaMorphism.left hw
  have hiw : LandsIn (C.point w) (M.line.opens i) := eqpt ▸ hi.comp f
  have eq := localEq w i hiw
  rw [eqpt, s.property.1.1 i (CommRingCat.ofHom τ.toRingHom) _ hi,
    t.property.1.1 i (CommRingCat.ofHom τ.toRingHom) _ hi] at eq
  change τ (s.val i (CommRingCat.of ℂ) (C.point z)) = r * τ (t.val i (CommRingCat.of ℂ) (C.point z)) at eq
  rw [localEq z i hi, map_mul] at eq
  exact mul_right_cancel₀ ((map_ne_zero τ).mpr htval) eq

/-- On a surjectively uniformized signed line, a nonzero integral section makes
the entire pushforward a fractional ideal of the coefficient field. The denominator
comes from one nonzero two-division reading and works for every integral section. -/
theorem SignedCharts.invertible_pushforward (surj : Function.Surjective C.expMap)
    (t : M.line.H0 (𝓞 K)) (ht : t ≠ 0) : Module.Invertible (𝓞 K) (M.line.H0 (𝓞 K)) := by
  let v := C.coefficient
  have inj : Function.Injective v := coeff_injective C surj
  have vt : v t ≠ 0 := (map_ne_zero_iff v inj).mpr ht
  obtain ⟨γ, _, hn⟩ := exists_twoTorsion_smul_vacElem_ne_zero (E := E) (n := Unit) vt
  let u := ratShift γ ((stdSpace E Unit).entireTheta (stdSpace E Unit).vacElem) 0
  have mul_int (s : M.line.H0 (𝓞 K)) : IsIntegral ℤ (v s * u) := by
    have h := (C.torsionCharts s.property.1).isIntegral_ratShift s.property.1 γ
    rw [← C.expansion s, map_smul, Pi.smul_apply, smul_eq_mul] at h
    exact h
  have vtu : v t * u ≠ 0 := by simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using hn
  let ratio := (v t)⁻¹ • v
  have prop (s) : ratio s * (v t * u) = v s * u := by
    change ((v t)⁻¹ * v s) * (v t * u) = v s * u
    field_simp
  have desc (s) : ratio s ∈ K := by
    apply in_field_of_fixed
    · rw [(eq_div_iff vtu).2 (prop s)]
      have hs : IsIntegral K (v s * u) := (mul_int s).tower_top
      have ht' : IsIntegral K (v t * u) := (mul_int t).tower_top
      exact mem_algebraicClosure_iff'.mp ((algebraicClosure K ℂ).div_mem
        (mem_algebraicClosure_iff'.mpr hs) (mem_algebraicClosure_iff'.mpr ht'))
    · simpa only [ratio, LinearMap.smul_apply, smul_eq_mul, mul_comm (v t)⁻¹, ← div_eq_mul_inv] using
        ratio_fixed C surj s t vt
  let f : M.line.H0 (𝓞 K) →ₗ[𝓞 K] K :=
    { toFun := fun s ↦ ⟨ratio s, desc s⟩
      map_add' := fun s b ↦ Subtype.ext (map_add ratio s b)
      map_smul' := fun a s ↦ Subtype.ext (map_smul ratio a s) }
  have hf : Function.Injective f := by
    intro s b eq
    apply inj
    exact mul_left_cancel₀ (inv_ne_zero vt) (congrArg ((↑) : K → ℂ) eq)
  obtain ⟨d, hd, hint⟩ := (mul_int t).isAlgebraic.inv.exists_integral_multiple
  have denom (s) : IsIntegral ℤ ((d : K) * f s) := by
    apply (isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective).mp
    have h := hint.mul (mul_int s)
    rw [zsmul_eq_mul] at h
    rw [← prop s] at h
    have cancel : (d : ℂ) * (v t * u)⁻¹ * (ratio s * (v t * u)) = (d : ℂ) * ratio s := by
      rw [mul_mul_mul_comm, inv_mul_cancel₀ vtu, mul_one]
    rw [cancel] at h
    rw [map_mul, map_intCast]
    exact h
  let J : FractionalIdeal (𝓞 K)⁰ K := ⟨LinearMap.range f, by
    refine ⟨(d : 𝓞 K), mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast hd), ?_⟩
    rintro _ ⟨s, rfl⟩
    exact ⟨⟨_, denom s⟩, by simp only [Algebra.smul_def, map_intCast]; rfl⟩⟩
  have hJ : J ≠ 0 := by
    intro eq
    have hz : f t ∈ (0 : FractionalIdeal (𝓞 K)⁰ K) := eq ▸ (show f t ∈ J from ⟨t, rfl⟩)
    exact (map_ne_zero_iff f hf).mpr ht (by simpa using hz)
  let U := Units.map (FractionalIdeal.coeSubmoduleHom (𝓞 K)⁰ K).toMonoidHom (Units.mk0 J hJ)
  let e : M.line.H0 (𝓞 K) ≃ₗ[𝓞 K] U.val := LinearEquiv.ofInjective f hf
  exact Module.Invertible.congr e.symm

omit [NumberField K] in
/-- A section having the signed vacuum divisor is nonzero as an integral section.
A single point off the analytic divisor detects it in the local trivialisation. -/
private theorem nonzero_of_divisor
    {e : (InfinitePlace E × Unit → ℂ) →+ (Over.mk (complexBase K.val.toRingHom) ⟶ M.group)}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (hdiv : HasVacuumThetaDivisor (E := E) (M := M) e S) : integralSection hS ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp (stdSpace E Unit).entireTheta_vacElem_ne_zero
  obtain ⟨i, hi, a, _, _, _, hab⟩ := hdiv z
  intro eq
  have ev := congrArg (fun s : M.line.H0 (𝓞 K) ↦ s.val i (CommRingCat.of ℂ) (e z).left) eq
  have hz' : S i _ (e z).left = 0 := by
    change (if LandsIn (e z).left (M.line.opens i) then S i _ (e z).left else 0) = 0 at ev
    rwa [ite_eq_left hi] at ev
  exact hz (hab.self_of_nhds.1.trans (by rw [hz', mul_zero]; rfl))

/-- A signed Cartier section on the marked half-ideal family determines a primitive
generator after one finite extension of its given complex coefficient field. The
abelian scheme, line and rigidification in the resulting model are their pullbacks. -/
theorem exists_principalModel_of_signedThetaDivisor {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group)
      (InfinitePlace (P.E n) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit) {S : M.chart → PointFn M.X}
    (hS : M.line.IsSection S) (hdiv : HasSignedThetaDivisor (P := P) (n := n) (M := M) (markedExpMap u) S)
    (symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (j : L ≤ T),
        ∃ b : Module.Basis Unit (𝓞 T) ((PrincipalThetaModel.lineOver M.group M.line (h.trans j)).H0 (𝓞 T)),
          let D := PrincipalThetaModel.ofBaseChange M.group M.line (h.trans j) M.rigidification M.rigidified symm b
          D.group = PrincipalThetaModel.groupOver M.group (h.trans j) ∧ D.section = (b ()).val := by
  let C := signedChartsOfMarkedUniformisation u lat hS hdiv
  have surj : Function.Surjective C.expMap :=
    (markedExpMapOfBaseChange_spec (Variety.isGroupBaseChange_counit (complexBase K.val.toRingHom)
      (A := M.group)) u).2.2
  have := C.invertible_pushforward surj (integralSection hS) (nonzero_of_divisor hS hdiv)
  exact PrincipalThetaModel.exists_principalModel_of_invertible_pushforward M.group M.line
    M.rigidification M.rigidified symm

end ERH.VacuumDescent.CubicalFibreModel
