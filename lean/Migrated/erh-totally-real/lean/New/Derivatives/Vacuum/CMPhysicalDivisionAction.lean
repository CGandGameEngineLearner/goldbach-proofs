import Mathlib.RingTheory.QuotSMulTop
import New.Derivatives.Vacuum.CMIdealTateModule
import New.Derivatives.Vacuum.PhysicalCMVariety

/-! # Scalar action on the division points of the physical half-ideal

The exponential, divided by the level on the original lattice, presents
the geometric division module as the marked invertible ideal modulo that
level. This identifies its entire order-linear endomorphism ring, even
at primes dividing the discriminant or the denominator ideal.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Space NumberField Module TensorProduct
open scoped Pointwise TensorProduct nonZeroDivisors
namespace ERH.CMReduction

/-- An order-linear endomorphism of an invertible module reduced modulo a
principal ideal is scalar. Faithfulness detects the scalar's residue. -/
theorem multiplier_on_quotient {O I : Type} [CommRing O] [AddCommGroup I] [Module O I] [Module.Invertible O I]
    (r : O) (f : Module.End O (QuotSMulTop r I)) :
    ∃ c : O, (∀ x, f x = c • x) ∧ (∀ a : O, (∀ x : QuotSMulTop r I, a • x = 0) ↔ r ∣ a) := by
  let J := Ideal.span {r}
  let Q := O ⧸ J
  let M := Q ⊗[O] I
  let e := QuotSMulTop.equivQuotTensor r I
  let h := e.conj f
  let F : Module.End Q M := {
    toAddHom := h.toAddHom
    map_smul' := fun a x ↦ by
      obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective (I := J) a
      exact h.map_smul c x }
  have bij := Module.Invertible.toModuleEnd_bijective Q M
  obtain ⟨z, hz⟩ := bij.surjective F
  obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective (I := J) z
  refine ⟨c,fun x ↦ e.injective ?_,fun a ↦ ?_⟩
  · rw [map_smul]
    have hxc : c • e x = e (f (e.symm (e x))) := LinearMap.congr_fun hz (e x)
    rw [e.symm_apply_apply] at hxc
    exact hxc.symm
  · have test : (∀ x : QuotSMulTop r I, a • x = 0) ↔ (algebraMap O Q a = 0) := by
      constructor
      · intro vanish
        apply bij.injective
        apply LinearMap.ext
        intro x
        obtain ⟨y,rfl⟩ := e.surjective x
        change a • e y = (0 : Q) • e y
        rw [← map_smul, vanish, map_zero, zero_smul]
      · intro ha x
        apply e.injective
        rw [map_smul, map_zero]
        change (algebraMap O Q a) • e x = 0
        rw [ha, zero_smul]
    exact test.trans (Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton)

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)

abbrev physicalDivision (m : ℕ) :=
  Submodule.torsionBy (𝓞 (P.E s)) (ComplexPoint (P.cmVariety s)) (m : 𝓞 (P.E s))

/-- The scheme's complex division points are the quotient of its exact
half-ideal by the integer multiple, equivariantly for the whole CM order. -/
theorem physicalDivision_equiv (m : ℕ) (hm : 0 < m) :
    Nonempty (QuotSMulTop (m : 𝓞 (P.E s)) (markedIdeal P s) ≃ₗ[𝓞 (P.E s)] physicalDivision P s m) := by
  let E := P.E s
  let I : Submodule (𝓞 E) E := (markedIdeal P s : Submodule (𝓞 E) E)
  let V := InfinitePlace E × Unit → ℂ
  let u := P.cmVarietyUniformisation s
  let β (x : E) : V := realImage (fun _ : Unit ↦ x)
  have βinj : Function.Injective β := fun x y eqn ↦ congrFun (injective_realImageHom eqn) ()
  have βadd (x y : E) : β (x + y) = β x + β y := realImage_add (fun _ ↦ x) (fun _ ↦ y)
  have βmul (a x : E) : β (a*x) = fun j ↦ Φ j.1 a * β x j := by
    funext j
    simp [β, realImage_apply, mul_div_assoc]
  have mem (z : V) : z ∈ u.lattice ↔ ∃ x : I, β x = z := by
    rw [P.lattice_cmVarietyUniformisation, mem_realLattice]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : (fun _ : Unit ↦ y ()) = y := funext fun i ↦ congrArg y (Subsingleton.elim _ _)
      exact ⟨⟨y (), (mem_markedIdeal P s _).mpr (hy' ▸ hy)⟩, congrArg realImage hy'⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_, (mem_markedIdeal P s _).mp x.property,rfl⟩
  have nz : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let t (x : I) : V := (m : ℂ)⁻¹ • β x
  have mt (x : I) : m • t x = β x := by simp [t, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, nz]
  let f : I →ₗ[𝓞 E] physicalDivision P s m := {
    toFun := fun x ↦ ⟨u.expMap (t x), by
      change (m : 𝓞 E) • u.expMap (t x) = 0
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, mt, ← u.eq_zero_iff]
      exact (mem _).mpr ⟨x,rfl⟩⟩
    map_add' := fun x y ↦ Subtype.ext (by
      change u.expMap ((m : ℂ)⁻¹ • β ((x:E)+(y:E))) = _
      rw [βadd,smul_add,map_add]; rfl)
    map_smul' := fun a x ↦ Subtype.ext (by
      change u.expMap ((m : ℂ)⁻¹ • β ((a:E)*(x:E))) = a • u.expMap (t x)
      rw [βmul, ← P.cmVarietyUniformisation_smul]
      congr 1
      funext j
      change (m : ℂ)⁻¹ * (Φ j.1 a * _) = Φ j.1 a * ((m : ℂ)⁻¹ * _)
      ring) }
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨z,hz⟩ := u.surjective x.1
    have h : u.expMap (m • z) = 0 := by
      rw [map_nsmul,hz,← Nat.cast_smul_eq_nsmul (𝓞 E)]; exact x.property
    obtain ⟨a,ha⟩ := (mem _).mp ((u.eq_zero_iff _).mpr h)
    exact ⟨a, Subtype.ext (show u.expMap ((m : ℂ)⁻¹ • β a) = x.1 by
      rw [ha, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ nz, one_smul, hz])⟩
  have ker : LinearMap.ker f = (m : 𝓞 E) • (⊤ : Submodule (𝓞 E) I) := by
    ext x
    constructor
    · intro hx
      have hx' : u.expMap (t x) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      obtain ⟨y,hy⟩ := (mem _).mp ((u.eq_zero_iff _).mpr hx')
      refine ⟨y, Submodule.mem_top, Subtype.ext (βinj ?_)⟩
      change β ((m : E) * (y : E)) = β x
      rw [βmul]
      calc
        (fun j ↦ Φ j.1 (m : E) * β y j) = m • β y := by
          funext j
          change Φ j.1 (m : E) * β y j = m • β y j
          simp
        _ = β x := hy ▸ mt x
    · rintro ⟨y, _, rfl⟩
      change f ((m : 𝓞 E) • y) = 0
      rw [map_smul]
      exact Subtype.ext (f y).property
  exact ⟨(Submodule.quotEquivOfEq _ _ ker.symm).trans (f.quotKerEquivOfSurjective surj)⟩

/-- On the actual geometric torsion, every order-linear operator has a
scalar in the original order. Two scalars agree exactly modulo the level. -/
theorem physicalDivision_scalar (m : ℕ) (hm : 0 < m)
    (f : Module.End (𝓞 (P.E s)) (physicalDivision P s m)) :
    ∃ c : 𝓞 (P.E s), (∀ x, f x = c • x) ∧
      (∀ a : 𝓞 (P.E s), (∀ x : physicalDivision P s m, a • x = 0) ↔ (m : 𝓞 (P.E s)) ∣ a) := by
  obtain ⟨e⟩ := physicalDivision_equiv P s m hm
  let I := markedIdeal P s
  let _ : Module.Invertible (𝓞 (P.E s)) (I : Submodule (𝓞 (P.E s)) (P.E s)) :=
    inferInstanceAs (Module.Invertible _ (Units.map (FractionalIdeal.coeSubmoduleHom _ _).toMonoidHom I))
  obtain ⟨c,hc,ann⟩ := multiplier_on_quotient (m : 𝓞 (P.E s)) (e.symm.conj f)
  refine ⟨c,fun x ↦ ?_,fun a ↦ ?_⟩
  · obtain ⟨y,rfl⟩ := e.surjective x
    have h : e.symm (f (e y)) = c • y := hc y
    simpa only [e.apply_symm_apply, map_smul] using congrArg e h
  · rw [← ann a]
    constructor
    · intro h y
      apply e.injective
      rw [map_smul, h, map_zero]
    · intro h x
      obtain ⟨y,rfl⟩ := e.surjective x
      rw [← map_smul, h, map_zero]

end ERH.CMReduction
