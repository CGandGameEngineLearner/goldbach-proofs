import Lib.Shimura.AbelianScheme.GlobalCMScalarIsogeny
import Lib.GroupScheme.Raynaud.RationalPeriods

/-! # The kernel ideal of a CM comparison from prime-to-prime complementary maps -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField New

namespace ERH.MarkedConjugateComparisonMaps

private theorem eq_zero_of_local_annihilators {M : Type*} [AddCommGroup M] {N : ℕ}
    (hN : N ≠ 0) (x : M) (kill : N • x = 0)
    (localKill : ∀ p ∈ N.primeFactors, ∃ n : ℕ, p.Coprime n ∧ n • x = 0) : x = 0 := by
  have ord : addOrderOf x = 1 := by
    by_contra h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    have hpN := hd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill)
    obtain ⟨n, hc, hn⟩ := localKill p (Nat.mem_primeFactors.mpr ⟨hp, hpN, hN⟩)
    exact hp.coprime_iff_not_dvd.mp hc (hd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn))
  simpa only [ord, one_nsmul] using addOrderOf_nsmul_eq_zero x

/-- The kernel of the chosen map on every test scheme is exactly the ideal torsion.
The complementary pair at each prime of the norm serves both inclusions. -/
theorem kernel_eq_idealTorsion_of_complementaryMaps {E : Type} [Field E] [NumberField E]
    {S : Scheme.{0}} {X Y : Over S} [AddObj X] [AddObj Y] [ModuleObj (𝓞 E) X] [ModuleObj (𝓞 E) Y]
    (f : X ⟶ Y) [IsLinear (R := 𝓞 E) f] (g : Y ⟶ X) [IsLinear (R := 𝓞 E) g]
    (I : Ideal (𝓞 E)) (hI : I ≠ ⊥) (fg : f ≫ g = (I.absNorm : 𝓞 E) • 𝟙 X)
    (comp : ∀ p ∈ I.absNorm.primeFactors, ∃ (Q : Ideal (𝓞 E)) (a : 𝓞 E)
      (u : Y ⟶ X) (_ : IsLinear (R := 𝓞 E) u) (v : X ⟶ Y) (_ : IsLinear (R := 𝓞 E) v),
      p.Coprime Q.absNorm ∧ a ≠ 0 ∧ I * Q = Ideal.span {a} ∧ f ≫ u = a • 𝟙 X ∧
        u ≫ v = (Q.absNorm : 𝓞 E) • 𝟙 Y) {T : Over S} (x : T ⟶ X) :
    x ≫ f = 0 ↔ x ∈ Submodule.torsionBySet (𝓞 E) _ I := by
  have norm_ne : I.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hI
  have action {A B : Over S} [AddObj A] [AddObj B] [ModuleObj (𝓞 E) A]
      (h : A ⟶ B) (j : B ⟶ A) (a : 𝓞 E) (hj : h ≫ j = a • 𝟙 A) (y : T ⟶ A) :
      (y ≫ h) ≫ j = a • y := by rw [Category.assoc, hj, ModuleObj.comp_smul, Category.comp_id]
  rw [Submodule.mem_torsionBySet_iff]
  constructor
  · intro hx c
    have zero_of_comp (j : Y ⟶ X) [IsLinear (R := 𝓞 E) j] (a : 𝓞 E)
        (hj : f ≫ j = a • 𝟙 X) : a • x = 0 := by
      rw [← action f j a hj x, hx, AddMonObj.zero_comp]
    apply eq_zero_of_local_annihilators norm_ne
    · rw [← Nat.cast_smul_eq_nsmul (R := 𝓞 E), smul_comm, zero_of_comp g _ fg, smul_zero]
    · intro p hp
      obtain ⟨Q, a, u, hu, v, hv, cop, _, prod, fu, _⟩ := comp p hp
      have mem := Ideal.mul_mem_mul c.property Q.absNorm_mem
      rw [prod, Ideal.mem_span_singleton] at mem
      obtain ⟨b, hb⟩ := mem
      refine ⟨Q.absNorm, cop, ?_⟩
      rw [← Nat.cast_smul_eq_nsmul (R := 𝓞 E), ← mul_smul, mul_comm, hb, mul_comm, mul_smul,
        zero_of_comp u a fu, smul_zero]
  · intro hx
    have killN := hx ⟨(I.absNorm : 𝓞 E), I.absNorm_mem⟩
    apply eq_zero_of_local_annihilators norm_ne
    · rw [← Nat.cast_smul_eq_nsmul (R := 𝓞 E), ← IsLinear.smul_comp, killN, AddMonObj.zero_comp]
    · intro p hp
      obtain ⟨Q, a, u, hu, v, hv, cop, _, prod, fu, uv⟩ := comp p hp
      have aI : a ∈ I := Ideal.mul_le_left (show a ∈ I * Q by
        rw [prod]; exact Ideal.subset_span (Set.mem_singleton _))
      have ha := hx ⟨a, aI⟩
      refine ⟨Q.absNorm, cop, ?_⟩
      rw [← Nat.cast_smul_eq_nsmul (R := 𝓞 E), ← action u v _ uv (x ≫ f), action f u a fu x,
        ha, AddMonObj.zero_comp]

/-- A Cartesian comparison of two order-linear group maps preserves the kernel
ideal on all test schemes, through the specified source and target charts. -/
theorem idealTorsion_of_baseChange {S T : Scheme.{0}} {b : S ⟶ T} {O : Type} [CommRing O]
    {X Y : Over T} [AddObj X] [AddObj Y] [ModuleObj O X] [ModuleObj O Y]
    {A B : Over S} [AddObj A] [AddObj B] [ModuleObj O A] [ModuleObj O B]
    {u : (Over.map b).obj A ⟶ X} {v : (Over.map b).obj B ⟶ Y}
    (hu : IsGroupBaseChange (R := O) b u) (hv : IsGroupBaseChange (R := O) b v)
    {f : X ⟶ Y} {g : A ⟶ B} (square : u ≫ f = (Over.map b).map g ≫ v)
    (I : Ideal O) (ker : ∀ {U : Over T} (x : U ⟶ X),
      x ≫ f = 0 ↔ x ∈ Submodule.torsionBySet O _ I) {U : Over S} (x : U ⟶ A) :
    x ≫ g = 0 ↔ x ∈ Submodule.torsionBySet O _ I := by
  have eqn : hv.pointEquiv (x ≫ g) = hu.pointEquiv x ≫ f := by
    change (Over.map b).map (x ≫ g) ≫ v = ((Over.map b).map x ≫ u) ≫ f
    rw [Functor.map_comp, Category.assoc, Category.assoc, square]
  rw [← hv.pointEquiv.injective.eq_iff, map_zero, eqn, ker]
  simp only [Submodule.mem_torsionBySet_iff]
  constructor
  · intro h a
    exact hu.pointEquiv.injective (by rw [map_smul, map_zero, h a])
  · intro h a
    rw [← map_smul, h a, map_zero]

/-- One geometric point generates the full ideal kernel. Its annihilator
recovers the specified ideal, including when the ideal is the unit ideal. -/
theorem exists_generator_of_idealKernel {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    (I : Ideal O) (e : Submodule.torsionBySet O M I ≃ₗ[O] O ⧸ I)
    (ker : M → Prop) (hker : ∀ y, ker y ↔ y ∈ Submodule.torsionBySet O M I) :
    ∃ z : M, ker z ∧ (∀ c : O, c • z = 0 ↔ c ∈ I) ∧
      ∀ y : M, ker y ↔ ∃ c : O, c • z = y := by
  let z := e.symm 1
  have coeff (c : O) : e (c • z) = Ideal.Quotient.mk I c := by
    rw [map_smul, show e z = 1 from e.apply_symm_apply 1, Algebra.smul_def, mul_one]
    rfl
  refine ⟨z.val, (hker _).mpr z.property, fun c ↦ ?_, fun y ↦ ?_⟩
  · have hz : c • z.val = 0 ↔ c • z = 0 := ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
    rw [hz, ← e.injective.eq_iff, map_zero, coeff, Ideal.Quotient.eq_zero_iff_mem]
  · constructor
    · intro hy
      let t : Submodule.torsionBySet O M I := ⟨y, (hker y).mp hy⟩
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (e t)
      exact ⟨c, congrArg Subtype.val (e.injective ((coeff c).trans hc))⟩
    · rintro ⟨c, rfl⟩
      exact (hker _).mpr ((Submodule.torsionBySet O M I).smul_mem c z.property)

end ERH.MarkedConjugateComparisonMaps
