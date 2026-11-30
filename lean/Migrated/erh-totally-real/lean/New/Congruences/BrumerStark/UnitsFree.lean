import New.Congruences.BrumerStark.RayClassDivisors
import Lib.General.Algebra.SubmoduleFreeOfPID
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Torsion-free groups of nonzero elements of a number field: characters lift to `ℤ`

For the odd-prime Brumer–Stark statement (node M5 of
`erh/designs/brumer-stark-dependency-map-erh-11.md`; Dasgupta–Kakde, *Ann. of Math.* 197 (2023),
§3.2, sequence (14)). The group `H_T^×` of elements congruent to `1` at `T` is torsion-free for the
sets `T` of the Brumer–Stark conjecture, and then it is a free abelian group (of infinite rank): it
is an extension of a group of principal divisors (a subgroup of the free group of divisors) by a
torsion-free group of units (a subgroup of the units modulo torsion, free by Dirichlet's theorem).
What is used later is the consequence for `Ext`:

* `New.BrumerStark.exists_int_lift_of_torsionFree`: every homomorphism from a torsion-free group
  of nonzero elements of a number field to `ℤ/n` lifts to `ℤ`.

Also: `divFull` (the divisor of a nonzero element), `unitsHom` (the units of the ring of integers
inside `H^×`), `mem_range_unitsHom` (an element with trivial divisor is a unit) and `kerToUnits`
(the elements of trivial divisor of a group mapping to `H^×`, as units; injective with the map).
-/

open IsDedekindDomain NumberField

namespace New.BrumerStark

variable (H : Type*) [Field H] [NumberField H]

/-- The divisor of a nonzero element. -/
noncomputable def divFull : Additive Hˣ →+ (HeightOneSpectrum (𝓞 H) →₀ ℤ) where
  toFun α := Finsupp.ofSupportFinite (fun w ↦ ordAt H w α) (finite_ordAt_ne_zero (Additive.toMul α))
  map_zero' := by
    ext w
    simp [Finsupp.ofSupportFinite_coe]
  map_add' α β := by
    ext w
    simp only [Finsupp.coe_add, Pi.add_apply]
    exact map_add (ordAt H w) _ _

/-- The units of the ring of integers as nonzero elements of the field. -/
noncomputable def unitsHom : (𝓞 H)ˣ →* Hˣ := Units.map (algebraMap (𝓞 H) H : 𝓞 H →* H)

variable {H}

lemma divFull_apply (α : Additive Hˣ) (w : HeightOneSpectrum (𝓞 H)) :
    divFull H α w = ordAt H w α := rfl

omit [NumberField H] in
lemma unitsHom_injective : Function.Injective (unitsHom H) :=
  Units.map_injective RingOfIntegers.coe_injective

/-- A nonzero element with trivial divisor is a unit of the ring of integers. -/
lemma mem_range_unitsHom (x : Hˣ) (hx : ∀ w, ordAt H w (Additive.ofMul x) = 0) :
    x ∈ (unitsHom H).range := by
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one H (x : H)
    fun w ↦ ((ordAt_eq_zero_iff w x).1 (hx w)).le
  have hx' : ∀ w, ordAt H w (Additive.ofMul x⁻¹) = 0 := fun w ↦ by
    rw [ofMul_inv, map_neg, hx w, neg_zero]
  obtain ⟨s, hs⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one H ((x⁻¹ : Hˣ) : H)
    fun w ↦ ((ordAt_eq_zero_iff w x⁻¹).1 (hx' w)).le
  have hrs : r * s = 1 := RingOfIntegers.coe_injective (by
    rw [map_mul, hr, hs, map_one, Units.mul_inv])
  have hsr : s * r = 1 := by rw [mul_comm, hrs]
  exact ⟨⟨r, s, hrs, hsr⟩, Units.ext hr⟩

/-- The elements of trivial divisor of a group `D` mapping to `H^×`, as units of the ring of
integers. -/
noncomputable def kerToUnits {D : Type*} [AddCommGroup D] (ι : D →+ Additive Hˣ) :
    ((divFull H).comp ι).ker →+ Additive (𝓞 H)ˣ :=
  (MonoidHom.toAdditive
      (MonoidHom.ofInjective (unitsHom_injective (H := H))).symm.toMonoidHom).comp
    (AddMonoidHom.mk' (fun d : ((divFull H).comp ι).ker ↦ Additive.ofMul
        (⟨Additive.toMul (ι d), mem_range_unitsHom _ fun w ↦
          DFunLike.congr_fun (AddMonoidHom.mem_ker.1 d.2) w⟩ : (unitsHom H).range))
      fun a b ↦ congrArg Additive.ofMul
        (Subtype.ext (congrArg Additive.toMul (map_add ι (a : D) (b : D)))))

lemma unitsHom_kerToUnits {D : Type*} [AddCommGroup D] (ι : D →+ Additive Hˣ)
    (d : ((divFull H).comp ι).ker) :
    unitsHom H (Additive.toMul (kerToUnits ι d)) = Additive.toMul (ι d) := by
  have h := (MonoidHom.ofInjective (unitsHom_injective (H := H))).apply_symm_apply
    ⟨Additive.toMul (ι d), mem_range_unitsHom _ fun w ↦
      DFunLike.congr_fun (AddMonoidHom.mem_ker.1 d.2) w⟩
  exact congrArg Subtype.val h

lemma kerToUnits_injective {D : Type*} [AddCommGroup D] (ι : D →+ Additive Hˣ)
    (hι : Function.Injective ι) : Function.Injective (kerToUnits ι) := by
  intro a b hab
  have h := unitsHom_kerToUnits ι a
  rw [hab, unitsHom_kerToUnits ι b] at h
  exact Subtype.ext (hι h.symm)

/-- **Characters of a torsion-free group of nonzero elements of a number field lift to `ℤ`.** -/
theorem exists_int_lift_of_torsionFree {D : Type*} [AddCommGroup D] (ι : D →+ Additive Hˣ)
    (hι : Function.Injective ι) (htf : ∀ (d : D) (m : ℕ), 0 < m → m • d = 0 → d = 0)
    {n : ℕ} [NeZero n] (χ : D →+ ZMod n) :
    ∃ ψ : D →+ ℤ, ∀ d : D, ((ψ d : ℤ) : ZMod n) = χ d := by
  let f : D →+ (HeightOneSpectrum (𝓞 H) →₀ ℤ) := (divFull H).comp ι
  refine exists_int_lift_of_ker_of_range f (fun χ' ↦ ?_) χ
  let g : f.ker →+ Additive ((𝓞 H)ˣ ⧸ NumberField.Units.torsion H) :=
    (MonoidHom.toAdditive (QuotientGroup.mk' (NumberField.Units.torsion H))).comp (kerToUnits ι)
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    have hu : Additive.toMul (kerToUnits ι d) ∈ NumberField.Units.torsion H :=
      (QuotientGroup.eq_one_iff _).1 hd
    obtain ⟨m, hm0, hm⟩ := isOfFinOrder_iff_pow_eq_one.1 ((CommGroup.mem_torsion _).1 hu)
    have h1 : Additive.toMul (ι d) ^ m = 1 := by
      rw [← unitsHom_kerToUnits ι d, ← map_pow, hm, map_one]
    have h3 : ι (m • (d : D)) = 0 := by
      rw [map_nsmul]
      exact h1
    exact Subtype.ext (htf d m hm0 (hι (h3.trans (map_zero ι).symm)))
  have hfree : Module.Free ℤ f.ker := Module.free_of_injective g.toIntLinearMap hg
  exact exists_int_lift_of_free χ'

end New.BrumerStark
