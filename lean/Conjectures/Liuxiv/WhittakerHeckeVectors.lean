import Conjectures.Liuxiv.WhittakerRadialDetection
import Conjectures.Liuxiv.GeneralLinearAdelicCoordinates
import Conjectures.Liuxiv.UnitriangularWhittakerCharacter

/-!
# Detection on integral fixed vectors

Liu, 2612.0205v1, pp. 62–63, Theorem 4.11 (Type A).
A finite sum over the right cosets of a double coset acts on the
fixed vectors of an arbitrary representation. Its matrix coefficients
are the integral Hecke operators. Irreducibility is used only to
find a nonzero translate. No dimension formula for the fixed space
or Satake parametrization is assumed.
-/

noncomputable section
namespace Liuxiv.WhittakerHeckeVectors
open Matrix LanglandsAutomorphic.GodementJacquetCS.Whittaker
open UnitriangularWhittakerCharacter hiding torus
open WhittakerRadialDetection RestrictedProductFixedVectors LocalFactorExtraction
open WhittakerSphericalTransfer

variable {F V : Type*} [Field F] [AddCommGroup V] [Module ℂ V]
    {n q : ℕ} {O : Subring F} {π : F} (hπ : π ≠ 0)
    {lift : Fin q → F} (R : Residues O π lift) (ψ : Multiplicative F →* ℂˣ)
    (ρ : Representation ℂ (GroupOf n F) V) (f : V →ₗ[ℂ] ℂ)

def value (x : F) : ℂ := ψ (Multiplicative.ofAdd x)

theorem integral_eq (O : Subring F) (n : ℕ) :
    (GeneralLinearGroup.map O.subtype : GL (Fin n) O →* GroupOf n F).range = compact O n := by
  ext g
  exact GeneralLinearAdelicCoordinates.integral_iff O g

theorem upper_iff (u : GroupOf n F) : u ∈ upper n F ↔ unipotent u := by
  constructor
  · intro hu
    exact ⟨hu.2,hu.1⟩
  · intro hu
    exact ⟨hu.2,hu.1⟩

theorem simple_eq (u : upper n F) : simple u = simpleSum u.val := rfl

theorem principal_eq (u : upper n F) : (principal n ψ u : ℂ) = value ψ (simpleSum u.val) :=
  rfl

def coefficient (x : V) (g : GroupOf n F) : ℂ := f (ρ g x)

def family (O : Subring F) : Set (GroupOf n F → ℂ) :=
  coefficient ρ f '' (invariants ρ (compact O n) : Set V)

theorem at_one (x : V) : coefficient ρ f x 1 = f x := by
  rw [coefficient,map_one]
  rfl

theorem spherical (hf : functional ρ (upper n F) (principal n ψ) f)
    (x : V) (hx : x ∈ invariants ρ (compact O n)) : Spherical O (value ψ) (coefficient ρ f x) := by
  constructor
  · intro g k hk
    have he : ρ k x = x := hx ⟨k,hk⟩
    rw [coefficient,coefficient,map_mul,mul_apply_eq_comp,he]
  · intro u g hu
    rw [coefficient,coefficient,map_mul,mul_apply_eq_comp]
    exact hf ⟨u,(upper_iff u).mpr hu⟩ (ρ g x)

theorem central (g : GroupOf n F) :
    Commute g (torus hπ (fun _ => -1)) := by
  apply Units.ext
  ext i j
  change (g.val * diagonal (fun _ : Fin n => π ^ (-1 : ℤ))) i j =
    (diagonal (fun _ : Fin n => π ^ (-1 : ℤ)) * g.val) i j
  rw [mul_diagonal,diagonal_mul,mul_comm]

theorem central_fixed (x : V) (hx : x ∈ invariants ρ (compact O n)) :
    ρ (torus hπ (fun _ => -1)) x ∈ invariants ρ (compact O n) := by
  intro k
  change ρ k.val (ρ _ x) = _
  rw [← mul_apply_eq_comp,← map_mul,(central hπ k.val).eq,map_mul,mul_apply_eq_comp,
    show ρ k.val x = x from hx k]

theorem back_coefficient (x : V) :
    back hπ (coefficient ρ f x) = coefficient ρ f (ρ (torus hπ (fun _ => -1)) x) := by
  funext g
  rw [back,coefficient,coefficient,map_mul,mul_apply_eq_comp]

theorem on_coset (x : V) (hx : x ∈ invariants ρ (compact O n)) {a b : GroupOf n F}
    (he : (QuotientGroup.mk a : GroupOf n F ⧸ compact O n) = QuotientGroup.mk b) :
    ρ a x = ρ b x := by
  have hh : ρ (a⁻¹ * b) x = x := hx ⟨_,QuotientGroup.eq.mp he⟩
  have h := congrArg (ρ a) hh
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left] at h
  exact h.symm

def sumVector (O : Subring F) (t : GroupOf n F) (x : V) : V :=
  ∑ᶠ z : Fiber O t, ρ z.val.out x

theorem sum_fixed (t : GroupOf n F) (ht : Fintype (Fiber O t))
    (x : V) (hx : x ∈ invariants ρ (compact O n)) :
    sumVector ρ O t x ∈ invariants ρ (compact O n) := by
  intro k
  change ρ k.val _ = _
  rw [sumVector,finsum_eq_sum_of_fintype,map_sum]
  have hi : Function.Injective (permuteFiber k.property t) := by
    intro a b h
    exact Subtype.ext (MulAction.injective k.val (congrArg Subtype.val h))
  apply Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp hi)
  intro z
  rw [← mul_apply_eq_comp,← map_mul]
  apply on_coset ρ x hx
  rw [QuotientGroup.out_eq']
  change k.val • (QuotientGroup.mk z.val.out : GroupOf n F ⧸ compact O n) = k.val • z.val
  rw [QuotientGroup.out_eq']

theorem operator_coefficient (t : GroupOf n F) (ht : Fintype (Fiber O t)) (x : V) :
    operator O t (coefficient ρ f x) = coefficient ρ f (sumVector ρ O t x) := by
  funext g
  rw [operator,finsum_eq_sum_of_fintype,coefficient,sumVector,finsum_eq_sum_of_fintype,
    map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [coefficient,map_mul,mul_apply_eq_comp]

theorem back_mem (W : GroupOf n F → ℂ) (hw : W ∈ family ρ f O) :
    back hπ W ∈ family ρ f O := by
  obtain ⟨x,hx,rfl⟩ := hw
  exact ⟨_,central_fixed hπ ρ x hx,(back_coefficient hπ ρ f x).symm⟩

theorem operator_mem (W : GroupOf n F → ℂ) (hw : W ∈ family ρ f O)
    (t : GroupOf n F) (ht : Fintype (Fiber O t)) : operator O t W ∈ family ρ f O := by
  obtain ⟨x,hx,rfl⟩ := hw
  exact ⟨_,sum_fixed ρ t ht x hx,(operator_coefficient ρ f t ht x).symm⟩

include R in
theorem step_mem (W : GroupOf n F → ℂ) (hw : W ∈ family ρ f O)
    (r : ℕ) (hr : r ≤ n) : step hπ O r W ∈ family ρ f O :=
  operator_mem ρ f W hw _ (Fintype.ofEquiv _ (Equiv.ofBijective _ (toFiber_bijective hπ R hr)))

include R in
theorem closed (hf : functional ρ (upper n F) (principal n ψ) f) :
    closedUnder hπ (value ψ) (family ρ f O) O := by
  intro W hw
  refine ⟨?_,back_mem hπ ρ f W hw,fun r _ hr => step_mem hπ R ρ f W hw r hr⟩
  obtain ⟨x,hx,rfl⟩ := hw
  exact spherical ψ ρ f hf x hx

theorem identifies (O : Subring F) :
    (∃ W ∈ family ρ f O, W 1 ≠ 0) ↔ ∃ x ∈ invariants ρ (compact O n), f x ≠ 0 := by
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
    exact ⟨x,hx,by rwa [at_one] at h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨_,⟨x,hx,rfl⟩,by rwa [at_one]⟩

variable (ht : ∀ x ∈ O, value ψ x = 1) (hd : ∃ b ∈ O, value ψ (b * π⁻¹) ≠ 1)
    (hdisc : discrete O π)

include hπ R ht hd hdisc in
theorem test_translate (hf : functional ρ (upper n F) (principal n ψ) f)
    (x : V) (hx : x ∈ invariants ρ (compact O n)) (g : GroupOf n F) (hg : f (ρ g x) ≠ 0) :
    ∃ y ∈ invariants ρ (compact O n), f y ≠ 0 := by
  apply (identifies ρ f O).mp
  exact detect hπ R (value ψ) ht hd _ hdisc (closed hπ R ψ ρ f hf)
    (coefficient ρ f x) ⟨x,hx,rfl⟩ (fun h => hg (congrFun h g))

include hπ R ht hd hdisc in
theorem detect_fixed [ρ.IsIrreducible] (hx : fixed ρ (compact O n)) :
    detects ρ (upper n F) (compact O n) (principal n ψ) := by
  intro L hL hne
  obtain ⟨x,hx,h⟩ := hx
  obtain ⟨g,hg⟩ := translates ρ L hne x hx
  exact test_translate hπ R ψ ρ L ht hd hdisc hL x (fun k => h _ k.property) g hg

include hπ R ht hd hdisc in
theorem detect_integral [ρ.IsIrreducible]
    (hx : fixed ρ (GeneralLinearGroup.map O.subtype).range) :
    detects ρ (upper n F) (GeneralLinearGroup.map O.subtype).range (principal n ψ) := by
  rw [integral_eq] at hx ⊢
  exact detect_fixed hπ R ψ ρ ht hd hdisc hx

include hπ R ht hd hdisc in
theorem fixed_iff_detects [ρ.IsIrreducible] (hf : functional ρ (upper n F) (principal n ψ) f)
    (hn : f ≠ 0) : fixed ρ (compact O n) ↔ detects ρ (upper n F) (compact O n) (principal n ψ) := by
  refine ⟨detect_fixed hπ R ψ ρ ht hd hdisc,?_⟩
  intro h
  obtain ⟨x,hx,he⟩ := h f hf hn
  exact ⟨x,fun h0 => he (by rw [h0,map_zero]),fun k hk => hx ⟨k,hk⟩⟩

include hπ R ht hd hdisc in
theorem prescribed [ρ.IsIrreducible] (hx : fixed ρ (compact O n))
    (hf : functional ρ (upper n F) (principal n ψ) f) (hn : f ≠ 0) (z : ℂ) :
    ∃ y ∈ invariants ρ (compact O n), f y = z := by
  obtain ⟨x,hx',he⟩ := detect_fixed hπ R ψ ρ ht hd hdisc hx f hf hn
  refine ⟨(z / f x) • x,Submodule.smul_mem _ _ hx',?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ z he]

end Liuxiv.WhittakerHeckeVectors
end
