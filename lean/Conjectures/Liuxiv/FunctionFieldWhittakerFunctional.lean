import Conjectures.Liuxiv.FunctionFieldUnipotentPeriod
import Conjectures.Liuxiv.GeneralLinearAdelicCoordinates
import Conjectures.Liuxiv.FunctionFieldCharacterDivisor

/-!
# From an adelic Whittaker period to simultaneous local functionals

Liu, 2612.0205v1, pp. 62–63, Type A. Use one probability measure and
translate by one element of the special linear group, determined by
a half conductor divisor. The resulting linear form satisfies all the
normalized local transformation laws simultaneously. Its nonvanishing
is equivalent to the nonvanishing of an original period on some vector.
-/

noncomputable section
namespace Liuxiv.FunctionFieldWhittakerFunctional

open Matrix RestrictedProduct MeasureTheory
open FunctionFieldUnipotentPeriod AdelicWhittakerDatum FunctionFieldIdeleDivisor
open FunctionFieldAdeleDuality FunctionFieldCharacterDivisor FunctionFieldAdeleCocompact
open WhittakerPeriodRestriction UnitriangularWhittakerCharacter UnipotentPeriodAverage
open SpecialLinearRestrictedProduct SpecialLinearWhittakerDescent
open RestrictedProductFixedVectors WhittakerSphericalTransfer

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (n : ℕ)

abbrev G (k F : Type*) [Field k] [Field F] [Algebra k F] (n : ℕ) := General (O k F) (Fin n)

omit [Algebra (RatFunc k) F] in
instance gl_open :
    Fact (∀ v, IsOpen (integralGL (O k F) (Fin n) v : Set (GL (Fin n) (Fields k F v)))) :=
  ⟨GeneralLinearAdelicCoordinates.local_open (O k F) (fun v => v.localIntegers_open)⟩

def diagonal : GL (Fin n) F →* G k F n :=
  (GeneralLinearAdelicCoordinates.separate (O k F) (Fin n)).comp
    (GeneralLinearGroup.map (diagonalEmbedding h))

theorem diagonal_apply (g : GL (Fin n) F) (i j : Fin n) (v : GlobalFunctionFieldPlace k F) :
    (diagonal h n g v).val i j = algebraMap F v.localField (g.val i j) := rfl

theorem diagonal_injective : Function.Injective (diagonal h n) := by
  intro x y he
  apply Units.ext
  ext i j
  apply diagonalEmbedding_injective h
  apply RestrictedProduct.ext
  exact fun v => congrArg (fun z : G k F n => (z v).val i j) he

theorem rational_image (γ : N k F n) :
    γ ∈ rational h n ↔ ∃ a : upper n F, diagonal h n a.val = embed (O k F) n γ := by
  rw [principal_iff]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,RestrictedProduct.ext _ _ (fun v => Units.ext ?_)⟩
    exact Matrix.ext fun i j => ha i j v
  rintro ⟨a,ha⟩
  exact ⟨a,fun i j v => congrArg (fun z : G k F n => (z v).val i j) ha⟩

theorem unique_image (γ : N k F n) (hγ : γ ∈ rational h n) :
    ∃! a : upper n F, diagonal h n a.val = embed (O k F) n γ := by
  obtain ⟨a,ha⟩ := (rational_image h n γ).mp hγ
  exact ⟨a,ha,fun b hb => Subtype.ext (diagonal_injective h n (hb.trans ha.symm))⟩

variable (χ : AddChar (FunctionFieldAdeleRing k F) ℂ)
    (B : GlobalFunctionFieldPlace k F →₀ ℤ)
    (v : GlobalFunctionFieldPlace k F)

def factor : Ideles (O k F) := ideleGroupEquiv k F (lift h B)

def shift : G k F n := incl (integralGL (O k F) (Fin n)) (diagonalSL (O k F) n (factor h B))

theorem factor_apply : factor h B v = uniformizerAt h v ^ B v := lift_apply h v B

theorem shift_special :
    shift h n B ∈ (incl (integralGL (O k F) (Fin n))).range :=
  ⟨diagonalSL (O k F) n (factor h B),rfl⟩

variable [DecidableEq (GlobalFunctionFieldPlace k F)]

def additive : Multiplicative v.localField →* ℂˣ :=
  normalized (O k F) (unitsChar χ) v (factor h B)

def simpleCharacter : upper n v.localField →* ℂˣ :=
  principal n (additive h χ B v)

omit [Algebra (RatFunc k) F] in
theorem local_apply (z : v.localField) :
    (localChar (O k F) (unitsChar χ) v (Multiplicative.ofAdd z)).val = χ (atPlace v z) := by
  rw [localChar_apply,unitsChar_val]
  congr 1
  ext w
  by_cases he : w = v
  · subst w
    exact (single_eq_same _ _ _).trans (atPlace_same _ _).symm
  exact (single_eq_of_ne _ _ he).trans (atPlace_of_ne _ _ he).symm

theorem additive_apply (z : v.localField) :
    (additive h χ B v (Multiplicative.ofAdd z)).val =
      χ (atPlace v ((factor h B v ^ 2).inv * z)) := local_apply χ v _

theorem relation_at (z : v.localField) :
    χ (atPlace v z) =
      (additive h χ B v (Multiplicative.ofAdd ((factor h B v ^ 2).val * z))).val := by
  rw [additive_apply,← mul_assoc,Units.inv_val,one_mul]

variable (hd : conductor h χ (B+B))

include hd in
theorem additive_conductor (z : v.localField) :
    (∀ t ∈ v.localIntegers, additive h χ B v (Multiplicative.ofAdd (z*t)) = 1) ↔
      z ∈ v.localIntegers := by
  apply AdelicWhittakerDatum.conductor
  intro c
  unfold factor
  rw [← even_conductor h χ (B+B) B v hd rfl]
  exact forall_congr' fun t => forall_congr' fun _ => by
    rw [← Units.val_inj,local_apply,Units.val_one]

include hd in
theorem local_ne : localChar (O k F) (unitsChar χ) v ≠ 1 := by
  obtain ⟨z,hz⟩ := local_nontrivial h χ _ v hd
  intro he
  apply hz
  rw [← local_apply,he]
  rfl

include hd in
theorem simple_ne (hn : 2 ≤ n) : simpleCharacter h n χ B v ≠ 1 :=
  primitive_ne _ _ _ _ _ hn (local_ne h χ B v hd)

theorem simple_lc (hc : IsLocallyConstant χ) :
    IsLocallyConstant (simpleCharacter h n χ B v) :=
  principal_lc _ _ _ _ _ (unitsChar_lc χ hc)

theorem simple_apply (a : upper n v.localField) :
    (simpleCharacter h n χ B v a).val =
      χ (atPlace v ((factor h B v ^ 2).inv * simple a)) := additive_apply h χ B v _

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (G k F n) V) (e : V →ₗ[ℂ] ℂ)
    (hs : RestrictedProductFixedVectors.smooth π)
    (he : ∀ g : GL (Fin n) F, ∀ x, e (π (diagonal h n g) x) = e x)
    (hp : principalTrivial h χ) (hc : IsLocallyConstant χ)

omit [DecidableEq (GlobalFunctionFieldPlace k F)] in
include he in
theorem rational_evaluation (γ : N k F n) (hγ : γ ∈ rational h n) (x : V) :
    e (π (embed (O k F) n γ) x) = e x := by
  obtain ⟨a,ha⟩ := (rational_image h n γ).mp hγ
  rw [← ha,he]

omit [DecidableEq (GlobalFunctionFieldPlace k F)] in
include hs he hp hc in
theorem period_inputs :
    Data π e (rational h n) (embed (O k F) n) (principalChar n χ) :=
  ⟨hs,continuous_embed _ _,principalChar_lc n χ hc,
    FunctionFieldUnipotentPeriod.trivial h n χ hp,rational_evaluation h n π e he⟩

variable [MeasurableSpace (N k F n ⧸ rational h n)] [BorelSpace (N k F n ⧸ rational h n)]
    (μ : Measure (N k F n ⧸ rational h n))
    [IsProbabilityMeasure μ] [SMulInvariantMeasure (N k F n) (N k F n ⧸ rational h n) μ]

def coefficient (x : V) (g : G k F n) : ℂ :=
  period (rational h n) (embed (O k F) n) (principalChar n χ) (form π e x) μ g

def linearForm : V →ₗ[ℂ] ℂ := by
  have := FunctionFieldUnipotentPeriod.compact h n
  exact line π e (rational h n) _ _ (period_inputs h n χ π e hs he hp hc) μ (shift h n B)⁻¹

omit [DecidableEq (GlobalFunctionFieldPlace k F)] in
theorem linearForm_apply (x : V) :
    linearForm h n χ B π e hs he hp hc μ x = coefficient h n χ π e μ x (shift h n B)⁻¹ := rfl

omit [DecidableEq (GlobalFunctionFieldPlace k F)] in
theorem translate (x : V) (g : G k F n) :
    linearForm h n χ B π e hs he hp hc μ (π (shift h n B * g) x) =
      coefficient h n χ π e μ x g := by
  have := FunctionFieldUnipotentPeriod.compact h n
  unfold linearForm
  rw [translate_line,inv_mul_cancel_left]
  rfl

omit [DecidableEq (GlobalFunctionFieldPlace k F)] in
theorem nonzero :
    linearForm h n χ B π e hs he hp hc μ ≠ 0 ↔
      ∃ x g, coefficient h n χ π e μ x g ≠ 0 := by
  have := FunctionFieldUnipotentPeriod.compact h n
  exact nonzero_iff π e (rational h n) _ _ (period_inputs h n χ π e hs he hp hc) μ _

theorem every_local :
    WhittakerSphericalTransfer.functional
      (π.comp (mulSingleMonoidHom (integralGL (O k F) (Fin n)) v)) (upper n v.localField)
      (simpleCharacter h n χ B v) (linearForm h n χ B π e hs he hp hc μ) := by
  have := FunctionFieldUnipotentPeriod.compact h n
  exact local_functional (O k F) n (unitsChar χ) π e (rational h n)
    (period_inputs h n χ π e hs he hp hc) μ (factor h B) v

theorem local_value (a : upper n v.localField) (x : V) :
    linearForm h n χ B π e hs he hp hc μ
      (π (mulSingleMonoidHom (integralGL (O k F) (Fin n)) v a.val) x) =
    χ (atPlace v ((factor h B v ^ 2).inv * simple a)) *
      linearForm h n χ B π e hs he hp hc μ x := by
  rw [← simple_apply]
  exact every_local h n χ B v π e hs he hp hc μ a x

def restricted (x : V) : ℂ :=
  period (rational h n)
    (SpecialLinearRestrictedProduct.factor (integralGL (O k F) (Fin n))
      (embed (O k F) n) (embed_det (O k F) n)) (principalChar n χ)
    (cut (O k F) π e x) μ (diagonalSL (O k F) n (factor h B))⁻¹

omit [DecidableEq (GlobalFunctionFieldPlace k F)] in
theorem restricted_apply (x : V) :
    restricted h n χ B π e μ x = linearForm h n χ B π e hs he hp hc μ x := by
  unfold restricted
  rw [cut_period,map_inv]
  rfl

omit [DecidableEq (GlobalFunctionFieldPlace k F)] in
theorem cut_nonzero (x : V) (hx : linearForm h n χ B π e hs he hp hc μ x ≠ 0) :
    cut (O k F) π e x ≠ 0 := by
  have := FunctionFieldUnipotentPeriod.compact h n
  obtain ⟨a,ha⟩ := cut_witness (O k F) π e (embed (O k F) n) (embed_det (O k F) n)
    (principalChar n χ) (rational h n) μ (period_inputs h n χ π e hs he hp hc) x
    (diagonalSL (O k F) n (factor h B)) hx
  intro heq
  rw [heq] at ha
  exact ha rfl

omit [DecidableEq (GlobalFunctionFieldPlace k F)] in
include hs he hp hc in
theorem preserve (x : V) (g : G k F n) (hx : coefficient h n χ π e μ x g ≠ 0) :
    ∃ y, restricted h n χ B π e μ y = coefficient h n χ π e μ x g ∧ cut (O k F) π e y ≠ 0 := by
  refine ⟨π (shift h n B * g) x,?_,?_⟩
  · rw [restricted_apply h n χ B π e hs he hp hc,translate]
  apply cut_nonzero h n χ B π e hs he hp hc μ
  rwa [translate]

include hs he hp hc hd in
theorem simultaneous (hn : 2 ≤ n) (x : V) (g : G k F n)
    (hx : coefficient h n χ π e μ x g ≠ 0) :
    ∃ L : V →ₗ[ℂ] ℂ, L ≠ 0 ∧ L (π (shift h n B * g) x) = coefficient h n χ π e μ x g ∧
      ∀ w : GlobalFunctionFieldPlace k F, simpleCharacter h n χ B w ≠ 1 ∧
      IsLocallyConstant (simpleCharacter h n χ B w) ∧
      (∀ z, (∀ t ∈ w.localIntegers, additive h χ B w (Multiplicative.ofAdd (z*t)) = 1) ↔
        z ∈ w.localIntegers) ∧
      WhittakerSphericalTransfer.functional
        (π.comp (mulSingleMonoidHom (integralGL (O k F) (Fin n)) w)) (upper n w.localField)
        (simpleCharacter h n χ B w) L := by
  refine ⟨linearForm h n χ B π e hs he hp hc μ,?_,
    translate h n χ B π e hs he hp hc μ x g,fun w => ?_⟩
  · exact (nonzero h n χ B π e hs he hp hc μ).mpr ⟨x,g,hx⟩
  exact ⟨simple_ne h n χ B w hd hn,simple_lc h n χ B w hc,additive_conductor h χ B w hd,
    every_local h n χ B w π e hs he hp hc μ⟩

end Liuxiv.FunctionFieldWhittakerFunctional
