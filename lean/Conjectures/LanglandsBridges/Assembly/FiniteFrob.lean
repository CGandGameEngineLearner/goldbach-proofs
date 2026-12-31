import Conjectures.LanglandsBridges.Assembly.LocalExistence
import Conjectures.LanglandsBridges.Assembly.FinitePlaces
namespace DanusWeil.Places
open IsDedekindDomain
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
theorem exists_lift (v : Valuation (AlgebraicClosure F) Γ) (d : ℕ)
    (hq : ∀ x : F, v (algebraMap F _ x) ≤ 1 →
      v ((algebraMap F _ x)^(Fintype.card k ^ d) - algebraMap F _ x) < 1) :
    Nonempty (ArithmeticLift k F v d) := by
  obtain ⟨p,hp⟩ := CharP.exists k
  obtain ⟨l,hl,he⟩ := FiniteField.card k p
  have : Fact p.Prime := ⟨hl⟩
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap k F) p hl.ne_zero
  rw [he,← pow_mul] at hq
  obtain ⟨g,hg,hr⟩ := local_lift F v p (l*d) hq
  rw [pow_mul,← he] at hr
  exact ⟨⟨g,hg,hr⟩⟩

variable (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]
variable [Algebra k R] [Algebra.FiniteType k R]
attribute [local instance] Ideal.Quotient.field
noncomputable def residueDegree (i : HeightOneSpectrum R) := Module.finrank k (R ⧸ i.asIdeal)

theorem frob_ring (i : HeightOneSpectrum R) (x : R) :
    x^(Fintype.card k ^ residueDegree k R i) - x ∈ i.asIdeal := by
  have : Algebra.FiniteType k (R ⧸ i.asIdeal) := Algebra.FiniteType.trans (R := k) (S := R) (A := R ⧸ i.asIdeal) inferInstance inferInstance
  have : Module.Finite k (R ⧸ i.asIdeal) := finite_of_finite_type_of_isJacobsonRing k _
  have : Finite (R ⧸ i.asIdeal) := Module.finite_of_finite k
  let : Fintype (R ⧸ i.asIdeal) := Fintype.ofFinite _
  rw [← Ideal.Quotient.eq,map_pow,residueDegree,← Module.card_eq_pow_finrank,FiniteField.pow_card]

omit [Algebra k F] in
theorem frob_fraction (i : HeightOneSpectrum R) (x : F) (hx : i.valuation F x ≤ 1) :
    i.valuation F (x^(Fintype.card k ^ residueDegree k R i) - x) < 1 := by
  let q := Fintype.card k ^ residueDegree k R i
  let j := algebraMap R F
  let v := i.valuation F
  have small (a : R) : v ((j a)^q - j a) < 1 := by
    rw [← map_pow,← map_sub]
    exact (i.valuation_lt_one_iff_mem _).mpr (frob_ring k R i a)
  obtain ⟨a,b,hb⟩ := i.exists_primeCompl_mul_eq_of_integer x hx
  have hu : v (j b.val) = 1 := i.valuation_eq_one_iff_notMem.mpr b.property
  have e : (x^q - x)*(j b.val)^q = ((j a)^q - j a) - x*((j b.val)^q - j b.val) := by
    change x * j b.val = j a at hb
    rw [← hb,mul_pow]
    ring
  have h : v ((x^q - x)*(j b.val)^q) < 1 := by
    rw [e]
    apply v.map_sub_lt (small _)
    rw [map_mul]
    exact (mul_le_of_le_one_left' hx).trans_lt (small _)
  rwa [map_mul,map_pow,hu,one_pow,mul_one] at h
theorem finite_lift (i : HeightOneSpectrum R) :
    Nonempty (ArithmeticLift k F (above F R i).valuation (residueDegree k R i)) := by
  apply exists_lift
  let v := (above F R i).valuation
  let j := algebraMap F (AlgebraicClosure F)
  have hh : (v.comap j).IsEquiv (i.valuation F) := by
    apply Valuation.isEquiv_iff_val_le_one.mpr
    intro x
    rw [Valuation.comap_apply,ValuationSubring.valuation_le_one_iff]
    exact (Classical.choose_spec (extend_place F (i.valuation F).valuationSubring) x).trans
      ((i.valuation F).mem_valuationSubring_iff _)
  intro x hx
  rw [← map_pow,← map_sub]
  exact hh.lt_one_iff_lt_one.mpr (frob_fraction k F R i x (Valuation.isEquiv_iff_val_le_one.mp hh |>.mp hx))
#print axioms finite_lift
end DanusWeil.Places
