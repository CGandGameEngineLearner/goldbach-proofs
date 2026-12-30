import AxisPeriodAgreement
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

theorem proper_under (w : Ramanujan.Place E) :
    w.val.comap (algebraMap F E) ≠ ⊤ := by
  intro h
  let i := (algebraMap F E).codRestrict w.val.toSubring
    (fun x => ValuationSubring.mem_comap.mp (h.symm ▸ ValuationSubring.mem_top x))
  let : Algebra F w.val := i.toAlgebra
  let : IsScalarTower F w.val E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let := w.property
  apply properDVR w.val
  apply top_unique
  intro x _
  exact (Subring.isIntegrallyClosed_iff (S := w.val)).mp inferInstance
    ((IsIntegral.of_finite F x).tower_top (A := w.val))

variable [Algebra.IsSeparable F E]

theorem fiber_integral (v : Ramanujan.Place F) (x : E)
    (h : ∀ w : Ramanujan.Place E, w.val.comap (algebraMap F E) = v.val → x ∈ w.val) :
    Algebra.trace F E x ∈ v.val := by
  let := v.property
  let : Algebra v.val E := ((algebraMap F E).comp (algebraMap v.val F)).toAlgebra
  let : IsScalarTower v.val F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let A := integralClosure v.val E
  let : IsDedekindDomain A := integralClosure.isDedekindDomain v.val F E
  let : IsFractionRing A E := IsIntegralClosure.isFractionRing_of_finite_extension v.val F E A
  have hi : IsIntegral v.val x := by
    change x ∈ A
    obtain ⟨y,hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := A) E x (fun P => by
      let w : Ramanujan.Place E := ⟨(P.valuation E).valuationSubring,inferInstance⟩
      change x ∈ w.val
      apply h w
      apply Eq.symm
      apply ValuationSubring.eq_of_le_of_ne_top _ _ (proper_under w)
      intro z hz
      let a : A := ⟨algebraMap F E z,isIntegral_algebraMap (x := (⟨z,hz⟩ : v.val))⟩
      exact P.valuation_le_one a)
    exact (show y.val = x from hy) ▸ y.property
  exact (Subring.isIntegrallyClosed_iff (S := v.val)).mp inferInstance (Algebra.isIntegral_trace hi)
