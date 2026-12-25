import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AuxiliaryBinaryForms.WittVectorMemMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

noncomputable section
namespace Arithmetic.ChartVanishingPolynomial
namespace MapDomainAlgHomLocusTheory

section Lift
variable (p m : ℕ)

def elimInr_66 : elimInr (depInProof 3 (m + 1)) := ⟨(2, 0), Nat.succ_pos m⟩

def diteTrue (l : Fin 3) (v : elimInr (depInProof 3 (m + 1))) : ℕ :=
  if v.1.1 = l ∧ v.1.2 ≠ 0 then p ^ v.1.2 else 0

def lift : ProjectiveVarietiesCondition (depInProof 3 (m + 1)) →+ ProjectiveVarietiesCondition (depInProof 3 (m + 1)) :=
  AddMonoidHom.id _ + (Finsupp.singleAddHom (succPos m)).comp (Finsupp.weight (diteTrue p m 1)) +
    (Finsupp.singleAddHom (elimInr_66 m)).comp (Finsupp.weight (diteTrue p m 2))

theorem liftEqFinsupp (a : ProjectiveVarietiesCondition (depInProof 3 (m + 1))) :
    lift p m a = a + Finsupp.single (succPos m) (Finsupp.weight (diteTrue p m 1) a) +
      Finsupp.single (elimInr_66 m) (Finsupp.weight (diteTrue p m 2) a) := rfl

theorem succPosEqZero (l : Fin 3) : diteTrue p m l (succPos m) = 0 := by simp [diteTrue, succPos]

theorem elimInrEqZero (l : Fin 3) : diteTrue p m l (elimInr_66 m) = 0 := by
  simp [diteTrue, elimInr_66]

theorem succPosNeElimInr : succPos m ≠ elimInr_66 m := by
  intro h
  have := congrArg (fun v : elimInr (depInProof 3 (m + 1)) => v.1.1) h
  simp [succPos, elimInr_66] at this

theorem finsuppIdentity_57 (l : Fin 3) (a : ProjectiveVarietiesCondition (depInProof 3 (m + 1))) :
    Finsupp.weight (diteTrue p m l) (lift p m a) = Finsupp.weight (diteTrue p m l) a := by
  simp [liftEqFinsupp, Finsupp.weight_single, succPosEqZero, elimInrEqZero]

theorem injectiveGtCommute : Function.Injective (lift p m) := by
  refine Function.LeftInverse.injective (g := fun b => b -
    Finsupp.single (elimInr_66 m) (Finsupp.weight (diteTrue p m 2) b) -
      Finsupp.single (succPos m) (Finsupp.weight (diteTrue p m 1) b)) ?_
  intro a
  simp only [finsuppIdentity_57]
  rw [liftEqFinsupp, add_tsub_cancel_right, add_tsub_cancel_right]

variable (K : Type) [Field K]

def addMonoidAlgebraMapDomainAlgHom : idealMvPowerSeries K (depInProof 3 (m + 1)) →ₐ[K] idealMvPowerSeries K (depInProof 3 (m + 1)) :=
  AddMonoidAlgebra.mapDomainAlgHom K K (lift p m)

theorem monomialIdentity_27 (a : ProjectiveVarietiesCondition (depInProof 3 (m + 1))) (c : K) :
    addMonoidAlgebraMapDomainAlgHom p m K (monomial a c) = monomial (lift p m a) c :=
  AddMonoidAlgebra.mapDomain_single

theorem coeffIdentity_206 (F : idealMvPowerSeries K (depInProof 3 (m + 1))) (a : ProjectiveVarietiesCondition (depInProof 3 (m + 1))) :
    (addMonoidAlgebraMapDomainAlgHom p m K F).coeff (lift p m a) = F.coeff a := by
  induction F using MvPolynomial.induction_on' with
  | monomial b r =>
    rw [monomialIdentity_27, coeff_monomial, coeff_monomial]
    simp only [(injectiveGtCommute p m).eq_iff]
  | add F G hF hG => simp [hF, hG]

theorem succPosIdentity_2 (v : elimInr (depInProof 3 (m + 1))) : addMonoidAlgebraMapDomainAlgHom p m K (X v) =
    X v * X (succPos m) ^ diteTrue p m 1 v * X (elimInr_66 m) ^ diteTrue p m 2 v := by
  rw [X, monomialIdentity_27, liftEqFinsupp, Finsupp.weight_single, Finsupp.weight_single]
  simp only [smul_eq_mul, one_mul, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem aevalIdentityEqZero {ι : Type} (dep : ι → ℕ) (l : ι) (j : ℕ) :
    (aevalIdentity p dep K l).coeff j =
      (if h : j < dep l then X (σ := elimInr dep) ⟨(l, j), h⟩ else 0 : idealMvPowerSeries K dep) := rfl

end Lift

section Weight
variable (p m : ℕ)

theorem finsuppIdentity_80 {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → ℕ) (v0 : σ) (c : ℤ)
    (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ) - if v = v0 then c else 0) a =
      (Finsupp.weight w a : ℤ) - a v0 * c := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
  simp [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum]

def elimInr_65 : elimInr (depInProof 3 (m + 1)) → ℤ := fun v =>
  (diteTrue p m 1 v : ℤ) - if v = succPos m then 1 else 0

theorem elimInrEqPow_3 (v : elimInr (depInProof 3 (m + 1))) :
    elimInr_65 p m v =
      if v.1.1 = 1 then (if v.1.2 = 0 then -1 else (p : ℤ) ^ v.1.2) else 0 := by
  have hvImpl : v = succPos m ↔ v.1.1 = 1 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [elimInr_65, diteTrue, hvImpl]
  split_ifs <;> simp_all

theorem finsuppEqSuccPos (a : ProjectiveVarietiesCondition (depInProof 3 (m + 1))) :
    Finsupp.weight (elimInr_65 p m) (lift p m a) = -(a (succPos m) : ℤ) := by
  unfold elimInr_65
  rw [finsuppIdentity_80, finsuppIdentity_57, liftEqFinsupp]
  simp [(succPosNeElimInr m).symm]

def elimInr_35 : elimInr (depInProof 2 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

def natCastNonneg (e : ℕ) : elimInr (depInProof 2 (m + 1)) → ℤ := fun v =>
  ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ) - if v = elimInr_35 m then (e + 1 : ℤ) else 0

theorem powIdentity_216 (e : ℕ) (v : elimInr (depInProof 2 (m + 1))) :
    natCastNonneg p m e v =
      if v.1.1 = 0 then (if v.1.2 = 0 then -(e : ℤ) else (p : ℤ) ^ v.1.2) else 0 := by
  have hvImpl : v = elimInr_35 m ↔ v.1.1 = 0 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [natCastNonneg, hvImpl]
  split_ifs <;> simp_all

theorem finsuppEqElimInr_2 (e : ℕ) (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    Finsupp.weight (natCastNonneg p m e) a = (mapDomainEqDegree p a 0 : ℤ) - a (elimInr_35 m) * (e + 1) := by
  unfold natCastNonneg
  rw [finsuppIdentity_80]
  rfl

end Weight

section Locus
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

private theorem wittVectorIdentity_141 (l : Fin 3) (v : elimInr (depInProof 3 (m + 1)))
    (hvImpl : v = ⟨(l, 0), Nat.succ_pos m⟩)
    (hX : ∀ j (hj : j < m + 1), addMonoidAlgebraMapDomainAlgHom p m K (X (DepWittVectorTheory.elimInrDep_4 l j hj)) =
      X v ^ (if j = 0 then 0 else p ^ j) * X (DepWittVectorTheory.elimInrDep_4 l j hj)) :
    WittVector.map (addMonoidAlgebraMapDomainAlgHom p m K : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (depInProof 3 (m + 1)))
      (aevalIdentity p (depInProof 3 (m + 1)) K l) =
      WittVector.teichmuller p (X v) * WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 3 (m + 1)) K l).coeff := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVectorDegrees.wittVectorEqCoeff]
  simp only [aevalIdentityEqZero, WittVectorDegrees.wittVector_7, WittVector.coeff_mk]
  by_cases h : j < m + 1
  · simp only [h, dite_true, RingHom.coe_coe]
    refine (hX j h).trans ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · subst hvImpl
      simp [DepWittVectorTheory.elimInrDep_4]
    · simp [DepWittVectorTheory.elimInrDep_4, hj.ne']
  · simp [h, show j ≠ 0 by omega]

theorem wittVectorIdentity_85 :
    WittVector.map (addMonoidAlgebraMapDomainAlgHom p m K : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (depInProof 3 (m + 1)))
      (aevalIdentity p (depInProof 3 (m + 1)) K 1) =
      WittVector.teichmuller p (X (succPos m)) * WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 3 (m + 1)) K 1).coeff :=
  wittVectorIdentity_141 p m K 1 (succPos m) rfl fun j hj => by
    rw [succPosIdentity_2]
    split_ifs with h0 <;> simp [diteTrue, DepWittVectorTheory.elimInrDep_4, h0, succPos, mul_comm]

theorem wittVectorIdentity_133 :
    WittVector.map (addMonoidAlgebraMapDomainAlgHom p m K : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (depInProof 3 (m + 1)))
      (aevalIdentity p (depInProof 3 (m + 1)) K 2) =
      WittVector.teichmuller p (X (elimInr_66 m)) *
        WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 3 (m + 1)) K 2).coeff :=
  wittVectorIdentity_141 p m K 2 (elimInr_66 m) rfl fun j hj => by
    rw [succPosIdentity_2]
    split_ifs with h0 <;> simp [diteTrue, DepWittVectorTheory.elimInrDep_4, h0, elimInr_66, mul_comm]

def wittVector_94 (f : ℕ) : WittVector p (idealMvPowerSeries K (depInProof 3 (m + 1))) :=
  WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 3 (m + 1)) K 1).coeff *
    WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 3 (m + 1)) K 2).coeff ^ f

def succPosElimInr (e f : ℕ) (v : elimInr (depInProof 2 (m + 1))) : idealMvPowerSeries K (depInProof 3 (m + 1)) :=
  if v.1.1 = 0 then
    (if v.1.2 = 0 then X (succPos m) ^ e * X (elimInr_66 m) else (wittVector_94 p m K f).coeff v.1.2)
  else X ⟨(0, v.1.2), v.2⟩

theorem wittVectorEqOne_3 (f : ℕ) : (wittVector_94 p m K f).coeff 0 = 1 := by
  simp [wittVector_94, WittVector.mul_coeff_zero, WittVectorDegrees.ToIAddCoeffZeroTheory.coeffIdentity_24, WittVectorDegrees.wittVector_7]

theorem wittVectorIdentity_98 (e f : ℕ) :
    WittVector.truncate (m + 1) (WittVectorDegrees.wittVector_7 p fun i =>
      aeval (succPosElimInr p m K e f) ((aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff i)) =
      WittVector.truncate (m + 1) (wittVector_94 p m K f) := by
  refine DepWittVectorTheory.wittVectorIffCoeff.2 fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi0Impl
  · simp [WittVectorDegrees.wittVector_7, wittVectorEqOne_3]
  · simp only [WittVectorDegrees.wittVector_7, WittVector.coeff_mk, hi0Impl.ne', ite_false, aevalIdentityEqZero, hi, dite_true]
    refine (aeval_X _ _).trans ?_
    simp [succPosElimInr, hi0Impl.ne']

theorem wittVectorIdentity_131 [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    WittVector.truncate (m + 1) ((WittVector.teichmuller p (X (succPos m)) *
      WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 3 (m + 1)) K 1).coeff) ^ e *
        (WittVector.teichmuller p (X (elimInr_66 m)) *
          WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 3 (m + 1)) K 2).coeff)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (X (succPos m) ^ e * X (elimInr_66 m)) *
        wittVector_94 p m K f ^ e) := by
  set a := WittVector.truncate (m + 1)
    (WittVector.teichmuller p (X (succPos m) : idealMvPowerSeries K (depInProof 3 (m + 1))))
  set b := WittVector.truncate (m + 1)
    (WittVector.teichmuller p (X (elimInr_66 m) : idealMvPowerSeries K (depInProof 3 (m + 1))))
  set c := WittVector.truncate (m + 1) (WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 3 (m + 1)) K 1).coeff)
  set d := WittVector.truncate (m + 1) (WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 3 (m + 1)) K 2).coeff)
  have hcoeff : (WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 3 (m + 1)) K 2).coeff).coeff 0 = 1 := by
    simp [WittVectorDegrees.wittVector_7]
  have hpowImpl : d ^ (e * f) = d := by
    simp only [d, ← map_pow]
    rw [WittVectorDegrees.ToIAddCoeffZeroTheory.wittVectorIdentity_9 hcoeff, hef, ← WittVectorDegrees.ToIAddCoeffZeroTheory.wittVectorIdentity_9 hcoeff 1, pow_one]
  calc _ = a ^ e * b * c ^ e * d := by simp only [a, b, c, d, map_mul, map_pow]; ring
    _ = a ^ e * b * c ^ e * d ^ (e * f) := by rw [hpowImpl]
    _ = _ := by simp only [a, b, c, d, wittVector_94, map_mul, map_pow]; ring

private theorem coeffEqWittVector_6 {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (x : WittVector p R) (j : ℕ) :
    φ (x.coeff j) = (WittVector.map (φ : R →+* S) x).coeff j :=
  (WittVector.map_coeff _ _ _).symm

theorem supportMatrixEqAeval [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    (addMonoidAlgebraMapDomainAlgHom p m K).comp (ev K _ (supportMatrix p K m e)) =
      (aeval (succPosElimInr p m K e f)).comp (chartImpl p K m e) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [AlgHom.comp_apply, ev, chartImpl, supportMatrix, aeval_X]
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hjm : j < m + 1 := hj
  fin_cases l
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    have hzeroImpl : aeval (succPosElimInr p m K e f) ((aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff 0) =
        X (succPos m) ^ e * X (elimInr_66 m) := by
      simp only [aevalIdentityEqZero, show 0 < depInProof 2 (m + 1) 0 from Nat.succ_pos m, dite_true]
      refine (aeval_X _ _).trans ?_
      simp [succPosElimInr]
    rw [coeffEqWittVector_6, coeffEqWittVector_6, map_mul, map_pow, wittVectorIdentity_85, wittVectorIdentity_133, map_mul, map_pow,
      WittVector.map_teichmuller, WittVectorDegrees.wittVectorIdentity_36]
    refine DepWittVectorTheory.wittVectorIffCoeff.1 ?_ j hjm
    rw [wittVectorIdentity_131 p m K e f hef]
    simp only [RingHom.coe_coe, hzeroImpl, map_mul, map_pow, wittVectorIdentity_98]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, aevalIdentityEqZero,
      show j < depInProof 3 (m + 1) 0 from hjm, dite_true]
    refine (succPosIdentity_2 p m K _).trans (Eq.trans ?_ (aeval_X _ _).symm)
    simp [diteTrue, succPosElimInr]

theorem elimInrWittVector (f : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K (elimInr_65 p m)) 1 m (wittVector_94 p m K f) := by
  have hu : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K (elimInr_65 p m)) 1 m
      (WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 3 (m + 1)) K 1).coeff) := fun j _ =>
    wittVectorMemMvPolynomial (dep := depInProof 3 (m + 1)) 1 (c := fun j => 1 * (p : ℤ) ^ j) (by norm_num)
      (fun j hj hj0 => by rw [elimInrEqPow_3 p m ⟨(1, j), hj⟩]; simp [hj0.ne']) j
  have hu' : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K (elimInr_65 p m)) 0 m
      (WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 3 (m + 1)) K 2).coeff) := fun j _ =>
    wittVectorMemMvPolynomial (dep := depInProof 3 (m + 1)) 2 (c := fun j => 0 * (p : ℤ) ^ j) (by norm_num)
      (fun j hj _ => by rw [elimInrEqPow_3 p m ⟨(2, j), hj⟩]; simp) j
  exact (hu.mul (hu'.pow f)).of_eqImpl (by ring)

theorem elimInrMembership (e f : ℕ) (v : elimInr (depInProof 2 (m + 1))) :
    succPosElimInr p m K e f v ∈ (WittVectorDegrees.mvPolynomialInProof_14 K (elimInr_65 p m)).F (natCastNonneg p m e v) := by
  rw [powIdentity_216]
  by_cases h0 : v.1.1 = 0
  · by_cases hj : v.1.2 = 0
    · have h := (WittVectorDegrees.mvPolynomialInProof_14 K (elimInr_65 p m)).mul
        (WittVectorDegrees.MulCompatibleAddSubgroups.pow _ (WittVectorDegrees.mvPolynomialMembership_2 (R := K) (elimInr_65 p m) (succPos m)) e)
        (WittVectorDegrees.mvPolynomialMembership_2 (R := K) (elimInr_65 p m) (elimInr_66 m))
      convert h using 2
      · rw [elimInrEqPow_3 p m (succPos m), elimInrEqPow_3 p m (elimInr_66 m)]
        simp [h0, hj, succPos, elimInr_66]
      · simp [succPosElimInr, h0, hj]
    · convert elimInrWittVector p m K f v.1.2 (Nat.lt_succ_iff.mp v.2) using 2
      · simp [h0, hj]
      · simp [succPosElimInr, h0, hj]
  · convert WittVectorDegrees.mvPolynomialMembership_2 (R := K) (elimInr_65 p m)
      (⟨(0, v.1.2), v.2⟩ : elimInr (depInProof 3 (m + 1))) using 2
    · rw [elimInrEqPow_3 p m ⟨(0, v.1.2), v.2⟩]
      simp [h0]
    · simp [succPosElimInr, h0]

theorem presheafMemA (e f g : ℕ) (Q : idealMvPowerSeries K (depInProof 2 (m + 1))) (hQ : ChartSupportCondition p K m e g Q) :
    aeval (succPosElimInr p m K e f) (chartImpl p K m e Q) ∈
      (WittVectorDegrees.mvPolynomialInProof_14 K (elimInr_65 p m)).F (-(g : ℤ)) := by
  refine WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialLeSupport _ (WittVectorDegrees.monotoneMvPolynomial _) (fun c => ?_) (natCastNonneg p m e) _ _ _
    (fun v _ => elimInrMembership p m K e f v) (fun a ha => ?_)
  · simpa [MvPolynomial.algebraMap_eq] using WittVectorDegrees.mvPolynomialMembership (R := K) (elimInr_65 p m) c
  · have h := hQ a ha
    rw [finsuppEqElimInr_2, elimInr_35]
    zify at h
    linarith

end Locus

end MapDomainAlgHomLocusTheory

open MapDomainAlgHomLocusTheory in
theorem primeOut_4 : PrimeCharPCondition_126 := by
  intro p _ K _ _ m e g Q hpe hQ
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime e (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe).symm
  obtain ⟨f, -, hef⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hcop (pow_ne_zero _ hp.ne_zero)
  set F := ev K _ (supportMatrix p K m e) Q
  have hmem : addMonoidAlgebraMapDomainAlgHom p m K F ∈ (WittVectorDegrees.mvPolynomialInProof_14 K (elimInr_65 p m)).F (-(g : ℤ)) := by
    have h := AlgHom.congr_fun (supportMatrixEqAeval p m K e f hef) Q
    simp only [AlgHom.comp_apply] at h
    rw [h]
    exact presheafMemA p m K e f g Q hQ
  refine SigDepTheory.powDvdA_2 fun a ha => ?_
  have hlift : lift p m a ∈ (addMonoidAlgebraMapDomainAlgHom p m K F).support := by
    rwa [mem_support_iff, coeffIdentity_206, ← mem_support_iff]
  have finrankInProof_23 := WittVectorDegrees.mvPolynomialIffSupport.1 hmem _ hlift
  rw [finsuppEqSuccPos] at finrankInProof_23
  omega

end Arithmetic.ChartVanishingPolynomial
