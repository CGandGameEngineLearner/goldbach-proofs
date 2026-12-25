import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.SubmoduleSpan
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.GrpOverMemSubmoduleDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.SubSubMonomialOneHom

section

noncomputable section

namespace ExplicitBounds.DepRelTheory

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ExplicitBounds.DepFactTheory
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section erwInProof

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ}

private theorem wittVector_34 (c : ℤ) : WittVectorDegrees.AnalyticAtCondition Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using WittVectorDegrees.AnalyticAtCondition.aevalIff
  | succ i ih => push_cast; exact ih.add WittVectorDegrees.AnalyticAtCondition.ackMembership
  | pred i ih => simpa [sub_eq_add_neg] using ih.add WittVectorDegrees.AnalyticAtCondition.ackMembership.existsCharZeroIsAlgClosed

private theorem cardMembership_6 {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, WittVectorDegrees.AnalyticAtCondition Φ (γ i) m (c i)) : WittVectorDegrees.AnalyticAtCondition Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using WittVectorDegrees.AnalyticAtCondition.ackMembership
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem totalDegreeAeval (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ}
    (he : 0 ≤ e) (hU : ∀ s, WittVectorDegrees.AnalyticAtCondition Φ e m (U s)) (f : MvPolynomial σ ℤ) :
    WittVectorDegrees.AnalyticAtCondition Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  rw [show aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]]
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun a ha => ?_
  rw [aeval_monomial]
  have h1 : WittVectorDegrees.AnalyticAtCondition Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) :=
    cardMembership_6 _ fun n _ => (hU n).pow (a n)
  have h2 := (wittVector_34 (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : ∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  exact WittVectorDegrees.AnalyticAtCondition.mono hm (by simpa [algebraMap_int_eq, Finsupp.prod] using h2) h3

end erwInProof

private theorem mvPolynomialIdentity_7 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f :=
  AlgHom.congr_fun (comp_aeval g φ.toIntAlgHom) f

section Points

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

private def aevalIdentityArithmetic : Pt p (Arithmetic.modularFormCard.LtImpl r) (idealMvPowerSeries K (arithmeticInProof_62 r m)) := fun y =>
  if y = Arithmetic.modularFormCard.LtImpl.aevalEqCoeff then
    aevalIdentity p (arithmeticInProof_62 r m) K Arithmetic.modularFormCard.LtImpl.aevalEqCoeff + aeval (aevalIdentity p (arithmeticInProof_62 r m) K) (mvPolynomialArithmetic_2
            r)
  else if y = Arithmetic.modularFormCard.LtImpl.b0Impl then
    aevalIdentity p (arithmeticInProof_62 r m) K Arithmetic.modularFormCard.LtImpl.b0Impl + aeval (aevalIdentity p (arithmeticInProof_62 r m) K) (mvPolynomialArithmetic_3
            r)
  else aevalIdentity p (arithmeticInProof_62 r m) K y

private def arithmeticInProof_264 : Pt p (Arithmetic.modularFormCard.LtImpl r) (idealMvPowerSeries K (arithmeticInProof_62 r m)) := fun y =>
  if y = Arithmetic.modularFormCard.LtImpl.aevalEqCoeff then
    aevalIdentity p (arithmeticInProof_62 r m) K Arithmetic.modularFormCard.LtImpl.aevalEqCoeff - aeval (aevalIdentity p (arithmeticInProof_62 r m) K) (mvPolynomialArithmetic_2
            r)
  else if y = Arithmetic.modularFormCard.LtImpl.b0Impl then
    aevalIdentity p (arithmeticInProof_62 r m) K Arithmetic.modularFormCard.LtImpl.b0Impl - aeval (aevalIdentity p (arithmeticInProof_62 r m) K) (mvPolynomialArithmetic_3
            r)
  else aevalIdentity p (arithmeticInProof_62 r m) K y

private theorem isoLinIdentity_2 :
    isoLin p K r m = ev (p := p) K (arithmeticInProof_62 r m) (aevalIdentityArithmetic p K r m) := rfl

private theorem arithmeticEq_29 :
    arithmeticInProof_141 p K r m = ev (p := p) K (arithmeticInProof_62 r m) (arithmeticInProof_264 p K r m) := rfl

end Points

private theorem relEqZero_3 (r : ℕ) : Arithmetic.modularFormCard.rel r 0 = X Arithmetic.modularFormCard.LtImpl.aevalEqCoeff - mvPolynomialArithmetic_2 r := rfl

private theorem relEqENNReal_3 (r : ℕ) : Arithmetic.modularFormCard.rel r 1 = X Arithmetic.modularFormCard.LtImpl.b0Impl - mvPolynomialArithmetic_3 r := rfl

private theorem aevalIdentity_511 {r : ℕ} {A : Type} [CommRing A] {f f' : Arithmetic.modularFormCard.LtImpl r → A}
    (h : ∀ y, y ≠ Arithmetic.modularFormCard.LtImpl.aevalEqCoeff → y ≠ Arithmetic.modularFormCard.LtImpl.b0Impl → f y = f' y) :
    aeval f (mvPolynomialArithmetic_2 r) = aeval f' (mvPolynomialArithmetic_2 r) ∧
      aeval f (mvPolynomialArithmetic_3 r) = aeval f' (mvPolynomialArithmetic_3 r) := by
  have hu : ∀ v j, f (Arithmetic.modularFormCard.LtImpl.u v j) = f' (Arithmetic.modularFormCard.LtImpl.u v j) :=
      fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (Arithmetic.modularFormCard.LtImpl.q i) = f' (Arithmetic.modularFormCard.LtImpl.q i) :=
      fun i => h _ (by simp) (by simp)
  have halImpl : f Arithmetic.modularFormCard.LtImpl.coeffGt = f' Arithmetic.modularFormCard.LtImpl.coeffGt := h _ (by simp) (by simp)
  have hbe : f Arithmetic.modularFormCard.LtImpl.equivPerm_2 = f' Arithmetic.modularFormCard.LtImpl.equivPerm_2 := h _ (by simp) (by simp)
  constructor <;> simp [mvPolynomialArithmetic_2, mvPolynomialArithmetic_3, Arithmetic.modularFormCard.finrankEqSubmodule, map_prod, hu, hq, halImpl, hbe]

section Points

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private theorem aevalIdentityIdentity_126 {y : Arithmetic.modularFormCard.LtImpl r} (ha : y ≠ Arithmetic.modularFormCard.LtImpl.aevalEqCoeff) (hb : y ≠
    Arithmetic.modularFormCard.LtImpl.b0Impl) :
    aevalIdentityArithmetic p K r m y = aevalIdentity p (arithmeticInProof_62 r m) K y ∧
      arithmeticInProof_264 p K r m y = aevalIdentity p (arithmeticInProof_62 r m) K y := by
  simp [aevalIdentityArithmetic, arithmeticInProof_264, ha, hb]

private theorem arithmeticEqPlaceCarrier :
    arithmeticInProof_264 p K r m Arithmetic.modularFormCard.LtImpl.aevalEqCoeff = placeCarrier p K r m 0 := by
  simp [arithmeticInProof_264, placeCarrier, relEqZero_3, map_sub]

private theorem arithmeticEqPlaceCarrier_2 :
    arithmeticInProof_264 p K r m Arithmetic.modularFormCard.LtImpl.b0Impl = placeCarrier p K r m 1 := by
  simp [arithmeticInProof_264, placeCarrier, relEqENNReal_3, map_sub]

end Points

theorem subfieldEqQ (p : ℕ) [Fact p.Prime] (r m : ℕ) (Q : idealMvPowerSeries (PrimeFieldClosure p) (arithmeticInProof_62 r m)) :
    arithmeticInProof_141 p (PrimeFieldClosure p) r m (isoLin p (PrimeFieldClosure p) r m Q) = Q := by
  set K := PrimeFieldClosure p
  set φ : idealMvPowerSeries K (arithmeticInProof_62 r m) →+* idealMvPowerSeries K (arithmeticInProof_62 r m) := (arithmeticInProof_141 p K r m).toRingHom
  set U := aevalIdentity p (arithmeticInProof_62 r m) K
  set z := arithmeticInProof_264 p K r m
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (z l) := wittVectorIdentity_2 (K := K) z
  have hR : ∀ R : MvPolynomial (Arithmetic.modularFormCard.LtImpl r) ℤ, aeval z R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) =
        WittVector.truncate (m + 1) (aeval U R) := by
    intro R toExtInProof_20
    rw [mvPolynomialIdentity_7, mvPolynomialIdentity_7 (WittVector.truncate (m + 1))]
    simp only [hT]
    rw [← mvPolynomialIdentity_7 (WittVector.truncate (m + 1)) z R, toExtInProof_20]
  have hc := aevalIdentity_511 (f := z) (f' := U) fun y ha hb =>
    (aevalIdentityIdentity_126 ha hb).2
  have h : ∀ l, WittVector.truncate (arithmeticInProof_62 r m l) (Pt.map φ (aevalIdentityArithmetic p K r m) l) =
      WittVector.truncate (arithmeticInProof_62 r m l) (U l) := by
    intro l
    change WittVector.truncate (m + 1) (WittVector.map φ (aevalIdentityArithmetic p K r m l)) = _
    by_cases ha : l = Arithmetic.modularFormCard.LtImpl.aevalEqCoeff
    · subst ha
      rw [show aevalIdentityArithmetic p K r m Arithmetic.modularFormCard.LtImpl.aevalEqCoeff = U Arithmetic.modularFormCard.LtImpl.aevalEqCoeff + aeval U
          (mvPolynomialArithmetic_2 r) by simp [aevalIdentityArithmetic, U],
        map_add, map_add, hR _ hc.1, hT,
        show z Arithmetic.modularFormCard.LtImpl.aevalEqCoeff = U Arithmetic.modularFormCard.LtImpl.aevalEqCoeff - aeval U (mvPolynomialArithmetic_2 r)
            by simp [z, arithmeticInProof_264, U],
        map_sub, sub_add_cancel]
    by_cases hb : l = Arithmetic.modularFormCard.LtImpl.b0Impl
    · subst hb
      rw [show aevalIdentityArithmetic p K r m Arithmetic.modularFormCard.LtImpl.b0Impl = U Arithmetic.modularFormCard.LtImpl.b0Impl + aeval U
          (mvPolynomialArithmetic_3 r) by
          simp [aevalIdentityArithmetic, U],
        map_add, map_add, hR _ hc.2, hT,
        show z Arithmetic.modularFormCard.LtImpl.b0Impl = U Arithmetic.modularFormCard.LtImpl.b0Impl - aeval U (mvPolynomialArithmetic_3 r)
            by simp [z, arithmeticInProof_264, U],
        map_sub, sub_add_cancel]
    rw [(aevalIdentityIdentity_126 ha hb).1, hT]
    exact congrArg _ (aevalIdentityIdentity_126 ha hb).2
  calc arithmeticInProof_141 p K r m (isoLin p K r m Q)
      = ev K (arithmeticInProof_62 r m) (Pt.map φ (aevalIdentityArithmetic p K r m)) Q := by
        rw [isoLinIdentity_2]; exact subfieldIdentity _ _ _
    _ = ev K (arithmeticInProof_62 r m) U Q := by rw [evalIdentity_5 h]
    _ = Q := depEqQ Q

theorem subfieldEqPlaceCarrier_2 (p : ℕ) [Fact p.Prime] (r m j : ℕ) (hj : j < m + 1) :
    arithmeticInProof_141 p (PrimeFieldClosure p) r m (X ⟨(Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, j), hj⟩) = (placeCarrier p _ r m 0).coeff
        j := by
  refine (depEqCoeff (p := p) (K := PrimeFieldClosure p) (dep := arithmeticInProof_62 r m) _ ⟨(Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, j),
      hj⟩).trans ?_
  change (arithmeticInProof_264 p (PrimeFieldClosure p) r m Arithmetic.modularFormCard.LtImpl.aevalEqCoeff).coeff j = _
  rw [arithmeticEqPlaceCarrier]

theorem subfieldEqPlaceCarrier (p : ℕ) [Fact p.Prime] (r m j : ℕ) (hj : j < m + 1) :
    arithmeticInProof_141 p (PrimeFieldClosure p) r m (X ⟨(Arithmetic.modularFormCard.LtImpl.b0Impl, j), hj⟩) = (placeCarrier p _ r m 1).coeff
        j := by
  refine (depEqCoeff (p := p) (K := PrimeFieldClosure p) (dep := arithmeticInProof_62 r m) _ ⟨(Arithmetic.modularFormCard.LtImpl.b0Impl, j),
      hj⟩).trans ?_
  change (arithmeticInProof_264 p (PrimeFieldClosure p) r m Arithmetic.modularFormCard.LtImpl.b0Impl).coeff j = _
  rw [arithmeticEqPlaceCarrier_2]

theorem subfieldIdentity_26 (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : Arithmetic.modularFormCard.LtImpl r) (j : ℕ) (hj : j <
    m + 1)
    (ha : y ≠ Arithmetic.modularFormCard.LtImpl.aevalEqCoeff) (hb : y ≠ Arithmetic.modularFormCard.LtImpl.b0Impl) :
    arithmeticInProof_141 p (PrimeFieldClosure p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  refine (depEqCoeff (p := p) (K := PrimeFieldClosure p) (dep := arithmeticInProof_62 r m) _ ⟨(y, j), hj⟩).trans ?_
  change (arithmeticInProof_264 p (PrimeFieldClosure p) r m y).coeff j = _
  rw [(aevalIdentityIdentity_126 ha hb).2]
  exact DepWittVectorTheory.aevalIdentityIdentity (p := p) (K := PrimeFieldClosure p) (dep := arithmeticInProof_62 r m) (l := y) hj

section Degrees

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private theorem submoduleDepOut {T : Finset (Arithmetic.modularFormCard.LtImpl r)} {g : Arithmetic.modularFormCard.LtImpl r → ℕ}
    {z : Pt p (Arithmetic.modularFormCard.LtImpl r) (idealMvPowerSeries K (arithmeticInProof_62 r m))}
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) K (m + 1) T) (g l) m (z l))
    {A : idealMvPowerSeries K (arithmeticInProof_62 r m)} {γ : ℝ}
    (hA : A ∈ submoduleDep p (arithmeticInProof_62 r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (arithmeticInProof_62 r m) z A ∈ submoduleDep p (arithmeticInProof_62 r m) K (valuationLtOne_2 T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := depMembership_7 (Q := A) (depInProof_4 p (arithmeticInProof_62 r m) K (m + 1) T)
    SigDepTheory.monotoneDep SigDepTheory.algebraMapMemDep (z := z) (g := fun l => (g l : ℤ))
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋)
    fun a ha => by
      have h2 := depIffSupport.1 hA a ha
      rw [depIdentity] at h2
      have e : ∑ l, (g l : ℝ) * ((mapDomainEqDegree p a l : ℝ) * p / (p : ℝ) ^ (arithmeticInProof_62 r m l)) =
          (∑ l, (g l : ℝ) * (mapDomainEqDegree p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  refine depIffSupport.2 fun a ha =>
    (depIffSupport.1 (SigDepTheory.qMemSubmoduleDep_4 (fun _ => le_rfl) h1) a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

private theorem univGt (T : Finset (Arithmetic.modularFormCard.LtImpl r)) (l : Arithmetic.modularFormCard.LtImpl r) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) K (m + 1) T) (if l ∈ T then 1 else 0) m
      (aevalIdentity p (arithmeticInProof_62 r m) K l) :=
  (depMembership_3 (p := p) (K := K) T l m).of_eqImpl (by split_ifs <;> simp)

private theorem depUniv_4 (l : Arithmetic.modularFormCard.LtImpl r) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) K (m + 1) Finset.univ) 1 m
      (aevalIdentity p (arithmeticInProof_62 r m) K l) := by
  simpa using univGt (p := p) (K := K) (m := m) Finset.univ l

private theorem depUniv_9 (f : MvPolynomial (Arithmetic.modularFormCard.LtImpl r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c)
    :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) K (m + 1) Finset.univ) c m
      (aeval (aevalIdentity p (arithmeticInProof_62 r m) K) f) :=
  (totalDegreeAeval SigDepTheory.monotoneDep zero_le_one depUniv_4 f).mono
    SigDepTheory.monotoneDep (by rw [mul_one]; exact_mod_cast hf)

private theorem totalDegreeBound_58 (hr : 2 ≤ r) :
    (mvPolynomialArithmetic_2 r).totalDegree ≤ 6 * r ^ 4 ∧ (mvPolynomialArithmetic_3 r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have := Nat.one_le_pow 4 r (by omega); omega
  have hX (y : Arithmetic.modularFormCard.LtImpl r) := (totalDegree_X (R := ℤ) y).trans_le h1
  constructor
  · rw [show mvPolynomialArithmetic_2 r = X Arithmetic.modularFormCard.LtImpl.aevalEqCoeff - Arithmetic.modularFormCard.rel r 0 by rw [relEqZero_3]; ring]
    exact (totalDegree_sub _ _).trans (max_le (hX _) (arithmeticRel hr 0).1)
  · rw [show mvPolynomialArithmetic_3 r = X Arithmetic.modularFormCard.LtImpl.b0Impl - Arithmetic.modularFormCard.rel r 1 by rw [relEqENNReal_3]; ring]
    exact (totalDegree_sub _ _).trans (max_le (hX _) (arithmeticRel hr 1).1)

end Degrees

theorem subfieldMemSubmoduleDep_14 (p : ℕ) [Fact p.Prime] (r m : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (Q : idealMvPowerSeries (PrimeFieldClosure p) (arithmeticInProof_62 r m)) (hQ : Q ∈ submoduleDep p (arithmeticInProof_62 r m) _ 1 x) :
    arithmeticInProof_141 p (PrimeFieldClosure p) r m Q ∈ submoduleDep p (arithmeticInProof_62 r m) _ 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    exact_mod_cast (show 1 ≤ 6 * r ^ 4 by have := Nat.one_le_pow 4 r (by omega); omega)
  have hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) (PrimeFieldClosure p) (m + 1) Finset.univ)
      ((6 * r ^ 4 : ℕ) : ℤ) m (arithmeticInProof_264 p (PrimeFieldClosure p) r m l) := by
    intro l
    by_cases ha : l = Arithmetic.modularFormCard.LtImpl.aevalEqCoeff
    · subst ha; rw [arithmeticEqPlaceCarrier]; exact depUniv_9 _ (arithmeticRel hr 0).1
    by_cases hb : l = Arithmetic.modularFormCard.LtImpl.b0Impl
    · subst hb; rw [arithmeticEqPlaceCarrier_2]; exact depUniv_9 _ (arithmeticRel hr 1).1
    rw [(aevalIdentityIdentity_126 ha hb).2]
    exact depUniv_4 l |>.mono SigDepTheory.monotoneDep h1
  have := SigDepTheory.depMemSubmoduleDep (fun _ => le_rfl) hz hQ
  rw [arithmeticEq_29]
  convert this using 2
  push_cast; ring

theorem isoLinMemSubmoduleDep (p : ℕ) [Fact p.Prime] (r m : ℕ) (hr : 2 ≤ r) (x y : ℝ)
    (Q : idealMvPowerSeries (PrimeFieldClosure p) (arithmeticInProof_62 r m)) (hy : 0 ≤ y) (hx : Q ∈ submoduleDep p (arithmeticInProof_62 r m) _ 1 x)
    (hQ : Q ∈ submoduleDep p (arithmeticInProof_62 r m) _ (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl}) y) :
    isoLin p (PrimeFieldClosure p) r m Q ∈ submoduleDep p (arithmeticInProof_62 r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      isoLin p (PrimeFieldClosure p) r m Q ∈ submoduleDep p (arithmeticInProof_62 r m) _ (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff,
          Arithmetic.modularFormCard.LtImpl.b0Impl}) y := by
  set K := PrimeFieldClosure p
  set T : Finset (Arithmetic.modularFormCard.LtImpl r) := {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl}
  set U := aevalIdentity p (arithmeticInProof_62 r m) K
  set z := aevalIdentityArithmetic p K r m
  obtain ⟨hA, hB⟩ := totalDegreeBound_58 hr
  rw [isoLinIdentity_2]
  constructor
  ·
    set g : Arithmetic.modularFormCard.LtImpl r → ℕ := fun l => if l ∈ T then 1 + 6 * r ^ 4 else 1
    have hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) K (m + 1) Finset.univ) (g l) m (z l) := by
      intro l
      have hU := depUniv_4 (p := p) (K := K) (m := m) l
      by_cases ha : l = Arithmetic.modularFormCard.LtImpl.aevalEqCoeff
      · subst ha
        simp only [g, z, aevalIdentityArithmetic, T, Finset.mem_insert_self, ↓reduceIte]
        push_cast
        exact (hU.mono SigDepTheory.monotoneDep (by simp)).add
          ((depUniv_9 _ hA).mono SigDepTheory.monotoneDep (by simp))
      by_cases hb : l = Arithmetic.modularFormCard.LtImpl.b0Impl
      · subst hb
        simp only [g, z, aevalIdentityArithmetic, T, ha, Finset.mem_insert, Finset.mem_singleton, or_true,
          ↓reduceIte]
        push_cast
        exact (hU.mono SigDepTheory.monotoneDep (by simp)).add
          ((depUniv_9 _ hB).mono SigDepTheory.monotoneDep (by simp))
      simpa [g, z, T, ha, hb, (aevalIdentityIdentity_126 ha hb).1] using hU
    have hg : Q ∈ submoduleDep p (arithmeticInProof_62 r m) K (fun l => (g l : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine depIffSupport.2 fun a ha => ?_
      have e : asIdealEqP p (fun l => (g l : ℝ)) a = asIdealEqP p 1 a + 6 * (r : ℝ) ^ 4 * asIdealEqP p (valuationLtOne_2 T) a := by
        rw [depIdentity, depIdentity, depIdentity, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ T
        · simp [g, valuationLtOne_2, hl]; ring
        · simp [g, valuationLtOne_2, hl]
      rw [e]
      have := depIffSupport.1 hx a ha
      have := depIffSupport.1 hQ a ha
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    simpa [SigDepTheory.univEqOne] using submoduleDepOut hz hg
  ·
    set U' : Arithmetic.modularFormCard.LtImpl r → WittVector p (idealMvPowerSeries K (arithmeticInProof_62 r m)) :=
        fun s => if s ∈ T then 0 else U s
    have hU' : ∀ s, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) K (m + 1) T) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ T
      · simpa [U', hs] using WittVectorDegrees.AnalyticAtCondition.aevalIff
      · simpa [U', hs] using univGt (p := p) (K := K) (m := m) T s
    have hc := aevalIdentity_511 (f := U) (f' := U') fun s ha hb => by simp [U', T, ha, hb]
    have h0 : ∀ R : MvPolynomial (Arithmetic.modularFormCard.LtImpl r) ℤ, aeval U R = aeval U' R →
        WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) K (m + 1) T) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (totalDegreeAeval SigDepTheory.monotoneDep le_rfl hU' R).mono SigDepTheory.monotoneDep (by simp)
    set w : Arithmetic.modularFormCard.LtImpl r → ℕ := fun l => if l ∈ T then 1 else 0
    have hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) K (m + 1) T) (w l) m (z l) := by
      intro l
      by_cases ha : l = Arithmetic.modularFormCard.LtImpl.aevalEqCoeff
      · subst ha
        simpa [w, z, aevalIdentityArithmetic, T] using
          (univGt (p := p) (K := K) (m := m) T Arithmetic.modularFormCard.LtImpl.aevalEqCoeff).add (h0 _ hc.1)
      by_cases hb : l = Arithmetic.modularFormCard.LtImpl.b0Impl
      · subst hb
        simpa [w, z, aevalIdentityArithmetic, T, ha] using
          (univGt (p := p) (K := K) (m := m) T Arithmetic.modularFormCard.LtImpl.b0Impl).add (h0 _ hc.2)
      simpa [w, z, (aevalIdentityIdentity_126 ha hb).1] using univGt (p := p) (K := K) (m := m) T l
    refine submoduleDepOut (g := w) hz ?_
    convert hQ using 2
    funext l
    simp only [w, valuationLtOne_2]
    split_ifs <;> simp

end ExplicitBounds.DepRelTheory
