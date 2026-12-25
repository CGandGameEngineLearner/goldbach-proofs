import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.SubmoduleSpan
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.GrpOverMemSubmoduleDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AllDegreesAbcConstants.SigDiff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

section

noncomputable section

namespace ExplicitBounds.DepRelTheory

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ExplicitBounds.DepFactTheory
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open ArithmeticProofFramework.PrimePowerModules (sig)

section Division

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem mvPolynomialIdentity_7 {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A)
    (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

private theorem aevalIdentity_894 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : Pt p ι S)
    (f : κ → MvPolynomial ι ℤ) (Q : idealMvPowerSeries K fun _ : κ => n) :
    ev K (fun _ : ι => n) z
        (ev K (fun _ : κ => n) (fun k => aeval (aevalIdentity p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [subfieldIdentity]
  refine DFunLike.congr_fun (evalIdentity_5 fun k => ?_) Q
  rw [Pt.map, mvPolynomialIdentity_7, mvPolynomialIdentity_7, mvPolynomialIdentity_7]
  congr 2
  funext i
  exact wittVectorIdentity_2 (K := K) (dep := fun _ : ι => n) z i

private theorem aLeH {ι : Type} {dep : ι → ℕ} {A : idealMvPowerSeries K dep} {v : elimInr dep} {M : ℕ}
    (h : X v ^ M ∣ A) {a : ProjectiveVarietiesCondition dep} (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := supportEqAdd ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

private theorem finsuppMemSupport_4 {ι : Type} {dep : ι → ℕ} {Q : idealMvPowerSeries K dep}
    (v : elimInr dep) (k : ℕ) {a : ProjectiveVarietiesCondition dep} (ha : a ∈ Q.support) :
    Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha

private theorem coeffDvdSig_3 {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3}
    {g : ℝ} (z : Pt p (Fin 3) S) {Q : idealMvPowerSeries K (depInProof 2 (m + 1))}
    (hQ : ev K _ (sigInProof p K m v e) Q ∈ submoduleInProof_101 p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (depInProof 2 (m + 1)) (fun k => sig v e z (SigDepTheory.differentiableOnIdentity k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (succPos m) ^ M ∣ ev K _ (sigInProof p K m v e) Q := SigDepTheory.powDvdA_2 fun a ha => by
    have h2 : g ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (depInProof 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SigDepTheory.differentiableOnIdentity k)) =
        sig v e y (SigDepTheory.differentiableOnIdentity k) := by
    intro A _ y k
    simpa using SigDepTheory.sigIdentity v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
  have h3 : sigInProof p K m v e = fun k => aeval (aevalIdentity p (depInProof 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SigDepTheory.differentiableOnIdentity k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, depEqCoeff, h3, aevalIdentity_894] at h2
  simp only [key] at h2
  exact h2

private theorem sigIdentity_14 {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (SigDepTheory.differentiableOnIdentity k)) = ![y ^ e * z, x] ∧
      (fun k => sig 1 e ![x, y, z] (SigDepTheory.differentiableOnIdentity k)) = ![x, y ^ e * z] := by
  refine ⟨?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

variable {r m : ℕ}

omit [Fact p.Prime] in
private theorem aevalIdentityEqBottom (y : Arithmetic.modularFormCard.LtImpl r) :
    (aevalIdentity p (arithmeticInProof_62 r m) K y).coeff 0 = X (elimInrArithmetic y) := by
  simp [aevalIdentity, WittVector.coeff_mk, elimInrArithmetic]

omit [Fact p.Prime] in
private theorem powIdentity_243 (y : Arithmetic.modularFormCard.LtImpl r) :
    arithmeticInProof_86 p K r m y = X (elimInrArithmetic y) ^ p ^ m := by
  rw [arithmeticInProof_86, grpOver, aeval_X, aevalIdentityEqBottom]
  rfl

private theorem arithmeticCoeffGt :
    (elimInrArithmetic (m := m) (Arithmetic.modularFormCard.LtImpl.coeffGt : Arithmetic.modularFormCard.LtImpl r)) ≠ elimInrArithmetic
        Arithmetic.modularFormCard.LtImpl.equivPerm_2 := by
  intro h
  have := congrArg (fun v : elimInr (arithmeticInProof_62 r m) => v.1.1) h
  simp [elimInrArithmetic] at this

private theorem arithmeticDvdAdd_2 {M : ℕ} {g : ℝ} {P : idealMvPowerSeries K (depInProof 2 (m + 1))}
    (hvImpl : P ∈ submoduleInProof_122 p K m 0 r g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    X (elimInrArithmetic Arithmetic.modularFormCard.LtImpl.coeffGt) ^ M ∣ ev K (depInProof 2 (m + 1)) (arithmeticInProof_112 p K r m) P := by
  have h0 := submoduleIffSig.1 hvImpl 0
  have hd : asIdealEqP p (1 : Fin 2 → ℝ) (0 : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) = 0 := map_zero _
  rw [depEqOne, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := coeffDvdSig_3 (![arithmeticInProof_112 p K r m 1, aevalIdentity p (arithmeticInProof_62 r m) K
      Arithmetic.modularFormCard.LtImpl.coeffGt,
    aevalIdentity p (arithmeticInProof_62 r m) K Arithmetic.modularFormCard.LtImpl.aevalEqCoeff] : Pt p (Fin 3) (idealMvPowerSeries K (arithmeticInProof_62 r m))) h0 hM
  rw [(sigIdentity_14 r _ _ _).1] at h
  rw [← aevalIdentityEqBottom (p := p) (K := K)]
  exact h

private theorem arithmeticDvdAdd {M : ℕ} {g : ℝ} {P : idealMvPowerSeries K (depInProof 2 (m + 1))}
    (hvImpl : P ∈ submoduleInProof_122 p K m 1 r g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    X (elimInrArithmetic Arithmetic.modularFormCard.LtImpl.equivPerm_2) ^ M ∣ ev K (depInProof 2 (m + 1)) (arithmeticInProof_112 p K r m) P := by
  have h0 := submoduleIffSig.1 hvImpl 0
  have hd : asIdealEqP p (1 : Fin 2 → ℝ) (0 : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) = 0 := map_zero _
  rw [depEqOne, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := coeffDvdSig_3 (![arithmeticInProof_112 p K r m 0, aevalIdentity p (arithmeticInProof_62 r m) K
      Arithmetic.modularFormCard.LtImpl.equivPerm_2,
    aevalIdentity p (arithmeticInProof_62 r m) K Arithmetic.modularFormCard.LtImpl.b0Impl] : Pt p (Fin 3) (idealMvPowerSeries K (arithmeticInProof_62 r m))) h0 hM
  rw [(sigIdentity_14 r _ _ _).2] at h
  rw [← aevalIdentityEqBottom (p := p) (K := K)]
  exact h

private theorem depAevalIdentity (U : Finset (Arithmetic.modularFormCard.LtImpl r)) (y : Arithmetic.modularFormCard.LtImpl r) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) K (m + 1) U) (if y ∈ U then 1 else 0) m
      (aevalIdentity p (arithmeticInProof_62 r m) K y) := by
  simpa [arithmeticInProof_62] using
    depMembership_3 (p := p) (dep := arithmeticInProof_62 r m) (K := K) (n := m + 1) U y m

private theorem depMemAevalIdentity_2 (U : Finset (Arithmetic.modularFormCard.LtImpl r)) (y y' : Arithmetic.modularFormCard.LtImpl r) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) K (m + 1) U)
      ((r : ℤ) * (if y ∈ U then 1 else 0) + (if y' ∈ U then 1 else 0)) m
      (aevalIdentity p (arithmeticInProof_62 r m) K y ^ r * aevalIdentity p (arithmeticInProof_62 r m) K y') :=
  ((depAevalIdentity U y).pow r).mul (depAevalIdentity U y')

private theorem addMemSubmoduleDep_4 (U : Finset (Arithmetic.modularFormCard.LtImpl r)) (c0 c1 : ℕ)
    (h0 : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) K (m + 1) U) (c0 : ℤ) m (arithmeticInProof_112 p K r m 0))
    (h1 : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) K (m + 1) U) (c1 : ℤ) m (arithmeticInProof_112 p K r m 1))
    {B : ℝ} {P : idealMvPowerSeries K (depInProof 2 (m + 1))} (hP : ∀ i : Fin 2, P ∈ submoduleDep p _ K (valuationLtOne_2 {i}) B) :
    ev K (depInProof 2 (m + 1)) (arithmeticInProof_112 p K r m) P ∈
      submoduleDep p (arithmeticInProof_62 r m) K (valuationLtOne_2 U) (((c0 + c1 : ℕ) : ℝ) * B) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc : ∀ i : Fin 2, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) K (m + 1) U)
      ((![(c0 : ℤ), (c1 : ℤ)] : Fin 2 → ℤ) i) m (arithmeticInProof_112 p K r m i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have htwImpl : ∀ a ∈ P.support, ∀ i : Fin 2, (mapDomainEqDegree p a i : ℝ) ≤ B * (p : ℝ) ^ m := by
    intro a ha i
    have h := depIffSupport.1 (hP i) a ha
    rw [depIdentity, Finset.sum_eq_single i (fun b _ hb => by simp [valuationLtOne_2, hb]) (by simp)] at h
    simp only [valuationLtOne_2, Finset.mem_singleton_self, ↓reduceIte, one_mul, depInProof] at h
    rw [div_le_iff₀ (pow_pos hp _), pow_succ] at h
    nlinarith
  have hfil := depMembership_7 (Q := P) (depInProof_4 p (arithmeticInProof_62 r m) K (m + 1) U)
    SigDepTheory.monotoneDep SigDepTheory.algebraMapMemDep (z := arithmeticInProof_112 p K r m)
    (g := ![(c0 : ℤ), (c1 : ℤ)]) (fun l j hj => hc l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor, Fin.sum_univ_two]
      have pairIdentity := mul_le_mul_of_nonneg_left (htwImpl a ha 0) (Nat.cast_nonneg (α := ℝ) c0)
      have f1 := mul_le_mul_of_nonneg_left (htwImpl a ha 1) (Nat.cast_nonneg (α := ℝ) c1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      nlinarith
  have h3 := SigDepTheory.qMemSubmoduleDep_4 (fun _ => le_refl _) hfil
  refine depIffSupport.2 fun a ha => (depIffSupport.1 h3 a ha).trans ?_
  have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m))
    hp.le
  rw [div_le_iff₀ (pow_pos hp _), pow_succ]
  nlinarith

private theorem finsuppSingle_41 (ω : Arithmetic.modularFormCard.LtImpl r → ℝ) (y : Arithmetic.modularFormCard.LtImpl r) (g : ℕ) :
    asIdealEqP p ω (Finsupp.single (elimInrArithmetic (m := m) y) (p ^ m * g)) = ω y * g := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [SigDepTheory.finsuppEqMul, natDegreeBound]
  simp only [elimInrArithmetic, arithmeticInProof_62, zero_add, pow_one]
  push_cast
  field_simp
  ring

end Division

theorem existsSubfield_2 (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (P : idealMvPowerSeries (PrimeFieldClosure p) (depInProof 2 (m + 1))) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hP : P ∈ submoduleInProof_14 p (PrimeFieldClosure p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s) :
    ∃ Pt : idealMvPowerSeries (PrimeFieldClosure p) (arithmeticInProof_62 r m),
      ev (p := p) (PrimeFieldClosure p) (depInProof 2 (m + 1)) (arithmeticInProof_112 p (PrimeFieldClosure p) r m) P =
      (arithmeticInProof_86 p _ r m Arithmetic.modularFormCard.LtImpl.coeffGt * arithmeticInProof_86 p _ r m Arithmetic.modularFormCard.LtImpl.equivPerm_2) ^ arithmeticSubmodule
          r s l m * Pt ∧
      Pt ∈ submoduleDep p (arithmeticInProof_62 r m) _ (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff}) ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s)
          : ℕ) : ℝ) ∧
      Pt ∈ submoduleDep p (arithmeticInProof_62 r m) _ (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.b0Impl}) ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s)
          : ℕ) : ℝ) ∧
      Pt ∈ submoduleDep p (arithmeticInProof_62 r m) _ (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.coeffGt}) ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l + 2 * s
          * r) : ℕ) : ℝ) ∧
      Pt ∈ submoduleDep p (arithmeticInProof_62 r m) _ (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.equivPerm_2}) ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l + 2 * s *
          r) : ℕ) : ℝ) ∧
      Pt ∈ submoduleDep p (arithmeticInProof_62 r m) _ (valuationLtOne_2 ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl,
          Arithmetic.modularFormCard.LtImpl.coeffGt, Arithmetic.modularFormCard.LtImpl.equivPerm_2}ᶜ)) 0 := by
  classical
  obtain ⟨hPi, hvImpl⟩ := pMemSubmodule.1 hP
  have hr1 : 1 ≤ r := by omega
  have hle : s * r ≤ (r - 1) * l := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.mul_le_mul_left (k + 1) hl]
  set g := arithmeticSubmodule r s l m
  have hg : ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * (l : ℝ) - (s : ℝ) * (r : ℝ)) = g := by
    simp only [g, arithmeticSubmodule, Arithmetic.modularFormCard.submoduleInProof_26]
    push_cast [Nat.cast_sub hle, Nat.cast_sub hr1]
    ring
  have hv0Impl := hvImpl 0 r hr1 (by nlinarith)
  have hv1 := hvImpl 1 r hr1 (by nlinarith)
  rw [hg] at hv0Impl hv1
  have hM : ((p ^ m * g : ℕ) : ℝ) ≤ (g : ℝ) * (p : ℝ) ^ m := by
    push_cast
    rw [mul_comm]
  obtain ⟨F, hF⟩ := arithmeticDvdAdd_2 hv0Impl hM
  have distCone : ∀ b ∈ F.support, p ^ m * g ≤ b (elimInrArithmetic Arithmetic.modularFormCard.LtImpl.equivPerm_2) := by
    intro b hb
    have h := aLeH (arithmeticDvdAdd hv1 hM)
      (by rw [hF]; exact finsuppMemSupport_4 _ _ hb)
    simpa [Finsupp.single_apply, arithmeticCoeffGt] using h
  obtain ⟨Pt, hEvalGtElim⟩ := SigDepTheory.powDvdA_2 distCone
  rw [hEvalGtElim] at hF
  have hB : ∀ (U : Finset (Arithmetic.modularFormCard.LtImpl r)) (c0 c1 : ℕ),
      WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) (PrimeFieldClosure p) (m + 1) U) (c0 : ℤ) m
        (arithmeticInProof_112 p (PrimeFieldClosure p) r m 0) →
      WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) (PrimeFieldClosure p) (m + 1) U) (c1 : ℤ) m
        (arithmeticInProof_112 p (PrimeFieldClosure p) r m 1) →
      ∀ b ∈ Pt.support, valuationLtOne_2 U Arithmetic.modularFormCard.LtImpl.coeffGt * (g : ℝ) + (valuationLtOne_2 U Arithmetic.modularFormCard.LtImpl.equivPerm_2 * (g : ℝ) +
          asIdealEqP p (valuationLtOne_2 U) b) ≤
        ((c0 + c1 : ℕ) : ℝ) * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + (s : ℝ))) := by
    intro U c0 c1 h0 h1 b hb
    have h := depIffSupport.1 (addMemSubmoduleDep_4 U c0 c1 h0 h1 hPi) _ (by
      rw [hF]
      exact finsuppMemSupport_4 _ _ (finsuppMemSupport_4 _ _ hb))
    rwa [mLeAdd, mLeAdd, finsuppSingle_41, finsuppSingle_41] at h
  have eT : ∀ x : ℕ, ((Arithmetic.modularFormCard.submoduleInProof_26 m * x : ℕ) : ℝ) = ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (x : ℝ) :=
      by
    intro x; rw [Arithmetic.modularFormCard.submoduleInProof_26, Nat.cast_mul]
  refine ⟨Pt, by rw [hF, powIdentity_243, powIdentity_243, mul_pow, ← pow_mul, ← pow_mul, mul_assoc],
    ?_, ?_, ?_, ?_, ?_⟩
  · refine depIffSupport.2 fun b hb => ?_
    have h := hB {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff} 1 0 ((depMemAevalIdentity_2 _ Arithmetic.modularFormCard.LtImpl.coeffGt
        Arithmetic.modularFormCard.LtImpl.aevalEqCoeff).of_eqImpl (by simp))
      ((depMemAevalIdentity_2 _ Arithmetic.modularFormCard.LtImpl.equivPerm_2 Arithmetic.modularFormCard.LtImpl.b0Impl).of_eqImpl (by simp)) b hb
    have i1Impl : valuationLtOne_2 ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff} : Finset (Arithmetic.modularFormCard.LtImpl r)) Arithmetic.modularFormCard.LtImpl.coeffGt = 0 :=
        by simp [valuationLtOne_2]
    have i2Impl : valuationLtOne_2 ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff} : Finset (Arithmetic.modularFormCard.LtImpl r)) Arithmetic.modularFormCard.LtImpl.equivPerm_2 = 0 :=
        by simp [valuationLtOne_2]
    rw [i1Impl, i2Impl] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine depIffSupport.2 fun b hb => ?_
    have h := hB {Arithmetic.modularFormCard.LtImpl.b0Impl} 0 1 ((depMemAevalIdentity_2 _ Arithmetic.modularFormCard.LtImpl.coeffGt
        Arithmetic.modularFormCard.LtImpl.aevalEqCoeff).of_eqImpl (by simp))
      ((depMemAevalIdentity_2 _ Arithmetic.modularFormCard.LtImpl.equivPerm_2 Arithmetic.modularFormCard.LtImpl.b0Impl).of_eqImpl (by simp)) b hb
    have i1Impl : valuationLtOne_2 ({Arithmetic.modularFormCard.LtImpl.b0Impl} : Finset (Arithmetic.modularFormCard.LtImpl r)) Arithmetic.modularFormCard.LtImpl.coeffGt = 0 :=
        by simp [valuationLtOne_2]
    have i2Impl : valuationLtOne_2 ({Arithmetic.modularFormCard.LtImpl.b0Impl} : Finset (Arithmetic.modularFormCard.LtImpl r)) Arithmetic.modularFormCard.LtImpl.equivPerm_2 = 0 :=
        by simp [valuationLtOne_2]
    rw [i1Impl, i2Impl] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine depIffSupport.2 fun b hb => ?_
    have h := hB {Arithmetic.modularFormCard.LtImpl.coeffGt} r 0 ((depMemAevalIdentity_2 _ Arithmetic.modularFormCard.LtImpl.coeffGt
        Arithmetic.modularFormCard.LtImpl.aevalEqCoeff).of_eqImpl (by simp))
      ((depMemAevalIdentity_2 _ Arithmetic.modularFormCard.LtImpl.equivPerm_2 Arithmetic.modularFormCard.LtImpl.b0Impl).of_eqImpl (by simp)) b hb
    have i1Impl : valuationLtOne_2 ({Arithmetic.modularFormCard.LtImpl.coeffGt} : Finset (Arithmetic.modularFormCard.LtImpl r)) Arithmetic.modularFormCard.LtImpl.coeffGt = 1 :=
        by simp [valuationLtOne_2]
    have i2Impl : valuationLtOne_2 ({Arithmetic.modularFormCard.LtImpl.coeffGt} : Finset (Arithmetic.modularFormCard.LtImpl r)) Arithmetic.modularFormCard.LtImpl.equivPerm_2 = 0 :=
        by simp [valuationLtOne_2]
    rw [i1Impl, i2Impl, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine depIffSupport.2 fun b hb => ?_
    have h := hB {Arithmetic.modularFormCard.LtImpl.equivPerm_2} 0 r ((depMemAevalIdentity_2 _ Arithmetic.modularFormCard.LtImpl.coeffGt
        Arithmetic.modularFormCard.LtImpl.aevalEqCoeff).of_eqImpl (by simp))
      ((depMemAevalIdentity_2 _ Arithmetic.modularFormCard.LtImpl.equivPerm_2 Arithmetic.modularFormCard.LtImpl.b0Impl).of_eqImpl (by simp)) b hb
    have i1Impl : valuationLtOne_2 ({Arithmetic.modularFormCard.LtImpl.equivPerm_2} : Finset (Arithmetic.modularFormCard.LtImpl r)) Arithmetic.modularFormCard.LtImpl.coeffGt = 0 :=
        by simp [valuationLtOne_2]
    have i2Impl : valuationLtOne_2 ({Arithmetic.modularFormCard.LtImpl.equivPerm_2} : Finset (Arithmetic.modularFormCard.LtImpl r)) Arithmetic.modularFormCard.LtImpl.equivPerm_2 = 1 :=
        by simp [valuationLtOne_2]
    rw [i1Impl, i2Impl, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine depIffSupport.2 fun b hb => ?_
    have h := hB {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl, Arithmetic.modularFormCard.LtImpl.coeffGt, Arithmetic.modularFormCard.LtImpl.equivPerm_2}ᶜ
        0 0 ((depMemAevalIdentity_2 _ Arithmetic.modularFormCard.LtImpl.coeffGt Arithmetic.modularFormCard.LtImpl.aevalEqCoeff).of_eqImpl (by simp))
      ((depMemAevalIdentity_2 _ Arithmetic.modularFormCard.LtImpl.equivPerm_2 Arithmetic.modularFormCard.LtImpl.b0Impl).of_eqImpl (by simp)) b hb
    have i1Impl : valuationLtOne_2 ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl, Arithmetic.modularFormCard.LtImpl.coeffGt,
        Arithmetic.modularFormCard.LtImpl.equivPerm_2}ᶜ : Finset (Arithmetic.modularFormCard.LtImpl r)) Arithmetic.modularFormCard.LtImpl.coeffGt = 0 := by simp [valuationLtOne_2]
    have i2Impl : valuationLtOne_2 ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl, Arithmetic.modularFormCard.LtImpl.coeffGt,
        Arithmetic.modularFormCard.LtImpl.equivPerm_2}ᶜ : Finset (Arithmetic.modularFormCard.LtImpl r)) Arithmetic.modularFormCard.LtImpl.equivPerm_2 = 0 := by simp [valuationLtOne_2]
    rw [i1Impl, i2Impl] at h
    push_cast at h
    linarith

theorem mulLeftCancelPowNeZeroEq_3 (p : ℕ) [Fact p.Prime] (r m g : ℕ)
    (Pt succPos_3 : idealMvPowerSeries (PrimeFieldClosure p) (arithmeticInProof_62 r m))
    (h : (arithmeticInProof_86 p _ r m Arithmetic.modularFormCard.LtImpl.coeffGt * arithmeticInProof_86 p _ r m Arithmetic.modularFormCard.LtImpl.equivPerm_2) ^ g * Pt =
      (arithmeticInProof_86 p _ r m Arithmetic.modularFormCard.LtImpl.coeffGt * arithmeticInProof_86 p _ r m Arithmetic.modularFormCard.LtImpl.equivPerm_2) ^ g * succPos_3) : Pt
          = succPos_3 := by
  refine mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero ?_ ?_)) h <;>
    simp [powIdentity_243, X_ne_zero]

private theorem arithmeticBound_39 {r : ℕ} (y : Arithmetic.modularFormCard.LtImpl r) :
    (1 : Arithmetic.modularFormCard.LtImpl r → ℝ) y ≤ valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff} y + valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.b0Impl} y + valuationLtOne_2
        {Arithmetic.modularFormCard.LtImpl.coeffGt} y + valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.equivPerm_2} y +
      valuationLtOne_2 ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl, Arithmetic.modularFormCard.LtImpl.coeffGt, Arithmetic.modularFormCard.LtImpl.equivPerm_2}ᶜ) y :=
          by
  simp only [valuationLtOne_2, Pi.one_apply, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

private theorem arithmeticBound_29 {r : ℕ} (y : Arithmetic.modularFormCard.LtImpl r) :
    valuationLtOne_2 ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl} : Finset (Arithmetic.modularFormCard.LtImpl r)) y ≤ valuationLtOne_2
        {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff} y + valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.b0Impl} y := by
  simp only [valuationLtOne_2, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

private theorem addIdentity_1246 {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p (ω₁ + ω₂) a = asIdealEqP p ω₁ a + asIdealEqP p ω₂ a := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by simp only [Pi.add_apply]; ring

theorem submoduleDepMembership_10 (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (Pt : idealMvPowerSeries (PrimeFieldClosure p) (arithmeticInProof_62 r m)) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (h₁ : Pt ∈ submoduleDep p (arithmeticInProof_62 r m) _ (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff}) ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l +
        s) : ℕ) : ℝ))
    (h₂ : Pt ∈ submoduleDep p (arithmeticInProof_62 r m) _ (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.b0Impl}) ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l +
        s) : ℕ) : ℝ))
    (h₃ : Pt ∈ submoduleDep p (arithmeticInProof_62 r m) _ (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.coeffGt}) ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l + 2
        * s * r) : ℕ) : ℝ))
    (h₄ : Pt ∈ submoduleDep p (arithmeticInProof_62 r m) _ (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.equivPerm_2}) ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l + 2 *
        s * r) : ℕ) : ℝ))
    (h₅ : Pt ∈ submoduleDep p (arithmeticInProof_62 r m) _ (valuationLtOne_2 ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl,
        Arithmetic.modularFormCard.LtImpl.coeffGt, Arithmetic.modularFormCard.LtImpl.equivPerm_2}ᶜ)) 0) :
    Pt ∈ submoduleDep p (arithmeticInProof_62 r m) _ 1 (((r + 1) * (2 * Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s)) : ℕ) : ℝ) ∧
      Pt ∈ submoduleDep p (arithmeticInProof_62 r m) _ (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl}) ((2 *
          Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s) : ℕ) : ℝ) := by
  have hA : Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s) + Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s) + Arithmetic.modularFormCard.submoduleInProof_26 m * (l
      + 2 * s * r) + Arithmetic.modularFormCard.submoduleInProof_26 m * (l + 2 * s * r) ≤
      (r + 1) * (2 * Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s)) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
    have key : 2 * s + 1 + l' + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
      ring_nf; nlinarith
    nlinarith [Nat.mul_le_mul_left (2 * Arithmetic.modularFormCard.submoduleInProof_26 m) key]
  refine ⟨depIffSupport.2 fun a ha => ?_, depIffSupport.2 fun a ha => ?_⟩
  · have hm := supportIdentitySumLeSumLe (p := p) arithmeticBound_39 a
    simp only [← Pi.add_def, addIdentity_1246] at hm
    have hA' : ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s) : ℕ) : ℝ) + ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s) : ℕ) : ℝ)
        +
        ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l + 2 * s * r) : ℕ) : ℝ) + ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l + 2 * s * r)
            : ℕ) : ℝ) ≤
        (((r + 1) * (2 * Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s)) : ℕ) : ℝ) := by exact_mod_cast hA
    linarith [depIffSupport.1 h₁ a ha, depIffSupport.1 h₂ a ha, depIffSupport.1 h₃ a ha, depIffSupport.1 h₄ a ha,
      depIffSupport.1 h₅ a ha]
  · have hm := supportIdentitySumLeSumLe (p := p) arithmeticBound_29 a
    simp only [← Pi.add_def, addIdentity_1246] at hm
    have hA' : ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s) : ℕ) : ℝ) + ((Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s) : ℕ) : ℝ)
        =
        ((2 * Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s) : ℕ) : ℝ) := by push_cast; ring
    linarith [depIffSupport.1 h₁ a ha, depIffSupport.1 h₂ a ha]

end ExplicitBounds.DepRelTheory
