import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.SubfieldArithmetic2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

section

noncomputable section

namespace ExplicitBounds.DepRelTheory

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ExplicitBounds.DepFactTheory
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

theorem renameAeval (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K)
    (i : Fin d) :
    mvPolynomialArithmetic K d r h i =
      rename (fun y => (y, i))
        (aeval (![X Arithmetic.modularFormCard.LtImpl.a, X Arithmetic.modularFormCard.LtImpl.c - X Arithmetic.modularFormCard.LtImpl.a]  :
          Fin 2 → MvPolynomial (Arithmetic.modularFormCard.LtImpl r) K)
          h) := by
  rw [mvPolynomialArithmetic, comp_aeval_apply]
  exact congrArg (fun f => aeval f h) (funext fun j => by fin_cases j <;> simp)

section isHomogeneousX_2

variable {p : ℕ} {K : Type} [Field K] {r m : ℕ}

private def mvPolynomialArithmetic_5 (K : Type) [Field K] (r : ℕ) : Fin 2 → MvPolynomial (Arithmetic.modularFormCard.LtImpl r) K :=
  ![X Arithmetic.modularFormCard.LtImpl.coeffGt ^ r * X Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, X Arithmetic.modularFormCard.LtImpl.equivPerm_2 ^ r * X
      Arithmetic.modularFormCard.LtImpl.b0Impl]

private theorem depIdentity_4 (y : Arithmetic.modularFormCard.LtImpl r) :
    grpOver p (arithmeticInProof_62 r m) K (X y) = (aevalIdentity p (arithmeticInProof_62 r m) K y).coeff 0 ^ p ^ m := by
  rw [grpOver, aeval_X, Nat.add_sub_cancel]

private theorem coeffIdentity_8 {ι S : Type} [CommRing S] [Algebra K S] (ζ : Pt p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (grpOver p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aevalIdentity p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aevalIdentity, WittVector.coeff_mk]
  rw [grpOver, aeval_X, this, map_pow, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (depEqCoeff (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

private theorem arithmeticEqGrpOver [Fact p.Prime] (h : MvPolynomial (Fin 2) K) :
    ev K (depInProof 2 (m + 1)) (arithmeticInProof_112 p K r m) (grpOver p (depInProof 2 (m + 1)) K h) =
      grpOver p (arithmeticInProof_62 r m) K (aeval (mvPolynomialArithmetic_5 K r) h) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, coeffIdentity_8]
  fin_cases i <;>
    simp only [arithmeticInProof_112, mvPolynomialArithmetic_5, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, map_pow, depIdentity_4,
      ← WittVector.constantCoeff_apply] <;>
    ring

private theorem mvPolynomialMemSubmoduleDep_11 [Fact p.Prime] (j : Fin 2) :
    grpOver p (arithmeticInProof_62 r m) K ((![X Arithmetic.modularFormCard.LtImpl.a, X Arithmetic.modularFormCard.LtImpl.c - X Arithmetic.modularFormCard.LtImpl.a] :
            Fin 2 → MvPolynomial (Arithmetic.modularFormCard.LtImpl r) K) j) ∈
      submoduleDep p (arithmeticInProof_62 r m) K 1 1 := by
  have hj : ((![X Arithmetic.modularFormCard.LtImpl.a, X Arithmetic.modularFormCard.LtImpl.c - X Arithmetic.modularFormCard.LtImpl.a] : Fin 2 →
      MvPolynomial (Arithmetic.modularFormCard.LtImpl r) K) j).IsHomogeneous 1 := by
    fin_cases j
    · exact isHomogeneous_X K _
    · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
  simpa using grpOverMemSubmoduleDep_7 (p := p) (fun _ => Nat.le_add_left 1 m) hj

private theorem grpOverMemSubmoduleDep_28 [Fact p.Prime] (j : Fin 2) :
    grpOver p (arithmeticInProof_62 r m) K (mvPolynomialArithmetic_5 K r j) ∈ submoduleDep p (arithmeticInProof_62 r m) K 1 ((r : ℝ) + 1) := by
  have hj : (mvPolynomialArithmetic_5 K r j).IsHomogeneous (1 * r + 1) := by
    fin_cases j <;> exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  simpa using grpOverMemSubmoduleDep_7 (p := p) (fun _ => Nat.le_add_left 1 m) hj

private theorem grpOverMemSubmoduleArithmetic [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) {δ : ℕ} (hh : h.totalDegree ≤ δ) :
    grpOver p (arithmeticInProof_62 r m) _
              (aeval (![X Arithmetic.modularFormCard.LtImpl.a, X Arithmetic.modularFormCard.LtImpl.c - X Arithmetic.modularFormCard.LtImpl.a] : Fin 2 →
                  MvPolynomial (Arithmetic.modularFormCard.LtImpl r) (PrimeFieldClosure p)) h) -
            grpOver p (arithmeticInProof_62 r m) _ (aeval (mvPolynomialArithmetic_5 (PrimeFieldClosure p) r) h) ∈
      submoduleArithmetic_3 p (PrimeFieldClosure p) r m k * submoduleDep p (arithmeticInProof_62 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  have e₀ : (![X Arithmetic.modularFormCard.LtImpl.a, X Arithmetic.modularFormCard.LtImpl.c - X Arithmetic.modularFormCard.LtImpl.a] 0 : MvPolynomial
      (Arithmetic.modularFormCard.LtImpl r) (PrimeFieldClosure p)) - mvPolynomialArithmetic_5 (PrimeFieldClosure p) r 0 =
      map (Int.castRingHom _) (Arithmetic.modularFormCard.rel r 2) := by
    simp [Arithmetic.modularFormCard.rel, mvPolynomialArithmetic_5]
  have e₁ : (![X Arithmetic.modularFormCard.LtImpl.a, X Arithmetic.modularFormCard.LtImpl.c - X Arithmetic.modularFormCard.LtImpl.a] 1 : MvPolynomial
      (Arithmetic.modularFormCard.LtImpl r) (PrimeFieldClosure p)) - mvPolynomialArithmetic_5 (PrimeFieldClosure p) r 1 =
      map (Int.castRingHom _) (Arithmetic.modularFormCard.rel r 4) + map (Int.castRingHom _) (Arithmetic.modularFormCard.rel r 3) :=
          by
    simp [Arithmetic.modularFormCard.rel, mvPolynomialArithmetic_5]
    ring
  rw [comp_aeval_apply, comp_aeval_apply]
  refine aevalMemDep_2 _ (by positivity) _ _
    (fun j => qMemDep (mvPolynomialMemSubmoduleDep_11 j) (le_add_of_nonneg_left r.cast_nonneg))
    grpOverMemSubmoduleDep_28 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) h δ hh <;>
    refine pMemSubmoduleDep_5 _ ?_ <;> rw [← map_sub]
  · rw [e₀]
    exact grpOverMemSubfield p r m k 2 hk
  · rw [e₁, map_add]
    exact add_mem (grpOverMemSubfield p r m k 4 hk)
      (grpOverMemSubfield p r m k 3 hk)

private theorem qMemSubmoduleDep_21 [Fact p.Prime] {Q : idealMvPowerSeries K (arithmeticInProof_62 r m)}
    (τ : Arithmetic.modularFormCard.LtImpl r → ℝ) (hτ : ∀ x, 0 ≤ τ x) {A B : ℝ}
    (h₁ : Q ∈ submoduleDep p (arithmeticInProof_62 r m) K (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff}) A)
    (h₂ : Q ∈ submoduleDep p (arithmeticInProof_62 r m) K (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.b0Impl}) A)
    (h₃ : Q ∈ submoduleDep p (arithmeticInProof_62 r m) K (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.coeffGt}) B)
    (h₄ : Q ∈ submoduleDep p (arithmeticInProof_62 r m) K (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.equivPerm_2}) B)
    (h₅ : Q ∈ submoduleDep p (arithmeticInProof_62 r m) K (valuationLtOne_2 ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl,
        Arithmetic.modularFormCard.LtImpl.coeffGt, Arithmetic.modularFormCard.LtImpl.equivPerm_2}ᶜ)) 0) :
    Q ∈ submoduleDep p (arithmeticInProof_62 r m) K τ (τ Arithmetic.modularFormCard.LtImpl.aevalEqCoeff * A + τ Arithmetic.modularFormCard.LtImpl.b0Impl * A + τ
        Arithmetic.modularFormCard.LtImpl.coeffGt * B + τ Arithmetic.modularFormCard.LtImpl.equivPerm_2 * B) := by
  set S := ∑ y, τ y
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => hτ y
  set w : Arithmetic.modularFormCard.LtImpl r → ℝ :=
      fun x => τ Arithmetic.modularFormCard.LtImpl.aevalEqCoeff * valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff} x + τ Arithmetic.modularFormCard.LtImpl.b0Impl * valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.b0Impl} x +
    τ Arithmetic.modularFormCard.LtImpl.coeffGt * valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.coeffGt} x + τ Arithmetic.modularFormCard.LtImpl.equivPerm_2 * valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.equivPerm_2}
        x + S * valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl, Arithmetic.modularFormCard.LtImpl.coeffGt, Arithmetic.modularFormCard.LtImpl.equivPerm_2}ᶜ x
    with hw
  have hle : ∀ x, τ x ≤ w x := by
    intro x
    by_cases h : x ∈ ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl, Arithmetic.modularFormCard.LtImpl.coeffGt,
        Arithmetic.modularFormCard.LtImpl.equivPerm_2} : Finset (Arithmetic.modularFormCard.LtImpl r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [hw, valuationLtOne_2]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      have hx : τ x ≤ S := Finset.single_le_sum (fun y _ => hτ y) (Finset.mem_univ x)
      simpa [hw, valuationLtOne_2, h₁, h₂, h₃, h₄] using hx
  refine depIffSupport.2 fun a ha => (supportIdentitySumLeSumLe hle a).trans ?_
  have e : asIdealEqP p w a = τ Arithmetic.modularFormCard.LtImpl.aevalEqCoeff * asIdealEqP p (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff}) a + τ
      Arithmetic.modularFormCard.LtImpl.b0Impl * asIdealEqP p (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.b0Impl}) a +
      τ Arithmetic.modularFormCard.LtImpl.coeffGt * asIdealEqP p (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.coeffGt}) a + τ Arithmetic.modularFormCard.LtImpl.equivPerm_2 * asIdealEqP p (valuationLtOne_2
          {Arithmetic.modularFormCard.LtImpl.equivPerm_2}) a +
      S * asIdealEqP p (valuationLtOne_2 ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl, Arithmetic.modularFormCard.LtImpl.coeffGt,
          Arithmetic.modularFormCard.LtImpl.equivPerm_2}ᶜ)) a := by
    simp only [hw, supportIdentity_5, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  linarith [mul_le_mul_of_nonneg_left (depIffSupport.1 h₁ a ha) (hτ Arithmetic.modularFormCard.LtImpl.aevalEqCoeff),
    mul_le_mul_of_nonneg_left (depIffSupport.1 h₂ a ha) (hτ Arithmetic.modularFormCard.LtImpl.b0Impl),
    mul_le_mul_of_nonneg_left (depIffSupport.1 h₃ a ha) (hτ Arithmetic.modularFormCard.LtImpl.coeffGt),
    mul_le_mul_of_nonneg_left (depIffSupport.1 h₄ a ha) (hτ Arithmetic.modularFormCard.LtImpl.equivPerm_2),
    mul_le_mul_of_nonneg_left (depIffSupport.1 h₅ a ha) hS]

private theorem depSubfield_7 [Fact p.Prime] (j : Fin 2) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) (PrimeFieldClosure p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (arithmeticInProof_112 p (PrimeFieldClosure p) r m j) := by
  have hu (y : Arithmetic.modularFormCard.LtImpl r) : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_62 r m) (PrimeFieldClosure p) (m + 1) Finset.univ) 1 m
      (aevalIdentity p (arithmeticInProof_62 r m) (PrimeFieldClosure p) y) :=
    (depMembership_3 Finset.univ y m).of_eqImpl (by simp)
  fin_cases j
  · exact (((hu Arithmetic.modularFormCard.LtImpl.coeffGt).pow r).mul (hu Arithmetic.modularFormCard.LtImpl.aevalEqCoeff)).of_eqImpl (by push_cast; ring)
  · exact (((hu Arithmetic.modularFormCard.LtImpl.equivPerm_2).pow r).mul (hu Arithmetic.modularFormCard.LtImpl.b0Impl)).of_eqImpl (by push_cast; ring)

private theorem subfieldMemSubmodule_8 [Fact p.Prime] {s l k : ℕ} (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : arithmeticSubmodule_2 r s l m ≤ k) (τ : Arithmetic.modularFormCard.LtImpl r → ℝ)
    (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : idealMvPowerSeries (PrimeFieldClosure p) (depInProof 2 (m + 1))}
    (hx : x ∈ submoduleInProof_123 p (PrimeFieldClosure p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    ev (PrimeFieldClosure p) (depInProof 2 (m + 1)) (arithmeticInProof_112 p _ r m) x ∈
      Submodule.span (PrimeFieldClosure p) (submoduleSpanInProof_7 p r s l m k τ) *
        submoduleDep p (arithmeticInProof_62 r m) _ 1 (2 * arithmeticSubmodule r s l m + ((r : ℝ) + 1) * δ) := by
  suffices submoduleInProof_123 p (PrimeFieldClosure p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤
      (Submodule.span (PrimeFieldClosure p) (submoduleSpanInProof_7 p r s l m k τ) *
        submoduleDep p (arithmeticInProof_62 r m) _ 1 (2 * arithmeticSubmodule r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (PrimeFieldClosure p) (depInProof 2 (m + 1)) (arithmeticInProof_112 p _ r m)).toLinearMap from this hx
  refine Submodule.span_le.2 ?_
  rintro _ ⟨P, hP, A, hA, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
  obtain ⟨Pt, hE, h₁, h₂, h₃, h₄, h₅⟩ := existsSubfield_2 p r s l m P hr hl hp hP
  have hdegImpl : (r + 1) * (2 * Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s)) ≤ arithmeticSubmodule_2 r s l m :=
    Nat.mul_le_mul_right _ (by have := Nat.le_self_pow (by norm_num : 4 ≠ 0) r; omega)
  have hEvalGtElim : Pt ∈ submoduleSpanInProof_7 p r s l m k τ :=
    ⟨subfieldArithmetic_2 p r s l m k P Pt hr hl hp hk hP hE,
      qMemDep (submoduleDepMembership_10 p r s l m Pt hr hl h₁ h₂ h₃ h₄ h₅).1
        (by exact_mod_cast hdegImpl),
      qMemSubmoduleDep_21 τ hτ h₁ h₂ h₃ h₄ h₅⟩
  have hX (y : Arithmetic.modularFormCard.LtImpl r) : arithmeticInProof_86 p (PrimeFieldClosure p) r m y ∈ submoduleDep p (arithmeticInProof_62 r m) (PrimeFieldClosure p) 1 1 :=
      by
    unfold arithmeticInProof_86
    simpa using grpOverMemSubmoduleDep_7 (p := p) (fun _ => Nat.le_add_left 1 m)
      (isHomogeneous_X (PrimeFieldClosure p) y)
  have hCoeffBound_2 := SigDepTheory.depMemSubmoduleDep (fun _ => le_rfl) (depSubfield_7 (r := r)) hA
  rw [hE, mul_assoc, mul_left_comm]
  refine Submodule.mul_mem_mul (Submodule.subset_span hEvalGtElim)
    (qMemDep (mulMemDep (powMemDep (mulMemDep (hX _) (hX _)) _) hCoeffBound_2) (le_of_eq ?_))
  push_cast
  ring

end isHomogeneousX_2

theorem mvPolynomialMemSubmoduleDep_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    grpOver p (arithmeticInProof_62 r m) K (aeval (![X Arithmetic.modularFormCard.LtImpl.a, X Arithmetic.modularFormCard.LtImpl.c - X
            Arithmetic.modularFormCard.LtImpl.a] : Fin 2 → MvPolynomial (Arithmetic.modularFormCard.LtImpl r) K)
            h) ∈
      submoduleDep p (arithmeticInProof_62 r m) K 1 δ := by
  rw [comp_aeval_apply]
  simpa using aevalMemDep zero_le_one _ mvPolynomialMemSubmoduleDep_11 h δ hh

theorem grpOverMemSubmodule_10 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : arithmeticSubmodule_2 r s l m ≤ k) (τ : Arithmetic.modularFormCard.LtImpl r → ℝ)
    (hτ : ∀ x, 0 ≤ τ x) (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ) (hh : h.totalDegree ≤ δ)
    (hcert : grpOver p _ (PrimeFieldClosure p) h ∈ submoduleInProof_123 p (PrimeFieldClosure p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    grpOver p (arithmeticInProof_62 r m) _
            (aeval (![X Arithmetic.modularFormCard.LtImpl.a, X Arithmetic.modularFormCard.LtImpl.c - X Arithmetic.modularFormCard.LtImpl.a] : Fin 2 →
                MvPolynomial (Arithmetic.modularFormCard.LtImpl r) (PrimeFieldClosure p)) h) ∈
      Submodule.span _ (submoduleSpanInProof_7 p r s l m k τ) *
          submoduleDep p (arithmeticInProof_62 r m) _ 1 (2 * arithmeticSubmodule r s l m + ((r : ℝ) + 1) * δ) ⊔
        submoduleArithmetic_3 p _ r m k * submoduleDep p (arithmeticInProof_62 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  have hk₁ : 1 ≤ k := le_trans (Nat.mul_pos (by positivity) (Nat.mul_pos
    (by unfold Arithmetic.modularFormCard.submoduleInProof_26; positivity) (by omega))) hk
  have hE := subfieldMemSubmodule_8 hr hl hp hk τ hτ δ hcert
  rw [arithmeticEqGrpOver] at hE
  have hsum := add_mem (Submodule.mem_sup_right (grpOverMemSubmoduleArithmetic hk₁ h hh))
    (Submodule.mem_sup_left hE)
  rwa [sub_add_cancel] at hsum

end ExplicitBounds.DepRelTheory
