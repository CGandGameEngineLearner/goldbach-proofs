import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.ExplicitBoundsRothTheoremCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

private theorem depIdentity_80 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ}
    {n : ℕ} {f g : WittVector p (idealMvPowerSeries K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    idealDep_2 p K dep n f t = idealDep_2 p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) :=
    MvPolynomial.algHom_ext fun v => by
      simp only [ev, aeval_X]
      exact h v.1.2 v.2
  rw [idealDep_2, idealDep_2, he]

private theorem qMemDep {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : idealMvPowerSeries K dep}
        (hQ : Q ∈ submoduleDep p dep K ω γ) : Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

private theorem submoduleBound_19 {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (h : k ≤ k') : submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r := by
  have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
  exact Submodule.map_mono (inf_le_inf_left _ fun x hx => qMemDep hk hx)

private theorem mulBoundInProof_86 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ}
    {M N M' N' : Submodule K (idealMvPowerSeries K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

private theorem grpOverIdentity_32 {p : ℕ} [Fact p.Prime] {n : ℕ} (K : ℕ) :
    subfieldInProof_48 p n (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K) =
      grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K := by
  have hu : subfieldInProof_48 p n ((aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1).coeff 0) =
      (aevalIdentity p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 1).coeff 0 := by
    have := congrArg (fun w => WittVector.coeff w 0)
      (SigDepTheory.wittVectorEqAevalIdentity (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (φ := Fin.castSucc)
        (dep := fun _ : Fin 3 => n) (naturalInProof_37 := arithmeticRoth_2 n) (fun _ => rfl) 1)
    simp only [WittVector.map_coeff] at this
    exact this
  rw [map_pow, grpOver, grpOver, aeval_X, aeval_X, map_pow, hu]

theorem grpOverMemSubmodule_5 (hS : PrimeMvPolynomialCondition_36) (h6Impl : PrimeWittVectorCondition_32)
    (h5 : PrimeWittVectorCondition_31) {p : ℕ} [Fact p.Prime]
    {n d k K g e t₀ ν : ℕ} {κ lam s γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (ResidueGeometry.PrimeFieldClosure p)} {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)} {τ : Fin 3 → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (depInProof_134 : ∀ j < n, (wittVectorSubfield_2 p n F).coeff j = (∏ i, wittVectorSubfield p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 e)
    (hQMemSubfield : ∀ i, Q ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (hκ : 0 ≤ κ) (hlam : 0 ≤ lam)
        (hs : 0 ≤ s)
    (inlInProof_57 : 0 ≤ τ 0) (hAddBound_31 : τ 0 ≤ (1 + s) * lam) (hτ1 : 0 ≤ τ 1) (hAddBound_30 : τ 1 ≤ (1 + s) * lam)
    (hτ2 : 0 ≤ τ 2) (hAddBound_34 : τ 2 ≤ (d * (1 + s) - κ) * lam)
    (I : ProjectiveVarietiesCondition (arithmeticRoth_2 n)) (hI : (t₀ : ℝ) + asIdealEqP p 1 I ≤ ν) :
    ∃ P ∈ null p (ResidueGeometry.PrimeFieldClosure p) n k (mvPolynomialInProof_33 p n F) τ
        (arithmeticRoth_18 (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) γ₁)
            (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_170 j f)) ^ arithmeticRoth_34 K
            g j f) 1,
      subfieldInProof_48 p n
          (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K * D p (ResidueGeometry.PrimeFieldClosure p) I Q) - P ∈
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (K + e) (mvPolynomialInProof_33 p n F) * submoduleDep p (fun _ : Fin 3 => n)
            (ResidueGeometry.PrimeFieldClosure p) 1 (K + e) := by
  have h0 : ∀ l, 1 ≤ arithmeticRoth_2 n l := fun _ => hn
  have hDegreeOfIdentity : 0 ≤ asIdealEqP p 1 I := degreeNonneg (fun _ => zero_le_one) I
  have hk' : (K : ℝ) + e ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hDl : ∀ i, D p (ResidueGeometry.PrimeFieldClosure p) I Q ∈
      idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n (α i) (β i)) (t₀ : ℝ) := by
    intro i
    have := h5 p n (α i) (β i) Q ν ((ν : ℝ) - t₀) I (hQMemSubfield i) (by linarith)
    rwa [sub_sub_cancel] at this
  have hDe : D p (ResidueGeometry.PrimeFieldClosure p) I Q ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 ((e : ℝ) - asIdealEqP p 1 I) :=
    depMembership_10 I hQ
  have hA : grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K * D p (ResidueGeometry.PrimeFieldClosure p) I Q ∈
      idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield_2 p n F) (t₀ : ℝ) := by
    rw [depIdentity_80 depInProof_134]
    have hMulLeOne_2 := h6Impl p n d t₀ α β (D p (ResidueGeometry.PrimeFieldClosure p) I Q)
        ((e : ℝ) - asIdealEqP p 1 I) hn hd hprim hind hDe hDl
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ hMulLeOne_2
  have hIsIntegralIdentity : grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1
      (K : ℝ) := by
    rw [← map_pow]
    exact grpOverMemSubmoduleDep h0 (isHomogeneous_X_pow _ _)
  have hMatrixNonneg := mulMemDep_3 hIsIntegralIdentity hDe
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ F _ _ κ lam s τ hn hF hMatrixNonneg
      (by push_cast; linarith) hA hκ hlam hs
    inlInProof_57 hAddBound_31 hτ1 hAddBound_30 hτ2 hAddBound_34
  rw [Nat.cast_add] at hP
  have hEle : (K : ℝ) + ((e : ℝ) - asIdealEqP p 1 I) ≤ (K : ℝ) + e := by linarith
  refine ⟨P, ?_, mulBoundInProof_86 le_rfl (fun x hx => qMemDep hEle hx) hR⟩
  have coneInProof_46 : P ∈ submoduleDep p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 1 (k : ℝ) :=
    qMemDep hk' (Submodule.mem_inf.1 hP).1
  have hE : (1 + s) * ((K : ℝ) + ((e : ℝ) - asIdealEqP p 1 I)) ≤ (1 + s) * ((K : ℝ) + e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hPMemSubmoduleDep : P ∈ submoduleDep p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - κ * ((t₀ : ℝ) - 1))) :=
    qMemDep (mul_le_mul_of_nonneg_left (by linarith) hlam) (Submodule.mem_inf.1 hP).2
  have frameInProof_9 : subfieldInProof_48 p n (D p (ResidueGeometry.PrimeFieldClosure p) I Q) ∈ submoduleDep p (fun _ : Fin 3 => n)
      (ResidueGeometry.PrimeFieldClosure p) 1 (k : ℝ) :=
    SigDepTheory.renameMemSubmoduleDep (φ := Fin.castSucc) (fun _ => rfl)
      (qMemDep (by linarith) (depIffSupport.2 fun a ha => (depIffSupport_2.1 hDe a ha).le))
  have hcases : ∀ (M : Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin 3 => n))
      (u : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin 3 => n),
      (u = grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K ∨ u = 1) →
      P ∈ (Submodule.span (ResidueGeometry.PrimeFieldClosure p) {u} ⊔ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k
          (mvPolynomialInProof_33 p n F) ⊔ M) *
        submoduleDep p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 1 (k : ℝ) := by
    intro M u hu
    rcases hu with rfl | rfl
    · have h1 : subfieldInProof_48 p n
        (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K * D p (ResidueGeometry.PrimeFieldClosure p) I Q) ∈
          (Submodule.span (ResidueGeometry.PrimeFieldClosure p) {grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K} ⊔
            submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (mvPolynomialInProof_33 p n F) ⊔ M) * submoduleDep p (fun _ : Fin 3 => n)
                (ResidueGeometry.PrimeFieldClosure p) 1 (k : ℝ) := by
        rw [map_mul, grpOverIdentity_32]
        exact mulBoundInProof_86 (le_sup_left.trans le_sup_left) le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) frameInProof_9)
      have h2 : subfieldInProof_48 p n
          (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K * D p (ResidueGeometry.PrimeFieldClosure p) I Q) - P ∈
          (Submodule.span (ResidueGeometry.PrimeFieldClosure p) {grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K} ⊔
            submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (mvPolynomialInProof_33 p n F) ⊔ M) * submoduleDep p (fun _ : Fin 3 => n)
                (ResidueGeometry.PrimeFieldClosure p) 1 (k : ℝ) :=
        mulBoundInProof_86
            ((submoduleBound_19 (mvPolynomialInProof_33 p n F) hk).trans (le_sup_right.trans le_sup_left))
          (fun x hx => qMemDep (hEle.trans hk') hx) hR
      have h3 := sub_mem h1 h2
      rwa [sub_sub_cancel] at h3
    · have := Submodule.mul_mem_mul
        (Submodule.mem_span_singleton_self (1 : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin 3 => n)) coneInProof_46
      rw [one_mul] at this
      exact mulBoundInProof_86 (le_sup_left.trans le_sup_left) le_rfl this
  first | simp only [null] | skip
  refine Submodule.mem_sup_right
      (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨coneInProof_46, hPMemSubmoduleDep⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩)
  refine hcases _ _ ?_
  fin_cases f <;> simp [mvPolynomialInProof_170, arithmeticRoth_34]

end ExplicitBounds.RothTheorem
