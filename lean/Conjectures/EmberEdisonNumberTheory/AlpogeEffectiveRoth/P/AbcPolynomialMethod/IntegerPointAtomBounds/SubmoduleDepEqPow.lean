import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.ExplicitBounds2

noncomputable section
namespace ExplicitBounds.IntegerPointReduction
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section FilterCondition

variable {σ : Type} {p : ℕ} [Fact p.Prime] {dep : σ → ℕ} {K : Type} [CommRing K]

private theorem qMemDep {Q : idealMvPowerSeries K dep} {γ γ' : ℝ} (h : Q ∈ submoduleDep p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ submoduleDep p dep K 1 γ' :=
  (depIffSupport (p := p)).2 fun a ha => ((depIffSupport (p := p)).1 h a ha).trans hγ

private theorem depMembership_8 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K 1 0 := by
  simpa using powMemDep (p := p) (ω := 1) (γ := 0) (Q := (0 : idealMvPowerSeries K dep)) (zero_mem _) 0

private theorem depEqPow_2 {S T C V : idealMvPowerSeries K dep} (hS : S ∈ submoduleDep p dep K 1 1)
    (hT : T ∈ submoduleDep p dep K 1 1) (hC : C ∈ submoduleDep p dep K 1 1) (hV : V ∈ submoduleDep p dep K 1 1) (a G : ℕ) :
    ∃ α β : idealMvPowerSeries K dep, α ∈ submoduleDep p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ submoduleDep p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ submoduleDep p dep K 1 2 := qMemDep (mulMemDep hS hT) (by norm_num)
  have hCV : C * V ∈ submoduleDep p dep K 1 2 := qMemDep (mulMemDep hC hV) (by norm_num)
  have hx := Submodule.add_mem _ hST hCV
  induction a generalizing G with
  | zero =>
    exact ⟨_, 0, qMemDep (powMemDep hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    induction G with
    | zero =>
      exact ⟨0, _, zero_mem _, qMemDep (powMemDep hx (a + 1)) (by push_cast; linarith),
        by simp⟩
    | succ G hQuot =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, hOneBound_49, e₂⟩ := hQuot
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂,
        Submodule.add_mem _ (qMemDep (mulMemDep hS hα₁) ?_)
          (qMemDep (mulMemDep hCV hα₂) ?_),
        Submodule.add_mem _ (qMemDep (mulMemDep hST hβ₁) ?_)
          (qMemDep (mulMemDep hC hOneBound_49) ?_),
        ?_⟩
      iterate 4 (push_cast; linarith)
      rw [show a + (G + 1) = a + G + 1 by omega] at e₁
      rw [show a + 1 + G = a + G + 1 by omega] at e₂
      rw [show a + 1 + (G + 1) = a + G + 1 + 1 by omega]
      linear_combination (S * T) * e₁ + (C * V) * e₂

private theorem submoduleDepEqAdd {B : idealMvPowerSeries K dep} (hB : B ∈ submoduleDep p dep K 1 2) (N : ℕ) :
    ∃ γ : idealMvPowerSeries K dep, γ ∈ submoduleDep p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ submoduleDep p dep K 1 2 :=
    Submodule.add_mem _ (qMemDep depMembership_8 (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (qMemDep hγ (by push_cast; linarith))
      (qMemDep (powMemDep h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem submoduleDepEqPow_2 {S T C V : idealMvPowerSeries K dep} (hS : S ∈ submoduleDep p dep K 1 1)
    (hT : T ∈ submoduleDep p dep K 1 1) (hC : C ∈ submoduleDep p dep K 1 1) (hV : V ∈ submoduleDep p dep K 1 1) (a G : ℕ) :
    ∃ α β γ : idealMvPowerSeries K dep, α ∈ submoduleDep p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ submoduleDep p dep K 1 (2 * ((a : ℝ) + G)) ∧ γ ∈ submoduleDep p dep K 1 (2 * ((a : ℝ) + G)) ∧
      1 = T ^ a * α + V ^ G * β + (S * T + C * V - 1) * γ := by
  have hB : S * T + C * V - 1 ∈ submoduleDep p dep K 1 2 :=
    Submodule.sub_mem _ (Submodule.add_mem _ (qMemDep (mulMemDep hS hT) (by norm_num))
      (qMemDep (mulMemDep hC hV) (by norm_num))) (qMemDep depMembership_8 (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := depEqPow_2 hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := submoduleDepEqAdd hB (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (qMemDep hγ (by push_cast; linarith)), ?_⟩
  rw [add_sub_cancel] at e₂
  linear_combination e₁ - e₂

private theorem aevalEqGrpOver (K : Type) [Field K] [CharP K p] (n : ℕ)
    (P : MvPolynomial σ ℤ) :
    ((aeval (aevalIdentity p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      grpOver p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  have : CharP (idealMvPowerSeries K fun _ : σ => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (idealMvPowerSeries K fun _ : σ => n) p := ExpChar.prime Fact.out
  have h : (grpOver p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (idealMvPowerSeries K fun _ : σ => n) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aevalIdentity p (fun _ : σ => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, grpOver]
      rfl
  exact (RingHom.congr_fun h P).symm

private theorem finsuppEqOne_4 {n : ℕ} (hn : 0 < n) (v : elimInr fun _ : σ => n)
    (hvImpl : v.1.2 = 0) : asIdealEqP p 1 (Finsupp.single v (p ^ (n - 1))) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, Finsupp.weight_single, Pi.one_apply, one_mul, natDegreeBound, hvImpl, nsmul_eq_mul]
  push_cast
  field_simp
  ring

omit [Fact p.Prime] in
private theorem supportEqFinsupp_6 [Nontrivial K] {n : ℕ} (v : elimInr fun _ : σ => n) :
    (X v ^ p ^ (n - 1) : idealMvPowerSeries K fun _ : σ => n).support = {Finsupp.single v (p ^ (n - 1))} := by
  classical
  simp [X_pow_eq_monomial, support_monomial]

private theorem powMemSubmoduleDep_8 [Nontrivial K] {n : ℕ} (hn : 0 < n)
    (v : elimInr fun _ : σ => n) (hvImpl : v.1.2 = 0) :
    (X v ^ p ^ (n - 1) : idealMvPowerSeries K fun _ : σ => n) ∈ submoduleDep p (fun _ : σ => n) K 1 1 :=
  (depIffSupport (p := p)).2 fun b hb => by
    rw [supportEqFinsupp_6, Finset.mem_singleton] at hb
    rw [hb, finsuppEqOne_4 hn v hvImpl]

end FilterCondition

variable {ι κ φ : Type} {n s k : ℕ}

theorem subfieldInProof_98 (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : ExplicitBoundsCarrier_4 κ φ s) :
    ((subfieldInProof_35 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _)
        (mvPolynomialInProof_147 n k τ ρ u i)) :=
  aevalEqGrpOver _ n _

theorem subfieldInProof_85 (hn : 0 < n) (hk : 1 ≤ k) (τ : ι → ℝ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
    (i : ExplicitBoundsCarrier_4 κ φ s) :
    ((subfieldInProof_35 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈
      Arithmetic.submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (explicitBounds_17 k) (subfieldInProof_35 (s := s) p n k τ ρ u) :=
          by
  let v : elimInr fun _ : ExplicitBoundsCarrier_4 κ φ s => n := ⟨(i, 0), hn⟩
  have hdegImpl := finsuppEqOne_4 (p := p) hn v rfl
  have hsupp := supportEqFinsupp_6 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) v
  have hk' : (1 : ℝ) ≤ explicitBounds_17 k := by
    unfold explicitBounds_17
    exact_mod_cast Nat.mul_pos (by norm_num) (pow_pos hk 8)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨(depIffSupport_3 (p := p)).2 ?_,
    (depIffSupport (p := p)).2 ?_⟩, ?_⟩
  · simp [hsupp, hdegImpl]
  · simpa [hsupp, hdegImpl] using hk'
  · simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff]
    rfl

theorem submoduleDepEqPow (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ) (a G : ℕ) :
    ∃ α β γ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ExplicitBoundsCarrier_3 ι φ s => n),
      α ∈ submoduleDep p _ _ 1 (2 * (a + G)) ∧ β ∈ submoduleDep p _ _ 1 (2 * (a + G)) ∧
      γ ∈ submoduleDep p _ _ 1 (2 * (a + G)) ∧
      1 = inlInr_70 p _ n hn ^ a * α + grpOver p _ _ (X (arithmeticAllDegreesForm_6 j f 0)) ^ G * β +
        ((subfieldInProof_35 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1)
          * γ := by
  have : CharP (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ExplicitBoundsCarrier_3 ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (ResidueGeometry.PrimeFieldClosure p)) p
  have : ExpChar (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ExplicitBoundsCarrier_3 ι φ s => n) p := ExpChar.prime Fact.out
  have hc : ∀ l, (aevalIdentity p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) (ResidueGeometry.PrimeFieldClosure p) l).coeff 0 =
      X (σ := elimInr fun _ : ExplicitBoundsCarrier_3 ι φ s => n) ⟨(l, 0), hn⟩ := fun _ => by
    simp [aevalIdentity, hn]
  let x : ExplicitBoundsCarrier_3 ι φ s → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ExplicitBoundsCarrier_3 ι φ s => n :=
    fun l => (aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) l).coeff 0 ^ p ^ (n - 1)
  have hx : ∀ l, x l ∈ submoduleDep p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) (ResidueGeometry.PrimeFieldClosure p) 1 1 := fun l => by
    simp only [x, hc]
    exact powMemSubmoduleDep_8 hn _ rfl
  have hB : ((subfieldInProof_35 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (arithmeticAllDegreesForm_6 j f 2) * x inrInl_7 + x (arithmeticAllDegreesForm_6 j f 3) * x (arithmeticAllDegreesForm_6 j f 0) - 1 := by
    change (WittVector.constantCoeff (aeval (aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p))
      (X (arithmeticAllDegreesForm_6 j f 2) * X inrInl_7 + X (arithmeticAllDegreesForm_6 j f 3) * X (arithmeticAllDegreesForm_6 j f 0) - 1 :
        MvPolynomial (ExplicitBoundsCarrier_3 ι φ s) ℤ))) ^ p ^ (n - 1) = _
    simp only [map_sub, map_add, map_mul, map_one, aeval_X, sub_pow_char_pow, add_pow_char_pow,
      mul_pow, one_pow]
    rfl
  have hT : inlInr_70 p _ n hn = x inrInl_7 := by
    rw [show x inrInl_7 = _ from congrArg (· ^ p ^ (n - 1)) (hc inrInl_7)]
    rfl
  have hV : grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (arithmeticAllDegreesForm_6 j f 0)) = x (arithmeticAllDegreesForm_6 j f 0) := by
    simp only [grpOver, aeval_X, x]
  rw [hV, hB, hT]
  exact submoduleDepEqPow_2 (hx _) (hx _) (hx _) (hx _) a G

end ExplicitBounds.IntegerPointReduction
