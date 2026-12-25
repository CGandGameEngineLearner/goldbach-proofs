import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.WittVectorAevalIdentity

section

noncomputable section

namespace ExplicitBounds.DiscrNeZeroZsmulEqMulTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

private theorem addIdentity_154 (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p (fun l => τ l + δ) a = asIdealEqP p τ a + δ * asIdealEqP p 1 a := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring

private theorem evalIdentity_5 {p : ℕ} {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ)
    {z z' : Pt p ι S} (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' :=
  MvPolynomial.algHom_ext fun v => by simpa [ev] using h v.1.1 v.1.2 v.2

private theorem wittVectorIdentity_46 {p : ℕ} [Fact p.Prime] {K ι S S' : Type} [Field K] [CommRing S]
    [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ) (ψ : S →ₐ[K] S') (z : Pt p ι S) :
    ψ.comp (ev K (fun _ : ι => n) z) =
      ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) :=
  MvPolynomial.algHom_ext fun v => by simp [ev]

private theorem submoduleDepMembership_17 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] (κ : Type)
    (d n k : ℕ) (e : Fin d → Fin d → WittVector p K) {P : idealMvPowerSeries K (fun _ : κ × Fin d => n)}
    (hP : P ∈ submoduleDep_3 p (fun _ : κ × Fin d => n) K 1 1 ⊓ submoduleDep p (fun _ : κ × Fin d => n) K 1 k) :
    wittVectorAevalIdentity_2 p K κ d n e P ∈
      submoduleDep_3 p (fun _ : κ × Fin d => n) K 1 1 ⊓ submoduleDep p (fun _ : κ × Fin d => n) K 1 k := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hP
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd := monomialMemSubmoduleDep_2 p K κ d n e (fun _ => 1) a
  rw [submoduleDep_2, mem_restrictSupport_iff] at hd
  have hdegImpl : ∀ b ∈ (wittVectorAevalIdentity_2 p K κ d n e (monomial a 1)).support,
      asIdealEqP p (1 : κ × Fin d → ℝ) b = asIdealEqP p 1 a := fun b hb => hd hb
  refine Submodule.mem_inf.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · change 1 ≤ asIdealEqP p 1 b
    exact (hdegImpl b hb).ge.trans' (h1 ha)
  · change asIdealEqP p 1 b ≤ k
    exact (hdegImpl b hb).le.trans (h2 ha)

theorem arithmeticBound_8 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ν κ κ' φ : Type}
    {n k k' s : ℕ} {ψ : idealMvPowerSeries K (fun _ : ν => n) →ₐ[K] idealMvPowerSeries K (fun _ : ν => n)}
    {r : Pt p κ (idealMvPowerSeries K fun _ : ν => n)} {r' : Pt p κ' (idealMvPowerSeries K fun _ : ν => n)} {τ τ' : ν → ℝ}
    {γ γ' : ℕ → ℝ} {U U' : ℕ → φ → idealMvPowerSeries K fun _ : ν => n}
    (hD : (submoduleDep p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ submoduleDep p (fun _ : ν => n) K 1 k')
    (hB : ∀ j < s, (submoduleDep p (fun _ : ν => n) K 1 k ⊓ submoduleDep p (fun _ : ν => n) K τ (γ j)).map
      ψ.toLinearMap ≤ submoduleDep p (fun _ : ν => n) K 1 k' ⊓ submoduleDep p (fun _ : ν => n) K τ' (γ' j))
    (h0 : (Arithmetic.submoduleInProof_15 p K n k r).map ψ.toLinearMap ≤ Arithmetic.submoduleInProof_15 p K n k' r')
    (hU : ∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) :
    (Arithmetic.null p K n k r τ γ U s).map ψ.toLinearMap ≤ Arithmetic.null p K n k' r' τ' γ' U' s := by
  suffices ∀ j ≤ s,
      (Arithmetic.null p K n k r τ γ U j).map ψ.toLinearMap ≤ Arithmetic.null p K n k' r' τ' γ' U' j
      from
    this s le_rfl
  intro j hj
  induction j with
  | zero => simp [Arithmetic.null]
  | succ j ih =>
    have ih := ih (Nat.le_of_succ_le hj)
    rw [Arithmetic.null, Arithmetic.null, Submodule.map_sup]
    refine sup_le_sup ih ((Submodule.map_inf_le _).trans (inf_le_inf (hB j hj) ?_))
    refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
    rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup]
    have hspanImpl : (Submodule.span K {U j f}).map ψ.toLinearMap ≤ Submodule.span K {U' j f} := by
      rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
      exact hU j hj f
    exact mul_le_mul' (sup_le_sup (sup_le_sup hspanImpl h0) ih) hD

theorem submoduleDepBound_12 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ)
    (τ : ν → ℝ) {δ : ℝ} (γ : ℝ) (hδ : 0 ≤ δ) :
    submoduleDep p (fun _ : ν => n) K 1 k ⊓ submoduleDep p (fun _ : ν => n) K τ γ ≤
      submoduleDep p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k) := by
  intro Q hQ
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hQ
  rw [depIffSupport] at h1 h2 ⊢
  intro a ha
  rw [addIdentity_154]
  linarith [mul_le_mul_of_nonneg_left (h1 a ha) hδ, h2 a ha]

theorem arithmeticBound_13 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ν κ : Type}
    {d n : ℕ} (k : ℕ) (ψ : idealMvPowerSeries K (fun _ : ν => n) →ₐ[K] idealMvPowerSeries K (fun _ : ν => n))
    (e : Fin d → Fin d → WittVector p K) (r r' : Pt p (κ × Fin d) (idealMvPowerSeries K fun _ : ν => n))
    (h : ∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* idealMvPowerSeries K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) :
    (Arithmetic.submoduleInProof_15 p K n k r).map ψ.toLinearMap ≤ Arithmetic.submoduleInProof_15 p K n k r' := by
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨wittVectorAevalIdentity_2 p K κ d n e P, submoduleDepMembership_17 p κ d n k e hP, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, wittVectorIdentity_75, ← AlgHom.comp_apply, wittVectorIdentity_46]
  refine DFunLike.congr_fun (evalIdentity_5 n fun l j hj => ?_) P
  rw [MvPolynomial.algebraMap_eq]
  exact (h l.1 l.2 j hj).symm

end ExplicitBounds.DiscrNeZeroZsmulEqMulTheory
