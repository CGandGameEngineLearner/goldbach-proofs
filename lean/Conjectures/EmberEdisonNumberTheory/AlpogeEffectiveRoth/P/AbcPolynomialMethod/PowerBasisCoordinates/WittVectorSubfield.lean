import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.ArithmeticNullCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.ArithmeticBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.SumEqCastRingHom
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.InstCharZeroAdjoinRoot

section

noncomputable section

namespace ExplicitBounds.DiscrNeZeroZsmulEqMulTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField

private theorem depBound_9 {p : ℕ} [Fact p.Prime] {K ν : Type} [Field K] {n : ℕ} {ω : ν → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDep p (fun _ : ν => n) K ω γ ≤ submoduleDep p (fun _ : ν => n) K ω γ' :=
  restrictSupport_mono K fun _ ha => (show _ ≤ γ from ha).trans h

private theorem unfoldSubmoduleLe (p : ℕ) [Fact p.Prime] {K ν κ : Type} [Field K] (n : ℕ) {k k' : ℕ}
    (hk : k ≤ k') (r : Pt p κ (idealMvPowerSeries K
        fun _ : ν => n)) : Arithmetic.submoduleInProof_15 p K n k r ≤ Arithmetic.submoduleInProof_15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (depBound_9 (by exact_mod_cast hk)))

private theorem kBound_14 (k : ℕ) : k ≤ explicitBounds_14 k :=
  (Nat.le_self_pow two_ne_zero k).trans (powBoundInProof_260 k)

private theorem submoduleDepBound_27 (p : ℕ) [Fact p.Prime] {K ι : Type} [Field K] {d n : ℕ}
    (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ) (γ : ℝ) :
    (submoduleDep p (fun _ : ι × Fin d => n) K (fun q => ω q.1) γ).map
      (wittVectorAevalIdentity_2 p K ι d n c).toLinearMap ≤
        submoduleDep p (fun _ : ι × Fin d => n) K (fun q => ω q.1) γ := by
  conv_lhs => rw [submoduleDep, restrictSupport_eq_span]
  rw [Submodule.map_span_le]
  rintro _ ⟨a, ha, rfl⟩
  exact restrictSupport_mono K (fun b hb => (show asIdealEqP p _ b = _ from hb).trans_le ha)
    (monomialMemSubmoduleDep_2 p K ι d n c ω a)

private theorem grpOverIdentity_48 (p : ℕ) [Fact p.Prime] {K ι : Type} [Field K]
    [CharP K p] {d n : ℕ} (δ : WittVector p K) (w : Fin d → Fin d → WittVector p K)
    (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf)
    (l : ι) (ε : ℤ) (hε : ε * ε = 1) :
    ∃ t : K, wittVectorAevalIdentity_2 p K ι d n (fun q a => δ * w q a)
        (∏ i, grpOver p (fun _ : ι × Fin d => n) K (X (l, i))) =
      t • grpOver p (fun _ : ι × Fin d => n) K
        (map (Int.castRingHom K) (C ε * rename (fun a => (l, a)) Nf)) := by
  set φ : WittVector p K →+* K := (iterateFrobenius K p (n - 1)).comp WittVector.constantCoeff
  have hφ : ∀ x : WittVector p K, x.coeff 0 ^ p ^ (n - 1) = φ x := fun _ => rfl
  have key : (∏ i : Fin d, ∑ a : Fin d, C (φ (w i a)) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
    rw [← RingHom.ext_int (φ.comp (Int.castRingHom _)) (Int.castRingHom K), ← map_map, ← hN]
    simp [map_prod, map_sum]
  have aevalEqEvalEval : (∏ i : Fin d, ∑ a : Fin d, C (φ (δ * w i a)) * X (l, a) :
      MvPolynomial (ι × Fin d) K) =
      (φ δ ^ d * ε : K) • map (Int.castRingHom K) (C ε * rename (fun a => (l, a)) Nf) := by
    simp only [map_mul φ, C_mul, mul_assoc, ← Finset.mul_sum]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, key,
      map_mul, map_C, map_rename, smul_eq_C_mul, eq_intCast, ← mul_assoc, ← C_pow, ← C_mul,
      mul_assoc, ← Int.cast_mul, hε, Int.cast_one, mul_one]
  refine ⟨φ δ ^ d * ε, ?_⟩
  rw [map_prod]
  simp only [grpOverIdentity_28, hφ]
  rw [← map_prod, aevalEqEvalEval, map_smul]

private theorem inverseIdentity_5 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} {p : ℕ} [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ Δ)
    (hcoImpl : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ))
    (σ : 𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)) (x : 𝓞 F) :
    ∑ a : Fin d, Ring.inverse (Δ : WittVector p (ResidueGeometry.PrimeFieldClosure p)) * σ (θ ^ (a : ℕ)) *
      (co x a : WittVector p (ResidueGeometry.PrimeFieldClosure p)) = σ x := by
  have hu := ExplicitBounds.WittVectorSubfieldCarrier.isUnitWittVector_2 p (ResidueGeometry.PrimeFieldClosure p) Δ hp
  simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (σ _), ← zsmul_eq_mul, ← map_zsmul, ← map_sum,
    ← hcoImpl, map_mul, map_intCast]
  exact Ring.inverse_mul_cancel_left _ _ hu

theorem wittVectorSubfield_12 {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] {n s k : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} {Nf : MvPolynomial (Fin d) ℤ}
    {ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ} {z : ι → 𝓞 F} {ρ : κ → MvPolynomial ι (𝓞 F)}
    {u : ℕ → ι} {g : ℕ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} {p : ℕ} [Fact p.Prime]
    {σ : Fin d → (𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))} (hT : NumberFieldPolynomialFinrankEqNull F d θ f Δ co)
    (hEvalEqNorm : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (hdegImpl : ∀ i, (ρ i).totalDegree ≤ k)
    (hrel : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (aevalIdentity_19 (Δ : 𝓞 F) (k + 1) (ρ i)))
    (hp : ¬ (p : ℤ) ∣ Δ)
    (hσ : ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (hvan : ArithmeticNullCondition p n s (explicitBounds_14 k) ρ'
      (fun q => τ q.1 + arithmeticInProof_66 k) (fun j => γ j + arithmeticInProof_66 k * k)
      (mvPolynomialInProof_414 co Nf z u) g (fun q => co (z q.1) q.2)) :
    ArithmeticNullCondition_2 p n s k σ z ρ u g τ γ := by
  intro G hG
  set c : Fin d → Fin d → WittVector p (ResidueGeometry.PrimeFieldClosure p) := fun q a =>
    Ring.inverse (Δ : WittVector p (ResidueGeometry.PrimeFieldClosure p)) * σ q (θ ^ (a : ℕ))
  have hk : (k : ℝ) ≤ explicitBounds_14 k := by exact_mod_cast kBound_14 k
  have hδ : 0 ≤ arithmeticInProof_66 k := by unfold arithmeticInProof_66; positivity
  have hmapImpl := submoduleDepBound_27 p (K := ResidueGeometry.PrimeFieldClosure p) (ι := ι) (n := n) c
  have hD : (submoduleDep p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) 1 k).map
      (wittVectorAevalIdentity_2 p _ ι d n c).toLinearMap ≤
      submoduleDep p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) 1 (explicitBounds_14 k) :=
    (hmapImpl (fun _ => 1) k).trans (depBound_9 hk)
  have hB : ∀ j < s, (submoduleDep p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) 1 k ⊓
      submoduleDep p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (fun q => τ q.1) (γ j)).map
        (wittVectorAevalIdentity_2 p _ ι d n c).toLinearMap ≤
      submoduleDep p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) 1 (explicitBounds_14 k) ⊓
        submoduleDep p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (fun q => τ q.1 + arithmeticInProof_66 k)
          (γ j + arithmeticInProof_66 k * k) := by
    intro j _
    have e := submoduleDepBound_12 p (ResidueGeometry.PrimeFieldClosure p) (ι × Fin d) n k (fun q => τ q.1) (γ j) hδ
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hD) ?_)
    exact (inf_le_inf (hmapImpl (fun _ => 1) k) (hmapImpl τ (γ j))).trans e
  have h0 := (arithmeticBound_13 p k (wittVectorAevalIdentity_2 p _ ι d n c)
    (fun q b => Ring.inverse (Δ : WittVector p (ResidueGeometry.PrimeFieldClosure p)) ^ (k + 1) * σ q (θ ^ (b : ℕ)))
    (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
      (fun l => aevalIdentity p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (l, q.2)) (ρ q.1))
    (fun i => aeval (aevalIdentity p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ' i))
    (wittVectorIdentity_96 n k θ Δ ρ' ρ p σ hp hdegImpl hrel)).trans
      (unfoldSubmoduleLe p n (kBound_14 k) _)
  have hN := sumEqCastRingHom θ Nf p σ hEvalEqNorm hσ
  have hU : ∀ j < s, ∀ _ : Unit, wittVectorAevalIdentity_2 p _ ι d n c
      ((∏ i, grpOver p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (X (u j, i))) ^ g j) ∈
      Submodule.span (ResidueGeometry.PrimeFieldClosure p)
        (Set.singleton (grpOver p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p)
          (map (Int.castRingHom _) (mvPolynomialInProof_414 co Nf z u j)) ^ g j)) := by
    intro j _ _
    obtain ⟨t, ht⟩ := grpOverIdentity_48 p (n := n) _ (fun q a => σ q (θ ^ (a : ℕ)))
      Nf hN (u j) (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) (by split_ifs <;> norm_num)
    rw [map_pow, ht, smul_pow]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hvImpl := hvan _ (arithmeticBound_8 p hD hB h0 hU (Submodule.mem_map_of_mem hG))
  have hptImpl : (fun q : ι × Fin d => ∑ a : Fin d,
      WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (ResidueGeometry.PrimeFieldClosure p)) (c q.2 a) *
        wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) =
      fun q => σ q.2 (z q.1) := by
    funext q
    simp only [Algebra.algebraMap_self, WittVector.map_id, wittVector_2]
    exact inverseIdentity_5 hp hT.mulEqSupport (σ q.2) (z q.1)
  rw [← hptImpl, ← wittVectorIdentity_75]
  exact hvImpl

end ExplicitBounds.DiscrNeZeroZsmulEqMulTheory
