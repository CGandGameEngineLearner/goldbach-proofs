import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.SubmoduleSpan
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.GrpOverMemSubmoduleDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

section

noncomputable section

namespace ExplicitBounds.DepRelTheory

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ExplicitBounds.DepFactTheory
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory (elimInrDep_2 aevalIdentityEqRename wittVectorEqAevalIdentity renameMemSubmoduleDep
  finsuppIdentity_5 finsuppEqMul)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section Renaming

variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {naturalInProof_37 : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

private theorem depIdentity_25 (φ : κ → ι) (h : ∀ k, naturalInProof_37 k = dep (φ k)) (z : Pt p ι S) :
    ev K naturalInProof_37 (fun k => z (φ k)) = (ev K dep z).comp (rename (elimInrDep_2 φ h)) :=
  MvPolynomial.algHom_ext fun _ => by simp only [AlgHom.comp_apply, rename_X, depEqCoeff]; rfl

private theorem renameMemDep (φ : κ → ι) (h : ∀ k, naturalInProof_37 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ}
    {Q : idealMvPowerSeries K naturalInProof_37} (hQ : Q ∈ submoduleDep_3 p naturalInProof_37 K (fun k => ω (φ k)) γ) :
    rename (elimInrDep_2 φ h) Q ∈ submoduleDep_3 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  change γ ≤ asIdealEqP p ω _
  rw [finsuppIdentity_5]
  exact hQ (mem_support_iff.2 hb)

end Renaming

private theorem grpOverEqAeval_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (Arithmetic.modularFormCard.LtImpl r) ℤ) :
    grpOver p (arithmeticInProof_62 r m) K (map (Int.castRingHom K) f) =
      (aeval (aevalIdentity p (arithmeticInProof_62 r m) K) f).coeff 0 ^ p ^ m := by
  have : CharP (idealMvPowerSeries K (arithmeticInProof_62 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (idealMvPowerSeries K (arithmeticInProof_62 r m)) p := ExpChar.prime Fact.out
  have h : (grpOver p (arithmeticInProof_62 r m) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (idealMvPowerSeries K (arithmeticInProof_62 r m)) p m).comp
        (WittVector.constantCoeff.comp (aeval (aevalIdentity p (arithmeticInProof_62 r m) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast C a, map_intCast, map_intCast]) fun l => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, grpOver, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, iterateFrobenius_def] at this
  exact this

theorem grpOverMemSubfield (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7) (hk : 1 ≤ k) :
    grpOver p (arithmeticInProof_62 r m) (PrimeFieldClosure p) (map (Int.castRingHom _) (Arithmetic.modularFormCard.rel r j)) ∈
      submoduleArithmetic_3 p (PrimeFieldClosure p) r m k := by
  have : CharP (PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeFieldClosure p)).injective p
  let v : elimInr fun _ : Fin 7 => m + 1 := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin 7 => m + 1).support =
      {Finsupp.single v (p ^ m)} :=
    support_X_pow v _
  have hdegImpl : asIdealEqP p 1 (Finsupp.single v (p ^ m)) = 1 := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rw [finsuppEqMul, natDegreeBound]
    simp [v, pow_succ]
    field_simp
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (depIffSupport_3 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    rw [ha, hdegImpl]
  · refine (depIffSupport (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    rw [ha, hdegImpl]
    exact_mod_cast hk
  · rw [grpOverEqAeval_3, AlgHom.toLinearMap_apply, map_pow, depEqCoeff]
    rfl

section Copy

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

omit [Fact p.Prime] in
private theorem boxEqRename :
    boxInProof_3 p K d r m i = rename (elimInrDep_2 (fun y : Arithmetic.modularFormCard.LtImpl r => (y, i)) (naturalInProof_37 := arithmeticInProof_62 r m)
      (dep := arithmeticInProof_87 d r m) fun _ => rfl) :=
  aevalIdentityEqRename (p := p) _

private theorem wittVectorEqAevalIdentity_4 (y : Arithmetic.modularFormCard.LtImpl r) :
    WittVector.map (boxInProof_3 p K d r m i).toRingHom (aevalIdentity p (arithmeticInProof_62 r m) K y) =
      aevalIdentity p (arithmeticInProof_87 d r m) K (y, i) := by
  rw [boxEqRename]
  exact wittVectorEqAevalIdentity _ y

private theorem boxIdentity_15 :
    Pt.map (boxInProof_3 p K d r m i : idealMvPowerSeries K (arithmeticInProof_62 r m) →+* idealMvPowerSeries K (arithmeticInProof_87 d r m))
      (placeCarrier p K r m) = fun j => arithmeticInProof_158 p K d r m (j, i) := by
  funext j
  unfold Pt.map placeCarrier arithmeticInProof_158
  rw [aeval_def, aeval_def, eval₂_comp_left,
    RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact wittVectorEqAevalIdentity_4 p K d r m i y

end Copy

theorem subfieldBound_2 (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d) :
    (submoduleArithmetic_3 p (PrimeFieldClosure p) r m k).map (boxInProof_3 p (PrimeFieldClosure p) d r m i).toLinearMap ≤
      submoduleArithmetic_4 p (PrimeFieldClosure p) d r m k := by
  rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
  let φ := elimInrDep_2 (fun j : Fin 7 => (j, i)) (naturalInProof_37 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl
  refine ⟨rename φ A, ⟨renameMemDep (ω := 1) _ _ hA.1, renameMemSubmoduleDep (ω := 1) _ hA.2⟩, ?_⟩
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, subfieldIdentity,
    boxIdentity_15, depIdentity_25 (naturalInProof_37 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl),
    AlgHom.comp_apply]

theorem boxEqGrpOver (p : ℕ) [Fact p.Prime] (d r m : ℕ) (i : Fin d)
    (f : MvPolynomial (Arithmetic.modularFormCard.LtImpl r) (PrimeFieldClosure p)) :
    boxInProof_3 p _ d r m i (grpOver p (arithmeticInProof_62 r m) _ f) =
      grpOver p (arithmeticInProof_87 d r m) _ (rename (fun y => (y, i)) f) := by
  have key : (boxInProof_3 p (PrimeFieldClosure p) d r m i).comp (grpOver p (arithmeticInProof_62 r m) _) =
      (grpOver p (arithmeticInProof_87 d r m) _).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow,
      ← wittVectorEqAevalIdentity_4 p _ d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

theorem boxMemSubmoduleDep (p : ℕ) [Fact p.Prime] (d r m : ℕ) (i : Fin d) (τ : Arithmetic.modularFormCard.LtImpl r → ℝ) (x :
    ℝ)
    (Q : idealMvPowerSeries (PrimeFieldClosure p) (arithmeticInProof_62 r m)) (hQ : Q ∈ submoduleDep p (arithmeticInProof_62 r m) _ τ x) :
    boxInProof_3 p _ d r m i Q ∈ submoduleDep p (arithmeticInProof_87 d r m) _ (fun y => τ y.1) x := by
  rw [boxEqRename]
  exact renameMemSubmoduleDep (ω := fun y : Arithmetic.modularFormCard.LtImpl r × Fin d => τ y.1) _ hQ

end ExplicitBounds.DepRelTheory
