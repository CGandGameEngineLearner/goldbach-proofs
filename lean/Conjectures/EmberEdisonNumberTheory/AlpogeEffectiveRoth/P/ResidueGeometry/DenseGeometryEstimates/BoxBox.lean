import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_9

theorem zModIdentity_161 {N n : ℕ} [NeZero N] {Δ : Type} {E : MixedSampleSpace → Fin n → ZMod N} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E)
    (hi : Indep E Z) : ∃ E' : MixedSampleSpace → Fin (n + 1) → ZMod N, IsUniformLocal E' ∧ Indep E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF, hFi⟩ := isRatLeSqrt (ZMod N) (hE.1.evalEqZero hi.2.1)
  have hFE : Indep F E := hFi.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule F) (ExportDependsOnTheory.submoduleInjective E Z)
  have hu : IsUniformLocal (pairVariables E F) := indepIff.2 ⟨hE, hF, hFE.symm⟩
  have hEF : Indep (pairVariables E F) Z := (hFi.elimInProof hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (ExportDependsOnTheory.submoduleInjectiveSubmodule Z)
  let e : (Fin n → ZMod N) × ZMod N ≃ (Fin (n + 1) → ZMod N) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ZMod N) x.1 x.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }
  refine ⟨fun ω => e (pairVariables E F ω), ExportDependsOnTheory.submoduleIndep hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (ExportDependsOnTheory.submoduleInjectiveSubmodule Z), fun ω a => ?_⟩
  simp [e, pairVariables]

end PrimeNeZeroCondition_9

theorem boxBox (labelInProof_2 : PrimeNeZeroCondition_47) (labelInProof : PrimeNeZeroCondition_43) : PrimeNeZeroCondition_9 := by
  intro p _ _ W _ n k l θ R t J η δ D L q _ c I u i v hN hP hq hq2Impl hη hI hu hA hk hlk hvImpl hinj
  have hsub : (c.box i).I ⊆ I := by
    intro x hx
    simp only [Box.I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [(c.topIdentity i).1]
      exact hI i (by omega)
    · rw [(c.topIdentity i).2]
      exact hI (i + 1) (by omega)
  have label : ∀ a, IsFixedByStabilizer (submoduleSize I) ((c.box i).g (v a) • u) := fun a =>
    (hu.smul _).mono fun ω ω' e => ((((c.box i).supportEqAlgebraMap (v a)).mono hsub).fderivIdentity).2 ω ω' e
  have hcP : Function.Injective fun a => ((v a : ℤ) : ZMod p) := fun a b h => hinj (by simpa using h)
  have hcKImpl : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hcP ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa only [map_intCast] using h))
  refine ⟨submoduleMatrix_7 (injectiveAlgebraicClosure hcKImpl label 0) _, fun E hE hi => ?_⟩
  obtain ⟨E', hEImpl, hi', hHEHi⟩ := PrimeNeZeroCondition_9.zModIdentity_161 hE hi
  have hf : IsDeterminedBy (fun ω (a : Fin (n + 1)) => submoduleInProof_2 (p ^ n) (lieLeNorm (c.X a)) ω) (submoduleSize I) := fun ω ω' e => funext fun a => by
    have h := congrFun e ⟨c.name a, hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [submoduleInProof_2, lieLeNorm, MvPolynomialReflMoveIntegerCases.X, coordVar, submoduleSize] at h ⊢
    rw [h]
  have hE'' : IsUniformLocal (fun ω a => E' ω a + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X a)) ω) := (ENNRealIsDenseTheory.shift hEImpl hi' hf).1
  have hi'' : Indep (fun ω a => E' ω a + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X a)) ω) (submoduleSize I) := (ENNRealIsDenseTheory.shift hEImpl hi' hf).2
  have s0 : submoduleZMod_26 E' i 0 = E := by
    funext ω a
    simp [submoduleZMod_26, hHEHi]
  have hValueNeZero_29 : submoduleZMod_26 (fun ω a => E' ω a + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X a)) ω) i 0 =
      fun ω a => E ω a + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X a)) ω := by
    funext ω a
    simp [submoduleZMod_26, hHEHi]
  have ht : 0 < t := by linarith [hN.existsNeZeroInjective.2.1]
  have one := labelInProof_2 L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    hcP hEImpl hi' label
  have two := labelInProof_2 L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    hcP hE'' hi'' label
  rw [s0] at one
  rw [hValueNeZero_29] at two
  have evalBoundInProof := distBound_19 p hcKImpl
    (fun a => univInProof L n (submoduleZMod_26 (fun ω a => E' ω a + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u)
    (fun a => univInProof L n (submoduleZMod_26 E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0
  have sum := Finset.sum_le_card_nsmul Finset.univ _ (δ + 1 / 2) fun a _ =>
    labelInProof L c i (v a) hN hP hq hq2Impl hI hu hA (hvImpl a) hEImpl hi'
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have mid : dist ((k : ℝ≥0)⁻¹ • hZImpl p (fun a => (v a : ℤ)) (fun a =>
        univInProof L n (submoduleZMod_26 (fun ω a => E' ω a + submoduleInProof_2 (p ^ n) (lieLeNorm (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u) 0)
      ((k : ℝ≥0)⁻¹ • hZImpl p (fun a => (v a : ℤ)) (fun a =>
        univInProof L n (submoduleZMod_26 E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0) ≤ δ + 1 / 2 := by
    rw [RadialMetricAction.distIdentity, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk0Impl]
    exact evalBoundInProof.trans sum
  have h2t : 2 / t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    linarith [hN.existsNeZeroInjective.2.1]
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ 2 / t + (δ + 1 / 2) + 2 / t := add_le_add (add_le_add (by rw [dist_comm]; exact two) mid) one
    _ ≤ δ + 2 := by linarith

end Arithmetic.E.DenseGeometryEstimates
