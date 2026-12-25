module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.ShiftAddBotMem
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.BaseGeometryExistence.HdiagDiagonal

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.EvalIdentityCastNeZeroCondition
open SubmoduleSystem SubmoduleSystem.Sub
variable (A : ArithmeticGaussianGeometry) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem comapSubmoduleEqBot_9 [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toSubmoduleSystem.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) :
    X ⊓ comap (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have hK := (A.pl ℓ).T.inf_comap_mem_C (q • (1 : Matrix ι ι ℤ)) X hX ⊥ ((A.pl ℓ).T.bot_mem' ι)
  refine le_bot_iff.1 ((iffStrictSub (padicValInt ℓ q) hK ((A.pl ℓ).T.bot_mem' ι)).1 ?_)
  rw [← A.map_smul_eq_scale_padicValInt ℓ _ hK q hq, subEqBot_4]
  exact comapSubmoduleIff_3.2 inf_le_right
theorem comapSubmoduleEqBot_6 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X : (A.pl ℓ).T.toSubmoduleSystem.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ comap t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, e⟩ := mulEqFactorial_2 ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (comapSubmoduleEqBot_9 A ℓ hq hX).le)
  rw [← e, ← comapEqV]
  exact monotoneSetoid t bot_le
theorem relIdentity_60 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X Y : (A.pl ℓ).T.toSubmoduleSystem.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.relIdentity_31 t (comapSubmoduleEqBot_6 A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem injectiveMulVec_5 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := fun v w h =>
  sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hp (by rw [Matrix.mulVec_sub, h, sub_self]))
theorem relIdentity_35 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.toSubmoduleSystem.Sub ι} (hY : Y ∈ (A.pl ℓ).T.C ι)
    (h : Y ≤ (A.pl ℓ).T.o.pow ι) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) + (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (monoIdentity p h) (arithmeticActionSumMemLe p _),
    relIdentity_60 A ℓ (injectiveMulVec_5 hp) (hSSIdentityMem _) hY]
theorem relEqPadicValInt_2 {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.map_smul_eq_scale_padicValInt ℓ _ (hSSIdentityMem _) q hq, relEqENNReal_22 _ (Nat.cast_nonneg _)]
  simp
theorem matrixIdentity_650 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} (U : M.Sub Unit) (i : ι) (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).comap (matrixInProof_76 R fun _ => i) := by
  have hact : ∀ x : ι → M.W,
      arithmeticAction M.W (Matrix.diagonal (Function.update 1 i q)) x = Function.update x i (q • x i) := fun x => by
    funext k
    by_cases hk : k = i <;> simp [arithmeticActionEqSum, Matrix.diagonal_apply, hk]
  refine le_antisymm (le_inf (arithmeticActionSumMemLe _ _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun _ => x i, aevalMemSubmodule_3.2 fun _ => aevalMemSubmodule_3.1 hx i, ?_⟩
    funext u
    simp [actIdentity, arithmeticActionEqEval, arithmeticActionIdentity_19, hact]
  · rintro y ⟨hy, z, hz, e⟩
    refine ⟨Function.update y i (z ()), aevalMemSubmodule_3.2 fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · simpa [hk] using aevalMemSubmodule_3.1 hz ()
      · simpa [hk] using aevalMemSubmodule_3.1 hy k
    · have := congrFun e ()
      simp only [actIdentity, arithmeticActionEqEval, arithmeticActionIdentity_19, Pi.smul_apply] at this
      simp [hact, this]
theorem relEqPadicValInt {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) = (padicValInt ℓ p.det : ℕ) := by
  have := Fact.mk ℓ.2
  have hmul : ∀ a b : Matrix ι ι ℤ, a.det ≠ 0 →
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map (a * b)) =
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a) +
          (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map b) := fun a b ha => by
    rw [← hIdentity, relIdentity_35 A ℓ ha ((A.pl ℓ).T.map_mem_C b _ (hSSIdentityMem _)) (arithmeticActionSumMemLe b _)]
  refine hdiagDiagonal (fun p => (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
    (padicValInt ℓ p.det : ℕ)) ?_ (fun i q hq => ?_) (fun i j c hij => ?_) (fun a b ha hb h h' => ?_)
    (fun c a hc ha h h' => ?_) hp
  · simp [Sub.matrixEqS, MeasuredSubmoduleSystem.relEqZero_2]
  · have hsplit : matrixInProof_76 ℤ (fun _ : Unit => i) * (matrixInProof_76 ℤ fun _ : Unit => i).transpose = 1 :=
      matrixEqOne_21 (Function.injective_of_subsingleton _)
    rw [matrixIdentity_650, MeasuredSubmoduleSystem.rel_inf, ← MeasuredSubmoduleSystem.relIdentity_6, powEqObj hsplit, relEqPadicValInt_2 A ℓ hq]
    simp [Finset.prod_update_of_mem]
  · have hinv : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
    simp [powEqObj hinv, MeasuredSubmoduleSystem.relEqZero_2, Matrix.det_transvection_of_ne i j hij]
  · rw [hmul a b ha, h, h', Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have hc' : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hc
    rw [← one_mul a, ← smul_mul_assoc, hmul _ a hc', h, Matrix.det_mul, padicValInt.mul hc' ha, Nat.cast_add] at h'
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h'

end ArithmeticProofFramework.EvalIdentityCastNeZeroCondition
