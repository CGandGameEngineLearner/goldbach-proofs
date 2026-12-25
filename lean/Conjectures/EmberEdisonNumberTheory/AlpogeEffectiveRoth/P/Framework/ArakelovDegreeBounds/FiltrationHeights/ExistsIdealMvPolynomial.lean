module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.GeneralPosition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsSubTheory
open BinaryForms SubmoduleSystem.Sub

section Ring
variable {A : Type} [CommRing A] {g : Matrix (Fin 2) (Fin 2) A} {e : ℕ}

theorem powDvdMatrix_4 (i j : Fin e) : g 0 1 ^ ((j : ℕ) - i) ∣ symPowMatrix g e i j := by
  rw [symPowMatrix, coeff_mul]
  refine Finset.dvd_sum fun p hp => Dvd.dvd.mul_right ?_ _
  have hp : p.1 ≤ i := Nat.le.intro (by simpa using hp)
  rw [rowPolynomial, add_pow, finsetSum_coeff]
  refine Finset.dvd_sum fun m _ => ?_
  rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_mul_C, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · exact ((pow_dvd_pow _ (by omega)).mul_left _).mul_right _
  · simp

theorem matrixEqZero_57 (h : g 0 1 = 0) {i j : Fin e} (hij : i < j) : symPowMatrix g e i j = 0 := by
  have := powDvdMatrix_4 (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at this

theorem matrixEqPow_7 (a c : A) (j i : Fin e) :
    symPowMatrix !![1, a; 0, c] e j i = a ^ ((i : ℕ) - j) * (i : ℕ).choose j * c ^ (e - 1 - i) := by
  have l : rowPolynomial !![1, a; 0, c] 0 = X + C a := by simp [rowPolynomial]
  have l' : rowPolynomial !![1, a; 0, c] 1 = C c := by simp [rowPolynomial]
  rw [symPowMatrix, l, l', ← C_pow, coeff_mul_C, coeff_X_add_C_pow]

def aevalIdentity_10 (a c : A) (q e : ℕ) : Matrix (Fin q) (Fin e) A := trunc A q e * symPowMatrix !![1, a; 0, c] e

theorem truncEqCastLE {q : ℕ} (h : q ≤ e) {ι : Type} (t : Matrix (Fin e) ι A) (j : Fin q) (i : ι) :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j.castLE h) (fun k _ hk => ?_) (by simp)]
  · simp [trunc]
  · rw [trunc, ite_eq_right fun e => hk (Fin.ext e.symm), zero_mul]

theorem aevalIdentityEqPow {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    aevalIdentity_10 a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  rw [aevalIdentity_10, truncEqCastLE h, matrixEqPow_7]
  rfl

theorem aevalIdentityIdentity_45 {q : ℕ} (h : q ≤ e) (a c : ℕ) : intMatrixCast ℚ (aevalIdentity_10 (a : ℤ) c q e) = aevalIdentity_10 (a : ℚ) c q e := by
  ext j i
  simp [aevalIdentityEqPow h]

theorem powDvdAevalIdentity {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (aevalIdentity_10 a c q e * symPowMatrix g e) j i := by
  rw [aevalIdentity_10, Matrix.mul_assoc, ← matrixIdentity_16, truncEqCastLE h]
  simpa [Matrix.mul_apply] using powDvdMatrix_4 (g := g * !![1, a; 0, c]) (j.castLE h) i
end Ring

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem truncLe {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (piSubspace U).map t ≤ piSubspace V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (iffEquivIdentity _ _).2 fun k => ?_
  have : (fun _ : Unit => arithmeticAction M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [arithmeticActionEqSum]
  rw [this]
  refine (V k).1.sum_mem fun i _ => ?_
  by_cases hi : t k i = 0
  · rw [hi, zero_smul]; exact (V k).1.zero_mem
  · exact (V k).1.smul_mem _ (h k i hi ((iffEquivIdentity _ _).1 hx i))

def aevalEqZero_4 (z : M.F) (R e : ℕ) : M.Sub (Fin e) := piSubspace fun j : Fin e => z.step (R - j)
def existsIdealMvPolynomial (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) := (aevalEqZero_4 z R e).map (symPowMatrix g e)

variable {g g' γ : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem submoduleSystemSubEq_2 : existsIdealMvPolynomial 1 z R e = aevalEqZero_4 z R e := by rw [existsIdealMvPolynomial, matrixEqOne_3, SubmoduleSystem.Sub.matrixEqS]

theorem zModBound_2 (hg : g.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) : existsIdealMvPolynomial g' z R e ≤ existsIdealMvPolynomial g z R e := by
  have e₁ : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit).symm
  have e₂ : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.mul_smul]
    simp [Matrix.mul_apply, h]
  rw [existsIdealMvPolynomial, e₁, matrixIdentity_16, ← SubmoduleSystem.Sub.hIdentity]
  refine monoIdentity _ (truncLe fun k i hk => z.anti (sub_le_sub_left ?_ _))
  exact_mod_cast not_lt.1 fun hlt => hk (matrixEqZero_57 e₂ hlt)

theorem leAntisymmHgEq (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    existsIdealMvPolynomial g' z R e = existsIdealMvPolynomial g z R e :=
  le_antisymm (zModBound_2 hg h) (zModBound_2 hg' (by linear_combination -h))

theorem comapSubmoduleIdentity_80 (hγ : γ.det ≠ 0) : (existsIdealMvPolynomial (g * γ) z R e).comap (symPowMatrix γ e) = existsIdealMvPolynomial g z R e := by
  rw [existsIdealMvPolynomial, matrixIdentity_16, ← SubmoduleSystem.Sub.hIdentity, algebraMapEqI,
    comapSubmoduleEqBot (Matrix.nonsing_inv_mul _ (matrixNeZero_2 hγ e).isUnit), sup_bot_eq, existsIdealMvPolynomial]

theorem comapSubmoduleIdentity_54 (hz : IsIntegerStepWithin z R) (he : 2 * R ≤ e) : aevalEqZero_4 z R e = (mulEqPrime z R).comap (trunc K (2 * R) e) := by
  have arithmeticActionEqCastLE : ∀ x : Fin e → M.W, arithmeticAction M.W (trunc K (2 * R) e) x = fun j => x (j.castLE he) := fun x =>
    arithmeticActionIdentity_10 _ _ (fun j => by simp [trunc]) (fun j i h => by simpa [trunc] using fun e => h (Fin.ext e.symm)) x
  refine aEqB fun x => ?_
  rw [submoduleSystemIffArithmeticAction, arithmeticActionEqCastLE, aevalEqZero_4, mulEqPrime, iffEquivIdentity, iffEquivIdentity]
  refine ⟨fun h j => h (j.castLE he), fun h j => ?_⟩
  rcases lt_or_ge (j : ℕ) (2 * R) with hj | hj
  · exact h ⟨j, hj⟩
  · have hj : 2 * (R : ℝ) ≤ (j : ℕ) := by exact_mod_cast hj
    rw [top_le_iff.1 (hz.2.1.ge.trans (z.anti (show (R : ℝ) - (j : ℕ) ≤ -R by linarith)))]
    exact xMemSub _

theorem comapSubmoduleIdentity_38 {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a]) (hz : IsIntegerStepWithin z R)
    (he : 2 * R ≤ e) : existsIdealMvPolynomial g z R e = (mulEqPrime z R).comap (aevalIdentity_10 a c (2 * R) e) := by
  have hγ : (!![1, a; 0, c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simpa using hc
  rw [← comapSubmoduleIdentity_80 hγ, aevalIdentity_10, ← comapEqV, ← comapSubmoduleIdentity_54 hz he, ← submoduleSystemSubEq_2,
    leAntisymmHgEq (g := 1) (by simp) (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ)]
  simp [Matrix.mul_apply, h, mul_comm]

variable {k : ℕ} {D D' : Data M k}

theorem lamIdentity_7 (D : Data M k) (e : ℕ) : D.sections e = ⨅ v, existsIdealMvPolynomial (D.g v) (D.z v) (D.R v) e := rfl

theorem lamIdentityIInfCongrEq (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.sections e = D.sections e := by
  rw [lamIdentity_7, lamIdentity_7, hz, hR]
  exact iInf_congr fun v => leAntisymmHgEq (D.det v) (D'.det v) (by rw [hg, mul_comm])

theorem hpDataEq (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) {p : K × K} (hp : D.subalgebraMvPolynomial p) :
    D'.subalgebraMvPolynomial p ∧ D'.ringHomBound p = D.ringHomBound p := by
  have hp' : D'.subalgebraMvPolynomial p := ⟨hp.1, fun v => by rw [Data.natDegreeNeEval, hg]; exact hp.2 v⟩
  refine ⟨hp', L2Filtration.ext (funext fun a => ?_)⟩
  have idx : D'.sectionCoeffCountAt a = D.sectionCoeffCountAt a := by rw [Data.sectionCoeffCountAt, Data.sumR, hR]; rfl
  rw [D'.stepEqComapDistinct hp', D.stepEqComapDistinct hp, lamIdentityIInfCongrEq hg hz hR, idx]

theorem lastIdentity_3 (D : Data M (k + 1)) (D₀ : Data M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) (e : ℕ) :
    D.sections e = D₀.sections e ⊓ existsIdealMvPolynomial (D.g (Fin.last k)) (D.z (Fin.last k)) (D.R (Fin.last k)) e := by
  have statement_eq_proof_type : ∀ v, existsIdealMvPolynomial (D₀.g v) (D₀.z v) (D₀.R v) e = existsIdealMvPolynomial (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e :=
    fun v => by rw [hz, hR]; exact leAntisymmHgEq (D.det _) (D₀.det v) (by rw [hg, mul_comm])
  rw [lamIdentity_7, lamIdentity_7]
  simp only [statement_eq_proof_type]
  refine le_antisymm (le_inf (le_iInf fun v => iInf_le _ _) (iInf_le _ _)) (le_iInf fun v => ?_)
  cases v using Fin.lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]

theorem sumIdentity_125 (D : Data M k) (he : 2 * D.sumR ≤ e) :
    FiniteMassSubmoduleSystem.rank (D.sections e) = (e - 2 * D.sumR) * M.mass + ∑ v, ((D.z v).firstMoment + D.R v * M.mass) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.addEqSum_2]
  push_cast
  ring

theorem addIdentity_204 (hz : IsIntegerStepWithin z R) : FiniteMassSubmoduleSystem.rank (mulEqPrime z R) = z.firstMoment + R * M.mass := by
  rw [mulEqPrime, sumIdentity_7, hz.addEqRange, ← Fin.sum_univ_eq_sum_range fun i => FiniteMassSubmoduleSystem.rank (z.step (R - i))]

end FromColsSubTheory
end ArithmeticProofFramework
