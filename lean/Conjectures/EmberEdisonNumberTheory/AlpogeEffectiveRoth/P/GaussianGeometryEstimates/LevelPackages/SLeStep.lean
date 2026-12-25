import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.UnivEqInl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelHZ
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.SupIdentityBoxEq
set_option maxRecDepth 100000

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

private theorem sLeStep_4 {L : Type*} [CompleteRankLattice L] (c : ℝ≥0) (x : L2Filtration L) {S : L}
    (h : S ≤ x.step 0) : S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [RadialMetricAction.valueEqZero_3, L2Filtration.stepEqBot]
  · rwa [L2Filtration.stepBoundInProof hc, zero_div]

private theorem sLeStep_3 {L : Type*} [CompleteRankLattice L] (x y : L2Filtration L) {S : L}
    (hx : S ≤ x.step 0) (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  simpa using (le_inf hx hy).trans (L2Filtration.stepBoundInProof_6 x y 0 0)

private theorem sumLeOne_2 (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type}

private theorem depInsert [DecidableEq ι] {dep : ι → ℕ} (r : FamElimInrDepNilData dep → ℝ≥0) (c : FamElimInrDepNilData dep)
    (s : Finset (FamElimInrDepNilData dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext ⟨⟨β, optionEquivLeftInProof_2⟩, j⟩
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem sLeStep_8 [DecidableEq ι] {K : LevelLevelData d n}
    {dep : ι → ℕ} [Fintype (FamElimInrDepNilData dep)] (h : K.AddBoundPowBoundLevelLamLevelData) (Z : matrixInProof_2 dep → submoduleInProof_63) (x : FamElimInrDepNilData dep →
        A.M.F)
    (r : FamElimInrDepNilData dep → ℕ) (N : ℕ) {e : ℝ} (he : 0 ≤ e)
    (hx : ∀ b, K.LevelCondition Z (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1)
    (hr : ∀ b, r b ≤ N) (s : Finset (FamElimInrDepNilData dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.LevelCondition Z (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => by simp [L2Filtration.stepEqBot]⟩
    have hw : (G.wt (n := n) dep 0 fun _ => (0 : ℝ≥0)) = 0 := by
      funext q
      simp [G.wt]
    simpa [hw] using LevelLevelData.levelCondition h Z 100
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.LevelCondition Z ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c)
        (N * e) 100 (N + 1) :=
      ((hx c).valuationLeSize h (r c)).mono h (by gcongr; exact_mod_cast hr c) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [depInsert (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine (h₁.succBoxMem h hy hle).mono h (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact sLeStep_3 _ _ (sLeStep_4 _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem depLeOne {dep : ι → ℕ} (N : ℕ) (t : FamElimInrDepNilData dep → ℝ≥0)
    (α : matrixInProof_2 dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  refine (Finset.sum_le_sum fun j _ => ?_).trans (sumLeOne_2 n (G.FamElimInrDepNilData.matrixDep α.1))
  obtain ⟨β, optionEquivLeftInProof_2⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs
  · have h₁ := Nat.floor_le (by positivity : (0 : ℝ) ≤ N * t β)
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  all_goals simp

namespace DepPrimesMatrixDepData.IterateClass
variable [Fintype ι] [DecidableEq ι] {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : DepPrimesMatrixDepData K dep τ} (V : a.IterateClass)

theorem sLeStep_6 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (t : FamElimInrDepNilData dep → ℝ≥0)
    (ht : ∀ β, t β ≤ 1) :
    ∃ x' : A.M.F, dist (V.rep 0 t) x' ≤ K.logFinrank_3 10 ∧
      ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.subInProof_29 ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0 := by
  have hQ := h.hLe_4
  have hMatrixBound_9 : Fintype.card (matrixInProof_2 dep) ≤ K.Q ^ 15 := (cardBound_13 h hs).2.2
  have hCardEqBy_41 : Fintype.card (FamElimInrDepNilData dep) ≤ K.Q ^ 15 := by
    rw [Fintype.card_prod, Fintype.card_bool] at hMatrixBound_9
    omega
  set N : ℕ := K.Q ^ 20 with hN
  have hN1 : 1 ≤ N := h.oneLePow_3 20
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hc : (Fintype.card (FamElimInrDepNilData dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have expInProof_148 := h.powBoundInProof_56 (i := 15) (j := 16) (by norm_num)
    have h21 := h.powBoundInProof_56 (i := 20) (j := 21) (by norm_num)
    have depInProof_131 := h.oneLePow_3 15
    calc _ ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul (by omega) (by omega)
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqLeTrans_18 : (Finset.univ : Finset (FamElimInrDepNilData dep)).card * (N + 2) ≤ K.Q ^ 60 := by
    have := Nat.pow_le_pow_right (n := K.Q) (by omega) (show 59 ≤ 60 by norm_num)
    rw [Finset.card_univ]
    nlinarith
  let r : FamElimInrDepNilData dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b =>
    Nat.floor_le_of_le (mul_le_of_le_one_right hNpos.le (by exact_mod_cast ht b))
  have hx : ∀ b, K.LevelCondition a.frame (G.wt dep 0 (Pi.single b 1)) (V.rep 0 (Pi.single b 1))
      (K.logFinrank_3 60) 100 1 := fun b =>
    (V.rep_spec 0 _ fun β => ⟨by simp, by rw [Pi.single_apply]; split_ifs <;> simp⟩).2.1
  obtain ⟨y, hy, hstepImpl⟩ := sLeStep_8 h a.frame
    (fun b => V.rep 0 (Pi.single b 1)) r N (h.logFinrankPos 60).le hx hr Finset.univ hPowEqLeTrans_18
  simp only [Finset.mem_univ, ite_true, Finset.card_univ] at hy
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS => sLeStep_4 _ _ (hstepImpl S fun b _ => ?_)⟩
  ·
    have isIntegralInProof_183 := (V.rep_spec 0 t fun β => ⟨by simp, ht β⟩).2.1.valuationLeSize h N
    have evalEqZero_3 :=
      (LevelLevelData.levelInProof_3 (Z' := a.frame) h 1 a.hElimGt (fun α => (a.size α).2) hMatrixBound_9).2.1
    have hd := (abs_sub_le_iff.1 (isIntegralInProof_183.distLevel h evalEqZero_3 hy (by norm_num) (by norm_num)
      (by nlinarith)).1).1
    set u := K.logFinrank_3 10
    have hlam : K.levelLam = (K.Q : ℝ) ^ 10 * u := by
      rw [h.logFinrankIdentity (a := 10) (i := 0) rfl, LevelLevelData.logFinrankEqLevelLam_2]
    have hsum : ∑ α : matrixInProof_2 dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => (r b : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ (K.Q : ℝ) ^ 15 := by
      refine (Finset.sum_le_sum fun α _ => pow_le_one₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (depLeOne N t α)).trans ?_
      simpa using (show (Fintype.card (matrixInProof_2 dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 by exact_mod_cast hMatrixBound_9)
    have hgd : SubalgebraDifferentiableOnCondition.extIffInProof K.level ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0
        fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      refine (abs_le_of_sq_le_sq' ((SubalgebraDifferentiableOnCondition.leRflHyPrimes.2.2.2.2.2.2.1 K.level _
          _).trans ?_)
        (mul_pos (h.powStrictBound_3 18) (h.logFinrankPos 10)).le).2
      refine (mul_le_mul h.levelLeLevelLam hsum (by positivity) (by positivity)).trans ?_
      rw [hlam]
      nlinarith [h.powStrictBound_3 36, sq_nonneg u]
    have hOrderBound : (N : ℝ) * K.logFinrank_3 60 = K.logFinrank_3 40 := by
      rw [hN, Nat.cast_pow]
      exact h.logFinrankIdentity rfl
    have memComplSingletonIff_5 : (K.Q : ℝ) ^ 15 * K.logFinrank_3 40 = K.logFinrank_3 25 := h.logFinrankIdentity rfl
    have hcard : (Fintype.card (FamElimInrDepNilData dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hCardEqBy_41
    have hLogFinrankIdentity : K.logFinrank_3 40 ≤ u := h.logFinrankBound_2 (by norm_num)
    have hLogFinrankIdentity_5 : K.logFinrank_3 25 ≤ u := h.logFinrankBound_2 (by norm_num)
    have hu1 : 1 ≤ u := h.oneLeLogFinrank (by norm_num)
    have memComplSingletonIff_4 := mul_le_mul_of_nonneg_right
      (h.powBoundInProof_37 (i := 18) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have depInProof_131 := mul_le_mul_of_nonneg_right
      (h.powBoundInProof_37 (i := 15) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have hPowEqBy_17 : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u :=
      le_mul_of_one_le_right (h.powStrictBound_3 15).le hu1
    have hPowEqOneLePow_46 : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) (h.powBoundInProof_51 15)
    have hcardImpl := mul_le_mul_of_nonneg_right hcard
      (by linarith [h.logFinrankPos 40] : (0 : ℝ) ≤ K.logFinrank_3 40 + 1)
    have idealAbsNorm_17 : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [hN, Nat.cast_pow]
    have hdist : dist ((N : ℝ≥0) • V.rep 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      rw [hOrderBound] at hd
      linarith
    have hx0 : V.rep 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.rep 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [hx0, RadialMetricAction.distIdentity, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hNpos, idealAbsNorm_17]
    exact hdist
  ·
    have hvalImpl : V.subInProof_29 ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.rep 0 (Pi.single b 1)).step (V.level 0 (Pi.single b 1) 0) := by
      change (A.act.hom (a.move 0)).app Unit _ = _
      rw [a.aevalIffIdentity_2]
      exact A.act.one Unit _
    have hl : (0 : ℝ) ≤ V.level 0 (Pi.single b 1) 0 := by
      simpa using (V.hLevelBound 0 (Pi.single b 1) 0).1
    exact (hvalImpl ▸ hS b).trans ((V.rep 0 (Pi.single b 1)).anti hl)

end DepPrimesMatrixDepData.IterateClass

end ExplicitBounds.PrimeLevels
