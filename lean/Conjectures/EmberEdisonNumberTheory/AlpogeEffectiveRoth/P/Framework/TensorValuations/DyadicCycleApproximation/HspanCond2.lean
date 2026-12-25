module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.ElimExpCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LiouvilleFlats.ExpLen
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.HspanCond
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LiouvilleFlats.EuclideanSpaceSingle
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.LogIdentityLogCondition

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace ForAllDataTranscendentalCondition
open DyadicCycleBound GridTensorNetworks

private theorem logLePolynomial {P : Type} (F : TensorValuation P) {κ : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (y : mvPolynomialMatrix κ → P) {l : ℝ} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (labelledTensor (evalIdentity_9 κ Q) y) := by
  have h : MaxCondition (logIdentity (E := Fin 2 × Fin κ) (fun w b => ((w.1, !b, w.2) : mvPolynomialMatrix κ)) fun _ => Q) (evalIdentity_9 κ Q) :=
    MaxCondition.sub' (fun e z => z (e.1, e.2.2)) fun z => by simp [logIdentity, evalIdentity_9]
  refine le_trans (le_of_eq ?_) (F.finrankBound h.finrankBound y)
  simp [F.logIdentity, hy]

theorem notPosHdiam (h : ¬ DyadicCycleLowerBound) : ¬ FlatCondition_2 memConst := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  have hκ' : (κ : ℝ) = 100 := by exact_mod_cast hκ
  have hβ' : (β : ℝ) = 12000 := by exact_mod_cast hβ
  obtain ⟨Λ, _, _, pos, hm, hpos, hlen, hdiam, hcoImpl⟩ := loadBound κ
  have hnt : Nontrivial Λ := by
    refine ⟨hm (0, true, ⟨0, by omega⟩), hm (0, false, ⟨0, by omega⟩), fun e => ?_⟩
    have := hlen 0 ⟨0, by omega⟩
    rw [e, dist_self, hκ'] at this
    norm_num at this
  let G := F.toTensorValuation.comapSubmodule pos
  have hG : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by rw [TensorValuation.comapSubmoduleIdentity_4, F.d_eq_dist]
  set c : ℝ := 4 * κ + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag with hc
  obtain ⟨u, ⟨L, J, hJ0Impl, hJImpl, hEqInProof_42, hL⟩, hu, huc⟩ := ((subLeRexp h (δ := 1 / 100) (by norm_num) 1100).and
    ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  replace huc : 10 * c ≤ u := Nat.ceil_le.1 huc
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨H, expInProof_149, hH⟩ := logIdentityIdentity hJ0Impl L hEqInProof_42
  have l2Impl := Real.log_two_gt_d9
  have hOutIdentity := Real.log_two_lt_d9
  have hle := OffDiagOneLtTwoTheory.pushEvalIdentity (β := β) hpos (by omega) hcoImpl hu hJ0Impl hJImpl expInProof_149 hH hL (by rw [hκ', hβ']; linarith)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  have hvalImpl := TensorValuation.distLeAdd.le' (F := G) (TensorValuation.distLeAdd.comapSubmodule hF pos) (integralExpLen.finrankEqSubmodule β)
    (valueNeZero_8 (expLenNeZero ⟨(p, q), by simp [hpq]⟩) β) hle id
  have hS := logLePolynomial G (Q := Fin (2 ^ u)) hm fun i j => (hG _ _).trans (hlen i j)
  have hT := G.polynomialExpLen (E := (univ : Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2)) u.cast_nonneg
    (L := 4 * κ + 8) (by positivity)
    fun e he => ⟨dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hG _ _).le⟩
  rw [G.push', G.pow, Function.id_comp] at hvalImpl
  rw [add_assoc, ← hc] at hT
  have hcard : Real.log (Fintype.card (Fin (2 ^ u))) = u * Real.log 2 := by simp
  rw [hcard, hκ'] at hS
  rw [hβ'] at hvalImpl
  nlinarith

theorem notMaxConditionMemConst (h : ¬ DyadicCycleLowerBound) : ¬ MaxCondition_2 memConst := fun h' => notPosHdiam h h'.finsuppEqAdd

theorem permCondition (h : ¬ DyadicCycleLowerBound) : PermCondition_2 := logLogPos_5 (notMaxConditionMemConst h)

theorem hspanCond_2 (h : ¬ DyadicCycleLowerBound) : SubmoduleSpanCondition_8 := hspanCond (notMaxConditionMemConst h)

end ForAllDataTranscendentalCondition

end ArithmeticProofFramework
