module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.Count

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
namespace CardNatAbsCondition
variable {T : ℕ}

def mvPolynomialIdentity (T i : ℕ) : zMod T := fun j => if j.1 = i then 1 else 0

lemma addEqZero_14 (i : ℕ) : mvPolynomialIdentity T i + mvPolynomialIdentity T i = 0 := funext fun _ => CharTwo.add_self_eq_zero _

def zMod_155 (c : zMod T → ℕ) : ℕ → zMod T → ℕ
  | 0, g => c g
  | i + 1, g => zMod_155 c i g + zMod_155 c i (g + mvPolynomialIdentity T i)

variable {c : zMod T → ℕ} {m : ℕ}

lemma powBoundInProof_730 (h : ∀ g, c g ≤ m) : ∀ i g, zMod_155 c i g ≤ 2 ^ i * m
  | 0, g => by simpa [zMod_155] using h g
  | i + 1, g => by
    have h1 := powBoundInProof_730 h i g
    have h2 := powBoundInProof_730 h i (g + mvPolynomialIdentity T i)
    rw [zMod_155, pow_succ, mul_right_comm]; omega

lemma sumIdentity_391 : ∀ i, ∑ g, zMod_155 c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [zMod_155]
  | i + 1 => by
    have : ∑ g, zMod_155 c i (g + mvPolynomialIdentity T i) = ∑ g, zMod_155 c i g :=
      Equiv.sum_comp (Equiv.addRight (mvPolynomialIdentity T i)) (zMod_155 c i)
    simp only [zMod_155, sum_add_distrib, this, sumIdentity_391 i]; ring

lemma addIdentity_481 : ∀ i j, j < i → ∀ g, zMod_155 c i (g + mvPolynomialIdentity T j) = zMod_155 c i g
  | i + 1, j, h, g => by
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | l
    · rw [zMod_155, zMod_155, add_assoc, addEqZero_14, add_zero, add_comm]
    · rw [zMod_155, zMod_155, add_right_comm, addIdentity_481 i j l, addIdentity_481 i j l]

lemma singleInductionOnEq (h : ∀ j < T, ∀ g, c (g + mvPolynomialIdentity T j) = c g) (g) : c g = c 0 := by
  have : ∀ S : Finset (Fin T), c (∑ i ∈ S, Pi.single i (g i)) = c 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have e : (Pi.single a 1 : zMod T) = mvPolynomialIdentity T a := funext fun j => by simp [mvPolynomialIdentity, Pi.single_apply, Fin.ext_iff]
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with k | k <;> simp [k, e, h a a.2]
  simpa [univ_sum_single] using this univ

lemma sumIdentity_276 (g) : zMod_155 c T g = ∑ g, c g := by
  have k := singleInductionOnEq (addIdentity_481 (c := c) T)
  have := sumIdentity_391 (c := c) T
  simp only [k, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul] at this
  rw [k]; exact Nat.eq_of_mul_eq_mul_left (by positivity) this

lemma succIff (r : zMod T → Fin (T + 1) → ℕ) : (∀ g i, r g i = zMod_155 c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + mvPolynomialIdentity T i) i.castSucc := by
  refine ⟨fun h g => ⟨h g 0, fun i => by rw [h, h, h]; rfl⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => exact (h g).1
  | succ i ih => rw [(h g).2, ih, ih]; rfl

variable [Val] {ι J : Type} [Fintype J]

lemma sumGt_46 {a : (ι → F) → J → F} (ha : ∀ j, CompCondition (a · j)) {σ : ℕ} (hσ : σ < 2 ^ (2 * T + 1))
    (hJImpl : card J ≤ 2 ^ T) : subalgebraInProof_7 (100 * (card J + (T + 1) ^ 2)) fun x : zMod T → ι → F =>
      adjoinEqTop (∑ g, wt (a (x g)) ≤ σ) := by
  let B := Fin (T + 1) × Fin (2 * T + 1)
  have v : ∀ g i k, CompCondition fun x : zMod T × (ι ⊕ B) → F => x (g, .inr (i, k)) := fun _ _ _ => CompCondition.existsArithmeticAbelianHeights _
  have : Nonempty (zMod T × (ι ⊕ B)) := ⟨0, .inr (0, 0)⟩
  refine submoduleArg (elimGt_2 (prodGt_3 (submoduleGt_3 (submoduleGt_3 (countImpl (fun j => (ha j).supportEqAlgebraMap fun i => (0, .inl i)) (v 0 0))
    (submoduleGt fun i : Fin T => submoduleGtAdd _ (v 0 i.castSucc) (v (mvPolynomialIdentity T i) i.castSucc) (v 0 i.succ) (CompCondition.const 0)))
    (submoduleSubmoduleGt_5.submoduleGt_7 _ (v 0 (.last T)) (fun k => CompCondition.const (valuationLeOne (2 * T + 1) σ k)) (CompCondition.const 1) (CompCondition.const 1)))))
    (by simp [B]; nlinarith [Nat.zero_le (T ^ 2)]) fun x => ?_
  have hlt : ∀ (i : Fin (T + 1)) g, zMod_155 (fun g => wt (a (x g))) i g < 2 ^ (2 * T + 1) := fun i g =>
    calc _ ≤ 2 ^ i.1 * 2 ^ T := powBoundInProof_730 (fun g => (eNNRealLeMul _).trans hJImpl) i g
      _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
  simp only [prodIdentity, add_zero, Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, and_true, true_iff, kIdentity hσ,
    ← le_iff_lt_or_eq]
  refine (submoduleSubmoduleGt_5.sumEqCountP (fun g p => valuationLeOne _ (zMod_155 (fun g => wt (a (x g))) p.1 g) p.2) fun b => ?_).symm
  rw [forall_and, ← succIff (c := fun g => wt (a (x g))) fun g i => normedFieldEqNorm fun k => b g (i, k)]
  refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (aIdentity_2 (h g p.1)) p.2, ?_⟩).trans
    (and_congr_right ?_)
  · rintro rfl g i
    exact kIdentity (hlt i g)
  · rintro rfl
    simp only [kIdentity (hlt _ _)]
    simp only [Fin.val_last, sumIdentity_276, forall_const]

lemma sqrtLeAdd {a : (ι → F) → J → F} (ha : ∀ j, CompCondition (a · j)) (σ : ℕ) (hJImpl : card J ≤ 2 ^ T) :
    subalgebraInProof_7 (100 * (card J + (T + 1) ^ 2)) fun x : zMod T → ι → F => adjoinEqTop (∑ g, wt (a (x g)) ≤ σ) := by
  rcases lt_or_ge σ (2 ^ (2 * T + 1)) with h | h
  · exact sumGt_46 ha h hJImpl
  refine submoduleArg (matrixInProof_12.loc oneGt) le_rfl fun x => ?_
  rw [prod_const_one, oneIdentity_2]
  calc _ ≤ #univ * 2 ^ T := sum_le_card_nsmul _ _ _ fun g _ => (eNNRealLeMul _).trans hJImpl
    _ ≤ 2 ^ (2 * T + 1) := by simp [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ σ := h

end CardNatAbsCondition
end
end ArithmeticProofFramework.DyadicCycleBound
