module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.MatchingTransfer.IteFalseRify

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev dualNumber (J : Type) (x : ℕ) := J ⊕ intermediateFieldInProof_6 x × J × Bool
abbrev submoduleMatrix_10 (J : Type) (x w : ℕ) := J × (matrixInProof_45 x w ⊕ submoduleInProof_7 x w) ⊕ Bool × dualNumber J x
abbrev submoduleMatrix_4 (J T : Type) (x w : ℕ) := intermediateFieldInProof_6 x × submoduleInProof_75 J T x w ⊕ Bool × dualNumber J x
abbrev addSubgroupInProof_5 (J submoduleSubmonoidEnd T : Type) (x w : ℕ) := (cutOutInWeightElim J submoduleSubmonoidEnd x w ⊕ submoduleMatrix_10 J x w) ⊕ submoduleMatrix_4 J T x w
abbrev idealInProof_4 (J : Type) (x : ℕ) := Option (dEqAdd x) × J ⊕ intermediateFieldInProof_6 x × J × inlInProof_16 (x + 1)
abbrev matrixInProof_2 (J submoduleSubmonoidEnd : Type) (x : ℕ) :=
  (J × (Bool ⊕ submoduleSubmonoidEnd) ⊕ J × intermediateFieldMatrix x) ⊕ intermediateFieldInProof_6 x × J × inlInProof_16 (x + 1) ⊕ Bool × dualNumber J x ⊕ Bool × dualNumber J x

variable {x w D i s u m : ℕ} {p : AddMonoidAlgebraData} {J submoduleSubmonoidEnd T T' : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype T] [Fintype T']
  (A : matrixAddSubgroup x w) (IsOpenIsConnectedCondition : addSubgroupSubmodule J submoduleSubmonoidEnd T x w) (etaleLam : submoduleSubmonoidEnd ↪ T) (em : intermediateFieldMatrix x ↪ Fin w) (e : (Option (dEqAdd x) ⊕ intermediateFieldInProof_6 x) ⊕ T ↪ T')

def filterIdentity_4 (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (m : J → intermediateFieldMatrix x → F) (q : Bool × dualNumber J x) : F :=
  q.2.elim (fun j => m j (.inl (.inl q.1)) * c j (.inl false)) fun _ => 0
def existsNumberField_2 (Y : intermediateFieldInProof_6 x → submoduleInProof_75 J T x w → F) (q : Bool × dualNumber J x) : F :=
  q.2.elim (fun _ => 0) fun r => Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl true)) *
    Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl false))
def submoduleInProof_165 (z : cutOutInWeightElim J submoduleSubmonoidEnd x w → F) (a : submoduleMatrix_10 J x w → F) : submoduleInProof_3 :=
  adjoinEqTop ((fun q => a (.inr q)) = filterIdentity_4 (fun j k => z (.inl (j, .inl k))) fun j k => a (.inl (j, .inl (.inl k))))
def hcoordEachInl (z : cutOutInWeightElim J submoduleSubmonoidEnd x w → F) (a : submoduleMatrix_10 J x w → F) : submoduleInProof_3 :=
  submoduleInProof_165 z a * hcoordEach A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (.inl (j, k))
def pImpl (z : addSubgroupInProof_5 J submoduleSubmonoidEnd T x w → F) : submoduleInProof_3 :=
  adjoinEqTop ((fun q => z (.inr (.inr q))) = existsNumberField_2 fun κ k => z (.inr (.inl (κ, k)))) *
    (submoduleInProof_165 (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
      InjInjectiveCatData A IsOpenIsConnectedCondition (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) fun κ k => z (.inr (.inl (κ, k))))
def elimEtaleLam (z : addSubgroupInProof_5 J submoduleSubmonoidEnd T x w → F) (q : idealInProof_4 J x × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  q.1.elim (fun o => finiteDimensionalNeIsIntegral etaleLam em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) o.1 (o.2, q.2)) fun κ => z (.inr (.inl (κ.1, κ.2, q.2)))
def rangeInclusion (z : addSubgroupInProof_5 J submoduleSubmonoidEnd T x w → F) : idealInProof_4 J x × ((Bool ⊕ T') ⊕ Fin w) → F :=
  toRingHomEqFinrank e (Sum.map Prod.fst Prod.fst) (elimEtaleLam etaleLam em z)
def matrixAddSubgroup_2 : matrixInProof_2 J submoduleSubmonoidEnd x → addSubgroupInProof_5 J submoduleSubmonoidEnd T x w :=
  Sum.elim (Sum.elim (fun q => .inl (.inl (.inl (q.1, .inl q.2)))) fun q => .inl (.inr (.inl (q.1, .inl (.inl q.2)))))
    (Sum.elim (fun q => .inr (.inl (q.1, q.2, .inl (.inl true))))
      (Sum.elim (fun q => .inl (.inr (.inr q))) fun q => .inr (.inr q)))

lemma rangeInclusionEqEtaleLam (z : addSubgroupInProof_5 J submoduleSubmonoidEnd T x w → F) : PrImpl (rangeInclusion etaleLam em e z) = IsLeftCondition etaleLam em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) fun κ k => z (.inr (.inl (κ, k))) := inlIdentity_36 e _

lemma filterIdentityEqInl (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (m : J → intermediateFieldMatrix x → F) (b : Bool) :
    wt (fun j => filterIdentity_4 c m (b, j)) = wt fun j => m j (.inl (.inl b)) * c j (.inl false) := by
  rw [inlIdentity_9]; exact congrArg (_ + ·) valueEqZero_103
lemma sumIdentity_154 (Y : intermediateFieldInProof_6 x → submoduleInProof_75 J T x w → F) (b : Bool) : wt (fun j => existsNumberField_2 Y (b, j)) = ∑ κ, traceLePow_2 (Y κ) b := by
  have k : ∀ a b : F, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  rw [inlIdentity_9, submoduleMembership_15]
  simp only [existsNumberField_2, Sum.elim_inl, Sum.elim_inr, valueEqZero_103, zero_add]
  simp only [wt, traceLePow_2, k]

variable {A}
lemma inlGt_3 (h0 : ElimActCondition A) (h1 : ElimCondition A) (h2 : AddSubgroupElimCondition A D i p) :
    FilterExpCondition_2 D i p (card J) 0 (fun z : cutOutInWeightElim J submoduleSubmonoidEnd x w → F => PrImpl (fun j => z (.inl j)) *
      adjoinEqTop (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) (hcoordEachInl A) fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine inrGt_4 (f' := fun (z : cutOutInWeightElim J submoduleSubmonoidEnd x w → F) v => hcoordEach A (fun j k => z (.inl (j, .inl k)))
    (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) fun j k => v (j, k))
    (g := fun (z : cutOutInWeightElim J submoduleSubmonoidEnd x w → F) v => filterIdentity_4 (fun j k => z (.inl (j, .inl k))) fun j k => v (j, .inl (.inl k)))
    (condNeInl fun z => ?_)
  refine (submoduleIdentity_46 h0 h1 h2 (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    fun j q => z (.inr (q.1, j, q.2))).congr (fun _ => ?_) fun _ k => ?_
  · simp only [submoduleInProof_94, prodIdentity, Prod.forall (α := J)]; rfl
  · simp only [filterIdentityEqInl]
    exact sumIdentity_10 fun v : J → matrixInProof_45 x w ⊕ submoduleInProof_7 x w → F =>
      adjoinEqTop ((fun b => wt fun j => v j (maximalIdealMembership b) * z (.inl (j, .inl (.inl false)))) = k) * hcoordEach A _ _ _ v

lemma elimGt_18 (h1 : ElimCondition A) (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s))
    (h3 : RangeRenamingAddSubgroupCondition IsOpenIsConnectedCondition D (i + 1) p u m) :
    FilterExpCondition_2 D (i + 1) p (card (intermediateFieldInProof_6 x) * u) (card J * (2 * s) + card (intermediateFieldInProof_6 x) * m)
      (fun z : (cutOutInWeightElim J submoduleSubmonoidEnd x w → F) × (submoduleMatrix_10 J x w → F) => hcoordEachInl A z.1 z.2)
      (fun z a => pImpl A IsOpenIsConnectedCondition (Sum.elim (Sum.elim z.1 z.2) a) * PrImpl (rangeInclusion etaleLam em e (Sum.elim (Sum.elim z.1 z.2) a)))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  simp only [pImpl, rangeInclusionEqEtaleLam, mul_assoc]
  refine inrGt_4 (f' := fun (z : (cutOutInWeightElim J submoduleSubmonoidEnd x w → F) × (submoduleMatrix_10 J x w → F)) (Y : intermediateFieldInProof_6 x × submoduleInProof_75 J T x w → F) => submoduleInProof_165 z.1 z.2 *
    (InjInjectiveCatData A IsOpenIsConnectedCondition (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.1 (.inl (j, .inr k)))
      (fun j q => z.1 (.inr (q.1, j, q.2))) (fun j k => z.2 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inr k)))
      (fun κ k => Y (κ, k)) * IsLeftCondition etaleLam em (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inl k)))
      fun κ k => Y (κ, k))) (g := fun _ Y => existsNumberField_2 fun κ k => Y (κ, k)) (condNeInl fun z => ?_)
  refine ((addGtMul_2 (m' := 0) (cardGtSum IsOpenIsConnectedCondition etaleLam em h1 hA h3 fun j k => z.2 (.inl (j, k))) (fun _ => submoduleInProof_165 z.1 z.2)
    (fun _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl) fun _ => by simpa [submoduleInProof_165] using oneBound_3 _).mono le_rfl (zero_add _).le).congr
    (fun _ => rfl) fun _ k => ?_
  simp only [sumIdentity_154]
  exact sumIdentity_10 fun Y : intermediateFieldInProof_6 x → submoduleInProof_75 J T x w → F => adjoinEqTop ((fun b => ∑ κ, traceLePow_2 (Y κ) b) = k) *
    (submoduleInProof_165 z.1 z.2 * (InjInjectiveCatData A IsOpenIsConnectedCondition _ _ _ _ _ Y * IsLeftCondition etaleLam em _ _ Y))

lemma rangeInclusionEqInl (z z' : addSubgroupInProof_5 J submoduleSubmonoidEnd T x w → F) (h : (fun q => z (matrixAddSubgroup_2 q)) = fun q => z' (matrixAddSubgroup_2 q)) :
    (∀ j, rangeInclusion etaleLam em e z (j, .inl (.inl true)) = rangeInclusion etaleLam em e z' (j, .inl (.inl true))) ∧
    ∀ c j, z (.inl (.inr (.inr (c, j)))) = z' (.inl (.inr (.inr (c, j)))) ∧
      z (.inr (.inr (c, j))) = z' (.inr (.inr (c, j))) := by
  have h := congrFun h
  refine ⟨?_, fun c j => ⟨h (.inr (.inr (.inl (c, j)))), h (.inr (.inr (.inr (c, j))))⟩⟩
  rintro (⟨_ | r, j⟩ | q)
  exacts [h (.inl (.inl (j, .inl true))), h (.inl (.inr (j, .inl r))), h (.inr (.inl q))]

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
