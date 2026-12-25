module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Sub
theorem iffSub_2 {f : M.subalgebraEnd} {A B : M.Sub ι} :
    A.subInProof_3 f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 :=
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, e⟩ => e ▸ h x hx⟩

theorem lSupEq (f : M.subalgebraEnd) (A B : M.Sub ι) : (A ⊔ B).subInProof_3 f = A.subInProof_3 f ⊔ B.subInProof_3 f :=
  (galoisConnectionSub f).l_sup

theorem subEqBot_5 (f : M.subalgebraEnd) : (⊥ : M.Sub ι).subInProof_3 f = ⊥ := (galoisConnectionSub f).l_bot

theorem smulMemLe (c : R) (f : M.subalgebraEnd) (A : M.Sub ι) : A.subInProof_3 (c • f) ≤ A.subInProof_3 f :=
  iffSub_2.2 fun x hx => (A.subInProof_3 f).1.smul_mem c ⟨x, hx, rfl⟩

theorem negMemLeAntisymmEq (f : M.subalgebraEnd) (A : M.Sub ι) : A.subInProof_3 (-f) = A.subInProof_3 f := by
  have le : ∀ g : M.subalgebraEnd, A.subInProof_3 (-g) ≤ A.subInProof_3 g := fun g => by simpa using smulMemLe (-1) g A
  exact le_antisymm (le f) (by simpa using le (-f))

theorem sBound_3 (f g : M.subalgebraEnd) (A : M.Sub ι) : A.subInProof_3 (f - g) ≤ A.subInProof_3 f ⊔ A.subInProof_3 g := by
  rw [sub_eq_add_neg, ← negMemLeAntisymmEq g]
  exact addBound_11 f (-g) A

theorem sumLeB {J : Type*} {s : Finset J} {f : J → M.subalgebraEnd} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.subInProof_3 (f j) ≤ B) : A.subInProof_3 (∑ j ∈ s, f j) ≤ B :=
  Finset.sum_induction f (fun g => A.subInProof_3 g ≤ B) (fun g g' hg hg' => (addBound_11 g g' A).trans (sup_le hg hg'))
    ((botIdentity A).trans_le bot_le) h

theorem subBound_9 (f g : M.subalgebraEnd) : (⊤ : M.Sub ι).subInProof_3 (f * g) ≤ (⊤ : M.Sub ι).subInProof_3 f := by
  rw [mulIdentity_15]
  exact monotoneLLe f le_top

theorem subIff_8 {f : M.subalgebraEnd} : (⊤ : M.Sub Unit).subInProof_3 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ botIdentity ⊤⟩
  exact congrFun (subIff_3.1 (iffSub_2.1 h.le (fun _ => w) trivial)) ()

theorem aIdentity_30 (u : M.subalgebraEndˣ) (A : M.Sub ι) : (A.subInProof_3 u.1).subInProof_3 u⁻¹.1 = A := by
  rw [← mulIdentity_15, Units.inv_mul, aIdentity_4]

theorem aIdentity_40 (u : M.subalgebraEndˣ) (A : M.Sub ι) : (A.subInProof_3 u⁻¹.1).subInProof_3 u.1 = A := by
  rw [← mulIdentity_15, Units.mul_inv, aIdentity_4]

theorem subIff_15 {e : M.subalgebraEnd} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).subInProof_3 e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem subIffMul {e f : M.subalgebraEnd} (he : e * e = e) :
    (⊤ : M.Sub Unit).subInProof_3 f ≤ (⊤ : M.Sub Unit).subInProof_3 e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ subBound_9 e f⟩
  exact (subIff_15 he).1 (h ⟨fun _ => w, trivial, rfl⟩) ()

theorem subIdentity_51 {e e' : M.subalgebraEnd} (he : e * e = e) (heImpl : e' * e' = e') (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).subInProof_3 e ⊓ (⊤ : M.Sub ι).subInProof_3 e' = (⊤ : M.Sub ι).subInProof_3 (e * e') := by
  refine le_antisymm (fun x hx => ⟨x, trivial, funext fun i => ?_⟩)
    (le_inf (subBound_9 e e') (h ▸ subBound_9 e' e))
  change e.1 (e'.1 (x i)) = x i
  rw [(subIff_15 heImpl).1 hx.2, (subIff_15 he).1 hx.1]

theorem isComplSub {e : M.subalgebraEnd} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).subInProof_3 e) ((⊤ : M.Sub ι).subInProof_3 (1 - e)) := by
  have heImpl : IsIdempotentElem e := he
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (top_le_iff.1 ?_)⟩
  · rw [subIdentity_51 he heImpl.one_sub (by noncomm_ring), heImpl.mul_one_sub_self, botIdentity]
  · simpa only [add_sub_cancel, aIdentity_4] using addBound_11 e (1 - e) (⊤ : M.Sub ι)

end Sub
end SubmoduleSystem

namespace FiniteMassSubmoduleSystem
open SubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]

theorem valueNonneg_51 (f : M.toSubmoduleSystem.subalgebraEnd) (S : M.Sub ι) : rank (M := M) (S.subInProof_3 f) ≤ rank S := by
  linarith [subIdentity_6 f S, valueNonneg_5 (M := M) (S ⊓ Sub.subInProof_18 f ⊥)]

theorem infLeInfRightSub (f : M.toSubmoduleSystem.subalgebraEnd) {S T : M.Sub ι} (h : T ≤ S) :
    rank (M := M) (S.subInProof_3 f) - rank (M := M) (T.subInProof_3 f) ≤ rank S - rank T := by
  linarith [subIdentity_6 f S, subIdentity_6 f T, powLePowLeftSuccLeSuccLe (M := M) (inf_le_inf_right (Sub.subInProof_18 f ⊥) h)]

theorem subIdentity_11 {J : Sort*} (f : M.toSubmoduleSystem.subalgebraEnd) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).subInProof_3 f = ⨆ j, (A j).subInProof_3 f :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub ι) (Sub.galoisConnectionSub f)

theorem addBound_38 (A B : M.Sub ι) : rank (A ⊔ B) ≤ rank A + rank B := by
  linarith [rank_sup_add_rank_inf A B, valueNonneg_5 (A ⊓ B)]

theorem addIdentity_64 {A B : M.Sub Unit} (h : IsCompl A B) : rank A + rank B = M.mass := by
  rw [← rank_sup_add_rank_inf, h.sup_eq_top, h.inf_eq_bot, rank_bot, add_zero, mass]

theorem aLeB_4 {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => rank (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  refine sup_eq_right.1 (aEqB_4 le_sup_right ?_).symm
  refine ge_of_tendsto (by simpa using hT.const_add (rank B)) (h.mono fun n hn => ?_)
  exact (powLePowLeftSuccLeSuccLe (sup_le hn le_sup_left)).trans (addBound_38 B (T n))
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
