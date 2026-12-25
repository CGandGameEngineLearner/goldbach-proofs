module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.OneLeValuation

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.LeISupIdemTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

def iteratedPreimage (z z' : M.F) (m : ℤ) (S : M.Sub ι) : M.Sub ι :=
  ((S ⊓ piSubspace fun _ => z.step m) ⊔ piSubspace fun _ => z.step (m + 1)) ⊓ piSubspace fun _ => z'.step (-m)
def grImpl (z z' : M.F) (S : M.Sub ι) : M.Sub ι := ⨆ m : ℤ, iteratedPreimage z z' m S

variable {z z' : M.F} {R : ℕ} {e : ℤ → M.toSubmoduleSystem.subalgebraEnd}

theorem monotoneSub : Monotone (grImpl z z' : M.Sub ι → M.Sub ι) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)

theorem iteratedPreimageBound (m : ℤ) (S : M.Sub ι) : iteratedPreimage z z' m S ≤ grImpl z z' S := le_iSup (fun m => iteratedPreimage z z' m S) m

theorem uIdentity (U : M.Sub Unit) : (piSubspace fun _ : Unit => U) = U :=
  Sub.ext fun x => (iffEquivIdentity _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem linearMapCongrFunEq_5 {f g k : M.toSubmoduleSystem.subalgebraEnd} (h : f * g = k) (w : M.W) : f.1 (g.1 w) = k.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val h) w

theorem addIdentity_567 (m : ℤ) (w : M.W) : (oneLeValuation e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace SubalgebraEndTopIntIdemData
variable (c : SubalgebraEndTopIntIdemData z z' R e)
include c

theorem aevalMemSubmodule_3 {m : ℤ} {x : ι → M.W} : x ∈ (piSubspace fun _ : ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [iffEquivIdentity, ← c.evalDistinct, subIff_15 (c.idem m), forall_const]

theorem stepIffAdd_2 {m : ℤ} {x : ι → M.W} :
    x ∈ (piSubspace fun _ : ι => z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  rw [← c.aevalMemSubmodule_3, Int.cast_add, Int.cast_one]

theorem stepIffAdd_3 {m : ℤ} {x : ι → M.W} : x ∈ (piSubspace fun _ : ι => z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [iffEquivIdentity, ← c.topEqStep, subIff_15 (c.mulEqSub_2 _), forall_const]
  exact forall_congr' fun i => sub_eq_self

omit [Fintype ι] in
theorem iccEqX_2 (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i => (oneLeValuation e m).1 (x i)) = x := by
  funext i
  have h := LinearMap.congr_fun (congrArg Subtype.val c.iccEqOne) (x i)
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  rw [Finset.sum_apply]
  exact h

theorem iteratedPreimageEqStep (m : ℤ) (S : M.Sub ι) : iteratedPreimage z z' m S = (S ⊓ piSubspace fun _ => z.step m).subInProof_3 (oneLeValuation e m) := by
  refine le_antisymm ?_ (iffSub_2.2 fun s hs => ⟨addIff_3.2 ⟨s, hs, fun i => -(e (m + 1)).1 (s i), ?_, ?_⟩, ?_⟩)
  · rintro x ⟨hx, hx'⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := addIff_3.1 hx
    refine ⟨s, hs, funext fun i => ?_⟩
    have := c.stepIffAdd_3.1 hx' i
    rw [Pi.add_apply, map_add, c.stepIffAdd_2.1 ht i] at this
    change (oneLeValuation e m).1 (s i) = s i + t i
    rw [addIdentity_567, c.aevalMemSubmodule_3.1 hs.2 i, sub_eq_add_neg, eq_neg_of_add_eq_zero_right this]
  · exact c.stepIffAdd_2.2 fun i => by rw [map_neg, linearMapCongrFunEq_5 (c.idem _)]
  · funext i
    rw [Pi.add_apply, addIdentity_567, c.aevalMemSubmodule_3.1 hs.2 i, sub_eq_add_neg]
  · exact c.stepIffAdd_3.2 fun i => linearMapCongrFunEq_5 (c.mulEqZero_30 (by omega)) _

theorem iteratedPreimageIff_2 {m : ℤ} {S : M.Sub ι} {x : ι → M.W} : x ∈ (iteratedPreimage z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (oneLeValuation e m).1 (s i)) = x := by
  rw [c.iteratedPreimageEqStep, iffIffSub]
  simp only [iffIff, c.aevalMemSubmodule_3, and_assoc]

theorem iffInjIsLocalHom {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (grImpl z z' S).1 ↔ ∀ m, (fun i => (oneLeValuation e m).1 (x i)) ∈ (iteratedPreimage z z' m S).1 := by
  refine ⟨fun hx m => ?_, fun hx => ?_⟩
  · have le : grImpl z z' S ≤ (iteratedPreimage z z' m S).subInProof_18 (oneLeValuation e m) := iSup_le fun l y hy => by
      obtain ⟨s, -, -, rfl⟩ := c.iteratedPreimageIff_2.1 hy
      rw [iffIffSub_2]
      rcases eq_or_ne m l with rfl | hl
      · simpa only [linearMapCongrFunEq_5 (c.mulIdentity_187 m)] using hy
      · exact Set.mem_of_eq_of_mem (funext fun i => linearMapCongrFunEq_5 (c.mulEqZero_12 hl) _) (Submodule.zero_mem _)
    exact le hx
  · rw [← c.iccEqX_2 x]
    exact Submodule.sum_mem _ fun m _ => iteratedPreimageBound m S (hx m)

theorem iteratedPreimageIdentity_2 (m : ℤ) (S : M.Sub ι) : iteratedPreimage z z' m (grImpl z z' S) = iteratedPreimage z z' m S := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, hs, -, rfl⟩ := c.iteratedPreimageIff_2.1 hx
    exact c.iffInjIsLocalHom.1 hs m
  · obtain ⟨s, -, -, rfl⟩ := c.iteratedPreimageIff_2.1 hx
    exact c.iteratedPreimageIff_2.2 ⟨_, iteratedPreimageBound m S hx, fun i => linearMapCongrFunEq_5 (c.mulIdentity_273 le_rfl) _,
      funext fun i => linearMapCongrFunEq_5 (c.mulIdentity_187 m) _⟩

theorem iteratedPreimageEqAdd (m : ℤ) (S : M.Sub ι) : FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ piSubspace fun _ => z.step m) =
    FiniteMassSubmoduleSystem.rank (iteratedPreimage z z' m S) + FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ piSubspace fun _ => z.step (m + 1 : ℤ)) := by
  rw [FiniteMassSubmoduleSystem.subIdentity_6 (oneLeValuation e m), c.iteratedPreimageEqStep]
  congr 2
  refine Sub.ext fun x => ?_
  simp only [iffIff, iffIffSub_2, subIff_3, c.aevalMemSubmodule_3, funext_iff, Pi.zero_apply, addIdentity_567, sub_eq_zero, and_assoc]
  refine and_congr_right fun _ => ⟨fun hx i => (hx.2 i).symm.trans (hx.1 i), fun hx => ?_⟩
  have fix : ∀ i, (e m).1 (x i) = x i := fun i => by rw [← hx i, linearMapCongrFunEq_5 (c.mulIdentity_260 (by omega))]
  exact ⟨fix, fun i => (fix i).trans (hx i).symm⟩

theorem stepInt (m : ℤ) (S : M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := M) (grImpl z z' S ⊓ piSubspace fun _ => z.step m) = FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ piSubspace fun _ => z.step m) := by
  have high : ∀ l : ℤ, R < l →
      FiniteMassSubmoduleSystem.rank (M := M) (grImpl z z' S ⊓ piSubspace fun _ => z.step l) = FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ piSubspace fun _ => z.step l) :=
    fun l hl => by rw [stepEqBot_7 c.int hl, subEqBot_6, inf_bot_eq, inf_bot_eq]
  rcases le_or_gt m (R + 1) with hm | hm
  · induction m, hm using Int.leInductionDown with
    | base => exact high _ (by omega)
    | pred m _ ih => rw [c.iteratedPreimageEqAdd, c.iteratedPreimageEqAdd (m - 1) S, c.iteratedPreimageIdentity_2, sub_add_cancel, ih]
  · exact high m (by omega)

theorem intLeRflEq (S : M.Sub ι) : FiniteMassSubmoduleSystem.rank (grImpl z z' S) = FiniteMassSubmoduleSystem.rank S := by
  have := c.stepInt (-R) S
  rwa [stepEqTop_5 c.int le_rfl, subEqTop, inf_top_eq, inf_top_eq] at this

theorem topEqFinrankIdentity : grImpl z z' (⊤ : M.Sub ι) = ⊤ := FiniteMassSubmoduleSystem.aEqB_4 le_top (c.intLeRflEq ⊤).ge

theorem subEqBot_9 : grImpl z z' (⊥ : M.Sub ι) = ⊥ := (FiniteMassSubmoduleSystem.aEqB_4 bot_le (c.intLeRflEq ⊥).le).symm

theorem fixLe (t : Matrix κ ι K) (A : M.Sub ι) : (grImpl z z' A).map t ≤ grImpl z z' (A.map t) := by
  rintro _ ⟨x, hx, rfl⟩
  refine c.iffInjIsLocalHom.2 fun m => ?_
  obtain ⟨s, hs, fix, eq⟩ := c.iteratedPreimageIff_2.1 (c.iffInjIsLocalHom.1 hx m)
  refine c.iteratedPreimageIff_2.2 ⟨_, ⟨s, hs, rfl⟩, fun k => ?_, ?_⟩
  · rw [← congrFun (arithmeticActionIdentity_32 (e m).1 t s) k, funext fix]
  · rw [← arithmeticActionIdentity_32, ← arithmeticActionIdentity_32, eq]

theorem comapSubmoduleBound_6 (t : Matrix κ ι K) (B : M.Sub κ) : grImpl z z' (B.comap t) ≤ (grImpl z z' B).comap t :=
  comapSubmoduleIff.1 ((c.fixLe t _).trans (monotoneSub (comapSubmoduleIff.2 le_rfl)))

theorem directSumSubmodulesIdentity_8 (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    iteratedPreimage z z' m (A.directSum B) = (iteratedPreimage z z' m A).directSum (iteratedPreimage z z' m B) := by
  refine Sub.ext fun x => ?_
  simp only [directSumSubmodulesIffInl, c.iteratedPreimageIff_2]
  constructor
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨_, hs.1, fun i => fix _, rfl⟩, _, hs.2, fun i => fix _, rfl⟩
  · rintro ⟨⟨s, hs, fix, eq⟩, t, ht, fix', eq'⟩
    refine ⟨Sum.elim s t, ⟨hs, ht⟩, Sum.rec fix fix', funext (Sum.rec (congrFun eq) (congrFun eq'))⟩

theorem directSumSubmodulesIdentity_4 (A : M.Sub ι) (B : M.Sub κ) : grImpl z z' (A.directSum B) = (grImpl z z' A).directSum (grImpl z z' B) :=
  Sub.ext fun x => by simp only [directSumSubmodulesIffInl, c.iffInjIsLocalHom, c.directSumSubmodulesIdentity_8, forall_and]

theorem iffSub_3 (S : M.Sub Unit) : L2Filtration.PairingsCancelAt z z' (grImpl z z' S) :=
  (c.sEqStep_2 _).2 fun m => iffSub_2.2 fun _ hx => iteratedPreimageBound m S (c.iffInjIsLocalHom.1 hx m)

theorem sIdentity_35 {S : M.Sub Unit} (h : L2Filtration.PairingsCancelAt z z' S) : grImpl z z' S = S := by
  refine FiniteMassSubmoduleSystem.aEqB_4 (iSup_le fun m => ?_) (c.intLeRflEq S).ge
  rw [c.iteratedPreimageEqStep]
  exact (monotoneLLe _ inf_le_left).trans ((c.sEqStep_2 S).1 h m)

theorem stepUIdentity (S : M.Sub Unit) (b : ℝ) :
    FiniteMassSubmoduleSystem.rank (M := M) (grImpl z z' S ⊓ z.step b) = FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ z.step b) := by
  simpa only [uIdentity, ← c.int.1 b] using c.stepInt ⌈b⌉ S
end SubalgebraEndTopIntIdemData

end BinaryForms.LeISupIdemTheory
end ArithmeticProofFramework
