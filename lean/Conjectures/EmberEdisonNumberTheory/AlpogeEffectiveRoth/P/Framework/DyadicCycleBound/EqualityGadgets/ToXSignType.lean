module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.FailPerm

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G Bl matrixInProof_2 L Y X : Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype matrixInProof_2] [Fintype L] [Fintype Y]
  {J z lo hi κ : ℕ}

def LogIdentityCondition (Y : Type) [Fintype Y] (fl : G → Equiv.Perm H) (toX : (H × L → F) → X) (t : X → ℤ) : Prop :=
  ∃ A : H → (L → F) → ((Bool × G) × Y → F) → SignType, ∀ y, t (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A v (fun l => y (v, l)) (fun p => u (evalEqZero_2 fl v p.1, p.2)) : ℤ)

lemma mvPolynomialEquivFinOfCardEqGt {Λ : Type} {M : ℕ} {i2Impl : DecidableEq H} {i3Impl : Fintype (H × G)}
    {i4Impl : DecidableEq (H × G)} {fl : G → Equiv.Perm H} {t : (H → Λ) → ℤ}
    (h : @SignTypeCondition H (H × G) _ i2Impl i3Impl i4Impl (fun _ => Λ) (fun p c => cond c (fl p.2 p.1) p.1) (fun _ => M) t)
    (hM : card Y = M) (hasDerivAtInProof : (L → F) → Λ) : LogIdentityCondition Y fl (fun y v => hasDerivAtInProof fun l => y (v, l)) t := by
  obtain ⟨A, h1, h2⟩ := h
  let mvPolynomialInProof_12 : (Y → F) ≃ Fin (2 ^ M) := Fintype.equivFinOfCardEq (by simp [hM])
  refine ⟨fun v x w => A v (hasDerivAtInProof x) fun p => mvPolynomialInProof_12 fun k => w ((decide (p.1 ≠ v), p.2), k), fun y => ?_⟩
  rw [h2]
  refine (sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => mvPolynomialInProof_12)) (by simp) fun u _ => ?_).symm
  refine prod_congr rfl fun v _ => congrArg _ (h1 v _ _ _ ?_)
  rintro ⟨a, i⟩ ⟨b, hb⟩
  refine congrArg mvPolynomialInProof_12 (funext fun k => congrArg u (Prod.ext (Prod.ext ?_ rfl) rfl))
  by_cases ha : a = v
  · simp [evalEqZero_2, ha]
  · cases b
    · exact absurd hb ha
    · have : fl i a = v := hb
      subst this
      simp [evalEqZero_2, ha]

lemma monoIdentity_6 (j : ℕ) (s : SignType) (a : ℤ) : mono j (s, a) = ((s : ℤ) : submoduleInProof_3) * mono j (1, a) := by
  rcases s with _ | _ | _ <;> simp [mono]
lemma monoEqSubmodule_3 (j : ℕ) (s : SignType) : mono j (s, 0) = ((s : ℤ) : submoduleInProof_3) := by
  rw [monoIdentity_6]; simp [mono, ← AddMonoidAlgebra.one_def]
def mulEqSubmonoid (p : Prop) : SignType := if p then 1 else 0
lemma monoIdentity_10 (j : ℕ) (p : Prop) : mono j (mulEqSubmonoid p, 0) = adjoinEqTop p := by
  by_cases h : p <;> simp [monoEqSubmodule_3, mulEqSubmonoid, h]
lemma extendInProof {α β γ : Type} (Q : γ → Prop) {f : α → β} {g : α → γ} {e : β → γ} (hg : ∀ a, Q (g a))
    (he : ∀ b, Q (e b)) (b : β) : Q (Function.extend f g e b) := by
  rw [Function.extend_def]
  split_ifs
  exacts [hg _, he _]

variable (B : FamElimInrDepNilData X J z) (lo hi) (I : X → Prop) (toX : (H × L → F) → X) (nm : BsImpl J z ↪ (matrixInProof_2 → F)) (v₀ : H)
  (A : Fin J → H → (L → F) → ((Bool × G) × Y → F) → SignType)

def signType_5 (u : (dualNumber ⊕ matrixInProof_2) ⊕ H × L → F) : SignType × ℤ :=
  if u (.inl fail) = 1 then Function.extend (encardLeB nm) (Sum.elim (fun _ => (1, 0)) fun o =>
    o.elim (mulEqSubmonoid (I (toX fun p => u (.inr p))), 0) fun d => B.signType lo hi d.1 d.2 (toX fun p => u (.inr p)))
    (fun _ => (0, 0)) fun k => u (.inl k) else (1, 0)
def signType_7 (v : H) (u : (dualNumber ⊕ matrixInProof_2) ⊕ L ⊕ (Bool × G) × Y → F) : SignType × ℤ :=
  Function.extend (encardLeB nm) (Sum.elim
    (fun j => (A j v (fun l => u (.inr (.inl l))) fun p => u (.inr (.inr p)), if v = v₀ then -B.h j else 0))
    fun _ => (mulEqSubmonoid (∀ p, u (.inr (.inr p)) = 0), 0)) (fun _ => (0, 0)) fun k => u (.inl k)

lemma signTypeLeD_2 {D : ℕ} (h1 : lo ≤ D) (h2 : hi + z ≤ D) (u) : |(signType_5 lo hi B I toX nm u).2| ≤ D := by
  rw [signType_5]
  split_ifs
  · refine extendInProof (fun p : SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
    rintro (j | _ | ⟨c, k⟩)
    · simp
    · simp
    · have := k.2
      fin_cases c <;> simp [FamElimInrDepNilData.signType, abs_le] <;> omega
  · simp
lemma signTypeLeD {D : ℕ} (h : ∀ j, |B.h j| ≤ D) (v u) : |(signType_7 B nm v₀ A v u).2| ≤ D := by
  refine extendInProof (fun p : SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
  rintro (j | o)
  · simp only [Sum.elim_inl]
    split_ifs <;> simp [h]
  · simp

def valInProof_6 (j : ℕ) : MatrixSubmoduleGoodFailData H G matrixInProof_2 L Y where
  TotalDegreeValuationSubringCondition_2 u := mono j (signType_5 lo hi B I toX nm u)
  artinLSeriesFilter v u := mono j (signType_7 B nm v₀ A v u)
  good c y h := by simp [signType_5, h, monoEqSubmodule_3]

variable (fl : G → Equiv.Perm H) (hA : ∀ j y, B.t j (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A j v (fun l => y (v, l)) (fun p => u (evalEqZero_2 fl v p.1, p.2)) : ℤ))

include hA in
lemma toXEqTerm (j : ℕ) (st : BsImpl J z) (y : H × L → F) :
    ∑ u, (valInProof_6 lo hi B I toX nm v₀ A j).detEqFromCols fl (encardLeB nm st) y u = B.term lo hi j I (toX y) st := by
  simp only [MatrixSubmoduleGoodFailData.detEqFromCols, valInProof_6, signType_5, signType_7, Sum.elim_inl, Sum.elim_inr, (encardBound nm).extend_apply, inlIff_3, ← mul_sum]
  rcases st with a | o
  · have : ¬ maximalIdealMembership (J := J) (z := z) (.inl a) (.inr true) := fun h => h a rfl
    simp only [this, ite_false, monoEqSubmodule_3, Sum.elim_inl, FamElimInrDepNilData.term, hA]
    push_cast
    rw [SignType.coe_one, one_mul, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_congr rfl fun v _ => monoIdentity_6 _ _ _, prod_mul_distrib,
      prod_eq_single (f := fun v => mono j (1, _)) v₀ (fun v _ hvImpl => by simp [hvImpl, monoEqSubmodule_3]) (by simp)]
    simp
  · have : maximalIdealMembership (J := J) (z := z) (.inr o) (.inr true) := nofun
    simp only [this, ite_true, Sum.elim_inr, monoIdentity_10, prodIdentity]
    have key : ∀ u : (H × G) × Y → F, (∀ v (p : (Bool × G) × Y), u (evalEqZero_2 fl v p.1, p.2) = 0) ↔ u = 0 := fun u =>
      ⟨fun h => funext fun q => h q.1.1 ((false, q.1.2), q.2), fun h _ _ => by simp [h]⟩
    simp only [key]
    rw [sumIdentity_19 (p := True) (by simp) (by simp), oneIdentity_4, mul_one]
    rcases o with _ | d
    exacts [monoIdentity_10 _ _, rfl]

lemma toXEqZero (j : ℕ) {c : dualNumber ⊕ matrixInProof_2 → F} (hc : ¬ ∃ st, encardLeB nm st = c) (y : H × L → F) :
    ∑ u, (valInProof_6 lo hi B I toX nm v₀ A j).detEqFromCols fl c y u = 0 := by
  refine sum_eq_zero fun u _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ v₀) ?_)
  simp only [valInProof_6, signType_7, Sum.elim_inl]
  rw [Function.extend_apply' _ _ _ hc]
  simp [mono]

include hA in
lemma toXIdentity (j : ℕ) (s : addMonoidAlgebra) (x : Bl → H × L → F) :
    (valInProof_6 lo hi B I toX nm v₀ A j).inlGt fl κ s x = B.matrixNeNatAbs lo hi j κ I (fun b => toX (x b)) s := by
  rw [MatrixSubmoduleGoodFailData.inlGt, matrixInProof_349 nm s (fun b c => ∑ u, (valInProof_6 lo hi B I toX nm v₀ A j).detEqFromCols fl c (x b) u)
    fun b c hc => toXEqZero lo hi B I toX nm v₀ A fl j hc _]
  simp only [toXEqTerm lo hi B I toX nm v₀ A fl hA, FamElimInrDepNilData.matrixNeNatAbs]

end
end ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
