module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ShiftPreorder
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.DirectSumSubmodules
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.AntitoneConstImC

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

theorem LatticeSystem.existsClosedsMvPolynomial (N : LatticeSystem.{0} ℤ) (h : N.lamInProof) :
    ∃ T : ClosedSubmoduleSystem, Nonempty (N.subsemiringDep T.toLatticeSystem) :=
  (DepCondition.idealBound_2 DepCondition.antitoneInProof_5).elim fun r => ⟨DepCondition.nontrivialTensorProduct r h, ⟨DepCondition.topEqAlg r h⟩⟩

namespace ClosedSubmoduleSystem
variable {C : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {S S' : C.Sub ι}

private theorem appIdentity_8 (φ : ℝ) : C.scale φ (C.o.pow ι) = C.toLatticeSystem.subInProof_45 φ ι := C.scale_eq_shift_neg φ ⟨_, C.pow_mem ι⟩

private theorem sIdentity_16 (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.subInProof φ S = C.subInProof φ S') : S = S' :=
  le_antisymm (sBound hS hS' fun φ => h φ ▸ le_sup_left) (sBound hS' hS fun φ => h φ ▸ le_sup_left)

private theorem subIdentity_22 (t φ : ℝ) (hS : S ∈ C.C ι) : C.subInProof φ (C.scale t S) = C.scale t (C.subInProof (φ - t) S) :=
  C.scale_sup_scale t φ S hS

private theorem appIdentitySupEqLeftEq {φ : ℝ} (h : 0 ≤ φ) : C.subInProof φ C.o = C.o := by
  rw [subInProof, appIdentity_8, sup_eq_left]
  simpa only [DepCondition.negZeroEq, SubmoduleSystem.Sub.nIdentity] using DepCondition.antitoneGt (N := C.toLatticeSystem) (ι := Unit) h
end ClosedSubmoduleSystem

namespace PreorderMonotoneMonotoneShiftData
variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T)

private theorem LamSubMonoShiftData.valuedLeMultiplicative {τ : PreorderMonotoneMonotoneShiftData T} (P : τ.LamSubMonoShiftData) {C : ClosedSubmoduleSystem} (e : P.N.subsemiringDep C.toLatticeSystem) (l : T) :
    ∃ V ∈ C.C Unit, ∀ φ, e.SubInfinitePlaceBasicTagCases (P.U l ⊔ P.N.subInProof_45 φ Unit) (C.subInProof φ V) := by
  have self : ∀ φ : ℝ, e.SubInfinitePlaceBasicTagCases (P.U l ⊔ P.N.subInProof_45 φ Unit) (e.e Unit ⟨_, P.gen.1 (l, φ)⟩).1 :=
    fun φ => ⟨P.gen.1 (l, φ), rfl⟩
  have step : ∀ φ φ' : ℝ, φ ≤ φ' → e.SubInfinitePlaceBasicTagCases (P.U l ⊔ P.N.subInProof_45 φ Unit)
      ((e.e Unit ⟨_, P.gen.1 (l, φ')⟩).1 ⊔ C.scale φ (C.o.pow Unit)) := fun φ φ' h => by
    have := (self φ').submoduleEqTop (e.subtypeShift φ)
    rwa [sup_assoc, sup_eq_right.2 (DepCondition.antitoneGt h), ← ClosedSubmoduleSystem.appIdentity_8] at this
  obtain ⟨V, hV, hIcoInclusion⟩ := C.limit (fun n : ℕ => (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1) (fun n => (self n).zModIff)
    fun n => (self n).isomorphicImpl (step n (n + 1 : ℕ) (Nat.cast_le.2 n.le_succ))
  refine ⟨V, hV, fun φ => ?_⟩
  have := step φ ⌈φ⌉₊ (Nat.le_ceil φ)
  rwa [← hIcoInclusion, sup_assoc, sup_eq_right.2 (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (Nat.le_ceil φ) ClosedSubmoduleSystem.hSSIdentityMem)] at this

theorem LamSubMonoShiftData.localResolutionDataNeZero_2 {τ : PreorderMonotoneMonotoneShiftData T} (P : τ.LamSubMonoShiftData) {C : ClosedSubmoduleSystem} (e : P.N.subsemiringDep C.toLatticeSystem) :
    Nonempty τ.Real := by
  choose V mem hV using P.valuedLeMultiplicative e
  refine ⟨{ C := C, U := V, mem := mem, mono := fun l l' h => ?_, unitInProof := ?_, hEqInProof_6 := fun ϑ l => ?_,
            gen := e.gen (fun p => hV p.1 p.2) P.gen, value := fun φ ρ κ _ _ v l => ?_ }⟩
  · exact ClosedSubmoduleSystem.sBound (mem l) (mem l') fun φ =>
      le_sup_left.trans ((hV l φ).mono (hV l' φ) (sup_le_sup_right (P.mono h) _))
  · have ho : P.U τ.o = P.N.o.pow Unit := by
      rw [← DepCondition.negZeroEq, ← P.unitInProof, neg_zero]
      exact le_antisymm (P.mono (τ.lBound_2 0 le_rfl _)) (P.mono (τ.lBound _))
    refine ClosedSubmoduleSystem.sIdentity_16 (mem _) (SubmoduleSystem.Sub.nIdentity C.o ▸ ClosedSubmoduleSystem.hSSIdentityMem) fun φ => (hV τ.o φ).isomorphicImpl ?_
    rw [ho, ClosedSubmoduleSystem.subInProof, ClosedSubmoduleSystem.appIdentity_8]
    simpa only [SubmoduleSystem.Sub.nIdentity] using e.subtypeInProof.submoduleEqTop (e.subtypeShift (ι := Unit) φ)
  · refine ClosedSubmoduleSystem.sIdentity_16 (mem _) (C.scale_mem_C _ _ (mem l)) fun φ => (hV _ φ).isomorphicImpl ?_
    have := (hV l (φ - -ϑ)).shift ϑ
    rw [P.shift, show φ - -ϑ - ϑ = φ by ring, ← neg_neg ϑ, ← C.scale_eq_shift_neg] at this
    rw [ClosedSubmoduleSystem.subIdentity_22 _ _ (mem l)]
    simpa only [neg_neg] using this
  · have logBound_15 : ∀ {M : SubmoduleSystem.{0} ℤ} (U : κ → M.Sub Unit) (O : M.Sub Unit),
        (SubmoduleSystem.Sub.isUnitGtElim v fun i => U i ⊔ O) ⊔ O.pow ρ = SubmoduleSystem.Sub.isUnitGtElim v U ⊔ O.pow ρ := fun U O => by
      rw [DepCondition.unfoldUniv, sup_assoc]
      exact congrArg _ (sup_eq_right.2 (Finset.sup_le fun i _ => DepCondition.scalarColumnImageBound _ O))
    have := (LatticeSystem.subsemiringDep.SubInfinitePlaceBasicTagCases.unfoldUniv v (fun i => hV (l i) φ) (e.subtypeShift φ)).integralIdentity
    simp only [ClosedSubmoduleSystem.subInProof, ClosedSubmoduleSystem.appIdentity_8] at this ⊢
    rw [← DepCondition.leAntisymmUnivIdentityEq (ι := ρ), ← DepCondition.leAntisymmUnivIdentityEq (ι := ρ), logBound_15, logBound_15, DepCondition.leAntisymmUnivIdentityEq, DepCondition.leAntisymmUnivIdentityEq] at this
    rw [this, P.value]

namespace Real
variable {τ} (R : τ.Real)

private theorem leAntisymmMonoEq_2 {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem submoduleSystemIdentity_29 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.scale (φ i) R.C.o) :
    (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.C.subInProof (φ i) (R.U (l i))) = SubmoduleSystem.Sub.isUnitGtElim (Matrix.fromCols v v) fun i => R.U (l' i) := by
  simp only [DepCondition.matrixEqInl, h₁, h₂, ClosedSubmoduleSystem.subInProof, DepCondition.unfoldUniv, SubmoduleSystem.Sub.nIdentity]

private theorem integralIdentityIdentity_7 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' : (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.U (l i)) = R.C.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (ClosedSubmoduleSystem.tendstoGtIntegralIdentity hl)
    ((ClosedSubmoduleSystem.tendstoGtIntegralIdentity hl').congr fun φ => by rw [R.value, R.value, h])
end Real

theorem Real.subEqApp {τ : PreorderMonotoneMonotoneShiftData T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
      τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.Action Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have hsh : ∀ g t l, R.U (ψ g (τ.sh (-t) l)) = R.C.scale t (R.U (ψ g l)) := fun g t l => by
    rw [R.leAntisymmMonoEq_2 (shift g _ l), R.hEqInProof_6, neg_neg]
  have hIcoInclusion : ∀ t φ l, R.C.subInProof (φ + t) (R.C.scale t (R.U l)) = R.C.scale t (R.C.subInProof φ (R.U l)) := fun t φ l => by
    rw [ClosedSubmoduleSystem.subIdentity_22 _ _ (R.mem l), add_sub_cancel_right]
  obtain ⟨a, ha⟩ := R.C.subEqApp (fun p : T × ℝ => R.C.subInProof p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.leAntisymmMonoEq_2 (one p.1)]) (fun g h p => by simp only [R.leAntisymmMonoEq_2 (mul g h p.1)])
    (fun g ρ κ _ _ v α hvImpl => by
      let l : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.submoduleSystemIdentity_29 v (fun i => (α i).1) (fun i => (α i).2) l (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, R.hEqInProof_6, neg_neg, R.unitInProof]
      have e₂ := R.submoduleSystemIdentity_29 v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun i => ψ g (l i)) (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, hsh, R.leAntisymmMonoEq_2 (base g), R.unitInProof]
      rw [e₁, e₂]
      exact R.integralIdentityIdentity_7 _ (e₂ ▸ R.C.toLatticeSystem.submoduleSystemMembership hvImpl fun i => R.gen.1 (_, _))
        (e₁ ▸ R.C.toLatticeSystem.submoduleSystemMembership hvImpl fun i => R.gen.1 (_, _)) fun φ => val g φ _ l)
    ⟨(τ.o, 0), by rw [R.unitInProof, ClosedSubmoduleSystem.appIdentitySupEqLeftEq le_rfl], fun g => by
      simp only [R.leAntisymmMonoEq_2 (base g), R.unitInProof, ClosedSubmoduleSystem.appIdentitySupEqLeftEq le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by simp only [R.hEqInProof_6, neg_neg, hIcoInclusion], fun g => by simp only [hsh, hIcoInclusion]⟩
  refine ⟨a, fun g l => ClosedSubmoduleSystem.sIdentity_16 (a.mem g _ (R.mem l)) (R.mem _) fun φ => ?_⟩
  rw [← ha g (l, φ), ClosedSubmoduleSystem.subInProof, ClosedSubmoduleSystem.subInProof, a.sup g _ (R.mem l) _ (R.C.scale_mem_C _ _ ClosedSubmoduleSystem.hSSIdentityMem),
    a.scale g _ _ ClosedSubmoduleSystem.hSSIdentityMem, a.o]
end PreorderMonotoneMonotoneShiftData

end ArithmeticProofFramework
