module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ShiftPreorder
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.DepCondition
open SubmoduleSystem SubmoduleSystem.Sub
universe u
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

section PP
variable {M : SubmoduleSystem.{u} R}

theorem univIdentity_12 (U : M.Sub Unit) :
    U.pow ι = Finset.univ.sup fun j : ι => U.map (matrixInProof_76 R fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => comapSubmoduleIff_4.2 (aevalMemSubmodule_3.1 hx j))
    (univLeB _ _ (matrixEqOne_16 R ι) fun j =>
      Finset.le_sup (f := fun j : ι => U.map (matrixInProof_76 R fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [nIdentity] using arithmeticActionSumMemLe (matrixInProof_76 R fun _ : Unit => j).transpose U

theorem directSumSubmodulesEqMatrix [DecidableEq ι] [DecidableEq κ] (A : M.Sub ι) (B : M.Sub κ) :
    A.directSum B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← directSumSubmodulesIdentity, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, Sub.matrixEqS]

theorem matrixEqInl (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    isUnitGtElim (Matrix.fromCols v v') U = isUnitGtElim v (fun i => U (.inl i)) ⊔ isUnitGtElim v' fun i => U (.inr i) := by
  classical
  simp only [isUnitGtElim, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem unfoldUniv (v : Matrix ι κ R) (U V : κ → M.Sub Unit) :
    (isUnitGtElim v fun i => U i ⊔ V i) = isUnitGtElim v U ⊔ isUnitGtElim v V := by
  simp only [isUnitGtElim, columnImage, Sub.subDirectSumSubmodules]
  exact Finset.sup_sup

theorem scalarColumnImageBound (v : ι → R) (U : M.Sub Unit) : U.columnImage v ≤ U.pow ι := by
  have h := arithmeticActionSumMemLe (Matrix.of fun i (_ : Unit) => v i) U
  rwa [nIdentity] at h

omit [Fintype ι] in
theorem matrixIff_17 [DecidableEq ι] {v : Matrix ι κ R} : ValuationSubringFintyCondition v ↔ ∃ s : Matrix κ ι R, v * s = 1 := by
  refine exists_congr fun s => ?_
  simp only [← Matrix.ext_iff, Matrix.one_apply]
  congr!

theorem matrixFromCols [DecidableEq ι] (t : Matrix ι κ R) : ValuationSubringFintyCondition (Matrix.fromCols t (1 : Matrix ι ι R)) :=
  matrixIff_17.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
end PP

variable {N : LatticeSystem.{u} R}

theorem relDistinct (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin _ A.2).1, (N.fin _ B.2).2⟩) (N.relBound_2 _ _ _)

theorem relIdentity_4 (A B : N.L ι) : (N.rel A.1 B.1).toReal = RealValuedLattice.rel A B := by
  let O : N.L ι := ⟨_, N.pow_mem ι⟩
  let C := A ⊓ B
  have h₁ : N.rel A.1 C.1 + N.rel C.1 O.1 = N.rel A.1 O.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.rel_inf C.1, ← N.rel_inf A.1 O.1]
    exact (N.rel_add inf_le_left inf_le_left).symm.trans
      (N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_left)
  have h₂ : N.rel O.1 C.1 = N.rel O.1 A.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.rel_inf O.1 C.1, ← N.rel_inf O.1 A.1, inf_comm O.1, inf_comm O.1]
    exact N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_right
  have h₁' := congrArg ENNReal.toReal h₁
  have h₂' := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add (relDistinct _ _) (relDistinct _ _)] at h₁' h₂'
  rw [ENNReal.toReal_add (relDistinct _ _) (relDistinct _ _)] at h₁'
  rw [← N.rel_inf]
  change (N.rel A.1 C.1).toReal = (N.rel A.1 O.1).toReal - (N.rel O.1 A.1).toReal -
    ((N.rel C.1 O.1).toReal - (N.rel O.1 C.1).toReal)
  linarith

theorem eNNRealEqRel_2 (A B : N.L ι) : ENNReal.ofReal (RealValuedLattice.rankDistance A B) = N.rel A.1 B.1 + N.rel B.1 A.1 := by
  rw [RealValuedLattice.relIdentity_2, ← relIdentity_4, ← relIdentity_4, ← ENNReal.toReal_add (relDistinct _ _) (relDistinct _ _),
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨relDistinct _ _, relDistinct _ _⟩)]

theorem existsLimSig (a : ℕ → N.L ι)
    (h : ∀ ε > (0 : ℝ≥0∞), ∃ k, ∀ m ≥ k, ∀ n ≥ k, N.rel (a m).1 (a n).1 + N.rel (a n).1 (a m).1 < ε) :
    ∃ b : N.L ι, Tendsto (fun n => N.rel (a n).1 b.1 + N.rel b.1 (a n).1) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := RealValuedLattice.existsLimSig a fun ε hε => by
    obtain ⟨k, hk⟩ := h (.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    exact ⟨k, fun m hm n hn => (ENNReal.ofReal_lt_ofReal_iff hε).1 (eNNRealEqRel_2 (a m) (a n) ▸ hk m hm n hn)⟩
  exact ⟨b, by simpa only [eNNRealEqRel_2, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb⟩

theorem valuationSubringEqS {a : ℕ → N.toSubmoduleSystem.Sub ι} (ha : ∀ n, a n ∈ N.L ι) (anti : Antitone a) (c : N.L ι)
    (hc : ∀ n, c.1 ≤ a n) : ∃ b ∈ N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.rel (a n) b) atTop (𝓝 0) := by
  obtain ⟨b, hb, hb'⟩ := N.complete.down a anti
    (ne_top_of_le_ne_top (relDistinct ⟨_, ha 0⟩ c) (iSup_le fun n => N.relBound _ (hc n)))
  exact ⟨b, N.closed a b ha (by simpa only [hb, add_zero] using hb'), fun n => N.strict (hb n), hb'⟩

theorem shiftEqA (A : N.L ι) : N.shift 0 ι A = A := ShiftLattice.shiftEqA A

def shiftInProof (N : LatticeSystem.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.L ι := N.shift (-φ) ι ⟨_, N.pow_mem ι⟩

@[simp] theorem shiftIdentity_11 (φ : ℝ) : (shiftInProof N φ ι).1 = N.subInProof_45 φ ι := rfl

theorem shiftMem (φ : ℝ) : N.subInProof_45 φ ι ∈ N.L ι := (shiftInProof N φ ι).2

theorem negZeroEq : N.subInProof_45 0 ι = N.o.pow ι := by rw [LatticeSystem.subInProof_45, neg_zero, shiftEqA]

theorem shiftIdentity_20 (s φ : ℝ) : N.shift s ι (shiftInProof N φ ι) = shiftInProof N (φ - s) ι := by
  rw [shiftInProof, shiftInProof, ← N.shift_add, neg_sub, sub_eq_add_neg]

theorem antitoneGt : Antitone fun φ => N.subInProof_45 φ ι := fun φ φ' h => by
  have := (N.shift (-φ') ι).monotone (show (⟨_, N.pow_mem ι⟩ : N.L ι) ≤ N.shift (φ' - φ) ι ⟨_, N.pow_mem ι⟩ from
    (N.pow_le_shift_and_rel_eq (φ' - φ) ι (sub_nonneg.2 h)).1)
  rwa [← N.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this

theorem shiftIdentitySupEqRightLe (t : Matrix κ ι R) (φ : ℝ) : (N.subInProof_45 φ ι).map t ≤ N.subInProof_45 φ κ := by
  have h := N.shift_map_sup (-φ) t ⟨_, N.pow_mem ι⟩ ⟨_, N.pow_mem κ⟩
  simp only [sup_eq_right.2 (arithmeticActionSumMemLe t N.o)] at h
  exact le_sup_left.trans h.ge

theorem leAntisymmUnivIdentityEq (φ : ℝ) : (N.subInProof_45 φ Unit).pow ι = N.subInProof_45 φ ι := by
  refine le_antisymm ?_ fun x hx => aevalMemSubmodule_3.2 fun j => ?_
  · rw [univIdentity_12]
    exact Finset.sup_le fun j _ => shiftIdentitySupEqRightLe _ φ
  · exact comapSubmoduleIff_4.1 (comapSubmoduleIff.1 (shiftIdentitySupEqRightLe (matrixInProof_76 R fun _ : Unit => j) φ) hx)

theorem shiftIdentity_10 (s φ : ℝ) (A : N.L ι) :
    (N.shift s ι (A ⊔ shiftInProof N φ ι)).1 = (N.shift s ι A).1 ⊔ N.subInProof_45 (φ - s) ι := by
  rw [OrderIso.map_sup, shiftIdentity_20]
  rfl

end ArithmeticProofFramework.DepCondition
