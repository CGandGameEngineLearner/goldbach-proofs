module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.HcolsMatrix
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Reindex
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.AppIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RelIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.KroneckerMapTagTheory
open SubmoduleSystem SubmoduleSystem.Sub

section lattice
variable (M : MeasuredSubmoduleSystem.{0} ℚ) {σ : Type} [Fintype σ] (K : M.toSubmoduleSystem.Sub σ)

def relToReal_2 (X : M.toSubmoduleSystem.Sub σ) : ℝ := (M.rel X K).toReal

variable {M K} {T X Y : M.toSubmoduleSystem.Sub σ}

theorem eNNRealToRealMonoLe_2 (h : X ≤ Y) (hY : M.rel Y K ≠ ∞) : relToReal_2 M K X ≤ relToReal_2 M K Y :=
  ENNReal.toReal_mono hY (M.relBound_3 h K)

theorem addIdentity_205 (hT : M.rel T K ≠ ∞) (hX : K ≤ X) (hY : K ≤ Y) (hX' : X ≤ T) (hY' : Y ≤ T) :
    relToReal_2 M K (X ⊓ Y) = relToReal_2 M K X + relToReal_2 M K Y - relToReal_2 M K (X ⊔ Y) := by
  have fin {Z : M.toSubmoduleSystem.Sub σ} (h : Z ≤ T) : M.rel Z K ≠ ∞ := ne_top_of_le_ne_top hT (M.relBound_3 h K)
  have h := congrArg ENNReal.toReal (M.relIdentity_5 hX hY)
  rw [sup_idem, inf_idem, ENNReal.toReal_add (fin hX') (fin hY'),
    ENNReal.toReal_add (fin (sup_le hX' hY')) (fin (inf_le_left.trans hX'))] at h
  simp only [relToReal_2]
  linarith

theorem addBound_145 {a b c d : M.toSubmoduleSystem.Sub σ} (ha : K ≤ a) (hb : K ≤ b) (hc : K ≤ c) (hd : K ≤ d)
    (hT : M.rel ((a ⊔ b) ⊔ (c ⊔ d)) K ≠ ∞) :
    relToReal_2 M K (a ⊓ c) + relToReal_2 M K (b ⊓ d) - relToReal_2 M K ((a ⊔ b) ⊓ (c ⊔ d)) ≤ relToReal_2 M K (a ⊓ d) := by
  have fin {Z : M.toSubmoduleSystem.Sub σ} (h : Z ≤ a ⊔ b) : M.rel Z K ≠ ∞ :=
    ne_top_of_le_ne_top hT (M.relBound_3 (h.trans le_sup_left) K)
  have cNePow := addIdentity_205 (fin le_rfl) (le_inf ha hc) (le_inf hb hd) (inf_le_left.trans le_sup_left)
    (inf_le_left.trans le_sup_right)
  have meet : relToReal_2 M K ((a ⊓ c) ⊓ (b ⊓ d)) ≤ relToReal_2 M K (a ⊓ d) :=
    eNNRealToRealMonoLe_2 (inf_le_inf inf_le_left inf_le_right) (fin (inf_le_left.trans le_sup_left))
  have join : relToReal_2 M K ((a ⊓ c) ⊔ (b ⊓ d)) ≤ relToReal_2 M K ((a ⊔ b) ⊓ (c ⊔ d)) :=
    eNNRealToRealMonoLe_2 (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))
      (fin inf_le_left)
  linarith
end lattice

section detNeZero_2
variable {M : SubmoduleSystem.{0} ℚ} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem scalarColumnImageBound_4 (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : columnImage (fun m => q m i) (U i) ≤ detNeZero_2 q U :=
  le_sup (f := fun i => columnImage (fun m => q m i) (U i)) (mem_univ i)

theorem scalarColumnImageBound (v : σ → ℚ) (U : M.Sub Unit) : columnImage v U ≤ pow σ U := by
  simpa only [nIdentity, columnImage] using arithmeticActionSumMemLe (Matrix.of fun i (_ : Unit) => v i) U

theorem matrixIdentity_109 [DecidableEq σ] (K : M.Sub Unit) : mvPolynomialIffEval (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  rw [powEqENNReal, mvPolynomialIffEval]
  congr 1
  funext k
  congr 1
  funext _ m
  simp [selImpl, Matrix.one_apply, eq_comm]

theorem matrixIdentity_65 [DecidableEq σ] (U : M.Sub Unit) : detNeZero_2 (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U :=
  (PreorderBlockTheory.matrixIdentity_65 _).trans (matrixIdentity_109 U)
end detNeZero_2

section span
variable {C R : Type} [Preorder C] [Preorder R] {r : PreorderMatrixColTagData C R} (ρ : PreorderSubMonotoneTagData r) (k : R)
  {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ]

def isUnitGtElim (a : ι → C) (v : Matrix σ ι ℚ) : ρ.Sub σ := detNeZero_2 v (ρ.U ∘ a) ⊔ pow σ (ρ.K k)

theorem sumRangeLe (a : ι → C) (v : Matrix σ ι ℚ) : pow σ (ρ.K k) ≤ isUnitGtElim ρ k a v := le_sup_right

theorem scalarColumnImageBound_2 (a : ι → C) (v : Matrix σ ι ℚ) (i : ι) : columnImage (fun m => v m i) (ρ.U (a i)) ≤ isUnitGtElim ρ k a v :=
  (scalarColumnImageBound_4 v (ρ.U ∘ a) i).trans le_sup_left

theorem atomBound {a : ι → C} {v : Matrix σ ι ℚ} {T : ρ.Sub σ} (hK : pow σ (ρ.K k) ≤ T)
    (h : ∀ i, columnImage (fun m => v m i) (ρ.U (a i)) ≤ T) : isUnitGtElim ρ k a v ≤ T :=
  sup_le (Finset.sup_le fun i _ => h i) hK

theorem relIdentity_51 (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (isUnitGtElim ρ k a v) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a v := by
  classical
  have h := ρ.rel_eq a (fun _ : σ => k) 1 v
  rw [Matrix.one_mul] at h
  rw [isUnitGtElim, ρ.M.relIdentity, ← matrixIdentity_109]
  exact h

theorem relDistinct_11 (a : ι → C) (v : Matrix σ ι ℚ) : ρ.M.rel (isUnitGtElim ρ k a v) (pow σ (ρ.K k)) ≠ ∞ := by
  rw [relIdentity_51]
  exact ENNReal.coe_ne_top

theorem eNNRealToRealGt (a : ι → C) (v : Matrix σ ι ℚ) :
    relToReal_2 ρ.M.toMeasuredSubmoduleSystem (pow σ (ρ.K k)) (isUnitGtElim ρ k a v) = r.N (fun _ : σ => k) a v :=
  congrArg ENNReal.toReal (relIdentity_51 ρ k a v)

theorem matrixEqInl (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    isUnitGtElim ρ k (Sum.elim a a') (Matrix.fromCols v v') = isUnitGtElim ρ k a v ⊔ isUnitGtElim ρ k a' v' := by
  rw [isUnitGtElim, Sum.comp_elim, PreorderBlockTheory.matrixIdentity_68, sup_sup_distrib_right]
  rfl

theorem elimIdentity_28 (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    relToReal_2 ρ.M.toMeasuredSubmoduleSystem (pow σ (ρ.K k)) (isUnitGtElim ρ k a v ⊓ isUnitGtElim ρ k a' v') =
      r.N (fun _ : σ => k) a v + r.N (fun _ : σ => k) a' v' -
        r.N (fun _ : σ => k) (Sum.elim a a') (Matrix.fromCols v v') := by
  have hT := relDistinct_11 ρ k (Sum.elim a a') (Matrix.fromCols v v')
  rw [matrixEqInl] at hT
  rw [addIdentity_205 hT (sumRangeLe ..) (sumRangeLe ..) le_sup_left le_sup_right, ← matrixEqInl, eNNRealToRealGt, eNNRealToRealGt,
    eNNRealToRealGt]

theorem matrixIdentity_133 [DecidableEq σ] (c : C) : isUnitGtElim ρ k (fun _ : σ => c) 1 = pow σ (ρ.U c ⊔ ρ.K k) := by
  rw [leAntisymmSupLeEq, ← matrixIdentity_65 (ρ.U c)]
  rfl
end span

theorem cardIdentity_54 {C R : Type} [Preorder C] [Preorder R] (r : PreorderMatrixColTagData C R) (k : R) (c : C) (σ : Type) [Fintype σ]
    [DecidableEq σ] : (r.N (fun _ : σ => k) (fun _ : σ => c) 1 : ℝ) = Fintype.card σ * r.ackMembership k c := by
  obtain ⟨ρ⟩ := r.hcolsMatrix
  have h (τ : Type) [Fintype τ] [DecidableEq τ] : (r.N (fun _ : τ => k) (fun _ : τ => c) 1 : ℝ) =
      Fintype.card τ * (ρ.M.rel (ρ.U c ⊔ ρ.K k) (ρ.K k)).toReal := by
    rw [← eNNRealToRealGt ρ, matrixIdentity_133, relToReal_2, ρ.M.relEqCard, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [PreorderMatrixColTagData.ackMembership, h σ, h Unit, Fintype.card_unit, Nat.cast_one, one_mul]

section supportLeCard
variable {C C' R : Type} {r : CardMonoCondition (C × C') R} (ρ : PreorderSubMonotoneTagData r) (k : Tag R)
  {ι κ ι' κ' σ σ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype σ] [Fintype σ']

def supportLeCard (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) : ρ.Sub (σ × σ') :=
  isUnitGtElim ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v')

theorem leSupRightLe_3 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    pow (σ × σ') (ρ.K k) ≤ supportLeCard ρ k a v a' v' := le_sup_right

theorem scalarColumnImageBound_9 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) (i : ι) (j : ι') :
    columnImage (fun m : σ × σ' => v m.1 i * v' m.2 j) (ρ.U ((a i).mul (a' j))) ≤ supportLeCard ρ k a v a' v' :=
  scalarColumnImageBound_2 ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') (i, j)

theorem elimIdentity_22 (a : ι → Tag C) (b : κ → Tag C) (v : Matrix σ ι ℚ) (w : Matrix σ κ ℚ) (a' : ι' → Tag C')
    (v' : Matrix σ' ι' ℚ) :
    supportLeCard ρ k a v a' v' ⊔ supportLeCard ρ k b w a' v' = supportLeCard ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' := by
  refine le_antisymm (sup_le (atomBound ρ k (sumRangeLe ..) fun i => ?_) (atomBound ρ k (sumRangeLe ..) fun i => ?_))
    (atomBound ρ k (le_sup_of_le_left (sumRangeLe ..)) ?_)
  · exact scalarColumnImageBound_9 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inl i.1) i.2
  · exact scalarColumnImageBound_9 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inr i.1) i.2
  · rintro ⟨i | i, j⟩
    · exact le_sup_of_le_left (scalarColumnImageBound_9 ρ k a v a' v' i j)
    · exact le_sup_of_le_right (scalarColumnImageBound_9 ρ k b w a' v' i j)

theorem elimIdentity_25 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (b' : κ' → Tag C') (v' : Matrix σ' ι' ℚ)
    (w' : Matrix σ' κ' ℚ) :
    supportLeCard ρ k a v a' v' ⊔ supportLeCard ρ k a v b' w' = supportLeCard ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') := by
  refine le_antisymm (sup_le (atomBound ρ k (sumRangeLe ..) fun i => ?_) (atomBound ρ k (sumRangeLe ..) fun i => ?_))
    (atomBound ρ k (le_sup_of_le_left (sumRangeLe ..)) ?_)
  · exact scalarColumnImageBound_9 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inl i.2)
  · exact scalarColumnImageBound_9 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inr i.2)
  · rintro ⟨i, j | j⟩
    · exact le_sup_of_le_left (scalarColumnImageBound_9 ρ k a v a' v' i j)
    · exact le_sup_of_le_right (scalarColumnImageBound_9 ρ k a v b' w' i j)
end supportLeCard

theorem elimLeAdd {C R : Type} (r : CardMonoCondition C R) (k : Tag R) {c₀ : C} (hc : ∀ c, r.TagMatrixCondition c c₀) {ι σ : Type}
    [Fintype ι] [Fintype σ] [DecidableEq σ] (a : ι → C) (v : Matrix σ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : σ => k) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : σ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) +
        r.N (fun _ : σ => k) (fun i => ⟨a i, 0⟩) v ≤
      r.N (fun _ : σ => k) (fun i => ⟨a i, c⟩) v + r.N (fun _ : σ => k) (fun _ : σ => ⟨c₀, 0⟩) 1 := by
  obtain ⟨ρ⟩ := r.hcolsMatrix
  have high : isUnitGtElim ρ k (fun i => ⟨a i, 0⟩) v ≤ isUnitGtElim ρ k (fun i => ⟨a i, c⟩) v :=
    atomBound ρ k (sumRangeLe ..) fun i =>
      (scalarColumnImageInclusion _ (ρ.monotoneInProof_7 (show (⟨a i, 0⟩ : Tag C) ≤ ⟨a i, c⟩ from ⟨rfl, h0⟩))).trans
        (scalarColumnImageBound_2 ρ k (fun i => ⟨a i, c⟩) v i)
  have plain : isUnitGtElim ρ k (fun i => ⟨a i, 0⟩) v ≤ isUnitGtElim ρ k (fun _ : σ => ⟨c₀, 0⟩) 1 := by
    refine atomBound ρ k (sumRangeLe ..) fun i => (scalarColumnImageBound ..).trans ?_
    rw [matrixIdentity_133]
    simpa [PreorderSubMonotoneTagData.low] using spanBound_2 (ι := σ) (ρ.lowBound_2 (hc (a i)) 0 fun _ : Unit => k)
  have meet := eNNRealToRealMonoLe_2 (le_inf high plain)
    (ne_top_of_le_ne_top (relDistinct_11 ρ k _ v) (ρ.M.relBound_3 inf_le_left _))
  rw [elimIdentity_28, eNNRealToRealGt] at meet
  linarith

end ArithmeticProofFramework.FlatRealization.KroneckerMapTagTheory
