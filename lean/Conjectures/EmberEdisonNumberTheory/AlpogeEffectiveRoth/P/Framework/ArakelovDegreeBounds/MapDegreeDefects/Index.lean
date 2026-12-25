module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ArithmeticCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RelBound

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace SubringCondition_2
open ArithmeticGaussianGeometry

section htsInProof_4
variable {ι ι' : Type} (e : Option ι' ≃ ι)

open Classical in
def matrixInProof_419 : Matrix ι ι' ℤ := fun k j => if k = e (some j) then 1 else 0
def elimMatrix_4 (v : ι' → ℤ) : ι → ℤ := fun k => (e.symm k).elim 1 v
open Classical in
def matrixInProof_336 : Matrix Unit ι ℤ := fun _ k => if k = e none then 1 else 0

theorem elimMatrixEqOne (v : ι' → ℤ) : elimMatrix_4 e v (e none) = 1 := by simp [elimMatrix_4]
theorem elimMatrixIdentity (v : ι' → ℤ) (j : ι') : elimMatrix_4 e v (e (some j)) = v j := by simp [elimMatrix_4]

variable [Fintype ι']
theorem matrixEqZero_80 (u : ι' → ℤ) : (matrixInProof_419 e).mulVec u (e none) = 0 := by
  simp [matrixInProof_419, Matrix.mulVec, dotProduct]
theorem matrixIdentity_838 (u : ι' → ℤ) (j : ι') : (matrixInProof_419 e).mulVec u (e (some j)) = u j := by
  classical
  simp [matrixInProof_419, Matrix.mulVec, dotProduct]

def matrixInProof_686 {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ) : Matrix ι (Fin (n + 1)) ℤ :=
  fun k => Fin.cons (elimMatrix_4 e v k) fun i => (matrixInProof_419 e).mulVec (fun j => w j i) k

variable {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ)
theorem matrixEqElimMatrix (k : ι) : matrixInProof_686 e v w k 0 = elimMatrix_4 e v k := rfl
theorem matrixIdentity_567 (k : ι) (i : Fin n) :
    matrixInProof_686 e v w k i.succ = (matrixInProof_419 e).mulVec (fun j => w j i) k := rfl

theorem relBoundEqOne : relBound_6 (matrixInProof_686 e v w) (e none) = 1 := by
  simp [relBound_6, Fin.sum_univ_succ, matrixEqElimMatrix, matrixIdentity_567, elimMatrixEqOne, matrixEqZero_80]
theorem relBoundIdentity (j : ι') :
    relBound_6 (matrixInProof_686 e v w) (e (some j)) = (if v j = 0 then 0 else 1) + relBound_6 w j := by
  simp [relBound_6, Fin.sum_univ_succ, matrixEqElimMatrix, matrixIdentity_567, elimMatrixIdentity, matrixIdentity_838]

theorem inlEqSum_2 [Fintype ι] (f : ι → ℝ) : ∑ k, f k = f (e none) + ∑ j, f (e (some j)) := by
  rw [← e.sum_comp, Fintype.sum_option]

end htsInProof_4

variable {A : ArithmeticGaussianGeometry} {ι κ : Type} [Fintype ι] [Fintype κ]

def index (ℓ : Nat.Primes) (S' S : A.M.Sub ι) (v : ι → ℤ) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.realize ℓ S') (A.realize ℓ S ⊔ SubmoduleSystem.Sub.columnImage v (A.pl ℓ).T.o)

theorem stepLeN (ℓ : Nat.Primes) (S : A.M.Sub ι) : A.realize ℓ S ≤ (A.pl ℓ).T.o.pow ι := (A.isPure_and_localRank_eq_rank ℓ S).1.2.1

theorem grpOverIdentity (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) (T : A.M.Sub κ) :
    A.realize ℓ (T.comap (intMatrixCast ℚ s)) = (A.pl ℓ).T.o.pow ι ⊓ (A.realize ℓ T).comap s := by
  have := A.realize_inf_comap ℓ s ⊤ T
  rwa [top_inf_eq, subIdentity_2] at this

section Step
variable [DecidableEq ι] [DecidableEq κ] {s : Matrix κ ι ℤ} {r : Matrix ι κ ℤ} {c : ι → ℤ} {d : Matrix Unit ι ℤ}
  (h : ArithmeticCondition s r c d)
include h

theorem ArithmeticCondition.indexIdentity_9 (ℓ : Nat.Primes) (S : A.M.Sub ι) :
    index ℓ ((rationalImage s S).comap (intMatrixCast ℚ s)) S c = A.localImageDefectENNReal ℓ s S := by
  rw [index, grpOverIdentity, ← h.algebraMapEqI _ (stepLeN ℓ S)]
  exact h.relIdentity_54 _ _ (stepLeN ℓ _) _

theorem ArithmeticCondition.indexIdentity_5 (ℓ : Nat.Primes) (T' T : A.M.Sub κ) (u : κ → ℤ) :
    index ℓ (T'.comap (intMatrixCast ℚ s)) (T.comap (intMatrixCast ℚ s)) (r.mulVec u) = index ℓ T' T u := by
  rw [index, grpOverIdentity, grpOverIdentity, ← h.scalarColumnImageEqComapSubmodule]
  exact h.relIdentity_54 _ _ (stepLeN ℓ _) _

theorem ArithmeticCondition.evalDistinctEqSubmoduleSystem (S : A.M.Sub ι) :
    (rationalImage s S).comap (intMatrixCast ℚ s) = S ⊔ SubmoduleSystem.Sub.columnImage (fun k => (c k : ℚ)) ⊤ := by
  have := (h.ofRealIdentity_3 (Int.castRingHom ℚ)).algebraMapEqI ⊤ (Z := S) (le_top.trans subEqTop_15.ge)
  rwa [subEqTop_15, top_inf_eq] at this

theorem ArithmeticCondition.submoduleSystemEqComapSubmodule (T : A.M.Sub κ) (u : κ → ℤ) :
    (T ⊔ SubmoduleSystem.Sub.columnImage (fun j => (u j : ℚ)) ⊤).comap (intMatrixCast ℚ s) =
      T.comap (intMatrixCast ℚ s) ⊔ SubmoduleSystem.Sub.columnImage (fun k => (r.mulVec u k : ℚ)) ⊤ := by
  have := (h.ofRealIdentity_3 (Int.castRingHom ℚ)).scalarColumnImageEqComapSubmodule ⊤ T fun j => (u j : ℚ)
  rw [subEqTop_15, top_inf_eq, top_inf_eq] at this
  have hcast : (fun k => (r.mulVec u k : ℚ)) = (r.map (Int.castRingHom ℚ)).mulVec fun j => (u j : ℚ) := by
    funext k
    simp [Matrix.mulVec, dotProduct]
  rw [hcast]
  exact this

theorem ArithmeticCondition.comapSubmoduleMass (hc : Fintype.card ι = Fintype.card κ + 1) (T : A.M.Sub κ) :
    FiniteMassSubmoduleSystem.rank (M := A.M) (T.comap (intMatrixCast ℚ s)) = FiniteMassSubmoduleSystem.rank T + 1 := by
  rw [← A.mass]
  exact (h.ofRealIdentity_3 (Int.castRingHom ℚ)).comapSubmoduleEqSub_2 A.M hc T

end Step

structure SubMatrixLamScoreData (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) {n : ℕ} (v : Matrix ι (Fin n) ℤ)
    (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ) : Prop where
  first : T 0 = S
  next : ∀ i : Fin n, T (i + 1) = T i ⊔ SubmoduleSystem.Sub.columnImage (fun j => (v j i : ℚ)) ⊤
  last : T n = ⊤
  contDiffAtIdentity : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j
  ind : X = ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
    ∑ i : Fin n, index ℓ (T (i + 1)) (T i) fun j => v j i
  score : y = ∑ j, a j - ∑ i : Fin n, lam i * (FiniteMassSubmoduleSystem.rank (T (i + 1)) - FiniteMassSubmoduleSystem.rank (T i)) -
    ∑ j, Real.log (c j + relBound_6 v j : ℕ)

omit [Fintype ι] in
theorem sIdentity_41 [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' :=
  sIdentity_6 fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem SubMatrixLamScoreData.aevalEqZero_2 [IsEmpty ι] (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) :
    SubMatrixLamScoreData S a c 0 0 (n := 0) 0 (fun _ => S) 0 where
  first := rfl
  next i := i.elim0
  last := sIdentity_41 _ _
  contDiffAtIdentity _ i := i.elim0
  ind := by simp
  score := by simp

theorem SubMatrixLamScoreData.logGtRec [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) {u : κ → ℤ} {s : Matrix κ ι ℤ}
    (hs : ArithmeticCondition s (matrixInProof_419 e) (elimMatrix_4 e u) (matrixInProof_336 e)) {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
    {X : ℝ≥0∞} {y : ℝ} (hu : ∀ j, u j ≠ 0 → Real.log |(u j : ℝ)| ≤ a (e none) - a (e (some j)))
    {n : ℕ} {v : Matrix κ (Fin n) ℤ} {T : ℕ → A.M.Sub κ} {lam : Fin n → ℝ}
    (h : SubMatrixLamScoreData (rationalImage s S) (fun j => a (e (some j))) (fun j => c (e (some j)) + if u j = 0 then 0 else 1)
      X y v T lam) :
    SubMatrixLamScoreData S a c (A.globalImageDefectENNReal s S + X) (y + a (e none) * (FiniteMassSubmoduleSystem.rank S - FiniteMassSubmoduleSystem.rank (rationalImage s S)) - Real.log (1 + c (e none)))
      (matrixInProof_686 e u v) (fun i => i.rec S fun i _ => (T i).comap (intMatrixCast ℚ s)) (Fin.cons (a (e none)) lam) := by
  have hcard : Fintype.card ι = Fintype.card κ + 1 := by rw [← Fintype.card_congr e, Fintype.card_option]
  refine ⟨rfl, fun i => ?_, ?_, fun k i => ?_, ?_, ?_⟩
  · refine i.cases ?_ fun i => ?_
    · change (T 0).comap (intMatrixCast ℚ s) = _
      rw [h.first]
      exact hs.evalDistinctEqSubmoduleSystem S
    · change (T (i + 1)).comap (intMatrixCast ℚ s) = _
      rw [h.next i]
      exact hs.submoduleSystemEqComapSubmodule _ _
  · change (T n).comap (intMatrixCast ℚ s) = ⊤
    rw [h.last]
    exact subEqTop_2 _
  · obtain ⟨k, rfl⟩ := e.surjective k
    refine i.cases ?_ fun i => ?_ <;> cases k with
    | none => simp [matrixEqElimMatrix, matrixIdentity_567, elimMatrixEqOne, matrixEqZero_80]
    | some j =>
      simp only [matrixEqElimMatrix, matrixIdentity_567, elimMatrixIdentity, matrixIdentity_838, Fin.cons_zero, Fin.cons_succ]
      first | exact hu j | exact h.contDiffAtIdentity j i
  · rw [h.ind, globalImageDefectENNReal, ← ENNReal.tsum_add]
    refine tsum_congr fun ℓ => ?_
    rw [← mul_add, Fin.sum_univ_succ, ← hs.indexIdentity_9 ℓ S, ← h.first]
    congr 2
    exact Finset.sum_congr rfl fun i _ => (hs.indexIdentity_5 ℓ _ _ _).symm
  · rw [h.score, inlEqSum_2 e, inlEqSum_2 e, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, hs.comapSubmoduleMass hcard, h.first,
      relBoundEqOne, relBoundIdentity, add_assoc, add_sub_add_right_eq_sub, Nat.rec_zero]
    rw [Nat.cast_add (c (e none)), Nat.cast_one, add_comm (c (e none) : ℝ)]
    ring

theorem SubMatrixLamScoreData.logBound_24 {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.stepSubspaces) {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞}
    {y : ℝ} {n : ℕ} {v : Matrix ι (Fin n) ℤ} {T : ℕ → A.M.Sub ι} {lam : Fin n → ℝ}
    (h : SubMatrixLamScoreData (BinaryForms.piSubspace U) a c X y v T lam) :
    X ≠ ∞ ∧ X.toReal + y ≤ ∑ j, (a j * FiniteMassSubmoduleSystem.rank (U j) + Real.binEntropy (FiniteMassSubmoduleSystem.rank (U j))) := by
  classical
  obtain ⟨w, hw, hle⟩ := A.primeDefectBound n U v T hU h.first h.next h.last
  have hX : X ≤ ENNReal.ofReal (logWeightPlusEntropy (Matrix.fromCols (1 : Matrix ι ι ℤ) v) w) := h.ind.le.trans hle
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX, ?_⟩
  have h1 := ENNReal.toReal_le_of_le_ofReal (valueNonneg_131 hw) hX
  have h2 := matrixLeLam hw h.contDiffAtIdentity c
  rw [h.score]
  linarith

end SubringCondition_2
end ArithmeticProofFramework
