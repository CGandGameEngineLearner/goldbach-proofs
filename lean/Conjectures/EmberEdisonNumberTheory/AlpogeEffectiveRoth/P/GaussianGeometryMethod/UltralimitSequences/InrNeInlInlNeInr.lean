module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.PairFilterLogUpdateCommData

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.UltrafilterLamPlaceClsData
open Function (update update_of_ne)

variable {R : UltrafilterFilterAtTopUniformOnData} {σ : Type} [Fintype σ] {m : ℕ}

def ext {n : ℕ} (m : ℕ) (a : σ × Fin n → ℝ≥0) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim (fun β => a (β, p.2)) 0 p.1

def mvPolynomialIffAeval_2 {n : ℕ} (σ : Type) (y : Fin 2 → Fin n → ℝ≥0) (l : Fin m) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim 0 (fun k => if k.1 = l then y k.2 p.2 else 0) p.1

variable (W : ConeActMulActionDepthData R) {V : σ ⊕ Fin m × Fin 2 → submoduleProjectiveVarieties}

theorem inlIdentity_28 (h : ConeActMulActionDepthData.FamImpl R V) (a : σ × Fin R.n → ℝ≥0) : W.K V (ext m a) = W.K (V ∘ Sum.inl) a :=
  W.locLamGt V Function.Embedding.inl _ h.1 h.2 (by rintro ⟨β | k, j⟩ hp <;> simp_all [ext])

theorem matrixEqMin_10 (h : ConeActMulActionDepthData.FamImpl R V) (y : Fin 2 → Fin R.n → ℝ≥0) (l l' : Fin m) :
    matrixInProof (W.K V (mvPolynomialIffAeval_2 σ y l)) (W.K V (mvPolynomialIffAeval_2 σ y l')) = if l = l' then
      ∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.matrixEqMin h, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single l (fun k _ hk => by simp [mvPolynomialIffAeval_2, hk])
    (by simp)]
  by_cases e : l = l' <;> simp [mvPolynomialIffAeval_2, e]

theorem updateIdentity_11 [DecidableEq σ] {α : σ} {Z : submoduleProjectiveVarieties} (h : ConeActMulActionDepthData.FamImpl R V) (h' : ConeActMulActionDepthData.FamImpl R (update V (.inl α) Z))
    (y : Fin 2 → Fin R.n → ℝ≥0) (l : Fin m) : W.K (update V (.inl α) Z) (mvPolynomialIffAeval_2 σ y l) = W.K V (mvPolynomialIffAeval_2 σ y l) :=
  W.embeddingSubtypeEq h' h _ (by
    rintro (β | k) ⟨j, hj⟩
    exacts [absurd rfl hj, update_of_ne Sum.inr_ne_inl _ _])

noncomputable def logInProof_79 (R : UltrafilterFilterAtTopUniformOnData) (w' : ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  ![fun i => w' i + 3 * Real.log (R.J i), fun i => w' i + Real.log (R.J i)]

theorem logInProof_73 {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hw : R.FilterLogCondition w) (hw' : R.FilterLogCondition w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) (b : Fin 2) :
    R.FilterLogCondition (logInProof_79 R w' b) := by
  refine filterUpwardsInProof_2 hw' hw ?_
  filter_upwards [h2, logNonneg_10] with i h₁ h₂
  have h₃ := Real.log_natCast_nonneg (u i)
  fin_cases b <;> simp only [logInProof_79, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    constructor <;> linarith

omit [Fintype σ] in
theorem elimGtLog {u : ℕ → ℕ} {z : σ → ℕ → ℝ} {α γ : σ} (hNeInProof : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ z α i) (l : Fin m) :
    PairFilterLogUpdateCommData R u (Sum.elim z fun k : Fin m × Fin 2 => logInProof_79 R (z γ) k.2) (.inl α) (.inr (l, 0)) (.inr (l, 1))
      (.inl γ) where
  hPDistinct := Sum.inl_ne_inr
  hQDistinct_2 := Sum.inl_ne_inr
  hNeInProof_3 := Sum.inl_injective.ne hNeInProof
  natDegreeEqEval := by simp
  hQDistinct := Sum.inr_ne_inl
  pair := by
    filter_upwards [h1, logNonneg_10] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) = z γ i + Real.log (R.J i) + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i + Real.log (R.J i)
    constructor <;> linarith
  top := by
    filter_upwards [h2, logNonneg_10] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) + Real.log (u i) + Real.log (R.J i) ≤ z α i
    linarith
  low := Eventually.of_forall fun _ => le_rfl

end ArithmeticProofFramework.Ultralimits.UltrafilterLamPlaceClsData
