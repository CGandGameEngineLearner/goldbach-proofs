import Lib.General.Groups.IndexOfProduct
import New.Spanning.Unfolding.FrameMass
import New.Spanning.Unfolding.PoincareSeries
import New.Spanning.Unfolding.ReducedGroups
import New.UpperBound.Seesaw.EdgePairEvaluation
import New.UpperBound.Size.ShortColumns

/-!
# Filling data for admissible data: fit to Y₀, Bessel bounds, standing hypotheses

For admissible data `D`, the file shows that the filling data `New.Data.filling` fit the space `Y₀`.
It also shows that they satisfy the standing hypotheses `New.Filling.IsAdmissible`, so that the
general filling theorem applies.

## Main definitions and results

* `New.Data.filling_fits`: the filling data `New.Data.filling` fit the space `Y₀`
  (`New.Filling.Fits`).
* `New.Data.sourceFormCoords`: source forms in coordinates, indexed by pairs (class, Bessel
  coordinate).
* `New.Data.card_besselSystem_le_pow`, `New.Data.card_besselCoord_le_pow`: the Bessel system at one
  place has at most `b ^ (2 k)` coordinates, and their tensor product at most `b ^ (2 k f)`.
* `New.Data.log_filling_besselDegree_mem_Icc`: two-sided bounds for the logarithm of the degree of
  the Bessel systems.
* `New.Filling.scaledSiegelConst_le_of_relIndex`: general `Filling`-level scaled Siegel constant
  bound for any CM field `E`, any `S : Filling E 𝔰`, and any Route A defect idele directly from
  `sourceLevel`, the mass-telescoping error bound, and the `latticeStabilizer` index lower bound.
* `New.Data.scaledSiegelConst_le` and `instance : D.filling.IsAdmissible`: unconditional
  admissibility of `D.filling` for every totally real base field `kBase`.

Notions from other files:
* `New.Data.spaceY`: for an index `j`, the hermitian space `Y_j` with its adelic frame, hence its
  lattice `𝖬_j`, chosen as in `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`. Only `j = 0`
  occurs in this file.
* `New.Data.chosenGL`: The finite group 𝖦 = ∏ GL_r(𝔽_w), over the chosen places w above p₀ and p₁.
* `New.Data.targetParameter`: The entry i (from 0) of the target parameter at v: k/2 − 1 − i for
  i < k − 1, and Δ/2 − w_{i+2−k}(v) otherwise, where Δ/2 = `D.halfGap` and
  w_j(v) = `D.liftWeight j v`.
* `New.Filling.besselDegree`: The product over infinite places of the degrees of the Bessel systems.
* `New.Data.logLevelTarget`: a number `λ`, built from the mean of the `log (D.weight v)`, from
  `log (M rootDisc / 2π)` and from `log b`, with `λ ≤ log N ≤ λ + √(log b)`.
-/

noncomputable section

/-! ## Fit to Y₀, source forms in coordinates and the projection to target forms -/

namespace New.Data

open Matrix Shape Unitary Units

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

/-- `gradedLatticeBasis` at stage `0` (twisted by `D.defectIdele`) equals `D.filling.latticeBasis`
scaled by `u = D.latticeScale 0` on the whole space and `u⁻¹` on `X₀`. -/
lemma gradedLatticeBasis_zero_eq :
    gradedLatticeBasis D.shape.besselIndexEquiv D.ideleA D.piNIdele (D.latticeScale 0)
        D.defectIdele =
      (Unitary.toUnits (D.latticeScale 0) •
          (toBesselH D.shape (D.N : 𝔸f D.E) (scalarFin D.shape.κ (D.latticeScale 0))⁻¹).1 *
        D.filling.latticeBasis).1 := by
  let u : 𝔸f D.E := (D.latticeScale 0).1
  have h_def : D.filling.defectIdele = D.defectIdele := D.filling_defectIdele
  have h_diag_val : D.filling.defectDiag.val = diagonal (fun i : D.shape.BesselIndex ↦ match i with
      | .inl a => (D.defectIdele ^ (D.shape.ϱ - a.val : ℕ)).val
      | .inr (.inl _) => (1 : 𝔸f D.E)
      | .inr (.inr a) => ((D.defectIdele ^ (D.shape.ϱ - a.val : ℕ))⁻¹).val) := by
    ext i j
    rcases i with a | (a | a) | a <;> rcases j with b | (b | b) | b <;>
      simp [Filling.defectDiag, diagGL, diagonal_apply, h_def]
  -- `u⁻¹ = star u` multiplies only the `X₀` rows of the lattice basis, while `defectDiag` scales
  -- the string rows by `β^(ϱ-a)` and `β^(-(ϱ-a))`.
  have h_prod :
      (toBesselH D.shape (D.N : 𝔸f D.E) (scalarFin D.shape.κ (D.latticeScale 0))⁻¹).1.1 *
          D.filling.latticeBasis.1 =
        fromBlocks (diagonal fun a : Fin D.shape.ϱ ↦ (D.defectIdele ^ (D.shape.ϱ - a.val)).val)
          0 0 (fromBlocks
            (fromBlocks (star u • Filling.scaleAt (star D.piNIdele⁻¹.1) D.shape.k₀) 0
              (of fun (_ : Unit) (j : D.shape.κ) ↦
                if j = D.shape.k₀ then (D.piNIdele * star D.piNIdele)⁻¹.1 else 0) 1)
            0 0 (diagonal fun a : Fin D.shape.ϱ ↦ ((D.defectIdele ^ (D.shape.ϱ - a.val))⁻¹).val)) := by
    have h_embed (a : Gf D.E D.shape.κ) : (toBesselH D.shape (D.N : 𝔸f D.E) a).1.1 =
        fromBlocks 1 0 0 (fromBlocks (fromBlocks a.1.1 0 0 1) 0 0 1) := rfl
    have h_diag_blk : D.filling.defectDiag.val =
        fromBlocks (diagonal fun a : Fin D.shape.ϱ ↦ (D.defectIdele ^ (D.shape.ϱ - a.val)).val)
          0 0 (fromBlocks 1 0 0
            (diagonal fun a : Fin D.shape.ϱ ↦ ((D.defectIdele ^ (D.shape.ϱ - a.val))⁻¹).val)) := by
      rw [h_diag_val]
      ext (a | (a | a) | a) (b | (b | b) | b) <;>
        simp [diagonal_apply, Matrix.one_apply]
    change (toBesselH D.shape (D.N : 𝔸f D.E) (scalarFin D.shape.κ (D.latticeScale 0))⁻¹).1.1 *
        (D.filling.defectDiag.val * (besselLatticeBasis D.shape D.piNIdele).1) = _
    rw [h_embed, h_diag_blk, ← map_inv]
    simp [u, besselLatticeBasis, fromBlocks_multiply, scalarFin,
      ← Unitary.star_eq_inv, smul_eq_diagonal_mul]
  have h_unit (c : 𝔸f D.E) : u * (star u * c) = c := by simp [u, ← mul_assoc]
  have h_exp_lt (a : Fin D.ϱ) :
      ((D.defectIdele ^ stringDefectExp (2 * D.ϱ + 1) ⟨a.val, by omega⟩)⁻¹ : (𝔸f D.E)ˣ).val =
        D.defectIdele.val ^ (D.ϱ - a.val) := by
    have ha : a.val < D.ϱ := a.is_lt
    have he : stringDefectExp (2 * D.ϱ + 1) ⟨a.val, by omega⟩ = -((D.ϱ - a.val : ℕ) : ℤ) := by
      simp only [stringDefectExp]
      have hlt : 2 * a.val < 2 * D.ϱ + 1 := by omega
      simp only [hlt, ↓reduceIte]
      omega
    rw [he, _root_.zpow_neg, inv_inv, zpow_natCast, Units.val_pow_eq_pow_val]
  have h_exp_mid :
      ((D.defectIdele ^ stringDefectExp (2 * D.ϱ + 1) ⟨D.ϱ, by omega⟩)⁻¹ : (𝔸f D.E)ˣ).val = 1 := by
    have he : stringDefectExp (2 * D.ϱ + 1) ⟨D.ϱ, by omega⟩ = 0 := by
      simp only [stringDefectExp]
      have hlt : 2 * D.ϱ < 2 * D.ϱ + 1 := by omega
      simp only [hlt, ↓reduceIte]
      omega
    rw [he, zpow_zero, inv_one, Units.val_one]
  have h_exp_gt (a : Fin D.ϱ) :
      ((D.defectIdele ^ stringDefectExp (2 * D.ϱ + 1) ⟨2 * D.ϱ - a.val, by omega⟩)⁻¹ : (𝔸f D.E)ˣ).val =
        (D.defectIdele⁻¹ : (𝔸f D.E)ˣ).val ^ (D.ϱ - a.val) := by
    have ha : a.val < D.ϱ := a.is_lt
    have he : stringDefectExp (2 * D.ϱ + 1) ⟨2 * D.ϱ - a.val, by omega⟩ = ((D.ϱ - a.val : ℕ) : ℤ) := by
      simp only [stringDefectExp]
      have hge : ¬ 2 * (2 * D.ϱ - a.val) < 2 * D.ϱ + 1 := by omega
      simp only [hge, ↓reduceIte]
      omega
    rw [he, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  rw [Units.val_mul, Units.val_smul, smul_mul_assoc, h_prod]
  -- Compare the entries: equal indices give the scalars, by `h_unit` and `h_exp_*`.
  simp [u, h_unit, ← ext_iff, besselIndexEquiv, gradedLatticeBasis, diagonal_apply, smul_def,
    fromBlocks_smul, Fin.ext_iff, Fin.val_rev, h_exp_lt, h_exp_mid, h_exp_gt]
  and_intros <;> grind

private lemma besselConj_sub_one_eq {E : Type} [Field E] [CMType E] (𝔰 : Shape) (N : ℕ)
    (p : (𝔸f E)ˣ) (b : Gf E 𝔰.κ) :
    ((besselLatticeBasis 𝔰 p)⁻¹ * (toBesselH 𝔰 (N : 𝔸f E) b).1 *
        besselLatticeBasis 𝔰 p).1 - 1 =
      fromBlocks 0 0 0 (fromBlocks (fromCols
        (middleInclusionMatrix 𝔰 p *
          ((b.1.1 - 1) * Filling.scaleAt (star p⁻¹.1) 𝔰.k₀)) 0) 0 0 0) := by
  let B : GL 𝔰.BesselIndex (𝔸f E) := besselLatticeBasis 𝔰 p
  have h_block : (toBesselH 𝔰 (N : 𝔸f E) b).1.1 - 1 =
      fromBlocks 0 0 0 (fromBlocks (fromBlocks (b.1.1 - 1) 0 0 0) 0 0 0) := by
    simp [toBesselH, ← Matrix.ext_iff, Matrix.one_apply]
  have h_diff : (B⁻¹ * (toBesselH 𝔰 (N : 𝔸f E) b).1 * B).1 - 1 =
      B⁻¹.1 * ((toBesselH 𝔰 (N : 𝔸f E) b).1.1 - 1) * B.1 := by
    simp [mul_sub, sub_mul]
  rw [h_diff, h_block]
  simp [B, besselLatticeBasis, fromBlocks_multiply, fromCols_mul_fromBlocks, Matrix.mul_assoc]

private lemma forall_besselConj_sub_one_iff {E : Type} [Field E] [CMType E] (𝔰 : Shape) (N : ℕ)
    (p : (𝔸f E)ˣ) (b : Gf E 𝔰.κ) (Q : 𝔸f E → Prop) (hQ : Q 0) :
    (∀ i j : 𝔰.BesselIndex,
      Q ((((besselLatticeBasis 𝔰 p)⁻¹ * (toBesselH 𝔰 (N : 𝔸f E) b).1 *
        besselLatticeBasis 𝔰 p).1 - 1) i j)) ↔
      ∀ (i : 𝔰.κ ⊕ Unit) (j : 𝔰.κ),
        Q ((middleInclusionMatrix 𝔰 p *
          ((b.1.1 - 1) * Filling.scaleAt (star p⁻¹.1) 𝔰.k₀) :
            Matrix (𝔰.κ ⊕ Unit) 𝔰.κ (𝔸f E)) i j) := by
  rw [besselConj_sub_one_eq]
  simp [hQ]

private lemma middleInclusionMatrix_mul_sub_one_apply {E : Type} [Field E] [CMType E] (𝔰 : Shape)
    (p : (𝔸f E)ˣ) (b : Gf E 𝔰.κ) (i : 𝔰.κ ⊕ Unit) (j : 𝔰.κ) :
    ((middleInclusionMatrix 𝔰 p *
        ((b.1.1 - 1) * Filling.scaleAt (star p⁻¹.1) 𝔰.k₀) :
          Matrix (𝔰.κ ⊕ Unit) 𝔰.κ (𝔸f E)) i j) =
      (match i with
        | Sum.inl r => (if r = 𝔰.k₀ then star p.1 else 1) * (b.1.1 - 1) r j
        | Sum.inr () => -p⁻¹.1 * (b.1.1 - 1) 𝔰.k₀ j) *
        (if j = 𝔰.k₀ then star p⁻¹.1 else 1) := by
  cases i with
  | inl r =>
    simp [middleInclusionMatrix, Filling.scaleAt, Matrix.mul_apply, diagonal_apply,
      mul_ite, ite_mul, mul_assoc]
  | inr u =>
    cases u
    simp [middleInclusionMatrix, Filling.scaleAt, Matrix.mul_apply, diagonal_apply,
      mul_ite, ite_mul, mul_assoc]

private lemma exists_conj_inclXFin_zero_eq :
    ∃ γ : intGL (D.Y 0) (Ô D.E),
      (∀ x : Σ i : Fin 2, D.ChosenPlace i, intGL.map (reduceAt (D.chosenPlace x)) γ = 1) ∧
      ∀ b : Gf D.E D.shape.κ,
        γ.1 * ((D.gradingY 0).inclXFin b).1 * γ.1⁻¹ =
          (besselLatticeBasis D.shape D.piNIdele)⁻¹ *
            (toBesselH D.shape (D.N : 𝔸f D.E) b).1 *
            besselLatticeBasis D.shape D.piNIdele := by
  obtain ⟨γ, hγ_red, (hγ : (D.spaceY 0).xFin.1 =
      gradedLatticeBasis D.shape.besselIndexEquiv D.ideleA D.piNIdele (D.latticeScale 0)
        D.defectIdele * γ.1.1)⟩ := D.exists_spaceY_xFin_eq 0 D.nat_le_of_hasLogBound
  rw [D.gradedLatticeBasis_zero_eq] at hγ
  let B : GL D.shape.BesselIndex (𝔸f D.E) := D.filling.latticeBasis
  let η : Gf D.E D.shape.κ := (scalarFin D.shape.κ (D.latticeScale 0))⁻¹
  let u : (𝔸f D.E)ˣ := Unitary.toUnits (D.latticeScale 0)
  have hxFin : (D.spaceY 0).xFin =
      u • ((toBesselH D.shape (D.N : 𝔸f D.E) η).1 * B) * γ.1 :=
    Units.ext (by simpa [B, η, u, Units.val_mul, Units.val_smul, smul_mul_assoc] using hγ)
  refine ⟨γ, hγ_red, fun b ↦ ?_⟩
  have h_rat : (D.spaceY 0).xFin.1 * ((D.gradingY 0).inclXFin b).1.1 * (D.spaceY 0).xFin⁻¹.1 =
      (toBesselH D.shape (D.N : 𝔸f D.E) b).1.1 := by
    change (D.spaceY 0).ratCoordMatrixFin ((D.gradingY 0).inclXFin b) = _
    rw [(D.gradingY 0).ratCoordMatrixFin_inclXFin]
    exact D.shape.submatrix_fromBlocks_besselIndexEquiv b.1.1
  have h_ratGL : (D.spaceY 0).xFin * ((D.gradingY 0).inclXFin b).1 * (D.spaceY 0).xFin⁻¹ =
      (toBesselH D.shape (D.N : 𝔸f D.E) b).1 := Units.ext h_rat
  have h_comm : (toBesselH D.shape (D.N : 𝔸f D.E) η).1⁻¹ *
      (toBesselH D.shape (D.N : 𝔸f D.E) b).1 *
      (toBesselH D.shape (D.N : 𝔸f D.E) η).1 = (toBesselH D.shape (D.N : 𝔸f D.E) b).1 := by
    have hη : Commute η b := (Seesaw.commute_scalarFin (ν := D.latticeScale 0) b).inv_left
    change ((toBesselH D.shape (D.N : 𝔸f D.E) η)⁻¹ * toBesselH D.shape (D.N : 𝔸f D.E) b *
      toBesselH D.shape (D.N : 𝔸f D.E) η).1 = _
    rw [← map_inv, ← map_mul, ← map_mul, mul_assoc, hη.symm.eq, _root_.inv_mul_cancel_left]
  let A : GL D.shape.BesselIndex (𝔸f D.E) := (toBesselH D.shape (D.N : 𝔸f D.E) η).1 * B
  have h_inv_smul : (u • A)⁻¹ = u⁻¹ • A⁻¹ := by
    refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
    simp only [Units.val_mul, Units.val_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      inv_mul_cancel, Units.mul_inv, one_smul, Units.val_one]
  have h_step : γ.1 * ((D.gradingY 0).inclXFin b).1 * γ.1⁻¹ =
      A⁻¹ * ((D.spaceY 0).xFin * ((D.gradingY 0).inclXFin b).1 * (D.spaceY 0).xFin⁻¹) * A := by
    have hx' : (D.spaceY 0).xFin = (u • A) * γ.1 := hxFin
    rw [hx', _root_.mul_inv_rev (u • A) γ.1, h_inv_smul]
    refine Units.ext ?_
    simp only [Units.val_mul, Units.val_smul, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      inv_mul_cancel, Units.inv_mul, one_smul, mul_one, Units.inv_mul_cancel_left]
  have h_diag_comm : D.filling.defectDiag⁻¹ * (toBesselH D.shape (D.N : 𝔸f D.E) b).1 *
      D.filling.defectDiag = (toBesselH D.shape (D.N : 𝔸f D.E) b).1 := by
    have h_gl : D.filling.defectDiag * (toBesselH D.shape (D.N : 𝔸f D.E) b).1 =
        (toBesselH D.shape (D.N : 𝔸f D.E) b).1 * D.filling.defectDiag :=
      D.filling.defectDiag_mul_toBesselH b
    rw [mul_assoc, ← h_gl, _root_.inv_mul_cancel_left]
  rw [h_step, h_ratGL]
  simp only [A, _root_.mul_inv_rev, mul_assoc]
  calc B⁻¹ * ((toBesselH D.shape (D.N : 𝔸f D.E) η).1⁻¹ *
        ((toBesselH D.shape (D.N : 𝔸f D.E) b).1 *
          ((toBesselH D.shape (D.N : 𝔸f D.E) η).1 * B)))
      = B⁻¹ * (((toBesselH D.shape (D.N : 𝔸f D.E) η).1⁻¹ *
          (toBesselH D.shape (D.N : 𝔸f D.E) b).1 *
          (toBesselH D.shape (D.N : 𝔸f D.E) η).1) * B) := by simp only [mul_assoc]
    _ = B⁻¹ * ((toBesselH D.shape (D.N : 𝔸f D.E) b).1 * B) := by rw [h_comm]
    _ = (besselLatticeBasis D.shape D.piNIdele)⁻¹ *
          ((D.filling.defectDiag⁻¹ * (toBesselH D.shape (D.N : 𝔸f D.E) b).1 *
              D.filling.defectDiag) * besselLatticeBasis D.shape D.piNIdele) := by
            simp only [B, Filling.latticeBasis, _root_.mul_inv_rev, mul_assoc]
            rfl
    _ = _ := by rw [h_diag_comm]

/-- A finite adelic point of U(X₀) preserves the lattice of Y₀ if and only if it is integral and
its last row is that of 1 modulo π. Holds over any totally real base field `kBase` (without
requiring `D.filling` or a principal different). -/
lemma inclXFin_zero_mem_stdLevel_iff {a : Gf D.E (D.X 0)} :
    (D.gradingY 0).inclXFin a ∈ stdLevel D.E (D.Y 0) ↔
      a.val ∈ congruenceGL (Ô D.E ∙ D.piNIdele.val) Sum.inr := by
  obtain ⟨γ, -, h_conj⟩ := D.exists_conj_inclXFin_zero_eq
  let M (b : Gf D.E D.shape.κ) : GL D.shape.BesselIndex (𝔸f D.E) :=
    (besselLatticeBasis D.shape D.piNIdele)⁻¹ * (toBesselH D.shape (D.N : 𝔸f D.E) b).1 *
      besselLatticeBasis D.shape D.piNIdele
  have h_mid_iff (l : Matrix D.shape.κ D.shape.κ (𝔸f D.E)) :
      IsIntMatrix (Ô D.E) (middleInclusionMatrix D.shape D.piNIdele * l) ↔
        IsIntMatrix (Ô D.E) l ∧ ∀ j : D.shape.κ, l D.shape.k₀ j ∈ Ô D.E ∙ D.piNIdele.val := by
    have hπ_mem : D.piNIdele.val ∈ Ô D.E := coe_mem_Ô D.piN
    have h_rows : IsIntMatrix (Ô D.E) (middleInclusionMatrix D.shape D.piNIdele * l) ↔
        IsIntMatrix (Ô D.E) (Filling.scaleAt (star D.piNIdele.val) D.shape.k₀ * l) ∧
          ∀ j : D.shape.κ, D.piNIdele⁻¹.val * l D.shape.k₀ j ∈ Ô D.E := by
      simp [middleInclusionMatrix, IsIntMatrix, Matrix.mul_apply]
    rw [h_rows, Filling.isIntMatrix_scaleAt_mul_iff]
    constructor
    · rintro ⟨⟨-, h_other⟩, h_div⟩
      have h_row (j : D.shape.κ) : l D.shape.k₀ j ∈ Ô D.E := by
        simpa using mul_mem hπ_mem (h_div j)
      refine ⟨fun i j ↦ ?_, fun j ↦ Filling.mem_span_unit_iff.2 (h_div j)⟩
      obtain rfl | hi := eq_or_ne i D.shape.k₀
      · exact h_row j
      · exact h_other i hi j
    · rintro ⟨h_int, h_span⟩
      exact ⟨⟨fun j ↦ mul_mem (star_mem_Ô hπ_mem) (h_int D.shape.k₀ j),
        fun i _ j ↦ h_int i j⟩, fun j ↦ Filling.mem_span_unit_iff.1 (h_span j)⟩
  have h_int_iff (b : Gf D.E D.shape.κ) :
      IsIntMatrix (Ô D.E) ((M b).1 - 1) ↔ b.1 ∈ congruenceGL (Ô D.E ∙ D.piNIdele.val) Sum.inr := by
    have h_unit (w : FinPlace D.E) :
        Valued.v (D.piNIdele.val w) = 1 ∨ Valued.v (D.piNIdele.val (star w)) = 1 := by
      by_cases hw : w ∈ D.piNPlaces
      · exact .inr (by rw [D.isSplitSquarefree_piNIdele.v_apply,
          ite_eq_right (D.isSplitSquarefree_piNIdele.star_notMem w hw)])
      · exact .inl (by rw [D.isSplitSquarefree_piNIdele.v_apply, ite_eq_right hw])
    change (∀ i j, ((M b).1 - 1) i j ∈ Ô D.E) ↔ _
    rw [forall_besselConj_sub_one_iff D.shape D.N D.piNIdele b (fun x ↦ x ∈ Ô D.E) (zero_mem _)]
    change IsIntMatrix (Ô D.E) (middleInclusionMatrix D.shape D.piNIdele *
        ((b.1.1 - 1) * Filling.scaleAt (star D.piNIdele⁻¹.1) D.shape.k₀)) ↔ _
    rw [h_mid_iff,
      Filling.mem_congruenceGL_iff_isIntMatrix_scaleAt D.piNIdele D.shape.k₀ (coe_mem_Ô D.piN)
        h_unit, Filling.isIntMatrix_scaleAt_mul_iff]
    constructor
    · rintro ⟨h_int, h_row⟩
      exact ⟨fun j ↦ Filling.mem_span_unit_iff.1 (h_row j), fun i _ j ↦ h_int i j⟩
    · rintro ⟨h_div, h_other⟩
      refine ⟨fun i j ↦ ?_, fun j ↦ Filling.mem_span_unit_iff.2 (h_div j)⟩
      obtain rfl | hi := eq_or_ne i D.shape.k₀
      · have hπ_mem : D.piNIdele.1 ∈ Ô D.E := coe_mem_Ô D.piN
        have h_mul := mul_mem hπ_mem (h_div j)
        simpa [← mul_assoc] using h_mul
      · exact h_other i hi j
  constructor
  · intro ha
    have hM_int : M a ∈ intGL D.shape.BesselIndex (Ô D.E) := by
      rw [show M a = γ.1 * ((D.gradingY 0).inclXFin a).1 * γ.1⁻¹ from (h_conj a).symm]
      exact mul_mem (mul_mem γ.2 ha) (inv_mem γ.2)
    exact (h_int_iff a).1 (hM_int.isIntMatrix.sub .one)
  · intro ha
    have hM_pos : IsIntMatrix (Ô D.E) (M a).1 := by
      simpa using ((h_int_iff a).2 ha).add .one
    have hM_inv : IsIntMatrix (Ô D.E) (M a)⁻¹.1 := by
      have hM_inv_eq : (M a)⁻¹ = M a⁻¹ := by simp [M, map_inv, mul_assoc]
      rw [hM_inv_eq]
      simpa using ((h_int_iff a⁻¹).2 (inv_mem ha)).add .one
    have hM_mem : M a ∈ intGL D.shape.BesselIndex (Ô D.E) := mem_intGL.2 ⟨hM_pos, hM_inv⟩
    change ((D.gradingY 0).inclXFin a).1 ∈ intGL (D.Y 0) (Ô D.E)
    have h_back : ((D.gradingY 0).inclXFin a).1 = γ.1⁻¹ * M a * γ.1 := by
      rw [show M a = γ.1 * ((D.gradingY 0).inclXFin a).1 * γ.1⁻¹ from (h_conj a).symm]
      simp [mul_assoc]
    rw [h_back]
    exact mul_mem (mul_mem (inv_mem γ.2) hM_mem) γ.2

/-- The finite adelic points of U(X₀) that lie in the principal level of Y₀ at the chosen places
form the level `New.Data.levelX` of X₀. Holds over any totally real base field `kBase` (without
requiring `D.filling` or a principal different). -/
lemma comap_inclXFin_zero_chosenLevel :
    (D.chosenLevel (n := D.Y 0)).comap (D.gradingY 0).inclXFin = D.levelX 0 := by
  obtain ⟨γ, hγ_red, h_conj⟩ := D.exists_conj_inclXFin_zero_eq
  let M (b : Gf D.E D.shape.κ) : GL D.shape.BesselIndex (𝔸f D.E) :=
    (besselLatticeBasis D.shape D.piNIdele)⁻¹ * (toBesselH D.shape (D.N : 𝔸f D.E) b).1 *
      besselLatticeBasis D.shape D.piNIdele
  have h_v_piN (x : Σ i : Fin 2, D.ChosenPlace i) :
      Valued.v (D.piNIdele.val (D.chosenPlace x)) = 1 ∧
        Valued.v (D.piNIdele.val (star (D.chosenPlace x))) = 1 := by
    have h_ne_N : D.levelPrime x.1 ≠ D.N := D.nat_lt_of_hasLogBound.ne
    have h_ch_q : (D.chosenPlace x).q = D.levelPrime x.1 := D.q_eq_levelPrime x.2.2.2
    have h_notMem : D.chosenPlace x ∉ D.piNPlaces := fun hmem ↦ by
      have hq := D.isSplitLevel_piNPlaces.q_eq (D.chosenPlace x) hmem
      rw [h_ch_q] at hq
      exact h_ne_N hq
    have h_star_notMem : star (D.chosenPlace x) ∉ D.piNPlaces := fun hmem ↦ by
      have hq := D.isSplitLevel_piNPlaces.q_eq (star (D.chosenPlace x)) hmem
      rw [q_star, h_ch_q] at hq
      exact h_ne_N hq
    exact ⟨by rw [D.isSplitSquarefree_piNIdele.v_apply, ite_eq_right h_notMem],
      by rw [D.isSplitSquarefree_piNIdele.v_apply, ite_eq_right h_star_notMem]⟩
  have h_val_iff (a : Gf D.E D.shape.κ) (x : Σ i : Fin 2, D.ChosenPlace i) :
      (∀ i j : D.shape.BesselIndex, Valued.v (((M a).1 - 1) i j (D.chosenPlace x)) < 1) ↔
        ∀ p q : D.shape.κ, Valued.v (((a.1.1 - 1) p q) (D.chosenPlace x)) < 1 := by
    rw [forall_besselConj_sub_one_iff D.shape D.N D.piNIdele a
      (fun y ↦ Valued.v (y (D.chosenPlace x)) < 1) (by simp)]
    obtain ⟨hv1, hv2⟩ := h_v_piN x
    have hv1_inv : Valued.v (D.piNIdele⁻¹.1 (D.chosenPlace x)) = 1 := by
      rw [(idele_inv_apply_and_ne_zero (D.chosenPlace x) D.piNIdele).1, map_inv₀, hv1, inv_one]
    have hv2_inv : Valued.v (D.piNIdele⁻¹.1 (star (D.chosenPlace x))) = 1 := by
      rw [(idele_inv_apply_and_ne_zero (star (D.chosenPlace x)) D.piNIdele).1, map_inv₀, hv2,
        inv_one]
    constructor
    · intro h p q
      have hp := h (Sum.inl p) q
      rw [middleInclusionMatrix_mul_sub_one_apply] at hp
      by_cases hpk : p = D.shape.k₀ <;> by_cases hqk : q = D.shape.k₀ <;>
        simpa [hpk, hqk, hv2, hv2_inv, map_mul, star_apply] using hp
    · intro h p q
      rw [middleInclusionMatrix_mul_sub_one_apply]
      cases p with
      | inl i =>
        by_cases hik : i = D.shape.k₀ <;> by_cases hqk : q = D.shape.k₀ <;>
          simpa [hik, hqk, hv2, hv2_inv, map_mul, star_apply] using h i q
      | inr u =>
        cases u
        by_cases hqk : q = D.shape.k₀ <;>
          simpa [hqk, hv1_inv, hv2_inv, map_mul, star_apply] using h D.shape.k₀ q
  ext a
  rw [Subgroup.mem_comap, levelX, Subgroup.mem_inf, mem_levelOf, mem_levelOf]
  constructor
  · rintro ⟨h_std, h_red⟩
    have ha_cong : a.1 ∈ congruenceGL (Ô D.E ∙ D.piNIdele.val) Sum.inr :=
      D.inclXFin_zero_mem_stdLevel_iff.1 h_std
    refine ⟨⟨ha_cong.1, funext fun x ↦ ?_⟩, ha_cong⟩
    have h_red_x : intGL.map (reduceAt (D.chosenPlace x)) ⟨((D.gradingY 0).inclXFin a).1, h_std⟩ = 1 :=
      congrFun h_red x
    have hM_mem : M a ∈ intGL D.shape.BesselIndex (Ô D.E) := by
      rw [show M a = γ.1 * ((D.gradingY 0).inclXFin a).1 * γ.1⁻¹ from (h_conj a).symm]
      exact mul_mem (mul_mem γ.2 h_std) (inv_mem γ.2)
    have hM_red : intGL.map (reduceAt (D.chosenPlace x)) ⟨M a, hM_mem⟩ = 1 := by
      have h_eq : (⟨M a, hM_mem⟩ : intGL D.shape.BesselIndex (Ô D.E)) =
          γ * ⟨((D.gradingY 0).inclXFin a).1, h_std⟩ * γ⁻¹ := Subtype.ext (h_conj a).symm
      simpa [hγ_red x, h_red_x] using congrArg (intGL.map (reduceAt (D.chosenPlace x))) h_eq
    have hM_lt := (intGL.map_eq_one.trans (forall₂_congr fun _ _ ↦ reduceAt_eq_zero)).1 hM_red
    show intGL.map (reduceAt (D.chosenPlace x)) ⟨a.1, ha_cong.1⟩ = 1
    exact (intGL.map_eq_one.trans (forall₂_congr fun _ _ ↦ reduceAt_eq_zero)).2
      ((h_val_iff a x).1 hM_lt)
  · rintro ⟨⟨ha_std, ha_red⟩, ha_cong⟩
    have h_std : (D.gradingY 0).inclXFin a ∈ stdLevel D.E (D.Y 0) :=
      D.inclXFin_zero_mem_stdLevel_iff.2 ha_cong
    refine ⟨h_std, funext fun x ↦ ?_⟩
    have ha_red_x : intGL.map (reduceAt (D.chosenPlace x)) ⟨a.1, ha_std⟩ = 1 := congrFun ha_red x
    have ha_lt := (intGL.map_eq_one.trans (forall₂_congr fun _ _ ↦ reduceAt_eq_zero)).1 ha_red_x
    have hM_mem : M a ∈ intGL D.shape.BesselIndex (Ô D.E) := by
      rw [show M a = γ.1 * ((D.gradingY 0).inclXFin a).1 * γ.1⁻¹ from (h_conj a).symm]
      exact mul_mem (mul_mem γ.2 h_std) (inv_mem γ.2)
    have hM_red : intGL.map (reduceAt (D.chosenPlace x)) ⟨M a, hM_mem⟩ = 1 :=
      (intGL.map_eq_one.trans (forall₂_congr fun _ _ ↦ reduceAt_eq_zero)).2
        ((h_val_iff a x).2 ha_lt)
    have h_eq : (⟨((D.gradingY 0).inclXFin a).1, h_std⟩ : intGL (D.Y 0) (Ô D.E)) =
        γ⁻¹ * ⟨M a, hM_mem⟩ * γ :=
      Subtype.ext (by
        change ((D.gradingY 0).inclXFin a).1 = γ.1⁻¹ * M a * γ.1
        rw [show M a = γ.1 * ((D.gradingY 0).inclXFin a).1 * γ.1⁻¹ from (h_conj a).symm]
        simp [mul_assoc])
    show intGL.map (reduceAt (D.chosenPlace x)) ⟨((D.gradingY 0).inclXFin a).1, h_std⟩ = 1
    simpa [hγ_red x, hM_red] using congrArg (intGL.map (reduceAt (D.chosenPlace x))) h_eq

/-- The filling data of D fit the hermitian space Y₀ = `D.spaceY 0` in the sense of
`New.Filling.Fits`. -/
lemma filling_fits :
    D.filling.Fits (D.spaceY 0) D.paramW D.columnCount (D.gradingY 0)
      (scalarFin D.shape.κ (D.latticeScale 0))⁻¹ := by
  -- The finite frame of `Y₀` is `gradedLatticeBasis` (twisted by `D.defectIdele`) times an
  -- integral `γ` that is `≡ 1` at the chosen places, by the choice of `D.spaceY`.
  obtain ⟨γ, hγ_red, (hγ : (D.spaceY 0).xFin.1 =
      gradedLatticeBasis D.shape.besselIndexEquiv D.ideleA D.piNIdele (D.latticeScale 0)
        D.defectIdele * γ.1.1)⟩ :=
    D.exists_spaceY_xFin_eq 0 D.nat_le_of_hasLogBound
  rw [D.gradedLatticeBasis_zero_eq] at hγ
  exact
    { isDiscreteSeriesBessel := D.isDiscreteSeriesBessel_filling_besselSystem
      index_eq := rfl
      isIdempotentKernel := D.isCuspKernel_typeKernel_paramW.1
      exists_point_eq := ⟨γ, fun i w ↦ hγ_red ⟨i, w⟩, toUnits (D.latticeScale 0),
        Units.ext (by
          have hN : D.filling.N = D.N := rfl
          rw [hN]
          simpa [mul_assoc] using hγ)⟩
      central a := (Seesaw.commute_scalarFin a).inv_left }

/-- The isomorphism that applies the central translation by `D.latticeScale 0` to a source form on
X₀ and takes its values at the class representatives, in the coordinates of the Bessel systems. -/
def sourceFormCoords :
    ↥D.SourceForm ≃ₗ[ℂ] EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) :=
  LinearEquiv.ofBijective (D.centralRep (D.latticeScale 0))
    (D.centralRep.apply_bijective (D.latticeScale 0)) ≪≫ₗ D.filling_fits.sourceFormCoords

end New.Data

/-!
## Bessel systems: number of coordinates, target parameter and degree

`New.Data.targetParameter v i` is numbered from 0, and `f` is the number of infinite places.
-/

section DegreeBounds

open Nat Finset Real

namespace New.Data

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

/-- The chosen Bessel system at the infinite place `v` (agrees definitionally with
`D.filling.besselSystem v` at `kBase = ℚ`). -/
noncomputable abbrev besselSystem (v : D.Φ) : BesselSystem D.shape D.b D.f :=
  (D.exists_besselSystem v).choose

/-- The chosen Bessel system `D.besselSystem v` has discrete series type `(D.paramW v, D.columnCount v)`. -/
lemma isDiscreteSeriesBessel_besselSystem (v : D.Φ) :
    Filling.IsDiscreteSeriesBessel (D.besselSystem v) (D.paramW v) (D.columnCount v) :=
  (D.exists_besselSystem v).choose_spec

/-- Coordinates of the tensor product of the Bessel systems over all infinite places `v`
(agrees definitionally with `D.filling.BesselCoord` at `kBase = ℚ`). -/
abbrev BesselCoord : Type := ∀ v : D.Φ, (D.besselSystem v).Index

/-- Product over all infinite places `v` of the degrees of `D.besselSystem v`
(agrees definitionally with `D.filling.besselDegree` at `kBase = ℚ`). -/
noncomputable abbrev besselDegree : ℝ := ∏ v : D.Φ, (D.besselSystem v).deg

lemma besselDegree_pos : 0 < D.besselDegree :=
  prod_pos fun v _ ↦ (D.besselSystem v).deg_pos

/-- For `i < l` and an infinite place `v`, the difference
`D.targetParameter v i - D.targetParameter v l` of entries of the target parameter lies between `1`
and the lift weight `D.liftWeight (l + 2 - D.k) v`. Here `k = D.k` is the rank of the source, and
`l + 2 - D.k` is truncated subtraction of natural numbers. -/
lemma targetParameter_sub_mem_Icc (v : D.Φ) {i l : ℕ}
    (hil : i < l) :
    (D.targetParameter v i - D.targetParameter v l : ℝ) ∈ Set.Icc 1
      ↑(D.liftWeight (l + 2 - D.k) v) := by
  -- `1 ≤`: the integers `D.targetParameter v i` strictly decrease. `≤ w`: unfold `targetParameter`;
  -- the entries numbered below `k - 1` are small, the others are `D.halfGap - w`.
  have h_anti : D.targetParameter v l < D.targetParameter v i := D.targetParameter_strictAnti v hil
  rw [Set.mem_Icc]
  norm_cast
  grind [targetParameter_eq]

/-- At each infinite place `v`, the Bessel system of `D` has at most `(k + a) ^ k` coordinates, `k`
the rank of `X₀`. Their number is the dimension of the representation of `U(X₀)` at `v`, which is
that of a symmetric power of degree at most `a = D.a` of a space of dimension `k`. -/
lemma card_besselSystem_le_add_pow (v : D.Φ) :
    Fintype.card (D.besselSystem v).Index ≤ (D.k + D.a) ^ D.k := by
  -- The coordinates correspond to a basis of the Schur module of weight `D.columnCount v` (`A`,
  -- `A'` are inverse matrices); this weight has no columns of height `2, …, k - 1`, so the basis is
  -- in bijection `e` with the monomials of degree `D.columnCount v 1` in the variables `D.X 0`.
  obtain ⟨A, A', hAA', hA'A, -⟩ := (D.isDiscreteSeriesBessel_besselSystem
    v).exists_conj_rep_eq_schur
  have h_degree : D.columnCount v 1 ≤ D.a := by by_cases hv : v ∈ D.aPlaces <;>
                                                  simp [columnCount, hv]
  have one_lt_k : 1 < D.k := by
    have := D.hundred_mul_m_le_k
    have := D.m_eq_two_mul_varrho_add_two
    omega
  have h_row (i : ℕ) (_ : 0 < i) (hi_lt : i < Fintype.card (D.X 0)) :
      D.columnCount v i = if i = 1 then D.columnCount v 1 else 0 := by
    rw [D.card_X₀] at hi_lt
    by_cases hi_one : i = 1 <;> simp [columnCount, hi_one, hi_lt.ne, hi_lt.not_gt]
  obtain ⟨(e : WeylIndexFamily (fun _ ↦ D.X 0) (fun _ ↦ D.columnCount v) ≃ Monomials (D.X 0)
    (D.columnCount v 1)), -⟩ :=
    exists_equiv_schur_one_row_eq_symPowMatrix (.refl (D.X 0)) (one_lt_k.trans_eq D.card_X₀.symm)
      h_row
  -- There are `choose (k + a' - 1) a'` monomials of degree `a' ≤ a` in `k` variables.
  calc Fintype.card (D.besselSystem v).Index
    _ = #((univ : Finset (D.X 0)).finsuppAntidiag (D.columnCount v 1)) := by
      rw [A'.square_of_invertible A hA'A hAA', ← card_eq_of_equiv_fintype e.symm]
    _ = (D.k + D.columnCount v 1 - 1).choose (D.columnCount v 1) := by
      rw [card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, D.card_X₀]
    _ ≤ (D.k + D.columnCount v 1).choose D.k := by grw [sub_le, choose_symm_add]
    _ ≤ (D.k + D.a) ^ D.k := by grw [choose_le_pow, h_degree]

/-- At each infinite place `v`, the number of coordinates of the Bessel system of `D`, that is the
dimension of the representation of `U(X₀)` at `v`, is at most `b ^ (2 k)`, `k` the rank of `X₀`. -/
lemma card_besselSystem_le_pow (v : D.Φ) :
    (Fintype.card (D.besselSystem v).Index : ℝ) ≤ D.b ^ (2 * D.k) := by
  calc (Fintype.card (D.besselSystem v).Index : ℝ)
    _ ≤ (D.k + D.a : ℝ) ^ D.k := mod_cast D.card_besselSystem_le_add_pow v
    _ ≤ (D.b ^ 2) ^ D.k := pow_le_pow_left₀ (by positivity) D.le_of_hasLogBound _
    _ = D.b ^ (2 * D.k) := (pow_mul _ _ _).symm

/-- The tensor product of the Bessel systems of `D` over the `f` infinite places has at most
`b ^ (2 k f)` coordinates, `k` the rank of `X₀`. -/
lemma card_besselCoord_le_pow :
    (Fintype.card D.BesselCoord : ℝ) ≤ D.b ^ (2 * D.k * D.f) := by
  rw [Fintype.card_pi, Nat.cast_prod]
  calc
    _ ≤ ∏ _v : D.Φ, D.b ^ (2 * D.k) := by
      gcongr with v
      exact D.card_besselSystem_le_pow v
    _ = D.b ^ (2 * D.k * D.f) := by rw [prod_const, Finset.card_univ, ← pow_mul]

/-- For admissible data `D`, let `d` be the number of coordinates of the tensor product of the
Bessel systems, `k` the rank of `X₀`, `f` the number of infinite places and `b = D.b` the weight at
the `b`-places. Then `d ((k - 1)!)^f ≤ (b^{5/4})^{k f}`, where `b^{5/4}` is written `(√√b)^5`. -/
lemma card_besselCoord_mul_factorial_le :
    (Fintype.card D.BesselCoord * (D.k - 1)! ^ D.f : ℝ) ≤ ((√√D.b ^ 5) ^ D.k) ^ D.f := by
  -- Multiply `card_besselSystem_le_add_pow` over the `f` places, with `(k - 1)! ≤ k ^ k` and
  -- `(k + a) * k ≤ √√b ^ 5`.
  have h_coords : Fintype.card D.BesselCoord ≤ ((D.k + D.a) ^ D.k) ^ D.f := by
    simpa [Fintype.card_pi] using prod_le_pow_card univ _ _ fun v _ ↦
      D.card_besselSystem_le_add_pow v
  have h_factorial : (D.k - 1)! ≤ D.k ^ D.k := by grw [sub_le, factorial_le_pow]
  have h_size : (D.k + D.a : ℝ) * D.k ≤ √√D.b ^ 5 := D.le_of_hasLogBound
  calc
    _ ≤ ((D.k + D.a : ℝ) ^ D.k) ^ D.f * ((D.k : ℝ) ^ D.k) ^ D.f := by
      exact_mod_cast Nat.mul_le_mul h_coords (Nat.pow_le_pow_left h_factorial D.f)
    _ = (((D.k + D.a : ℝ) * D.k) ^ D.k) ^ D.f := by simp [mul_pow]
    _ ≤ ((√√D.b ^ 5) ^ D.k) ^ D.f := by gcongr

/-- The degree `D.besselDegree` of the Bessel systems of `D` is the exponential of the sum,
over the infinite places `v` and over `k - 1 ≤ l < r`, of `∑_{i<l} log (ς_i - ς_l) - log l!`. Here
`ς = D.targetParameter v` is the sequence of `r = D.r` entries from which the Harish-Chandra
parameters at `v` are read off, and `k = D.k`. -/
lemma filling_besselDegree_eq_exp_sum :
    D.besselDegree = exp (∑ v : D.Φ, ∑ l ∈ Ico (D.k - 1) D.r,
      (∑ i ∈ range l, log (D.targetParameter v i - D.targetParameter v l) - Real.log l !)) := by
  push_cast [besselDegree, (D.isDiscreteSeriesBessel_besselSystem _).deg_eq, ↓card_rowIndex,
    exp_sum,
    exp_sub, weylDimensionPoly, ↓paramW_lt_iff, paramW]
  congr! with v
  -- Index the pairs by their numbers under `basisNumber`.
  suffices h_ranges : ∏ l ∈ range D.r, (∏ i ∈ range (min D.r l),
        (2 * (D.targetParameter v i : ℝ) - 2 * D.targetParameter v l) / 2) / l ! =
      ∏ l ∈ Ico (D.k - 1) D.r,
        (∏ i ∈ range l, exp (log (D.targetParameter v i - D.targetParameter v l : ℝ))) /
          exp (log (l ! : ℝ)) by
    simpa [prod_comm, prod_filter, reindex_equiv D.basisNumber.symm, prod_fin_eq_prod_range,
      ← mem_range, ← prod_div_distrib] using h_ranges
  apply prod_congr_of_eq_on_inter
  · -- `l < k - 1`: the differences are `l - i`, with product `l!`.
    intro l hl hl'
    field_simp
    norm_cast
    have h_diff (i : ℕ) (hi : i ∈ range l) :
        D.targetParameter v i - D.targetParameter v l = (l - 1 - i : ℕ) + 1 := by
          grind [targetParameter_eq]
    simp [min_eq_right (mem_range.1 hl).le, prod_congr rfl h_diff,
      prod_range_reflect (fun i : ℕ ↦ (i : ℤ) + 1), ← prod_range_add_one_eq_factorial]
  · exact fun l hl hl' ↦ absurd (mem_range.2 (mem_Ico.1 hl).2) hl' -- the left range is larger
  · -- `k - 1 ≤ l < r`: the numbers under `log` are positive by `targetParameter_sub_mem_Icc`.
    intro l hl _
    rw [min_eq_right (mem_range.1 hl).le, exp_log (mod_cast l.factorial_pos)]
    refine congrArg (· / (l ! : ℝ)) (prod_congr rfl fun i hi ↦ ?_)
    rw [exp_log (one_pos.trans_le (D.targetParameter_sub_mem_Icc v (mem_range.1 hi)).1)]
    ring

/-- The logarithm of the degree of the Bessel systems of `D`, plus `f` times the sum of `log l!`
over `k − 1 ≤ l < r`, lies between `∑_v m (k − 1) log W_v` and `∑_v m r (log W_v + 1/x)`. Here `v`
runs over the `f` infinite places, `k` is the rank of `X₀`, `r` is the number of entries of the
target parameter, `m = r - k + 1`, `x` is the parameter `D.x` of the data and `W_v` is
`D.weight v`. -/
lemma log_filling_besselDegree_mem_Icc :
    Real.log D.besselDegree + D.f * ∑ l ∈ Ico (D.k - 1) D.r, Real.log l ! ∈ Set.Icc
      (∑ v : D.Φ, D.m * ((D.k - 1) * Real.log (D.weight v)))
      (∑ v : D.Φ, D.m * (D.r * (Real.log (D.weight v) + D.x⁻¹))) := by
  -- After inserting the formula for the degree the factorials cancel; it remains to bound, for each
  -- `l`, the sum of `log (ς_i - ς_l)` over `i < l`.
  have deg_eq : D.besselDegree = exp (∑ v, ∑ l ∈ Ico (D.k - 1) D.r,
      (∑ i ∈ range l, log (D.targetParameter v i - D.targetParameter v l) - Real.log l !)) :=
    D.filling_besselDegree_eq_exp_sum
  have h_low (v : D.Φ) (l : ℕ) (hl : l ∈ Ico (D.k - 1) D.r) : (D.k - 1) * Real.log (D.weight v) ≤
      ∑ i ∈ range l, log (D.targetParameter v i - D.targetParameter v l) := by
    -- Keep only the terms `i < k - 1`; each of these differences is at least `weight v`.
    have h_diff (i : ℕ) (hi : i ∈ range (D.k - 1)) :
        (D.weight v : ℝ) ≤ D.targetParameter v i - D.targetParameter v l :=
      (D.weight_le_liftWeight_sub 0 v).trans (by norm_cast; grind [targetParameter_eq])
    calc
      _ ≤ ∑ i ∈ range (D.k - 1), log (D.targetParameter v i - D.targetParameter v l) := by
        simpa using sum_le_sum fun i hi ↦ log_le_log (HasLogBound.pos D) (h_diff i hi)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (mem_Ico.1 hl).1) fun i hi _ ↦
        log_nonneg (D.targetParameter_sub_mem_Icc v (mem_range.1 hi)).1
  have h_up (v : D.Φ) (l : ℕ) (hl : l ∈ Ico (D.k - 1) D.r) :
      ∑ i ∈ range l, log (D.targetParameter v i - D.targetParameter v l) ≤
        D.r * (Real.log (D.weight v) + D.x⁻¹) := by
    -- Each of the `l < r` differences is at most `liftWeight (l + 2 - k) v` by
    -- `targetParameter_sub_mem_Icc`.
    calc
      _ ≤ ∑ i ∈ range l, Real.log (D.liftWeight (l + 2 - D.k) v) := sum_le_sum fun i hi ↦ by
        obtain ⟨h_one_le, h_le_w⟩ := D.targetParameter_sub_mem_Icc v (mem_range.1 hi)
        exact log_le_log (one_pos.trans_le h_one_le) h_le_w
      _ = l * Real.log (D.liftWeight (l + 2 - D.k) v) := by simp
      _ ≤ D.r * (Real.log (D.weight v) + D.x⁻¹) := by
        grw [(mem_Ico.1 hl).2, D.log_liftWeight_le (by grind)]
  -- Sum both bounds over `v` and over the `m` values of `l`.
  have h_card : D.r - (D.k - 1) = D.m := by grind
  constructor
  · simpa [deg_eq, h_card] using sum_le_sum (s := univ) fun (v : D.Φ) _ ↦ sum_le_sum (h_low v)
  · simpa [deg_eq, h_card] using sum_le_sum (s := univ) fun (v : D.Φ) _ ↦ sum_le_sum (h_up v)

end New.Data

end DegreeBounds

/-!
## Number of classes, mean values and the standing hypotheses

The ratio of the main second moment to the second moment of the Bessel group is computed exactly
(`New.Data.mainSecondMoment_div_identitySecondMoment_eq`). The sizes of the degree, of the ratio of
the masses and of `N` then give the range of this ratio
(`New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc`).
-/

namespace New.Data

open Finset Real Filling Subgroup MulAction Fintype Shape NeZero NumberField

section MomentBoundsGeneral

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

/-- The prime level `N` is at most `b ^ (60 n)`, where `n` is `D.shape.n`. -/
lemma N_le_pow : (D.N : ℝ) ≤ D.b ^ (60 * D.shape.n) := by
  have h_log : log D.N ≤ 30 * (2 * D.ϱ + 2) * D.logB := by
    simpa [D.m_eq_two_mul_varrho_add_two] using D.log_N_mem_Icc.2
  rw [← log_le_log_iff (Nat.cast_pos.2 D.N_prime.pos) (by positivity), log_pow, log_exp]
  push_cast
  linarith

/-- Replacing `N ^ k` by `N ^ k - 1` loses at most the factor `b`, as both `b` and `N ^ k` are at
least `2`. -/
lemma pow_div_le_pow_sub_one : (D.N : ℝ) ^ D.k / D.b ≤ D.N ^ D.k - 1 := by
  have two_le_b : 2 ≤ D.b := D.le_of_hasLogBound
  have two_le_pow : (2 : ℝ) ≤ D.N ^ D.k :=
    mod_cast D.N_prime.two_le.trans (Nat.le_self_pow D.k_pos.ne' _)
  calc (D.N : ℝ) ^ D.k / D.b ≤ D.N ^ D.k / 2 := by gcongr
    _ ≤ D.N ^ D.k - 1 := by linarith

/-- Since the prime level `N` is at least `2`, the number `N ^ k - 1` is positive. -/
lemma pow_sub_one_pos : (0 : ℝ) < D.N ^ D.k - 1 :=
  sub_pos.mpr (one_lt_pow₀ (mod_cast D.N_prime.one_lt) D.k_pos.ne')

private lemma mem_invTranspose_stabilizer_single_iff {κ K : Type*} [Fintype κ] [DecidableEq κ]
    [Field K] (k₀ : κ) (M : GL κ K) :
    M ∈ (stabilizer (GL κ K) (Pi.single k₀ 1 : κ → K)).comap invTransposeGL.toMonoidHom ↔
      ∀ j : κ, M.1 k₀ j = if j = k₀ then 1 else 0 := by
  have h_inv : (invTransposeGL M)⁻¹ = transposeGL M := Units.ext (by simp [invTransposeGL, transposeGL])
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, MulEquiv.coe_toMonoidHom,
    show (invTransposeGL M • (Pi.single k₀ 1 : κ → K) = Pi.single k₀ 1) ↔
      (invTransposeGL M)⁻¹ • (Pi.single k₀ 1 : κ → K) = Pi.single k₀ 1 by
      rw [inv_smul_eq_iff, eq_comm],
    h_inv, Units.smul_def, Matrix.smul_eq_mulVec,
    show (transposeGL M).1 = M.1.transpose from rfl, funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, eq_comm]

private lemma piN_row_mem_iff (x : Gf D.E D.shape.κ) (hx : x.1 ∈ intGL D.shape.κ (Ô D.E)) :
    (∀ (_ : Unit) (j : D.shape.κ), (x.1.1 - 1) D.shape.k₀ j ∈ Ô D.E ∙ D.piNIdele.val) ↔
      ∀ w : D.piNPlaces, stdLevel.reduceFamily Subtype.val ⟨x, hx⟩ w ∈
        (stabilizer (GL (D.X 0) (ResField w.1))
          (Pi.single D.shape.k₀ 1 : D.X 0 → ResField w.1)).comap invTransposeGL.toMonoidHom := by
  let r (j : D.shape.κ) : Ô D.E :=
    ⟨x.1.1 D.shape.k₀ j, hx.isIntMatrix D.shape.k₀ j⟩ - if j = D.shape.k₀ then 1 else 0
  have h_r_val (j : D.shape.κ) : (r j : 𝔸f D.E) = (x.1.1 - 1) D.shape.k₀ j := by
    by_cases hj : j = D.shape.k₀
    · subst hj
      simp only [r, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply_eq]
      rfl
    · simp only [r, hj, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hj)]
      rfl
  have h_mem (j : D.shape.κ) : (x.1.1 - 1) D.shape.k₀ j ∈ Ô D.E ∙ D.piNIdele.val ↔
      algebraMap (RingOfIntegers D.E) (Ô D.E) D.piN ∣ r j := by
    rw [← h_r_val j, Submodule.mem_span_singleton, dvd_def]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, Subtype.ext ?_⟩
      change (r j : 𝔸f D.E) = (algebraMap (RingOfIntegers D.E) (Ô D.E) D.piN : 𝔸f D.E) * a.1
      rw [mul_comm]
      exact ha.symm
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      have h1 : (r j : 𝔸f D.E) = (algebraMap (RingOfIntegers D.E) (Ô D.E) D.piN : 𝔸f D.E) * a.1 :=
        congrArg Subtype.val ha
      rw [mul_comm] at h1
      exact h1.symm
  have h_fix (w : D.piNPlaces) :
      stdLevel.reduceFamily Subtype.val ⟨x, hx⟩ w ∈
        (stabilizer (GL (D.X 0) (ResField w.1))
          (Pi.single D.shape.k₀ 1 : D.X 0 → ResField w.1)).comap invTransposeGL.toMonoidHom ↔
      ∀ j : D.shape.κ, reduceAt w.1 (r j) = 0 := by
    rw [mem_invTranspose_stabilizer_single_iff]
    refine forall_congr' fun j ↦ ?_
    change reduceAt w.1 ⟨x.1.1 D.shape.k₀ j, hx.isIntMatrix D.shape.k₀ j⟩ =
      (if j = D.shape.k₀ then 1 else 0) ↔ _
    by_cases hj : j = D.shape.k₀
    · simp only [hj, ↓reduceIte, r, map_sub, map_one, sub_eq_zero]
    · simp only [hj, ↓reduceIte, r, sub_zero]
  simp only [h_mem, dvd_iff_reduceAt_eq_zero D.intValuation_piN, h_fix,
    forall_const, ← mem_piNPlaces]
  exact ⟨fun h w j ↦ h j w.1 w.2, fun h j w hw ↦ h ⟨w, hw⟩ j⟩

private lemma prod_index_piN_stabilizer :
    (∏ w : D.piNPlaces,
      (((stabilizer (GL (D.X 0) (ResField w.1))
        (Pi.single D.shape.k₀ 1 : D.X 0 → ResField w.1)).comap
        invTransposeGL.toMonoidHom).index : ℝ)) = (D.N ^ D.k - 1 : ℝ) ^ D.f := by
  have h_one (w : D.piNPlaces) :
      (((stabilizer (GL (D.X 0) (ResField w.1))
        (Pi.single D.shape.k₀ 1 : D.X 0 → ResField w.1)).comap
        invTransposeGL.toMonoidHom).index : ℝ) = (D.N ^ D.k - 1 : ℝ) := by
    have hne : (Pi.single D.shape.k₀ 1 : D.X 0 → ResField w.1) ≠ 0 := by
      intro h0
      have := congrFun h0 D.shape.k₀
      simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at this
    rw [Subgroup.index_comap_of_surjective _ invTransposeGL.surjective,
      index_stabilizer_GL_vector hne, card_ResField, D.isSplitLevel_piNPlaces.q_eq w.1 w.2,
      D.card_X₀]
    have hpos : 1 ≤ D.N ^ D.k := Nat.one_le_pow _ _ D.N_prime.pos
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one]
  simp only [h_one, Finset.prod_const, Finset.card_univ, Fintype.card_coe, D.card_piNPlaces]

/-- The index of the stage-0 source level `D.levelX 0` in `stdLevel D.E D.shape.κ` is
`|∏ GL_k(𝔽_w)| · (N ^ k - 1) ^ f`, over the chosen places `w` above `p₀, p₁`. -/
lemma relIndex_levelX_zero :
    ((D.levelX 0).relIndex (stdLevel D.E D.shape.κ) : ℝ) =
      Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL (D.X 0) (ResField (D.chosenPlace x))) *
        (D.N ^ D.k - 1) ^ D.f := by
  let H (w : D.piNPlaces) : Subgroup (GL (D.X 0) (ResField w.1)) :=
    (stabilizer _ (Pi.single D.shape.k₀ 1 : D.X 0 → ResField w.1)).comap invTransposeGL.toMonoidHom
  let wAll : ((i : Fin 2) × D.ChosenPlace i) ⊕ D.piNPlaces → FinPlace D.E :=
    Sum.elim D.chosenPlace Subtype.val
  let HAll : ∀ x : ((i : Fin 2) × D.ChosenPlace i) ⊕ D.piNPlaces,
      Subgroup (GL (D.X 0) (ResField (wAll x))) := fun x ↦ match x with
    | Sum.inl _ => ⊥
    | Sum.inr w => H w
  have h_ne_N (i : Fin 2) : D.levelPrime i ≠ D.N := D.nat_lt_of_hasLogBound.ne
  have h_ch_q (x : (i : Fin 2) × D.ChosenPlace i) : (D.chosenPlace x).q = D.levelPrime x.1 :=
    D.q_eq_levelPrime x.2.2.2
  have h_apart : IsConjApart wAll := by
    refine ⟨?_, ?_⟩
    · rintro (x | x) (y | y) hxy
      · exact congrArg Sum.inl (D.isConjApart_chosenPlace.1 hxy)
      · exfalso
        have hq := congrArg FinPlace.q hxy
        simp only [wAll, Sum.elim_inl, Sum.elim_inr] at hq
        rw [h_ch_q x, D.isSplitLevel_piNPlaces.q_eq y.1 y.2] at hq
        exact h_ne_N x.1 hq
      · exfalso
        have hq := congrArg FinPlace.q hxy
        simp only [wAll, Sum.elim_inl, Sum.elim_inr] at hq
        rw [D.isSplitLevel_piNPlaces.q_eq x.1 x.2, h_ch_q y] at hq
        exact h_ne_N y.1 hq.symm
      · exact congrArg Sum.inr (Subtype.ext hxy)
    · rintro (x | x) (y | y) hxy
      · exact D.isConjApart_chosenPlace.2 x y hxy
      · have hq := congrArg FinPlace.q hxy
        simp only [wAll, Sum.elim_inl, Sum.elim_inr, q_star] at hq
        rw [h_ch_q x, D.isSplitLevel_piNPlaces.q_eq y.1 y.2] at hq
        exact h_ne_N x.1 hq
      · have hq := congrArg FinPlace.q hxy
        simp only [wAll, Sum.elim_inl, Sum.elim_inr, q_star] at hq
        rw [D.isSplitLevel_piNPlaces.q_eq x.1 x.2, h_ch_q y] at hq
        exact h_ne_N y.1 hq.symm
      · exact D.isSplitLevel_piNPlaces.star_notMem x.1 x.2 (hxy ▸ y.2)
  have h_level : D.levelX 0 = levelOf wAll (Subgroup.pi Set.univ HAll) := by
    ext x
    rw [levelX, Subgroup.mem_inf, mem_levelOf, mem_levelOf]
    change (∃ hx : x ∈ stdLevel D.E D.shape.κ,
        stdLevel.reduceFamily D.chosenPlace ⟨x, hx⟩ ∈ (⊥ : Subgroup _)) ∧
      (x.1 ∈ intGL D.shape.κ (Ô D.E) ∧ ∀ (_ : Unit) (j : D.shape.κ),
        (x.1.1 - 1) D.shape.k₀ j ∈ Ô D.E ∙ D.piNIdele.val) ↔ _
    constructor
    · rintro ⟨⟨hx, h_ch⟩, ⟨_, h_cong⟩⟩
      refine ⟨hx, fun a _ ↦ ?_⟩
      cases a with
      | inl i => exact congrFun h_ch i
      | inr w => exact (D.piN_row_mem_iff x hx).1 h_cong w
    · rintro ⟨hx, h_all⟩
      refine ⟨⟨hx, funext fun i ↦ h_all (Sum.inl i) trivial⟩,
        hx, (D.piN_row_mem_iff x hx).2 fun w ↦ h_all (Sum.inr w) trivial⟩
  rw [h_level, relIndex_levelOf (h := h_apart), Seesaw.index_pi_univ, Fintype.prod_sum_type]
  have h_ch_prod :
      (∏ x : (i : Fin 2) × D.ChosenPlace i, ((HAll (Sum.inl x)).index : ℝ)) =
        Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL (D.X 0) (ResField (D.chosenPlace x))) := by
    rw [Nat.card_pi, Nat.cast_prod]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    change ((⊥ : Subgroup (GL (D.X 0) (ResField (D.chosenPlace x)))).index : ℝ) = _
    rw [Subgroup.index_bot]
  push_cast
  rw [h_ch_prod]
  exact congrArg _ D.prod_index_piN_stabilizer

/-- The number of double-coset classes of `D.levelX 0` on `U(X₀)` is
`|∏ GL_k(𝔽_w)| · (N ^ k - 1) ^ f · mass_k`. -/
lemma card_classes_levelX_zero_eq :
    (Nat.card (DoubleCosets (stdSpace D.E D.shape.κ).Γf (D.levelX 0)) : ℝ) =
      Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL (D.X 0) (ResField (D.chosenPlace x))) *
        (D.N ^ D.k - 1) ^ D.f * mass D.E D.k := by
  rw [card_classes_eq_classSum D.classAut_levelX_zero_eq_bot,
    classSum_one_of_le IsLevel.le, classSum_stdRatPoints_eq_mass, card_X₀, D.relIndex_levelX_zero]

/-- The closed-form ratio `D_main / D_id = d (N ^ k - 1) ^ f mass_k / (deg mass_r M ^ (f ϱ (2 k + 2 ϱ + 1)))`
agreeing with `D.filling.mainSecondMoment / D.filling.identitySecondMoment` for every totally real
base field `kBase`. -/
noncomputable abbrev momentRatio : ℝ :=
  Fintype.card D.BesselCoord * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k /
    (D.besselDegree * mass D.E D.r * (D.M : ℝ) ^ (D.f * (D.ϱ * (2 * D.k + 2 * D.ϱ + 1))))

/-- Up to a factor `b ^ (± k f / 4)`, `D.momentRatio` equals `(M b ^ (-15 / 2)) ^ (k f) d ((k - 1)!) ^ f`. -/
lemma abs_log_momentRatio_sub_le :
    |log D.momentRatio -
        (D.f * D.k * (log D.M - 15 / 2 * D.logB) +
          log (Fintype.card D.BesselCoord * (D.k - 1).factorial ^ D.f))| ≤
      D.f * D.k * D.logB / 4 := by
  have k_le_r : D.k ≤ D.r := D.k_le_r
  have k_pos : 0 < D.k := D.k_pos
  have two_le_N : 2 ≤ D.N := D.N_prime.two_le
  have pred_pos : (0 : ℝ) < D.N ^ D.k - 1 := D.pow_sub_one_pos
  have M_pos : 0 < D.M := pos D.M
  have deg_pos : 0 < D.besselDegree := D.besselDegree_pos
  have rd_pos : 0 < rootDiscr D.E := rootDiscr_pos D.E
  have dim_pos : 0 < Fintype.card D.BesselCoord := card_pos
  have mass_k_pos : 0 < mass D.E D.k := mass_pos D.E D.k
  have mass_r_pos : 0 < mass D.E D.r := mass_pos D.E D.r
  have log_N : (D.f * D.k) • log D.N ∈
      Set.Icc ((D.f * D.k) • D.logLevelTarget) ((D.f * D.k) • (D.logLevelTarget + √D.logB)) :=
    (nsmul_right_mono _).mapsTo_Icc D.log_N_mem_Icc_logLevelTarget
  have log_pred_le : D.f • log (D.N ^ D.k - 1) ≤ D.f • log (D.N ^ D.k) :=
    nsmul_le_nsmul_right (log_le_log pred_pos (sub_one_lt _).le) _
  have log_ratio : D.f • log (D.N ^ D.k / (D.N ^ D.k - 1)) ≤ D.f • (2 / D.N : ℝ) :=
    nsmul_le_nsmul_right D.log_pow_div_pow_sub_one_le _
  have mul_mean_log_weight_eq :
      D.k * D.m * (D.f * ((∑ v : D.Φ, log (D.weight v)) / D.f)) =
      D.k * D.m * ∑ v : D.Φ, log (D.weight v) := by rw [mul_div_cancel₀ _ (ne _)]
  have log_deg : log D.besselDegree + D.f * ∑ l ∈ Ico (D.k - 1) D.r, log l.factorial ∈
      Set.Icc (∑ v : D.Φ, D.m * ((D.k - 1) * log (D.weight v)))
        (∑ v : D.Φ, D.m * (D.r * (log (D.weight v) + D.x⁻¹))) :=
    D.log_filling_besselDegree_mem_Icc
  have mass_ratio : |∑ i ∈ Ico D.k D.r, (log (mass D.E (i + 1)) - log (mass D.E i) -
      D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)))| ≤
        log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := D.abs_sum_log_mass_ratio_sub_le
  have first_factorial : D.f * ∑ i ∈ Ico (D.k - 1) D.k, log i.factorial =
      D.f * ∑ i ∈ {D.k - 1}, log i.factorial := by rw [D.k.Ico_pred_singleton k_pos]
  have rest_small :
      |D.f * (D.m - 1) * (D.ϱ * log (D.M * D.rootDisc / 2 / π) + log (√D.rootDisc / 2 / π)) -
      D.m * ∑ v : D.Φ, log (D.weight v)| ≤ D.f * D.k * D.logB / 4 - (log (1 + D.b⁻¹ ^ 9) +
        D.m * (D.m * ∑ v : D.Φ, log (D.weight v) + D.f * D.r * D.x⁻¹) + D.f * D.k * √D.logB) :=
    le_sub_iff_add_le.mpr (D.le_of_hasLogBound (h_exp := by
      clear * - D
      have := D.scale_inequalities
      have := New.Data.le_constantBound (P := P)
      simp only [sub_eq_add_neg, add_max, max_add, max_lt_iff, ite_true, ite_false,
        Bool.false_eq_true, Nat.cast_ofNat, add_zero, zero_add]
      repeat' constructor
      all_goals
        first
        | linarith
        | (simp only [max_def]; split_ifs <;> linarith)))
  rw [momentRatio]
  simp only [eq_tsub_of_add_eq D.r_add_one] at *
  simp (disch := intros; first | positivity | omega) only [log_div, log_mul, log_pow, log_sqrt,
    sum_add_distrib, sum_const, Finset.card_range, nsmul_eq_mul, sum_range_id, ← Nat.choose_two_right,
    card_univ, logLevelTarget, abs_le, ↓sum_Ico_eq_sub, Set.mem_Icc, sum_sub_distrib, ← mul_sum,
    sum_singleton, ← sum_mul, ← Nat.cast_sum _ (·), ↓sum_range_sub (log <| mass D.E ·)] at *
  push_cast (disch := apply D.nat_le_of_hasLogBound) [Nat.cast_choose_two, ← add_assoc,
    m_eq_two_mul_varrho_add_two] at *
  constructor <;> linarith

/-- Generic terminal moment-window conversion (`terminal-moment-window.md` §1 eq. (4), Endpoint Test
T3): any positive moment ratio `R_mom` whose logarithm lies in
`[f * k * (11 * log b), f * k * (log M - 6 * log b)]` satisfies
`R_mom ∈ [b ^ (11 * (k * f)), (M / b ^ 6) ^ (k * f)]` (zero `Data P` dependence). -/
lemma _root_.New.Filling.momentRatio_mem_Icc_of_log_window {R_mom M b : ℝ} {k f : ℕ}
    (hR : 0 < R_mom) (hM : 0 < M) (hb : 0 < b)
    (h_lo : (f : ℝ) * k * (11 * log b) ≤ log R_mom)
    (h_hi : log R_mom ≤ (f : ℝ) * k * (log M - 6 * log b)) :
    R_mom ∈ Set.Icc (b ^ (11 * (k * f))) ((M / b ^ 6) ^ (k * f)) := by
  constructor
  · rw [← log_le_log_iff (by positivity) hR, log_pow]
    push_cast
    linarith
  · rw [← log_le_log_iff hR (by positivity), log_pow, log_div hM.ne' (by positivity), log_pow]
    push_cast
    linarith

/-- For admissible data `D` over any totally real field `kBase`, `D.momentRatio` lies in
`[b ^ (11 k f), (M / b ^ 6) ^ (k f)]`. -/
theorem momentRatio_mem_Icc :
    D.momentRatio ∈ Set.Icc (D.b ^ (11 * (D.k * D.f))) ((D.M / D.b ^ 6) ^ (D.k * D.f)) := by
  have M_pos : (0 : ℝ) < D.M := Nat.cast_pos.2 (pos D.M)
  have ratio_pos : 0 < D.momentRatio := by
    rw [momentRatio]
    positivity [D.besselDegree_pos, mass_pos D.E D.k, mass_pos D.E D.r, D.pow_sub_one_pos]
  have log_factor_nonneg :
      0 ≤ log (Fintype.card D.BesselCoord * (D.k - 1).factorial ^ D.f) :=
    mod_cast log_natCast_nonneg (Fintype.card D.BesselCoord * (D.k - 1).factorial ^ D.f)
  have log_factor_le : log (Fintype.card D.BesselCoord * (D.k - 1).factorial ^ D.f) ≤
      D.f * D.k * (5 / 4 * D.logB) := by
    refine (log_le_log (by positivity) D.card_besselCoord_mul_factorial_le).trans_eq ?_
    rw [log_pow, log_pow, log_pow, log_sqrt (sqrt_nonneg _), log_sqrt (exp_nonneg _), log_exp]
    linarith
  have level_ge : (D.f * D.k : ℝ) * (19 * D.logB) ≤ D.f * D.k * log D.M := by
    gcongr
    simpa using log_le_log (by positivity) (D.le_of_hasLogBound : D.b ^ 19 ≤ D.M)
  have one_le_logB : 1 ≤ D.logB := D.le_of_hasLogBound
  have f_k_logB_nonneg : (0 : ℝ) ≤ D.f * D.k * D.logB := by positivity
  obtain ⟨h_lower, h_upper⟩ := abs_le.1 D.abs_log_momentRatio_sub_le
  have h_logB : log D.b = D.logB := log_exp D.logB
  exact Filling.momentRatio_mem_Icc_of_log_window ratio_pos M_pos (by positivity)
    (by rw [h_logB]; linarith) (by rw [h_logB]; linarith)

/-- With `fr_v` the frame mass, and `d_v`, `deg_v` the dimension and the degree of the Bessel system
at `v`, the product of the `fr_v d_v ^ 2 / deg_v` is `(∏ fr_v) d ^ 2 / deg`, where `d` and `deg` are
the dimension and the degree of the tensor product of the Bessel systems (for every totally real
`kBase`). -/
lemma prod_frameMass_mul_div_eq :
    ∏ v : D.Φ, D.frameMass v * Fintype.card (D.besselSystem v).Index ^ 2 /
        (D.besselSystem v).deg =
      (∏ v : D.Φ, D.frameMass v) * Fintype.card D.BesselCoord ^ 2 / D.besselDegree := by
  rw [prod_div_distrib, prod_mul_distrib, prod_pow, Fintype.card_pi, Nat.cast_prod, besselDegree]

/-- At an infinite place `v`, let `fr_v` be the frame mass, `sph_k` the mass of the unit sphere in
the rank `k` of `X₀`, `d_v` and `deg_v` the number of coordinates and the degree of the Bessel
system, and `c_v = fr_v N ^ k d_v ^ 2 / (sph_k deg_v)`, with `N` the prime level. The product of
the `sph_k c_v` over the `f` infinite places is `N ^ (k f) (∏ fr_v) d ^ 2 / deg`, where
`d = ∏ d_v` and `deg = ∏ deg_v`: the masses `sph_k` cancel (for every totally real `kBase`). -/
lemma prod_unitSphereMass_mul_div_eq :
    ∏ v : D.Φ, D.unitSphereMass D.k v * (D.frameMass v * D.N ^ D.k *
        Fintype.card (D.besselSystem v).Index ^ 2 /
          (D.unitSphereMass D.k v * (D.besselSystem v).deg)) =
      (D.N ^ D.k) ^ D.f * ((∏ v : D.Φ, D.frameMass v) * Fintype.card D.BesselCoord ^ 2 /
        D.besselDegree) := by
  have h_const : ((D.N : ℝ) ^ D.k) ^ D.f = ∏ _v : D.Φ, (D.N : ℝ) ^ D.k := by simp
  rw [← D.prod_frameMass_mul_div_eq, h_const, ← prod_mul_distrib]
  congr! 1 with v
  field_simp [(D.unitSphereMass_pos D.k v).ne']

end MomentBoundsGeneral

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

/-- The finite points of `U(X₀)` that `New.Filling.inclHFin` sends into the integral group
`New.Filling.latticeStabilizer` have index `(N^k - 1)^f` in the group `New.stdLevel` of integral
points, `N` being the prime level, `k` the rank of `X₀` and `f` the number of infinite places. -/
lemma relIndex_latticeStabilizer :
    (D.filling.latticeStabilizer.comap D.filling.inclHFin).relIndex (stdLevel D.E D.shape.κ) =
      (D.N ^ D.k - 1 : ℝ) ^ D.f := by
  let H (w : D.piNPlaces) : Subgroup (GL (D.X 0) (ResField w.1)) :=
    (stabilizer _ (Pi.single D.shape.k₀ 1 : D.X 0 → ResField w.1)).comap invTransposeGL.toMonoidHom
  have h_level :
      D.filling.latticeStabilizer.comap D.filling.inclHFin = levelOf Subtype.val (Subgroup.pi Set.univ H) := by
    ext x
    rw [Subgroup.mem_comap, mem_levelOf, D.filling.inclHFin_mem_latticeStabilizer_iff]
    change (x.1 ∈ intGL D.shape.κ (Ô D.E) ∧ ∀ (_ : Unit) (j : D.shape.κ),
      (x.1.1 - 1) D.shape.k₀ j ∈ Ô D.E ∙ D.piNIdele.val) ↔ _
    refine exists_prop.symm.trans (exists_congr fun hx : x.1 ∈ intGL D.shape.κ (Ô D.E) ↦ ?_)
    rw [D.piN_row_mem_iff x hx]
    exact ⟨fun h w _ ↦ h w, fun h w ↦ h w trivial⟩
  rw [h_level, relIndex_levelOf (h := ⟨Subtype.val_injective, fun x y hxy ↦
      D.isSplitLevel_piNPlaces.star_notMem x.1 x.2 (hxy ▸ y.2)⟩),
    Seesaw.index_pi_univ, Nat.cast_prod]
  exact D.prod_index_piN_stabilizer

/-- The number of classes of level `New.Data.levelX 0` on `U(X₀)` is `|H̄| (N^k - 1)^f` times
the mass `New.mass` in rank `k`, where `H̄` is the image (`New.Filling.reducedImage`) under
reduction of the integral points of `H = besselH`, the copy of `U(X₀)` in the unitary group, `N` is
the prime level and `f` is the number of infinite places. -/
lemma card_classes_eq_card_mul_pow_mul_mass :
    (Fintype.card D.filling.Classes : ℝ) =
      Nat.card (D.filling.reducedImage besselH) * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k := by
  -- The classes have trivial automorphism groups, so their number is the index of `D.levelX 0`
  -- in `stdLevel` times the mass; the index splits along
  -- `D.levelX 0 ≤ (preimage of latticeStabilizer) ≤ stdLevel`.
  have h_card : (card D.filling.Classes : ℝ) =
      (D.levelX 0).relIndex (stdLevel D.E D.shape.κ) * mass D.E D.k := by
    erw [card_eq_nat_card, card_classes_eq_classSum D.classAut_levelX_zero_eq_bot,
      classSum_one_of_le IsLevel.le, classSum_stdRatPoints_eq_mass, card_X₀]
  -- `D.levelX 0` is the preimage of the principal congruence subgroup.
  have relIndex_levelX_eq_card_image :
      (D.levelX 0).relIndex (D.filling.latticeStabilizer.comap D.filling.inclHFin) =
        Nat.card (D.filling.reducedImage besselH) := by
    rw [levelX_zero_eq_comap]
    exact D.filling.relIndex_comap_principalLevel
  rw [h_card, ← relIndex_mul_relIndex _ _ _
    (D.levelX_zero_eq_comap.trans_le (comap_mono (map_subtype_le _)))
    fun x hx ↦ (D.filling.inclHFin_mem_latticeStabilizer_iff.1 hx).1, relIndex_levelX_eq_card_image]
  simp [D.relIndex_latticeStabilizer]

/-- The main second moment of the filling data is
`(|H̄| (N ^ k - 1) ^ f mass_k d) ^ 2 / (deg mass_r)`, where `H̄` is the reduced image of `besselH`,
`mass_l` is `New.mass` in rank `l`, and `d`, `deg` are the dimension and the degree of the tensor
product of the Bessel systems. -/
lemma filling_mainSecondMoment_eq :
    D.filling.mainSecondMoment =
      (Nat.card (D.filling.reducedImage besselH) * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k *
        Fintype.card D.filling.BesselCoord) ^ 2 / (D.filling.besselDegree * mass D.E D.r) := by
  rw [mainSecondMoment, sourceDim, Nat.cast_mul, card_classes_eq_card_mul_pow_mul_mass, Shape.r,
    D.card_rowIndex]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- General `Filling`-level proof of `scaledSiegelConst_le` (for arbitrary CM field `E`, arbitrary
shape `𝔰`, and arbitrary Route A `h_β` defect idele) directly from the log-mass telescoping bound,
level identification, and index lower bound — requiring zero `FrameMass`, `Data P`, or `P.deltaE`. -/
lemma _root_.New.Filling.scaledSiegelConst_le_of_relIndex {E : Type} [Field E] [CMType E]
    [WeilData E] {𝔰 : Shape} (S : Filling E 𝔰)
    (h_source : S.sourceLevel = S.principalLevel.comap S.inclHFin)
    (h_err : ((𝔰.r - 𝔰.k : ℕ) : ℝ) * (2 / (2 : ℝ) ^ 𝔰.ϱ) +
      2 * (Core.numInfPlaces E * (2 / (S.N : ℝ))) ≤ 2 * S.b⁻¹ ^ 9 / (S.b⁻¹ ^ 9 + 2))
    (h_idx : ((S.N ^ 𝔰.k - 1 : ℕ) : ℝ) ^ Core.numInfPlaces E ≤
      (S.latticeStabilizer.comap S.inclHFin).relIndex (stdLevel E 𝔰.κ)) :
    S.scaledSiegelConst ≤
      (1 + S.b⁻¹ ^ 9) * S.mainSecondMoment * S.besselDegree * 𝔰.openCellConst ^ numInfPlaces E /
        volÔ E ^ 𝔰.n *
        (S.unipotentCovolume * (S.frameScaleProd / S.defectNorm ^ S.frameScaleDefectExp) /
          Fintype.card S.BesselCoord) ^ 2 := by
  let f : ℕ := Core.numInfPlaces E
  have hk_pos : 0 < 𝔰.k := by have := S.thousand_mul_le_k; omega
  have hk_le_r : 𝔰.k ≤ 𝔰.r := by simp [Shape.r, Shape.k]; omega
  have hr_eq : 𝔰.r = 𝔰.k + (2 * 𝔰.ϱ + 1) := by simp [Shape.r, Shape.k]; omega
  have h_places : 8 * f ≤ 2 ^ 𝔰.ϱ := by
    have hb : (1000 : ℝ) ≤ S.b := S.thousand_le_b
    have hf : (f : ℝ) ≤ S.b / 1000 := S.numInfPlaces_le_div
    have hpow : S.b ^ 6 ≤ (2 : ℝ) ^ 𝔰.ϱ := by
      have h1 : (2 : ℝ)⁻¹ ^ 𝔰.ϱ ≤ S.b⁻¹ ^ 6 := S.half_pow_le_inv_pow_six
      rw [inv_pow, inv_pow] at h1
      exact (inv_le_inv₀ (by positivity) (by positivity)).1 h1
    have h8 : (8 * f : ℝ) ≤ (2 : ℝ) ^ 𝔰.ϱ := by
      calc (8 * f : ℝ) ≤ 8 * (S.b / 1000) := by linarith
        _ ≤ S.b := by linarith
        _ ≤ S.b ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
        _ ≤ (2 : ℝ) ^ 𝔰.ϱ := hpow
    exact_mod_cast h8
  have h_rank : 4 * 𝔰.ϱ + 12 ≤ 𝔰.k := by have := S.thousand_mul_le_k; omega
  have N_pos : (0 : ℝ) < S.N := mod_cast S.N_prime.pos
  have h_N_ge : (2 : ℕ) ≤ S.N := S.N_prime.two_le
  have h_pow_sub_pos : (0 : ℝ) < (S.N : ℝ) ^ 𝔰.k - 1 :=
    sub_pos.mpr (one_lt_pow₀ (mod_cast S.N_prime.one_lt) hk_pos.ne')
  have h_log_N : log ((S.N : ℝ) ^ 𝔰.k / ((S.N : ℝ) ^ 𝔰.k - 1)) ≤ 2 / (S.N : ℝ) := by
    have hle : S.N ≤ S.N ^ 𝔰.k := Nat.le_self_pow hk_pos.ne' S.N
    calc log ((S.N : ℝ) ^ 𝔰.k / ((S.N : ℝ) ^ 𝔰.k - 1))
        ≤ (S.N : ℝ) ^ 𝔰.k / ((S.N : ℝ) ^ 𝔰.k - 1) - 1 := log_le_sub_one_of_pos (by positivity)
      _ = 1 / ((S.N : ℝ) ^ 𝔰.k - 1) := by field
      _ ≤ 2 / (S.N : ℝ) := by
        field_simp
        norm_cast
        lia
  have h_log_budget :
      ∑ _i ∈ Ico 𝔰.k 𝔰.r, (2 / (2 : ℝ) ^ 𝔰.ϱ) ≤
        log (1 + S.b⁻¹ ^ 9) - 2 * ((f : ℝ) * (2 / (S.N : ℝ))) := by
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hb_pos : 0 < S.b := by linarith [S.thousand_le_b]
    linarith [le_log_one_add_of_nonneg (x := S.b⁻¹ ^ 9) (by positivity)]
  let LHS : ℝ := S.siegelConst * (((S.N : ℝ) ^ 𝔰.k) ^ f) ^ 2 *
      volÔ E ^ (𝔰.ϱ + 1 + 2 * (𝔰.ϱ * (𝔰.ϱ + 𝔰.k))) /
      (𝔰.openCellConst ^ f * (√√|(NumberField.discr E : ℝ)| ^ 𝔰.ϱ) ^ 2)
  have rd_pos : 0 < rootDiscr E := rootDiscr_pos E
  have cell_pos : 0 < 𝔰.openCellConst := 𝔰.openCellConst_pos
  have vol_pos : (0 : ℝ) < volÔ E := by rw [volÔ_eq]; positivity
  have h_root : √√|(NumberField.discr E : ℝ)| = √(rootDiscr E ^ f) := by
    rw [abs_discr_eq_rootDiscr_pow, sqrt_sq (by positivity)]
  have h_siegel_pos : 0 < S.siegelConst := by rw [siegelConst, h_root]; positivity
  have hLHS_pos : 0 < LHS := by dsimp only [LHS]; rw [h_root]; positivity
  have h_card_Ico : ((Ico 𝔰.k 𝔰.r).card : ℝ) = 2 * 𝔰.ϱ + 1 := by simp [hr_eq]
  have h_sum_Ico : ∑ i ∈ Ico 𝔰.k 𝔰.r, (i : ℝ) = (2 * 𝔰.ϱ + 1) * (𝔰.k + 𝔰.ϱ) := by
    have h_gauss : (∑ i ∈ range (2 * 𝔰.ϱ + 1), i) * 2 = (2 * 𝔰.ϱ + 1) * (2 * 𝔰.ϱ) :=
      sum_range_id_mul_two (2 * 𝔰.ϱ + 1)
    rw [← Nat.cast_sum _ fun i : ℕ ↦ i, sum_Ico_eq_sum_range, hr_eq,
      add_tsub_cancel_left, sum_add_distrib, sum_const, Finset.card_range, _root_.smul_eq_mul]
    norm_cast
    linarith
  have h_log_cell :
      log 𝔰.openCellConst =
        log 2 + 𝔰.k * log π - log (𝔰.k - 1).factorial + ∑ i ∈ Ico 𝔰.k 𝔰.r, log i.factorial -
          (2 * 𝔰.ϱ + 1) * (log 2 + (𝔰.k + 𝔰.ϱ + 1) * log π) := by
    have h_vol : volU 𝔰.r = volU 𝔰.k * ∏ i ∈ Ico 𝔰.k 𝔰.r, 2 * π ^ (i + 1) / i.factorial := by
      simp only [volU, sphereDensity, add_tsub_cancel_right, one_pow, mul_one,
        prod_range_mul_prod_Ico _ hk_le_r]
    have h_cell : 𝔰.openCellConst = (∏ i ∈ Ico 𝔰.k 𝔰.r, 2 * π ^ (i + 1) / i.factorial)⁻¹ *
        (2 * π ^ 𝔰.k / (𝔰.k - 1).factorial) := by
      rw [openCellConst, h_vol, sphereDensity, one_pow, mul_one,
        div_mul_eq_div_div, div_self (volU_pos 𝔰.k).ne', one_div]
    have h_prod_pos : ∀ i ∈ Ico 𝔰.k 𝔰.r, 2 * π ^ (i + 1) / (i.factorial : ℝ) ≠ 0 :=
      fun _ _ ↦ by positivity
    rw [h_cell, log_mul (inv_ne_zero (prod_ne_zero_iff.2 h_prod_pos)) (by positivity), log_inv,
      log_prod h_prod_pos]
    simp (disch := positivity) only [log_div, log_mul, log_pow]
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul,
      Nat.cast_add, Nat.cast_one, h_card_Ico, h_sum_Ico]
    ring
  have h_log_LHS :
      log LHS = (f : ℝ) * 𝔰.k * log S.N -
        ∑ i ∈ Ico 𝔰.k 𝔰.r,
          (f : ℝ) * ((i + 1 / 2) * log (rootDiscr E) + log i.factorial - (i + 1) * log (2 * π)) := by
    have h_siegel : S.siegelConst = (π ^ 𝔰.k / (𝔰.k - 1).factorial / S.N ^ 𝔰.k) ^ f *
        √(rootDiscr E ^ f) * ((rootDiscr E / 2) ^ f)⁻¹ ^ 𝔰.k := by
      rw [siegelConst, volÔ_eq, h_root]
    have h_sum : ∑ i ∈ Ico 𝔰.k 𝔰.r,
        ((i + 1 / 2) * log (rootDiscr E) + log i.factorial - (i + 1) * log (2 * π)) =
          ∑ i ∈ Ico 𝔰.k 𝔰.r, log i.factorial + (2 * 𝔰.ϱ + 1) *
            ((𝔰.k + 𝔰.ϱ + 1 / 2) * log (rootDiscr E) - (𝔰.k + 𝔰.ϱ + 1) * log (2 * π)) := by
      simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul,
        h_sum_Ico, h_card_Ico]
      ring
    dsimp only [LHS]
    rw [h_siegel, volÔ_eq, h_root, ← mul_sum, h_sum]
    simp (disch := positivity) only [log_div, log_mul, log_pow, log_inv, log_sqrt, h_log_cell]
    push_cast
    ring
  have h_mass_k_pos : 0 < mass E 𝔰.k := mass_pos E 𝔰.k
  have h_mass_r_pos : 0 < mass E 𝔰.r := mass_pos E 𝔰.r
  have h_LHS_bound :
      LHS * mass E 𝔰.r ≤ (1 + S.b⁻¹ ^ 9) * ((S.N : ℝ) ^ 𝔰.k - 1) ^ f * mass E 𝔰.k := by
    have h_diff_sum :
        log (mass E 𝔰.r) - log (mass E 𝔰.k) -
            ∑ i ∈ Ico 𝔰.k 𝔰.r,
              (f : ℝ) * ((i + 1 / 2) * log (rootDiscr E) + log i.factorial - (i + 1) * log (2 * π)) ≤
          log (1 + S.b⁻¹ ^ 9) - 2 * ((f : ℝ) * (2 / (S.N : ℝ))) := by
      rw [← sum_Ico_sub (fun i : ℕ ↦ log (mass E i)) hk_le_r, ← sum_sub_distrib]
      refine (sum_le_sum fun i hi ↦ ?_).trans h_log_budget
      exact (le_abs_self _).trans
        (abs_log_mass_ratio_sub_le E i 𝔰.ϱ h_places (h_rank.trans (mem_Ico.mp hi).1))
    have h_f_log : (f : ℝ) * log ((S.N : ℝ) ^ 𝔰.k / ((S.N : ℝ) ^ 𝔰.k - 1)) ≤
        2 * ((f : ℝ) * (2 / (S.N : ℝ))) := by
      have h1 : (f : ℝ) * log ((S.N : ℝ) ^ 𝔰.k / ((S.N : ℝ) ^ 𝔰.k - 1)) ≤
          (f : ℝ) * (2 / (S.N : ℝ)) :=
        mul_le_mul_of_nonneg_left h_log_N f.cast_nonneg
      have h2 : 0 ≤ (f : ℝ) * (2 / (S.N : ℝ)) := by positivity
      linarith
    have hb_pos : 0 < S.b := by linarith [S.thousand_le_b]
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_mul, log_pow]
    rw [h_log_LHS]
    have h_div_log : log ((S.N : ℝ) ^ 𝔰.k / ((S.N : ℝ) ^ 𝔰.k - 1)) =
        (𝔰.k : ℝ) * log S.N - log ((S.N : ℝ) ^ 𝔰.k - 1) := by
      rw [log_div (by positivity) h_pow_sub_pos.ne', log_pow]
    rw [h_div_log] at h_f_log
    linarith
  have h_classes_eq : (Fintype.card S.Classes : ℝ) =
      Nat.card (S.reducedImage besselH) *
        (S.latticeStabilizer.comap S.inclHFin).relIndex (stdLevel E 𝔰.κ) * mass E 𝔰.k := by
    have h_card : (Fintype.card S.Classes : ℝ) =
        S.sourceLevel.relIndex (stdLevel E 𝔰.κ) * mass E 𝔰.k := by
      erw [Fintype.card_eq_nat_card, card_classes_eq_classSum S.classAut_eq_bot,
        classSum_one_of_le IsLevel.le, classSum_stdRatPoints_eq_mass]
    have h_rel_H : S.sourceLevel.relIndex (S.latticeStabilizer.comap S.inclHFin) =
        Nat.card (S.reducedImage besselH) := by
      rw [h_source]
      exact S.relIndex_comap_principalLevel
    rw [h_card, ← relIndex_mul_relIndex _ _ _
      (h_source.trans_le (comap_mono (map_subtype_le _)))
      fun x hx ↦ (S.inclHFin_mem_latticeStabilizer_iff.1 hx).1, h_rel_H, Nat.cast_mul, mul_assoc]
  have h_cast_sub : (((S.N ^ 𝔰.k - 1 : ℕ) : ℝ)) = (S.N : ℝ) ^ 𝔰.k - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ S.N_prime.pos), Nat.cast_pow, Nat.cast_one]
  have h_classes_pos : (0 : ℝ) < Fintype.card S.Classes := by
    rw [h_classes_eq]
    have h_idx_pos : (0 : ℝ) < (S.latticeStabilizer.comap S.inclHFin).relIndex (stdLevel E 𝔰.κ) :=
      lt_of_lt_of_le (by rw [h_cast_sub]; positivity) h_idx
    positivity [Nat.card_pos (α := S.reducedImage besselH)]
  have h_redH_pos : (0 : ℝ) < Nat.card (S.reducedImage besselH) :=
    Nat.cast_pos.2 Nat.card_pos
  have h_deg_pos : 0 < S.besselDegree := S.besselDegree_pos
  have h_bc_pos : (0 : ℝ) < Fintype.card S.BesselCoord := Nat.cast_pos.2 Fintype.card_pos
  have h_covolume :
      S.unipotentCovolume * (S.frameScaleProd / S.defectNorm ^ S.frameScaleDefectExp) =
        (S.unipotentOrder : ℝ) / ((S.N : ℝ) ^ 𝔰.k) ^ f / volÔ E ^ (𝔰.ϱ * (𝔰.ϱ + 𝔰.k)) *
          √√|(NumberField.discr E : ℝ)| ^ 𝔰.ϱ := by
    have h_d : ∑ a ∈ range 𝔰.ϱ, (a + (𝔰.k + 1) + a) = 𝔰.ϱ * (𝔰.ϱ + 𝔰.k) := by
      induction 𝔰.ϱ with
      | zero => simp
      | succ n ih => grind [sum_range_succ]
    have h_exp : 2 * (𝔰.ϱ * (𝔰.ϱ + 𝔰.k)) + 𝔰.ϱ = 𝔰.ϱ * (2 * 𝔰.k + 2 * 𝔰.ϱ + 1) := by ring
    have h_def_ne : S.defectNorm ^ S.frameScaleDefectExp ≠ 0 :=
      pow_ne_zero _ S.defectNorm_pos.ne'
    have h_fsp_ne : S.frameScaleProd ≠ 0 := S.frameScaleProd_pos.ne'
    rw [unipotentCovolume, h_d, h_exp, unipotentOrder, div_pow, ← pow_mul,
      mul_comm (𝔰.ϱ * (2 * 𝔰.k + 2 * 𝔰.ϱ + 1)) (numInfPlaces E)]
    dsimp only [f]
    push_cast
    field_simp [h_def_ne, h_fsp_ne, N_pos.ne']
  have h_card_besselS : Nat.card (S.reducedImage besselS) =
      Nat.card (S.reducedImage besselH) * S.unipotentOrder :=
    S.card_reducedImage_besselS
  have h_LHS_classes :
      Nat.card (S.reducedImage besselH) * LHS * mass E 𝔰.r ≤
        (1 + S.b⁻¹ ^ 9) * (Fintype.card S.Classes : ℝ) := by
    calc Nat.card (S.reducedImage besselH) * LHS * mass E 𝔰.r
        = Nat.card (S.reducedImage besselH) * (LHS * mass E 𝔰.r) := by ring
      _ ≤ Nat.card (S.reducedImage besselH) *
            ((1 + S.b⁻¹ ^ 9) * ((S.N : ℝ) ^ 𝔰.k - 1) ^ f * mass E 𝔰.k) :=
          mul_le_mul_of_nonneg_left h_LHS_bound h_redH_pos.le
      _ ≤ Nat.card (S.reducedImage besselH) *
            ((1 + S.b⁻¹ ^ 9) *
              ((S.latticeStabilizer.comap S.inclHFin).relIndex (stdLevel E 𝔰.κ) : ℝ) *
              mass E 𝔰.k) := by
          have hb_pos : 0 < S.b := by linarith [S.thousand_le_b]
          rw [← h_cast_sub]
          gcongr
      _ = (1 + S.b⁻¹ ^ 9) * (Fintype.card S.Classes : ℝ) := by rw [h_classes_eq]; ring
  have h_unip_pos : (0 : ℝ) < S.unipotentOrder := by
    rw [unipotentOrder]
    have hM_pos : 0 < S.M := Nat.mul_pos (S.levelPrime_prime_and_ne 0).1.pos
      (S.levelPrime_prime_and_ne 1).1.pos
    positivity
  have h_discr_ne : √√|(NumberField.discr E : ℝ)| ^ 𝔰.ϱ ≠ 0 := by rw [h_root]; positivity
  have h_scale_eq :
      S.scaledSiegelConst =
        (Nat.card (S.reducedImage besselH) * LHS * mass E 𝔰.r) *
          ((Fintype.card S.Classes : ℝ) * (Fintype.card S.BesselCoord : ℝ) ^ 2 /
            (S.besselDegree * mass E 𝔰.r)) *
          (S.besselDegree * 𝔰.openCellConst ^ f / volÔ E ^ 𝔰.n *
            (S.unipotentCovolume * (S.frameScaleProd / S.defectNorm ^ S.frameScaleDefectExp) /
              Fintype.card S.BesselCoord) ^ 2) := by
    rw [scaledSiegelConst, h_card_besselS, h_covolume]
    dsimp only [LHS]
    simp only [Shape.n, Nat.cast_mul]
    have hpow : 𝔰.ϱ + 1 + 2 * (𝔰.ϱ * (𝔰.ϱ + 𝔰.k)) = (𝔰.ϱ + 1) + 2 * (𝔰.ϱ * (𝔰.ϱ + 𝔰.k)) := rfl
    rw [hpow, pow_add, pow_mul]
    field_simp
    ring
  rw [h_scale_eq, mainSecondMoment, sourceDim]
  simp only [Nat.cast_mul]
  have h_rhs_eq :
      (1 + S.b⁻¹ ^ 9) *
          (((Fintype.card S.Classes : ℝ) * Fintype.card S.BesselCoord) ^ 2 /
            (S.besselDegree * mass E 𝔰.r)) *
          S.besselDegree * 𝔰.openCellConst ^ f / volÔ E ^ 𝔰.n *
          (S.unipotentCovolume * (S.frameScaleProd / S.defectNorm ^ S.frameScaleDefectExp) /
            Fintype.card S.BesselCoord) ^ 2 =
        ((1 + S.b⁻¹ ^ 9) * (Fintype.card S.Classes : ℝ)) *
          ((Fintype.card S.Classes : ℝ) * (Fintype.card S.BesselCoord : ℝ) ^ 2 /
            (S.besselDegree * mass E 𝔰.r)) *
          (S.besselDegree * 𝔰.openCellConst ^ f / volÔ E ^ 𝔰.n *
            (S.unipotentCovolume * (S.frameScaleProd / S.defectNorm ^ S.frameScaleDefectExp) /
              Fintype.card S.BesselCoord) ^ 2) := by
    ring
  rw [h_rhs_eq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h_LHS_classes (by positivity)) (by positivity)

seal Finset.univ in
/-- For the filling data of admissible data `D` over any totally real base field `kBase`, the scaled
Siegel constant `|S̄| |Ū| n_X c_S` satisfies the `Filling.IsAdmissible.scaledSiegelConst_le` bound. -/
lemma scaledSiegelConst_le : D.filling.scaledSiegelConst ≤
    (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment * D.filling.besselDegree * D.shape.openCellConst ^
      D.f /
      volÔ D.E ^ D.shape.n * (D.filling.unipotentCovolume *
        (D.filling.frameScaleProd / D.filling.defectNorm ^ D.filling.frameScaleDefectExp) /
        Fintype.card D.filling.BesselCoord) ^ 2 := by
  have h_err :
      ((D.shape.r - D.shape.k : ℕ) : ℝ) * (2 / (2 : ℝ) ^ D.shape.ϱ) +
          2 * (Core.numInfPlaces D.E * (2 / (D.filling.N : ℝ))) ≤
        2 * D.filling.b⁻¹ ^ 9 / (D.filling.b⁻¹ ^ 9 + 2) := by
    change ((D.shape.r - D.shape.k : ℕ) : ℝ) * (2 / (2 : ℝ) ^ D.ϱ) +
        2 * (D.f * (2 / (D.N : ℝ))) ≤
      2 * D.b⁻¹ ^ 9 / (D.b⁻¹ ^ 9 + 2)
    rw [show D.shape.r = D.r from D.card_rowIndex, show D.shape.k = D.k from D.card_X₀,
      Nat.cast_sub D.k_le_r]
    exact D.le_of_hasLogBound
  have h_idx :
      ((D.filling.N ^ D.shape.k - 1 : ℕ) : ℝ) ^ Core.numInfPlaces D.E ≤
        (D.filling.latticeStabilizer.comap D.filling.inclHFin).relIndex (stdLevel D.E D.shape.κ) := by
    rw [D.relIndex_latticeStabilizer, show D.shape.k = D.k from D.card_X₀]
    have h_sub : ((D.N ^ D.k - 1 : ℕ) : ℝ) = (D.N : ℝ) ^ D.k - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ D.N_prime.pos), Nat.cast_pow, Nat.cast_one]
    exact le_of_eq (congrArg (· ^ D.f) h_sub)
  exact D.filling.scaledSiegelConst_le_of_relIndex D.levelX_zero_eq_comap h_err h_idx

/-- Reduction at the chosen places maps the integral group `New.Filling.latticeStabilizer` of the
filling data onto the finite group `New.Filling.ResidueGL`. -/
lemma filling_reduction_surjective : Function.Surjective D.filling.reduction := by
  intro x
  -- A preimage is the lift of the residues of `x`, written in the lattice basis of the filling.
  let lift : stdLevel D.E D.shape.BesselIndex := liftResidue (w := D.chosenPlace) (Sigma.uncurry x)
  obtain ⟨h_mem, h_reduction⟩ := (D.filling_fits.reduction_finiteEquiv_iff lift.1 x).mpr
    ⟨lift.2, reduceFamily_liftResidue (w := D.chosenPlace) (Sigma.uncurry x)⟩
  exact ⟨⟨D.filling_fits.finiteEquiv lift.1, h_mem⟩, h_reduction⟩

/-- Generic ratio of `S.mainSecondMoment` to `S.identitySecondMoment` for ANY `S : Filling E 𝔰`
with `S.sourceDim ≠ 0` and `card S.Classes = |H̄| (N^k - 1)^f mass_k`
(`actual-filling-admissibility.md` §3, `terminal-moment-window.md` §1, Endpoint Test T3; zero
`Data P` dependence). -/
lemma _root_.New.Filling.mainSecondMoment_div_identitySecondMoment_eq {E : Type} [Field E]
    [CMType E] [WeilData E] {𝔰 : Shape} (S : Filling E 𝔰)
    (h_dim : S.sourceDim ≠ 0)
    (h_classes : (Fintype.card S.Classes : ℝ) =
      Nat.card (S.reducedImage besselH) * (S.N ^ 𝔰.k - 1) ^ Core.numInfPlaces E * mass E 𝔰.k) :
    S.mainSecondMoment / S.identitySecondMoment =
      Fintype.card S.BesselCoord * (S.N ^ 𝔰.k - 1) ^ Core.numInfPlaces E * mass E 𝔰.k /
        (S.besselDegree * mass E 𝔰.r * S.unipotentOrder) := by
  have card_image_ne_zero : (Nat.card (S.reducedImage besselH) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h_dim' : (S.sourceDim : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h_dim
  calc
    _ = S.sourceDim / (Nat.card (S.reducedImage besselS) * (S.besselDegree * mass E 𝔰.r)) := by
      rw [mainSecondMoment, identitySecondMoment]
      field_simp
    _ = _ := by
      rw [sourceDim, card_reducedImage_besselS, Nat.cast_mul, Nat.cast_mul, h_classes]
      field_simp

/-- The main second moment of the filling data, divided by their identity second moment, is
`d (N ^ k - 1) ^ f mass_k / (deg mass_r |Ū|)`. -/
lemma mainSecondMoment_div_identitySecondMoment_eq :
    D.filling.mainSecondMoment / D.filling.identitySecondMoment =
      Fintype.card D.filling.BesselCoord * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k /
        (D.filling.besselDegree * mass D.E D.r * D.filling.unipotentOrder) := by
  have h_rank_k : D.shape.k = D.k := D.card_X₀
  have h_rank_r : D.shape.r = D.r := D.card_rowIndex
  have h_classes : (Fintype.card D.filling.Classes : ℝ) =
      Nat.card (D.filling.reducedImage besselH) *
        (D.filling.N ^ D.shape.k - 1) ^ Core.numInfPlaces D.E * mass D.E D.shape.k := by
    rw [h_rank_k]
    exact D.card_classes_eq_card_mul_pow_mul_mass
  have h_eq := D.filling.mainSecondMoment_div_identitySecondMoment_eq
    D.filling_fits.finrank_levelSpace_eq_sourceDim.2.2.ne' h_classes
  rw [h_rank_k, h_rank_r] at h_eq
  exact h_eq

/-- Up to a factor `b ^ (± k f / 4)`, the ratio of the main second moment to the identity second
moment is `(M b ^ (-15 / 2)) ^ (k f) d ((k - 1)!) ^ f`. Here `b` is the weight at the `b`-places of
the admissible data `D`, `M = p₀ p₁` is the principal level, `d` is the number of coordinates of the
tensor product of the Bessel systems, `k` is the rank of `X₀` and `f` is the number of infinite
places. The statement is for the logarithms, with `D.logB = log b`. -/
lemma abs_log_mainSecondMoment_div_identitySecondMoment_sub_le :
    |log (D.filling.mainSecondMoment / D.filling.identitySecondMoment) -
        (D.f * D.k * (log D.M - 15 / 2 * D.logB) +
          log (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f))| ≤
      D.f * D.k * D.logB / 4 := by
  have h_order : (D.filling.unipotentOrder : ℝ) =
      D.M ^ (D.f * (D.ϱ * (2 * D.k + 2 * D.ϱ + 1))) := by
    rw [unipotentOrder, Shape.k, card_X₀, Nat.cast_pow]
    rfl
  rw [mainSecondMoment_div_identitySecondMoment_eq, h_order]
  exact D.abs_log_momentRatio_sub_le

/-- For admissible data `D`, the ratio of the main second moment to the identity second moment lies
between `b ^ (11 k f)` and `(M / b ^ 6) ^ (k f)`. Here `b = D.b` is the weight at the `b`-places,
`M = p₀ p₁` is the principal level, `k` the rank of `X₀` and `f` the number of infinite places. -/
theorem mainSecondMoment_div_identitySecondMoment_mem_Icc :
    D.filling.mainSecondMoment / D.filling.identitySecondMoment ∈
      Set.Icc (D.b ^ (11 * (D.k * D.f))) ((D.M / D.b ^ 6) ^ (D.k * D.f)) := by
  have h_order : (D.filling.unipotentOrder : ℝ) =
      D.M ^ (D.f * (D.ϱ * (2 * D.k + 2 * D.ϱ + 1))) := by
    rw [unipotentOrder, Shape.k, card_X₀, Nat.cast_pow]
    rfl
  rw [mainSecondMoment_div_identitySecondMoment_eq, h_order]
  exact D.momentRatio_mem_Icc

/-- **Generic `Filling.IsAdmissible` constructor (`actual-filling-admissibility.md` §§1–3, Endpoint
Test T3):** for ANY CM field `E` with `[WeilData E]`, ANY shape `𝔰`, and ANY `S : Filling E 𝔰`
(integral defect `β ∈ Ô E`, paper sharp residual-different `β⁻¹ = J ∈ Ô E`, or mixed fractional
`β`), constructs `S.IsAdmissible` directly from the source-level equality, reduction surjectivity,
scalar bounds, compact coordinate bound, relIndex lower bound `((N^k - 1) : ℝ)^f ≤ relIndex`,
terminal moment window `mainSecondMoment / identitySecondMoment ∈ [b^(11kf), (M/b^6)^(kf)]`,
Siegel error budget `(r - k) 2^(1-ϱ) + 4f/N ≤ 2 b⁻⁹ / (b⁻⁹ + 2)`, and `defectDenNorm_le` (1 for
`β ∈ Ô E`, automatic via `S.defectDenNorm_le_of_inv_mem_Ô` for `β⁻¹ = J ∈ Ô E`), invoking the
generic Siegel lemma `S.scaledSiegelConst_le_of_relIndex` retaining `S.defectNorm`. Zero dependence
on `Data P` or `D.paramW`. -/
lemma _root_.New.Filling.IsAdmissible.of_momentRatio_mem_Icc {E : Type} [Field E] [CMType E]
    [WeilData E] {𝔰 : Shape} (S : Filling E 𝔰)
    (h_source : S.sourceLevel = S.principalLevel.comap S.inclHFin)
    (h_surj : Function.Surjective S.reduction)
    (h_norm_deltaE : ∀ v : InfinitePlace E, ‖Φ v S.deltaE.val‖ ≤ S.b)
    (h_one_le_realM : ∀ v : InfinitePlace E, 1 ≤ |S.realM v|)
    (h_realM_le : ∀ v : InfinitePlace E, |S.realM v| ≤ S.b ^ 23)
    (h_N_le : (S.N : ℝ) ≤ S.b ^ (60 * 𝔰.n))
    (h_coord : (Fintype.card S.BesselCoord : ℝ) ≤ S.b ^ (2 * 𝔰.k * Core.numInfPlaces E))
    (h_dim_pos : 0 < S.sourceDim)
    (h_relIndex : ((S.N ^ 𝔰.k - 1 : ℕ) : ℝ) ^ Core.numInfPlaces E ≤
      (S.latticeStabilizer.comap S.inclHFin).relIndex (stdLevel E 𝔰.κ))
    (h_moment : S.mainSecondMoment / S.identitySecondMoment ∈
      Set.Icc (S.b ^ (11 * (𝔰.k * Core.numInfPlaces E)))
        ((S.M / S.b ^ 6) ^ (𝔰.k * Core.numInfPlaces E)))
    (h_siegel_err : ((𝔰.r - 𝔰.k : ℕ) : ℝ) * (2 / (2 : ℝ) ^ 𝔰.ϱ) +
      2 * (Core.numInfPlaces E * (2 / (S.N : ℝ))) ≤ 2 * S.b⁻¹ ^ 9 / (S.b⁻¹ ^ 9 + 2))
    (h_defectDen : genIndex S.defectDen.val ≤ S.b ^ (48 * Core.numInfPlaces E)) :
    S.IsAdmissible := by
  have h_energy : 0 < S.identitySecondMoment :=
    mul_pos (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 h_dim_pos)
  have hk_pos : 0 < 𝔰.k := by have := S.thousand_mul_le_k; omega
  have hb_pos : 0 < S.b := by linarith [S.thousand_le_b]
  have h_pow_div_le : (S.N : ℝ) ^ 𝔰.k / S.b ≤ ((S.N ^ 𝔰.k - 1 : ℕ) : ℝ) := by
    have hNk_ge : 2 ≤ S.N ^ 𝔰.k :=
      S.N_prime.two_le.trans (Nat.le_self_pow hk_pos.ne' S.N)
    have h_sub : ((S.N ^ 𝔰.k - 1 : ℕ) : ℝ) = (S.N : ℝ) ^ 𝔰.k - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
    have hb2 : (2 : ℝ) ≤ S.b := by linarith [S.thousand_le_b]
    have hNk_ge2 : (2 : ℝ) ≤ (S.N : ℝ) ^ 𝔰.k := by exact_mod_cast hNk_ge
    rw [h_sub, div_le_iff₀ hb_pos]
    calc (S.N : ℝ) ^ 𝔰.k = ((S.N : ℝ) ^ 𝔰.k - 1) + 1 := by ring
      _ ≤ ((S.N : ℝ) ^ 𝔰.k - 1) + ((S.N : ℝ) ^ 𝔰.k - 1) := by linarith
      _ = ((S.N : ℝ) ^ 𝔰.k - 1) * 2 := by ring
      _ ≤ ((S.N : ℝ) ^ 𝔰.k - 1) * S.b := mul_le_mul_of_nonneg_left hb2 (by linarith)
  exact
    { sourceLevel_eq := h_source
      reduction_surjective := h_surj
      norm_deltaE_le := h_norm_deltaE
      one_le_abs_realM := h_one_le_realM
      abs_realM_le := h_realM_le
      N_le := h_N_le
      mul_identitySecondMoment_le := (le_div_iff₀ h_energy).1 h_moment.1
      mainSecondMoment_le := (div_le_iff₀ h_energy).1 h_moment.2
      card_besselCoord_le := h_coord
      le_relIndex :=
        (pow_le_pow_left₀ (div_nonneg (by positivity) hb_pos.le) h_pow_div_le _).trans h_relIndex
      defectDenNorm_le := h_defectDen
      scaledSiegelConst_le := S.scaledSiegelConst_le_of_relIndex h_source h_siegel_err h_relIndex }

/-- The filling data of `D` satisfy the standing hypotheses `New.Filling.IsAdmissible`, obtained
directly by instantiating `New.Filling.IsAdmissible.of_momentRatio_mem_Icc`. -/
instance : D.filling.IsAdmissible := by
  have h_rank : D.shape.k = D.k := D.card_X₀
  have h_kappa (v : InfinitePlace D.E) :
      |D.filling.realM v| = D.M * ‖Φ v D.skewDiffElem.val‖ / (2 * π) := by
    rw [abs_realM_eq]; rfl
  have h_err :
      ((D.shape.r - D.shape.k : ℕ) : ℝ) * (2 / (2 : ℝ) ^ D.shape.ϱ) +
          2 * (Core.numInfPlaces D.E * (2 / (D.filling.N : ℝ))) ≤
        2 * D.filling.b⁻¹ ^ 9 / (D.filling.b⁻¹ ^ 9 + 2) := by
    change ((D.shape.r - D.shape.k : ℕ) : ℝ) * (2 / (2 : ℝ) ^ D.ϱ) +
        2 * (D.f * (2 / (D.N : ℝ))) ≤
      2 * D.b⁻¹ ^ 9 / (D.b⁻¹ ^ 9 + 2)
    rw [show D.shape.r = D.r from D.card_rowIndex, h_rank, Nat.cast_sub D.k_le_r]
    exact D.le_of_hasLogBound
  have h_idx :
      ((D.filling.N ^ D.shape.k - 1 : ℕ) : ℝ) ^ Core.numInfPlaces D.E ≤
        (D.filling.latticeStabilizer.comap D.filling.inclHFin).relIndex (stdLevel D.E D.shape.κ) := by
    rw [D.relIndex_latticeStabilizer, h_rank]
    have h_sub : ((D.N ^ D.k - 1 : ℕ) : ℝ) = (D.N : ℝ) ^ D.k - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ D.N_prime.pos), Nat.cast_pow, Nat.cast_one]
    exact le_of_eq (congrArg (· ^ D.f) h_sub)
  refine Filling.IsAdmissible.of_momentRatio_mem_Icc D.filling
    D.levelX_zero_eq_comap D.filling_reduction_surjective
    (fun v ↦ D.norm_Φ_skewDiffElem_le_b v)
    (fun v ↦ (D.one_le_M_mul_norm_Φ_skewDiffElem_div v).trans_eq (h_kappa v).symm)
    (fun v ↦ (h_kappa v).symm ▸ D.M_mul_norm_Φ_skewDiffElem_div_le v)
    D.N_le_pow (by rw [h_rank]; exact D.card_besselCoord_le_pow)
    D.filling_fits.finrank_levelSpace_eq_sourceDim.2.2 h_idx
    (by rw [h_rank]; exact D.mainSecondMoment_div_identitySecondMoment_mem_Icc)
    h_err ?_
  have h_mem : D.filling.defectIdele.val ∈ Ô D.E := by
    rw [D.filling_defectIdele]
    exact D.skewDefectDatum.defectIdele_mem_Ô_of_mem_differentIdeal rfl
      D.skewDiffElem_mem_differentIdeal
  rw [D.filling.genIndex_defectDen_eq_one_of_mem_Ô h_mem]
  exact one_le_pow₀ D.filling.one_le_b

end New.Data

end
