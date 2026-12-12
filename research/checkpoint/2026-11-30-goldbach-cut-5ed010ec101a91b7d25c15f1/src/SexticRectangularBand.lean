import GbSexticAnalyticArithmetic

/-!
# The actual row and column indices of a rectangular crossed band

The left orientation uses the first sharp label as its group. The right
orientation uses the same outer index after swapping the two sharp labels.
-/

namespace GoldbachSexticRectangularBand

open OAI OAI.ActualEisensteinCubic
open OAI.CanonicalQuadraticSieve (Supported supported_primaryGenerator_ne_zero)
open OAI.CompletedGauss (primaryGenerator)
open OAI.CanonicalRowCompletion (idealRowHom)
open OAI.ConcretePrimeRowBridge (rowNormDisk)
open GoldbachSexticRadicalReindex GoldbachSexticHandleRectangle GoldbachSexticPhaseBins
open GoldbachSexticLatticeBands (dyadicRows dyadicRows_window rowNorm)
open GoldbachSexticActualBand GoldbachSexticActualCrossedSide GoldbachSexticCrossedFourierBlock
open scoped BigOperators Classical

noncomputable section
local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

/-- The common outer row index is unchanged when the orientation switches. -/
abbrev Outer (P Q R : Finset Id) (j : ℕ) := ↥P × ↥Q × ↥R × ↥(dyadicRows j)

abbrev Group (P R : Finset Id) := ↥P × ↥R

def swapOuter (P Q R : Finset Id) (j : ℕ) : Outer P Q R j ≃ Outer Q P R j where
  toFun i := (i.2.1, i.1, i.2.2)
  invFun i := (i.2.1, i.1, i.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def rowGroup {ι : Type*} {P Q R : Finset Id} {j : ℕ}
    (decode : ι ≃ Outer P Q R j) (i : ι) : Group P R :=
  ((decode i).1, (decode i).2.2.1)

def rowOpposite {ι : Type*} {P Q R : Finset Id} {j : ℕ}
    (decode : ι ≃ Outer P Q R j) (i : ι) : Id := (decode i).2.1.val

def rowDual {ι : Type*} {P Q R : Finset Id} {j : ℕ}
    (decode : ι ≃ Outer P Q R j) (i : ι) : O := (decode i).2.2.2.val

theorem rowKey_injective {ι : Type*} {P Q R : Finset Id} {j : ℕ}
    (decode : ι ≃ Outer P Q R j) :
    Function.Injective (fun i => (rowGroup decode i, rowOpposite decode i, rowDual decode i)) := by
  intro a b h
  apply decode.injective
  have hg : rowGroup decode a = rowGroup decode b := congrArg (fun x : Group P R × Id × O => x.1) h
  have hQ : rowOpposite decode a = rowOpposite decode b := congrArg (fun x : Group P R × Id × O => x.2.1) h
  have hh : rowDual decode a = rowDual decode b := congrArg (fun x : Group P R × Id × O => x.2.2) h
  exact Prod.ext (congrArg (fun g : Group P R => g.1) hg)
    (Prod.ext (Subtype.ext hQ) (Prod.ext (congrArg (fun g : Group P R => g.2) hg) (Subtype.ext hh)))

theorem rowProductKey_injective {ι : Type*} {P Q R : Finset Id} {j : ℕ}
    (decode : ι ≃ Outer P Q R j) (hOpp : ∀ A ∈ Q, Supported A) :
    Function.Injective (fun i => (rowGroup decode i, rowOpposite decode i,
      primaryGenerator (rowOpposite decode i) * rowDual decode i)) := by
  intro a b h
  apply rowKey_injective decode
  have hg : rowGroup decode a = rowGroup decode b := congrArg (fun x : Group P R × Id × O => x.1) h
  have hQ : rowOpposite decode a = rowOpposite decode b := congrArg (fun x : Group P R × Id × O => x.2.1) h
  have hh : primaryGenerator (rowOpposite decode a) * rowDual decode a =
      primaryGenerator (rowOpposite decode b) * rowDual decode b :=
    congrArg (fun x : Group P R × Id × O => x.2.2) h
  have hp := supported_primaryGenerator_ne_zero _ (hOpp _ (decode a).2.1.property)
  rw [← hQ] at hh
  exact Prod.ext hg (Prod.ext hQ (mul_left_cancel₀ hp hh))

def groupSharp {P R : Finset Id} (g : Group P R) : Id := g.1.val

def groupCommon {P R : Finset Id} (g : Group P R) : Id := g.2.val

theorem columnKey_injective (P R U : Finset Id) :
    Function.Injective (fun x : Group P R × U => (groupSharp x.1, groupCommon x.1, x.2.val)) := by
  intro a b h
  have hP := congrArg (fun z : Id × Id × Id => z.1) h
  have hR := congrArg (fun z : Id × Id × Id => z.2.1) h
  have hU := congrArg (fun z : Id × Id × Id => z.2.2) h
  exact Prod.ext (Prod.ext (Subtype.ext hP) (Subtype.ext hR)) (Subtype.ext hU)

def activeColumn {P R U : Finset Id} (cols : Finset Id) (x : Group P R × U) : Prop :=
  (groupSharp x.1, groupCommon x.1, x.2.val) ∈ handleCols cols (groupCommon x.1)

theorem column_label_mem (cols common : Finset Id)
    (x : Group (sharpProjection cols common) common × quotientProjection cols common) :
    groupSharp x.1 * groupCommon x.1 * x.2.val ∈ labelHull cols common :=
  mul_mem_labelHull x.1.1.property x.1.2.property x.2.property

theorem restore_product (P r U : Id) : restore (P, r, U) = P * r * U := by
  change r * U * P = P * r * U
  ac_rfl

def labelCoeff (cols common : Finset Id) (coeff : Id → ℂ) (I : labelHull cols common) : ℂ :=
  padOriginalCoeff cols coeff I.val

theorem labelCoeff_mass (cols common : Finset Id) (coeff : Id → ℂ) :
    (∑ I : labelHull cols common, ‖labelCoeff cols common coeff I‖ ^ 2) ≤
      ∑ I ∈ cols, ‖coeff I‖ ^ 2 := by
  calc
    _ = ∑ I ∈ labelHull cols common, ‖padOriginalCoeff cols coeff I‖ ^ 2 :=
      Finset.sum_coe_sort _ (fun I : Id => ‖padOriginalCoeff cols coeff I‖ ^ 2)
    _ ≤ _ := labelHull_coeff_mass_le cols common coeff

theorem coefficientRatio_eq_padded {P R U : Finset Id} (cols : Finset Id)
    (S : ℝ) (x : Group P R × U) :
    coefficientRatio U groupCommon (activeColumn cols) S x =
      paddedRadicalRatio cols S (groupCommon x.1) (groupSharp x.1) x.2.val := by
  by_cases h : (groupSharp x.1, groupCommon x.1, x.2.val) ∈ handleCols cols (groupCommon x.1) <;>
    simp [coefficientRatio, activeColumn, paddedRadicalRatio, h]

theorem coefficientTwist_mul_labelCoeff_eq_masked {P R U : Finset Id}
    (cols : Finset Id) (hc : ∀ A ∈ cols, Supported A) (g coeff : Id → ℂ)
    (x : Group P R × U) :
    coefficientTwist U groupSharp groupCommon (activeColumn cols) g x *
      padOriginalCoeff cols coeff (groupSharp x.1 * groupCommon x.1 * x.2.val) =
        maskedCoeff cols
          (fun h => (g (restore h) / (Real.sqrt N[handleRadical h] : ℂ)) * coeff (restore h))
          (groupCommon x.1) (groupSharp x.1) x.2.val := by
  unfold coefficientTwist maskedCoeff activeColumn
  split_ifs with hh
  · rw [padOriginalCoeff_handle hc coeff hh]
    simp only [restore_product, handleRadical]
  · simp

theorem activeColumn_windows {P R U : Finset Id} {B : ℝ} (hB : 0 < B)
    {cols : Finset Id} {k : BinKey}
    (hc : ∀ A ∈ cols, Supported A) (hd : ∀ A ∈ cols, N[A] ∈ Set.Icc B (2 * B))
    (x : Group P R × U) (hx : activeColumn (binCols B cols k) x) :
    N[groupSharp x.1] ∈ Set.Icc (excessScale k) (2 * excessScale k) ∧
      N[groupSharp x.1 * groupCommon x.1 * x.2.val] ∈ Set.Icc B (2 * B) ∧
      N[groupCommon x.1 * x.2.val] ∈ Set.Icc (radicalScale B k) (2 * radicalScale B k) := by
  have hb (A : Id) (hA : A ∈ binCols B cols k) : Supported A := hc A (Finset.mem_filter.mp hA).1
  have hwin := handle_bin_windows hB hc hd hx
  have hrest := (handleCols_spec hb hx).1
  rw [restore_product] at hrest
  exact ⟨hwin.1, hd _ (Finset.mem_filter.mp hrest).1, hwin.2.1⟩

abbrev BinSharp (B : ℝ) (cols : Finset Id) (k : BinKey) (common : Finset Id) :=
  sharpProjection (binCols B cols k) common

abbrev BinQuotient (B : ℝ) (cols : Finset Id) (k : BinKey) (common : Finset Id) :=
  quotientProjection (binCols B cols k) common

abbrev BinLabels (B : ℝ) (cols : Finset Id) (k : BinKey) (common : Finset Id) :=
  labelHull (binCols B cols k) common

abbrev ShiftedRows (l : BinKey) (j : ℕ) : Finset O :=
  rowNormDisk ⌊4 * excessScale l * (2 : ℝ) ^ j⌋₊

private theorem bin_support {B : ℝ} {cols : Finset Id} {k : BinKey}
    (hcols : ∀ A ∈ cols, Supported A) (A : Id) (hA : A ∈ binCols B cols k) : Supported A :=
  hcols A (Finset.mem_filter.mp hA).1

theorem opposite_bin_supported {ι : Type*} {B B' : ℝ} {cols other common : Finset Id}
    {k l : BinKey} {j : ℕ}
    (d : ι ≃ Outer (BinSharp B cols k common) (BinSharp B' other l common) common j)
    (hs : ∀ A ∈ other, Supported A) (i : ι) : Supported (rowOpposite d i) :=
  sharpProjection_supported (bin_support hs) (d i).2.1.property

theorem opposite_bin_window {ι : Type*} {B B' : ℝ} {cols other common : Finset Id}
    {k l : BinKey} {j : ℕ}
    (d : ι ≃ Outer (BinSharp B cols k common) (BinSharp B' other l common) common j)
    (hB' : 0 < B') (hs : ∀ A ∈ other, Supported A)
    (hd : ∀ A ∈ other, N[A] ∈ Set.Icc B' (2 * B')) (i : ι) :
    N[rowOpposite d i] ∈ Set.Icc (excessScale l) (2 * excessScale l) :=
  sharpProjection_bin_window hB' hs hd (d i).2.1.property

theorem dual_bin_window {ι : Type*} {P Q R : Finset Id} {j : ℕ}
    (d : ι ≃ Outer P Q R j) (i : ι) :
    (rowNorm (rowDual d i) : ℝ) ∈ Set.Icc ((2 : ℝ) ^ j) (2 * (2 : ℝ) ^ j) :=
  dyadicRows_window (d i).2.2.2.property

theorem movedRow_mem {ι : Type*} {B B' : ℝ} {cols other common : Finset Id} {k l : BinKey} {j : ℕ}
    (d : ι ≃ Outer (BinSharp B cols k common) (BinSharp B' other l common) common j)
    (hB' : 0 < B') (hs : ∀ A ∈ other, Supported A)
    (hd : ∀ A ∈ other, N[A] ∈ Set.Icc B' (2 * B')) (i : ι) :
    primaryGenerator (rowOpposite d i) * rowDual d i ∈ ShiftedRows l j :=
  crossed_element_in_disk (opposite_bin_supported d hs i) (excessScale_pos l) (by positivity)
    (opposite_bin_window d hB' hs hd i) (dual_bin_window d i)

/-- The same definition gives either side of the shared outer index.
For the right side, instantiate `d` with `swapOuter`. -/
def bandSide {ι : Type*} {B B' : ℝ} {cols other common : Finset Id} {k l : BinKey} {j : ℕ}
    (d : ι ≃ Outer (BinSharp B cols k common) (BinSharp B' other l common) common j)
    (hB' : 0 < B') (hs : ∀ A ∈ other, Supported A)
    (hd : ∀ A ∈ other, N[A] ∈ Set.Icc B' (2 * B')) (g : Id → ℂ) (conj : Bool) :
    Side ι (BinLabels B cols k common) (Group (BinSharp B cols k common) common) (ShiftedRows l j)
      (BinQuotient B cols k common) :=
  idealSide (ShiftedRows l j) (BinQuotient B cols k common) (BinLabels B cols k common)
    (rowGroup d) (rowOpposite d) (rowDual d) groupSharp groupCommon (movedRow_mem d hB' hs hd)
    (column_label_mem (binCols B cols k) common)
    (coefficientTwist (BinQuotient B cols k common) groupSharp groupCommon
      (activeColumn (binCols B cols k)) g)
    (coefficientRatio (BinQuotient B cols k common) groupCommon
      (activeColumn (binCols B cols k)) (radicalScale B k)) conj

/-- All finite indexing, mask, and norm-window hypotheses of
`ideal_band_side_bounds` are discharged. The supplied bound is the actual
operator inequality on the shifted rows and projected quotients. -/
theorem bandSide_bounds (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] {B B' R M : ℝ}
      {cols other common : Finset Id} {k l : BinKey} {j : ℕ}
      (d : ι ≃ Outer (BinSharp B cols k common) (BinSharp B' other l common) common j)
      (_hB : 0 < B) (hB' : 0 < B') (_hR : 0 < R) (_hM : 0 ≤ M)
      (_hcols : ∀ A ∈ cols, Supported A) (hs : ∀ A ∈ other, Supported A)
      (_hc : ∀ r ∈ common, Supported r)
      (_hcap : ∀ A ∈ cols, N[A] ∈ Set.Icc B (2 * B))
      (hd : ∀ A ∈ other, N[A] ∈ Set.Icc B' (2 * B'))
      (_hRdyad : ∀ r ∈ common, N[r] ∈ Set.Icc R (2 * R))
      (g : Id → ℂ) (_hg : ∀ A, ‖g A‖ ≤ 1) (conj : Bool),
      (∀ v : BinQuotient B cols k common → ℂ,
        (∑ z : ShiftedRows l j, ‖∑ q : BinQuotient B cols k common,
          idealRowHom z.val q.val * v q‖ ^ 2) ≤ M * ∑ q, ‖v q‖ ^ 2) →
      ∃ b : SideBounds (bandSide d hB' hs hd g conj),
        b.energyFactor = (C * (4 * excessScale l * (2 : ℝ) ^ j) ^ ε) * M *
          (2 * excessScale k / B) * (C * (8 * B) ^ ε) := by
  obtain ⟨C, hC, hBand⟩ := ideal_band_side_bounds ε hε
  refine ⟨C, hC, ?_⟩
  intro ι instι B B' R M cols other common k l j d hB hB' hR hM hcols hs hc hcap hd hRdyad g hg conj hop
  let qs := BinQuotient B cols k common
  let labels := BinLabels B cols k common
  let active := @activeColumn (BinSharp B cols k common) common qs (binCols B cols k)
  have hOwn := bin_support (k := k) (B := B) hcols
  have hLabel (z : Group (BinSharp B cols k common) common × qs) :
      groupSharp z.1 * groupCommon z.1 * z.2.val ∈ labels :=
    column_label_mem (binCols B cols k) common z
  have hL (z : labels) : z.val ≠ 0 ∧ N[z.val] ≤ 8 * B :=
    ⟨(labelHull_supported hOwn hc z.property).1,
      labelHull_bin_norm_le hB hR hcols hcap hRdyad z.property⟩
  have hwin (x : Group (BinSharp B cols k common) common × qs) (hx : active x) :
      N[groupSharp x.1] ∈ Set.Icc (excessScale k) (2 * excessScale k) ∧
      N[groupSharp x.1 * groupCommon x.1 * x.2.val] ∈ Set.Icc B (2 * B) ∧
      N[groupCommon x.1 * x.2.val] ∈ Set.Icc (radicalScale B k) (2 * radicalScale B k) :=
    activeColumn_windows hB hcols hcap x hx
  exact hBand qs labels (rowGroup d) (rowOpposite d) (rowDual d) groupSharp groupCommon active g conj
    B (excessScale k) (excessScale l) (radicalScale B k) ((2 : ℝ) ^ j) M (8 * B)
    hB (excessScale_pos k) (excessScale_pos l) (radicalScale_pos hB k) (by positivity)
    hM (by positivity) (opposite_bin_supported d hs) (opposite_bin_window d hB' hs hd)
    (dual_bin_window d) hLabel (rowKey_injective d)
    (columnKey_injective (BinSharp B cols k common) common qs)
    (fun z => (sharpProjection_supported hOwn z.1.property).1) (fun z => (hc _ z.2.property).1)
    hL hg (fun x hx => (hwin x hx).1) (fun x hx => (hwin x hx).2.1)
    (fun x hx => (hwin x hx).2.2) hop

/-- Evaluating the side at its padded label coefficients gives exactly the
shifted character times the masked original coefficient and Gauss twist. -/
theorem bandSide_entry_eq_masked {ι : Type*} {B B' : ℝ} {cols other common : Finset Id}
    {k l : BinKey} {j : ℕ}
    (d : ι ≃ Outer (BinSharp B cols k common) (BinSharp B' other l common) common j)
    (hB' : 0 < B') (hs : ∀ A ∈ other, Supported A)
    (hd : ∀ A ∈ other, N[A] ∈ Set.Icc B' (2 * B')) (hcols : ∀ A ∈ cols, Supported A)
    (g coeff : Id → ℂ) (conj : Bool) (i : ι) (u : BinQuotient B cols k common) :
    let z := primaryGenerator (rowOpposite d i) * rowDual d i
    let v := idealRowHom z u.val
    (bandSide d hB' hs hd g conj).entry (labelCoeff (binCols B cols k) common coeff) i u =
      (if conj then star v else v) *
        maskedCoeff (binCols B cols k)
          (fun h => (g (restore h) / (Real.sqrt N[handleRadical h] : ℂ)) * coeff (restore h))
          (groupCommon (rowGroup d i)) (groupSharp (rowGroup d i)) u.val := by
  let x : Group (BinSharp B cols k common) common × BinQuotient B cols k common :=
    (rowGroup d i, u)
  have hm := coefficientTwist_mul_labelCoeff_eq_masked (binCols B cols k) (bin_support hcols) g coeff x
  change (if conj then star (idealRowHom _ _) else idealRowHom _ _) *
      (coefficientTwist (BinQuotient B cols k common) groupSharp groupCommon
        (activeColumn (binCols B cols k)) g x *
        padOriginalCoeff (binCols B cols k) coeff (groupSharp x.1 * groupCommon x.1 * x.2.val)) = _
  rw [hm]
  rfl

theorem bandSide_rowRatio_eq_padded {ι : Type*} {B B' : ℝ} {cols other common : Finset Id}
    {k l : BinKey} {j : ℕ}
    (d : ι ≃ Outer (BinSharp B cols k common) (BinSharp B' other l common) common j)
    (hB' : 0 < B') (hs : ∀ A ∈ other, Supported A)
    (hd : ∀ A ∈ other, N[A] ∈ Set.Icc B' (2 * B')) (g : Id → ℂ) (conj : Bool)
    (i : ι) (u : BinQuotient B cols k common) :
    (bandSide d hB' hs hd g conj).rowRatio i u =
      paddedRadicalRatio (binCols B cols k) (radicalScale B k)
        (groupCommon (rowGroup d i)) (groupSharp (rowGroup d i)) u.val :=
  coefficientRatio_eq_padded (binCols B cols k) (radicalScale B k) (rowGroup d i, u)

end
end GoldbachSexticRectangularBand

#print axioms GoldbachSexticRectangularBand.rowProductKey_injective
#print axioms GoldbachSexticRectangularBand.columnKey_injective
#print axioms GoldbachSexticRectangularBand.labelCoeff_mass
#print axioms GoldbachSexticRectangularBand.coefficientTwist_mul_labelCoeff_eq_masked
#print axioms GoldbachSexticRectangularBand.activeColumn_windows
#print axioms GoldbachSexticRectangularBand.bandSide_bounds
#print axioms GoldbachSexticRectangularBand.bandSide_entry_eq_masked
#print axioms GoldbachSexticRectangularBand.bandSide_rowRatio_eq_padded
