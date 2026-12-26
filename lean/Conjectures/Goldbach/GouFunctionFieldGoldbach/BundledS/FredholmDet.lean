import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.WeightedBanach
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.BorelDwork
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.NuclearTrace
section
-- Adapted from Deligne1977HyperKloostermanKl3PrimeBound/NuclearTrace by @yanshaokai 63445203fd.

/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/NuclearTrace.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace GammaDwork

open scoped BigOperators Matrix
open Filter Topology

section NuclearDefs

def matrixEntry {p : ℕ} [Fact p.Prime] {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) (j : I) : ℂ_[p] :=
  u (WeightedC0.single j 1) i

def rowSup {p : ℕ} [Fact p.Prime] {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) : ℝ :=
  sSup (insert 0 (Set.range fun j : I => ‖matrixEntry u i j‖ * ((w' i).1 / (w j).1)))

def IsNuclear {p : ℕ} [Fact p.Prime] {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') : Prop :=
  Tendsto (rowSup u) cofinite (nhds 0)

def truncProj {p : ℕ} [Fact p.Prime] {I : Type*} {w : I → PosReal} (S : Finset I) :
    WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w :=
  WeightedC0.diagCLM (fun i => @ite _ (i ∈ S) (Classical.propDecidable _) (1 : ℂ_[p]) 0) 1
    zero_le_one fun i => by by_cases h : i ∈ S <;> simp [h]

def nuclearTrace {p : ℕ} [Fact p.Prime] {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) : ℂ_[p] :=
  ∑' i : I, matrixEntry u i i

def principalMatrix {p : ℕ} [Fact p.Prime] {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (S : Finset I) : Matrix S S ℂ_[p] :=
  fun i j => matrixEntry u i.1 j.1

end NuclearDefs

section NuclearBasic

variable {p : ℕ} [Fact p.Prime]

lemma matrixEntry_def {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) (j : I) :
    matrixEntry u i j = u (WeightedC0.single j 1) i := rfl

lemma nuclearTrace_def {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) :
    nuclearTrace u = ∑' i : I, matrixEntry u i i := rfl

@[simp]
lemma principalMatrix_apply {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (S : Finset I) (i j : S) :
    principalMatrix u S i j = matrixEntry u i.1 j.1 := rfl

lemma weighted_matrixEntry_le_norm {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) (j : I) :
    ‖matrixEntry u i j‖ * ((w' i).1 / (w j).1) ≤ ‖u‖ := by
  have h1 : ‖matrixEntry u i j‖ * (w' i).1 ≤ ‖u (WeightedC0.single (w := w) j 1)‖ :=
    WeightedC0.term_le_norm _ i
  have h2 : ‖u (WeightedC0.single (w := w) j 1)‖ ≤
      ‖u‖ * ‖WeightedC0.single (w := w) j 1‖ := u.le_opNorm _
  have h3 : ‖WeightedC0.single (p := p) (w := w) j 1‖ = (w j).1 := by
    rw [WeightedC0.norm_single, norm_one, one_mul]
  rw [h3] at h2
  have hle : ‖matrixEntry u i j‖ * (w' i).1 ≤ ‖u‖ * (w j).1 := h1.trans h2
  rw [mul_div_assoc', div_le_iff₀ (w j).2]
  exact hle

lemma bddAbove_rowSup {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) :
    BddAbove (insert 0
      (Set.range fun j : I => ‖matrixEntry u i j‖ * ((w' i).1 / (w j).1))) := by
  refine ⟨‖u‖, ?_⟩
  rintro x (rfl | ⟨j, rfl⟩)
  · exact norm_nonneg u
  · exact weighted_matrixEntry_le_norm u i j

lemma rowSup_nonneg {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) :
    0 ≤ rowSup u i :=
  le_csSup (bddAbove_rowSup u i) (Set.mem_insert 0 _)

lemma rowSup_le_norm {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) :
    rowSup u i ≤ ‖u‖ :=
  csSup_le (Set.insert_nonempty 0 _) (by
    rintro x (rfl | ⟨j, rfl⟩)
    · exact norm_nonneg u
    · exact weighted_matrixEntry_le_norm u i j)

lemma weighted_matrixEntry_le_rowSup {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) (j : I) :
    ‖matrixEntry u i j‖ * ((w' i).1 / (w j).1) ≤ rowSup u i :=
  le_csSup (bddAbove_rowSup u i) (Set.mem_insert_of_mem 0 ⟨j, rfl⟩)

lemma rowSup_le_iff {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} {i : J} {C : ℝ} (hC : 0 ≤ C) :
    rowSup u i ≤ C ↔ ∀ j : I, ‖matrixEntry u i j‖ * ((w' i).1 / (w j).1) ≤ C := by
  constructor
  · intro h j; exact (weighted_matrixEntry_le_rowSup u i j).trans h
  · intro h
    refine csSup_le (Set.insert_nonempty 0 _) ?_
    rintro x (rfl | ⟨j, rfl⟩)
    · exact hC
    · exact h j

lemma norm_matrixEntry_diag_le_rowSup {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (i : I) :
    ‖matrixEntry u i i‖ ≤ rowSup u i := by
  have h := weighted_matrixEntry_le_rowSup u i i
  rwa [div_self (w i).2.ne', mul_one] at h

lemma norm_matrixEntry_diag_le_norm {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (i : I) :
    ‖matrixEntry u i i‖ ≤ ‖u‖ :=
  (norm_matrixEntry_diag_le_rowSup u i).trans (rowSup_le_norm u i)

lemma apply_eq_tsum_matrixEntry {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (f : WeightedC0 p I w) (i : J) :
    u f i = ∑' j : I, matrixEntry u i j * f j := by
  have hs := WeightedC0.hasSum_single f
  have hs_u : HasSum (fun j : I => u (WeightedC0.single (w := w) j (f j))) (u f) :=
    hs.map u.toLinearMap.toAddMonoidHom u.continuous
  have hs_i : HasSum (fun j : I => (u (WeightedC0.single (w := w) j (f j))) i) (u f i) :=
    hs_u.map (WeightedC0.coordCLM (w := w') i).toLinearMap.toAddMonoidHom
      (WeightedC0.coordCLM (w := w') i).continuous
  rw [← hs_i.tsum_eq]
  refine tsum_congr fun j => ?_
  have hsmul : WeightedC0.single (p := p) (w := w) j (f j) =
      f j • WeightedC0.single (w := w) j 1 := by
    rw [← WeightedC0.single_smul, mul_one]
  change (u (WeightedC0.single (w := w) j (f j))) i = matrixEntry u i j * f j
  rw [hsmul, map_smul, WeightedC0.smul_apply, matrixEntry, mul_comm]

lemma summable_matrixEntry_mul {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (f : WeightedC0 p I w) (i : J) :
    Summable fun j : I => matrixEntry u i j * f j := by
  have hs := WeightedC0.hasSum_single f
  have hs_u := hs.map u.toLinearMap.toAddMonoidHom u.continuous
  have hs_i := hs_u.map (WeightedC0.coordCLM (w := w') i).toLinearMap.toAddMonoidHom
    (WeightedC0.coordCLM (w := w') i).continuous
  refine hs_i.summable.congr fun j => ?_
  change (u (WeightedC0.single (w := w) j (f j))) i = matrixEntry u i j * f j
  have hsmul : WeightedC0.single (p := p) (w := w) j (f j) =
      f j • WeightedC0.single (w := w) j 1 := by
    rw [← WeightedC0.single_smul, mul_one]
  rw [hsmul, map_smul, WeightedC0.smul_apply, matrixEntry, mul_comm]

lemma matrixEntry_comp {I J K : Type*} {w : I → PosReal} {w' : J → PosReal}
    {w'' : K → PosReal}
    (u : WeightedC0 p J w' →L[ℂ_[p]] WeightedC0 p K w'')
    (v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : K) (k : I) :
    matrixEntry (u.comp v) i k = ∑' j : J, matrixEntry u i j * matrixEntry v j k := by
  change u (v (WeightedC0.single k 1)) i = _
  rw [apply_eq_tsum_matrixEntry]
  rfl

lemma norm_apply_coord_mul_le_rowSup {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (f : WeightedC0 p I w) (i : J) :
    ‖u f i‖ * (w' i).1 ≤ rowSup u i * ‖f‖ := by
  rw [apply_eq_tsum_matrixEntry]
  have hbd : ‖∑' j : I, matrixEntry u i j * f j‖ ≤ rowSup u i * ‖f‖ / (w' i).1 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (div_nonneg (mul_nonneg (rowSup_nonneg u i) (norm_nonneg f)) (w' i).2.le) fun j => ?_
    rw [norm_mul, le_div_iff₀ (w' i).2]
    have h1 := weighted_matrixEntry_le_rowSup u i j
    have h2 := WeightedC0.term_le_norm f j
    calc
      ‖matrixEntry u i j‖ * ‖f j‖ * (w' i).1
          = (‖matrixEntry u i j‖ * ((w' i).1 / (w j).1)) * (‖f j‖ * (w j).1) := by
            field_simp [(w j).2.ne']
      _ ≤ rowSup u i * ‖f‖ := mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (w j).2.le)
            (rowSup_nonneg u i)
  exact (le_div_iff₀ (w' i).2).mp hbd

lemma norm_le_of_forall_rowSup_le {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : J, rowSup u i ≤ C) : ‖u‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound u hC fun f => ?_
  refine (WeightedC0.norm_le_iff (mul_nonneg hC (norm_nonneg f))).mpr fun i => ?_
  exact (norm_apply_coord_mul_le_rowSup u f i).trans
    (mul_le_mul_of_nonneg_right (h i) (norm_nonneg f))

@[simp]
lemma truncProj_apply {I : Type*} {w : I → PosReal} (S : Finset I)
    (f : WeightedC0 p I w) (i : I) :
    (truncProj S f) i = @ite _ (i ∈ S) (Classical.propDecidable _) (f i) 0 := by
  change (@ite _ (i ∈ S) (Classical.propDecidable _) (1 : ℂ_[p]) 0) * f i = _
  by_cases h : i ∈ S <;> simp [h]

lemma norm_truncProj_le_one {I : Type*} {w : I → PosReal} (S : Finset I) :
    ‖truncProj (p := p) (w := w) S‖ ≤ 1 :=
  WeightedC0.norm_diagCLM_le _ 1 zero_le_one _

@[simp]
lemma matrixEntry_truncProj_comp {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (S : Finset J) (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) (j : I) :
    matrixEntry ((truncProj S).comp u) i j =
      @ite _ (i ∈ S) (Classical.propDecidable _) (matrixEntry u i j) 0 := by
  simp only [matrixEntry, ContinuousLinearMap.comp_apply, truncProj_apply]

lemma rowSup_truncProj_comp {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (S : Finset J) (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) :
    rowSup ((truncProj S).comp u) i =
      @ite _ (i ∈ S) (Classical.propDecidable _) (rowSup u i) 0 := by
  by_cases hi : i ∈ S
  · simp only [rowSup, matrixEntry_truncProj_comp, hi, ↓reduceIte]
  · simp only [hi, ↓reduceIte]
    refine le_antisymm ?_ (rowSup_nonneg _ i)
    refine (rowSup_le_iff le_rfl).mpr fun j => ?_
    simp [matrixEntry_truncProj_comp, hi]

lemma norm_sub_truncProj_comp_le {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (S : Finset J) (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ i : J, i ∉ S → rowSup u i ≤ ε) :
    ‖u - (truncProj S).comp u‖ ≤ ε := by
  refine norm_le_of_forall_rowSup_le hε fun i => (rowSup_le_iff hε).mpr fun j => ?_
  have hent : matrixEntry (u - (truncProj S).comp u) i j =
      @ite _ (i ∈ S) (Classical.propDecidable _) 0 (matrixEntry u i j) := by
    change u (WeightedC0.single j 1) i - ((truncProj S) (u (WeightedC0.single j 1))) i = _
    rw [truncProj_apply]
    by_cases hi : i ∈ S <;> simp [hi, matrixEntry]
  rw [hent]
  by_cases hi : i ∈ S
  · simp [hi, hε]
  · simp only [hi, ↓reduceIte]
    exact (weighted_matrixEntry_le_rowSup u i j).trans (h i hi)

lemma rowSup_zero {I J : Type*} {w : I → PosReal} {w' : J → PosReal} (i : J) :
    rowSup (0 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') i = 0 := by
  refine le_antisymm ((rowSup_le_iff le_rfl).mpr fun j => ?_) (rowSup_nonneg _ i)
  simp [matrixEntry]

lemma rowSup_add_le {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) :
    rowSup (u + v) i ≤ max (rowSup u i) (rowSup v i) := by
  refine (rowSup_le_iff (le_max_of_le_left (rowSup_nonneg u i))).mpr fun j => ?_
  have hent : matrixEntry (u + v) i j = matrixEntry u i j + matrixEntry v i j := rfl
  rw [hent]
  have hna := PadicComplex.isNonarchimedean p (matrixEntry u i j) (matrixEntry v i j)
  have hpos : 0 ≤ (w' i).1 / (w j).1 := div_nonneg (w' i).2.le (w j).2.le
  calc
    ‖matrixEntry u i j + matrixEntry v i j‖ * ((w' i).1 / (w j).1)
        ≤ max ‖matrixEntry u i j‖ ‖matrixEntry v i j‖ * ((w' i).1 / (w j).1) :=
          mul_le_mul_of_nonneg_right hna hpos
    _ = max (‖matrixEntry u i j‖ * ((w' i).1 / (w j).1))
            (‖matrixEntry v i j‖ * ((w' i).1 / (w j).1)) := max_mul_of_nonneg _ _ hpos
    _ ≤ max (rowSup u i) (rowSup v i) :=
          max_le_max (weighted_matrixEntry_le_rowSup u i j)
            (weighted_matrixEntry_le_rowSup v i j)

lemma rowSup_smul {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (c : ℂ_[p]) (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) :
    rowSup (c • u) i = ‖c‖ * rowSup u i := by
  refine le_antisymm ?_ ?_
  · refine (rowSup_le_iff (mul_nonneg (norm_nonneg c) (rowSup_nonneg u i))).mpr fun j => ?_
    have hent : matrixEntry (c • u) i j = c * matrixEntry u i j := rfl
    rw [hent, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (weighted_matrixEntry_le_rowSup u i j) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, rowSup_nonneg]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hcpos]
      refine (rowSup_le_iff (div_nonneg (rowSup_nonneg _ i) hcpos.le)).mpr fun j => ?_
      rw [le_div_iff₀' hcpos]
      have h := weighted_matrixEntry_le_rowSup (c • u) i j
      have hent : matrixEntry (c • u) i j = c * matrixEntry u i j := rfl
      rw [hent, norm_mul, mul_assoc] at h
      exact h

lemma rowSup_neg {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : J) :
    rowSup (-u) i = rowSup u i := by
  have h := rowSup_smul (-1 : ℂ_[p]) u i
  simpa using h

lemma rowSup_comp_le_right {I J K : Type*} {w : I → PosReal} {w' : J → PosReal}
    {w'' : K → PosReal}
    (u : WeightedC0 p J w' →L[ℂ_[p]] WeightedC0 p K w'')
    (v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') (i : K) :
    rowSup (u.comp v) i ≤ rowSup u i * ‖v‖ := by
  refine (rowSup_le_iff (mul_nonneg (rowSup_nonneg u i) (norm_nonneg v))).mpr fun k => ?_
  have h1 := norm_apply_coord_mul_le_rowSup u (v (WeightedC0.single (w := w) k 1)) i
  have h2 : ‖v (WeightedC0.single (w := w) k 1)‖ ≤ ‖v‖ * (w k).1 := by
    calc ‖v (WeightedC0.single (w := w) k 1)‖
        ≤ ‖v‖ * ‖WeightedC0.single (p := p) (w := w) k 1‖ := v.le_opNorm _
      _ = ‖v‖ * (w k).1 := by rw [WeightedC0.norm_single, norm_one, one_mul]
  have hle : ‖matrixEntry (u.comp v) i k‖ * (w'' i).1 ≤ rowSup u i * (‖v‖ * (w k).1) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (rowSup_nonneg u i))
  rw [mul_div_assoc', div_le_iff₀ (w k).2]
  exact hle.trans_eq (by ring)

lemma IsNuclear.of_tendsto_row_bound {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} {b : J → ℝ}
    (hb_nn : ∀ i, 0 ≤ b i)
    (hb : ∀ i j, ‖matrixEntry u i j‖ * ((w' i).1 / (w j).1) ≤ b i)
    (ht : Tendsto b cofinite (nhds 0)) : IsNuclear u :=
  squeeze_zero (rowSup_nonneg u) (fun i => (rowSup_le_iff (hb_nn i)).mpr (hb i)) ht

lemma IsNuclear.zero {I J : Type*} {w : I → PosReal} {w' : J → PosReal} :
    IsNuclear (0 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') := by
  change Tendsto (rowSup 0) cofinite (nhds 0)
  have heq : rowSup (0 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') = fun _ => 0 :=
    funext rowSup_zero
  rw [heq]
  exact tendsto_const_nhds

lemma IsNuclear.add {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} (hu : IsNuclear u) (hv : IsNuclear v) :
    IsNuclear (u + v) := by
  refine squeeze_zero (rowSup_nonneg _) (fun i =>
    (rowSup_add_le u v i).trans (max_le (le_add_of_nonneg_right (rowSup_nonneg v i))
      (le_add_of_nonneg_left (rowSup_nonneg u i)))) ?_
  simpa only [add_zero] using Filter.Tendsto.add hu hv

lemma IsNuclear.smul {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (c : ℂ_[p]) {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} (hu : IsNuclear u) :
    IsNuclear (c • u) := by
  change Tendsto (rowSup (c • u)) cofinite (nhds 0)
  have heq : rowSup (c • u) = fun i => ‖c‖ * rowSup u i := funext (rowSup_smul c u)
  rw [heq]
  simpa only [mul_zero] using hu.const_mul ‖c‖

lemma IsNuclear.neg {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} (hu : IsNuclear u) :
    IsNuclear (-u) := by
  change Tendsto (rowSup (-u)) cofinite (nhds 0)
  have heq : rowSup (-u) = rowSup u := funext (rowSup_neg u)
  rw [heq]
  exact hu

lemma IsNuclear.sub {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} (hu : IsNuclear u) (hv : IsNuclear v) :
    IsNuclear (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

lemma IsNuclear.of_truncProj_comp {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (S : Finset J) (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') :
    IsNuclear ((truncProj S).comp u) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with i hi
  have hni : i ∉ S := hi
  rw [rowSup_truncProj_comp, ite_eq_right hni]

lemma IsNuclear.of_finite {I J : Type*} [Finite J] {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') : IsNuclear u := by
  change Tendsto (rowSup u) cofinite (nhds 0)
  have hbot : (cofinite : Filter J) = ⊥ := Filter.cofinite_eq_bot_iff.mpr inferInstance
  rw [hbot]
  exact tendsto_bot

lemma IsNuclear.comp_right {I J K : Type*} {w : I → PosReal} {w' : J → PosReal}
    {w'' : K → PosReal} {u : WeightedC0 p J w' →L[ℂ_[p]] WeightedC0 p K w''}
    (hu : IsNuclear u) (v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') :
    IsNuclear (u.comp v) :=
  squeeze_zero (rowSup_nonneg _) (rowSup_comp_le_right u v)
    (by simpa only [zero_mul] using hu.mul_const ‖v‖)

lemma IsNuclear.comp_left {I J K : Type*} {w : I → PosReal} {w' : J → PosReal}
    {w'' : K → PosReal} (v : WeightedC0 p J w' →L[ℂ_[p]] WeightedC0 p K w'')
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} (hu : IsNuclear u) :
    IsNuclear (v.comp u) := by
  classical
  rw [IsNuclear, Metric.tendsto_nhds]
  intro ε hε
  have hv1 : 0 < ‖v‖ + 1 := by linarith [norm_nonneg v]
  let δ : ℝ := ε / (2 * (‖v‖ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hF_fin : { j : J | δ ≤ rowSup u j }.Finite := by
    have hcompl : { j : J | δ ≤ rowSup u j } = { j : J | rowSup u j < δ }ᶜ := by
      ext j; simp [not_lt]
    rw [hcompl]; exact hu (Iio_mem_nhds hδ)
  let F : Finset J := hF_fin.toFinset
  have hS_each : ∀ j ∈ F,
      { i : K | ε / 2 ≤
        ‖matrixEntry v i j‖ * ((w'' i).1 / (w' j).1) * (‖u‖ + 1) }.Finite := by
    intro j _
    have hpos : 0 < (ε / 2) * (w' j).1 / (‖u‖ + 1) :=
      div_pos (mul_pos (half_pos hε) (w' j).2) (by linarith [norm_nonneg u])
    refine (WeightedC0.finite_ge_of_tendsto_zero (v (WeightedC0.single (w := w') j 1)) hpos).subset
      ?_
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi ⊢
    rw [div_le_iff₀ (by linarith [norm_nonneg u] : 0 < ‖u‖ + 1)]
    have hmul := mul_le_mul_of_nonneg_right hi (w' j).2.le
    calc
      ε / 2 * (w' j).1 ≤
          ‖matrixEntry v i j‖ * ((w'' i).1 / (w' j).1) * (‖u‖ + 1) * (w' j).1 := hmul
      _ = ‖(v (WeightedC0.single (w := w') j 1)) i‖ * (w'' i).1 * (‖u‖ + 1) := by
            rw [matrixEntry]; field_simp [(w' j).2.ne']
  let S : Set K := ⋃ j ∈ F,
    { i : K | ε / 2 ≤ ‖matrixEntry v i j‖ * ((w'' i).1 / (w' j).1) * (‖u‖ + 1) }
  have hS_fin : S.Finite := F.finite_toSet.biUnion hS_each
  filter_upwards [hS_fin.compl_mem_cofinite] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (rowSup_nonneg _ i)]
  have hle : rowSup (v.comp u) i ≤ ε / 2 := by
    refine (rowSup_le_iff (half_pos hε).le).mpr fun k => ?_
    rw [matrixEntry_comp, mul_div_assoc', div_le_iff₀ (w k).2]
    have htsum : ‖∑' j : J, matrixEntry v i j * matrixEntry u j k‖ ≤
        (ε / 2) * (w k).1 / (w'' i).1 := by
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
        (div_nonneg (mul_nonneg (half_pos hε).le (w k).2.le) (w'' i).2.le) fun j => ?_
      rw [norm_mul, le_div_iff₀ (w'' i).2]
      have hrew : ‖matrixEntry v i j‖ * ‖matrixEntry u j k‖ * (w'' i).1 =
          (‖matrixEntry v i j‖ * ((w'' i).1 / (w' j).1)) *
            (‖matrixEntry u j k‖ * ((w' j).1 / (w k).1)) * (w k).1 := by
        field_simp [(w' j).2.ne', (w k).2.ne']
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ (w k).2.le
      by_cases hj : j ∈ F
      · have hnot : ¬ (ε / 2 ≤
            ‖matrixEntry v i j‖ * ((w'' i).1 / (w' j).1) * (‖u‖ + 1)) := by
          intro hge; exact hi (Set.mem_biUnion hj hge)
        have hlt := lt_of_not_ge hnot
        have hu1 : ‖matrixEntry u j k‖ * ((w' j).1 / (w k).1) ≤ ‖u‖ + 1 :=
          (weighted_matrixEntry_le_norm u j k).trans (by linarith)
        calc
          (‖matrixEntry v i j‖ * ((w'' i).1 / (w' j).1)) *
              (‖matrixEntry u j k‖ * ((w' j).1 / (w k).1))
              ≤ (‖matrixEntry v i j‖ * ((w'' i).1 / (w' j).1)) * (‖u‖ + 1) :=
                mul_le_mul_of_nonneg_left hu1 (mul_nonneg (norm_nonneg _)
                  (div_nonneg (w'' i).2.le (w' j).2.le))
          _ ≤ ε / 2 := hlt.le
      · have hlt : rowSup u j < δ :=
          lt_of_not_ge fun hge => hj (hF_fin.mem_toFinset.mpr hge)
        have hv_le : ‖matrixEntry v i j‖ * ((w'' i).1 / (w' j).1) ≤ ‖v‖ + 1 :=
          (weighted_matrixEntry_le_norm v i j).trans (by linarith)
        have hu_le : ‖matrixEntry u j k‖ * ((w' j).1 / (w k).1) ≤ δ :=
          (weighted_matrixEntry_le_rowSup u j k).trans hlt.le
        calc
          (‖matrixEntry v i j‖ * ((w'' i).1 / (w' j).1)) *
              (‖matrixEntry u j k‖ * ((w' j).1 / (w k).1))
              ≤ (‖v‖ + 1) * δ :=
                mul_le_mul hv_le hu_le (mul_nonneg (norm_nonneg _)
                  (div_nonneg (w' j).2.le (w k).2.le)) hv1.le
          _ = ε / 2 := by simp only [δ]; field_simp [hv1.ne']
    exact (le_div_iff₀ (w'' i).2).mp htsum
  exact hle.trans_lt (half_lt_self hε)

lemma IsNuclear.pow {I : Type*} {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u)
    {k : ℕ} (hk : 1 ≤ k) : IsNuclear (u ^ k) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [pow_succ']
    exact hu.comp_right (u ^ k)

lemma IsNuclear.exists_finset_rowSup_le {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} (hu : IsNuclear u)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset J, ∀ i : J, i ∉ F → rowSup u i ≤ δ := by
  classical
  have hfin : { i : J | δ ≤ rowSup u i }.Finite := by
    have hcompl : { i : J | δ ≤ rowSup u i } = { i : J | rowSup u i < δ }ᶜ := by
      ext i; simp [not_lt]
    rw [hcompl]; exact hu (Iio_mem_nhds hδ)
  refine ⟨hfin.toFinset, fun i hi => ?_⟩
  exact (lt_of_not_ge fun hge => hi (hfin.mem_toFinset.mpr hge)).le

def weightInclusionCLM {I : Type*} {w₁ w₂ : I → PosReal} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ i : I, (w₁ i).1 ≤ C * (w₂ i).1) :
    WeightedC0 p I w₂ →L[ℂ_[p]] WeightedC0 p I w₁ :=
  let L : WeightedC0 p I w₂ →ₗ[ℂ_[p]] WeightedC0 p I w₁ :=
    { toFun := fun f =>
        { toFun := f.toFun
          tendsto_zero := by
            have ht : Tendsto (fun i : I => C * (‖f.toFun i‖ * (w₂ i).1)) cofinite (nhds 0) := by
              simpa only [mul_zero] using f.tendsto_zero.const_mul C
            refine squeeze_zero (fun i => mul_nonneg (norm_nonneg _) (w₁ i).2.le) (fun i => ?_) ht
            calc
              ‖f.toFun i‖ * (w₁ i).1 ≤ ‖f.toFun i‖ * (C * (w₂ i).1) :=
                mul_le_mul_of_nonneg_left (hle i) (norm_nonneg _)
              _ = C * (‖f.toFun i‖ * (w₂ i).1) := by ring }
      map_add' := fun _ _ => WeightedC0.ext fun _ => rfl
      map_smul' := fun _ _ => WeightedC0.ext fun _ => rfl }
  L.mkContinuous C fun f =>
    (WeightedC0.norm_le_iff (mul_nonneg hC (norm_nonneg f))).mpr fun i => by
      change ‖f i‖ * (w₁ i).1 ≤ C * ‖f‖
      calc
        ‖f i‖ * (w₁ i).1 ≤ ‖f i‖ * (C * (w₂ i).1) :=
          mul_le_mul_of_nonneg_left (hle i) (norm_nonneg _)
        _ = C * (‖f i‖ * (w₂ i).1) := by ring
        _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_left (WeightedC0.term_le_norm f i) hC

@[simp]
lemma weightInclusionCLM_apply {I : Type*} {w₁ w₂ : I → PosReal} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ i : I, (w₁ i).1 ≤ C * (w₂ i).1) (f : WeightedC0 p I w₂) (i : I) :
    weightInclusionCLM hC hle f i = f i := rfl

lemma isNuclear_weightInclusionCLM {I : Type*} {w₁ w₂ : I → PosReal} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ i : I, (w₁ i).1 ≤ C * (w₂ i).1)
    (ht : Tendsto (fun i : I => (w₁ i).1 / (w₂ i).1) cofinite (nhds 0)) :
    IsNuclear (weightInclusionCLM (p := p) hC hle) := by
  refine IsNuclear.of_tendsto_row_bound (fun i => div_nonneg (w₁ i).2.le (w₂ i).2.le) ?_ ht
  intro i j
  rw [matrixEntry, weightInclusionCLM_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [WeightedC0.single_apply_ne h, norm_zero, zero_mul]
    exact div_nonneg (w₁ i).2.le (w₂ i).2.le

end NuclearBasic

section NuclearTrace

variable {p : ℕ} [Fact p.Prime]

lemma IsNuclear.summable_diag {I : Type*} {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u) :
    Summable fun i : I => matrixEntry u i i := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_matrixEntry_diag_le_rowSup u) hu

@[simp]
lemma nuclearTrace_zero {I : Type*} {w : I → PosReal} :
    nuclearTrace (0 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) = 0 := by
  simp [nuclearTrace, matrixEntry]

lemma nuclearTrace_add {I : Type*} {w : I → PosReal}
    {u v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u) (hv : IsNuclear v) :
    nuclearTrace (u + v) = nuclearTrace u + nuclearTrace v :=
  hu.summable_diag.tsum_add hv.summable_diag

lemma nuclearTrace_smul {I : Type*} {w : I → PosReal}
    (c : ℂ_[p]) (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) :
    nuclearTrace (c • u) = c * nuclearTrace u := by
  simp only [nuclearTrace, matrixEntry, FunLike.coe_smul, Pi.smul_apply,
    WeightedC0.smul_apply, tsum_mul_left]

lemma nuclearTrace_sub {I : Type*} {w : I → PosReal}
    {u v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u) (hv : IsNuclear v) :
    nuclearTrace (u - v) = nuclearTrace u - nuclearTrace v :=
  hu.summable_diag.tsum_sub hv.summable_diag

lemma norm_nuclearTrace_le {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) :
    ‖nuclearTrace u‖ ≤ ‖u‖ :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg u)
    (norm_matrixEntry_diag_le_norm u)

lemma nuclearTrace_truncProj_comp {I : Type*} {w : I → PosReal} (S : Finset I)
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) :
    nuclearTrace ((truncProj S).comp u) = Matrix.trace (principalMatrix u S) := by
  rw [nuclearTrace, Matrix.trace]
  have hsupp : ∀ i : I, i ∉ S → matrixEntry ((truncProj S).comp u) i i = 0 := fun i hi => by
    rw [matrixEntry_truncProj_comp, ite_eq_right hi]
  rw [tsum_eq_sum hsupp, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matrixEntry_truncProj_comp, ite_eq_left i.2]
  rfl

lemma matrixEntry_truncProj_comp_pow {I : Type*} [DecidableEq I] {w : I → PosReal} (S : Finset I)
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) :
    ∀ k : ℕ, 1 ≤ k →
      (∀ i : I, i ∉ S → ∀ j : I, matrixEntry (((truncProj S).comp u) ^ k) i j = 0) ∧
      (∀ (i j : S), matrixEntry (((truncProj S).comp u) ^ k) i.1 j.1 =
        ((principalMatrix u S) ^ k) i j) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [pow_one, pow_one]
      refine ⟨fun i hi j => by rw [matrixEntry_truncProj_comp, ite_eq_right hi], fun i j => ?_⟩
      rw [matrixEntry_truncProj_comp, ite_eq_left i.2]; rfl
    | succ m =>
      obtain ⟨hzero, hmat⟩ := ih (Nat.succ_le_succ (Nat.zero_le m))
      have hpow : ((truncProj S).comp u) ^ (m + 2) =
          ((truncProj S).comp u).comp (((truncProj S).comp u) ^ (m + 1)) := by
        rw [pow_succ']; rfl
      refine ⟨fun i hi j => ?_, fun i j => ?_⟩
      · rw [hpow, matrixEntry_comp]
        have h0 : ∀ r : I, matrixEntry ((truncProj S).comp u) i r *
            matrixEntry (((truncProj S).comp u) ^ (m + 1)) r j = 0 := fun r => by
          rw [matrixEntry_truncProj_comp, ite_eq_right hi, zero_mul]
        simp_rw [h0]
        exact tsum_zero
      · rw [hpow, matrixEntry_comp, pow_succ' (principalMatrix u S), Matrix.mul_apply]
        have hsupp : ∀ r : I, r ∉ S →
            matrixEntry ((truncProj S).comp u) i.1 r *
              matrixEntry (((truncProj S).comp u) ^ (m + 1)) r j.1 = 0 := fun r hr => by
          rw [hzero r hr j.1, mul_zero]
        rw [tsum_eq_sum hsupp, ← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [matrixEntry_truncProj_comp, ite_eq_left i.2, hmat r j]
        rfl

lemma nuclearTrace_truncProj_comp_pow {I : Type*} [DecidableEq I] {w : I → PosReal} (S : Finset I)
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) {k : ℕ} (hk : 1 ≤ k) :
    nuclearTrace (((truncProj S).comp u) ^ k) = Matrix.trace ((principalMatrix u S) ^ k) := by
  obtain ⟨hzero, hmat⟩ := matrixEntry_truncProj_comp_pow S u k hk
  rw [nuclearTrace, Matrix.trace]
  rw [tsum_eq_sum (fun i hi => hzero i hi i), ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun i _ => hmat i i

private lemma summable_nuclearTrace_prod {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} (hu : IsNuclear u)
    (v : WeightedC0 p J w' →L[ℂ_[p]] WeightedC0 p I w) :
    Summable fun q : J × I => matrixEntry u q.1 q.2 * matrixEntry v q.2 q.1 := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  have hv1 : 0 < ‖v‖ + 1 := by linarith [norm_nonneg v]
  let δ : ℝ := ε / (‖v‖ + 1)
  have hδ : 0 < δ := div_pos hε hv1
  have hF_fin : { i : J | δ ≤ rowSup u i }.Finite := by
    have hcompl : { i : J | δ ≤ rowSup u i } = { i : J | rowSup u i < δ }ᶜ := by
      ext i; simp [not_lt]
    rw [hcompl]; exact hu (Iio_mem_nhds hδ)
  let F : Finset J := hF_fin.toFinset
  have hS_each : ∀ i ∈ F,
      { j : I | ε ≤ ‖matrixEntry u i j * matrixEntry v j i‖ }.Finite := by
    intro i _
    have hpos : 0 < ε * (w' i).1 / (‖u‖ + 1) :=
      div_pos (mul_pos hε (w' i).2) (by linarith [norm_nonneg u])
    refine (WeightedC0.finite_ge_of_tendsto_zero
      (v (WeightedC0.single (w := w') i 1)) hpos).subset ?_
    intro j hj
    simp only [Set.mem_ofPred_eq, norm_mul] at hj ⊢
    rw [div_le_iff₀ (by linarith [norm_nonneg u] : 0 < ‖u‖ + 1)]
    have hrew : ‖matrixEntry u i j‖ * ‖matrixEntry v j i‖ * (w' i).1 =
        (‖matrixEntry u i j‖ * ((w' i).1 / (w j).1)) *
          (‖(v (WeightedC0.single (w := w') i 1)) j‖ * (w j).1) := by
      have hv_ent : matrixEntry v j i = (v (WeightedC0.single (w := w') i 1)) j := rfl
      rw [hv_ent]
      field_simp [(w j).2.ne']
    calc
      ε * (w' i).1 ≤ ‖matrixEntry u i j‖ * ‖matrixEntry v j i‖ * (w' i).1 :=
        mul_le_mul_of_nonneg_right hj (w' i).2.le
      _ = (‖matrixEntry u i j‖ * ((w' i).1 / (w j).1)) *
            (‖(v (WeightedC0.single (w := w') i 1)) j‖ * (w j).1) := hrew
      _ ≤ (‖u‖ + 1) * (‖(v (WeightedC0.single (w := w') i 1)) j‖ * (w j).1) :=
            mul_le_mul_of_nonneg_right ((weighted_matrixEntry_le_norm u i j).trans (by linarith))
              (mul_nonneg (norm_nonneg _) (w j).2.le)
      _ = ‖(v (WeightedC0.single (w := w') i 1)) j‖ * (w j).1 * (‖u‖ + 1) := mul_comm _ _
  let B : Set (J × I) := ⋃ i ∈ F,
    ({i} : Set J) ×ˢ { j : I | ε ≤ ‖matrixEntry u i j * matrixEntry v j i‖ }
  have hB_fin : B.Finite :=
    F.finite_toSet.biUnion fun i hi => (Set.finite_singleton i).prod (hS_each i hi)
  filter_upwards [hB_fin.compl_mem_cofinite] with q hq
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_cases hi : q.1 ∈ F
  · refine lt_of_not_ge fun hge => hq (Set.mem_biUnion hi ⟨rfl, hge⟩)
  · have hlt : rowSup u q.1 < δ :=
      lt_of_not_ge fun hge => hi (hF_fin.mem_toFinset.mpr hge)
    have hrew : ‖matrixEntry u q.1 q.2 * matrixEntry v q.2 q.1‖ =
        (‖matrixEntry u q.1 q.2‖ * ((w' q.1).1 / (w q.2).1)) *
        (‖matrixEntry v q.2 q.1‖ * ((w q.2).1 / (w' q.1).1)) := by
      rw [norm_mul]; field_simp [(w q.2).2.ne', (w' q.1).2.ne']
    rw [hrew]
    calc
      (‖matrixEntry u q.1 q.2‖ * ((w' q.1).1 / (w q.2).1)) *
          (‖matrixEntry v q.2 q.1‖ * ((w q.2).1 / (w' q.1).1))
          ≤ rowSup u q.1 * (‖v‖ + 1) :=
            mul_le_mul (weighted_matrixEntry_le_rowSup u q.1 q.2)
              ((weighted_matrixEntry_le_norm v q.2 q.1).trans (by linarith))
              (mul_nonneg (norm_nonneg _) (div_nonneg (w q.2).2.le (w' q.1).2.le))
              (rowSup_nonneg u q.1)
      _ < δ * (‖v‖ + 1) := mul_lt_mul_of_pos_right hlt hv1
      _ = ε := div_mul_cancel₀ ε hv1.ne'

theorem nuclearTrace_comp_comm {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} (hu : IsNuclear u)
    (v : WeightedC0 p J w' →L[ℂ_[p]] WeightedC0 p I w) :
    nuclearTrace (u.comp v) = nuclearTrace (v.comp u) := by
  let F : J → I → ℂ_[p] := fun j i => matrixEntry u j i * matrixEntry v i j
  have hf : Summable (Function.uncurry F) := summable_nuclearTrace_prod hu v
  have h1 : ∀ j : J, Summable (F j) := fun j =>
    hf.comp_injective (i := fun i : I => (j, i)) fun _ _ h => (Prod.mk.inj h).2
  have h2 : ∀ i : I, Summable (fun j : J => F j i) := fun i =>
    hf.comp_injective (i := fun j : J => (j, i)) fun _ _ h => (Prod.mk.inj h).1
  have hL : nuclearTrace (u.comp v) = ∑' j : J, ∑' i : I, F j i := by
    rw [nuclearTrace_def]
    congr 1; funext j
    exact matrixEntry_comp u v j j
  have hR : nuclearTrace (v.comp u) = ∑' i : I, ∑' j : J, F j i := by
    rw [nuclearTrace_def]
    congr 1; funext i
    rw [matrixEntry_comp v u i i]
    congr 1; funext j
    exact mul_comm _ _
  exact hL.trans ((Summable.tsum_comm' hf h1 h2).symm.trans hR.symm)

theorem nuclearTrace_homotopy_eq {M : ℕ}
    {I : ℕ → Type*} {w : ∀ r : ℕ, I r → PosReal}
    (d : ∀ r : ℕ, WeightedC0 p (I r) (w r) →L[ℂ_[p]] WeightedC0 p (I (r + 1)) (w (r + 1)))
    (s : ∀ r : ℕ, WeightedC0 p (I (r + 1)) (w (r + 1)) →L[ℂ_[p]] WeightedC0 p (I r) (w r))
    (π : WeightedC0 p (I (M + 1)) (w (M + 1)) →L[ℂ_[p]] WeightedC0 p (I (M + 1)) (w (M + 1)))
    (u : ∀ r : ℕ, WeightedC0 p (I r) (w r) →L[ℂ_[p]] WeightedC0 p (I r) (w r))
    (hu : ∀ r ≤ M + 1, IsNuclear (u r))
    (hcomm : ∀ r ≤ M, (u (r + 1)).comp (d r) = (d r).comp (u r))
    (h0 : (s 0).comp (d 0) = ContinuousLinearMap.id ℂ_[p] _)
    (hmid : ∀ r < M,
      (d r).comp (s r) + (s (r + 1)).comp (d (r + 1)) = ContinuousLinearMap.id ℂ_[p] _)
    (htop : (d M).comp (s M) = ContinuousLinearMap.id ℂ_[p] _ - π) :
    ∑ r ∈ Finset.range (M + 2), (-1 : ℂ_[p]) ^ r * nuclearTrace (u r) =
      (-1 : ℂ_[p]) ^ (M + 1) * nuclearTrace (π.comp (u (M + 1))) := by
  let t : ℕ → ℂ_[p] := fun r => nuclearTrace (((s r).comp (d r)).comp (u r))
  have ht_shift : ∀ r ≤ M,
      nuclearTrace (((d r).comp (s r)).comp (u (r + 1))) = t r := by
    intro r hr
    have h1 : ((d r).comp (s r)).comp (u (r + 1)) = (d r).comp ((s r).comp (u (r + 1))) := rfl
    rw [h1, ← nuclearTrace_comp_comm ((hu (r + 1) (Nat.succ_le_succ hr)).comp_left (s r)) (d r)]
    have h2 : ((s r).comp (u (r + 1))).comp (d r) = (s r).comp ((u (r + 1)).comp (d r)) := rfl
    rw [h2, hcomm r hr]
    rfl
  have htr0 : nuclearTrace (u 0) = t 0 := by
    have hcomp : u 0 = ((s 0).comp (d 0)).comp (u 0) := by
      rw [h0, ContinuousLinearMap.id_comp]
    rw [hcomp]
  have htr_mid : ∀ r < M, nuclearTrace (u (r + 1)) = t r + t (r + 1) := by
    intro r hr
    have hid := hmid r hr
    have hcomp : u (r + 1) =
        ((d r).comp (s r)).comp (u (r + 1)) +
        ((s (r + 1)).comp (d (r + 1))).comp (u (r + 1)) := by
      have := congrArg (fun f => f.comp (u (r + 1))) hid
      simpa only [ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp] using this.symm
    have hu' : IsNuclear (u (r + 1)) := hu (r + 1) (Nat.succ_le_succ hr.le)
    rw [hcomp, nuclearTrace_add (hu'.comp_left _) (hu'.comp_left _), ht_shift r hr.le]
  have htr_top : nuclearTrace (u (M + 1)) = t M + nuclearTrace (π.comp (u (M + 1))) := by
    have hcomp : u (M + 1) =
        ((d M).comp (s M)).comp (u (M + 1)) + π.comp (u (M + 1)) := by
      have := congrArg (fun f => f.comp (u (M + 1))) htop
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp] at this
      rw [this, sub_add_cancel]
    have hu' : IsNuclear (u (M + 1)) := hu (M + 1) le_rfl
    conv_lhs => rw [hcomp]
    rw [nuclearTrace_add (hu'.comp_left _) (hu'.comp_left _), ht_shift M le_rfl]
  rw [Finset.sum_range_succ, Finset.sum_range_succ', htr_top, htr0]
  have hsum_mid :
      (∑ r ∈ Finset.range M, (-1 : ℂ_[p]) ^ (r + 1) * nuclearTrace (u (r + 1))) =
      ∑ r ∈ Finset.range M,
        ((-1 : ℂ_[p]) ^ (r + 1) * t r + (-1 : ℂ_[p]) ^ (r + 1) * t (r + 1)) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [htr_mid r (Finset.mem_range.mp hr), mul_add]
  rw [hsum_mid, Finset.sum_add_distrib]
  have htel : ∀ k : ℕ,
      (∑ r ∈ Finset.range k, (-1 : ℂ_[p]) ^ (r + 1) * t r) +
      (∑ r ∈ Finset.range k, (-1 : ℂ_[p]) ^ (r + 1) * t (r + 1)) +
      (-1 : ℂ_[p]) ^ 0 * t 0 = (-1 : ℂ_[p]) ^ k * t k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hstep : (-1 : ℂ_[p]) ^ k * t k + (-1 : ℂ_[p]) ^ (k + 1) * t k = 0 := by
        rw [pow_succ]; ring
      calc
        ((∑ r ∈ Finset.range k, (-1 : ℂ_[p]) ^ (r + 1) * t r) +
            (-1 : ℂ_[p]) ^ (k + 1) * t k) +
          ((∑ r ∈ Finset.range k, (-1 : ℂ_[p]) ^ (r + 1) * t (r + 1)) +
            (-1 : ℂ_[p]) ^ (k + 1) * t (k + 1)) + (-1 : ℂ_[p]) ^ 0 * t 0
            = ((∑ r ∈ Finset.range k, (-1 : ℂ_[p]) ^ (r + 1) * t r) +
              (∑ r ∈ Finset.range k, (-1 : ℂ_[p]) ^ (r + 1) * t (r + 1)) +
              (-1 : ℂ_[p]) ^ 0 * t 0) +
              (-1 : ℂ_[p]) ^ (k + 1) * t k + (-1 : ℂ_[p]) ^ (k + 1) * t (k + 1) := by ring
        _ = ((-1 : ℂ_[p]) ^ k * t k + (-1 : ℂ_[p]) ^ (k + 1) * t k) +
              (-1 : ℂ_[p]) ^ (k + 1) * t (k + 1) := by rw [ih]
        _ = (-1 : ℂ_[p]) ^ (k + 1) * t (k + 1) := by rw [hstep, zero_add]
  rw [htel M, mul_add]
  have hlast : (-1 : ℂ_[p]) ^ M * t M + (-1 : ℂ_[p]) ^ (M + 1) * t M = 0 := by
    rw [pow_succ]; ring
  rw [← add_assoc, hlast, zero_add]

end NuclearTrace

end GammaDwork

end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.FredholmDet
section
-- Adapted from Deligne1977HyperKloostermanKl3PrimeBound/FredholmDet by @yanshaokai 63445203fd.

/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/FredholmDet.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace GammaDwork

open scoped BigOperators Matrix
open Filter Topology

section FredholmDefs

def fredholmCoeff {p : ℕ} [Fact p.Prime] {I : Type*} [DecidableEq I] {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (m : ℕ) : ℂ_[p] :=
  (-1 : ℂ_[p]) ^ m * ∑' S : { S : Finset I // S.card = m }, (principalMatrix u S.1).det

def fredholmDet {p : ℕ} [Fact p.Prime] {I : Type*} [DecidableEq I] {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) : PowerSeries ℂ_[p] :=
  PowerSeries.mk (fredholmCoeff u)

def evalEntire {p : ℕ} [Fact p.Prime] (g : ℕ → ℂ_[p]) (z : ℂ_[p]) : ℂ_[p] :=
  ∑' n : ℕ, g n * z ^ n

lemma fredholmCoeff_def {p : ℕ} [Fact p.Prime] {I : Type*} [DecidableEq I] {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (m : ℕ) :
    fredholmCoeff u m =
      (-1 : ℂ_[p]) ^ m * ∑' S : { S : Finset I // S.card = m }, (principalMatrix u S.1).det :=
  rfl

@[simp]
lemma coeff_fredholmDet {p : ℕ} [Fact p.Prime] {I : Type*} [DecidableEq I] {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (m : ℕ) :
    PowerSeries.coeff m (fredholmDet u) = fredholmCoeff u m :=
  PowerSeries.coeff_mk m _

lemma evalEntire_def {p : ℕ} [Fact p.Prime] (g : ℕ → ℂ_[p]) (z : ℂ_[p]) :
    evalEntire g z = ∑' n : ℕ, g n * z ^ n :=
  rfl

end FredholmDefs

section FiniteMatrixHelpers

lemma det_one_sub_smul_eq_sum_minors {K : Type*} [CommRing K] {α : Type*}
    [Fintype α] [DecidableEq α] (M : Matrix α α K) (z : K) :
    (1 - z • M).det =
      ∑ S : Finset α, (-z) ^ S.card *
        (M.submatrix (Subtype.val : S → α) Subtype.val).det := by
  rw [Matrix.det_apply']
  have hexp : ∀ σ : Equiv.Perm α,
      ∏ i : α, (1 - z • M) (σ i) i =
        ∑ S : Finset α, (∏ i ∈ S, ((-z) * M (σ i) i)) *
          (∏ i ∈ Finset.univ \ S, if σ i = i then (1 : K) else 0) := by
    intro σ
    have hpt : ∀ i : α,
        (1 - z • M) (σ i) i = (-z) * M (σ i) i + if σ i = i then (1 : K) else 0 := by
      intro i
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    simp_rw [hpt]
    rw [Finset.prod_add, Finset.powerset_univ]
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Matrix.det_apply', Finset.mul_sum]
  have hprod_compl : ∀ σ : Equiv.Perm α,
      (∏ i ∈ Finset.univ \ S, if σ i = i then (1 : K) else 0) =
        if ∀ i : α, i ∉ S → σ i = i then 1 else 0 := by
    intro σ
    split_ifs with hfix
    · exact Finset.prod_eq_one fun i hi => by
        rw [ite_eq_left (hfix i (Finset.mem_sdiff.mp hi).2)]
    · push Not at hfix
      obtain ⟨i, hiS, hne⟩ := hfix
      refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩) ?_
      rw [ite_eq_right hne]
  simp_rw [hprod_compl, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun (τ : Equiv.Perm S) _ => Equiv.Perm.ofSubtype τ) ?_ ?_ ?_ ?_).symm
  · intro τ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    exact Equiv.Perm.ofSubtype_apply_of_not_mem τ hi
  · intro τ₁ _ τ₂ _ heq
    ext x
    have hx := Equiv.Perm.congr_fun heq x.1
    simpa only [Equiv.Perm.ofSubtype_apply_of_mem _ x.2] using hx
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hsupp : (σ.support : Set α) ⊆ Set.ofPred (fun x => x ∈ S) := by
      intro x hx
      rw [Finset.mem_coe, Equiv.Perm.mem_support] at hx
      by_contra hnot
      exact hx (hσ x hnot)
    obtain ⟨τ, hτ⟩ := Equiv.Perm.mem_range_ofSubtype_iff.mpr hsupp
    exact ⟨τ, Finset.mem_univ τ, hτ⟩
  · intro τ _
    rw [Equiv.Perm.sign_ofSubtype]
    have hprod : (∏ i ∈ S, (-z) * M (Equiv.Perm.ofSubtype τ i) i) =
        (-z) ^ S.card * ∏ i : S, M (τ i).1 i.1 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_coe_sort S]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Equiv.Perm.ofSubtype_apply_of_mem τ i.2]
    rw [hprod]
    change (-z) ^ S.card * ((Equiv.Perm.sign τ : ℤ) * ∏ i : S, M (τ i).1 i.1) = _
    ring

lemma derivative_prod {K : Type*} [CommRing K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → PowerSeries K) :
    PowerSeries.derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, PowerSeries.derivative (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    rw [mul_comm (∏ i ∈ s, f i) (PowerSeries.derivative (f a))]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

lemma derivative_matrix_det {K : Type*} [CommRing K] {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α (PowerSeries K)) :
    PowerSeries.derivative A.det =
      ∑ j : α, ∑ i : α, PowerSeries.derivative (A j i) * A.adjugate i j := by
  rw [← Matrix.det_transpose, Matrix.det_apply, map_sum]
  simp_rw [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
  have hterm : ∀ σ : Equiv.Perm α,
      PowerSeries.derivative (((Equiv.Perm.sign σ : ℤ) : PowerSeries K) * ∏ r : α, A r (σ r)) =
        ∑ j : α, ((Equiv.Perm.sign σ : ℤ) : PowerSeries K) *
          (PowerSeries.derivative (A j (σ j)) * ∏ r ∈ Finset.univ.erase j, A r (σ r)) := by
    intro σ
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hsign0 : PowerSeries.derivative ((Equiv.Perm.sign σ : ℤ) : PowerSeries K) = 0 := by
      have : ((Equiv.Perm.sign σ : ℤ) : PowerSeries K) =
          PowerSeries.C ((Equiv.Perm.sign σ : ℤ) : K) := by
        simp [map_intCast]
      rw [this, PowerSeries.derivative_C]
    rw [hsign0, mul_zero, add_zero, derivative_prod, Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsplit : ∀ σ : Equiv.Perm α,
      ((Equiv.Perm.sign σ : ℤ) : PowerSeries K) *
        (PowerSeries.derivative (A j (σ j)) * ∏ r ∈ Finset.univ.erase j, A r (σ r)) =
      ∑ i : α, PowerSeries.derivative (A j i) *
        (((Equiv.Perm.sign σ : ℤ) : PowerSeries K) *
          (if σ j = i then (1 : PowerSeries K) else 0) *
          ∏ r ∈ Finset.univ.erase j, A r (σ r)) := by
    intro σ
    rw [Finset.sum_eq_single (σ j)]
    · simp only [↓reduceIte, mul_one]; ring
    · intro i _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc]
  congr 1
  · congr 1
    simp only [Matrix.transpose_apply, Matrix.updateRow_self, Pi.single_apply, eq_comm]
  · refine Finset.prod_congr rfl fun r hr => ?_
    simp only [Matrix.transpose_apply, Matrix.updateRow_ne (Finset.ne_of_mem_erase hr)]

lemma X_mul_derivative_det_one_sub_X_smul {K : Type*} [CommRing K] {α : Type*}
    [Fintype α] [DecidableEq α] (M : Matrix α α K) :
    PowerSeries.X *
        PowerSeries.derivative ((1 : Matrix α α (PowerSeries K)) -
          (PowerSeries.X : PowerSeries K) • M.map PowerSeries.C).det =
      -(PowerSeries.mk fun k => if k = 0 then 0 else Matrix.trace (M ^ k)) *
        ((1 : Matrix α α (PowerSeries K)) -
          (PowerSeries.X : PowerSeries K) • M.map PowerSeries.C).det := by
  let A : Matrix α α (PowerSeries K) :=
    1 - (PowerSeries.X : PowerSeries K) • M.map PowerSeries.C
  let B : Matrix α α (PowerSeries K) := fun i j => PowerSeries.mk fun k => (M ^ k) i j
  have hAB : A * B = 1 := by
    ext i j n
    rw [Matrix.mul_apply, map_sum]
    cases n with
    | zero =>
      have h0 : ∀ k : α,
          PowerSeries.coeff 0 (A i k * B k j) = if i = k then (1 : Matrix α α K) k j else 0 := by
        intro k
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
        simp only [A, B, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
          map_sub, map_mul, PowerSeries.constantCoeff_X, zero_mul, sub_zero,
          PowerSeries.constantCoeff_mk, pow_zero]
        split_ifs <;> simp
      simp_rw [h0]
      simp [Matrix.one_apply]
    | succ m =>
      have hsucc : ∀ k : α,
          PowerSeries.coeff (m + 1) (A i k * B k j) =
            (if i = k then (M ^ (m + 1)) k j else 0) - M i k * (M ^ m) k j := by
        intro k
        have hAik : A i k =
            PowerSeries.C (if i = k then (1 : K) else 0) -
              PowerSeries.X * PowerSeries.C (M i k) := by
          simp only [A, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.map_apply]
          split_ifs <;> simp
        rw [hAik, sub_mul, map_sub, PowerSeries.coeff_C_mul, mul_assoc,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
        simp only [B, PowerSeries.coeff_mk]
        split_ifs <;> simp
      simp_rw [hsucc, Finset.sum_sub_distrib]
      have h1 : (∑ k : α, if i = k then (M ^ (m + 1)) k j else 0) = (M ^ (m + 1)) i j := by
        simp
      have h2 : (∑ k : α, M i k * (M ^ m) k j) = (M ^ (m + 1)) i j := by
        rw [pow_succ', Matrix.mul_apply]
      rw [h1, h2, sub_self, Matrix.one_apply]
      split_ifs <;> simp
  have hadj : A.adjugate = A.det • B := by
    calc
      A.adjugate = A.adjugate * 1 := (Matrix.mul_one _).symm
      _ = A.adjugate * (A * B) := by rw [hAB]
      _ = (A.adjugate * A) * B := (Matrix.mul_assoc _ _ _).symm
      _ = (A.det • (1 : Matrix α α (PowerSeries K))) * B := by rw [Matrix.adjugate_mul]
      _ = A.det • B := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hdA : ∀ j i : α, PowerSeries.derivative (A j i) = -PowerSeries.C (M j i) := by
    intro j i
    have hAji : A j i =
        PowerSeries.C (if j = i then (1 : K) else 0) - PowerSeries.X * PowerSeries.C (M j i) := by
      simp only [A, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply]
      split_ifs <;> simp
    rw [hAji, map_sub, PowerSeries.derivative_C, zero_sub, Derivation.leibniz,
      PowerSeries.derivative_X, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul,
      mul_zero, zero_add, mul_one]
  have hdet : PowerSeries.derivative A.det =
      -(∑ j : α, ∑ i : α, PowerSeries.C (M j i) * B i j) * A.det := by
    rw [derivative_matrix_det A, hadj]
    simp_rw [hdA, Matrix.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [show ((1 : Matrix α α (PowerSeries K)) -
    (PowerSeries.X : PowerSeries K) • M.map PowerSeries.C) = A from rfl, hdet]
  have htr : PowerSeries.X * (∑ j : α, ∑ i : α, PowerSeries.C (M j i) * B i j) =
      PowerSeries.mk fun k => if k = 0 then 0 else Matrix.trace (M ^ k) := by
    ext n
    cases n with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero m),
        map_sum]
      simp_rw [map_sum, PowerSeries.coeff_C_mul]
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [B, PowerSeries.coeff_mk, Matrix.diag_apply]
      rw [pow_succ', Matrix.mul_apply]
  calc
    PowerSeries.X * (-(∑ j : α, ∑ i : α, PowerSeries.C (M j i) * B i j) * A.det)
        = -(PowerSeries.X * ∑ j : α, ∑ i : α, PowerSeries.C (M j i) * B i j) * A.det := by ring
    _ = -(PowerSeries.mk fun k => if k = 0 then 0 else Matrix.trace (M ^ k)) * A.det := by
          rw [htr]

end FiniteMatrixHelpers

section FredholmDet

variable {p : ℕ} [Fact p.Prime]

lemma norm_principalMatrix_det_le {I : Type*} [DecidableEq I] {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (S : Finset I) :
    ‖(principalMatrix u S).det‖ ≤ ∏ i ∈ S, rowSup u i := by
  rw [Matrix.det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Finset.prod_nonneg fun i _ => rowSup_nonneg u i) fun σ _ => ?_
  rw [norm_mul, ← Finset.prod_coe_sort S]
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ_[p])‖ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc
    ‖((Equiv.Perm.sign σ : ℤ) : ℂ_[p])‖ * ‖∏ i : S, principalMatrix u S (σ i) i‖
        ≤ 1 * ‖∏ i : S, principalMatrix u S (σ i) i‖ :=
          mul_le_mul_of_nonneg_right hsign (norm_nonneg _)
    _ = ∏ i : S, ‖matrixEntry u (σ i).1 i.1‖ := by
          rw [one_mul, norm_prod]; rfl
    _ = ∏ i : S, (‖matrixEntry u (σ i).1 i.1‖ * ((w (σ i).1).1 / (w i.1).1)) := by
          rw [Finset.prod_mul_distrib]
          have hwt : (∏ i : S, ((w (σ i).1).1 / (w i.1).1)) = 1 := by
            rw [Finset.prod_div_distrib]
            have hperm : (∏ i : S, (w (σ i).1).1) = ∏ i : S, (w i.1).1 :=
              Equiv.prod_comp σ (fun i : S => (w i.1).1)
            rw [hperm]
            exact div_self (Finset.prod_ne_zero_iff.mpr fun i _ => (w i.1).2.ne')
          rw [hwt, mul_one]
    _ ≤ ∏ i : S, rowSup u (σ i).1 :=
          Finset.prod_le_prod₀ (fun i _ => mul_nonneg (norm_nonneg _)
            (div_nonneg (w (σ i).1).2.le (w i.1).2.le))
            (fun i _ => weighted_matrixEntry_le_rowSup u (σ i).1 i.1)
    _ = ∏ i : S, rowSup u i.1 := Equiv.prod_comp σ (fun i : S => rowSup u i.1)

lemma IsNuclear.summable_fredholmCoeff {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u) (m : ℕ) :
    Summable fun S : { S : Finset I // S.card = m } => (principalMatrix u S.1).det := by
  classical
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  cases m with
  | zero =>
    have hfin : (Set.univ : Set { S : Finset I // S.card = 0 }).Finite := by
      refine (Set.finite_singleton (⟨∅, rfl⟩ : { S : Finset I // S.card = 0 })).subset ?_
      intro S _; exact Subtype.ext (Finset.card_eq_zero.mp S.2)
    have hbot : (cofinite : Filter { S : Finset I // S.card = 0 }) = ⊥ :=
      cofinite_eq_bot_iff.mpr (Set.finite_univ_iff.mp hfin)
    rw [hbot]; simp
  | succ m =>
    let M : ℝ := (‖u‖ + 1) ^ m
    have hM : 0 < M := pow_pos (by linarith [norm_nonneg u]) m
    have hF_fin : { i : I | ε / M ≤ rowSup u i }.Finite := by
      have hcompl : { i : I | ε / M ≤ rowSup u i } = { i : I | rowSup u i < ε / M }ᶜ := by
        ext i; simp [not_lt]
      rw [hcompl]; exact hu (Iio_mem_nhds (div_pos hε hM))
    let F : Finset I := hF_fin.toFinset
    let B : Set { S : Finset I // S.card = m + 1 } := { S | S.1 ⊆ F }
    have hB_fin : B.Finite := by
      refine (F.powerset.finite_toSet.preimage
        (fun a _ b _ h => Subtype.ext h)).subset ?_
      intro S hS; exact Finset.mem_powerset.mpr hS
    filter_upwards [hB_fin.compl_mem_cofinite] with S hS
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hnot : ¬ S.1 ⊆ F := hS
    obtain ⟨i0, hi0S, hi0F⟩ := Finset.not_subset.mp hnot
    have hlt0 : rowSup u i0 < ε / M :=
      lt_of_not_ge fun hge => hi0F (hF_fin.mem_toFinset.mpr hge)
    have hcard : (S.1.erase i0).card = m := by
      rw [Finset.card_erase_of_mem hi0S, S.2]; omega
    calc
      ‖(principalMatrix u S.1).det‖ ≤ ∏ i ∈ S.1, rowSup u i := norm_principalMatrix_det_le u S.1
      _ = rowSup u i0 * ∏ i ∈ S.1.erase i0, rowSup u i :=
            (Finset.mul_prod_erase S.1 _ hi0S).symm
      _ ≤ rowSup u i0 * ∏ _i ∈ S.1.erase i0, (‖u‖ + 1) :=
            mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod₀ (fun i _ => rowSup_nonneg u i)
                (fun i _ => (rowSup_le_norm u i).trans (by linarith)))
              (rowSup_nonneg u i0)
      _ = rowSup u i0 * M := by rw [Finset.prod_const, hcard]
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hlt0 hM
      _ = ε := div_mul_cancel₀ ε hM.ne'

@[simp]
lemma fredholmCoeff_zero {I : Type*} [DecidableEq I] {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) :
    fredholmCoeff u 0 = 1 := by
  rw [fredholmCoeff, pow_zero, one_mul, tsum_eq_single (⟨∅, rfl⟩ : { S : Finset I // S.card = 0 })]
  · exact Matrix.det_isEmpty
  · intro S hS
    exfalso; exact hS (Subtype.ext (Finset.card_eq_zero.mp S.2))

lemma fredholmCoeff_one {I : Type*} [DecidableEq I] {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) :
    fredholmCoeff u 1 = -nuclearTrace u := by
  classical
  rw [fredholmCoeff, pow_one, neg_one_mul, nuclearTrace_def]
  congr 1
  let e : I ≃ { S : Finset I // S.card = 1 } :=
    { toFun := fun i => ⟨{i}, Finset.card_singleton i⟩
      invFun := fun S => (Finset.card_eq_one.mp S.2).choose
      left_inv := fun i => by
        have h := (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec
        exact Finset.singleton_injective h.symm
      right_inv := fun S => Subtype.ext (Finset.card_eq_one.mp S.2).choose_spec.symm }
  rw [← e.tsum_eq]
  refine tsum_congr fun i => ?_
  have hdet : (principalMatrix u ({i} : Finset I)).det = matrixEntry u i i := by
    rw [Matrix.det_unique]
    rfl
  exact hdet

theorem IsNuclear.isPadicEntire_fredholmCoeff {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u) :
    IsPadicEntire p (fredholmCoeff u) := by
  intro R hR
  have hF_fin : { i : I | (1 : ℝ) / 2 ≤ rowSup u i * R }.Finite := by
    have hcompl : { i : I | (1 : ℝ) / 2 ≤ rowSup u i * R } =
        { i : I | rowSup u i < (1 / 2) / R }ᶜ := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt, div_le_iff₀ hR]
    rw [hcompl]
    exact hu (Iio_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hR))
  let F : Finset I := hF_fin.toFinset
  let M : ℝ := max 1 (‖u‖ * R)
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ F.card, pow_nonneg (zero_le_one.trans hM1) _, fun m => ?_⟩
  rw [fredholmCoeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have htsum : ‖∑' S : { S : Finset I // S.card = m }, (principalMatrix u S.1).det‖ ≤
      M ^ F.card / R ^ m := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (div_nonneg (pow_nonneg (zero_le_one.trans hM1) _) (pow_nonneg hR.le m)) fun S => ?_
    rw [le_div_iff₀ (pow_pos hR m)]
    calc
      ‖(principalMatrix u S.1).det‖ * R ^ m
          ≤ (∏ i ∈ S.1, rowSup u i) * ∏ _i ∈ S.1, R := by
            rw [Finset.prod_const, S.2]
            exact mul_le_mul_of_nonneg_right
              (norm_principalMatrix_det_le u S.1) (pow_nonneg hR.le m)
      _ = ∏ i ∈ S.1, (rowSup u i * R) := (Finset.prod_mul_distrib).symm
      _ ≤ ∏ i ∈ S.1, (if i ∈ F then M else 1) := by
            refine Finset.prod_le_prod₀
              (fun i _ => mul_nonneg (rowSup_nonneg u i) hR.le) fun i _ => ?_
            split_ifs with hi
            · exact (mul_le_mul_of_nonneg_right (rowSup_le_norm u i) hR.le).trans (le_max_right _ _)
            · have hlt : rowSup u i * R < 1 / 2 :=
                lt_of_not_ge fun hge => hi (hF_fin.mem_toFinset.mpr hge)
              linarith
      _ = M ^ (S.1 ∩ F).card := by
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
            rfl
      _ ≤ M ^ F.card := pow_le_pow_right₀ hM1 (Finset.card_le_card Finset.inter_subset_right)
  exact (le_div_iff₀ (pow_pos hR m)).mp htsum

lemma fredholmCoeff_smul {I : Type*} [DecidableEq I] {w : I → PosReal} (c : ℂ_[p])
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (m : ℕ) :
    fredholmCoeff (c • u) m = c ^ m * fredholmCoeff u m := by
  rw [fredholmCoeff, fredholmCoeff, ← mul_assoc, mul_comm (c ^ m), mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun S => ?_
  have hmat : principalMatrix (c • u) S.1 = c • principalMatrix u S.1 := rfl
  rw [hmat, Matrix.det_smul, Fintype.card_coe, S.2]

lemma fredholmDet_smul {I : Type*} [DecidableEq I] {w : I → PosReal} (c : ℂ_[p])
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) :
    fredholmDet (c • u) = PowerSeries.rescale c (fredholmDet u) := by
  ext m
  rw [fredholmDet, fredholmDet, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, fredholmCoeff_smul]

lemma principalMatrix_truncProj_det {I : Type*} [DecidableEq I] {w : I → PosReal} (F : Finset I)
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (S : Finset I) :
    (principalMatrix ((truncProj F).comp u) S).det =
      @ite _ (S ⊆ F) (Classical.propDecidable _) (principalMatrix u S).det 0 := by
  by_cases hSF : S ⊆ F
  · simp only [hSF, ↓reduceIte]
    congr 1
    ext i j
    change matrixEntry ((truncProj F).comp u) i.1 j.1 = matrixEntry u i.1 j.1
    rw [matrixEntry_truncProj_comp, ite_eq_left (hSF i.2)]
  · simp only [hSF, ↓reduceIte]
    obtain ⟨i0, hi0S, hi0F⟩ := Finset.not_subset.mp hSF
    refine Matrix.det_eq_zero_of_row_eq_zero ⟨i0, hi0S⟩ fun j => ?_
    change matrixEntry ((truncProj F).comp u) i0 j.1 = 0
    rw [matrixEntry_truncProj_comp, ite_eq_right hi0F]

lemma fredholmCoeff_truncProj_comp {I : Type*} [DecidableEq I] {w : I → PosReal} (F : Finset I)
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (m : ℕ) :
    fredholmCoeff ((truncProj F).comp u) m =
      (-1 : ℂ_[p]) ^ m * ∑ S ∈ F.powersetCard m, (principalMatrix u S).det := by
  classical
  rw [fredholmCoeff]
  congr 1
  let emb : { S : Finset I // S ∈ F.powersetCard m } ↪ { S : Finset I // S.card = m } :=
    ⟨fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩,
     fun _ _ h =>
       Subtype.ext (congrArg (Subtype.val : { S : Finset I // S.card = m } → Finset I) h)⟩
  let A : Finset { S : Finset I // S.card = m } := (F.powersetCard m).attach.map emb
  have hsupp : ∀ S : { S : Finset I // S.card = m }, S ∉ A →
      (principalMatrix ((truncProj F).comp u) S.1).det = 0 := by
    intro S hS
    rw [principalMatrix_truncProj_det]
    have hnot : ¬ S.1 ⊆ F := by
      intro hsub
      apply hS
      rw [Finset.mem_map]
      refine ⟨⟨S.1, Finset.mem_powersetCard.mpr ⟨hsub, S.2⟩⟩, Finset.mem_attach _ _, rfl⟩
    rw [ite_eq_right hnot]
  rw [tsum_eq_sum hsupp, Finset.sum_map]
  rw [← Finset.sum_attach (F.powersetCard m)]
  refine Finset.sum_congr rfl fun S _ => ?_
  change (principalMatrix ((truncProj F).comp u) S.1).det = (principalMatrix u S.1).det
  rw [principalMatrix_truncProj_det, ite_eq_left (Finset.mem_powersetCard.mp S.2).1]

lemma det_submatrix_coe_eq_principalMatrix {I : Type*} [DecidableEq I] {w : I → PosReal}
    (F : Finset I) (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (T : Finset F) :
    ((principalMatrix u F).submatrix (Subtype.val : T → F) Subtype.val).det =
      (principalMatrix u (T.map (Function.Embedding.subtype _))).det := by
  let e : T ≃ (T.map (Function.Embedding.subtype _) : Finset I) :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y =>
        ⟨⟨y.1, by obtain ⟨a, _, ha⟩ := Finset.mem_map.mp y.2; exact ha ▸ a.2⟩, by
          obtain ⟨a, haT, ha⟩ := Finset.mem_map.mp y.2
          have heq : (⟨y.1, ha ▸ a.2⟩ : F) = a := Subtype.ext ha.symm
          rw [heq]; exact haT⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  have hsub : (principalMatrix u F).submatrix (Subtype.val : T → F) Subtype.val =
      (principalMatrix u (T.map (Function.Embedding.subtype _))).submatrix e e := by
    ext i j; rfl
  rw [hsub, Matrix.det_submatrix_equiv_self]

lemma fredholmDet_truncProj_comp {I : Type*} [DecidableEq I] {w : I → PosReal} (F : Finset I)
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) :
    fredholmDet ((truncProj F).comp u) =
      ((1 : Matrix F F (PowerSeries ℂ_[p])) -
        (PowerSeries.X : PowerSeries ℂ_[p]) • (principalMatrix u F).map PowerSeries.C).det := by
  classical
  ext m
  rw [fredholmDet, PowerSeries.coeff_mk, fredholmCoeff_truncProj_comp,
    det_one_sub_smul_eq_sum_minors, map_sum]
  have hterm : ∀ T : Finset F,
      PowerSeries.coeff m ((-PowerSeries.X) ^ T.card *
        (((principalMatrix u F).map PowerSeries.C).submatrix
          (Subtype.val : T → F) Subtype.val).det) =
      if T.card = m then
        (-1 : ℂ_[p]) ^ m * (principalMatrix u (T.map (Function.Embedding.subtype _))).det
      else 0 := by
    intro T
    have hmap : (((principalMatrix u F).map PowerSeries.C).submatrix
        (Subtype.val : T → F) Subtype.val).det =
        PowerSeries.C ((principalMatrix u (T.map (Function.Embedding.subtype _))).det) := by
      have hsub : ((principalMatrix u F).map PowerSeries.C).submatrix
          (Subtype.val : T → F) (Subtype.val : T → F) =
          ((principalMatrix u F).submatrix (Subtype.val : T → F) (Subtype.val : T → F)).map
            PowerSeries.C :=
        rfl
      have hmap_det :
          (((principalMatrix u F).submatrix (Subtype.val : T → F) (Subtype.val : T → F)).map
            PowerSeries.C).det =
          PowerSeries.C ((principalMatrix u F).submatrix
            (Subtype.val : T → F) (Subtype.val : T → F)).det :=
        (RingHom.map_det (PowerSeries.C (R := ℂ_[p]))
          ((principalMatrix u F).submatrix (Subtype.val : T → F) (Subtype.val : T → F))).symm
      rw [hsub, hmap_det, det_submatrix_coe_eq_principalMatrix]
    rw [hmap, neg_eq_neg_one_mul, mul_pow, mul_assoc, mul_comm (PowerSeries.X ^ T.card),
      ← mul_assoc]
    have hC : (-1 : PowerSeries ℂ_[p]) ^ T.card *
        PowerSeries.C ((principalMatrix u (T.map (Function.Embedding.subtype _))).det) =
        PowerSeries.C ((-1 : ℂ_[p]) ^ T.card *
          (principalMatrix u (T.map (Function.Embedding.subtype _))).det) := by
      simp [map_mul, map_pow, map_neg, map_one]
    rw [hC, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hcard : T.card = m
    · subst hcard; simp
    · simp [hcard, Ne.symm hcard]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine (Finset.sum_bij (fun (T : Finset F) _ => T.map (Function.Embedding.subtype _))
    ?_ ?_ ?_ ?_).symm
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_map, hT]⟩
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.2
  · intro T₁ _ T₂ _ heq
    ext x
    have hx := Finset.ext_iff.mp heq x.1
    simpa only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right,
      exists_eq_right, x.2, exists_true_left] using hx
  · intro S hS
    obtain ⟨hSF, hcard⟩ := Finset.mem_powersetCard.mp hS
    let T : Finset F := Finset.univ.filter fun x : F => x.1 ∈ S
    refine ⟨T, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmap : T.map (Function.Embedding.subtype _) = S := by
        ext x
        simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hSF hx, hx⟩⟩
      rw [← Finset.card_map (Function.Embedding.subtype _), hmap, hcard]
    · ext x
      simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hSF hx, hx⟩⟩
  · intro T _
    rfl

lemma norm_clm_add_le_max {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w') :
    ‖u + v‖ ≤ max ‖u‖ ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg u)) fun f => ?_
  calc
    ‖(u + v) f‖ = ‖u f + v f‖ := rfl
    _ ≤ max ‖u f‖ ‖v f‖ := WeightedC0.norm_add_le_max (u f) (v f)
    _ ≤ max (‖u‖ * ‖f‖) (‖v‖ * ‖f‖) := max_le_max (u.le_opNorm f) (v.le_opNorm f)
    _ = max ‖u‖ ‖v‖ * ‖f‖ := (max_mul_of_nonneg _ _ (norm_nonneg f)).symm

lemma norm_pow_sub_pow_le {I : Type*} {w : I → PosReal}
    (u v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (hvu : ‖v‖ ≤ ‖u‖) :
    ∀ k : ℕ, 1 ≤ k → ‖u ^ k - v ^ k‖ ≤ (max 1 ‖u‖) ^ k * ‖u - v‖ := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [zero_add, pow_one]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 ‖u‖)
    | succ m =>
      have hdecomp : u ^ (m + 2) - v ^ (m + 2) =
          u * (u ^ (m + 1) - v ^ (m + 1)) + (u - v) * v ^ (m + 1) := by
        rw [pow_succ' u (m + 1), pow_succ' v (m + 1)]; noncomm_ring
      have hM1 : 1 ≤ max 1 ‖u‖ := le_max_left 1 ‖u‖
      have hMu : ‖u‖ ≤ max 1 ‖u‖ := le_max_right 1 ‖u‖
      have hMv : ‖v‖ ≤ max 1 ‖u‖ := hvu.trans hMu
      have h1 : ‖u * (u ^ (m + 1) - v ^ (m + 1))‖ ≤ (max 1 ‖u‖) ^ (m + 2) * ‖u - v‖ := by
        calc
          ‖u * (u ^ (m + 1) - v ^ (m + 1))‖ ≤ ‖u‖ * ‖u ^ (m + 1) - v ^ (m + 1)‖ :=
            ContinuousLinearMap.opNorm_comp_le u _
          _ ≤ (max 1 ‖u‖) * ((max 1 ‖u‖) ^ (m + 1) * ‖u - v‖) :=
            mul_le_mul hMu (ih (Nat.succ_le_succ (Nat.zero_le m))) (norm_nonneg _)
              (zero_le_one.trans hM1)
          _ = (max 1 ‖u‖) ^ (m + 2) * ‖u - v‖ := by rw [pow_succ']; ring
      have h2 : ‖(u - v) * v ^ (m + 1)‖ ≤ (max 1 ‖u‖) ^ (m + 2) * ‖u - v‖ := by
        calc
          ‖(u - v) * v ^ (m + 1)‖ ≤ ‖u - v‖ * ‖v ^ (m + 1)‖ :=
            ContinuousLinearMap.opNorm_comp_le (u - v) _
          _ ≤ ‖u - v‖ * ‖v‖ ^ (m + 1) :=
            mul_le_mul_of_nonneg_left (norm_pow_le' v (Nat.succ_pos m)) (norm_nonneg _)
          _ ≤ ‖u - v‖ * (max 1 ‖u‖) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hMv _) (norm_nonneg _)
          _ ≤ ‖u - v‖ * (max 1 ‖u‖) ^ (m + 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (Nat.le_succ _)) (norm_nonneg _)
          _ = (max 1 ‖u‖) ^ (m + 2) * ‖u - v‖ := mul_comm _ _
      rw [hdecomp]
      exact (norm_clm_add_le_max _ _).trans (max_le h1 h2)

lemma norm_fredholmCoeff_sub_truncProj_le {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u)
    (F : Finset I) {δ : ℝ} (hδ : 0 ≤ δ) (hF : ∀ i : I, i ∉ F → rowSup u i ≤ δ) (m : ℕ) :
    ‖fredholmCoeff u m - fredholmCoeff ((truncProj F).comp u) m‖ ≤
      δ * (max 1 ‖u‖) ^ m := by
  classical
  cases m with
  | zero =>
    simp only [fredholmCoeff_zero, sub_self, norm_zero, pow_zero, mul_one]
    exact hδ
  | succ m =>
    rw [fredholmCoeff, fredholmCoeff, ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    rw [← (hu.summable_fredholmCoeff (m + 1)).tsum_sub
      ((IsNuclear.of_truncProj_comp F u).summable_fredholmCoeff (m + 1))]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (mul_nonneg hδ (pow_nonneg (le_max_of_le_left zero_le_one) _)) fun S => ?_
    rw [principalMatrix_truncProj_det]
    by_cases hsub : S.1 ⊆ F
    · simp only [hsub, ↓reduceIte, sub_self, norm_zero]
      exact mul_nonneg hδ (pow_nonneg (le_max_of_le_left zero_le_one) _)
    · simp only [hsub, ↓reduceIte, sub_zero]
      obtain ⟨i0, hi0S, hi0F⟩ := Finset.not_subset.mp hsub
      have hcard : (S.1.erase i0).card = m := by
        rw [Finset.card_erase_of_mem hi0S, S.2]; omega
      have hM1 : 1 ≤ max 1 ‖u‖ := le_max_left 1 ‖u‖
      calc
        ‖(principalMatrix u S.1).det‖ ≤ ∏ i ∈ S.1, rowSup u i := norm_principalMatrix_det_le u S.1
        _ = rowSup u i0 * ∏ i ∈ S.1.erase i0, rowSup u i :=
              (Finset.mul_prod_erase S.1 _ hi0S).symm
        _ ≤ δ * ∏ _i ∈ S.1.erase i0, max 1 ‖u‖ :=
              mul_le_mul (hF i0 hi0F)
                (Finset.prod_le_prod₀ (fun i _ => rowSup_nonneg u i)
                  (fun i _ => (rowSup_le_norm u i).trans (le_max_right 1 ‖u‖)))
                (Finset.prod_nonneg fun i _ => rowSup_nonneg u i) hδ
        _ = δ * (max 1 ‖u‖) ^ m := by rw [Finset.prod_const, hcard]
        _ ≤ δ * (max 1 ‖u‖) ^ (m + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (Nat.le_succ m)) hδ

theorem X_mul_derivative_fredholmDet {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u) :
    PowerSeries.X * PowerSeries.derivative (fredholmDet u) =
      -(PowerSeries.mk fun k => if k = 0 then 0 else nuclearTrace (u ^ k)) * fredholmDet u := by
  classical
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m =>
    let lhs := PowerSeries.coeff (m + 1) (PowerSeries.X * PowerSeries.derivative (fredholmDet u))
    let rhs := PowerSeries.coeff (m + 1)
      (-(PowerSeries.mk fun k => if k = 0 then 0 else nuclearTrace (u ^ k)) * fredholmDet u)
    suffices h : ‖lhs - rhs‖ = 0 by exact sub_eq_zero.mp (norm_eq_zero.mp h)
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    let M : ℝ := max 1 ‖u‖
    have hM1 : 1 ≤ M := le_max_left 1 ‖u‖
    have hMpos : 0 < M := zero_lt_one.trans_le hM1
    let C : ℝ := ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) + 2 * M ^ (2 * (m + 1)) + 1
    have hCpos : 0 < C := by positivity
    let δ : ℝ := ε / C
    have hδpos : 0 < δ := div_pos hε hCpos
    obtain ⟨F, hF⟩ := hu.exists_finset_rowSup_le hδpos
    let uF := (truncProj F).comp u
    have huF_norm : ‖uF‖ ≤ ‖u‖ := by
      calc
        ‖uF‖ ≤ ‖truncProj (p := p) (w := w) F‖ * ‖u‖ :=
          ContinuousLinearMap.opNorm_comp_le _ u
        _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (norm_truncProj_le_one F) (norm_nonneg u)
        _ = ‖u‖ := one_mul _
    have hdiff_u : ‖u - uF‖ ≤ δ := norm_sub_truncProj_comp_le F u hδpos.le hF
    have hjac_F : PowerSeries.X * PowerSeries.derivative (fredholmDet uF) =
        -(PowerSeries.mk fun k => if k = 0 then 0 else nuclearTrace (uF ^ k)) * fredholmDet uF := by
      rw [fredholmDet_truncProj_comp F u,
        X_mul_derivative_det_one_sub_X_smul (principalMatrix u F)]
      congr 2
      ext k
      simp only [PowerSeries.coeff_mk]
      split_ifs with hk
      · rfl
      · exact (nuclearTrace_truncProj_comp_pow F u (Nat.pos_of_ne_zero hk)).symm
    let lhsF := PowerSeries.coeff (m + 1) (PowerSeries.X * PowerSeries.derivative (fredholmDet uF))
    let rhsF := PowerSeries.coeff (m + 1)
      (-(PowerSeries.mk fun k => if k = 0 then 0 else nuclearTrace (uF ^ k)) * fredholmDet uF)
    have hEqF : lhsF = rhsF := congrArg (PowerSeries.coeff (m + 1)) hjac_F
    have htri : ‖lhs - rhs‖ ≤ max ‖lhs - lhsF‖ ‖rhsF - rhs‖ := by
      have hsplit : lhs - rhs = (lhs - lhsF) + (rhsF - rhs) := by rw [hEqF]; ring
      rw [hsplit]
      exact PadicComplex.isNonarchimedean p _ _
    have hlhs_bd : ‖lhs - lhsF‖ ≤ δ * C := by
      have hcoeff : lhs - lhsF =
          (fredholmCoeff u (m + 1) - fredholmCoeff uF (m + 1)) * ((m + 1 : ℕ) : ℂ_[p]) := by
        simp only [lhs, lhsF, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
          fredholmDet, PowerSeries.coeff_mk]
        push_cast; ring
      rw [hcoeff, norm_mul]
      have hnat : ‖((m + 1 : ℕ) : ℂ_[p])‖ ≤ ((m + 1 : ℕ) : ℝ) := by
        calc
          ‖((m + 1 : ℕ) : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℂ_[p] (m + 1)
          _ ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      calc
        ‖fredholmCoeff u (m + 1) - fredholmCoeff uF (m + 1)‖ * ‖((m + 1 : ℕ) : ℂ_[p])‖
            ≤ (δ * M ^ (m + 1)) * ((m + 1 : ℕ) : ℝ) :=
              mul_le_mul (norm_fredholmCoeff_sub_truncProj_le hu F hδpos.le hF (m + 1)) hnat
                (norm_nonneg _) (mul_nonneg hδpos.le (pow_nonneg hMpos.le _))
        _ = δ * (((m + 1 : ℕ) : ℝ) * M ^ (m + 1)) := by ring
        _ ≤ δ * C := mul_le_mul_of_nonneg_left (by
              simp only [C]; linarith [pow_nonneg hMpos.le (2 * (m + 1))]) hδpos.le
    have hrhs_bd : ‖rhsF - rhs‖ ≤ δ * C := by
      let S_u : PowerSeries ℂ_[p] :=
        PowerSeries.mk fun k => if k = 0 then 0 else nuclearTrace (u ^ k)
      let S_F : PowerSeries ℂ_[p] :=
        PowerSeries.mk fun k => if k = 0 then 0 else nuclearTrace (uF ^ k)
      have hcoeff : rhsF - rhs =
          ∑ kl ∈ Finset.antidiagonal (m + 1),
            (PowerSeries.coeff kl.1 S_u * fredholmCoeff u kl.2 -
             PowerSeries.coeff kl.1 S_F * fredholmCoeff uF kl.2) := by
        simp only [rhsF, rhs, S_u, S_F, neg_mul, map_neg, PowerSeries.coeff_mul, fredholmDet,
          PowerSeries.coeff_mk]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hcoeff]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg hδpos.le hCpos.le) fun kl hkl => ?_
      have hsum : kl.1 + kl.2 = m + 1 := Finset.mem_antidiagonal.mp hkl
      have hdecomp : PowerSeries.coeff kl.1 S_u * fredholmCoeff u kl.2 -
            PowerSeries.coeff kl.1 S_F * fredholmCoeff uF kl.2 =
          (PowerSeries.coeff kl.1 S_u - PowerSeries.coeff kl.1 S_F) * fredholmCoeff u kl.2 +
          PowerSeries.coeff kl.1 S_F * (fredholmCoeff u kl.2 - fredholmCoeff uF kl.2) := by ring
      rw [hdecomp]
      have htr_diff : ‖PowerSeries.coeff kl.1 S_u - PowerSeries.coeff kl.1 S_F‖ ≤
          δ * M ^ kl.1 := by
        simp only [S_u, S_F, PowerSeries.coeff_mk]
        split_ifs with hk
        · simp [mul_nonneg hδpos.le (pow_nonneg hMpos.le _)]
        · have hkpos : 1 ≤ kl.1 := Nat.pos_of_ne_zero hk
          rw [← nuclearTrace_sub (hu.pow hkpos) ((IsNuclear.of_truncProj_comp F u).pow hkpos)]
          calc
            ‖nuclearTrace (u ^ kl.1 - uF ^ kl.1)‖ ≤ ‖u ^ kl.1 - uF ^ kl.1‖ :=
              norm_nuclearTrace_le _
            _ ≤ M ^ kl.1 * ‖u - uF‖ := norm_pow_sub_pow_le u uF huF_norm kl.1 hkpos
            _ ≤ M ^ kl.1 * δ := mul_le_mul_of_nonneg_left hdiff_u (pow_nonneg hMpos.le _)
            _ = δ * M ^ kl.1 := mul_comm _ _
      have hfc_bd : ‖fredholmCoeff u kl.2‖ ≤ M ^ kl.2 := by
        rw [fredholmCoeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
          (pow_nonneg hMpos.le _) fun S => ?_
        calc
          ‖(principalMatrix u S.1).det‖ ≤ ∏ i ∈ S.1, rowSup u i := norm_principalMatrix_det_le u S.1
          _ ≤ ∏ _i ∈ S.1, M := Finset.prod_le_prod₀ (fun i _ => rowSup_nonneg u i)
                (fun i _ => (rowSup_le_norm u i).trans (le_max_right 1 ‖u‖))
          _ = M ^ kl.2 := by rw [Finset.prod_const, S.2]
      have htrF_bd : ‖PowerSeries.coeff kl.1 S_F‖ ≤ M ^ kl.1 := by
        simp only [S_F, PowerSeries.coeff_mk]
        split_ifs with hk
        · simp [pow_nonneg hMpos.le _]
        · calc
            ‖nuclearTrace (uF ^ kl.1)‖ ≤ ‖uF ^ kl.1‖ := norm_nuclearTrace_le _
            _ ≤ ‖uF‖ ^ kl.1 := norm_pow_le' uF (Nat.pos_of_ne_zero hk)
            _ ≤ M ^ kl.1 :=
              pow_le_pow_left₀ (norm_nonneg uF) (huF_norm.trans (le_max_right 1 ‖u‖)) _
      have h1 : ‖(PowerSeries.coeff kl.1 S_u - PowerSeries.coeff kl.1 S_F) * fredholmCoeff u kl.2‖ ≤
          δ * C := by
        rw [norm_mul]
        calc
          ‖PowerSeries.coeff kl.1 S_u - PowerSeries.coeff kl.1 S_F‖ * ‖fredholmCoeff u kl.2‖
              ≤ (δ * M ^ kl.1) * M ^ kl.2 :=
                mul_le_mul htr_diff hfc_bd (norm_nonneg _)
                  (mul_nonneg hδpos.le (pow_nonneg hMpos.le _))
          _ = δ * M ^ (m + 1) := by rw [mul_assoc, ← pow_add, hsum]
          _ ≤ δ * M ^ (2 * (m + 1)) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (by omega)) hδpos.le
          _ ≤ δ * C := mul_le_mul_of_nonneg_left (by
                simp only [C]
                have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) := by positivity
                linarith [pow_nonneg hMpos.le (2 * (m + 1))]) hδpos.le
      have h2 : ‖PowerSeries.coeff kl.1 S_F *
            (fredholmCoeff u kl.2 - fredholmCoeff uF kl.2)‖ ≤ δ * C := by
        rw [norm_mul]
        calc
          ‖PowerSeries.coeff kl.1 S_F‖ * ‖fredholmCoeff u kl.2 - fredholmCoeff uF kl.2‖
              ≤ M ^ kl.1 * (δ * M ^ kl.2) :=
                mul_le_mul htrF_bd (norm_fredholmCoeff_sub_truncProj_le hu F hδpos.le hF kl.2)
                  (norm_nonneg _) (pow_nonneg hMpos.le _)
          _ = δ * M ^ (m + 1) := by rw [mul_left_comm, ← pow_add, hsum]
          _ ≤ δ * M ^ (2 * (m + 1)) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (by omega)) hδpos.le
          _ ≤ δ * C := mul_le_mul_of_nonneg_left (by
                simp only [C]
                have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) := by positivity
                linarith [pow_nonneg hMpos.le (2 * (m + 1))]) hδpos.le
      exact (PadicComplex.isNonarchimedean p _ _).trans (max_le h1 h2)
    calc
      ‖lhs - rhs‖ ≤ max ‖lhs - lhsF‖ ‖rhsF - rhs‖ := htri
      _ ≤ δ * C := max_le hlhs_bd hrhs_bd
      _ = ε := div_mul_cancel₀ ε hCpos.ne'

lemma fredholm_eq_of_X_mul_derivative_eq {f g s : PowerSeries ℂ_[p]}
    (hf0 : PowerSeries.constantCoeff f = 1) (hg0 : PowerSeries.constantCoeff g = 1)
    (hfs : PowerSeries.X * PowerSeries.derivative f = s * f)
    (hgs : PowerSeries.X * PowerSeries.derivative g = s * g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hf0, hg0]
    | succ m =>
      have h1 := congrArg (PowerSeries.coeff (m + 1)) hfs
      have h2 := congrArg (PowerSeries.coeff (m + 1)) hgs
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        PowerSeries.coeff_mul] at h1 h2
      have hsum_eq : (∑ kl ∈ Finset.antidiagonal (m + 1),
            PowerSeries.coeff kl.1 s * PowerSeries.coeff kl.2 f) =
          ∑ kl ∈ Finset.antidiagonal (m + 1),
            PowerSeries.coeff kl.1 s * PowerSeries.coeff kl.2 g := by
        have hs0 : PowerSeries.constantCoeff s = 0 := by
          have h0 := congrArg (PowerSeries.coeff 0) hfs
          simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
            PowerSeries.constantCoeff_X, zero_mul, hf0, mul_one] at h0
          exact h0.symm
        refine Finset.sum_congr rfl fun kl hkl => ?_
        have hadd : kl.1 + kl.2 = m + 1 := Finset.mem_antidiagonal.mp hkl
        by_cases hkl1 : kl.1 = 0
        · rw [hkl1, PowerSeries.coeff_zero_eq_constantCoeff, hs0, zero_mul, zero_mul]
        · have hlt : kl.2 < m + 1 := by omega
          rw [ih kl.2 hlt]
      have hmul : PowerSeries.coeff (m + 1) f * ((m : ℂ_[p]) + 1) =
          PowerSeries.coeff (m + 1) g * ((m : ℂ_[p]) + 1) := by
        rw [h1, h2]
        exact hsum_eq
      have hne : ((m : ℂ_[p]) + 1) ≠ 0 := by
        rw [← Nat.cast_add_one]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      exact mul_right_cancel₀ hne hmul

theorem fredholmDet_eq_of_trace_pow_eq {I J : Type*} [DecidableEq I] [DecidableEq J]
    {w : I → PosReal} {w' : J → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}
    {v : WeightedC0 p J w' →L[ℂ_[p]] WeightedC0 p J w'}
    (hu : IsNuclear u) (hv : IsNuclear v)
    (htr : ∀ k : ℕ, 1 ≤ k → nuclearTrace (u ^ k) = nuclearTrace (v ^ k)) :
    fredholmDet u = fredholmDet v := by
  have hs_eq : (PowerSeries.mk fun k => if k = 0 then 0 else nuclearTrace (u ^ k)) =
      (PowerSeries.mk fun k => if k = 0 then 0 else nuclearTrace (v ^ k)) := by
    ext k
    simp only [PowerSeries.coeff_mk]
    split_ifs with hk
    · rfl
    · exact htr k (Nat.pos_of_ne_zero hk)
  refine fredholm_eq_of_X_mul_derivative_eq (by simp [fredholmDet]) (by simp [fredholmDet])
    (X_mul_derivative_fredholmDet hu) ?_
  rw [hs_eq]
  exact X_mul_derivative_fredholmDet hv

lemma comp_pow_shift {I J : Type*} {w : I → PosReal} {w' : J → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w')
    (v : WeightedC0 p J w' →L[ℂ_[p]] WeightedC0 p I w) :
    ∀ k : ℕ, 1 ≤ k →
      (u.comp v) ^ k = u.comp (v.comp ((u.comp v) ^ (k - 1))) ∧
      (v.comp u) ^ k = (v.comp ((u.comp v) ^ (k - 1))).comp u := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [zero_add, Nat.sub_self, pow_zero, pow_one]
      exact ⟨rfl, rfl⟩
    | succ m =>
      obtain ⟨huv, hvu⟩ := ih (Nat.succ_le_succ (Nat.zero_le m))
      simp only [Nat.add_sub_cancel] at huv hvu
      have h1 : (u.comp v) ^ (m + 2) = u.comp (v.comp ((u.comp v) ^ (m + 1))) := by
        rw [pow_succ']; rfl
      have h2 : (v.comp u) ^ (m + 2) = (v.comp ((u.comp v) ^ (m + 1))).comp u := by
        calc
          (v.comp u) ^ (m + 2) = (v.comp u).comp ((v.comp u) ^ (m + 1)) := by
            rw [pow_succ']; rfl
          _ = (v.comp u).comp ((v.comp ((u.comp v) ^ m)).comp u) := by rw [hvu]
          _ = (v.comp (u.comp (v.comp ((u.comp v) ^ m)))).comp u := rfl
          _ = (v.comp ((u.comp v) ^ (m + 1))).comp u := by rw [← huv]
      exact ⟨h1, h2⟩

theorem fredholmDet_comp_comm {I J : Type*} [DecidableEq I] [DecidableEq J]
    {w : I → PosReal} {w' : J → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w'} (hu : IsNuclear u)
    (v : WeightedC0 p J w' →L[ℂ_[p]] WeightedC0 p I w) :
    fredholmDet (u.comp v) = fredholmDet (v.comp u) := by
  refine fredholmDet_eq_of_trace_pow_eq (hu.comp_right v) (hu.comp_left v) fun k hk => ?_
  obtain ⟨h1, h2⟩ := comp_pow_shift u v k hk
  rw [h1, h2]
  exact nuclearTrace_comp_comm hu _

theorem fredholmDet_add_of_mul_zero {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u₀ u₁ : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}
    (hu₀ : IsNuclear u₀) (hu₁ : IsNuclear u₁)
    (h01 : u₀.comp u₁ = 0) (h10 : u₁.comp u₀ = 0) :
    fredholmDet (u₀ + u₁) = fredholmDet u₀ * fredholmDet u₁ := by
  have hpow : ∀ k : ℕ, 1 ≤ k → (u₀ + u₁) ^ k = u₀ ^ k + u₁ ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m =>
        rw [pow_succ', ih (Nat.succ_le_succ (Nat.zero_le m)), add_mul, mul_add, mul_add]
        have h01' : u₀ * u₁ = 0 := h01
        have h10' : u₁ * u₀ = 0 := h10
        have ha : u₀ * u₁ ^ (m + 1) = 0 := by
          rw [pow_succ', ← mul_assoc, h01', zero_mul]
        have hb : u₁ * u₀ ^ (m + 1) = 0 := by
          rw [pow_succ', ← mul_assoc, h10', zero_mul]
        rw [ha, hb, add_zero, zero_add, ← pow_succ', ← pow_succ']
  let S₀ : PowerSeries ℂ_[p] := PowerSeries.mk fun k => if k = 0 then 0 else nuclearTrace (u₀ ^ k)
  let S₁ : PowerSeries ℂ_[p] := PowerSeries.mk fun k => if k = 0 then 0 else nuclearTrace (u₁ ^ k)
  let S : PowerSeries ℂ_[p] :=
    PowerSeries.mk fun k => if k = 0 then 0 else nuclearTrace ((u₀ + u₁) ^ k)
  have hS_eq : S = S₀ + S₁ := by
    ext k
    simp only [S, S₀, S₁, map_add, PowerSeries.coeff_mk]
    split_ifs with hk
    · simp
    · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk
      rw [hpow k hkpos, nuclearTrace_add (hu₀.pow hkpos) (hu₁.pow hkpos)]
  refine fredholm_eq_of_X_mul_derivative_eq (by simp [fredholmDet])
    (by simp [fredholmDet, map_mul]) (X_mul_derivative_fredholmDet (hu₀.add hu₁)) ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
  have h1 : PowerSeries.X * (fredholmDet u₀ * PowerSeries.derivative (fredholmDet u₁)) =
      fredholmDet u₀ * (PowerSeries.X * PowerSeries.derivative (fredholmDet u₁)) := by ring
  have h2 : PowerSeries.X * (fredholmDet u₁ * PowerSeries.derivative (fredholmDet u₀)) =
      fredholmDet u₁ * (PowerSeries.X * PowerSeries.derivative (fredholmDet u₀)) := by ring
  rw [h1, h2, X_mul_derivative_fredholmDet hu₀, X_mul_derivative_fredholmDet hu₁]
  change _ = -S * (fredholmDet u₀ * fredholmDet u₁)
  rw [hS_eq]
  ring

end FredholmDet

end GammaDwork

end

end
