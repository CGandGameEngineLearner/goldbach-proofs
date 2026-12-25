module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.SValid
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.Local

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.DensLeOneAbsLeMaxAbsAbsTheory
open AddSubmonoidBddBelowTheory

variable {ι ρ κ ρ' κ' : Type} {U : Ultrafilter ι} {I : ι → Finset BinaryIndex} {E : ι → Finset ℝ}

variable (U I E) in
structure NamesFilterLevelsValidData : Prop where
  names : ∀ I₀, ∀ᶠ a in (U : Filter ι), I₀ ⊆ I a
  levels : ∀ E₀ : Finset ℝ, (∀ e ∈ E₀, 0 < e) → ∀ᶠ a in (U : Filter ι), E₀ ⊆ E a
  pos : ∀ a, ∀ e ∈ E a, 0 < e

namespace NamesFilterLevelsValidData
variable (ex : NamesFilterLevelsValidData U I E)
include ex

theorem filterLocal {x : PartitionPath BinaryIndex} (hx : x.IsNonnegativeFiltration) : ∀ᶠ a in (U : Filter ι), LocalImpl (I a) (E a) x := by
  obtain ⟨I₀, hI⟩ := hx.1
  obtain ⟨E₀, hE⟩ := existsElimInrMatrix hx.1
  filter_upwards [ex.names I₀, ex.levels E₀ hE.1] with a h₁ h₂
  exact ⟨hx, ElimCondition.monoFinite hI h₁, hE.mono h₂ (ex.pos a)⟩

theorem valid [DecidableEq ρ] [Finite κ] {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) :
    ∀ᶠ a in (U : Filter ι), s.IsAdmissible (LocalImpl (I a) (E a)) :=
  (eventually_all.2 fun i => ex.filterLocal (hs.1 i)).mono fun _ h => ⟨h, hs.2⟩

theorem rename {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : IsRenaming g) : ∀ᶠ a in (U : Filter ι), Renaming g (I a) :=
  hg.elim fun I₀ h => (ex.names I₀).mono fun _ => ElimCondition.renamingInProof h

end NamesFilterLevelsValidData

def MetricSpaceCountablePolynomialDep (I : Finset BinaryIndex) (E : Finset ℝ) (f J : ColumnFunctional BinaryIndex) (ℓ : ℕ) : Prop :=
  MonoTriPrimeUltrafilterData I E f J ℓ ∧ IsAdmissibleLocalCondition I E f ∧ LocalWittVectorCondition I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {J : ColumnFunctional BinaryIndex} {ℓ : ℕ}

namespace MetricSpaceCountablePolynomialDep
variable {I : Finset BinaryIndex} {E : Finset ℝ} {f : ColumnFunctional BinaryIndex} (h : MetricSpaceCountablePolynomialDep I E f J ℓ) {s : FilteredColumnSystem BinaryIndex ρ κ}
  (hs : s.IsAdmissible (LocalImpl I E))
include h hs

theorem infinitePlaceLeLogHeight {c : ρ → κ} (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  have filterInProof_3 : StepSubmoduleSystemCondition (FilteredColumnSystem.identitySystem (fun j => s.x (c j)) fun j => s.β (c j)) s (Equiv.refl ρ) c :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hc i j).symm, fun _ => rfl, fun _ => rfl⟩
  exact (h.2.2 _ _ fun j => hs.1 (c j)).ge.trans (filterInProof_3.le h.1.mono (isAdmissibleInProof (fun _ => hs.1 _) _) hs)

theorem equivEqZero {t : FilteredColumnSystem BinaryIndex ρ' κ'} (ht : t.IsAdmissible (LocalImpl I E)) {c : ℝ} (e : f (t.directSum s) = f (s.directSum s) + c) :
    f t = f s + c := by
  have e₁ : f (t.directSum s) = f t + f s := h.2.1 t s ht hs
  have e₂ : f (s.directSum s) = f s + f s := h.2.1 s s hs hs
  linarith

end MetricSpaceCountablePolynomialDep

def matrixInProof_519 (U : Ultrafilter ι) (f : ι → ColumnFunctional BinaryIndex) : ColumnFunctional BinaryIndex := fun s => ultralimit U fun a => f a s

variable {f : ι → ColumnFunctional BinaryIndex} (h : ∀ᶠ a in (U : Filter ι), MetricSpaceCountablePolynomialDep (I a) (E a) (f a) J ℓ)
include h

theorem tendstoGtMatrix_23 {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : ∀ᶠ a in (U : Filter ι), s.IsAdmissible (LocalImpl (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (matrixInProof_519 U f s)) := by
  obtain ⟨_, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine tendstoTendstoGt U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha hvImpl
  exact abs_le_max_abs_abs (ha.infinitePlaceLeLogHeight hvImpl hc) (ha.1.le s hvImpl)

omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
theorem matrixIdentity_649 {s : FilteredColumnSystem BinaryIndex ρ κ} {t : FilteredColumnSystem BinaryIndex ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.IsAdmissible (LocalImpl (I a) (E a)))
    {c : ℝ} (e : ∀ᶠ a in (U : Filter ι), f a t = f a s + c) : matrixInProof_519 U f t = matrixInProof_519 U f s + c :=
  subEqZeroAbsNonposIffGt (((tendstoGtMatrix_23 h hs).add_const c).congr' (e.mono fun _ => Eq.symm))

theorem matrixBound_130 {s : FilteredColumnSystem BinaryIndex ρ κ} {t : FilteredColumnSystem BinaryIndex ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.IsAdmissible (LocalImpl (I a) (E a)))
    (ht : ∀ᶠ a in (U : Filter ι), t.IsAdmissible (LocalImpl (I a) (E a))) (e : ∀ᶠ a in (U : Filter ι), f a s ≤ f a t) :
    matrixInProof_519 U f s ≤ matrixInProof_519 U f t :=
  le_of_tendsto_of_tendsto (tendstoGtMatrix_23 h hs) (tendstoGtMatrix_23 h ht) e

variable (ex : NamesFilterLevelsValidData U I E)
include ex

theorem matrixInProof_634 : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration (matrixInProof_519 U f) where
  add s s' hs hs' := by
    refine subEqZeroAbsNonposIffGt (((tendstoGtMatrix_23 h (ex.valid hs)).add (tendstoGtMatrix_23 h (ex.valid hs'))).congr' ?_)
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha hvImpl hv'
    exact (ha.2.1 s s' hvImpl hv').symm
  diag x β hx := by
    refine subEqZeroAbsNonposIffGt (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, ex.valid (isAdmissibleInProof hx β)] with a ha hvImpl
    exact (ha.2.2 x β hvImpl.1).symm
  mono s s' p p' q hs hs' e e' hvImpl hq := by
    refine matrixBound_130 h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ e e' hvImpl hq
  triangular s u s' hs hs' hu := by
    refine matrixBound_130 h (ex.valid (isAdmissibleInProof_3 hs hs')) (ex.valid hu) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hu] with a ha h₁ h₂ h₃
    exact ha.1.triImpl s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (matrixIdentity_649 h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha hvImpl supportEqAlgebraMap
    exact ha.equivEqZero (t := s.mapLabels (PartitionPath.move g)) hvImpl ⟨fun i => localMove (hvImpl.1 i) supportEqAlgebraMap, hvImpl.2⟩
      ((ha.1.move s s g hvImpl hvImpl supportEqAlgebraMap).trans (add_zero _).symm)
  context s I₁ I₂ x' hs on hx' hcovInProof hd := by
    refine (matrixIdentity_649 h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.filterLocal hx', ex.names I₁, ex.names I₂] with a ha hvImpl loc h₁ h₂
    exact ha.equivEqZero (t := s.mapLabels fun x => x.add x') hvImpl ⟨fun i => localInProof (hvImpl.1 i) loc, hvImpl.2⟩
      ((ha.1.context s s I₁ I₂ x' hvImpl hvImpl on loc hcovInProof hd h₁ h₂).trans (add_zero _).symm)
  raise s c hs := by
    refine matrixIdentity_649 h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha hvImpl
    exact ha.equivEqZero (t := s.withShifts fun i => s.β i + c) hvImpl hvImpl (ha.1.raise s s c hvImpl hvImpl)

theorem matrixIdentity_1111 [DecidableEq κ] {s : FilteredColumnSystem BinaryIndex ρ κ} {i : κ} (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration)
    (hi : (s.scaleAndShiftColumn i ℓ 1).IsAdmissible PartitionPath.IsNonnegativeFiltration) : matrixInProof_519 U f (s.scaleAndShiftColumn i ℓ 1) = matrixInProof_519 U f s := by
  refine (matrixIdentity_649 h (ex.valid hs) ?_).trans (add_zero _)
  filter_upwards [h, ex.valid hs, ex.valid hi] with a ha h₁ h₂
  exact (ha.1.prime s i h₁ h₂).trans (add_zero _).symm

theorem matrixBound_269 {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) : matrixInProof_519 U f s ≤ J s := by
  refine le_of_tendsto (tendstoGtMatrix_23 h (ex.valid hs)) ?_
  filter_upwards [h, ex.valid hs] with a ha hvImpl
  exact ha.1.le s hvImpl

omit h in
theorem matrixGt_23 {P : ι → Finset ℕ} (idealNeZero : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ℓ ∈ P a)
    {Δ : ι → ℕ → ColumnFunctional BinaryIndex} (dataAt : ∀ a, ∀ ℓ ∈ P a, MetricSpaceCountablePolynomialDep (I a) (E a) (Δ a ℓ) J ℓ)
    (star : ∀ a, IsAdmissibleLocalCondition_2 (I a) (E a) J (P a) (Δ a)) :
    PrimeDefectAxioms PartitionPath.IsNonnegativeFiltration J fun ℓ => matrixInProof_519 U fun a => Δ a ℓ :=
  have h : ∀ {ℓ : ℕ}, ℓ.Prime → ∀ᶠ a in (U : Filter ι), MetricSpaceCountablePolynomialDep (I a) (E a) (Δ a ℓ) J ℓ :=
    fun hℓ => (idealNeZero _ hℓ).mono fun a => dataAt a _
  { columnFunctionalAxioms := fun _ hℓ => matrixInProof_634 (h hℓ) ex
    prime := fun _ hℓ _ _ _ _ _ _ _ _ hs hi => matrixIdentity_1111 (h hℓ) ex hs hi
    le := fun _ hℓ _ _ _ _ _ _ hs => matrixBound_269 (h hℓ) ex hs
    star := fun s hs P₀ hP ε hε => by
      have lim : Tendsto (fun a => ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s)) U
          (𝓝 (∑ ℓ ∈ P₀, Real.log ℓ * (J s - matrixInProof_519 U (fun a => Δ a ℓ) s))) :=
        tendsto_finsetSum _ fun ℓ hℓ => ((tendstoGtMatrix_23 (h (hP ℓ hℓ)) (ex.valid hs)).const_sub _).const_mul _
      have sub : ∀ᶠ a in (U : Filter ι), ∀ ℓ ∈ P₀, ℓ ∈ P a :=
        (eventually_all_finset P₀).2 fun ℓ hℓ => idealNeZero ℓ (hP ℓ hℓ)
      obtain ⟨a, isOpenMemTarget, hvImpl, hsub⟩ :=
        ((lim.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and ((ex.valid hs).and sub)).exists
      obtain ⟨sh, w, share, cardBound_3, dimInProof⟩ := star a s hvImpl (ε / 2) (half_pos hε)
      have more : ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s) ≤ ∑ ℓ ∈ P a, Real.log ℓ * (J s - Δ a ℓ s) :=
        sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
          mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((dataAt a ℓ hℓ).1.le s hvImpl))
      exact ⟨sh, w, share, cardBound_3, by linarith⟩ }

end ArithmeticProofFramework.FlatRealization.DensLeOneAbsLeMaxAbsAbsTheory
