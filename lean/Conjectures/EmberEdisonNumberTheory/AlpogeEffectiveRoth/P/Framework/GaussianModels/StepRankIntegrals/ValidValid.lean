module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.RepresentedGaussianModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.PiecewiseReplicateCol

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.LeOfTendstoOfTendstoCongrTheory
open PartitionPath
set_option linter.unusedSectionVars false

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {ρ κ ρ' κ' : Type} {I I' : Finset N}

abbrev up (ϱ : ℝ) (I : Finset N) (s : FilteredColumnSystem N ρ κ) : FilteredColumnSystem N ρ κ := s.mapLabels (lift ϱ I)

theorem injEqTrueAndEq (ϱ : ℝ) (s : FilteredColumnSystem N ρ κ) (u : Matrix ρ κ' ℤ) (s' : FilteredColumnSystem N ρ' κ') :
    up ϱ I (s.blockUpperTriangular u s') = (up ϱ I s).blockUpperTriangular u (up ϱ I s') := by
  simp only [FilteredColumnSystem.blockUpperTriangular, FilteredColumnSystem.mapLabels, FilteredColumnSystem.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem liftIdentity_11 (ϱ : ℝ) (x x' : PartitionPath N) (ϑ : ℝ) :
    up ϱ I (FilteredColumnSystem.twoColumnTest x x' ϑ) = FilteredColumnSystem.twoColumnTest (x.lift ϱ I) (x'.lift ϱ I) ϑ := by
  simp only [FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.mapLabels, apply_ite (lift ϱ I)]

theorem subringInProof_65 {s : FilteredColumnSystem N ρ κ} (h : s.IsSupportedOn I) (le : I ⊆ I') : s.IsSupportedOn I' := fun i => (h i).elimConditionMonoFinite le

theorem subringInProof_266 {s : FilteredColumnSystem N ρ κ} {s' : FilteredColumnSystem N ρ' κ'} (h : s.IsSupportedOn I) (h' : s'.IsSupportedOn I) (u : Matrix ρ κ' ℤ) :
    (s.blockUpperTriangular u s').IsSupportedOn I := by
  rintro (i | i)
  exacts [h i, h' i]

theorem existsElimInrSubring_2 {x x' : PartitionPath N} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) (ϑ : ℝ) : (FilteredColumnSystem.twoColumnTest x x' ϑ).IsSupportedOn I := by
  rintro (_ | _)
  exacts [h, h']

theorem isAdmissibleInProof_5 {Q : PartitionPath N → Prop} {x x' : PartitionPath N} (h : Q x) (h' : Q x') (ϑ : ℝ) :
    (FilteredColumnSystem.twoColumnTest x x' ϑ).IsAdmissible Q := FilteredColumnSystem.starIdentityIsAdmissible h h' 0 ϑ

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : FilteredColumnSystem N ρ κ} {s' : FilteredColumnSystem N ρ' κ'}

theorem existsElimInrSubring (hs : s.IsAdmissible IsFinitelySupportedFiltration) : ∃ I, s.IsSupportedOn I := polynomialNeNum s.x hs.1

theorem existsSubring_10 (hs : s.IsAdmissible IsFinitelySupportedFiltration) (hs' : s'.IsAdmissible IsFinitelySupportedFiltration) : ∃ I, s.IsSupportedOn I ∧ s'.IsSupportedOn I :=
  let ⟨I, h⟩ := existsElimInrSubring hs
  let ⟨I', h'⟩ := existsElimInrSubring hs'
  ⟨I ∪ I', subringInProof_65 h Finset.subset_union_left, subringInProof_65 h' Finset.subset_union_right⟩

theorem linearIndependentGtField (hs : s.IsAdmissible IsFinitelySupportedFiltration) (on : s.IsSupportedOn I) : ∀ᶠ ϱ : ℝ in atTop, (up ϱ I s).IsAdmissible PartitionPath.IsNonnegativeFiltration :=
  (eventually_all.2 fun i => (on i).atTopLift).mono fun _ h => ⟨h, hs.2⟩

variable {f f' : ColumnFunctional N}

theorem unionIdentity_16 (hf : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f) (hs : s.IsAdmissible IsFinitelySupportedFiltration) (on : s.IsSupportedOn I) {x' : PartitionPath N} (hcovInProof : x'.IsFiltrationOn I')
    (hd : Disjoint I I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ I') (s.mapLabels fun x => x.add x')) = f (up ϱ I s) := by
  filter_upwards [linearIndependentGtField hs on, hcovInProof.atTopLift, eventually_ge_atTop 0] with ϱ valid chain hLamBound_3
  rw [← hf.context _ I I' _ valid (fun i => (on i).lift hLamBound_3) chain (hcovInProof.lift hLamBound_3) hd]
  simp only [FilteredColumnSystem.mapLabels, fun i => liftIdentity_9 (on i) hcovInProof hd hLamBound_3]

theorem atTopInProof_24 (hf : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f) (hs : s.IsAdmissible IsFinitelySupportedFiltration) (on : s.IsSupportedOn I) (hcovInProof : s.IsSupportedOn I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s) := by
  have matrixEqFinitePlace : ∀ {A B : Finset N}, s.IsSupportedOn A → ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (A ∪ B) s) = f (up ϱ A s) := fun {A B} h => by
    simpa only [aevalIffEqX, Finset.union_sdiff_self_eq_union] using!
      unionIdentity_16 hf hs h (aevalIff_6 (I := B \ A)) Finset.disjoint_sdiff
  filter_upwards [matrixEqFinitePlace (B := I') on, matrixEqFinitePlace (B := I) hcovInProof] with ϱ e e'
  rw [← e, ← e', Finset.union_comm]

structure FilterTendstoIsAdmissibleValidData (l : Filter ℝ) (f f' : ColumnFunctional N) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem N ρ κ} {I : Finset N},
    s.IsAdmissible IsFinitelySupportedFiltration → s.IsSupportedOn I → Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 (f' s))

def limUnderEpsilon (l : Filter ℝ) (f : ColumnFunctional N) : ColumnFunctional N :=
  fun s => limUnder l fun ϱ => f (up ϱ (Classical.epsilon s.IsSupportedOn) s)

variable {l : Filter ℝ}

theorem tendstoEpsilonSpec (hl : l ≤ atTop) (hf : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f)
    (conv : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem N ρ κ} {I : Finset N},
      s.IsAdmissible IsFinitelySupportedFiltration → s.IsSupportedOn I → ∃ a, Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 a)) : FilterTendstoIsAdmissibleValidData l f (limUnderEpsilon l f) where
  tendsto hs on :=
    have hEpsilonSpecIdentity := Classical.epsilon_spec (existsElimInrSubring hs)
    (tendsto_nhds_limUnder (conv hs hEpsilonSpecIdentity)).congr' (hl (atTopInProof_24 hf hs hEpsilonSpecIdentity on))

namespace FilterTendstoIsAdmissibleValidData
variable [l.NeBot] (lim : FilterTendstoIsAdmissibleValidData l f f') (hl : l ≤ atTop)
include lim hl

theorem eq (hs : s.IsAdmissible IsFinitelySupportedFiltration) (hs' : s'.IsAdmissible IsFinitelySupportedFiltration) (on : s.IsSupportedOn I) (hcovInProof : s'.IsSupportedOn I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto hs on).congr' (hl h)) (lim.tendsto hs' hcovInProof)

theorem le (hs : s.IsAdmissible IsFinitelySupportedFiltration) (hs' : s'.IsAdmissible IsFinitelySupportedFiltration) (on : s.IsSupportedOn I) (hcovInProof : s'.IsSupportedOn I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) ≤ f (up ϱ I' s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto (lim.tendsto hs on) (lim.tendsto hs' hcovInProof) (hl h)

theorem move (hf : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f) (s : FilteredColumnSystem N ρ κ) (g : Equiv.Perm (SampleSpace N)) (hs : s.IsAdmissible IsFinitelySupportedFiltration)
    (hg : IsRenaming g) : f' (s.mapLabels (PartitionPath.move g)) = f' s := by
  obtain ⟨A, supportEqAlgebraMap⟩ := hg
  obtain ⟨B, on⟩ := existsElimInrSubring hs
  replace supportEqAlgebraMap := supportEqAlgebraMap.mono (Finset.subset_union_left (s₂ := B))
  replace on := subringInProof_65 on (Finset.subset_union_right (s₁ := A))
  refine lim.eq hl ⟨fun i => (hs.1 i).move ⟨_, supportEqAlgebraMap⟩, hs.2⟩ hs
    (fun i => (on i).move supportEqAlgebraMap.valuationBoundIdentity.1 supportEqAlgebraMap.valuationBoundIdentity.2) on ((linearIndependentGtField hs on).mono fun ϱ valid => ?_)
  rw [← hf.move _ g valid ⟨_, supportEqAlgebraMap⟩]
  simp only [FilteredColumnSystem.mapLabels, liftEqMove supportEqAlgebraMap]

theorem bGt (hf : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f) : ColumnFunctionalAxioms IsFinitelySupportedFiltration f' where
  add s s' hs hs' := by
    obtain ⟨I, on, hcovInProof⟩ := existsSubring_10 hs hs'
    refine tendsto_nhds_unique ((lim.tendsto (hs.mprInProof hs') (subringInProof_266 on hcovInProof 0)).congr' (hl ?_))
      ((lim.tendsto hs on).add (lim.tendsto hs' hcovInProof))
    filter_upwards [linearIndependentGtField hs on, linearIndependentGtField hs' hcovInProof] with ϱ valid valid'
    rw [FilteredColumnSystem.directSum, injEqTrueAndEq]
    exact hf.add _ _ valid valid'
  diag x β hx := by
    have hs := FilteredColumnSystem.isAdmissibleInProof hx β
    obtain ⟨I, on⟩ := existsElimInrSubring hs
    exact tendsto_nhds_unique ((lim.tendsto hs on).congr'
      (hl ((linearIndependentGtField hs on).mono fun ϱ valid => hf.diag _ β valid.1))) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' hvImpl hq := by
    obtain ⟨I, on, hcovInProof⟩ := existsSubring_10 hs hs'
    refine lim.le hl hs' hs hcovInProof on ?_
    filter_upwards [linearIndependentGtField hs on, linearIndependentGtField hs' hcovInProof] with ϱ valid valid'
    exact hf.mono _ _ p p' q valid valid' e e' hvImpl fun i i' hi => ⟨congrArg (lift ϱ I) (hq i i' hi).1, (hq i i' hi).2⟩
  triangular s u s' hs hs' hb := by
    obtain ⟨I, on, hcovInProof⟩ := existsSubring_10 hs hs'
    refine lim.le hl (hs.mprInProof hs') hb (subringInProof_266 on hcovInProof 0) (subringInProof_266 on hcovInProof u) ?_
    filter_upwards [linearIndependentGtField hs on, linearIndependentGtField hs' hcovInProof, linearIndependentGtField hb (subringInProof_266 on hcovInProof u)]
      with ϱ valid valid' block
    rw [injEqTrueAndEq] at block
    rw [FilteredColumnSystem.directSum, injEqTrueAndEq, injEqTrueAndEq]
    exact hf.triangular _ u _ valid valid' block
  move s g hs hg := lim.move hl hf s g hs hg
  context s I I' x' hs on _ hcovInProof hd :=
    lim.eq hl ⟨fun i => ⟨_, (on i).add hcovInProof hd⟩, hs.2⟩ hs (fun i => (on i).add hcovInProof hd) on
      (unionIdentity_16 hf hs on hcovInProof hd)
  raise s c hs := by
    obtain ⟨I, on⟩ := existsElimInrSubring hs
    exact tendsto_nhds_unique ((lim.tendsto (s := s.withShifts fun i => s.β i + c) hs on).congr'
      (hl ((linearIndependentGtField hs on).mono fun ϱ valid => hf.raise _ c valid))) ((lim.tendsto hs on).add_const _)

theorem limHsEq [DecidableEq κ] {i : κ} {q : ℤ} {c : ℝ}
    (hf : ∀ s : FilteredColumnSystem N ρ κ, s.IsAdmissible PartitionPath.IsNonnegativeFiltration → (s.scaleAndShiftColumn i q c).IsAdmissible PartitionPath.IsNonnegativeFiltration → f (s.scaleAndShiftColumn i q c) = f s)
    (hs : s.IsAdmissible IsFinitelySupportedFiltration) (hs' : (s.scaleAndShiftColumn i q c).IsAdmissible IsFinitelySupportedFiltration) : f' (s.scaleAndShiftColumn i q c) = f' s :=
  let ⟨_, on⟩ := existsElimInrSubring hs
  lim.eq hl hs' hs on on ((linearIndependentGtField hs on).mono fun _ valid => hf _ valid ⟨valid.1, hs'.2⟩)

theorem letIInProof {Δ Δ' : ℕ → ColumnFunctional N} (h : PrimeDefectAxioms PartitionPath.IsNonnegativeFiltration f Δ)
    (primeInProof_34 : ∀ ℓ : ℕ, ℓ.Prime → FilterTendstoIsAdmissibleValidData l (Δ ℓ) (Δ' ℓ)) : PrimeDefectAxioms IsFinitelySupportedFiltration f' Δ' where
  columnFunctionalAxioms ℓ hℓ := (primeInProof_34 ℓ hℓ).bGt hl (h.columnFunctionalAxioms ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ _ i := (primeInProof_34 ℓ hℓ).limHsEq hl fun s => h.prime ℓ hℓ s i
  le ℓ hℓ _ _ _ _ _ _ hs :=
    let ⟨_, on⟩ := existsElimInrSubring hs
    le_of_tendsto_of_tendsto ((primeInProof_34 ℓ hℓ).tendsto hs on) (lim.tendsto hs on)
      (hl ((linearIndependentGtField hs on).mono fun _ valid => h.le ℓ hℓ _ valid))
  star s hs P hP ε hε := by
    obtain ⟨I, on⟩ := existsElimInrSubring hs
    obtain ⟨sh, w, share, cardBound_3, dimInProof⟩ := sumBound_28 l s.v s.β
      (fun ϱ β => f (up ϱ I (s.withShifts β))) (fun β => f' (s.withShifts β))
      (fun ϱ => ∑ ℓ ∈ P, Real.log ℓ * (f (up ϱ I s) - Δ ℓ (up ϱ I s)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s := s.withShifts β) hs on)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto hs on).sub ((primeInProof_34 ℓ (hP ℓ hℓ)).tendsto hs on)).const_mul _)
      (hl ((linearIndependentGtField hs on).mono fun _ valid => h.star _ valid P hP))
    exact ⟨sh, w, share, cardBound_3, dimInProof.trans (le_add_of_nonneg_right hε.le)⟩
end FilterTendstoIsAdmissibleValidData

end ArithmeticProofFramework.LeOfTendstoOfTendstoCongrTheory
