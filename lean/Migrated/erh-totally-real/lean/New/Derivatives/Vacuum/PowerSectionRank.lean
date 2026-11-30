import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Lib.Weil.Construction.ThetaDictionary
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Rank bounds for specializing integral theta functions -/

noncomputable section

open Module NumberField New New.Space New.ThetaTori New.WeilData Complex ComplexConjugate
open scoped BigOperators

namespace ERH.VacuumDescent.CubicalFibreModel

/-- A residue-independent family stays independent on the generic fibre. A coefficient
of largest valuation normalizes any generic relation to an integral relation with a unit coefficient. -/
private theorem generic_independent_of_residue {K : Type} [Field K] (O : ValuationSubring K)
    {M V W : Type*} [AddCommGroup M] [Module O M] [AddCommGroup V] [Module K V] [Module O V]
    [IsScalarTower O K V] [AddCommGroup W] [Module (IsLocalRing.ResidueField O) W]
    (j : M →ₗ[O] V) (hj : Function.Injective j)
    (r : M →ₛₗ[IsLocalRing.residue O] W) {I : Type*} [Fintype I] (v : I → M)
    (hr : LinearIndependent (IsLocalRing.ResidueField O) (fun i ↦ r (v i))) :
    LinearIndependent K (fun i ↦ j (v i)) := by
  classical
  by_contra h
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun t ↦ O.valuation (a t)) ⟨i, Finset.mem_univ _⟩
  have hmax t := hm t (Finset.mem_univ t)
  have hne : a m ≠ 0 := fun hz ↦ hi (by simpa [hz] using hmax i)
  choose b hb using fun t ↦ (O.valuation_le_iff (a t) (a m)).mp (hmax t)
  have hbm : b m = 1 := Subtype.ext (mul_right_cancel₀ hne (by simpa using hb m))
  have h0 : ∑ t, b t • v t = 0 := by
    apply hj
    rw [map_zero, map_sum]
    apply (smul_right_injective _ hne)
    dsimp only
    rw [smul_zero, Finset.smul_sum]
    convert ha using 1
    apply Finset.sum_congr rfl
    intro t _
    rw [map_smul, ← IsScalarTower.algebraMap_smul K (b t), smul_smul, mul_comm]
    exact congrArg (fun z : K ↦ z • j (v t)) (hb t)
  have red := congrArg r h0
  simp only [map_sum, map_smulₛₗ, map_zero] at red
  have eq := Fintype.linearIndependent_iff.mp hr _ red m
  simp [hbm] at eq

/-- For an integral module embedded in a finite-dimensional generic space, every
surjective specialization has dimension at most the generic dimension. -/
theorem finrank_of_surjective_specialization {K : Type} [Field K] (O : ValuationSubring K)
    {M V W : Type*} [AddCommGroup M] [Module O M] [AddCommGroup V] [Module K V] [Module O V]
    [IsScalarTower O K V] [FiniteDimensional K V] [AddCommGroup W] [Module (IsLocalRing.ResidueField O) W]
    (j : M →ₗ[O] V) (hj : Function.Injective j)
    (r : M →ₛₗ[IsLocalRing.residue O] W) (hr : Function.Surjective r) :
    FiniteDimensional (IsLocalRing.ResidueField O) W ∧ finrank (IsLocalRing.ResidueField O) W ≤ finrank K V := by
  classical
  let k := IsLocalRing.ResidueField O
  have bound {m : ℕ} (v : Fin m → W) (h : LinearIndependent k v) : m ≤ finrank K V := by
    choose u hu using fun i ↦ hr (v i)
    simpa using (generic_independent_of_residue O j hj r u (by simpa only [hu] using h)).fintype_card_le_finrank
  let b := Basis.ofVectorSpace k W
  have : Finite (Basis.ofVectorSpaceIndex k W) := by
    by_contra! h
    let e : Fin (finrank K V + 1) ↪ Basis.ofVectorSpaceIndex k W :=
      (Fin.valEmbedding).trans (Infinite.natEmbedding _)
    have := bound _ (b.linearIndependent.comp e e.injective)
    simp at this
  let := Fintype.ofFinite (Basis.ofVectorSpaceIndex k W)
  refine ⟨Module.Finite.of_basis b, ?_⟩
  change finrank k W ≤ _
  rw [finrank_eq_card_basis b]
  let e := (Fintype.equivFin (Basis.ofVectorSpaceIndex k W)).symm
  exact bound _ (b.linearIndependent.comp e e.injective)

/-- Over a valuation ring, lifts of a residue-independent family with the full generic
rank are already a basis of the integral module. Their generic images are a
basis too. Finite generation of the integral module follows from the proof. -/
theorem bases_of_independent_reduction {K : Type} [Field K] (O : ValuationSubring K)
    {M V W I : Type*} [AddCommGroup M] [Module O M] [AddCommGroup V] [Module K V] [Module O V]
    [IsScalarTower O K V] [FiniteDimensional K V] [AddCommGroup W] [Module (IsLocalRing.ResidueField O) W]
    [Fintype I] [Nonempty I] (j : M →ₗ[O] V) (hj : Function.Injective j) (r : M →ₛₗ[IsLocalRing.residue O] W)
    (v : I → M) (res : LinearIndependent (IsLocalRing.ResidueField O) (fun i ↦ r (v i)))
    (dim : Fintype.card I = finrank K V) :
    ∃ (B : Basis I O M) (C : Basis I K V), (∀ i, B i = v i) ∧ ∀ i, C i = j (v i) := by
  classical
  have gen := generic_independent_of_residue O j hj r v res
  let C := Basis.mk gen (gen.span_eq_top_of_card_eq_finrank dim).ge
  have hc i : C i = j (v i) := Basis.mk_apply ..
  have sum (a : I → O) : j (∑ i, a i • v i) = ∑ i, (a i : K) • j (v i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (j.map_smul _ _).trans (IsScalarTower.algebraMap_smul K _ _).symm
  have indep : LinearIndependent O v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have eqn : ∑ t, (a t : K) • j (v t) = 0 := by
      exact (sum a).symm.trans ((congrArg j ha).trans (map_zero j))
    exact Subtype.ext (Fintype.linearIndependent_iff.mp gen _ eqn i)
  have span (x : M) : x ∈ Submodule.span O (Set.range v) := by
    let a (i : I) := C.repr (j x) i
    have eqn : ∑ i, a i • j (v i) = j x := by simpa only [a, ← hc] using C.sum_repr (j x)
    have integral (i : I) : a i ∈ O := by
      by_contra bad
      obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun i ↦ O.valuation (a i)) ⟨i, Finset.mem_univ _⟩
      choose c hd using fun t ↦ (O.valuation_le_iff (a t) (a m)).mp (hm t (Finset.mem_univ _))
      have outside : a m ∉ O := fun hin ↦ bad (hd i ▸ O.toSubring.mul_mem (c i).property hin)
      have nz : a m ≠ 0 := fun h ↦ outside (h ▸ O.zero_mem)
      let d : O := ⟨(a m)⁻¹, (O.mem_or_inv_mem _).resolve_left outside⟩
      have nonunit : ¬ IsUnit d := by
        rintro ⟨u, hu⟩
        have mul := congrArg O.subtype u.inv_val
        change ((↑u⁻¹ : O) : K) * ((↑u : O) : K) = 1 at mul
        rw [hu, show (d : K) = (a m)⁻¹ from rfl, ← div_eq_mul_inv, div_eq_one_iff_eq nz] at mul
        exact outside (mul ▸ (↑u⁻¹ : O).property)
      have scaled (t) : (c t : K) = (d : K) * a t := by
        rw [← hd t, show (d : K) = (a m)⁻¹ from rfl]
        field_simp
      have rel : ∑ t, c t • v t = d • x := by
        apply hj
        rw [map_sum, map_smul, ← IsScalarTower.algebraMap_smul K d, ← eqn, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [map_smul, ← IsScalarTower.algebraMap_smul K (c t), smul_smul]
        exact congrArg (· • j (v t)) (scaled t)
      have rr := congrArg r rel
      simp only [map_sum, map_smulₛₗ, (IsLocalRing.residue_eq_zero_iff d).mpr
        ((IsLocalRing.mem_maximalIdeal d).mpr nonunit), zero_smul] at rr
      have one : c m = 1 := Subtype.ext (mul_right_cancel₀ nz (by simpa using hd m))
      have hz := Fintype.linearIndependent_iff.mp res _ rr m
      simp only [one, map_one, one_ne_zero] at hz
    let coeff i : O := ⟨a i, integral i⟩
    have expansion : ∑ i, coeff i • v i = x := by
      apply hj
      exact (sum coeff).trans eqn
    rw [← expansion]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have top : ⊤ ≤ Submodule.span O (Set.range v) := fun x _ ↦ span x
  exact ⟨.mk indep top, C, Basis.mk_apply indep top, hc⟩

/-- Over a valuation ring, lifts of a residue basis with the full generic
rank are already a basis of the integral module. Their generic images are a
basis too. Finite generation of the integral module follows from the proof. -/
theorem bases_of_full_rank_reduction {K : Type} [Field K] (O : ValuationSubring K)
    {M V W I : Type*} [AddCommGroup M] [Module O M] [AddCommGroup V] [Module K V] [Module O V]
    [IsScalarTower O K V] [FiniteDimensional K V] [AddCommGroup W] [Module (IsLocalRing.ResidueField O) W]
    [Fintype I] [Nonempty I] (j : M →ₗ[O] V) (hj : Function.Injective j) (r : M →ₛₗ[IsLocalRing.residue O] W)
    (b : Basis I (IsLocalRing.ResidueField O) W) (v : I → M) (red : ∀ i, r (v i) = b i)
    (dim : Fintype.card I = finrank K V) :
    ∃ (B : Basis I O M) (C : Basis I K V), (∀ i, B i = v i) ∧ ∀ i, C i = j (v i) := by
  apply bases_of_independent_reduction O j hj r v _ dim
  simpa only [red] using b.linearIndependent

/-- A residue-independent family of integral columns has a square evaluation
minor with unit determinant. The row indices are drawn from the given tests. -/
theorem exists_unit_evaluation_minor {R I Q : Type*} [CommRing R] [IsLocalRing R]
    [Fintype I] [DecidableEq I] [Finite Q] (D : Matrix Q I R)
    (ind : LinearIndependent (IsLocalRing.ResidueField R) (D.map (IsLocalRing.residue R)).col) :
    ∃ q : I ↪ Q, IsUnit (D.submatrix q id).det := by
  classical
  let k := IsLocalRing.ResidueField R
  let A := D.map (IsLocalRing.residue R)
  obtain ⟨J, x, hx, span, li⟩ := exists_linearIndependent' k A.row
  let := Fintype.ofFinite Q
  let := Fintype.ofInjective x hx
  have rank : A.rank = Fintype.card I := by
    rw [← Matrix.rank_transpose]
    exact (show LinearIndependent k A.transpose.row from ind).rank_matrix
  have card : Fintype.card J = Fintype.card I := by
    rw [← finrank_span_eq_card li, span, ← Matrix.rank_eq_finrank_span_row, rank]
  let e := Fintype.equivOfCardEq card.symm
  let q : I ↪ Q := e.toEmbedding.trans ⟨x, hx⟩
  refine ⟨q, (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_⟩
  rw [RingHom.map_det]
  apply ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp
    (show LinearIndependent k (((D.submatrix q id).map (IsLocalRing.residue R)).row) from
      li.comp e e.injective))).ne_zero

/-- Evaluation in an invertible square minor interpolates arbitrary values
uniquely over the coefficient ring itself. -/
theorem equiv_of_unit_evaluation_minor {R I Q V : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] [AddCommGroup V] [Module R V] (b : Basis I R V)
    (l : V →ₗ[R] (Q → R)) (q : I → Q)
    (unit : IsUnit (Matrix.of fun i j ↦ l (b j) (q i)).det) :
    ∃ E : V ≃ₗ[R] (I → R), ∀ v i, E v i = l v (q i) := by
  let D := Matrix.of fun i j ↦ l (b j) (q i)
  refine ⟨b.equivFun.trans (D.toLinearEquiv (Pi.basisFun R I) unit), fun v i ↦ ?_⟩
  change (D.toLin (Pi.basisFun R I) (Pi.basisFun R I) (b.equivFun v)) i = _
  rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
  calc
    _ = ∑ t, b.equivFun v t * l (b t) (q i) := Finset.sum_congr rfl fun _ _ ↦ mul_comm ..
    _ = l v (q i) := by
      simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrArg (fun w ↦ l w (q i)) (b.sum_equivFun v)

/-- Frobenius's complex dimension formula for every positive tensor power of a
principal Appell–Humbert datum on the signed half-ideal lattice. -/
theorem finrank_thetaPower {E : Type} [Field E] [CMType E] [WeilData E] (N : ℕ) [NeZero N]
    {χ : (InfinitePlace E × Unit → ℂ) → ℂ}
    (h : IsAppellHumbert (L := realLattice E Unit) (fockForm (InfinitePlace E × Unit)) χ) :
    finrank ℂ (RealComplexForm.thetaSpace (L := realLattice E Unit) (χ ^ N) (N • fockForm (InfinitePlace E × Unit))) =
      N ^ Fintype.card (InfinitePlace E × Unit) := by
  let L := realLattice E Unit
  let B : LatticeForm L := fockForm (InfinitePlace E × Unit)
  let Λ := (N • B).dualLattice
  have hpos : IsPosRiemann B := isPosRiemann_fockForm
  have := hpos.nsmul (NeZero.ne N)
  have hself : B.dualLattice = L := le_antisymm (dualLattice_fockForm_le_realLattice h) h.le_dualLattice
  have hindex : L.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup = (nsmulAddMonoidHom N : Λ →+ Λ).range := by
    ext x
    change (x.val ∈ L) ↔ _
    constructor
    · intro hx
      let y := (N : ℂ)⁻¹ • x.val
      have eq : N • y = x.val := by simp [y, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, NeZero.ne N]
      exact ⟨⟨y, mem_dualLattice_nsmul.mpr (by rw [eq, hself]; exact hx)⟩, Subtype.ext eq⟩
    · rintro ⟨y, rfl⟩
      exact hself ▸ mem_dualLattice_nsmul.mp y.property
  let : IsFullRankLattice Λ := IsAppellHumbert.isFullRankLattice_dualLattice (B := N • B)
  have hs := (h.nsmul N).finrank_thetaSpace_sq
  change _ = (L.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup).index at hs
  rw [hindex] at hs
  change _ = (nsmulAddMonoidHom (α := Λ) N).range.index at hs
  rw [AddSubgroup.index_range_nsmul, ZLattice.rank ℝ] at hs
  have eq : finrank ℝ (InfinitePlace E × Unit → ℂ) = 2 * Fintype.card (InfinitePlace E × Unit) := by
    simp [finrank_pi_fintype, mul_comm]
  rw [eq, mul_comm 2, pow_mul] at hs
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hs

end ERH.VacuumDescent.CubicalFibreModel
