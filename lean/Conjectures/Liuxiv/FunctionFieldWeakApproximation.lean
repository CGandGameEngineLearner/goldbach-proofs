import Conjectures.Liuxiv.UnitAtAlmostAllPlaces
import Conjectures.Liuxiv.FunctionFieldLocalFields
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Algebra.IsOpenUnits

noncomputable section
namespace Liuxiv.FunctionFieldWeakApproximation
open scoped NNReal
open UniformSpace
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {ι : Type*} (P : ι → GlobalFunctionFieldPlace k F)
variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)

private abbrev localRank (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F) :
    (Valued.v : Valuation v.localField v.valSubring.ValueGroup).RankOne := by
  have := v.localValuation_discrete h
  exact Valuation.IsRankOneDiscrete.rankOne _ (show (1 : ℝ≥0) < 2 from one_lt_two)

def realValue (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F) : AbsoluteValue F ℝ := by
  let _ := localRank h v
  exact (Valued.v : Valuation v.localField v.valSubring.ValueGroup).absoluteValue.comp
    v.algebraMap_injective

theorem continuous_toLocal (v : GlobalFunctionFieldPlace k F) :
    Continuous (fun a : WithAbs (realValue h v) =>
      algebraMap F v.localField (WithAbs.equiv _ a)) := by
  let _ := localRank h v
  let _ := Valued.toNormedField v.localField v.valSubring.ValueGroup
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
  rfl

theorem realValue_le_one_iff (v : GlobalFunctionFieldPlace k F) (a : F) :
    realValue h v a ≤ 1 ↔ a ∈ v.valSubring := by
  let _ := localRank h v
  let w : Valuation v.localField v.valSubring.ValueGroup := Valued.v
  change w.norm (algebraMap F v.localField a) ≤ 1 ↔ _
  rw [Valuation.norm_def, NNReal.coe_le_one, ← map_one (Valuation.RankLeOne.hom' w),
    Valuation.RankLeOne.strictMono'.le_iff_le, w.restrict_le_one_iff]
  exact v.mem_localIntegers_iff a

theorem realValue_nontrivial (v : GlobalFunctionFieldPlace k F) :
    (realValue h v).IsNontrivial := by
  obtain ⟨x, hx⟩ : ∃ x : F, x ∉ v.valSubring := by
    by_contra! he
    exact v.ne_top (top_unique fun x _ => he x)
  refine ⟨x, fun h0 => hx (h0.symm ▸ v.valSubring.zero_mem), ?_⟩
  exact fun he => hx ((realValue_le_one_iff h v x).mp he.le)

theorem realValue_equiv_iff (v w : GlobalFunctionFieldPlace k F) :
    (realValue h v).IsEquiv (realValue h w) ↔ v = w := by
  constructor
  · intro he
    apply GlobalFunctionFieldPlace.ext_valSubring
    ext x
    rw [← realValue_le_one_iff h, ← realValue_le_one_iff h]
    exact he.le_one_iff
  · rintro rfl
    exact AbsoluteValue.IsEquiv.rfl

include h in
theorem dense_diagonal [Finite ι] (hp : Function.Injective P) :
    DenseRange (fun x : F => fun i => algebraMap F (P i).localField x) := by
  let a := fun i => realValue h (P i)
  let f := fun i (x : WithAbs (a i)) => algebraMap F (P i).localField (WithAbs.equiv _ x)
  have hd (i : ι) : DenseRange (f i) := by
    intro x
    apply closure_mono _ ((P i).algebraMap_denseRange x)
    rintro _ ⟨y, rfl⟩
    exact ⟨(WithAbs.equiv (a i)).symm y, rfl⟩
  have hd' := AbsoluteValue.denseRange_algebraMap_pi (v := a)
    (fun i => realValue_nontrivial h (P i))
    (fun i j hij he => hij (hp ((realValue_equiv_iff h _ _).mp he)))
  exact (DenseRange.piMap hd).comp hd' (continuous_pi fun i =>
    (continuous_toLocal h (P i)).comp (continuous_apply i))

include h in
theorem simultaneous [Finite ι] (hp : Function.Injective P)
    (U : ∀ i, Set (P i).localField)
    (ho : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ x : F, ∀ i, algebraMap F (P i).localField x ∈ U i := by
  obtain ⟨x, hx⟩ := (dense_diagonal P h hp).exists_mem_open
    (isOpen_set_pi Set.finite_univ (fun i _ => ho i)) (Set.univ_pi_nonempty_iff.mpr hne)
  exact ⟨x, fun i => hx i (Set.mem_univ _)⟩

def integral (P : ι → GlobalFunctionFieldPlace k F) : Subalgebra k F where
  toSubsemiring := (⨅ i, (P i).valSubring.toSubring).toSubsemiring
  algebraMap_mem' c := Subring.mem_iInf.mpr fun i =>
    (P i).valSubring.algebraMap_mem_of_isTrivialOn c

omit [Algebra (RatFunc k) F] in
theorem mem_integral (x : F) : x ∈ integral P ↔ ∀ i, x ∈ (P i).valSubring :=
  Subring.mem_iInf

def coord (P : ι → GlobalFunctionFieldPlace k F) (i : ι) : integral P →ₐ[k] (P i).localIntegers :=
  (P i).integerAlgHom.comp
    { toFun := fun x => ⟨x.val, (mem_integral P _).mp x.property i⟩
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }

omit [Algebra (RatFunc k) F] in
theorem coord_apply (i : ι) (x : integral P) :
    (coord P i x : (P i).localField) = algebraMap F (P i).localField x.val := rfl

include h in
theorem simultaneous_integral [Finite ι] (hp : Function.Injective P)
    (U : ∀ i, Set (P i).localIntegers)
    (ho : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ x : integral P, ∀ i, coord P i x ∈ U i := by
  obtain ⟨x, hx⟩ := simultaneous P h hp (fun i => Subtype.val '' U i)
    (fun i => (P i).localIntegers_open.isOpenEmbedding_subtypeVal.isOpenMap _ (ho i))
    (fun i => (hne i).image _)
  have hm : x ∈ integral P := by
    apply (mem_integral P _).mpr
    intro i
    obtain ⟨y, _, he⟩ := hx i
    exact ((P i).mem_localIntegers_iff _).mp (he ▸ y.property)
  refine ⟨⟨x, hm⟩, fun i => ?_⟩
  obtain ⟨y, hy, he⟩ := hx i
  exact (show y = coord P i ⟨x, hm⟩ from Subtype.ext he) ▸ hy

omit [Algebra (RatFunc k) F] in
theorem ideal_open (v : GlobalFunctionFieldPlace k F) (I : Ideal v.localIntegers)
    (hi : I ≠ ⊥) : IsOpen (I : Set v.localIntegers) := by
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  let e := Homeomorph.mulLeft₀ (x : v.localField) (show (x : v.localField) ≠ 0 from
    fun he => hn (Subtype.ext he))
  apply I.toAddSubgroup.isOpen_of_mem_nhds (g := 0)
  have ho := (e.isOpenMap _ v.localIntegers_open).preimage
    (continuous_subtype_val : Continuous (Subtype.val : v.localIntegers → v.localField))
  refine Filter.mem_of_superset (ho.mem_nhds ?_) ?_
  · exact ⟨0, v.localIntegers.zero_mem, mul_zero _⟩
  · rintro y ⟨z, hz, he⟩
    have hxy : x * (⟨z, hz⟩ : v.localIntegers) = y := Subtype.ext he
    exact hxy ▸ I.mul_mem_right _ hx

variable (I : ∀ i, Ideal (P i).localIntegers)
def reduction (P : ι → GlobalFunctionFieldPlace k F) (I : ∀ i, Ideal (P i).localIntegers) : integral P →ₐ[k] (∀ i, (P i).localIntegers ⧸ I i) :=
  AlgHom.pi fun i => (Ideal.Quotient.mkₐ k (I i)).comp (coord P i)

omit [Algebra (RatFunc k) F] in
theorem reduction_apply (x : integral P) (i : ι) :
    reduction P I x i = Ideal.Quotient.mk (I i) (coord P i x) := rfl

include h in
theorem reduction_surjective [Finite ι] (hp : Function.Injective P)
    (hi : ∀ i, I i ≠ ⊥) : Function.Surjective (reduction P I) := by
  intro a
  choose y hy using fun i => Ideal.Quotient.mk_surjective (a i)
  obtain ⟨x, hx⟩ := simultaneous_integral P h hp (fun i => {z | z - y i ∈ I i})
    (fun i => (ideal_open (P i) (I i) (hi i)).preimage (continuous_id.sub continuous_const))
    (fun i => ⟨y i, by change y i - y i ∈ I i; rw [sub_self]; exact (I i).zero_mem⟩)
  exact ⟨x, funext fun i => (Ideal.Quotient.eq.mpr (hx i)).trans (hy i)⟩

include h in
theorem simultaneous_powers [Finite ι] (hp : Function.Injective P)
    (a : ∀ i, (P i).localIntegers) (n : ι → ℕ) :
    ∃ x : integral P, ∀ i, coord P i x - a i ∈
      IsLocalRing.maximalIdeal (P i).localIntegers ^ n i := by
  let J := fun i => IsLocalRing.maximalIdeal (P i).localIntegers ^ n i
  have hn (i) : J i ≠ ⊥ := by
    have := (P i).localIntegers_dvr h
    exact pow_ne_zero _ (IsDiscreteValuationRing.not_a_field _)
  obtain ⟨x, hx⟩ := reduction_surjective P h J hp hn (fun i => Ideal.Quotient.mk (J i) (a i))
  exact ⟨x, fun i => Ideal.Quotient.eq.mp (congrFun hx i)⟩

include h in
theorem simultaneous_residues [Finite ι] (hp : Function.Injective P)
    (a : ∀ i, (P i).localResidueField) :
    ∃ x : integral P, ∀ i, IsLocalRing.residue (P i).localIntegers (coord P i x) = a i := by
  let J := fun i => IsLocalRing.maximalIdeal (P i).localIntegers
  have hn (i) : J i ≠ ⊥ := by
    have := (P i).localIntegers_dvr h
    exact IsDiscreteValuationRing.not_a_field _
  obtain ⟨x, hx⟩ := reduction_surjective P h J hp hn a
  exact ⟨x, congrFun hx⟩

def diagonalUnits (P : ι → GlobalFunctionFieldPlace k F) : Fˣ →* ∀ i, (P i).localFieldˣ :=
  MonoidHom.pi fun i => Units.map (algebraMap F (P i).localField).toMonoidHom

omit [Algebra (RatFunc k) F] in
theorem diagonalUnits_apply (x : Fˣ) (i : ι) :
    (diagonalUnits P x i).val = algebraMap F (P i).localField x.val := rfl

omit [Algebra (RatFunc k) F] in
theorem open_units (v : GlobalFunctionFieldPlace k F) :
    Topology.IsOpenEmbedding (Units.val : v.localFieldˣ → v.localField) :=
  IsOpenUnits.isOpenEmbedding_unitsVal

include h in
theorem dense_diagonalUnits [Finite ι] (hp : Function.Injective P) :
    DenseRange (diagonalUnits P) := by
  let f := fun i => (Units.val : (P i).localFieldˣ → (P i).localField)
  have ho := Topology.IsOpenEmbedding.piMap (f := f) (fun i => open_units (P i))
  intro x
  apply mem_closure_iff.mpr
  intro U hU hx
  cases isEmpty_or_nonempty ι with
  | inl he => exact ⟨x, hx, 1, Subsingleton.elim _ _⟩
  | inr he =>
    obtain ⟨a, y, hy, ha⟩ := (dense_diagonal P h hp).exists_mem_open
      (ho.isOpenMap U hU) (Set.Nonempty.image _ ⟨x, hx⟩)
    obtain ⟨i⟩ := he
    have hn : a ≠ 0 := by
      intro h0
      apply (y i).ne_zero
      exact (congrFun ha i).trans (by rw [h0, map_zero])
    exact ⟨y, hy, Units.mk0 a hn, ho.injective ha.symm⟩

include h in
theorem character_trivial [Finite ι] (hp : Function.Injective P)
    {C : Type*} [Group C] (χ : (∀ i, (P i).localFieldˣ) →* C)
    (hc : IsOpen (χ.ker : Set (∀ i, (P i).localFieldˣ)))
    (hd : ∀ x : Fˣ, χ (diagonalUnits P x) = 1) : χ = 1 := by
  apply MonoidHom.ext
  intro y
  exact (dense_diagonalUnits P h hp).induction_on (p := fun x => χ x = 1) y
    (χ.ker.isClosed_of_isOpen hc) hd

end Liuxiv.FunctionFieldWeakApproximation
end
