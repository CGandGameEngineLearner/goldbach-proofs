import Lib.CM.RealUnitPowers
import New.Reduction.Data.PolarizedRaySeparation

/-! # Congruence level for real global units modulo powers

For a number field admitting a real place, a single rational ray level
detects m-th powers of S-units, for any finite S. Choose a prime test for
each class modulo 2m-th powers that fails to be an m-th power. -/

noncomputable section
open NumberField QuotientGroup Set
open scoped Classical
namespace New

variable {K : Type} [Field K] [NumberField K] [Algebra K Ω]
    {S : Set (FinPlace K)} {m : ℕ} [NeZero m]

omit [Algebra K Ω] in
private theorem exists_unit_pow_of_field_pow {x : S.unit K} {y : Kˣ}
    (h : y^m = x.val) : x ∈ (powMonoidHom m : S.unit K →* _).range := by
  refine ⟨⟨y,fun v hv ↦ ?_⟩,Subtype.ext h⟩
  have he := S.unit_valuation_eq_one K x hv
  simpa [← h,NeZero.ne m] using he

/-- Chevalley's unit congruence theorem for a number field with a real place.
A positive integer modulus is constructed for *every* power subgroup of the
S-units, including at powers of two. -/
theorem exists_level_unit_powers_of_real_place (hS : S.Finite) {w : InfinitePlace K} (hw : w.IsReal) :
    ∃ q : ℕ, q ≠ 0 ∧ ∀ x : S.unit K, principalIdele x.val ∈ finiteRayUnits K q →
      x ∈ (powMonoidHom m : S.unit K →* _).range := by
  let n := 2*m
  have : NeZero n := ⟨mul_ne_zero (by decide) (NeZero.ne m)⟩
  let M : Subgroup (S.unit K) := (powMonoidHom m).range
  let N : Subgroup (S.unit K) := (powMonoidHom n).range
  obtain ⟨hfg : Module.Finite ℤ (Additive (S.unit K)),_⟩ := SUnit.dirichlet_unit_theorem hS
  obtain ⟨hindex : N.index ≠ 0,_⟩ :=
    index_range_pow_eq (Y := S.unit K) (n := n) (mod_cast cokerKerIndex_eq_pow_finrank)
  have : N.FiniteIndex := N.finiteIndex_iff.mpr hindex
  let Q := {b : S.unit K ⧸ N // b.out ∉ M}
  have test (b : Q) : ∃ v : FinPlace K,
      ideleAt v (principalIdele b.val.out.val) ∉ (powMonoidHom n).range := by
    by_contra! h
    obtain ⟨y,hy⟩ := exists_pow_of_local_double_powers (m := m) hw h
    exact b.prop (exists_unit_pow_of_field_pow hy)
  choose v hv using test
  let A (b : Q) := (powMonoidHom n).range.comap (ideleAt (v b))
  have hopen (b : Q) : (A b).IsOpen :=
    (isOpen_of_forall_pow_mem (T := (powMonoidHom n : (LocField (v b))ˣ →* _).range) (NeZero.ne n) fun y ↦ ⟨y,rfl⟩).preimage_of_continuous
  obtain ⟨q,hq,hsmall⟩ := exists_finiteRayUnits_subset K
    ((isOpen_iInter_of_finite hopen).mem_nhds (mem_iInter.mpr fun b ↦ (A b).one_mem))
  refine ⟨q,hq,fun x hx ↦ ?_⟩
  by_contra hxm
  obtain ⟨⟨_,y,rfl⟩,he⟩ := mk_out_eq_mul N x
  have hyM : y^n ∈ M := ⟨y^2,pow_mul y 2 m |>.symm⟩
  have hbad : (mk x : S.unit K ⧸ N).out ∉ M := by
    rw [he]
    exact fun hxy ↦ hxm ((Subgroup.mul_mem_cancel_right _ hyM).mp hxy)
  let b : Q := ⟨mk x,hbad⟩
  apply hv b
  change principalIdele b.val.out.val ∈ A b
  rw [show b.val.out.val = x.val * y.val^n from congrArg Subtype.val he,map_mul]
  exact (A b).mul_mem (mem_iInter.mp (hsmall hx) b)
    (by change ideleAt _ (principalIdele (y.val^n)) ∈ (powMonoidHom n).range; simp)

end New
