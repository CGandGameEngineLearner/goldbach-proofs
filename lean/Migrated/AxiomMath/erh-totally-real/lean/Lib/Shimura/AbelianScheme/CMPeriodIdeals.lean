module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.NumberTheory.NumberField.FractionalIdeal
public import Mathlib.LinearAlgebra.Countable

/-! # Fractional ideals of full CM periods

A full integral lattice stable under a number field of degree twice the
complex dimension is a fractional ideal multiplied by an invertible diagonal
matrix. Normalizing at any nonzero period gives only countably many lattices.
-/

@[expose] public section

noncomputable section
namespace ERH.CMReduction.Periods
open scoped nonZeroDivisors

open NumberField Module

variable {E J : Type} [Field E] [NumberField E] [Fintype J]
    (φ : J → E →+* ℂ) (dim : finrank ℚ E = 2 * Fintype.card J)

private theorem rankLattice (L : Submodule ℤ (J → ℂ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    finrank ℤ L = 2 * Fintype.card J := by
  rw [ZLattice.rank ℝ, finrank_real_of_complex, Module.finrank_fintype_fun_eq_card]

include dim in
/-- For a marked CM type of the right degree, the integral orbit of a
nonzero period has finite index. In particular the same period is nonzero
at every embedding. -/
theorem finiteIndex_period (L : Submodule ℤ (J → ℂ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (stable : ∀ (a : 𝓞 E) (z : L), (fun i ↦ φ i (a : E) * z.val i) ∈ L)
    (z : L) (nz : z ≠ 0) :
    (∀ i, z.val i ≠ 0) ∧ ∃ n : ℕ, 0 < n ∧
      ∀ y : L, ∃ a : 𝓞 E, ∀ i, (n : ℂ) * y.val i = φ i (a : E) * z.val i := by
  let F : 𝓞 E →+ L := {
    toFun := fun a ↦ ⟨_,stable a z⟩
    map_zero' := Subtype.ext (funext fun i ↦ by simp)
    map_add' := fun a b ↦ Subtype.ext (funext fun i ↦ by simp [add_mul]) }
  have neq : z.val ≠ 0 := fun h ↦ nz (Subtype.ext h)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp neq
  have inj : Function.Injective F := by
    intro a b e
    apply RingOfIntegers.coe_injective
    apply (φ i).injective
    exact mul_right_cancel₀ hi (congrFun (congrArg Subtype.val e) i)
  let M := F.toIntLinearMap.range
  have hM : finrank ℤ M = finrank ℤ L :=
    (LinearMap.finrank_range_of_inj (f := F.toIntLinearMap) inj).trans
      ((RingOfIntegers.rank E).trans (dim.trans (rankLattice L).symm))
  let _ := M.finiteQuotientOfFreeOfRankEq hM
  let n := Nat.card (L ⧸ M)
  have pos : 0 < n := Nat.card_pos
  have clear (y : L) : ∃ a : 𝓞 E, ∀ i, (n : ℂ) * y.val i = φ i (a : E) * z.val i := by
    obtain ⟨a,ha⟩ := M.toAddSubgroup.nsmul_index_mem y
    refine ⟨a, fun i ↦ ?_⟩
    have h := congrFun (congrArg Subtype.val ha) i
    change φ i (a : E) * z.val i = n • y.val i at h
    simpa only [nsmul_eq_mul] using h.symm
  refine ⟨fun j hj ↦ ?_, n,pos,clear⟩
  let πj : (J → ℂ) →ₗ[ℝ] ℂ := LinearMap.proj j
  have killed : Submodule.span ℝ (L : Set (J → ℂ)) ≤ πj.ker := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨a,ha⟩ := clear ⟨x,hx⟩
    change x j = 0
    have eqn : (n : ℂ) * x j = 0 := (ha j).trans (by rw [hj, mul_zero])
    exact (mul_eq_zero.mp eqn).resolve_left (by exact_mod_cast pos.ne')
  rw [IsZLattice.span_top] at killed
  have : πj (fun _ ↦ 1) = 0 := killed (Submodule.mem_top : (fun _ : J ↦ (1 : ℂ)) ∈ ⊤)
  exact one_ne_zero this

include dim in
/-- Normalizing by a nonzero marked period presents the whole lattice
as one invertible fractional ideal containing 1. -/
theorem exists_periodIdeal (L : Submodule ℤ (J → ℂ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (stable : ∀ (a : 𝓞 E) (z : L), (fun i ↦ φ i (a : E) * z.val i) ∈ L)
    (z : L) (nz : z ≠ 0) :
    (∀ i, z.val i ≠ 0) ∧ ∃ I : (FractionalIdeal (𝓞 E)⁰ E)ˣ,
      (1 : E) ∈ (I : FractionalIdeal (𝓞 E)⁰ E) ∧ ∀ w : J → ℂ, w ∈ L ↔
        ∃ a ∈ (I : FractionalIdeal (𝓞 E)⁰ E), w = fun i ↦ φ i a * z.val i := by
  obtain ⟨nonzero,n,pos,clear⟩ := finiteIndex_period φ dim L stable z nz
  let M : Submodule (𝓞 E) E := {
    carrier := {a | (fun i ↦ φ i a * z.val i) ∈ L}
    zero_mem' := by
      change (fun i ↦ φ i 0 * z.val i) ∈ L
      simp only [map_zero, zero_mul, ← Pi.zero_def, Submodule.zero_mem]
    add_mem' := by
      intro a b ha hb
      simpa only [Set.mem_ofPred_eq, map_add, add_mul, ← Pi.add_def] using L.add_mem ha hb
    smul_mem' := by
      intro a b hb
      have h := stable a ⟨_,hb⟩
      change (fun i ↦ φ i ((a : E) * b) * z.val i) ∈ L
      simpa only [map_mul, mul_assoc] using h }
  have one : (1 : E) ∈ M := by simp [M]
  have jnz : ∃ j, z.val j ≠ 0 := Function.ne_iff.mp (fun h ↦ nz (Subtype.ext h))
  obtain ⟨j,hj⟩ := jnz
  let I : FractionalIdeal (𝓞 E)⁰ E := ⟨M, by
    refine ⟨(n : 𝓞 E),mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast pos.ne'),?_⟩
    intro b hb
    obtain ⟨a,ha⟩ := clear ⟨_,hb⟩
    refine ⟨a,(φ j).injective (mul_right_cancel₀ hj ?_)⟩
    simpa [Algebra.smul_def, mul_assoc] using (ha j).symm⟩
  have ne : I ≠ 0 := by
    intro h
    have h1 : (1 : E) ∈ I := one
    exact one_ne_zero ((FractionalIdeal.mem_zero_iff _).mp (h ▸ h1))
  refine ⟨nonzero, Units.mk0 I ne, one, fun w ↦ ⟨fun hw ↦ ?_, ?_⟩⟩
  · obtain ⟨a,ha⟩ := clear ⟨w,hw⟩
    have heq : w = fun i ↦ φ i ((a : E) / n) * z.val i := by
      funext i
      rw [map_div₀, map_natCast]
      rw [div_mul_eq_mul_div, eq_div_iff (show (n : ℂ) ≠ 0 by exact_mod_cast pos.ne')]
      exact (mul_comm ..).trans (ha i)
    refine ⟨_,?_,heq⟩
    change (fun i ↦ φ i ((a : E) / n) * z.val i) ∈ L
    rwa [← heq]
  · rintro ⟨a,ha,rfl⟩
    exact ha

/-- Fractional ideals in a number field admit countably many finite sets of
generators, including in the nonprincipal ideal classes. -/
private theorem countableIdeals (E : Type) [Field E] [NumberField E] :
    Countable (FractionalIdeal (𝓞 E)⁰ E) := by
  classical
  let _ : Countable E := (Module.finBasis ℚ E).equivFun.injective.countable
  choose gen spans using fun I : FractionalIdeal (𝓞 E)⁰ E ↦
    I.fg_of_isNoetherianRing (show (𝓞 E)⁰ ≤ (𝓞 E)⁰ from le_rfl)
  exact Function.Injective.countable (f := gen) fun I K h ↦
    Subtype.ext ((spans I).symm.trans ((congrArg (fun s : Finset E ↦ Submodule.span (𝓞 E) (s : Set E)) h).trans (spans K)))

include dim in
/-- Across all lattices of this type, including all choices of nonzero
marked period, the set of diagonally normalized period lattices is countable. -/
theorem countable_normalizedPeriodLattices :
    {Λ : Set (J → ℂ) | ∃ (L : Submodule ℤ (J → ℂ)) (_ : DiscreteTopology L)
        (_ : IsZLattice ℝ L) (z : L), z ≠ 0 ∧
        (∀ (a : 𝓞 E) (x : L), (fun i ↦ φ i (a : E) * x.val i) ∈ L) ∧
        Λ = {w | (fun i ↦ w i * z.val i) ∈ L}}.Countable := by
  let _ := countableIdeals E
  let image (I : FractionalIdeal (𝓞 E)⁰ E) : Set (J → ℂ) := (fun a : E ↦ fun i ↦ φ i a) '' (I : Set E)
  apply (Set.countable_range image).mono
  rintro _ ⟨L,_,_,z,nz,stable,rfl⟩
  obtain ⟨hnz,I,_,hi⟩ := exists_periodIdeal φ dim L stable z nz
  refine ⟨I,Set.ext fun w ↦ ⟨?_,?_⟩⟩
  · rintro ⟨a,ha,rfl⟩
    exact (hi _).mpr ⟨a,ha,rfl⟩
  · intro hw
    obtain ⟨a,ha,e⟩ := (hi _).mp hw
    exact ⟨a,ha,funext fun i ↦ mul_right_cancel₀ (hnz i) (congrFun e i).symm⟩

end ERH.CMReduction.Periods
