
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Algebra.Module.Lattice.Full
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.GroupTheory.Coset.Basic



namespace LanglandsGroups.HigherRankBT
namespace Building
noncomputable section
open Matrix
open scoped Matrix

variable {n : ℕ}

abbrev G (n : ℕ) (A : Type*) [CommRing A] := GL (Fin n) A

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
abbrev embed {n : ℕ} (F : Type*) [Field F] [Algebra R F] : G n R →* G n F :=
  GeneralLinearGroup.map (algebraMap R F)
abbrev central {n : ℕ} : Fˣ →* G n F := GeneralLinearGroup.scalar _

theorem central_comm (c : Fˣ) (a : G n F) : central c * a = a * central c :=
  Units.ext (Matrix.scalar_commute c.val (fun _ => Commute.all _ _) a.val).eq

/-- Change of integral basis and simultaneous dilation of both columns. -/
def homotheties (n : ℕ) (R F : Type*) [CommRing R] [Field F] [Algebra R F] : Subgroup (G n F) where
  carrier := {a | ∃ (c : Fˣ) (u : G n R), a = central c * embed F u}
  one_mem' := ⟨1,1, by rw [map_one, map_one, one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨c,u,rfl⟩ ⟨d,v,rfl⟩
    refine ⟨c*d,u*v,?_⟩
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (embed F u), ← central_comm, mul_assoc, mul_assoc]
  inv_mem' := by
    rintro _ ⟨c,u,rfl⟩
    exact ⟨c⁻¹,u⁻¹,by rw [DivisionMonoid.mul_inv_rev, ← map_inv, ← map_inv, central_comm]⟩

/-- A vertex is a basis matrix modulo integral basis changes and homothety.
The lattice interpretation of this quotient is proved in Lattices. -/
abbrev Vertex (n : ℕ) (R F : Type*) [CommRing R] [Field F] [Algebra R F] :=
  G n F ⧸ homotheties n R F

def point (R : Type*) [CommRing R] [Algebra R F] (a : G n F) : Vertex n R F := QuotientGroup.mk a

theorem point_surj (x : Vertex n R F) : ∃ a : G n F, point R a = x :=
  QuotientGroup.mk_surjective x

theorem point_eq {a b : G n F} :
    point R a = point R b ↔ ∃ (c : Fˣ) (u : G n R), b = a * (central c * embed F u) := by
  rw [point, point, QuotientGroup.eq]
  exact exists_congr fun _ => exists_congr fun _ => inv_mul_eq_iff_eq_mul

theorem point_mul (a : G n F) (u : G n R) : point R (a * embed F u) = point R a :=
  (point_eq.mpr ⟨1,u,by rw [map_one, one_mul]⟩).symm

theorem point_central (a : G n F) (c : Fˣ) : point R (central c * a) = point R a :=
  (point_eq.mpr ⟨c,1,by rw [map_one, mul_one, central_comm]⟩).symm

theorem point_smul (a b : G n F) : a • point R b = point R (a * b) := rfl

theorem vertex_stabilizer (a : G n F) : a • point R (1 : G n F) = point R 1 ↔
    ∃ (c : Fˣ) (u : G n R), a = central c * embed F u := by
  rw [point_smul, mul_one, eq_comm, point_eq]
  simp only [one_mul]

open Submodule Module
open scoped Pointwise
variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]

def lattice (R : Type*) [CommRing R] [Algebra R F] (g : G n F) : Submodule R (Fin n → F) :=
  span R (Set.range g.val.col)

theorem lattice_le (a b : G n F) :
    lattice R b ≤ lattice R a ↔ ∃ M : Matrix (Fin n) (Fin n) R,
      b.val = a.val * (algebraMap R F).mapMatrix M := by
  rw [lattice, span_le]
  constructor
  · intro h
    choose c hc using fun i =>
      (mem_span_range_iff_exists_fun R).mp (show b.val.col i ∈ lattice R a from h ⟨i,rfl⟩)
    refine ⟨Matrix.of fun i j => c j i,?_⟩
    ext i j
    simpa [Matrix.mul_apply, Finset.sum_apply, Algebra.smul_def, mul_comm]
      using (congrFun (hc j) i).symm
  · rintro ⟨M,e⟩ _ ⟨j,rfl⟩
    apply (mem_span_range_iff_exists_fun R).mpr
    refine ⟨M.col j,?_⟩
    funext i
    simp [e, Matrix.mul_apply, Finset.sum_apply, Algebra.smul_def, mul_comm]

theorem lattice_change (a : G n F) (u : G n R) : lattice R (a * embed F u) = lattice R a := by
  apply le_antisymm ((lattice_le _ _).mpr ⟨u.val,rfl⟩)
  refine (lattice_le _ _).mpr ⟨u⁻¹.val,?_⟩
  exact congrArg Units.val (show a = a * embed F u * embed F u⁻¹ by
    rw [map_inv, mul_inv_cancel_right])

theorem lattice_scale (a : G n F) (c : Fˣ) : lattice R (central c * a) = c • lattice R a := by
  rw [lattice, lattice]
  refine Eq.trans ?_ (Submodule.span_smul c (Set.range a.val.col))
  have he : (central c * a).val.col = (fun v => c • v) ∘ a.val.col := by
    funext i j
    exact diagonal_mul (fun _ => c.val) a.val j i
  rw [he, Set.range_comp]
  rfl

variable [IsFractionRing R F]

theorem lattice_full [NeZero n] (a : G n F) : IsFullLattice F (lattice R a) where
  toIsLattice := IsLattice.of_fg F (fg_span (Set.finite_range _))
  span_eq_top := by
    rw [lattice, span_span_of_tower R]
    exact (linearIndependent_cols_of_det_ne_zero a.det_ne_zero).span_eq_top_of_card_eq_finrank
      (by simp)

theorem lattice_eq {a b : G n F} :
    lattice R b = lattice R a ↔ ∃ u : G n R, b = a * embed F u := by
  refine ⟨fun h => ?_,fun ⟨u,e⟩ => by rw [e, lattice_change]⟩
  obtain ⟨M,hM⟩ := (lattice_le _ _).mp h.le
  obtain ⟨N,hN⟩ := (lattice_le _ _).mp h.ge
  have he : M * N = 1 := by
    apply Matrix.map_injective (IsFractionRing.injective R F)
    change (algebraMap R F).mapMatrix (M * N) = (algebraMap R F).mapMatrix 1
    rw [map_mul, map_one]
    have hk := hN
    rw [hM,mul_assoc] at hk
    exact (IsUnit.mul_right_inj a.isUnit).mp (hk.symm.trans (mul_one _).symm)
  exact ⟨⟨M,N,he,mul_eq_one_comm.mp he⟩, Units.ext hM⟩

theorem point_eq_iff_homothetic (a b : G n F) :
    point R a = point R b ↔ ∃ c : Fˣ, lattice R b = c • lattice R a := by
  rw [point_eq]
  exact exists_congr fun c => by rw [← lattice_scale, lattice_eq, central_comm]; simp only [mul_assoc]

abbrev Full (n : ℕ) (R F : Type*) [CommRing R] [Field F] [Algebra R F] :=
  {L : Submodule R (Fin n → F) // IsFullLattice F L}

def homothety (n : ℕ) (R F : Type*) [CommRing R] [Field F] [Algebra R F] : Setoid (Full n R F) where
  r L M := ∃ c : Fˣ, M.val = c • L.val
  iseqv := ⟨fun _ => ⟨1,(one_smul _ _).symm⟩,
    fun ⟨c,h⟩ => ⟨c⁻¹,by rw [h,inv_smul_smul]⟩,
    fun ⟨c,h⟩ ⟨d,k⟩ => ⟨d*c,by rw [k,h,mul_smul]⟩⟩

variable [NeZero n]
def latticeClass : Vertex n R F → Quotient (homothety n R F) :=
  Quotient.lift (fun a => Quotient.mk _ ⟨lattice R a,lattice_full a⟩)
    (fun a b h => Quotient.sound ((point_eq_iff_homothetic a b).mp (Quotient.sound h)))

theorem latticeClass_injective : Function.Injective (latticeClass (n := n) (R := R) (F := F)) := by
  intro x y h
  obtain ⟨a,rfl⟩ := point_surj x
  obtain ⟨b,rfl⟩ := point_surj y
  exact (point_eq_iff_homothetic a b).mpr (Quotient.exact h)

variable [IsDomain R] [IsDiscreteValuationRing R]

omit [NeZero n] [IsDomain R] [IsDiscreteValuationRing R] in
theorem rank_lattice (L : Full n R F) : finrank R L.val = n := by
  have := L.property
  simp [IsFullLattice.finrank_eq F L.val]

omit [NeZero n] in
theorem lattice_surjective (L : Full n R F) : ∃ a : G n F, lattice R a = L.val := by
  have := L.property
  have := IsLattice.free F L.val
  have := IsLattice.finite F L.val
  let b := finBasisOfFinrankEq R L.val (rank_lattice L)
  let B := b.extendOfIsFullLattice F
  let s := Pi.basisFun F (Fin n)
  let a : G n F := ⟨s.toMatrix B,B.toMatrix s,s.toMatrix_mul_toMatrix_flip B,
    B.toMatrix_mul_toMatrix_flip s⟩
  have he : a.val.col = L.val.subtype ∘ b := by
    funext i j
    change s.toMatrix B j i = (b i).val j
    simp [s,B,Basis.toMatrix_apply]
  refine ⟨a,?_⟩
  rw [lattice,he,Set.range_comp,← map_span,b.span_eq,map_subtype_top]

/-- The homogeneous space and the geometric quotient of all full lattices coincide. -/
def verticesEquiv : Vertex n R F ≃ Quotient (homothety n R F) :=
  Equiv.ofBijective latticeClass ⟨latticeClass_injective,fun x => by
    obtain ⟨L,rfl⟩ := Quotient.exists_rep x
    obtain ⟨a,ha⟩ := lattice_surjective L
    exact ⟨point R a, congrArg (Quotient.mk (homothety n R F))
      (show (⟨lattice R a,lattice_full a⟩ : Full n R F) = L from Subtype.ext ha)⟩⟩

end
end Building
end LanglandsGroups.HigherRankBT
