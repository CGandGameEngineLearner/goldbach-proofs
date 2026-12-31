
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.BruhatTits.Vertices
import Mathlib.Algebra.Module.Lattice.Full



namespace LFInfra.BruhatTits
namespace Tree
noncomputable section
open Matrix
open scoped Matrix
open Submodule Module
open scoped Pointwise
variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]

def lattice (R : Type*) [CommRing R] [Algebra R F] (g : G F) : Submodule R (Fin 2 → F) :=
  span R (Set.range g.val.col)

theorem lattice_le (a b : G F) :
    lattice R b ≤ lattice R a ↔ ∃ M : Matrix (Fin 2) (Fin 2) R,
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

theorem lattice_change (a : G F) (u : G R) : lattice R (a * embed F u) = lattice R a := by
  apply le_antisymm ((lattice_le _ _).mpr ⟨u.val,rfl⟩)
  refine (lattice_le _ _).mpr ⟨u⁻¹.val,?_⟩
  exact congrArg Units.val (show a = a * embed F u * embed F u⁻¹ by
    rw [map_inv, mul_inv_cancel_right])

theorem lattice_scale (a : G F) (c : Fˣ) : lattice R (central c * a) = c • lattice R a := by
  rw [lattice, lattice]
  refine Eq.trans ?_ (Submodule.span_smul c (Set.range a.val.col))
  have he : (central c * a).val.col = (fun v => c • v) ∘ a.val.col := by
    funext i j
    exact diagonal_mul (fun _ => c.val) a.val j i
  rw [he, Set.range_comp]
  rfl

variable [IsFractionRing R F]

theorem lattice_full (a : G F) : IsFullLattice F (lattice R a) where
  toIsLattice := IsLattice.of_fg F (fg_span (Set.finite_range _))
  span_eq_top := by
    rw [lattice, span_span_of_tower R]
    exact (linearIndependent_cols_of_det_ne_zero a.det_ne_zero).span_eq_top_of_card_eq_finrank
      (by simp)

theorem lattice_eq {a b : G F} :
    lattice R b = lattice R a ↔ ∃ u : G R, b = a * embed F u := by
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

theorem point_eq_iff_homothetic (a b : G F) :
    point R a = point R b ↔ ∃ c : Fˣ, lattice R b = c • lattice R a := by
  rw [point_eq]
  exact exists_congr fun c => by rw [← lattice_scale, lattice_eq, central_comm]; simp only [mul_assoc]

abbrev Full (R F : Type*) [CommRing R] [Field F] [Algebra R F] :=
  {L : Submodule R (Fin 2 → F) // IsFullLattice F L}

def homothety (R F : Type*) [CommRing R] [Field F] [Algebra R F] : Setoid (Full R F) where
  r L M := ∃ c : Fˣ, M.val = c • L.val
  iseqv := ⟨fun _ => ⟨1,(one_smul _ _).symm⟩,
    fun ⟨c,h⟩ => ⟨c⁻¹,by rw [h,inv_smul_smul]⟩,
    fun ⟨c,h⟩ ⟨d,k⟩ => ⟨d*c,by rw [k,h,mul_smul]⟩⟩

def latticeClass : Vertex R F → Quotient (homothety R F) :=
  Quotient.lift (fun a => Quotient.mk _ ⟨lattice R a,lattice_full a⟩)
    (fun a b h => Quotient.sound ((point_eq_iff_homothetic a b).mp (Quotient.sound h)))

theorem latticeClass_injective : Function.Injective (latticeClass (R := R) (F := F)) := by
  intro x y h
  obtain ⟨a,rfl⟩ := point_surj x
  obtain ⟨b,rfl⟩ := point_surj y
  exact (point_eq_iff_homothetic a b).mpr (Quotient.exact h)

variable [IsDomain R] [IsDiscreteValuationRing R]

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem rank_two (L : Full R F) : finrank R L.val = 2 := by
  have := L.property
  simp [IsFullLattice.finrank_eq F L.val]

theorem lattice_surjective (L : Full R F) : ∃ a : G F, lattice R a = L.val := by
  have := L.property
  have := IsLattice.free F L.val
  have := IsLattice.finite F L.val
  let b := finBasisOfFinrankEq R L.val (rank_two L)
  let B := b.extendOfIsFullLattice F
  let s := Pi.basisFun F (Fin 2)
  let a : G F := ⟨s.toMatrix B,B.toMatrix s,s.toMatrix_mul_toMatrix_flip B,
    B.toMatrix_mul_toMatrix_flip s⟩
  have he : a.val.col = L.val.subtype ∘ b := by
    funext i j
    change s.toMatrix B j i = (b i).val j
    simp [s,B,Basis.toMatrix_apply]
  refine ⟨a,?_⟩
  rw [lattice,he,Set.range_comp,← map_span,b.span_eq,map_subtype_top]

/-- The homogeneous space and the geometric quotient of all full lattices coincide. -/
def verticesEquiv : Vertex R F ≃ Quotient (homothety R F) :=
  Equiv.ofBijective latticeClass ⟨latticeClass_injective,fun x => by
    obtain ⟨L,rfl⟩ := Quotient.exists_rep x
    obtain ⟨a,ha⟩ := lattice_surjective L
    exact ⟨point R a, congrArg (Quotient.mk (homothety R F))
      (show (⟨lattice R a,lattice_full a⟩ : Full R F) = L from Subtype.ext ha)⟩⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem mem_ray_lattice {π : R} (hp : Irreducible π) (m : ℕ) (x : Fin 2 → F) :
    x ∈ lattice R (ray F hp m) ↔
      ∃ r s : R, x 0 = algebraMap R F r ∧ x 1 = algebraMap R F (π^m * s) := by
  rw [lattice,mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c 0,c 1,by simp [ray_val,Fin.sum_univ_two,Algebra.smul_def],
      by simp [ray_val,Fin.sum_univ_two,Algebra.smul_def,mul_comm]⟩
  · rintro ⟨r,s,hr,hs⟩
    refine ⟨![r,s],?_⟩
    funext i
    fin_cases i <;> simp [ray_val,Fin.sum_univ_two,Algebra.smul_def,mul_comm,hr,hs]

end
end Tree
end LFInfra.BruhatTits
