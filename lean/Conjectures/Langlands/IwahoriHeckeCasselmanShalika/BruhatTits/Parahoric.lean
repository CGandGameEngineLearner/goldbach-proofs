
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.BruhatTits.Distance
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.Fintype.Option



namespace LFInfra.BruhatTits
namespace Tree
noncomputable section
open Matrix
open scoped Matrix
open IsLocalRing
variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]

def cell (t : R) : G R :=
  ⟨!![t,1;1,0], !![0,1;1,-t], by simp [one_fin_two], by simp [one_fin_two]⟩

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R F]
  {π : R} (hp : Irreducible π)


/-- The upper triangular condition on reduction of an integral basis change. -/
def upper (u : G R) : Prop := (residue R) (u.val 1 0) = 0

theorem fixes_edge (u : G R) :
    point R (embed F u * ray F hp 1) = point R (ray F hp 1) ↔ upper u := by
  rw [same_ray, upper, residue_eq_zero_iff,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hp, Ideal.mem_span_singleton]
  simp only [GeneralLinearGroup.ext_iff, Units.val_mul, ray_val, pow_one,
    mul_diagonal, diagonal_mul, GeneralLinearGroup.map_apply]
  constructor
  · rintro ⟨v,e⟩
    refine ⟨v.val 1 0, IsFractionRing.injective R F ?_⟩
    simpa using e 1 0
  · rintro ⟨t,ht⟩
    let A := !![u.val 0 0,π * u.val 0 1;t,u.val 1 1]
    have hu : IsUnit u.val.det := (GeneralLinearGroup.det u).isUnit
    have hA : IsUnit A.det := by
      rw [det_fin_two, ht] at hu
      simp [A, det_fin_two]
      convert hu using 1
      ring
    refine ⟨GeneralLinearGroup.mk'' A hA,fun i j => ?_⟩
    rw [show (GeneralLinearGroup.mk'' A hA).val = A from rfl]
    fin_cases i <;> fin_cases j <;> simp [A,ht,mul_comm]

/-- As a subgroup of GL₂(O), by restriction of the action on the second endpoint. -/
def iwahori (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    {π : R} (hp : Irreducible π) : Subgroup (G R) :=
  (MulAction.stabilizer (G F) (point R (ray F hp 1))).comap (embed F)

theorem mem_iwahori (u : G R) : u ∈ iwahori F hp ↔ (residue R) (u.val 1 0) = 0 :=
  fixes_edge hp u

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem edge_stabilizer (a : G F) :
    (a • point R (1 : G F) = point R 1 ∧
     a • point R (ray F hp 1) = point R (ray F hp 1)) ↔
    ∃ (c : Fˣ) (u : G R), u ∈ iwahori F hp ∧ a = central c * embed F u := by
  rw [vertex_stabilizer]
  constructor
  · rintro ⟨⟨c,u,rfl⟩,h⟩
    rw [point_smul,mul_assoc,point_central] at h
    exact ⟨c,u,h,rfl⟩
  · rintro ⟨c,u,h,rfl⟩
    exact ⟨⟨_,_,rfl⟩,by rw [point_smul,mul_assoc,point_central]; exact h⟩

def direction (t : Option (ResidueField R)) : G R :=
  match t with
  | none => 1
  | some a => cell (Function.surjInv residue_surjective a)

def step (g : G F) (t : Option (ResidueField R)) : Vertex R F :=
  point R (g * (embed F (direction t) * ray F hp 1))

theorem step_none (g : G F) : step hp g none = point R (g * ray F hp 1) := by
  simp [step,direction]

theorem step_dist (g : G F) (t : Option (ResidueField R)) :
    dist hp (point R g) (step hp g t) = 1 := by
  rw [step, ← mul_assoc, ← point_mul g (direction t),dist_ray]

theorem direction_eq (g : G F) (u v : G R) :
    point R (g * (embed F u * ray F hp 1)) = point R (g * (embed F v * ray F hp 1)) ↔
    upper (u⁻¹ * v) := by
  rw [← point_smul g, ← point_smul g, (MulAction.injective g).eq_iff,
    ← fixes_edge (F := F) hp, map_mul,map_inv,mul_assoc, ← point_smul (embed F u)⁻¹, inv_smul_eq_iff, point_smul, eq_comm]

theorem cell_test (t : R) (u : G R) :
    upper ((cell t)⁻¹ * u) ↔ (residue R) (u.val 0 0) = (residue R) t * (residue R) (u.val 1 0) := by
  simp [upper, cell, Matrix.mul_apply, Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero]

theorem step_inj (g : G F) : Function.Injective (step (R := R) hp g) := by
  have h (t : R) : ¬ upper ((1 : G R)⁻¹ * cell t) := by simp [upper, cell]
  rintro (_|x) (_|y) he
  · rfl
  · exact (h _ ((direction_eq hp g _ _).mp he)).elim
  · exact (h _ ((direction_eq hp g _ _).mp he.symm)).elim
  · have hx := (direction_eq hp g _ _).mp he
    simp only [direction, cell_test, Function.surjInv_eq] at hx
    exact congrArg some (by simpa [cell, Function.surjInv_eq, eq_comm] using hx)

theorem step_surj (g : G F) {y : Vertex R F} (hy : Adj hp (point R g) y) :
    ∃ t, step hp g t = y := by
  obtain ⟨b,rfl⟩ := point_surj y
  obtain ⟨d,u,v,h⟩ := (framed_normal hp _ _ _).mp ((dist_eq hp).mp hy)
  rw [inv_mul_eq_iff_eq_mul.mp h, ← mul_assoc, ← central_comm, mul_assoc, point_central,
    ← mul_assoc g, point_mul]
  by_cases hu : upper u
  · exact ⟨none,(direction_eq hp g 1 u).mpr (by simpa using hu)⟩
  · refine ⟨some ((residue R) (u.val 0 0) / (residue R) (u.val 1 0)), (direction_eq hp g _ _).mpr ?_⟩
    rw [direction, cell_test, Function.surjInv_eq (residue_surjective (R := R)), div_mul_cancel₀ _ hu]

/-- Homogeneous coordinates [1:0] and [t:1] over the residue field. -/
def neighbors (g : G F) : Option (ResidueField R) ≃ {y // Adj hp (point R g) y} :=
  Equiv.ofBijective (fun t => ⟨step hp g t,step_dist hp g t⟩)
    ⟨fun _ _ h => step_inj hp g (congrArg Subtype.val h), fun y => by
      obtain ⟨t,h⟩ := step_surj hp g y.property
      exact ⟨t,Subtype.ext h⟩⟩

theorem regular [Finite (ResidueField R)] (x : Vertex R F) :
    Nat.card {y // Adj hp x y} = Nat.card (ResidueField R) + 1 := by
  obtain ⟨g,rfl⟩ := point_surj x
  let _ := Fintype.ofFinite (ResidueField R)
  rw [← Nat.card_congr (neighbors hp g), Nat.card_eq_fintype_card, Fintype.card_option,
    Nat.card_eq_fintype_card]

end
end Tree
end LFInfra.BruhatTits
