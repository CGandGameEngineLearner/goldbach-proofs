
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.MVExact

/-! # Which group does the full graded category reconstruct?
Allowing **every** degree-preserving map forces each tensor automorphism
to act on every weight space by a scalar. Tensor compatibility makes the
scalars a character of the coweight lattice, and every such character
works. Thus in the lattice case one recovers the points of the dual
torus. A nonabelian dual group needs a smaller set of arrows than this
full graded target of the MV functor. -/


noncomputable section

namespace LanglandsGaloisGeo.HasseArfSatake.MV

open scoped DirectSum TensorProduct
open Classical


open scoped MV

variable {Λ : Type*} [AddCommGroup Λ] {K : Type*} [Field K] {d : Λ →+ ℤ}
  {X Y : Obj Λ}

/-- Evaluation in an individual basis coordinate is a graded map to a line. -/
def coordinate (K : Type*) [Field K] (X : Obj Λ) (i : X.I) : Hom K X (line (X.wt i)) where
  mat := Matrix.of fun _ j => if j = i then 1 else 0
  grade _ j h := ite_eq_right (show j ≠ i from fun e => h (congrArg X.wt e.symm))

omit [AddCommGroup Λ] in
theorem coordinate_apply (i : X.I) (x : H K X) :
    Hmap (coordinate K X i) x = fun _ => x i := by
  funext u
  change ∑ j, (if j = i then (1 : K) else 0) * x j = x i
  simp

def act (a : (realization K d).Aut) (X : Obj Λ) : H K X ≃ₗ[K] H K X :=
  (realization K d).component X a

def scalar (a : (realization K d).Aut) (μ : Λ) : K :=
  act a (line μ) (fun _ => 1) ()

theorem scalar_ne_zero (a : (realization K d).Aut) (μ : Λ) : scalar a μ ≠ 0 := by
  intro h
  have e : act a (line μ) (fun _ => 1) = act a (line μ) 0 := by
    rw [map_zero]
    funext u
    exact h
  exact one_ne_zero (congrFun ((act a (line μ)).injective e) ())

theorem scalar_zero (a : (realization K d).Aut) : scalar a 0 = 1 :=
  congrFun ((realization K d).unit_fixed a 1) ()

theorem act_coordinate (a : (realization K d).Aut) (X : Obj Λ) (x : H K X) (i : X.I) :
    act a X x i = scalar a (X.wt i) * x i := by
  have e : act a (line (X.wt i)) (Hmap (coordinate K X i) x) =
      Hmap (coordinate K X i) (act a X x) :=
    aut_natural K d a (X := X) (Y := line (X.wt i)) (coordinate K X i) x
  rw [coordinate_apply, coordinate_apply] at e
  have eq : (fun _ : (line (X.wt i)).I => x i) = x i • (fun _ => (1 : K)) := by
    funext j; exact (mul_one _).symm
  rw [eq, map_smul] at e
  exact (congrFun e.symm ()).trans (mul_comm ..)

theorem scalar_add (a : (realization K d).Aut) (μ ν : Λ) :
    scalar a (μ+ν) = scalar a μ * scalar a ν := by
  let x : H K (line μ) := fun _ => 1
  let y : H K (line ν) := fun _ => 1
  have e : act a (star (line μ) (line ν))
      (Htensor K (line μ) (line ν) (x ⊗ₜ[K] y)) =
      Htensor K (line μ) (line ν)
        (act a (line μ) x ⊗ₜ[K] act a (line ν) y) :=
    aut_tensor K d a (line μ) (line ν) x y
  let i : (line μ).I := ()
  let j : (line ν).I := ()
  have h := congrFun e (i,j)
  rw [act_coordinate, Htensor_apply, Htensor_apply] at h
  change scalar a (μ+ν) * (1*1) = scalar a μ * scalar a ν at h
  simpa using h

abbrev Torus (K : Type*) [Field K] (Λ : Type*) [AddCommGroup Λ] :=
  Multiplicative Λ →* Kˣ

def character (a : (realization K d).Aut) : Torus K Λ where
  toFun m := Units.mk0 _ (scalar_ne_zero a m.toAdd)
  map_one' := Units.ext (scalar_zero a)
  map_mul' m n := Units.ext (scalar_add a m.toAdd n.toAdd)

theorem character_val (a : (realization K d).Aut) (μ : Λ) :
    (character a (Multiplicative.ofAdd μ) : K) = scalar a μ := rfl

def weightScale (χ : Torus K Λ) (X : Obj Λ) : H K X ≃ₗ[K] H K X where
  toFun x i := (χ (Multiplicative.ofAdd (X.wt i)) : K) * x i
  invFun x i := (↑((χ (Multiplicative.ofAdd (X.wt i)))⁻¹) : K) * x i
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' x y := by funext i; exact mul_add ..
  map_smul' r x := by funext i; exact mul_left_comm ..

theorem scale_natural (χ : Torus K Λ) (f : Hom K X Y) (x : H K X) :
    weightScale χ Y (Hmap f x) = Hmap f (weightScale χ X x) := by
  funext j
  change (χ (Multiplicative.ofAdd (Y.wt j)) : K) * (∑ i, f.mat j i * x i) =
    ∑ i, f.mat j i * ((χ (Multiplicative.ofAdd (X.wt i)) : K) * x i)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : Y.wt j = X.wt i
  · rw [e, mul_left_comm]
  · rw [f.grade j i e, zero_mul, mul_zero, zero_mul]

theorem scale_unit (χ : Torus K Λ) (r : K) :
    weightScale χ (unitObj Λ) (Hunit Λ K r) = Hunit Λ K r := by
  funext u
  change (χ 1 : K) * r = r
  simp

theorem scale_tensor (χ : Torus K Λ) (x : H K X) (y : H K Y) :
    weightScale χ (star X Y) (Htensor K X Y (x ⊗ₜ[K] y)) =
      Htensor K X Y (weightScale χ X x ⊗ₜ[K] weightScale χ Y y) := by
  funext ⟨i,j⟩
  change (χ (Multiplicative.ofAdd (X.wt i) * Multiplicative.ofAdd (Y.wt j)) : K) *
    Htensor K X Y (x ⊗ₜ[K] y) (i,j) = _
  rw [map_mul, Units.val_mul, Htensor_apply, Htensor_apply, mul_mul_mul_comm]
  rfl


variable (d) in
def torusAction (χ : Torus K Λ) : (realization K d).Aut := by
  refine ⟨fun X => weightScale χ X, ?_, ?_, ?_⟩
  · rintro X Y _ ⟨f,rfl⟩ x
    exact scale_natural χ (X := X) (Y := Y) f x
  · exact scale_unit χ
  · intro X Y x y
    exact scale_tensor χ (X := X) (Y := Y) x y

theorem torusAction_character (a : (realization K d).Aut) :
    torusAction d (character a) = a := by
  apply Subtype.ext
  funext X
  apply LinearEquiv.ext
  intro x
  exact funext fun i => (act_coordinate a X x i).symm

theorem character_torusAction (χ : Torus K Λ) : character (torusAction d χ) = χ := by
  apply MonoidHom.ext
  intro m
  apply Units.ext
  change (χ m : K) * 1 = (χ m : K)
  exact mul_one _

theorem character_mul (a b : (realization K d).Aut) :
    character (a*b) = character a * character b := by
  apply MonoidHom.ext
  intro m
  apply Units.ext
  exact act_coordinate a (line m.toAdd) (act b (line m.toAdd) (fun _ => 1)) ()

variable (K d) in
/-- The full category of graded spaces reconstructs precisely the character
group of the coweight group, on K-points. -/
def torusEquiv : (realization K d).Aut ≃* Torus K Λ where
  toFun := character
  invFun := torusAction d
  left_inv := torusAction_character
  right_inv := character_torusAction (d := d)
  map_mul' := character_mul

theorem aut_comm (a b : (realization K d).Aut) : a*b = b*a := by
  apply (torusEquiv K d).injective
  rw [map_mul, map_mul]
  apply MonoidHom.ext
  intro m
  exact mul_comm ((torusEquiv K d) a m) ((torusEquiv K d) b m)

end LanglandsGaloisGeo.HasseArfSatake.MV

