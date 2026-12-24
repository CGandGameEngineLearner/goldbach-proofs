import Conjectures.Bsd.ClosureDotPort03.DOT3_R506_KummerSections

/-! Private pointwise square factor; original Square.lean 122170d7079571c5bd44b72920d0c3481165a918.
Actual accepted GeoA/GeoB coordinate adapters; retained smoothness hypothesis. NEED-PC1. -/
noncomputable section
namespace Conjectures.Bsd.SeedEcTower.Curve
variable {E : Curve}
namespace Proj
section NegAdapters
variable {R : Type} [CommRing R] [IsLocalRing R]
@[simp] theorem pair_neg_R507 (P : E.Proj R) (i : Bool) :
    (-P).kum.pair i = P.kum.pair i := by
  rw [kum_neg]
  cases i <;> rfl

theorem col_neg_pair_R507 (P Q : E.Proj R) (i j : Bool) :
    (P.col (-Q) i).pair j = (P.col Q j).pair i := by
  cases i <;> cases j <;>
    simp [Proj.col, Curve.colK, kum_neg, Kum.col, Kum.g, Kum.h, Kum.r, Kum.pair] <;> ring
end NegAdapters

variable {R : Type} [CommRing R]

private theorem outer {x y : Bool → R} {M : Bool → Bool → R}
    (hx : ∃ i, IsUnit (x i))
    (hcol : ∀ j, ∃ c, ∀ i, M i j = x i * c)
    (hrow : ∀ i, ∃ d, ∀ j, M i j = y j * d)
    (hprim : ∃ j i, IsUnit (M i j)) :
    ∃ u : Rˣ, ∀ i j, M i j = ↑u * (x i * y j) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨d,hd⟩ := hrow k
  let a := ↑hk.unit⁻¹ * d
  have he (i j) : M i j = a * (x i * y j) := by
    obtain ⟨c,hc⟩ := hcol j
    have e : c = a * y j := by
      apply hk.mul_left_cancel
      rw [← hc, hd, ← mul_assoc]
      unfold a
      rw [← mul_assoc, hk.mul_val_inv, one_mul, mul_comm]
    rw [hc, e, mul_left_comm]
  obtain ⟨j,i,hij⟩ := hprim
  rw [he] at hij
  exact ⟨(isUnit_of_mul_isUnit_left hij).unit, he⟩

variable [IsLocalRing R] [E.Smooth R] (P Q : E.Proj R)

theorem sqFactor_exists_R507 :
    ∃ u : Rˣ, ∀ i j, (P.col Q j).pair i =
      ↑u * ((P+Q).kum.pair i * (P-Q).kum.pair j) := by
  apply outer (M := fun i j => (P.col Q j).pair i) (P+Q).kum_prim
    (y := (P-Q).kum.pair) _ _ (exists_col_prim P Q)
  · intro j
    obtain ⟨c,hc⟩ := addRel P Q j
    exact ⟨c, fun i => by rw [hc, Kum.scale_pair]⟩
  · intro i
    obtain ⟨d,hd⟩ := addRel P (-Q) i
    refine ⟨d, fun j => ?_⟩
    rw [← col_neg_pair_R507, hd, Kum.scale_pair, sub_eq_add_neg]

/-- Unit multiplier in the biquadratic matrix law. -/
def sqFactor_R507 : Rˣ := (sqFactor_exists_R507 P Q).choose

theorem col_pair_R507 (i j) :
    (P.col Q j).pair i =
      (P.sqFactor_R507 Q : R) * ((P+Q).kum.pair i * (P-Q).kum.pair j) :=
  (sqFactor_exists_R507 P Q).choose_spec i j

theorem sqFactor_eq_R507 {u : Rˣ}
    (h : ∀ i j, (P.col Q j).pair i =
      (u : R) * ((P+Q).kum.pair i * (P-Q).kum.pair j)) :
    P.sqFactor_R507 Q = u := by
  obtain ⟨i,hi⟩ := (P+Q).kum_prim
  obtain ⟨j,hj⟩ := (P-Q).kum_prim
  apply Units.ext
  apply (hi.mul hj).mul_right_cancel
  rw [← col_pair_R507, h]

@[simp] theorem sqFactor_zero_R507 : P.sqFactor_R507 0 = 1 :=
  sqFactor_eq_R507 _ _ fun i j => by simp [col_zero]

theorem sqFactor_comm_R507 : P.sqFactor_R507 Q = Q.sqFactor_R507 P :=
  sqFactor_eq_R507 _ _ fun i j => by
    rw [col_comm, col_pair_R507, add_comm P, ← neg_sub Q P, pair_neg_R507]

@[simp] theorem zero_sqFactor_R507 : (0 : E.Proj R).sqFactor_R507 P = 1 := by
  rw [sqFactor_comm_R507, sqFactor_zero_R507]

@[simp] theorem sqFactor_neg_R507 : P.sqFactor_R507 (-Q) = P.sqFactor_R507 Q :=
  sqFactor_eq_R507 _ _ fun i j => by
    rw [col_neg_pair_R507, col_pair_R507, sub_neg_eq_add, ← sub_eq_add_neg,
      mul_comm ((P+Q).kum.pair j)]

theorem square_xx_R507 :
    (P.sqFactor_R507 Q : R) * ((P+Q).x * (P-Q).x) =
      Kum.g (E.a : R) E.b P.kum Q.kum :=
  (P.col_pair_R507 Q false false).symm

theorem square_xu_R507 :
    (P.sqFactor_R507 Q : R) * ((P+Q).x * (P-Q).z ^ 2) =
      Kum.h (E.a : R) E.b P.kum Q.kum - 2 * ((P.y * P.z) * (Q.y * Q.z)) :=
  (P.col_pair_R507 Q false true).symm

theorem square_ux_R507 :
    (P.sqFactor_R507 Q : R) * ((P+Q).z ^ 2 * (P-Q).x) =
      Kum.h (E.a : R) E.b P.kum Q.kum + 2 * ((P.y * P.z) * (Q.y * Q.z)) :=
  (P.col_pair_R507 Q true false).symm

theorem square_uu_R507 :
    (P.sqFactor_R507 Q : R) * ((P+Q).z ^ 2 * (P-Q).z ^ 2) =
      (P.x * Q.z ^ 2 - Q.x * P.z ^ 2)^2 :=
  (P.col_pair_R507 Q true true).symm

theorem dup_x_R507 :
    (P.sqFactor_R507 P : R) * (P+P).x =
      P.x^4 - 2 * E.a * P.x^2 * P.z^4 -
        8 * E.b * P.x * P.z^6 + (E.a : R)^2 * P.z^8 := by
  have h := P.square_xx_R507 P
  rw [sub_self, x_zero, mul_one] at h
  rw [h, Kum.g, kum_x, kum_u]
  ring

theorem dup_u_R507 :
    (P.sqFactor_R507 P : R) * (P+P).z ^ 2 = 4 * (P.y * P.z)^2 := by
  have h := P.square_ux_R507 P
  rw [sub_self, x_zero, mul_one] at h
  rw [h, Kum.h, kum_x, kum_u]
  linear_combination -2 * P.z^2 * P.eqn

end Proj
end Conjectures.Bsd.SeedEcTower.Curve
