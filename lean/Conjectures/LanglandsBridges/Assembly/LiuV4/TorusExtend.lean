import Conjectures.LanglandsBridges.Assembly.LiuV4.AdelicModels
namespace LiuGlobalTransfer.Extension
open ICv RadA
set_option maxHeartbeats 4000000
variable {I J B E A D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field B] [IsAlgClosed B] [Field E] [CommRing A] [CommRing D]
  {S : Set (MvPolynomial (Z I) ℤ)}
  {G₀ : Subgroup (G I B)} {H₀ : Subgroup (G J B)}
noncomputable def diag (w : I → ℤ) (s : Aˣ) : G I A where
  val := Matrix.diagonal fun i => (s ^ w i).val
  inv := Matrix.diagonal fun i => (s ^ w i).inv
  val_inv := by rw [Matrix.diagonal_mul_diagonal];simp [← Matrix.diagonal_one]
  inv_val := by rw [Matrix.diagonal_mul_diagonal];simp [← Matrix.diagonal_one]

theorem mp_diag (e : A →+* D) (w : I → ℤ) (s : Aˣ) :
    mp e (diag w s) = diag w (Units.map e.toMonoidHom s) := by
  apply Units.ext
  ext i j
  change e (Matrix.diagonal _ i j) = Matrix.diagonal _ i j
  simp only [Matrix.diagonal_apply,apply_ite e,map_zero,← map_zpow]
  rfl

theorem allUnits (ι : B →+* E)
    (P : ∀ {R : Type} [CommRing R], Rˣ → R)
    (nat : ∀ {R D : Type} [CommRing R] [CommRing D] (i : R →+* D) (x : Rˣ),
      i (P x) = P (Units.map i.toMonoidHom x))
    (h : ∀ x : Bˣ, P x = 0) (s : Eˣ) : P s = 0 := by
  classical
  by_contra he
  let := ι.toAlgebra
  let A := Algebra.adjoin B ({s.val,s.inv,(P s)⁻¹} : Set E)
  have : Algebra.FiniteType B A := Algebra.FiniteType.adjoin_of_finite (by simp)
  let i := A.val.toRingHom
  have inj : Function.Injective i := fun _ _ h => Subtype.ext h
  let u : Aˣ := ⟨⟨_,Algebra.subset_adjoin (show s.val ∈ ({s.val,s.inv,(P s)⁻¹} : Set E) by simp)⟩,
    ⟨_,Algebra.subset_adjoin (show s.inv ∈ ({s.val,s.inv,(P s)⁻¹} : Set E) by simp)⟩,
    inj s.val_inv,inj s.inv_val⟩
  let v : A := ⟨(P s)⁻¹,Algebra.subset_adjoin (by simp)⟩
  have eq : P u * v = 1 := inj (by
    rw [map_mul,nat,map_one]
    exact mul_inv_cancel₀ he)
  obtain ⟨φ⟩ := ICv.point B A
  have e := congrArg φ eq
  rw [map_mul,nat,h,zero_mul,map_one] at e
  exact zero_ne_one e

theorem diagGood (ι : B →+* E) (w : I → ℤ) (hw : ∀ s : Bˣ, good S (diag w s))
    (s : Eˣ) : good S (diag w s) := by
  intro p hp
  exact allUnits ι (fun {_} [_] z => ev (diag w z) p)
    (by intros;rw [evmap,mp_diag]) (fun z => hw z p hp) s

theorem diagMap (ι : B →+* E) (w : I → ℤ) (v : J → ℤ) (f : Pol I J)
    (hw : ∀ s : Bˣ, applyP f (diag w s) = coord (diag v s))
    (s : Eˣ) (y : G J E) (hy : coord y = applyP f (diag w s)) : y = diag v s := by
  apply Units.ext
  ext i j
  change coord y (true,i,j) = coord (diag v s) (true,i,j)
  rw [hy]
  apply sub_eq_zero.mp
  apply allUnits ι (fun {_} [_] z => applyP f (diag w z) (true,i,j) - coord (diag v z) (true,i,j)) _ _ s
  · intro R D _ _ a z
    rw [map_sub,applyP,evmap,mp_diag]
    have h : a (coord (diag v z) (true,i,j)) = coord (mp a (diag v z)) (true,i,j) := rfl
    rw [h,mp_diag]
    rfl
  · intro z
    rw [hw,sub_self]
end LiuGlobalTransfer.Extension
