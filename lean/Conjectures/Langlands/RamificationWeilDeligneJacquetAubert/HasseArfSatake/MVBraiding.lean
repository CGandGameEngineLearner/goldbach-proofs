
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.MVCoherence

/-! # The MV commutativity constraint
Write d for the integral pairing with 2ρ. The diagonal sign after
interchanging two basis vectors cancels the cohomological sign. We
prove this on all matrices, hence also on inhomogeneous vectors.
In type A₁ our coordinate is the fundamental coweight for PGL₂.
The SL₂ cocharacter lattice maps to the even sublattice. -/


noncomputable section

namespace LanglandsGaloisGeo.HasseArfSatake.MV

open scoped DirectSum TensorProduct
open Classical

open scoped MV
open scoped Kronecker
variable {Λ : Type*} [AddCommGroup Λ] {K : Type*} [Field K]
variable {X Y Z X' Y' Z' : Obj Λ}


variable (K) in
def sign (i j : ℤ) : K := (-1 : K) ^ (i*j)

theorem sign_square (i j : ℤ) : sign K i j * sign K i j = 1 := by
  rw [sign, ← mul_zpow, neg_mul_neg, one_mul, one_zpow]

theorem sign_add_left (i j k : ℤ) : sign K (i+j) k = sign K i k * sign K j k := by
  simp only [sign, add_mul, zpow_add₀ (show (-1 : K) ≠ 0 from neg_ne_zero.mpr one_ne_zero)]

theorem sign_add_right (i j k : ℤ) : sign K i (j+k) = sign K i j * sign K i k := by
  simp only [sign, mul_add, zpow_add₀ (show (-1 : K) ≠ 0 from neg_ne_zero.mpr one_ne_zero)]

variable (K) in
def diagonal (X : Obj Λ) (s : X.I → K) : Hom K X X where
  mat := Matrix.diagonal s
  grade _ _ h := Matrix.diagonal_apply_ne _ (fun e => h (congrArg X.wt e))

omit [AddCommGroup Λ] in
theorem diagonal_comp (s t : X.I → K) :
    comp (diagonal K X s) (diagonal K X t) = diagonal K X (fun i => s i * t i) :=
  Hom.ext (Matrix.diagonal_mul_diagonal ..)

omit [AddCommGroup Λ] in
theorem diagonal_one : diagonal K X (fun _ => 1) = ident K X := Hom.ext Matrix.diagonal_one

omit [AddCommGroup Λ] in
theorem diagonal_entry (s : X.I → K) (i : X.I) :
    (diagonal K X s).mat i i = s i := Matrix.diagonal_apply_eq _ _

variable (K X Y) (d : Λ →+ ℤ)

/-- The Koszul sign, written in the target coordinates after swapping. -/
def twist : Hom K (star Y X) (star Y X) :=
  diagonal K (star Y X) fun ji => sign K (d (X.wt ji.2)) (d (Y.wt ji.1))

def koszul : Hom K (star X Y) (star Y X) :=
  comp (twist K X Y d) ((flip X Y).hom K)

def sigmaMV : Hom K (star X Y) (star Y X) :=
  comp (twist K X Y d) (koszul K X Y d)

theorem twist_twice :
    comp (twist K X Y d) (twist K X Y d) = ident K (star Y X) := by
  unfold twist
  rw [diagonal_comp]
  simp only [sign_square]
  exact diagonal_one

theorem sigmaMV_eq :
    sigmaMV K X Y d = (flip X Y).hom K := by
  unfold sigmaMV koszul
  rw [← comp_assoc, twist_twice, ident_comp]

theorem sigmaMV_symmetry :
    comp (sigmaMV K Y X d) (sigmaMV K X Y d) = ident K (star X Y) := by
  rw [sigmaMV_eq, sigmaMV_eq, symmetry]

theorem sigmaMV_hexagon_forward (Z : Obj Λ) :
    comp (comp ((assoc Y Z X).hom K) (sigmaMV K X (star Y Z) d)) ((assoc X Y Z).hom K) =
    comp (comp (tensor (ident K Y) (sigmaMV K X Z d)) ((assoc Y X Z).hom K))
      (tensor (sigmaMV K X Y d) (ident K Z)) := by
  simp only [sigmaMV_eq, hexagon_forward]

theorem sigmaMV_hexagon_reverse (Z : Obj Λ) :
    comp (comp ((assoc Z X Y).symm.hom K) (sigmaMV K (star X Y) Z d))
      ((assoc X Y Z).symm.hom K) =
    comp (comp (tensor (sigmaMV K X Z d) (ident K Y)) ((assoc X Z Y).symm.hom K))
      (tensor (ident K X) (sigmaMV K Y Z d)) := by
  simp only [sigmaMV_eq, hexagon_reverse]

theorem sigmaMV_natural (f : Hom K X X') (g : Hom K Y Y') :
    comp (sigmaMV K X' Y' d) (tensor f g) = comp (tensor g f) (sigmaMV K X Y d) := by
  rw [sigmaMV_eq, sigmaMV_eq, flip_natural]

theorem sigmaMV_pure (x : H K X) (y : H K Y) :
    Hmap (sigmaMV K X Y d) (Htensor K X Y (x ⊗ₜ[K] y)) = Htensor K Y X (y ⊗ₜ[K] x) := by
  funext ⟨j,i⟩
  rw [sigmaMV_eq, Reindex.Hmap_hom, Htensor_apply]
  rw [Htensor_apply]
  exact mul_comm ..

theorem koszul_entry (i : X.I) (j : Y.I) :
    (koszul K X Y d).mat (j,i) (i,j) = sign K (d (X.wt i)) (d (Y.wt j)) := by
  rw [koszul, Reindex.comp_hom_apply]
  exact diagonal_entry (X := star Y X) _ (j,i)

/-- A₁: λ−μ is a nonnegative combination of the simple coroot 2. -/
def domA1 (μ l : ℤ) : Prop := ∃ r : ℕ, μ + 2*(r : ℤ) = l

def pglTwo : Stratum (fun l : ℕ => (l : ℤ)) domA1 1 where
  lower := ⟨Unit, inferInstance, fun _ => -1⟩
  below _ := ⟨1, by decide +revert⟩
  strict _ := by decide +revert

abbrev icOne := IC pglTwo

theorem icOne_dimension : Module.finrank K (H K icOne) = 2 := by
  rw [Module.finrank_pi]; rfl

theorem icOne_koszul :
    (koszul K icOne icOne (AddMonoidHom.id ℤ)).mat (none,none) (none,none) = -1 := by
  refine (koszul_entry K icOne icOne (AddMonoidHom.id ℤ) none none).trans ?_
  change sign K 1 1 = -1
  simp [sign]

theorem icOne_corrected :
    (sigmaMV K icOne icOne (AddMonoidHom.id ℤ)).mat (none,none) (none,none) = 1 := by
  rw [sigmaMV_eq, Reindex.hom_apply]
  exact ite_eq_left (show (flip icOne icOne).e (none,none) = (none,none) from rfl)

/-- In characteristic different from two the underlying vector space
functor cannot preserve the Koszul braiding with its usual tensorator. -/
theorem koszul_obstruction (h : (-1 : K) ≠ 1) :
    Hmap (koszul K icOne icOne (AddMonoidHom.id ℤ)) ≠
      Hmap ((flip icOne icOne).hom K) := by
  intro e
  apply h
  rw [← icOne_koszul, ← icOne_corrected, sigmaMV_eq, faithful e]

/-- For an SL₂ cocharacter k, the pairing with 2ρ is 2k. -/
theorem slTwo_even (k j : ℤ) : sign K (2*k) j = 1 := by
  rw [two_mul, sign_add_left, sign_square]

end LanglandsGaloisGeo.HasseArfSatake.MV
