
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Lattices



namespace LanglandsGroups.HigherRankBT.Building
noncomputable section
open Matrix
open scoped Matrix Pointwise

variable {n : ℕ} {R F : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]
  {π : R} (hp : Irreducible π)

/-- A basis matrix whose columns are scaled by the specified powers. -/
def diagFrame (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    {π : R} (hp : Irreducible π) (x : Fin n → ℤ) : G n F :=
  GeneralLinearGroup.mk'' (diagonal (fun i => algebraMap R F π ^ x i)) (by
    rw [det_diagonal]
    have hn : algebraMap R F π ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp hp.ne_zero
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ hn))

theorem diag_val (x : Fin n → ℤ) :
    (diagFrame F hp x).val = diagonal (fun i => (algebraMap R F) π ^ x i) := rfl

theorem diag_zero : diagFrame F hp (0 : Fin n → ℤ) = 1 := by
  apply Units.ext
  simp [diag_val]

omit [IsFractionRing R F] in
theorem lattice_left (c a b : G n F) :
    lattice R (c * b) ≤ lattice R (c * a) ↔ lattice R b ≤ lattice R a := by
  rw [lattice_le, lattice_le]
  apply exists_congr
  intro M
  rw [Units.val_mul, Units.val_mul, mul_assoc]
  exact IsUnit.mul_right_inj c.isUnit

omit [IsFractionRing R F] in
theorem lattice_left_eq (c a b : G n F) :
    lattice R (c * b) = lattice R (c * a) ↔ lattice R b = lattice R a := by
  rw [le_antisymm_iff, lattice_left, lattice_left, ← le_antisymm_iff]

theorem diag_inclusion (x y : Fin n → ℤ) (a : G n F) :
    lattice R (a * diagFrame F hp y) ≤ lattice R (diagFrame F hp x) ↔
      ∀ i j, ∃ r : R, a.val i j = (algebraMap R F) π ^ (x i - y j) * (algebraMap R F) r := by
  have hn : (algebraMap R F) π ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp hp.ne_zero
  have aux (i j : Fin n) (r : R) :
      a.val i j * (algebraMap R F) π ^ y j = (algebraMap R F) π ^ x i * (algebraMap R F) r ↔
      a.val i j = (algebraMap R F) π ^ (x i - y j) * (algebraMap R F) r := by
    rw [← mul_left_inj' (zpow_ne_zero (y j) hn) (a := a.val i j),
      mul_right_comm ((algebraMap R F) π ^ (x i - y j)), ← zpow_add₀ hn, sub_add_cancel]
  rw [lattice_le, Units.val_mul, diag_val, diag_val]
  constructor
  · rintro ⟨M,e⟩ i j
    refine ⟨M i j,(aux _ _ _).mp ?_⟩
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) F => A i j) e
    simpa only [mul_diagonal,diagonal_mul,RingHom.mapMatrix_apply,Matrix.map_apply] using h
  · intro h
    choose m hm using h
    refine ⟨Matrix.of m,?_⟩
    ext i j
    rw [mul_diagonal,diagonal_mul]
    exact (aux i j _).mpr (hm i j)

def uniform (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    {π : R} (hp : Irreducible π) : Fˣ :=
  Units.mk0 (algebraMap R F π) (mt IsFractionRing.to_map_eq_zero_iff.mp hp.ne_zero)

theorem diag_shift (x : Fin n → ℤ) (k : ℤ) :
    central (uniform F hp ^ k) * diagFrame F hp x = diagFrame F hp (fun i => k + x i) := by
  apply Units.ext
  rw [Units.val_mul,diag_val,diag_val]
  change diagonal (fun _ => (↑(uniform F hp ^ k) : F)) * _ = _
  rw [diagonal_mul_diagonal,Units.val_zpow_eq_zpow_val]
  exact congrArg diagonal (funext fun _ => (zpow_add₀ (uniform F hp).ne_zero _ _).symm)

theorem lattice_shift (a : G n F) (x : Fin n → ℤ) (k : ℤ) :
    lattice R (a * diagFrame F hp (fun i => k + x i)) =
    uniform F hp ^ k • lattice R (a * diagFrame F hp x) := by
  rw [← diag_shift, ← mul_assoc, ← central_comm, mul_assoc, lattice_scale]

/-- Coordinates modulo the simultaneous integer shift. -/
def coordinates (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    {π : R} (hp : Irreducible π) (g : G n F) (x : Fin n → ℤ) : Vertex n R F :=
  point R (g * diagFrame F hp x)

def apartment (hp : Irreducible π) (g : G n F) : Set (Vertex n R F) :=
  Set.range (coordinates F hp g)

theorem coordinates_shift (g : G n F) (x : Fin n → ℤ) (k : ℤ) :
    coordinates F hp g (fun i => k + x i) = coordinates F hp g x := by
  symm
  exact (point_eq_iff_homothetic _ _).mpr ⟨_,lattice_shift hp g x k⟩

/-- The standard chamber in decreasing lattice order, including both period endpoints. -/
def cut (k : ℕ) (i : Fin n) : ℤ := if i.val + k < n then 0 else 1

theorem cut_zero : (cut 0 : Fin n → ℤ) = 0 := by
  funext i
  simp [cut,i.isLt]

theorem cut_end : (cut n : Fin n → ℤ) = fun _ => 1 := by
  funext i
  simp [cut]

def chain (hp : Irreducible π) (g : G n F) (k : ℕ) :=
  lattice R (g * diagFrame F hp (cut k))

theorem chain_start (g : G n F) : chain hp g 0 = lattice R g := by
  rw [chain,cut_zero,diag_zero,mul_one]

theorem chain_period (g : G n F) : chain hp g n = uniform F hp • chain hp g 0 := by
  unfold chain
  rw [cut_end,cut_zero]
  simpa using lattice_shift hp g 0 1

def chamber (hp : Irreducible π) (g : G n F) : Set (Vertex n R F) :=
  Set.range fun k : Fin n => coordinates F hp g (cut k.val)

theorem chamber_subset (g : G n F) : chamber hp g ⊆ apartment hp g := by
  rintro _ ⟨k,rfl⟩
  exact ⟨_,rfl⟩

theorem chamber_base [NeZero n] (g : G n F) : point R g ∈ chamber hp g := by
  refine ⟨0,?_⟩
  simp [coordinates,cut_zero,diag_zero]

theorem chamber_smul (a b : G n F) : chamber hp (a * b) = (fun x => a • x) '' chamber hp b := by
  rw [chamber, chamber, ← Set.range_comp]
  simp only [Function.comp_def, coordinates,point_smul,mul_assoc]

end
end LanglandsGroups.HigherRankBT.Building

