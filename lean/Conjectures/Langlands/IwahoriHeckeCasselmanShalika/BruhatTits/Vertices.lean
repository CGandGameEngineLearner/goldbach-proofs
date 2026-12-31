
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.BruhatTits.CartanDecomposition
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.FinCases



namespace LFInfra.BruhatTits
namespace Tree
noncomputable section
open Matrix
open scoped Matrix

abbrev G (A : Type*) [CommRing A] := GL (Fin 2) A

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
abbrev embed (F : Type*) [Field F] [Algebra R F] : G R →* G F :=
  GeneralLinearGroup.map (algebraMap R F)
abbrev central : Fˣ →* G F := GeneralLinearGroup.scalar _

theorem central_comm (c : Fˣ) (a : G F) : central c * a = a * central c :=
  Units.ext (Matrix.scalar_commute c.val (fun _ => Commute.all _ _) a.val).eq

/-- Change of integral basis and simultaneous dilation of both columns. -/
def homotheties (R F : Type*) [CommRing R] [Field F] [Algebra R F] : Subgroup (G F) where
  carrier := {a | ∃ (c : Fˣ) (u : G R), a = central c * embed F u}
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
abbrev Vertex (R F : Type*) [CommRing R] [Field F] [Algebra R F] :=
  G F ⧸ homotheties R F

def point (R : Type*) [CommRing R] [Algebra R F] (a : G F) : Vertex R F := QuotientGroup.mk a

theorem point_surj (x : Vertex R F) : ∃ a : G F, point R a = x :=
  QuotientGroup.mk_surjective x

theorem point_eq {a b : G F} :
    point R a = point R b ↔ ∃ (c : Fˣ) (u : G R), b = a * (central c * embed F u) := by
  rw [point, point, QuotientGroup.eq]
  exact exists_congr fun _ => exists_congr fun _ => inv_mul_eq_iff_eq_mul

theorem point_mul (a : G F) (u : G R) : point R (a * embed F u) = point R a :=
  (point_eq.mpr ⟨1,u,by rw [map_one, one_mul]⟩).symm

theorem point_central (a : G F) (c : Fˣ) : point R (central c * a) = point R a :=
  (point_eq.mpr ⟨c,1,by rw [map_one, mul_one, central_comm]⟩).symm

theorem point_smul (a b : G F) : a • point R b = point R (a * b) := rfl

theorem vertex_stabilizer (a : G F) : a • point R (1 : G F) = point R 1 ↔
    ∃ (c : Fˣ) (u : G R), a = central c * embed F u := by
  rw [point_smul, mul_one, eq_comm, point_eq]
  simp only [one_mul]

def swap (A : Type*) [CommRing A] : G A :=
  ⟨!![0,1;1,0], !![0,1;1,0], by simp [one_fin_two], by simp [one_fin_two]⟩

theorem swap_sq (A : Type*) [CommRing A] : swap A * swap A = 1 :=
  (show swap A * (swap A)⁻¹ = 1 from mul_inv_cancel _)

theorem embed_swap : embed F (swap R) = swap F := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [embed, GeneralLinearGroup.map_apply, swap]

variable [IsFractionRing R F]
  {π : R} (hp : Irreducible π)

def uniform (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    {π : R} (hp : Irreducible π) : Fˣ :=
  Units.mk0 (algebraMap R F π) (mt IsFractionRing.to_map_eq_zero_iff.mp hp.ne_zero)

/-- The standard ray has lattices O ⊕ π^m O. -/
def ray (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    {π : R} (hp : Irreducible π) (m : ℕ) : G F :=
  GeneralLinearGroup.mk'' (diagonal ![1, algebraMap R F π ^ m]) (by
    rw [det_diagonal, Fin.prod_univ_two]
    exact isUnit_one.mul ((uniform F hp).isUnit.pow _))

theorem ray_val (m : ℕ) : (ray F hp m).val = diagonal ![1,(algebraMap R F) π ^ m] := rfl

theorem ray_zero : ray F hp 0 = 1 := by
  apply Units.ext
  rw [ray_val, pow_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem ray_add (m l : ℕ) : ray F hp (m+l) = ray F hp m * ray F hp l := by
  apply Units.ext
  rw [Units.val_mul, ray_val, ray_val, ray_val, diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [pow_add]

theorem ray_flip (m : ℕ) : ray F hp m * swap F * ray F hp m =
    central (uniform F hp ^ m) * swap F := by
  have hc : (central (uniform F hp ^ m)).val = diagonal (fun _ => (algebraMap R F) π ^ m) := rfl
  apply GeneralLinearGroup.ext
  intro i j
  simp only [Units.val_mul, ray_val, hc, mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [swap]

variable [IsDomain R] [IsDiscreteValuationRing R] in
include hp in
theorem unit_power (c : Fˣ) : ∃ (b : ℤ) (u : Rˣ),
    c = uniform F hp ^ b * Units.map ((algebraMap R F)).toMonoidHom u := by
  obtain ⟨x,y,hy,e⟩ := IsFractionRing.div_surjective R c.val
  have hx : x ≠ 0 := by
    intro h
    exact c.ne_zero (by rw [← e,h,map_zero,zero_div])
  obtain ⟨m,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hp
  obtain ⟨l,v,hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero hy) hp
  refine ⟨(m : ℤ) - l,u / v,Units.ext ?_⟩
  rw [← e,hu,hv,zpow_sub,zpow_natCast,zpow_natCast,map_div]
  rw [map_mul, map_mul, map_pow, map_pow, mul_div_mul_comm, mul_comm, Units.val_mul,
    ← div_eq_mul_inv, Units.val_div_eq_div_val, Units.val_div_eq_div_val]
  rfl

omit [IsFractionRing R F] in
theorem embed_central (u : Rˣ) :
    embed F (GeneralLinearGroup.scalar (Fin 2) u) = central (Units.map ((algebraMap R F)).toMonoidHom u) := by
  apply Units.ext
  change (diagonal fun _ : Fin 2 => u.val).map (algebraMap R F) = diagonal (fun _ => (algebraMap R F) u.val)
  ext i j
  by_cases h : i = j <;> simp [h]

theorem normal_matrix (b : ℤ) (m : ℕ) (u v : G R) :
    (central (uniform F hp ^ b) * (embed F u * ray F hp m * embed F v)).val =
    (embed F (u * swap R)).val * diagonal (fun i => (algebraMap R F) π ^ ![b + (m : ℤ), b] i) *
    (embed F (swap R * v)).val := by
  have hn : (algebraMap R F) π ≠ 0 := (uniform F hp).ne_zero
  have hd : (central (uniform F hp ^ b) * ray F hp m).val =
      (swap F).val * diagonal (fun i => (algebraMap R F) π ^ ![b + (m : ℤ), b] i) * (swap F).val := by
    have hc : (central (uniform F hp ^ b)).val = diagonal (fun _ => (algebraMap R F) π ^ b) := by
      change diagonal (fun _ : Fin 2 => (↑(uniform F hp ^ b) : F)) = _
      rw [Units.val_zpow_eq_zpow_val]; rfl
    ext i j
    rw [Units.val_mul, hc, ray_val, diagonal_mul_diagonal, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, swap,
      mul_diagonal, zpow_add₀ hn]
  change _ = (embed F (u * swap R)).val * _ * (embed F (swap R * v)).val
  rw [map_mul, map_mul, embed_swap, ← mul_assoc, ← mul_assoc, central_comm _ (embed F u),
    mul_assoc (embed F u)]
  rw [Units.val_mul, Units.val_mul, hd]
  simp only [Units.val_mul, mul_assoc]

theorem normal_cartan {a : G F} (b : ℤ) (m : ℕ) :
    Cartan π a ![b + m, b] ↔ ∃ u v : G R,
      a = central (uniform F hp ^ b) * (embed F u * ray F hp m * embed F v) := by
  constructor
  · rintro ⟨u,v,h⟩
    refine ⟨u * swap R,swap R * v, Units.ext ?_⟩
    rw [normal_matrix, mul_assoc u, ← mul_assoc (swap R), swap_sq, mul_one, one_mul]
    exact h
  · rintro ⟨u,v,rfl⟩
    exact ⟨u * swap R, swap R * v, normal_matrix hp b m u v⟩

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem normal_exists (a : G F) :
    ∃ (b : ℤ) (m : ℕ) (u v : G R),
      a = central (uniform F hp ^ b) * (embed F u * ray F hp m * embed F v) := by
  obtain ⟨w,hw,h⟩ := cartan_exists hp a
  have hle : w 1 ≤ w 0 := hw (by decide)
  have he : w = ![w 1 + ((w 0 - w 1).toNat : ℤ), w 1] := by
    funext i
    fin_cases i
    · change w 0 = w 1 + ((w 0 - w 1).toNat : ℤ)
      omega
    · rfl
  refine ⟨w 1,(w 0 - w 1).toNat,(normal_cartan hp _ _).mp ?_⟩
  exact he ▸ h

theorem normal_unique {a : G F} {b c : ℤ} {m l : ℕ} {u v s t : G R}
    (h : a = central (uniform F hp ^ b) * (embed F u * ray F hp m * embed F v))
    (k : a = central (uniform F hp ^ c) * (embed F s * ray F hp l * embed F t)) :
    b = c ∧ m = l := by
  have anti (d : ℤ) (r : ℕ) : Antitone ![d + (r : ℤ), d] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, le_refl, Fin.reduceLE]
    omega
  have e := cartan_unique hp (anti b m) (anti c l)
    ((normal_cartan hp b m).mpr ⟨u,v,h⟩) ((normal_cartan hp c l).mpr ⟨s,t,k⟩)
  have h1 : b = c := congrFun e 1
  have h0 : b + (m : ℤ) = c + l := congrFun e 0
  omega

end
end Tree
end LFInfra.BruhatTits
