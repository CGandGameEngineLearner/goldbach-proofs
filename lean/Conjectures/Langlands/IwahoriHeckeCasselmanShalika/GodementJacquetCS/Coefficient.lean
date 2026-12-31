
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Expansion


/-!
# The spherical matrix coefficient on all of GL

Describe the compact-picture functional without choosing coset representatives.
A central dilation reduces finiteness of any orbit to an integral determinant
shell. The function summed over this orbit is the K-fixed section of the
principal series.
-/
noncomputable section
open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.GJ.DVR
open Whittaker
variable {n : ℕ} {F : Type*} [Field F] (V : DVR F)

def points (g : GroupOf n F) : Set (GroupOf n F ⧸ compact V.O n) :=
  QuotientGroup.mk '' doubleCoset V.O g

theorem integral_shell {g : GroupOf n F} (hg : Whittaker.integral V.O g) :
    ∃ d : ℕ, V.Shell d g := by
  obtain ⟨m,u,he,hu,hu'⟩ := V.factor g.val.det g.det_ne_zero
  have h := V.O.mul_mem (det_integral hg) hu'
  rw [he, mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul
    (show V.π ^ m * u ≠ 0 by rw [← he]; exact g.det_ne_zero)), mul_one, V.power_mem] at h
  refine ⟨m.toNat,hg,u,hu,hu',?_⟩
  rw [he, ← zpow_natCast, Int.toNat_of_nonneg h]

theorem central_commute (b : ℤ) (g : GroupOf n F) :
    torus V.π_ne (fun _ => b) * g = g * torus V.π_ne (fun _ => b) := by
  apply Units.ext
  ext i j
  change (Matrix.diagonal (fun _ : Fin n => V.π ^ b) * g.val) i j =
    (g.val * Matrix.diagonal (fun _ : Fin n => V.π ^ b)) i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem points_finite (g : GroupOf n F) : (V.points g).Finite := by
  obtain ⟨b,hb⟩ := V.clear (fun p : Fin n × Fin n => g.val p.1 p.2)
  let a := torus V.π_ne (fun _ : Fin n => b)
  have hi : Whittaker.integral V.O (a*g) := by
    intro i j
    change (Matrix.diagonal (fun _ : Fin n => V.π ^ b) * g.val) i j ∈ _
    rw [Matrix.diagonal_mul]
    exact hb (i,j)
  obtain ⟨d,hd⟩ := V.integral_shell hi
  have hs : (V.points (a*g)).Finite := by
    rw [points, ← V.block_image hd]
    exact (finite_toSet _).image _
  refine (hs.image (fun c => a⁻¹ • c)).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨a • (QuotientGroup.mk x : GroupOf n F ⧸ compact V.O n),
    ⟨a * x, ?_, rfl⟩, inv_smul_smul _ _⟩
  obtain ⟨k,hk,l,hl,rfl⟩ := hx
  exact ⟨k,hk,l,hl,by rw [← mul_assoc, ← mul_assoc, V.central_commute b k, mul_assoc k a g]⟩

def cosetSection (b : ℂ) (z : Fin n → ℂ) (C : GroupOf n F ⧸ compact V.O n) :=
  V.sectionOn b z C.out

theorem section_mk (b : ℂ) (z : Fin n → ℂ) (g : GroupOf n F) :
    V.cosetSection b z (QuotientGroup.mk g) = V.sectionOn b z g := by
  have hk := QuotientGroup.eq.mp (QuotientGroup.out_eq'
    (QuotientGroup.mk g : GroupOf n F ⧸ compact V.O n)).symm
  unfold cosetSection sectionOn
  rw [← V.exponents_right g hk, mul_inv_cancel_left]

def coefficient (b : ℂ) (z : Fin n → ℂ) (g : GroupOf n F) :=
  (∑ C ∈ (V.points_finite g).toFinset, V.cosetSection b z C) / (V.points g).ncard

theorem coefficient_eq (b : ℂ) (z : Fin n → ℂ) {g : GroupOf n F} {d : ℕ}
    (hg : V.Shell d g) : V.coefficient b z g = V.omega b z d g := by
  classical
  have he : (V.points_finite g).toFinset = (V.block d g).image (V.toRight d) := by
    ext C
    simp only [Set.Finite.mem_toFinset, points, ← V.block_image hg, Set.mem_image,
      mem_image, mem_coe]
  have hn : (V.points g).ncard = (V.block d g).card := by
    rw [points, ← V.block_image hg, Set.ncard_image_of_injective _
      (V.toRight_injective n d), Set.ncard_coe_finset]
  rw [coefficient, hn, he, omega, sum_image (V.toRight_injective n d).injOn]
  simp only [toRight, V.section_mk]

theorem coefficient_one (b : ℂ) (z : Fin n → ℂ) :
    V.coefficient b z 1 = 1 := by
  have h : V.Shell 0 (1 : GroupOf n F) :=
    ⟨(compact V.O n).one_mem.1, 1, V.O.one_mem, by simp, by simp⟩
  rw [V.coefficient_eq b z h, V.omega_one]

theorem coefficient_bi (b : ℂ) (z : Fin n → ℂ) (g : GroupOf n F)
    {k l : GroupOf n F} (hk : k ∈ compact V.O n) (hl : l ∈ compact V.O n) :
    V.coefficient b z (k * g * l) = V.coefficient b z g := by
  have e : V.points (k * g * l) = V.points g := by
    rw [points, V.double_eq (g := g) (h := k * g * l) ⟨k,hk,l,hl,rfl⟩]
    rfl
  have he : (V.points_finite (k * g * l)).toFinset = (V.points_finite g).toFinset := by
    ext
    simp only [Set.Finite.mem_toFinset, e]
  rw [coefficient, coefficient, he, e]

end LanglandsAutomorphic.GodementJacquetCS.GJ.DVR
