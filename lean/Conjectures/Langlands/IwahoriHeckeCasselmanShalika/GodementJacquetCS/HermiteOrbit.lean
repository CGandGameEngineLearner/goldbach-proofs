
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.HermiteShell


/-!
# Actual double cosets in the determinant shell

The finite sets here are obtained from multiplication by K on both sides.
No choice of partition labels is needed to calculate their contribution.
-/

noncomputable section
open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.GJ.DVR
open Whittaker
variable {F : Type*} [Field F] {n : ℕ} (D : DVR F)

theorem Shell.left {d : ℕ} {g k : GroupOf n F} (a : D.Shell d g)
    (hk : k ∈ compact D.O n) : D.Shell d (k * g) := by
  have h := a.transfer (h := g * k) (by simpa using hk)
  refine ⟨integral_mul hk.1 a.1, ?_⟩
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul_comm]
  exact h.2

theorem Shell.double {d : ℕ} {g h : GroupOf n F} (a : D.Shell d g)
    (hh : h ∈ doubleCoset D.O g) : D.Shell d h := by
  obtain ⟨k,hk,l,hl,rfl⟩ := hh
  exact (a.left D hk).transfer (by rw [inv_mul_cancel_left]; exact hl)

theorem double_self (g : GroupOf n F) : g ∈ doubleCoset D.O g :=
  ⟨1, (compact D.O n).one_mem, 1, (compact D.O n).one_mem, by simp⟩

theorem double_eq {g h : GroupOf n F} (hh : h ∈ doubleCoset D.O g) :
    doubleCoset D.O h = doubleCoset D.O g := by
  obtain ⟨k,hk,l,hl,rfl⟩ := hh
  let K := compact D.O n
  ext x
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨_, K.mul_mem ha hk, _, K.mul_mem hl hb, by simp [mul_assoc]⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨_, K.mul_mem ha (K.inv_mem hk), _, K.mul_mem (K.inv_mem hl) hb,
      by simp [mul_assoc]⟩

open scoped Classical in
def block (d : ℕ) (g : GroupOf n F) : Finset (Hermite n D.q d) :=
  univ.filter fun x => D.representative d x ∈ doubleCoset D.O g

theorem block_mem {d : ℕ} {g : GroupOf n F} {x : Hermite n D.q d} :
    x ∈ D.block d g ↔ D.representative d x ∈ doubleCoset D.O g := by simp [block]

theorem block_nonempty {d : ℕ} {g : GroupOf n F} (a : D.Shell d g) :
    (D.block d g).Nonempty := by
  obtain ⟨x,hx⟩ := a.cover
  refine ⟨x, D.block_mem.mpr ⟨1,(compact D.O n).one_mem,_,
    (compact D.O n).inv_mem hx, ?_⟩⟩
  simp

theorem block_eq {d : ℕ} {g h : GroupOf n F} (hh : h ∈ doubleCoset D.O g) :
    D.block d h = D.block d g := by
  ext x
  rw [D.block_mem, D.block_mem, D.double_eq hh]

/-- The sum in one block runs once over every actual right coset in K g K. -/
def toRight (d : ℕ) (x : Hermite n D.q d) : GroupOf n F ⧸ compact D.O n :=
  QuotientGroup.mk (D.representative d x)

theorem toRight_injective (n d : ℕ) : Function.Injective (D.toRight (n := n) d) :=
  fun _ _ h => D.representative_unique (QuotientGroup.eq.mp h)

theorem block_image {d : ℕ} {g : GroupOf n F} (a : D.Shell d g) :
    D.toRight d '' (D.block d g : Set (Hermite n D.q d)) =
      (QuotientGroup.mk (s := compact D.O n)) '' doubleCoset D.O g := by
  ext C
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_, D.block_mem.mp hx, rfl⟩
  · rintro ⟨h,hh,rfl⟩
    obtain ⟨x,hx⟩ := (a.double D hh).cover
    refine ⟨x, ?_, QuotientGroup.eq.mpr hx⟩
    apply D.block_mem.mpr
    rw [← D.double_eq hh]
    exact ⟨1,(compact D.O n).one_mem,_,(compact D.O n).inv_mem hx,by simp⟩

/-- All distinct double cosets at determinant degree d. -/
def blocks (n d : ℕ) : Finset (Finset (Hermite n D.q d)) :=
  univ.image fun x => D.block d (D.representative d x)

theorem block_fibre {d : ℕ} {B : Finset (Hermite n D.q d)} (hB : B ∈ D.blocks n d) :
    (univ.filter fun x => D.block d (D.representative d x) = B) = B := by
  obtain ⟨y, _, rfl⟩ := mem_image.mp hB
  ext x
  rw [mem_filter, and_iff_right (mem_univ _)]
  constructor
  · intro h
    rw [← h]
    exact D.block_mem.mpr (D.double_self _)
  · intro h
    exact D.block_eq (D.block_mem.mp h)

theorem blocks_nonempty {d : ℕ} {B : Finset (Hermite n D.q d)} (hB : B ∈ D.blocks n d) :
    B.Nonempty := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hB
  exact ⟨x, D.block_mem.mpr (D.double_self _)⟩

end LanglandsAutomorphic.GodementJacquetCS.GJ.DVR
