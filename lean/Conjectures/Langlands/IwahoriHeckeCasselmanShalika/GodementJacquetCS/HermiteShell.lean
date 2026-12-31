
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.HermiteDigits
import Mathlib.GroupTheory.Coset.Basic


/-! # Identification of the actual determinant shell modulo right K -/

noncomputable section
private lemma rzpow_neg {G : Type*} [GroupWithZero G] (a : G) (n : ℤ) : a ^ (-n) = (a ^ n)⁻¹ := zpow_neg a n
open Finset Matrix
namespace LanglandsAutomorphic.GodementJacquetCS.GJ.DVR
open Whittaker
variable {F : Type*} [Field F] {n : ℕ} (D : DVR F)

/-- The determinant has valuation d, and all entries are integral. -/
def Shell (d : ℕ) (g : GroupOf n F) : Prop :=
  integral D.O g ∧ ∃ u : F, u ∈ D.O ∧ u⁻¹ ∈ D.O ∧ g.val.det = D.π ^ d * u

theorem representative_shell (d : ℕ) (x : Hermite n D.q d) :
    D.Shell d (D.representative d x) :=
  ⟨D.representative_integral d x, 1, D.O.one_mem, by simp, by rw [D.representative_det,mul_one]⟩

variable {D} {g h : GroupOf n F} {d : ℕ}

theorem Shell.transfer (a : D.Shell d g) (hk : g⁻¹ * h ∈ compact D.O n) : D.Shell d h := by
  let k := g⁻¹ * h
  have hh : g * k = h := mul_inv_cancel_left _ _
  have hinv : k.val.det⁻¹ = (k⁻¹).val.det := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
  obtain ⟨hg,u,hu,hu',he⟩ := a
  rw [← hh]
  refine ⟨integral_mul hg hk.1, u * k.val.det, D.O.mul_mem hu (det_integral hk.1), ?_, ?_⟩
  · rw [DivisionMonoid.mul_inv_rev, hinv]
    exact D.O.mul_mem (det_integral hk.2) hu'
  · rw [Units.val_mul, det_mul, he, mul_assoc]

theorem Shell.degree (a : D.Shell d g) {m : Fin n → ℕ} (h : g.val.det = D.π ^ (∑ i, m i)) :
    ∑ i, m i = d := by
  obtain ⟨_,u,hu,hu',he⟩ := a
  let s := ∑ i, m i
  rw [h, ← zpow_natCast, ← zpow_natCast D.π d] at he
  have he' : u = D.π ^ ((s : ℤ) - d) := by
    apply mul_left_cancel₀ (zpow_ne_zero (d : ℤ) D.π_ne)
    rw [← he, ← zpow_add₀ D.π_ne, add_sub_cancel]
  rw [he', D.power_mem] at hu
  rw [he', ← rzpow_neg, D.power_mem] at hu'
  change s = d
  omega

theorem Normal.nonnegative {m : Fin n → ℤ} (b : D.Normal m h.val)
    (hh : integral D.O h) (i : Fin n) : 0 ≤ m i := by
  rw [← D.power_mem, ← b.diag]
  exact hh i i

theorem Shell.cover (a : D.Shell d g) :
    ∃ x : Hermite n D.q d, (D.representative d x)⁻¹ * g ∈ compact D.O n := by
  obtain ⟨m,h,b,hk⟩ := D.normal_exists g
  have hs : D.Shell d h := a.transfer (by simpa using (compact D.O n).inv_mem hk)
  let l := fun i => (m i).toNat
  have hl : (fun i => (l i : ℤ)) = m :=
    funext fun i => Int.toNat_of_nonneg (b.nonnegative hs.1 i)
  rw [← hl] at b
  have hd : l ∈ compositions n d := by
    apply (in_degree _ _).mpr
    apply hs.degree
    rw [b.det]
    simp only [zpow_natCast, prod_pow_eq_pow_sum]
  obtain ⟨u,hu⟩ := D.basis_cover b hs.1
  refine ⟨⟨⟨l,hd⟩, D.encode l u⟩, ?_⟩
  change (D.basis l ((D.encode l).symm (D.encode l u)))⁻¹ * g ∈ _
  rw [Equiv.symm_apply_apply, hu]
  exact hk

theorem Shell.unique (a : D.Shell d g) :
    ∃! x : Hermite n D.q d, (D.representative d x)⁻¹ * g ∈ compact D.O n := by
  obtain ⟨x,hx⟩ := a.cover
  refine ⟨x,hx,fun y hy => D.representative_unique ?_⟩
  simpa [mul_assoc] using (compact D.O n).mul_mem hy ((compact D.O n).inv_mem hx)

variable (D)

/-- The actual right K-cosets, with no choice of section in the definition. -/
def Cosets (n d : ℕ) :=
  {C : GroupOf n F ⧸ compact D.O n // ∃ g, D.Shell d g ∧ QuotientGroup.mk g = C}

def toCoset (d : ℕ) (x : Hermite n D.q d) : D.Cosets n d :=
  ⟨QuotientGroup.mk (D.representative d x), _, D.representative_shell d x, rfl⟩

theorem toCoset_bijective (n d : ℕ) :
    Function.Bijective (D.toCoset (n := n) d) := by
  constructor
  · intro x y h
    apply D.representative_unique
    exact QuotientGroup.eq.mp (congrArg Subtype.val h)
  · rintro ⟨C,g,hg,rfl⟩
    obtain ⟨x,hx⟩ := hg.cover
    exact ⟨x, Subtype.ext (QuotientGroup.eq.mpr hx)⟩

def shellEquiv (n d : ℕ) : Hermite n D.q d ≃ D.Cosets n d :=
  Equiv.ofBijective _ (D.toCoset_bijective n d)

end LanglandsAutomorphic.GodementJacquetCS.GJ.DVR
