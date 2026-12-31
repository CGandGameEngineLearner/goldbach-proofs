
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection


namespace LanglandsGroups.HigherRankBT
noncomputable section
open Matrix
open scoped Matrix

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  {π : R} {n : ℕ}

/-- The filtration of a root group in the upper triangular Iwahori. -/
def d (i j : Fin n) : ℤ := if j < i then 1 else 0

def Level (π : R) (a : ℤ) (x : F) : Prop := ∃ r : R, x = (algebraMap R F) π ^ a * (algebraMap R F) r

def Good (π : R) (g : GL (Fin n) F) : Prop := ∀ i j, Level π (d i j) (g.val i j)

variable {a b : ℤ} {x y : F}

theorem Level.zero (π : R) (a : ℤ) : Level π a (0 : F) :=
  ⟨0, by simp⟩

theorem Level.one (π : R) : Level π 0 (1 : F) := ⟨1, by simp⟩

theorem Level.add (hx : Level π a x) (hy : Level π a y) : Level π a (x + y) := by
  obtain ⟨r,rfl⟩ := hx
  obtain ⟨s,rfl⟩ := hy
  exact ⟨r+s, by rw [map_add, mul_add]⟩

theorem Level.neg (hx : Level π a x) : Level π a (-x) := by
  obtain ⟨r,rfl⟩ := hx
  exact ⟨-r, by simp⟩

theorem Level.sum {α : Type*} (s : Finset α) (f : α → F)
    (h : ∀ i ∈ s, Level π a (f i)) : Level π a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Level.zero (F := F) π a
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem Good.one (π : R) : Good π (1 : GL (Fin n) F) := by
  intro i j
  by_cases h : i = j
  · subst j
    simpa [d] using Level.one (F := F) π
  · simpa [Matrix.one_apply, h] using Level.zero (F := F) π (d i j)

variable [IsFractionRing R F]

theorem pi_ne (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (hp : Irreducible π) : algebraMap R F π ≠ 0 :=
  mt IsFractionRing.to_map_eq_zero_iff.mp hp.ne_zero

theorem Level.mul (hp : Irreducible π) (hx : Level π a x) (hy : Level π b y) :
    Level π (a+b) (x*y) := by
  obtain ⟨r,rfl⟩ := hx
  obtain ⟨s,rfl⟩ := hy
  exact ⟨r*s, by rw [map_mul, zpow_add₀ (pi_ne F hp)]; ac_rfl⟩

theorem Level.mono (hp : Irreducible π) (h : Level π a x) (hab : b ≤ a) : Level π b x := by
  obtain ⟨r,rfl⟩ := h
  refine ⟨π ^ (a-b).toNat * r, ?_⟩
  rw [map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← mul_assoc,
    ← zpow_add₀ (pi_ne F hp), add_sub_cancel]

theorem level_unit (hp : Irreducible π) (a b : ℤ) (u : Rˣ) :
    Level π a ((algebraMap R F) π ^ b * (algebraMap R F) u.val) ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨r,hr⟩ := h.mono hp (show b+1 ≤ a by omega)
    rw [zpow_add₀ (pi_ne F hp), zpow_one, mul_assoc, ← map_mul] at hr
    have H := IsFractionRing.injective R F (mul_left_cancel₀ (zpow_ne_zero b (pi_ne F hp)) hr)
    exact hp.not_isUnit (isUnit_of_dvd_unit ⟨r,H⟩ u.isUnit)
  · exact fun h => Level.mono hp ⟨u.val,rfl⟩ h

theorem Good.mul (hp : Irreducible π) {g h : GL (Fin n) F}
    (hg : Good π g) (hh : Good π h) : Good π (g*h) := by
  intro i j
  rw [Units.val_mul, Matrix.mul_apply]
  refine Level.sum _ _ fun k _ => ((hg i k).mul hp (hh k j)).mono hp ?_
  unfold d
  split_ifs <;> omega

/-- The standard Iwahori in the generic fibre. -/
def iw (π : R) (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (n : ℕ) (hp : Irreducible π) : Subgroup (GL (Fin n) F) where
  carrier := {g | Good π g ∧ Good π g⁻¹}
  one_mem' := ⟨Good.one π, by rw [inv_one]; exact Good.one π⟩
  mul_mem' := by
    rintro a b ⟨ha,hA⟩ ⟨hb,hB⟩
    exact ⟨ha.mul hp hb, by rw [DivisionMonoid.mul_inv_rev]; exact hB.mul hp hA⟩
  inv_mem' := by
    rintro a ⟨ha,hA⟩
    exact ⟨hA, by rw [inv_inv]; exact ha⟩

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem factor_entry (hp : Irreducible π) (hx : x ≠ 0) :
    ∃ (z : ℤ) (u : Rˣ), x = (algebraMap R F) π ^ z * (algebraMap R F) u.val := by
  obtain ⟨z,u,h⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hp hx
  exact ⟨z,u, by rw [h, Units.smul_def, Algebra.smul_def, mul_comm]⟩

theorem diag_unit {hp : Irreducible π} {g : GL (Fin n) F} (hg : g ∈ iw π F n hp)
    (i : Fin n) : ∃ u : Rˣ, g.val i i = (algebraMap R F) u.val := by
  have notdeep : ¬ Level π 1 (g.val i i) := by
    intro hi
    have bad : Level π 1 ((g.val * (g⁻¹).val) i i) := by
      rw [Matrix.mul_apply]
      apply Level.sum
      intro j _
      by_cases e : i = j
      · subst j
        exact (hi.mul hp (hg.2 i i)).mono hp (by simp [d])
      · exact ((hg.1 i j).mul hp (hg.2 j i)).mono hp (by unfold d; split_ifs <;> omega)
    rw [Units.mul_inv, Matrix.one_apply_eq] at bad
    have := (level_unit (F := F) hp 1 0 1).mp (by simpa using bad)
    omega
  obtain ⟨z,u,h⟩ := factor_entry hp (show g.val i i ≠ 0 from
    fun e => notdeep (e.symm ▸ Level.zero π 1))
  have h0 := hg.1 i i
  rw [h, level_unit hp] at h0 notdeep
  have hz : z = 0 := by simp [d] at h0; omega
  exact ⟨u, by simpa [hz] using h⟩

end
end LanglandsGroups.HigherRankBT
