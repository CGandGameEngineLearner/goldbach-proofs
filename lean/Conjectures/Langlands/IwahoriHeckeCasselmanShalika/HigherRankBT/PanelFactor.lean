
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Elimination
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Count
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

namespace LanglandsGroups.HigherRankBT
noncomputable section
open Matrix
open scoped Matrix

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  {π : R} {n : ℕ}
open Weyl
variable [IsFractionRing R F]

open IsLocalRing
variable {i j : Fin n} {hp : Irreducible π} {a : GL (Fin n) F}

theorem simple_good (s : Simple i j) (ha : Good π a) :
    Good π (((mono F hp (n := n)) (refl i j))⁻¹ * a * (mono F hp (n := n)) (refl i j)) ↔
      Level π (d i j + 1) (a.val i j) := by
  rw [good_conj]
  constructor
  · intro h
    simpa [s.offset,s.ne,sub_eq_add_neg] using h i j
  · intro h k l
    by_cases he : k = i ∧ l = j
    · obtain ⟨rfl,rfl⟩ := he
      simpa [s.offset,s.ne,sub_eq_add_neg] using h
    · exact (ha k l).mono hp (by rw [s.offset,ite_eq_right he]; split <;> omega)

theorem root_conjugate (hp : Irreducible π) (h : i ≠ j) (w : Extended n)
    (hw : 0 ≤ offset w⁻¹ i j) {x : F} (hx : Level π (d i j) x) :
    mono F hp w * root h x * (mono F hp w)⁻¹ ∈ iw π F n hp := by
  have H (y : F) (hy : Level π (d i j) y) :
      Good π (mono F hp w * root h y * (mono F hp w)⁻¹) := by
    rw [← map_inv, ← inv_inv (mono F hp w), ← map_inv, good_conj]
    intro k l
    rw [root_entry]
    apply Level.add
    · by_cases e : k = l
      · subst l
        simpa [offset,d] using Level.one (F := F) π
      · rw [ite_eq_right e]; exact Level.zero _ _
    · split
      · next e => rw [e.1,e.2]; exact hy.mono hp (by omega)
      · exact Level.zero _ _
  refine ⟨H _ hx,?_⟩
  rw [DivisionMonoid.mul_inv_rev, DivisionMonoid.mul_inv_rev, inv_inv, root_inv, ← mul_assoc]
  exact H _ hx.neg

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem panel_inv (s : Simple i j) (ha : a ∈ (iw π F n hp)) (hx : Level π (d i j + 1) (a.val i j)) :
    Level π (d i j + 1) ((a⁻¹).val i j) := by
  let f := fun k => a.val i k * (a⁻¹).val k j
  have H : Level π (d i j + 1) (∑ k ∈ Finset.univ.erase i, f k) := by
    refine Level.sum _ _ fun k hk => ?_
    have hk' := (Finset.mem_erase.mp hk).1
    by_cases e : k = j
    · subst k
      exact (hx.mul hp (ha.2 j j)).mono hp (by simp [d])
    · exact ((ha.1 i k).mul hp (ha.2 k j)).mono hp (by
        unfold Simple at s
        unfold d
        split_ifs <;> omega)
  have he : ∑ k, f k = 0 := by
    change (∑ k, a.val i k * (a⁻¹).val k j) = _
    rw [← Matrix.mul_apply, Units.mul_inv, Matrix.one_apply_ne s.ne]
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i)] at he
  obtain ⟨u,hu⟩ := diag_unit ha i
  have ht : Level π (d i j + 1) (f i) := by rw [eq_neg_of_add_eq_zero_left he]; exact H.neg
  obtain ⟨r,hr⟩ := ht
  refine ⟨↑u⁻¹ * r, ?_⟩
  unfold f at hr
  rw [hu] at hr
  rw [map_mul, mul_left_comm, ← hr, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

theorem panel_iff (s : Simple i j) (ha : a ∈ (iw π F n hp)) :
    ((mono F hp (n := n)) (refl i j))⁻¹ * a * (mono F hp (n := n)) (refl i j) ∈ (iw π F n hp) ↔
      Level π (d i j + 1) (a.val i j) := by
  refine ⟨fun h => (simple_good s ha.1).mp h.1,fun h => ⟨(simple_good s ha.1).mpr h,?_⟩⟩
  rw [DivisionMonoid.mul_inv_rev, DivisionMonoid.mul_inv_rev, inv_inv, ← mul_assoc]
  exact (simple_good s ha.2).mpr (panel_inv s ha h)


theorem deeper_iff (hp : Irreducible π) (z : ℤ) (r : R) :
    Level π (z+1) ((algebraMap R F) π ^ z * (algebraMap R F) r) ↔ residue R r = 0 := by
  rw [level_shift hp, show z+1-z = 1 by omega, residue_eq_zero_iff,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hp, Ideal.mem_span_singleton]
  simp only [Level, zpow_one, ← map_mul, (IsFractionRing.injective R F).eq_iff]
  rfl

/-- Remove the labelled simple root by one integral operation. -/
theorem panel_parameter (s : Simple i j) (ha : a ∈ (iw π F n hp)) :
    ∃ r : R, ∀ t : R,
      ((mono F hp (n := n)) (refl i j))⁻¹ * ((root s.ne ((algebraMap R F) π ^ d i j * (algebraMap R F) t))⁻¹ * a) * (mono F hp (n := n)) (refl i j) ∈ (iw π F n hp) ↔
      residue R t = residue R r := by
  obtain ⟨u,hu⟩ := diag_unit ha j
  obtain ⟨c,hc⟩ := ha.1 i j
  refine ⟨c * ↑u⁻¹,fun t => ?_⟩
  have ht : root s.ne ((algebraMap R F) π ^ d i j * (algebraMap R F) t) ∈ (iw π F n hp) := root_mem hp _ ⟨t,rfl⟩
  rw [panel_iff s (((iw π F n hp)).mul_mem (((iw π F n hp)).inv_mem ht) ha), root_inv, row_op, ite_eq_left rfl, hu, hc,
    neg_mul, mul_assoc, ← map_mul, ← sub_eq_add_neg, ← mul_sub, ← map_sub,
    deeper_iff hp, map_sub, sub_eq_zero]
  have hu' := u.isUnit.map (residue R)
  rw [map_mul, map_mul]
  conv_rhs => rw [← hu'.mul_left_inj]
  rw [mul_assoc (residue R c), ← map_mul _ (↑u⁻¹ : R), Units.inv_mul, map_one, mul_one, eq_comm]

theorem panel_split (s : Simple i j) (ha : a ∈ (iw π F n hp)) :
    ∃ r : R, ∃ b ∈ (iw π F n hp), a * (mono F hp (n := n)) (refl i j) = root s.ne ((algebraMap R F) π ^ d i j * (algebraMap R F) r) * (mono F hp (n := n)) (refl i j) * b := by
  obtain ⟨r,H⟩ := panel_parameter s ha
  exact ⟨r,_,(H r).mpr rfl,by group⟩

theorem residue_panels (hp : Irreducible π) :
    Hecke.Panels (iw π F n hp) (mono F hp) (ResidueField R) := by
  intro i j s
  let u : ResidueField R → R := Function.surjInv residue_surjective
  have hu (t) : residue R (u t) = t := Function.surjInv_eq _ _
  let X := fun t => root s.ne ((algebraMap R F) π ^ d i j * (algebraMap R F) (u t))
  let M := mono F hp (refl i j)
  let J := iw π F n hp
  refine ⟨fun t => X t * M, fun t =>
    ⟨_,root_mem hp s.ne ⟨u t,rfl⟩,1,J.one_mem,(mul_one _).symm⟩,?_⟩
  rintro _ ⟨a,ha,b,hb,rfl⟩
  obtain ⟨r,H⟩ := panel_parameter s ha
  have iff' (t) : (X t * M)⁻¹ * (a * M * b) ∈ J ↔ t = residue R r := by
    rw [show (X t * M)⁻¹ * (a * M * b) = (M⁻¹ * ((X t)⁻¹ * a) * M) * b by group,
      J.mul_mem_cancel_right hb, H, hu]
  exact ⟨_,(iff' _).mpr rfl,fun t ht => (iff' t).mp ht⟩

theorem increasing_cell (s : Simple i j) (w : Extended n)
    (hl : length (w * refl i j) = length w + 1) (ha : a ∈ (iw π F n hp)) :
    Hecke.Cell (iw π F n hp) (mono F hp (n := n)) (w * refl i j) ((mono F hp (n := n)) w * a * (mono F hp (n := n)) (refl i j)) := by
  have hn : 0 ≤ offset w⁻¹ i j := by
    by_contra! h
    have hh := s.descend w⁻¹ h
    rw [← s.inv, ← DivisionMonoid.mul_inv_rev, length_inv, length_inv] at hh
    omega
  obtain ⟨r,b,hb,H⟩ := panel_split s ha
  refine ⟨_,root_conjugate hp s.ne w hn ⟨r,rfl⟩,b,hb,?_⟩
  rw [mul_assoc,H,map_mul]
  group

end
end LanglandsGroups.HigherRankBT
