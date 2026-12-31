
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.PanelFactor
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Convolution


namespace LanglandsGroups.HigherRankBT
noncomputable section
open Matrix
open scoped Matrix

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  {π : R} {n : ℕ}
open Weyl
variable [IsFractionRing R F]

open IsLocalRing
variable {i j : Fin n} (hp : Irreducible π) {a : GL (Fin n) F}

theorem refl_inv (s : Simple i j) :
    ((mono F hp (n := n)) (refl i j))⁻¹ = (mono F hp (n := n)) (refl i j) := by rw [← map_inv,s.inv]

/-- Conjugating the positive simple root by the monomial reflection. -/
theorem opposite_root (s : Simple i j) (r : R) :
    (mono F hp (n := n)) (refl i j) * root s.ne ((algebraMap R F) π ^ d i j * (algebraMap R F) r) * (mono F hp (n := n)) (refl i j) =
      root (Ne.symm s.ne) (((algebraMap R F) π ^ d i j)⁻¹ * (algebraMap R F) r) := by
  apply Units.ext
  ext k l
  obtain ⟨k,rfl⟩ := (back (refl i j)).surjective k
  obtain ⟨l,rfl⟩ := (back (refl i j)).surjective l
  have E (b : GL (Fin n) F) : (mono F hp (n := n)) (refl i j) * b = ((mono F hp (n := n)) (refl i j))⁻¹ * b := by rw [refl_inv hp s]
  rw [E]
  rw [conj_apply,root_entry,root_entry]
  have ei (k : Fin n) : back (refl i j) k = j ↔ k = i := by
    simp [back_refl, ← Equiv.eq_symm_apply]
  have ej (k : Fin n) : back (refl i j) k = i ↔ k = j := by
    simp [back_refl, ← Equiv.eq_symm_apply]
  simp only [Equiv.apply_eq_iff_eq,ei,ej]
  by_cases e : k = l
  · subst l
    simp [show ¬(k = i ∧ k = j) by grind [Simple.ne], sub_self]
  by_cases f : k = i ∧ l = j
  · obtain ⟨rfl,rfl⟩ := f
    simp only [weight_refl, e, Ne.symm e, ↓reduceIte, d, zpow_zero, inv_one, mul_one,
      true_and, zero_add, sub_eq_add_neg, zpow_add₀ (pi_ne F hp), zpow_neg]
    rw [mul_assoc, inv_mul_cancel_left₀ (zpow_ne_zero _ (pi_ne F hp))]
  · simp [f,e]

/-- Two elementary operations on the opposite root produce a monomial.
With the upper triangular convention the affine root has depth one. -/
theorem rank_one_identity (s : Simple i j) (u : Rˣ) :
    let z := (algebraMap R F) π ^ d i j * (algebraMap R F) (↑u⁻¹)
    let t := fun k : Fin n => if k = i then -u⁻¹ else if k = j then u else 1
    root s.ne (-z) * root (Ne.symm s.ne) (((algebraMap R F) π ^ d i j)⁻¹ * (algebraMap R F) u.val) * root s.ne (-z) =
      unitDiag F t * (mono F hp (n := n)) (refl i j) := by
  intro z t
  have hz : z * (((algebraMap R F) π ^ d i j)⁻¹ * (algebraMap R F) u.val) = 1 := by
    unfold z
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (zpow_ne_zero _ (pi_ne F hp)),
      ← map_mul, Units.inv_mul, map_one, one_mul]
  have hne := s.ne
  apply Units.ext
  ext k l
  rw [col_op,row_op,row_op,root_entry,root_entry,root_entry,root_entry,Units.val_mul]
  change _ = (diagonal (fun k => (algebraMap R F) (t k).val) * ((mono F hp (n := n)) (refl i j)).val) k l
  rw [diagonal_mul,mono_apply,back_refl,weight_refl]
  rcases eq_or_ne k i with rfl | hki
  · by_cases el : l = j
    · subst l; simp [hne,Ne.symm hne,t,hz]; simp [z,d,mul_comm]; split <;> rfl
    · simp [hne,el,Ne.symm el,t,hz]; split_ifs <;> grind
  rcases eq_or_ne k j with rfl | hkj
  · by_cases el : l = i
    · subst l; simp [hki,Ne.symm hki,t,d,mul_comm]
    · simp [hki,el,Ne.symm el,t,hz]; split_ifs <;> grind
  · simp [hki,hkj,Equiv.swap_apply_of_ne_of_ne hki hkj,t]

theorem unit_return (s : Simple i j) (u : Rˣ) :
    Hecke.Cell (iw π F n hp) (mono F hp (n := n)) (refl i j) ((mono F hp (n := n)) (refl i j) * root s.ne ((algebraMap R F) π ^ d i j * (algebraMap R F) u.val) * (mono F hp (n := n)) (refl i j)) := by
  rw [opposite_root hp s]
  let z := (algebraMap R F) π ^ d i j * (algebraMap R F) (↑u⁻¹)
  let t := fun k : Fin n => if k = i then -u⁻¹ else if k = j then u else 1
  have hz : root s.ne z ∈ (iw π F n hp) := root_mem hp _ ⟨↑u⁻¹,rfl⟩
  refine ⟨_,((iw π F n hp)).mul_mem hz (unitDiag_mem hp t),_,hz,?_⟩
  have H := rank_one_identity (F := F) hp s u
  change root s.ne (-z) * _ * root s.ne (-z) = unitDiag F t * (mono F hp (n := n)) (refl i j) at H
  rw [← root_inv] at H
  rw [mul_assoc (root s.ne z) (unitDiag F t), ← H]
  group

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem reflection_square (s : Simple i j) (ha : a ∈ (iw π F n hp)) :
    (mono F hp (n := n)) (refl i j) * a * (mono F hp (n := n)) (refl i j) ∈ (iw π F n hp) ∨
      Hecke.Cell (iw π F n hp) (mono F hp (n := n)) (refl i j) ((mono F hp (n := n)) (refl i j) * a * (mono F hp (n := n)) (refl i j)) := by
  obtain ⟨r,b,hb,h⟩ := panel_split s ha
  rw [mul_assoc, h, ← mul_assoc, ← mul_assoc]
  by_cases hu : IsUnit r
  · obtain ⟨u,rfl⟩ := hu
    right
    simpa only [one_mul] using (unit_return (F := F) hp s u).sandwich ((iw π F n hp)).one_mem hb
  · left
    apply ((iw π F n hp)).mul_mem _ hb
    have hh := (panel_iff s (root_mem hp s.ne (F := F) ⟨r,rfl⟩)).mpr (by
      rw [root_entry,ite_eq_right s.ne, ite_eq_left (And.intro rfl rfl),zero_add,deeper_iff hp,
        residue_eq_zero_iff]
      exact hu)
    rw [refl_inv hp s] at hh
    exact hh

theorem rules (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (hp : Irreducible π) (n : ℕ) : Hecke.Rules (iw π F n hp) (mono F hp) where
  unique := cell_unique hp
  norm := normal_zero hp
  rise _ _ s w hw _ ha := increasing_cell s w hw ha
  square _ _ s _ ha := reflection_square hp s ha

theorem panels (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (hp : Irreducible π) (n : ℕ) : Hecke.Panels (iw π F n hp) (mono F hp) (ResidueField R) :=
  residue_panels hp

end
end LanglandsGroups.HigherRankBT
