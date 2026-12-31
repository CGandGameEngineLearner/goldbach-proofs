
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Mono


namespace LanglandsGroups.HigherRankBT
noncomputable section
open Matrix
open scoped Matrix

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  {π : R} {n : ℕ}
open Weyl
variable [IsFractionRing R F]

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- Comparing the old pivot with the new column flag gives a directed inequality.
The two opposite inequalities determine both the exponent and the column. -/
theorem pivot_bound {hp : Irreducible π} {a b : GL (Fin n) F} {w v : Extended n}
    (ha : a ∈ iw π F n hp) (hb : b ∈ iw π F n hp)
    (h : a * mono F hp w = mono F hp v * b) (i : Fin n) :
    d (back v i) (back w i) - weight v i ≤ -weight w i := by
  have e := congrArg (fun g : GL (Fin n) F => g.val i (back w i)) h
  obtain ⟨u,hu⟩ := diag_unit ha i
  rw [mono_right, mono_left, hu, mul_comm] at e
  apply (level_unit (F := F) hp _ _ u).mp
  rw [e, level_shift hp, sub_neg_eq_add, sub_add_cancel]
  exact hb.1 _ _

theorem pivot_unique {hp : Irreducible π} {a b : GL (Fin n) F} {w v : Extended n}
    (ha : a ∈ iw π F n hp) (hb : b ∈ iw π F n hp)
    (h : a * mono F hp w = mono F hp v * b) : w = v := by
  have both (i : Fin n) : weight w i = weight v i ∧ back w i = back v i := by
    have h₁ := pivot_bound ha hb h i
    have h₂ := pivot_bound ((iw π F n hp).inv_mem ha) ((iw π F n hp).inv_mem hb)
      (show a⁻¹ * mono F hp v = mono F hp w * b⁻¹ by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]) i
    unfold d at h₁ h₂
    split_ifs at h₁ h₂ <;> constructor <;> omega
  apply SemidirectProduct.ext
  · exact congrArg Multiplicative.ofAdd (funext fun i => (both i).1)
  · have he : back w = back v := Equiv.ext fun i => (both i).2
    simpa [back] using congrArg Equiv.symm he

theorem cell_unique (hp : Irreducible π) {w v : Extended n} {g : GL (Fin n) F}
    (hw : Hecke.Cell (iw π F n hp) (mono F hp) w g)
    (hv : Hecke.Cell (iw π F n hp) (mono F hp) v g) : w = v := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hw
  obtain ⟨c,hc,e,he,h⟩ := hv
  let I := iw π F n hp
  apply pivot_unique (I.mul_mem (I.inv_mem hc) ha) (I.mul_mem he (I.inv_mem hb))
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc,
      eq_mul_inv_iff_mul_eq, h]

end
end LanglandsGroups.HigherRankBT
