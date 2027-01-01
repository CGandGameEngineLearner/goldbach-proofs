import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Base
namespace Glc
variable {F : Type} [Field F] {O : ValuationSubring F} {p : F} {ord : F → ℤ} {T : Finset F} {n : ℕ}
theorem detM {a : Mat F n} (h : Intg O a) : a.det ∈ O ∧ Intg O a.adjugate := by
  let B : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨a i j,h i j⟩
  let f : O →+* F := O.subtype
  have eq : f.mapMatrix B = a := rfl
  rw [← eq,← f.map_det,← f.map_adjugate]
  exact ⟨B.det.property,fun i j => (B.adjugate i j).property⟩

theorem dnz (a : G F n) : a.val.det ≠ 0 := (Matrix.isUnits_det_units a).ne_zero

variable (v : Disc O p ord T)
include v
theorem Disc.dm (a b : G F n) :
    ord (a*b).val.det = ord a.val.det + ord b.val.det := by
  rw [Units.val_mul,Matrix.det_mul,v.mul _ _ (dnz _) (dnz _)]
theorem Disc.dk {a : G F n} (h : K O a) : ord a.val.det = 0 := by
  have e := v.dm a a⁻¹
  rw [mul_inv_cancel,Units.val_one,Matrix.det_one,v.o1] at e
  have h1 := (v.mem _ (dnz _)).mp (detM h.val).1
  have h2 := (v.mem _ (dnz _)).mp (detM h.rev.val).1
  omega
theorem Disc.kdet {a : G F n} (hi : Intg O a.val) (h : ord a.val.det = 0) : K O a := by
  intro i j
  refine ⟨hi i j,?_⟩
  have eq : a.val⁻¹ = (a⁻¹).val := Matrix.inv_eq_right_inv a.val_inv
  rw [← eq, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,smul_eq_mul]
  exact mul_mem ((v.mem _ (inv_ne_zero (dnz a))).mpr (by rw [v.oi (dnz a),h,neg_zero]))
    ((detM hi).2 i j)
theorem Disc.dprod (s : Finset (Fin n)) (f : Fin n → F) (hf : ∀ i, f i ≠ 0) :
    ord (∏ i ∈ s, f i) = ∑ i ∈ s, ord (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [v.o1]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,v.mul _ _ (hf _) (Finset.prod_ne_zero_iff.mpr (fun j _ => hf j)),ih]
theorem Disc.dd (S : Finset (Fin n)) : ord (diag p S).det = (S.card : ℤ) := by
  unfold diag
  rw [Matrix.det_diagonal,v.dprod _ _ (by intro i; unfold idx; split <;> simp [v.nz])]
  simp [idx,apply_ite ord,v.op,v.o1]
theorem Disc.upval {a : G F n} (ha : Up a) (S : Finset (Fin n))
    (hs : ∀ i, ord (a.val i i) = if i ∈ S then 1 else 0) : ord a.val.det = S.card := by
  rw [ha.det,v.dprod _ _ ha.nz]
  simp [hs]
end Glc

