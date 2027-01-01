import Conjectures.LanglandsBridges.V3SplitGlValuationFlagIwasawa
namespace Glc
variable {F : Type} [Field F] {O : ValuationSubring F} {p : F} {ord : F → ℤ} {T : Finset F} {n : ℕ}
abbrev Mat (F : Type) (n : ℕ) := Matrix (Fin n) (Fin n) F
abbrev G (F : Type) [Field F] (n : ℕ) := (Mat F n)ˣ
def Intg (O : ValuationSubring F) (b : Mat F n) := ∀ i j, b i j ∈ O
def K (O : ValuationSubring F) (a : G F n) := ∀ i j, a.val i j ∈ O ∧ (a⁻¹).val i j ∈ O
def Up (a : G F n) := ∀ i j, j < i → a.val i j = 0
def idx (p : F) (S : Finset (Fin n)) (i : Fin n) := if i ∈ S then p else 1
def diag (p : F) (S : Finset (Fin n)) : Mat F n := Matrix.diagonal (idx p S)
def Cell (p : F) (T : Finset F) (S : Finset (Fin n)) (g : G F n) :=
  (∀ i, g.val i i = idx p S i) ∧
    ∀ i j, i ≠ j → if i < j ∧ i ∈ S ∧ j ∉ S then g.val i j ∈ T else g.val i j = 0
structure Disc (O : ValuationSubring F) (p : F) (ord : F → ℤ) (T : Finset F) : Prop where
  nz : p ≠ 0
  op : ord p = 1
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y
  mem : ∀ x : F, x ≠ 0 → (x ∈ O ↔ 0 ≤ ord x)
  intT : ∀ t ∈ T, t ∈ O
  rep : ∀ x ∈ O, ∃! t : F, t ∈ T ∧ (x-t)/p ∈ O

theorem oneI : Intg O (1 : Mat F n) := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp
theorem oneK : K O (1 : G F n) := by
  intro i j; rw [inv_one]; exact ⟨oneI i j,oneI i j⟩
theorem mulI {a b : Mat F n} (ha : Intg O a) (hb : Intg O b) : Intg O (a*b) := by
  intro i j
  rw [Matrix.mul_apply]
  exact O.sum_mem fun t _ => mul_mem (ha i t) (hb t j)
theorem K.val {a : G F n} (ha : K O a) : Intg O a.val := fun i j => (ha i j).1
theorem K.rev {a : G F n} (ha : K O a) : K O a⁻¹ := by
  intro i j; rw [inv_inv]; exact (ha i j).symm
theorem K.mul {a b : G F n} (ha : K O a) (hb : K O b) : K O (a*b) := by
  intro i j; rw [mul_inv_rev]
  exact ⟨mulI ha.val hb.val i j, mulI hb.rev.val ha.rev.val i j⟩
theorem Up.mul {a b : G F n} (ha : Up a) (hb : Up b) : Up (a*b) := by
  intro i j h
  rw [Units.val_mul, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases e : t < i
  · rw [ha _ _ e,zero_mul]
  · rw [hb _ _ (lt_of_lt_of_le h (le_of_not_gt e)),mul_zero]
theorem Up.dm {a b : G F n} (ha : Up a) (hb : Up b) (i : Fin n) :
    (a*b).val i i = a.val i i * b.val i i := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hl|hl
    · rw [ha i j hl,zero_mul]
    · rw [hb j i hl,mul_zero]
  · simp
theorem Up.det {a : G F n} (ha : Up a) : a.val.det = ∏ i, a.val i i :=
  Matrix.det_of_isUpperTriangular (M := a.val) (fun {_ _} h => ha _ _ h)
theorem Up.nz {a : G F n} (ha : Up a) (i : Fin n) : a.val i i ≠ 0 := by
  have h := (Matrix.isUnits_det_units a).ne_zero
  rw [ha.det] at h
  exact (Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ _)

variable (v : Disc O p ord T)
include v
theorem Disc.o1 : ord 1 = 0 := by
  have h := v.mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h; omega
theorem Disc.pm : p ∈ O := (v.mem p v.nz).mpr (by rw [v.op]; decide)
theorem Disc.oi {x : F} (hx : x ≠ 0) : ord x⁻¹ = -ord x := by
  have h := v.mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx,v.o1] at h; omega
theorem Disc.od {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : ord (x/y) = ord x - ord y := by
  rw [div_eq_mul_inv,v.mul _ _ hx (inv_ne_zero hy),v.oi hy] <;> ring
theorem Disc.dvd (x : F) {y : F} (hy : y ≠ 0) (h : ord y = 0) (hxy : x*y/p ∈ O) :
    x/p ∈ O := by
  have hyi := (v.mem _ (inv_ne_zero hy)).mpr (by rw [v.oi hy,h,neg_zero])
  have e : x/p = x*y/p*y⁻¹ := by field_simp
  rw [e]
  exact mul_mem hxy hyi

end Glc

