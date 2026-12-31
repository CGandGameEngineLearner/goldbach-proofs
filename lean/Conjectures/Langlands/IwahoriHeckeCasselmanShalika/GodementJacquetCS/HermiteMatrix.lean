
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.HermitePivots


/-!
# Hermite form for right K-cosets over the local field

The diagonal is normalized to exact uniformizer powers. Entries above it
are chosen modulo the ideal of their own row. Neither integrality nor
nonnegativity of the pivot exponents is required for existence or uniqueness.
-/

noncomputable section
open Finset Matrix
namespace LanglandsAutomorphic.GodementJacquetCS.GJ.DVR
open Whittaker
variable {F : Type*} [Field F] {n : ℕ} (D : DVR F)

structure Normal (m : Fin n → ℤ) (A : Mat n F) : Prop where
  lower : ∀ i j, j < i → A i j = 0
  diag : ∀ i, A i i = D.π ^ m i
  upper : ∀ i j, i < j → D.reduce (m i) (A i j) = A i j

variable {D} {g h : GroupOf n F} {m l : Fin n → ℤ} {A : Mat n F}

theorem Normal.det (a : D.Normal m A) : A.det = ∏ i, D.π ^ m i := by
  have ht : A.IsUpperTriangular := fun {i j} h => a.lower i j h
  rw [det_of_isUpperTriangular ht]
  exact prod_congr rfl fun i _ => a.diag i

theorem Normal.ne (a : D.Normal m A) : A.det ≠ 0 := by
  rw [a.det]
  exact prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ D.π_ne

theorem Normal.occurs (a : D.Normal m g.val) (j : Fin n) : D.occurs g j (m j) :=
  ⟨_, lattice_column g j, fun i => a.lower i j, a.diag j⟩

theorem Normal.lead (a : D.Normal m A) {j : Fin n} {v : Fin n → F} (hv : through j v) :
    (A *ᵥ v) j = D.π ^ m j * v j := by
  rw [mulVec, dotProduct, sum_eq_single_of_mem j (mem_univ _), a.diag]
  intro k _ hk
  rcases lt_or_gt_of_ne hk with h|h
  · rw [a.lower j k h, zero_mul]
  · rw [hv k h, mul_zero]

/-- The last nonzero coordinate of an input vector survives multiplication. -/
theorem Normal.flag (a : D.Normal m A) {j : Fin n} {v : Fin n → F}
    (hv : through j (A *ᵥ v)) : through j v := by
  classical
  intro i hi
  by_contra h
  let S := univ.filter (fun i => v i ≠ 0)
  have hi' : i ∈ S := mem_filter.mpr ⟨mem_univ _, h⟩
  let k := S.max' ⟨i,hi'⟩
  have hk : k ∈ S := max'_mem _ _
  have hgt : i ≤ k := le_max' _ _ hi'
  have htop : through k v := by
    intro t ht
    by_contra hn
    exact ht.not_ge (le_max' S t (mem_filter.mpr ⟨mem_univ _,hn⟩))
  have h₀ := hv k (hi.trans_le hgt)
  rw [a.lead htop] at h₀
  exact mul_ne_zero (zpow_ne_zero _ D.π_ne) (mem_filter.mp hk).2 h₀

theorem Normal.pivots (a : D.Normal m g.val) : D.Pivots g m := by
  refine ⟨a.occurs, ?_⟩
  intro j x hx ht
  let v := g.inv *ᵥ x
  have he : g.val *ᵥ v = x := by simp [v, mulVec_mulVec]
  have hv := a.flag (show through j (g.val *ᵥ v) by rwa [he])
  rw [← he, a.lead hv, ← mul_assoc, ← zpow_add₀ D.π_ne, neg_add_cancel, zpow_zero, one_mul]
  exact hx j

theorem include_lattice {O : Subring F} (a : integral O (g⁻¹ * h))
    (x : Fin n → F) (hx : lattice O h x) : lattice O g x := by
  have hh : ∀ i, ((g⁻¹ * h).val *ᵥ h.inv *ᵥ x) i ∈ O :=
    fun i => O.sum_mem (t := univ) (fun k _ => O.mul_mem (a i k) (hx k))
  rw [mulVec_mulVec, Units.val_mul, Matrix.mul_assoc, Units.val_inv, Matrix.mul_one] at hh
  exact hh

theorem Normal.le (a : D.Normal m g.val) (b : D.Normal l h.val)
    (hab : integral D.O (g⁻¹ * h)) : m ≤ l := by
  intro j
  have hc := a.pivots.bound j (h.val.col j) (lattice_inclusion.mp hab j)
    (fun i => b.lower i j)
  rw [col_apply, b.diag, ← zpow_add₀ D.π_ne, D.power_mem] at hc
  change m j ≤ l j
  omega

theorem Normal.unique (a : D.Normal m g.val) (b : D.Normal l h.val)
    (hab : g⁻¹ * h ∈ compact D.O n) : m = l ∧ g = h := by
  have he := le_antisymm (a.le b hab.1) (b.le a (by simpa using hab.2))
  subst l
  refine ⟨rfl, Units.ext ?_⟩
  ext i j
  classical
  by_contra hn
  let x := g.val.col j - h.val.col j
  let S := univ.filter fun k => x k ≠ 0
  have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _, sub_ne_zero.mpr hn⟩
  let k := S.max' ⟨i,hi⟩
  have hk : k ∈ S := max'_mem _ _
  have hne := (mem_filter.mp hk).2
  have hlt : k < j := by
    by_contra hkj
    rcases (not_lt.mp hkj).eq_or_lt with h|h
    · exact hne (by rw [← h]; simp [x, a.diag, b.diag])
    · exact hne (by simp [x, a.lower k j h, b.lower k j h])
  have ht : through k x := by
    intro t ht
    by_contra h
    exact ht.not_ge (le_max' S t (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hx := lattice_sub (lattice_column g j) (lattice_inclusion.mp hab.1 j)
  have h := (D.reduce_iff (m k) (g.val k j) (h.val k j)).mpr (a.pivots.bound k x hx ht)
  rw [a.upper _ _ hlt, b.upper _ _ hlt] at h
  exact hne (sub_eq_zero.mpr h)

variable (D)

/-- Every right K-coset has a representative in Hermite normal form. -/
theorem normal_exists (g : GroupOf n F) :
    ∃ m h, D.Normal m h.val ∧ h⁻¹ * g ∈ compact D.O n := by
  obtain ⟨m,P⟩ := D.pivots_exist g
  obtain ⟨x,hx⟩ := Classical.skolem.mp P.clean
  let A : Mat n F := Matrix.of fun i j => x j i
  have a : D.Normal m A := ⟨fun i j => (hx j).2.1 i, fun i => (hx i).2.2.1,
    fun i j => (hx j).2.2.2 i⟩
  let h := GeneralLinearGroup.mkOfDetNeZero A a.ne
  have b : D.Normal m h.val := a
  have hin : integral D.O (g⁻¹ * h) := lattice_inclusion.mpr fun j => (hx j).1
  refine ⟨m,h,b,lattice_inclusion.mpr ?_,by simpa using hin⟩
  exact fun j => P.spans b.occurs (include_lattice hin) _ (lattice_column g j)

end LanglandsAutomorphic.GodementJacquetCS.GJ.DVR
