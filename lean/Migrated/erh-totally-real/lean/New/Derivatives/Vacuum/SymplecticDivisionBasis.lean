import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.LinearCombination

/-! # Symplectic coordinates for the finite division lattice -/

noncomputable section

open Module LinearMap

namespace ERH.VacuumDescent

/-- In dimension at least 2r, a nondegenerate alternating form contains r hyperbolic
pairs. Splitting a hyperbolic plane uses no division by two. -/
theorem exists_hyperbolic_pairs {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (B : V →ₗ[k] V →ₗ[k] k) (alt : ∀ v, B v v = 0)
    (nd : ∀ v, (∀ w, B v w = 0) → v = 0) (r : ℕ) (hr : 2 * r ≤ finrank k V) :
    ∃ x y : Fin r → V, (∀ i j, B (x i) (x j) = 0) ∧ (∀ i j, B (y i) (y j) = 0) ∧
      ∀ i j, B (x i) (y j) = if i = j then 1 else 0 := by
  classical
  induction r generalizing V with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    have : Nontrivial V := (finrank_pos_iff (R := k)).mp (by omega)
    have skew (u v : V) : B v u = - B u v := by
      have h := alt (u + v)
      simp [map_add, alt] at h
      linear_combination h
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    obtain ⟨y', hy'⟩ : ∃ y, B x y ≠ 0 := by
      by_contra! h
      exact hx (nd x h)
    let y := (B x y')⁻¹ • y'
    have hxy : B x y = 1 := by simp [y, hy']
    have hyx : B y x = -1 := by rw [skew x y, hxy]
    let f := (B x).prod (B y)
    let W := LinearMap.ker f
    have mem (v : V) : v ∈ W ↔ B x v = 0 ∧ B y v = 0 := by
      change (B x v, B y v) = (0, 0) ↔ _
      exact Prod.ext_iff
    have hw (w : W) := (mem w).mp w.property
    have size : 2 * n ≤ finrank k W := by
      have h := f.finrank_range_add_finrank_ker
      have hs := (LinearMap.range f).finrank_le
      simp [finrank_prod] at hs
      change 2 * n ≤ finrank k (LinearMap.ker f)
      omega
    have sep (u : W) (hu : ∀ v, LinearMap.domRestrict₁₂ B W W u v = 0) : u = 0 := by
      apply Subtype.ext
      apply nd
      intro v
      let v' := v - B v y • x - B x v • y
      have hv' : v' ∈ W := by
        rw [mem]
        constructor <;> simp [v', alt, hxy, hyx, skew v y]
      have hh := hu ⟨v', hv'⟩
      change B u.val v' = 0 at hh
      have pux : B u.val x = 0 := by rw [skew x u.val, (hw u).1, neg_zero]
      have puy : B u.val y = 0 := by rw [skew y u.val, (hw u).2, neg_zero]
      simpa [v', pux, puy] using hh
    obtain ⟨xs, ys, xx, yy, xy⟩ := ih (LinearMap.domRestrict₁₂ B W W) (fun w ↦ alt w.val) sep size
    refine ⟨Fin.cons x (fun i ↦ (xs i).val), Fin.cons y (fun i ↦ (ys i).val), ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
      · exact alt x
      · exact (hw _).1
      · simpa [skew x (xs i).val] using congrArg Neg.neg (hw (xs i)).1
      · exact xx i j
    · intro i j
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
      · exact alt y
      · exact (hw _).2
      · simpa [skew y (ys i).val] using congrArg Neg.neg (hw (ys i)).2
      · exact yy i j
    · intro i j
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
      · simpa using hxy
      · simpa [Ne.symm (Fin.succ_ne_zero j)] using (hw (ys j)).1
      · simpa [skew y (xs i).val] using congrArg Neg.neg (hw (xs i)).2
      · have h : B (xs i).val (ys j).val = if i = j then 1 else 0 := xy i j
        simpa using h

/-- A symplectic marking with any given finite index set, in the dot-product
convention used by the two isotropic subgroups of the theta group. -/
theorem exists_standard_symplectic_map {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Fintype ι] (B : V →ₗ[k] V →ₗ[k] k) (alt : ∀ v, B v v = 0)
    (nd : ∀ v, (∀ w, B v w = 0) → v = 0) (hr : 2 * Fintype.card ι ≤ finrank k V) :
    ∃ L : ((ι → k) × (ι → k)) →ₗ[k] V, ∀ a b,
      B (L a) (L b) = dotProduct a.1 b.2 - dotProduct b.1 a.2 := by
  classical
  obtain ⟨xs, ys, xx, yy, xy⟩ := exists_hyperbolic_pairs B alt nd _ hr
  let e := Fintype.equivFin ι
  let x (i : ι) := xs (e i)
  let y (i : ι) := ys (e i)
  have skew (i j) : B (y i) (x j) = -(if i = j then 1 else 0) := by
    have h := alt (y i + x j)
    simp [map_add, alt, x, y, xy, eq_comm] at h
    change B (ys (e i)) (xs (e j)) = _
    linear_combination -h
  let sum (z : ι → V) : (ι → k) →ₗ[k] V := ∑ i, (LinearMap.proj i).smulRight (z i)
  let L := (sum x).coprod (sum y)
  have val (z : ι → V) (a : ι → k) : sum z a = ∑ i, a i • z i := by simp [sum]
  refine ⟨L, fun a b ↦ ?_⟩
  change B (sum x a.1 + sum y a.2) (sum x b.1 + sum y b.2) = _
  simp only [val, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  simp [x, y, xx, yy, xy, show ∀ i j, B (ys (e i)) (xs (e j)) = -(if i = j then 1 else 0) from skew,
    dotProduct, sub_eq_add_neg, mul_comm, add_comm]

end ERH.VacuumDescent
