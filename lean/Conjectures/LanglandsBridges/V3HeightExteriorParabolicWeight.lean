import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.LinearAlgebra.Matrix.CauchyBinet
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

namespace ExteriorBottom

private theorem weight_sum {n : ℕ} (A : Finset (Fin (n+1))) (z : Fin (n+1) → ℤ) :
    (∑ i ∈ A, z i) - (A.card : ℤ) * z (Fin.last n) =
      ∑ j : Fin n, ((A.filter (fun i => i ≤ j.castSucc)).card : ℤ) *
        (z j.castSucc - z j.succ) := by
  have point (i : Fin (n+1)) :
      z i - z (Fin.last n) = ∑ j : Fin n,
        if i ≤ j.castSucc then z j.castSucc - z j.succ else 0 := by
    let F (x : Fin (n+1)) := if i ≤ x then z i - z x else 0
    have start : F 0 = 0 := by
      by_cases h : i ≤ 0
      · have e : i = 0 := Fin.ext (Nat.le_antisymm (show i.val ≤ 0 from h) (Nat.zero_le _))
        simp [F, e]
      · simp [F, h]
    have stop : F (Fin.last n) = z i - z (Fin.last n) := ite_eq_left (Fin.le_last i)
    have seq := (Fin.sum_univ_succ F).symm.trans (Fin.sum_univ_castSucc F)
    rw [start, zero_add, stop] at seq
    have diff (j : Fin n) :
        (if i ≤ j.castSucc then z j.castSucc - z j.succ else 0) =
          F j.succ - F j.castSucc := by
      by_cases h : i ≤ j.castSucc
      · have h' : i ≤ j.succ := h.trans (show j.castSucc ≤ j.succ from Nat.le_succ j.val)
        simp only [F, ite_eq_left h, ite_eq_left h']
        omega
      · by_cases h' : i ≤ j.succ
        · have e : i = j.succ := Fin.ext (Nat.le_antisymm
            (show i.val ≤ j.val + 1 from h')
            (Nat.lt_of_not_ge (show ¬ i.val ≤ j.val from h)))
          simp only [F, ite_eq_right h, ite_eq_left h']
          rw [e]
          simp
        · simp [F, h, h']
    rw [Finset.sum_congr rfl (fun j _ => diff j), Finset.sum_sub_distrib]
    omega
  calc
    _ = ∑ i ∈ A, (z i - z (Fin.last n)) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    _ = ∑ i ∈ A, ∑ j : Fin n, if i ≤ j.castSucc then z j.castSucc - z j.succ else 0 :=
      sum_congr rfl (fun i _ => point i)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter, sum_const, nsmul_eq_mul]

private theorem pow_weight {n : ℕ} {K : Type} [Field K] (π : K) (h : π ≠ 0)
    (z : Fin (n+1) → ℤ) (A : Finset (Fin (n+1))) :
    (∏ i ∈ A, π ^ z i) = π ^ (∑ i ∈ A, z i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ h]

end ExteriorBottom

open ExteriorBottom

theorem Conjectures.LanglandsBridges.V3HeightExteriorParabolicWeight : (by
  classical
  exact
    ∀ (n : ℕ) (q : Fin n) (K : Type) [Field K],
    let S := Finset.univ.filter (fun i : Fin (n+1) => q.castSucc < i)
    let m := S.card
    let J := {T : Finset (Fin (n+1)) // T.card = m}
    let o : J := ⟨S,rfl⟩
    let idx := fun T : J => T.val.orderEmbOfFin T.property
    let wt := fun (z : Fin (n+1) → ℤ) (T : J) => ∑ i ∈ T.val, z i
    ∃ ρ : Matrix (Fin (n+1)) (Fin (n+1)) K →* Matrix J J K,
      (∀ A U T, ρ A U T = (A.submatrix (idx U) (idx T)).det) ∧
      (∀ A : (Matrix (Fin (n+1)) (Fin (n+1)) K)ˣ,
        ((∀ i ∈ S, ∀ j ∉ S, A.val i j = 0) ↔ (∀ T, T ≠ o → ρ A.val o T = 0)) ∧
        ((∀ i ∈ S, ∀ j ∉ S, A.val i j = 0) →
          ρ A.val o o ≠ 0 ∧ ∀ B T, ρ (A.val * B) o T = ρ A.val o o * ρ B o T)) ∧
      (∀ (F : Type) [Field F] (ι : K →+* F) A U T,
        ι (ρ A U T) = ((A.map ι).submatrix (idx U) (idx T)).det) ∧
      (∀ (π : K) (_ : π ≠ 0) (z : Fin (n+1) → ℤ),
        ρ (Matrix.diagonal (fun i => π ^ z i)) = Matrix.diagonal (fun T => π ^ wt z T)) ∧
      (∀ T : J, T ≠ o → ∃ c : Fin n → ℕ, 0 < c q ∧
        ∀ z : Fin (n+1) → ℤ, wt z T - wt z o = ∑ j : Fin n, (c j : ℤ) * (z j.castSucc - z j.succ)) ∧
      (∀ z : Fin (n+1) → ℤ, (∀ j : Fin n, z j.succ ≤ z j.castSucc) →
        z q.succ < z q.castSucc → ∀ T : J, T ≠ o → wt z o < wt z T)) := by
  classical
  intro n q K _ S m J o idx wt
  let R (A : Matrix (Fin (n+1)) (Fin (n+1)) K) : Matrix J J K :=
    Matrix.of fun U T => (A.submatrix (idx U) (idx T)).det
  have mem (U : J) (x : Fin m) : idx U x ∈ U.val :=
    Finset.orderEmbOfFin_mem U.val U.property x
  have surj (U : J) (i : Fin (n+1)) (hi : i ∈ U.val) : ∃ x, idx U x = i := by
    change i ∈ Set.range (U.val.orderEmbOfFin U.property)
    rw [Finset.range_orderEmbOfFin]
    exact hi
  have out (U T : J) (ht : T ≠ U) : ∃ j ∈ T.val, j ∉ U.val := by
    apply Finset.not_subset.mp
    intro h
    exact ht (Subtype.ext (eq_of_subset_of_card_le h (by rw [U.property, T.property])))
  have vanish (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (U T : J) (ht : T ≠ U)
      (h : ∀ i ∈ U.val, ∀ j ∉ U.val, A i j = 0) : R A U T = 0 := by
    obtain ⟨j, hj, hju⟩ := out U T ht
    obtain ⟨x, rfl⟩ := surj T j hj
    exact Matrix.det_eq_zero_of_column_eq_zero (A := A.submatrix (idx U) (idx T)) x
      (fun i => h _ (mem U i) _ hju)
  have off (U : J) (i : Fin (n+1)) (hi : i ∈ U.val) (j : Fin (n+1)) (hj : j ∉ U.val) :
      i ≠ j := fun e => hj (e ▸ hi)
  have hone : R 1 = 1 := by
    apply Matrix.ext
    intro U T
    by_cases h : U = T
    · subst T
      change ((1 : Matrix (Fin (n+1)) (Fin (n+1)) K).submatrix (idx U) (idx U)).det = _
      rw [Matrix.submatrix_one _ (idx U).injective, Matrix.det_one, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne h]
      exact vanish _ U T (Ne.symm h) (fun i hi j hj => Matrix.one_apply_ne (off U i hi j hj))
  have hmul (A B : Matrix (Fin (n+1)) (Fin (n+1)) K) : R (A * B) = R A * R B := by
    apply Matrix.ext
    intro U T
    change ((A * B).submatrix (idx U) (idx T)).det = _
    rw [Matrix.submatrix_mul A B (idx U) id (idx T) Function.bijective_id, Matrix.mul_apply]
    exact (Matrix.cauchy_binet m (n+1) (A.submatrix (idx U) id) (B.submatrix id (idx T))).1
  let ρ : Matrix (Fin (n+1)) (Fin (n+1)) K →* Matrix J J K :=
    { toFun := R, map_one' := hone, map_mul' := hmul }
  have weights (T : J) (ht : T ≠ o) : ∃ c : Fin n → ℕ, 0 < c q ∧
      ∀ z : Fin (n+1) → ℤ, wt z T - wt z o =
        ∑ j : Fin n, (c j : ℤ) * (z j.castSucc - z j.succ) := by
    let cnt (A : Finset (Fin (n+1))) (j : Fin n) := (A.filter (fun i => i ≤ j.castSucc)).card
    have small (j : Fin n) (hj : j.castSucc ≤ q.castSucc) : cnt S j = 0 := by
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro i hi h
      exact (not_le_of_gt (mem_filter.mp hi).2) (h.trans hj)
    have le (j : Fin n) : cnt S j ≤ cnt T.val j := by
      by_cases hj : j.castSucc ≤ q.castSucc
      · rw [small j hj]; exact Nat.zero_le _
      have sub : (T.val.filter fun i => ¬ i ≤ j.castSucc) ⊆
          (S.filter fun i => ¬ i ≤ j.castSucc) := by
        intro i hi
        have h := (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, lt_trans (lt_of_not_ge hj)
          (lt_of_not_ge h)⟩, h⟩
      have h := card_le_card sub
      have ha := card_filter_add_card_filter_not (s := T.val) (fun i => i ≤ j.castSucc)
      have hb := card_filter_add_card_filter_not (s := S) (fun i => i ≤ j.castSucc)
      have hc : T.val.card = S.card := T.property
      unfold cnt
      omega
    refine ⟨fun j => cnt T.val j - cnt S j, ?_, ?_⟩
    · change 0 < cnt T.val q - cnt S q
      rw [small q le_rfl, Nat.sub_zero]
      obtain ⟨i, hi, hs⟩ := out o T ht
      have h : i ≤ q.castSucc := le_of_not_gt (fun h => hs (mem_filter.mpr ⟨mem_univ _, h⟩))
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
    · intro z
      have hT := weight_sum T.val z
      have hS := weight_sum S z
      have hc : T.val.card = S.card := T.property
      rw [hc] at hT
      calc
        _ = ((∑ i ∈ T.val, z i) - (S.card : ℤ) * z (Fin.last n)) -
            ((∑ i ∈ S, z i) - (S.card : ℤ) * z (Fin.last n)) := by
          unfold wt
          change (∑ i ∈ T.val, z i) - (∑ i ∈ S, z i) = _
          omega
        _ = _ := by
          rw [hT, hS, ← sum_sub_distrib]
          apply sum_congr rfl
          intro j _
          rw [Nat.cast_sub (le j), sub_mul]
  refine ⟨ρ, fun _ _ _ => rfl, ?_, ?_, ?_, weights, ?_⟩
  · intro A
    have forward (h : ∀ i ∈ S, ∀ j ∉ S, A.val i j = 0) (T : J) (ht : T ≠ o) :
        ρ A.val o T = 0 := vanish A.val o T ht h
    have sparse (h : ∀ T, T ≠ o → ρ A.val o T = 0)
        (B : Matrix (Fin (n+1)) (Fin (n+1)) K) (T : J) :
        ρ (A.val * B) o T = ρ A.val o o * ρ B o T := by
      rw [map_mul, Matrix.mul_apply]
      apply sum_eq_single_of_mem o (mem_univ _)
      intro U _ hu
      rw [h U hu, zero_mul]
    refine ⟨⟨forward, ?_⟩, fun h => ⟨?_, sparse (forward h)⟩⟩
    · intro h i hi j hj
      obtain ⟨u, rfl⟩ := surj o i hi
      let D := A.inv.updateCol (idx o u) (Pi.single j 1)
      have hd : ρ D o o = 0 := by
        change (D.submatrix (idx o) (idx o)).det = 0
        apply Matrix.det_eq_zero_of_column_eq_zero u
        intro v
        have hne : idx o v ≠ j := off o _ (mem o v) j hj
        simp [D, Matrix.submatrix_apply, hne]
      have hh := sparse h D o
      rw [hd, mul_zero] at hh
      have he : (A.val * D).submatrix (idx o) (idx o) =
          (1 : Matrix (Fin m) (Fin m) K).updateCol u (fun v => A.val (idx o v) j) := by
        unfold D
        rw [Matrix.mul_updateCol, A.val_inv, Matrix.mulVec_single_one]
        apply Matrix.ext
        intro x y
        simp only [Matrix.submatrix_apply, Matrix.updateCol_apply, Matrix.col_apply,
          Matrix.one_apply, (idx o).injective.eq_iff]
      change ((A.val * D).submatrix (idx o) (idx o)).det = 0 at hh
      rw [he, ← Matrix.cramer_apply, Matrix.cramer_one] at hh
      exact hh
    · have hh := sparse (forward h) A.inv o
      rw [A.val_inv, map_one, Matrix.one_apply_eq] at hh
      intro e
      rw [e, zero_mul] at hh
      exact one_ne_zero hh
  · intro F _ ι A U T
    exact ι.map_det_submatrix A (idx U) (idx T)
  · intro π hπ z
    apply Matrix.ext
    intro U T
    by_cases h : U = T
    · subst T
      rw [Matrix.diagonal_apply_eq]
      change ((Matrix.diagonal (fun i => π ^ z i)).submatrix (idx U) (idx U)).det =
        π ^ (∑ i ∈ U.val, z i)
      rw [Matrix.submatrix_diagonal _ _ (idx U).injective, Matrix.det_diagonal,
        ← pow_weight π hπ z U.val]
      have he : Finset.univ.image (idx U) = U.val :=
        image_orderEmbOfFin_univ U.val U.property
      exact (Finset.prod_image (f := fun i => π ^ z i) (s := Finset.univ)
        (g := idx U) (idx U).injective.injOn).symm.trans (by rw [he])
    · rw [Matrix.diagonal_apply_ne _ h]
      exact vanish _ U T (Ne.symm h)
        (fun i hi j hj => Matrix.diagonal_apply_ne _ (off U i hi j hj))
  · intro z hz hq T ht
    obtain ⟨c, hc, eq⟩ := weights T ht
    apply sub_pos.mp
    rw [eq]
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr (hz j))
    · exact ⟨q, mem_univ _, mul_pos (by exact_mod_cast hc) (sub_pos.mpr hq)⟩
