import Conjectures.Liuxiv.CartanDiagramOrder
import Conjectures.Liuxiv.ClassicalLeviDiagrams
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Prime.Basic

noncomputable section
namespace Liuxiv.CartanActionTable
open Liuxiv.ClassicalLeviDiagrams
open Liuxiv.QuasiSplitReciprocityReduction
open Equiv

def finiteType {I : Type} [Fintype I] (A : Matrix I I ℤ) : Prop :=
  Nonempty I ∧ (∀ i, A i i = 2) ∧ (∀ i j, i ≠ j → A i j ≤ 0) ∧
  (∀ i j, A i j = 0 ↔ A j i = 0) ∧
  (∀ i j, Relation.ReflTransGen (fun u v => A u v ≠ 0) i j) ∧
  ∃ d : I → ℚ, (∀ i, 0 < d i) ∧
    (∀ i j, d i * A i j = d j * A j i) ∧
    ∀ x : I → ℚ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * d i * A i j * x j

def row (p k : ℕ) (t : Tag) : Prop :=
  t.byTag (motive := fun _ => Prop)
    (fun _ _ => k = 1) (fun _ _ => k = 2) (fun _ _ => k = 1)
    (fun _ _ => k = 1) (fun _ _ => k = 1) (fun _ _ => k = 3)
    (fun _ => k = 4)
    ((3 ≤ p ∧ k = 5) ∨ (p = 2 ∧ k = 6))
    ((5 ≤ p ∧ k = 7) ∨ (p = 3 ∧ k = 8) ∨ (p = 2 ∧ k = 9))
    (fun outer => if outer then (3 ≤ p ∧ k = 13) ∨ (p = 2 ∧ k = 14)
      else (5 ≤ p ∧ k = 10) ∨ (p = 3 ∧ k = 11) ∨ (p = 2 ∧ k = 12))
    ((5 ≤ p ∧ k = 15) ∨ (p = 3 ∧ k = 16) ∨ (p = 2 ∧ k = 17))
    ((7 ≤ p ∧ k = 18) ∨ (p = 5 ∧ k = 19) ∨ (p = 3 ∧ k = 20) ∨ (p = 2 ∧ k = 21))

variable {I Γ : Type} [Fintype I] [Group Γ] (A : Matrix I I ℤ) (ρ : Γ →* Perm I)

def preserves (u : Perm I) : Prop := ∀ i j, A (u i) (u j) = A i j

def realizes (t : Tag) : Prop :=
  (∃ e : I ≃ Node t, ∀ i j, A i j = (diagram t).cm (e i) (e j)) ∧
  Nat.card ρ.range = t.deltaOrder

/-! ### Step 1: Unique row for every prime `p` -/

private theorem row_unique (t : Tag) (p : ℕ) (hp : Nat.Prime p) : ∃! k : ℕ, row p k t := by
  have hp2 : 2 ≤ p := hp.two_le
  cases t using SimpleQuasiSplitType.byTag with
  | typeA_split _ _ => exact ⟨1, rfl, fun _ hk => hk⟩
  | typeA_twisted _ _ => exact ⟨2, rfl, fun _ hk => hk⟩
  | typeB _ _ => exact ⟨1, rfl, fun _ hk => hk⟩
  | typeC _ _ => exact ⟨1, rfl, fun _ hk => hk⟩
  | typeD_split _ _ => exact ⟨1, rfl, fun _ hk => hk⟩
  | typeD_twisted _ _ => exact ⟨3, rfl, fun _ hk => hk⟩
  | typeD4_triality _ => exact ⟨4, rfl, fun _ hk => hk⟩
  | typeG2 =>
    by_cases h2 : p = 2
    · exact ⟨6, Or.inr ⟨h2, rfl⟩, fun k hk => by rcases hk with ⟨h3, rfl⟩ | ⟨_, rfl⟩ <;> omega⟩
    · exact ⟨5, Or.inl ⟨by omega, rfl⟩, fun k hk => by rcases hk with ⟨_, rfl⟩ | ⟨h2', rfl⟩ <;> omega⟩
  | typeF4 =>
    by_cases h2 : p = 2
    · exact ⟨9, Or.inr (Or.inr ⟨h2, rfl⟩), fun k hk => by
        rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega⟩
    · by_cases h3 : p = 3
      · exact ⟨8, Or.inr (Or.inl ⟨h3, rfl⟩), fun k hk => by
          rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega⟩
      · have h5 : 5 ≤ p := by
          have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
          omega
        exact ⟨7, Or.inl ⟨h5, rfl⟩, fun k hk => by
          rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega⟩
  | typeE6 outer =>
    cases outer with
    | true =>
      by_cases h2 : p = 2
      · exact ⟨14, Or.inr ⟨h2, rfl⟩, fun k hk => by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega⟩
      · exact ⟨13, Or.inl ⟨by omega, rfl⟩, fun k hk => by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega⟩
    | false =>
      by_cases h2 : p = 2
      · exact ⟨12, Or.inr (Or.inr ⟨h2, rfl⟩), fun k hk => by
          rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega⟩
      · by_cases h3 : p = 3
        · exact ⟨11, Or.inr (Or.inl ⟨h3, rfl⟩), fun k hk => by
            rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega⟩
        · have h5 : 5 ≤ p := by
            have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
            omega
          exact ⟨10, Or.inl ⟨h5, rfl⟩, fun k hk => by
            rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega⟩
  | typeE7 =>
    by_cases h2 : p = 2
    · exact ⟨17, Or.inr (Or.inr ⟨h2, rfl⟩), fun k hk => by
        rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega⟩
    · by_cases h3 : p = 3
      · exact ⟨16, Or.inr (Or.inl ⟨h3, rfl⟩), fun k hk => by
          rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega⟩
      · have h5 : 5 ≤ p := by
          have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
          omega
        exact ⟨15, Or.inl ⟨h5, rfl⟩, fun k hk => by
          rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega⟩
  | typeE8 =>
    by_cases h2 : p = 2
    · exact ⟨21, Or.inr (Or.inr (Or.inr ⟨h2, rfl⟩)), fun k hk => by
        rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega⟩
    · by_cases h3 : p = 3
      · exact ⟨20, Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)), fun k hk => by
          rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega⟩
      · by_cases h5 : p = 5
        · exact ⟨19, Or.inr (Or.inl ⟨h5, rfl⟩), fun k hk => by
            rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega⟩
        · have h7 : 7 ≤ p := by
            have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
            have h6 : p ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
            omega
          exact ⟨18, Or.inl ⟨h7, rfl⟩, fun k hk => by
            rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega⟩

/-! ### Step 2: Converting `finiteType` to `IsFiniteCartan` + `IsIndecomposable` -/

private theorem to_isFiniteCartan {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : finiteType M) :
    M.IsFiniteCartan := by
  obtain ⟨_, hdiag, hoff, hzero, _, d, hd_pos, hsym, hpos⟩ := h
  refine ⟨hdiag, hoff, hzero, ?_⟩
  let D : ℕ := ∏ i : Fin n, (d i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (d i).pos
  let dZ : Fin n → ℤ := fun i => (d i).num * ((D / (d i).den : ℕ) : ℤ)
  have hdZ_cast : ∀ i : Fin n, (dZ i : ℚ) = (D : ℚ) * d i := by
    intro i
    have hdvd : (d i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (d j).den) (Finset.mem_univ i)
    have hden_ne : ((d i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (d i).den_nz
    simp only [dZ, Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne]
    rw [mul_div_assoc', mul_comm ((d i).num : ℚ) (D : ℚ), mul_div_assoc, Rat.num_div_den]
  have hdZ_pos : ∀ i : Fin n, 0 < dZ i := by
    intro i
    have hq : (0 : ℚ) < (dZ i : ℚ) := by
      rw [hdZ_cast]
      exact mul_pos (Nat.cast_pos.mpr hD_pos) (hd_pos i)
    exact_mod_cast hq
  refine ⟨dZ, hdZ_pos, ?_⟩
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hq : ((dZ j * M j i : ℤ) : ℚ) = ((dZ i * M i j : ℤ) : ℚ) := by
      simp only [Int.cast_mul, hdZ_cast, mul_assoc, hsym j i]
    exact_mod_cast hq
  · intro x hx
    have hxQ : (fun i => (x i : ℚ)) ≠ 0 := by
      intro h0
      apply hx
      apply Finsupp.ext
      intro i
      have h1 : (x i : ℚ) = 0 := congrFun h0 i
      change x i = 0
      exact_mod_cast h1
    have hq := hpos (fun i => (x i : ℚ)) hxQ
    have hsum : (((star (x : Fin n → ℤ) ⬝ᵥ (Matrix.diagonal dZ * M).mulVec (x : Fin n → ℤ) : ℤ) : ℚ)) =
        (D : ℚ) * ∑ i, ∑ j, (x i : ℚ) * d i * (M i j : ℚ) * (x j : ℚ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        star_trivial, Int.cast_sum, Int.cast_mul, Finset.mul_sum, hdZ_cast]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hposQ : (0 : ℚ) < (((star (x : Fin n → ℤ) ⬝ᵥ (Matrix.diagonal dZ * M).mulVec (x : Fin n → ℤ) : ℤ) : ℚ)) := by
      rw [hsum]
      exact mul_pos (Nat.cast_pos.mpr hD_pos) hq
    have hposZ : (0 : ℤ) < star (x : Fin n → ℤ) ⬝ᵥ (Matrix.diagonal dZ * M).mulVec (x : Fin n → ℤ) := by
      exact_mod_cast hposQ
    have hfeq : (x.sum fun i xi => x.sum fun j xj => star xi * (Matrix.diagonal dZ * M) i j * xj) =
        star (x : Fin n → ℤ) ⬝ᵥ (Matrix.diagonal dZ * M).mulVec (x : Fin n → ℤ) := by
      rw [Finsupp.sum_fintype _ _ (by intro i; simp only [star_zero, zero_mul, Finsupp.sum, Finset.sum_const_zero])]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finsupp.sum_fintype _ _ (by intro j; simp only [mul_zero])]
      apply Finset.sum_congr rfl
      intro j _
      simp only [star_trivial, Pi.star_apply, mul_assoc]
    rw [hfeq]
    exact hposZ

private theorem to_isIndecomposable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : finiteType M) :
    M.IsIndecomposable := by
  obtain ⟨_, _, _, _, hconn, _⟩ := h
  intro a b A₀ B₀ D₀ e hM
  by_contra hne
  push Not at hne
  obtain ⟨ha, hb⟩ := hne
  have ha0 : 0 < a := Nat.pos_of_ne_zero ha
  have hb0 : 0 < b := Nat.pos_of_ne_zero hb
  let u := e (Sum.inr ⟨0, hb0⟩)
  let v := e (Sum.inl ⟨0, ha0⟩)
  have hpath := hconn u v
  have hstay : ∀ x y, Relation.ReflTransGen (fun r s => M r s ≠ 0) x y →
      (∃ j : Fin b, e.symm x = Sum.inr j) → ∃ j : Fin b, e.symm y = Sum.inr j := by
    intro x y hp
    induction hp with
    | refl => exact id
    | @tail y z _ hyz ih =>
      intro hx
      obtain ⟨j, hj⟩ := ih hx
      cases hz : e.symm z with
      | inr j' => exact ⟨j', rfl⟩
      | inl i' =>
        exfalso
        apply hyz
        rw [hM, Matrix.reindex_apply, Matrix.submatrix_apply, hj, hz]
        rfl
  obtain ⟨j, hj⟩ := hstay u v hpath ⟨⟨0, hb0⟩, e.symm_apply_apply _⟩
  rw [e.symm_apply_apply] at hj
  exact Sum.inl_ne_inr hj

/-! ### Step 3: Distinguishing Cartan matrices of the same rank -/

private def deg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => j ≠ i ∧ M i j ≠ 0).card

private theorem deg_congr {n m : ℕ} {M₁ : Matrix (Fin n) (Fin n) ℤ} {M₂ : Matrix (Fin m) (Fin m) ℤ}
    (e : Fin n ≃ Fin m) (he : ∀ i j, M₁ i j = M₂ (e i) (e j)) (i : Fin n) :
    deg M₁ i = deg M₂ (e i) := by
  unfold deg
  refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨fun h => hj.1 (e.injective h), by rw [← he]; exact hj.2⟩
  · intro j₁ _ j₂ _ h; exact e.injective h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨e.symm k, ?_, e.apply_symm_apply k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hk.1 (by rw [← h, e.apply_symm_apply]), by
      rw [he, e.apply_symm_apply]; exact hk.2⟩

private theorem same_rank {n m : ℕ} (e : Fin n ≃ Fin m) : n = m := by
  have := Fintype.card_congr e
  simpa only [Fintype.card_fin] using this

private theorem has_entry_iff {n m : ℕ} {M₁ : Matrix (Fin n) (Fin n) ℤ}
    {M₂ : Matrix (Fin m) (Fin m) ℤ}
    (e : Fin n ≃ Fin m) (he : ∀ i j, M₁ i j = M₂ (e i) (e j)) (c : ℤ) :
    (∃ i j, M₁ i j = c) ↔ (∃ i j, M₂ i j = c) := by
  constructor
  · rintro ⟨i, j, h⟩; exact ⟨e i, e j, (he i j).symm.trans h⟩
  · rintro ⟨i, j, h⟩; exact ⟨e.symm i, e.symm j, by rw [he, e.apply_symm_apply, e.apply_symm_apply]; exact h⟩

private theorem has_deg3_iff {n m : ℕ} {M₁ : Matrix (Fin n) (Fin n) ℤ}
    {M₂ : Matrix (Fin m) (Fin m) ℤ}
    (e : Fin n ≃ Fin m) (he : ∀ i j, M₁ i j = M₂ (e i) (e j)) :
    (∃ i, deg M₁ i = 3) ↔ (∃ i, deg M₂ i = 3) := by
  constructor
  · rintro ⟨i, h⟩; exact ⟨e i, (deg_congr e he i).symm.trans h⟩
  · rintro ⟨i, h⟩; exact ⟨e.symm i, by rw [deg_congr e he, e.apply_symm_apply]; exact h⟩

private theorem has_deg3_two_leaves_iff {n m : ℕ} {M₁ : Matrix (Fin n) (Fin n) ℤ}
    {M₂ : Matrix (Fin m) (Fin m) ℤ}
    (e : Fin n ≃ Fin m) (he : ∀ i j, M₁ i j = M₂ (e i) (e j)) :
    (∃ i, deg M₁ i = 3 ∧ 2 ≤ (Finset.univ.filter fun j => j ≠ i ∧ M₁ i j ≠ 0 ∧ deg M₁ j = 1).card) ↔
    (∃ i, deg M₂ i = 3 ∧ 2 ≤ (Finset.univ.filter fun j => j ≠ i ∧ M₂ i j ≠ 0 ∧ deg M₂ j = 1).card) := by
  have hcard : ∀ i : Fin n,
      (Finset.univ.filter fun j => j ≠ i ∧ M₁ i j ≠ 0 ∧ deg M₁ j = 1).card =
      (Finset.univ.filter fun j => j ≠ e i ∧ M₂ (e i) j ≠ 0 ∧ deg M₂ j = 1).card := by
    intro i
    refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨fun h => hj.1 (e.injective h), by rw [← he]; exact hj.2.1,
        (deg_congr e he j).symm.trans hj.2.2⟩
    · intro j₁ _ j₂ _ h; exact e.injective h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨e.symm k, ?_, e.apply_symm_apply k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hk.1 (by rw [← h, e.apply_symm_apply]),
        by rw [he, e.apply_symm_apply]; exact hk.2.1,
        by rw [deg_congr e he, e.apply_symm_apply]; exact hk.2.2⟩
  constructor
  · rintro ⟨i, hd, hl⟩; exact ⟨e i, (deg_congr e he i).symm.trans hd, hcard i ▸ hl⟩
  · rintro ⟨i, hd, hl⟩
    refine ⟨e.symm i, by rw [deg_congr e he, e.apply_symm_apply]; exact hd, ?_⟩
    rw [hcard (e.symm i), e.apply_symm_apply]
    exact hl

private theorem has_neg2_from_deg2_iff {n m : ℕ} {M₁ : Matrix (Fin n) (Fin n) ℤ}
    {M₂ : Matrix (Fin m) (Fin m) ℤ}
    (e : Fin n ≃ Fin m) (he : ∀ i j, M₁ i j = M₂ (e i) (e j)) :
    (∃ i j, M₁ i j = -2 ∧ deg M₁ i = 2 ∧ deg M₁ j = 1) ↔
    (∃ i j, M₂ i j = -2 ∧ deg M₂ i = 2 ∧ deg M₂ j = 1) := by
  constructor
  · rintro ⟨i, j, h1, h2, h3⟩
    exact ⟨e i, e j, (he i j).symm.trans h1, (deg_congr e he i).symm.trans h2,
      (deg_congr e he j).symm.trans h3⟩
  · rintro ⟨i, j, h1, h2, h3⟩
    exact ⟨e.symm i, e.symm j,
      by rw [he, e.apply_symm_apply, e.apply_symm_apply]; exact h1,
      by rw [deg_congr e he, e.apply_symm_apply]; exact h2,
      by rw [deg_congr e he, e.apply_symm_apply]; exact h3⟩

private theorem A_no_neg2 (n : ℕ) : ¬ ∃ i j, CartanMatrix.A n i j = -2 := by
  rintro ⟨i, j, h⟩
  simp only [CartanMatrix.A, Matrix.of_apply] at h
  split_ifs at h; omega

private theorem A_no_neg3 (n : ℕ) : ¬ ∃ i j, CartanMatrix.A n i j = -3 := by
  rintro ⟨i, j, h⟩
  simp only [CartanMatrix.A, Matrix.of_apply] at h
  split_ifs at h; omega

private theorem B_no_neg3 (n : ℕ) : ¬ ∃ i j, CartanMatrix.B n i j = -3 := by
  rintro ⟨i, j, h⟩
  simp only [CartanMatrix.B, Matrix.of_apply] at h
  split_ifs at h <;> omega

private theorem C_no_neg3 (n : ℕ) : ¬ ∃ i j, CartanMatrix.C n i j = -3 := by
  rintro ⟨i, j, h⟩
  simp only [CartanMatrix.C, Matrix.of_apply] at h
  split_ifs at h <;> omega

private theorem D_no_neg2 (n : ℕ) : ¬ ∃ i j, CartanMatrix.D n i j = -2 := by
  rintro ⟨i, j, h⟩
  simp only [CartanMatrix.D, Matrix.of_apply] at h
  split_ifs at h <;> omega

private theorem B_has_neg2 (n : ℕ) (hn : 2 ≤ n) : ∃ i j, CartanMatrix.B n i j = -2 := by
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  refine ⟨a, b, ?_⟩
  have ha : a.val = n - 2 := rfl
  have hb : b.val = n - 1 := rfl
  simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, ha, hb]
  split_ifs <;> omega

private theorem C_has_neg2 (n : ℕ) (hn : 3 ≤ n) : ∃ i j, CartanMatrix.C n i j = -2 := by
  let a : Fin n := ⟨n - 1, by omega⟩
  let b : Fin n := ⟨n - 2, by omega⟩
  refine ⟨a, b, ?_⟩
  have ha : a.val = n - 1 := rfl
  have hb : b.val = n - 2 := rfl
  simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff, ha, hb]
  split_ifs <;> omega

private theorem B_has_neg2_from_deg2 (n : ℕ) (hn : 3 ≤ n) :
    ∃ i j, CartanMatrix.B n i j = -2 ∧ deg (CartanMatrix.B n) i = 2 ∧ deg (CartanMatrix.B n) j = 1 := by
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  let c : Fin n := ⟨n - 3, by omega⟩
  have ha : a.val = n - 2 := rfl
  have hb : b.val = n - 1 := rfl
  have hc : c.val = n - 3 := rfl
  refine ⟨a, b, ?_, ?_, ?_⟩
  · simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, ha, hb]; split_ifs <;> omega
  · have hset : (Finset.univ.filter fun k : Fin n => k ≠ a ∧ CartanMatrix.B n a k ≠ 0) = {c, b} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, CartanMatrix.B, Matrix.of_apply, ha, hb, hc]
      split_ifs <;> omega
    rw [deg, hset, Finset.card_pair]
    intro h; have := congrArg Fin.val h; omega
  · have hset : (Finset.univ.filter fun k : Fin n => k ≠ b ∧ CartanMatrix.B n b k ≠ 0) = {a} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, CartanMatrix.B, Matrix.of_apply, ha, hb]
      split_ifs <;> omega
    rw [deg, hset, Finset.card_singleton]

private theorem C_not_neg2_from_deg2 (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ i j, CartanMatrix.C n i j = -2 ∧ deg (CartanMatrix.C n) i = 2 ∧ deg (CartanMatrix.C n) j = 1 := by
  rintro ⟨i, j, hij, hi2, _⟩
  have hi : i.val = n - 1 := by
    simp only [CartanMatrix.C, Matrix.of_apply] at hij
    split_ifs at hij <;> omega
  let a : Fin n := ⟨n - 2, by omega⟩
  have ha : a.val = n - 2 := rfl
  have hset : (Finset.univ.filter fun k : Fin n => k ≠ i ∧ CartanMatrix.C n i k ≠ 0) = {a} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, CartanMatrix.C, Matrix.of_apply, ha, hi]
    split_ifs <;> omega
  rw [deg, hset, Finset.card_singleton] at hi2
  omega

private theorem A_no_deg3 (n : ℕ) : ¬ ∃ i, deg (CartanMatrix.A n) i = 3 := by
  rintro ⟨i, hi⟩
  let u1 : Fin n := ⟨i.val - 1, by omega⟩
  let u2 : Fin n := ⟨min (i.val + 1) (n - 1), by omega⟩
  have hu1 : u1.val = i.val - 1 := rfl
  have hu2 : u2.val = min (i.val + 1) (n - 1) := rfl
  have hsub : (Finset.univ.filter fun k : Fin n => k ≠ i ∧ CartanMatrix.A n i k ≠ 0) ⊆ {u1, u2} := by
    intro k hk
    have hk' : k ≠ i ∧ CartanMatrix.A n i k ≠ 0 := (Finset.mem_filter.mp hk).2
    simp only [CartanMatrix.A, Matrix.of_apply] at hk'
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hu1, hu2]
    split_ifs at hk' <;> omega
  have hle := Finset.card_le_card hsub
  have hle2 : ({u1, u2} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  rw [deg] at hi
  omega

private theorem D_has_deg3_two_leaves (n : ℕ) (hn : 4 ≤ n) :
    ∃ i, deg (CartanMatrix.D n) i = 3 ∧
      2 ≤ (Finset.univ.filter fun j => j ≠ i ∧ CartanMatrix.D n i j ≠ 0 ∧ deg (CartanMatrix.D n) j = 1).card := by
  let p : Fin n := ⟨n - 3, by omega⟩
  let l1 : Fin n := ⟨n - 2, by omega⟩
  let l2 : Fin n := ⟨n - 1, by omega⟩
  let l0 : Fin n := ⟨n - 4, by omega⟩
  have hp : p.val = n - 3 := rfl
  have hl1 : l1.val = n - 2 := rfl
  have hl2 : l2.val = n - 1 := rfl
  have hl0 : l0.val = n - 4 := rfl
  have hp_set : (Finset.univ.filter fun k : Fin n => k ≠ p ∧ CartanMatrix.D n p k ≠ 0) = {l0, l1, l2} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, CartanMatrix.D, Matrix.of_apply, hp, hl0, hl1, hl2]
    split_ifs <;> omega
  have hdeg_p : deg (CartanMatrix.D n) p = 3 := by
    rw [deg, hp_set, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; have := congrArg Fin.val h; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hl0, hl1, hl2]; omega
  have hdeg_l1 : deg (CartanMatrix.D n) l1 = 1 := by
    have hs : (Finset.univ.filter fun k : Fin n => k ≠ l1 ∧ CartanMatrix.D n l1 k ≠ 0) = {p} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, CartanMatrix.D, Matrix.of_apply, hp, hl1]
      split_ifs <;> omega
    rw [deg, hs, Finset.card_singleton]
  have hdeg_l2 : deg (CartanMatrix.D n) l2 = 1 := by
    have hs : (Finset.univ.filter fun k : Fin n => k ≠ l2 ∧ CartanMatrix.D n l2 k ≠ 0) = {p} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, CartanMatrix.D, Matrix.of_apply, hp, hl2]
      split_ifs <;> omega
    rw [deg, hs, Finset.card_singleton]
  refine ⟨p, hdeg_p, ?_⟩
  have hsub : ({l1, l2} : Finset (Fin n)) ⊆
      Finset.univ.filter fun j => j ≠ p ∧ CartanMatrix.D n p j ≠ 0 ∧ deg (CartanMatrix.D n) j = 1 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with rfl | rfl
    · refine ⟨by intro h; have := congrArg Fin.val h; omega, ?_, hdeg_l1⟩
      simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, hp, hl1]; split_ifs <;> omega
    · refine ⟨by intro h; have := congrArg Fin.val h; omega, ?_, hdeg_l2⟩
      simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, hp, hl2]; split_ifs <;> omega
  calc 2 = ({l1, l2} : Finset (Fin n)).card := (Finset.card_pair (by
        intro h; have := congrArg Fin.val h; omega)).symm
    _ ≤ _ := Finset.card_le_card hsub

private theorem G2_has_neg3 : ∃ i j, CartanMatrix.G₂ i j = -3 :=
  ⟨0, 1, by simp [CartanMatrix.G₂]⟩

private theorem F4_has_neg2 : ∃ i j, CartanMatrix.F₄ i j = -2 :=
  ⟨1, 2, by simp [CartanMatrix.F₄]⟩

private theorem F4_no_neg2_from_deg2 :
    ¬ ∃ i j, CartanMatrix.F₄ i j = -2 ∧ deg CartanMatrix.F₄ i = 2 ∧ deg CartanMatrix.F₄ j = 1 := by
  rintro ⟨i, j, h1, _, h3⟩
  fin_cases i <;> fin_cases j <;> simp [CartanMatrix.F₄, deg] at h1 h3
  revert h3; decide

private theorem E6_no_neg2 : ¬ ∃ i j, CartanMatrix.E 6 i j = -2 := by
  rintro ⟨i, j, h⟩
  fin_cases i <;> fin_cases j <;> simp [CartanMatrix.E] at h

private theorem E7_no_neg2 : ¬ ∃ i j, CartanMatrix.E 7 i j = -2 := by
  rintro ⟨i, j, h⟩
  fin_cases i <;> fin_cases j <;> simp [CartanMatrix.E] at h

private theorem E8_no_neg2 : ¬ ∃ i j, CartanMatrix.E 8 i j = -2 := by
  rintro ⟨i, j, h⟩
  fin_cases i <;> fin_cases j <;> simp [CartanMatrix.E] at h

private theorem E6_has_deg3 : ∃ i, deg (CartanMatrix.E 6) i = 3 :=
  ⟨3, by simp [deg, CartanMatrix.E]; decide⟩

private theorem E7_has_deg3 : ∃ i, deg (CartanMatrix.E 7) i = 3 :=
  ⟨3, by simp [deg, CartanMatrix.E]; decide⟩

private theorem E8_has_deg3 : ∃ i, deg (CartanMatrix.E 8) i = 3 :=
  ⟨3, by simp [deg, CartanMatrix.E]; decide⟩

private theorem E6_no_deg3_two_leaves :
    ¬ ∃ i, deg (CartanMatrix.E 6) i = 3 ∧
      2 ≤ (Finset.univ.filter fun j => j ≠ i ∧ CartanMatrix.E 6 i j ≠ 0 ∧ deg (CartanMatrix.E 6) j = 1).card := by
  rintro ⟨i, h1, h2⟩
  fin_cases i <;> simp [deg, CartanMatrix.E] at h1 h2 <;> first | (revert h1; decide) | (revert h2; decide)

private theorem E7_no_deg3_two_leaves :
    ¬ ∃ i, deg (CartanMatrix.E 7) i = 3 ∧
      2 ≤ (Finset.univ.filter fun j => j ≠ i ∧ CartanMatrix.E 7 i j ≠ 0 ∧ deg (CartanMatrix.E 7) j = 1).card := by
  rintro ⟨i, h1, h2⟩
  fin_cases i <;> simp [deg, CartanMatrix.E] at h1 h2 <;> first | (revert h1; decide) | (revert h2; decide)

private theorem E8_no_deg3_two_leaves :
    ¬ ∃ i, deg (CartanMatrix.E 8) i = 3 ∧
      2 ≤ (Finset.univ.filter fun j => j ≠ i ∧ CartanMatrix.E 8 i j ≠ 0 ∧ deg (CartanMatrix.E 8) j = 1).card := by
  rintro ⟨i, h1, h2⟩
  fin_cases i <;> simp [deg, CartanMatrix.E] at h1 h2 <;> first | (revert h1; decide) | (revert h2; decide)

private theorem C4_has_neg2_from_deg1 :
    ∃ i j, CartanMatrix.C 4 i j = -2 ∧ deg (CartanMatrix.C 4) i = 1 ∧ deg (CartanMatrix.C 4) j = 2 :=
  ⟨3, 2, by simp [CartanMatrix.C, deg]; decide⟩

private theorem F4_no_neg2_from_deg1 :
    ¬ ∃ i j, CartanMatrix.F₄ i j = -2 ∧ deg CartanMatrix.F₄ i = 1 ∧ deg CartanMatrix.F₄ j = 2 := by
  rintro ⟨i, j, h1, h2, _⟩
  fin_cases i <;> fin_cases j <;> simp [CartanMatrix.F₄, deg] at h1 h2
  revert h2; decide

private theorem tag_unique {t₁ t₂ : Tag}
    (e : Node t₁ ≃ Node t₂) (he : ∀ i j, (diagram t₁).cm i j = (diagram t₂).cm (e i) (e j))
    (hd : t₁.deltaOrder = t₂.deltaOrder) : t₁ = t₂ := by
  have hr : (diagram t₁).rank = (diagram t₂).rank := same_rank e
  -- Distinguish all 12 Tag constructors by (rank, has -3, has -2, neg2_from_deg2, deg3, deg3_two_leaves, deltaOrder)
  cases t₁ using SimpleQuasiSplitType.byTag with
  | typeA_split n₁ h₁ =>
    cases t₂ using SimpleQuasiSplitType.byTag with
    | typeA_split n₂ h₂ =>
      have : n₁ = n₂ := by change n₁ - 1 = n₂ - 1 at hr; omega
      subst this; rfl
    | typeA_twisted _ _ => cases hd
    | typeB n₂ h₂ => exact absurd ((has_entry_iff e he (-2)).mpr (B_has_neg2 n₂ h₂)) (A_no_neg2 _)
    | typeC n₂ h₂ => exact absurd ((has_entry_iff e he (-2)).mpr (C_has_neg2 n₂ h₂)) (A_no_neg2 _)
    | typeD_split n₂ h₂ =>
      obtain ⟨i, hi, _⟩ := D_has_deg3_two_leaves n₂ h₂
      exact absurd ((has_deg3_iff e he).mpr ⟨i, hi⟩) (A_no_deg3 _)
    | typeD_twisted _ _ => cases hd
    | typeD4_triality isS3 => cases isS3 <;> cases hd
    | typeG2 =>
      exact absurd ((has_entry_iff e he (-3)).mpr G2_has_neg3) (A_no_neg3 _)
    | typeF4 =>
      exact absurd ((has_entry_iff e he (-2)).mpr F4_has_neg2) (A_no_neg2 _)
    | typeE6 tw =>
      cases tw
      · exact absurd ((has_deg3_iff e he).mpr E6_has_deg3) (A_no_deg3 _)
      · cases hd
    | typeE7 => exact absurd ((has_deg3_iff e he).mpr E7_has_deg3) (A_no_deg3 _)
    | typeE8 => exact absurd ((has_deg3_iff e he).mpr E8_has_deg3) (A_no_deg3 _)
  | typeA_twisted n₁ h₁ =>
    cases t₂ using SimpleQuasiSplitType.byTag with
    | typeA_split _ _ => cases hd
    | typeA_twisted n₂ h₂ =>
      have : n₁ = n₂ := by change n₁ - 1 = n₂ - 1 at hr; omega
      subst this; rfl
    | typeB _ _ => cases hd
    | typeC _ _ => cases hd
    | typeD_split _ _ => cases hd
    | typeD_twisted n₂ h₂ =>
      obtain ⟨i, hi, _⟩ := D_has_deg3_two_leaves n₂ h₂
      exact absurd ((has_deg3_iff e he).mpr ⟨i, hi⟩) (A_no_deg3 _)
    | typeD4_triality isS3 => cases isS3 <;> cases hd
    | typeG2 => cases hd
    | typeF4 => cases hd
    | typeE6 tw =>
      cases tw
      · cases hd
      · exact absurd ((has_deg3_iff e he).mpr E6_has_deg3) (A_no_deg3 _)
    | typeE7 => cases hd
    | typeE8 => cases hd
  | typeB n₁ h₁ =>
    cases t₂ using SimpleQuasiSplitType.byTag with
    | typeA_split _ _ => exact absurd ((has_entry_iff e he (-2)).mp (B_has_neg2 n₁ h₁)) (A_no_neg2 _)
    | typeA_twisted _ _ => cases hd
    | typeB n₂ h₂ =>
      have : n₁ = n₂ := hr; subst this; rfl
    | typeC n₂ h₂ =>
      have hn : n₁ = n₂ := hr; subst hn
      exact absurd ((has_neg2_from_deg2_iff e he).mp (B_has_neg2_from_deg2 n₁ h₂))
        (C_not_neg2_from_deg2 n₁ h₂)
    | typeD_split _ _ => exact absurd ((has_entry_iff e he (-2)).mp (B_has_neg2 n₁ h₁)) (D_no_neg2 _)
    | typeD_twisted _ _ => cases hd
    | typeD4_triality isS3 => cases isS3 <;> cases hd
    | typeG2 => exact absurd ((has_entry_iff e he (-3)).mpr G2_has_neg3) (B_no_neg3 _)
    | typeF4 =>
      have hn : n₁ = 4 := hr; subst hn
      exact absurd ((has_neg2_from_deg2_iff e he).mp (B_has_neg2_from_deg2 4 (by omega))) F4_no_neg2_from_deg2
    | typeE6 tw =>
      cases tw
      · exact absurd ((has_entry_iff e he (-2)).mp (B_has_neg2 n₁ h₁)) E6_no_neg2
      · cases hd
    | typeE7 => exact absurd ((has_entry_iff e he (-2)).mp (B_has_neg2 n₁ h₁)) E7_no_neg2
    | typeE8 => exact absurd ((has_entry_iff e he (-2)).mp (B_has_neg2 n₁ h₁)) E8_no_neg2
  | typeC n₁ h₁ =>
    cases t₂ using SimpleQuasiSplitType.byTag with
    | typeA_split _ _ => exact absurd ((has_entry_iff e he (-2)).mp (C_has_neg2 n₁ h₁)) (A_no_neg2 _)
    | typeA_twisted _ _ => cases hd
    | typeB n₂ h₂ =>
      have hn : n₁ = n₂ := hr; subst hn
      exact absurd ((has_neg2_from_deg2_iff e he).mpr (B_has_neg2_from_deg2 n₁ h₁))
        (C_not_neg2_from_deg2 n₁ h₁)
    | typeC n₂ h₂ =>
      have : n₁ = n₂ := hr; subst this; rfl
    | typeD_split _ _ => exact absurd ((has_entry_iff e he (-2)).mp (C_has_neg2 n₁ h₁)) (D_no_neg2 _)
    | typeD_twisted _ _ => cases hd
    | typeD4_triality isS3 => cases isS3 <;> cases hd
    | typeG2 => exact absurd ((has_entry_iff e he (-3)).mpr G2_has_neg3) (C_no_neg3 _)
    | typeF4 =>
      have hn : n₁ = 4 := hr; subst hn
      obtain ⟨i, j, h1, h2, h3⟩ := C4_has_neg2_from_deg1
      exact absurd ⟨e i, e j, (he i j).symm.trans h1, (deg_congr e he i).symm.trans h2,
        (deg_congr e he j).symm.trans h3⟩ F4_no_neg2_from_deg1
    | typeE6 tw =>
      cases tw
      · exact absurd ((has_entry_iff e he (-2)).mp (C_has_neg2 n₁ h₁)) E6_no_neg2
      · cases hd
    | typeE7 => exact absurd ((has_entry_iff e he (-2)).mp (C_has_neg2 n₁ h₁)) E7_no_neg2
    | typeE8 => exact absurd ((has_entry_iff e he (-2)).mp (C_has_neg2 n₁ h₁)) E8_no_neg2
  | typeD_split n₁ h₁ =>
    cases t₂ using SimpleQuasiSplitType.byTag with
    | typeA_split _ _ =>
      obtain ⟨i, hi, _⟩ := D_has_deg3_two_leaves n₁ h₁
      exact absurd ((has_deg3_iff e he).mp ⟨i, hi⟩) (A_no_deg3 _)
    | typeA_twisted _ _ => cases hd
    | typeB n₂ h₂ => exact absurd ((has_entry_iff e he (-2)).mpr (B_has_neg2 n₂ h₂)) (D_no_neg2 _)
    | typeC n₂ h₂ => exact absurd ((has_entry_iff e he (-2)).mpr (C_has_neg2 n₂ h₂)) (D_no_neg2 _)
    | typeD_split n₂ h₂ =>
      have : n₁ = n₂ := hr; subst this; rfl
    | typeD_twisted _ _ => cases hd
    | typeD4_triality isS3 => cases isS3 <;> cases hd
    | typeG2 => change n₁ = 2 at hr; omega
    | typeF4 => exact absurd ((has_entry_iff e he (-2)).mpr F4_has_neg2) (D_no_neg2 _)
    | typeE6 tw =>
      cases tw
      · exact absurd ((has_deg3_two_leaves_iff e he).mp (D_has_deg3_two_leaves n₁ h₁)) E6_no_deg3_two_leaves
      · cases hd
    | typeE7 => exact absurd ((has_deg3_two_leaves_iff e he).mp (D_has_deg3_two_leaves n₁ h₁)) E7_no_deg3_two_leaves
    | typeE8 => exact absurd ((has_deg3_two_leaves_iff e he).mp (D_has_deg3_two_leaves n₁ h₁)) E8_no_deg3_two_leaves
  | typeD_twisted n₁ h₁ =>
    cases t₂ using SimpleQuasiSplitType.byTag with
    | typeA_split _ _ => cases hd
    | typeA_twisted _ _ =>
      obtain ⟨i, hi, _⟩ := D_has_deg3_two_leaves n₁ h₁
      exact absurd ((has_deg3_iff e he).mp ⟨i, hi⟩) (A_no_deg3 _)
    | typeB _ _ => cases hd
    | typeC _ _ => cases hd
    | typeD_split _ _ => cases hd
    | typeD_twisted n₂ h₂ =>
      have : n₁ = n₂ := hr; subst this; rfl
    | typeD4_triality isS3 => cases isS3 <;> cases hd
    | typeG2 => cases hd
    | typeF4 => cases hd
    | typeE6 tw =>
      cases tw
      · cases hd
      · exact absurd ((has_deg3_two_leaves_iff e he).mp (D_has_deg3_two_leaves n₁ h₁)) E6_no_deg3_two_leaves
    | typeE7 => cases hd
    | typeE8 => cases hd
  | typeD4_triality b₁ =>
    cases t₂ using SimpleQuasiSplitType.byTag with
    | typeD4_triality b₂ =>
      cases b₁ <;> cases b₂ <;> first | rfl | cases hd
    | typeE6 tw => cases b₁ <;> cases tw <;> cases hd
    | _ => cases b₁ <;> cases hd
  | typeG2 =>
    cases t₂ using SimpleQuasiSplitType.byTag with
    | typeG2 => rfl
    | typeA_split _ _ => exact absurd ((has_entry_iff e he (-3)).mp G2_has_neg3) (A_no_neg3 _)
    | typeB _ _ => exact absurd ((has_entry_iff e he (-3)).mp G2_has_neg3) (B_no_neg3 _)
    | typeC _ _ => exact absurd ((has_entry_iff e he (-3)).mp G2_has_neg3) (C_no_neg3 _)
    | typeD_split n₂ h₂ => change 2 = n₂ at hr; omega
    | typeF4 => change 2 = 4 at hr; omega
    | typeE6 _ => change 2 = 6 at hr; omega
    | typeE7 => change 2 = 7 at hr; omega
    | typeE8 => change 2 = 8 at hr; omega
    | typeD4_triality b => cases b <;> cases hd
    | _ => cases hd
  | typeF4 =>
    cases t₂ using SimpleQuasiSplitType.byTag with
    | typeF4 => rfl
    | typeA_split _ _ => exact absurd ((has_entry_iff e he (-2)).mp F4_has_neg2) (A_no_neg2 _)
    | typeB n₂ h₂ =>
      have hn : 4 = n₂ := hr; subst hn
      exact absurd ((has_neg2_from_deg2_iff e he).mpr (B_has_neg2_from_deg2 4 (by omega))) F4_no_neg2_from_deg2
    | typeC n₂ h₂ =>
      have hn : 4 = n₂ := hr; subst hn
      obtain ⟨i, j, h1, h2, h3⟩ := C4_has_neg2_from_deg1
      let i' : Node (SimpleQuasiSplitType.typeC 4 h₂) := i
      let j' : Node (SimpleQuasiSplitType.typeC 4 h₂) := j
      have h1' := he (e.symm i') (e.symm j')
      rw [e.apply_symm_apply, e.apply_symm_apply] at h1'
      have h2' := deg_congr e he (e.symm i')
      rw [e.apply_symm_apply] at h2'
      have h3' := deg_congr e he (e.symm j')
      rw [e.apply_symm_apply] at h3'
      exact absurd ⟨e.symm i', e.symm j', h1'.trans h1, h2'.trans h2, h3'.trans h3⟩ F4_no_neg2_from_deg1
    | typeD_split _ _ => exact absurd ((has_entry_iff e he (-2)).mp F4_has_neg2) (D_no_neg2 _)
    | typeG2 => change 4 = 2 at hr; omega
    | typeE6 _ => change 4 = 6 at hr; omega
    | typeE7 => change 4 = 7 at hr; omega
    | typeE8 => change 4 = 8 at hr; omega
    | typeD4_triality b => cases b <;> cases hd
    | _ => cases hd
  | typeE6 b₁ =>
    cases t₂ using SimpleQuasiSplitType.byTag with
    | typeE6 b₂ => cases b₁ <;> cases b₂ <;> first | rfl | cases hd
    | typeA_split _ _ =>
      cases b₁
      · exact absurd ((has_deg3_iff e he).mp E6_has_deg3) (A_no_deg3 _)
      · cases hd
    | typeA_twisted _ _ =>
      cases b₁
      · cases hd
      · exact absurd ((has_deg3_iff e he).mp E6_has_deg3) (A_no_deg3 _)
    | typeB n₂ h₂ =>
      cases b₁
      · exact absurd ((has_entry_iff e he (-2)).mpr (B_has_neg2 n₂ h₂)) E6_no_neg2
      · cases hd
    | typeC n₂ h₂ =>
      cases b₁
      · exact absurd ((has_entry_iff e he (-2)).mpr (C_has_neg2 n₂ h₂)) E6_no_neg2
      · cases hd
    | typeD_split n₂ h₂ =>
      cases b₁
      · exact absurd ((has_deg3_two_leaves_iff e he).mpr (D_has_deg3_two_leaves n₂ h₂)) E6_no_deg3_two_leaves
      · cases hd
    | typeD_twisted n₂ h₂ =>
      cases b₁
      · cases hd
      · exact absurd ((has_deg3_two_leaves_iff e he).mpr (D_has_deg3_two_leaves n₂ h₂)) E6_no_deg3_two_leaves
    | typeD4_triality b₂ => cases b₁ <;> cases b₂ <;> cases hd
    | typeG2 => change 6 = 2 at hr; omega
    | typeF4 => change 6 = 4 at hr; omega
    | typeE7 => change 6 = 7 at hr; omega
    | typeE8 => change 6 = 8 at hr; omega
  | typeE7 =>
    cases t₂ using SimpleQuasiSplitType.byTag with
    | typeE7 => rfl
    | typeA_split _ _ => exact absurd ((has_deg3_iff e he).mp E7_has_deg3) (A_no_deg3 _)
    | typeB n₂ h₂ => exact absurd ((has_entry_iff e he (-2)).mpr (B_has_neg2 n₂ h₂)) E7_no_neg2
    | typeC n₂ h₂ => exact absurd ((has_entry_iff e he (-2)).mpr (C_has_neg2 n₂ h₂)) E7_no_neg2
    | typeD_split n₂ h₂ => exact absurd ((has_deg3_two_leaves_iff e he).mpr (D_has_deg3_two_leaves n₂ h₂)) E7_no_deg3_two_leaves
    | typeG2 => change 7 = 2 at hr; omega
    | typeF4 => change 7 = 4 at hr; omega
    | typeE6 _ => change 7 = 6 at hr; omega
    | typeE8 => change 7 = 8 at hr; omega
    | typeD4_triality b => cases b <;> cases hd
    | _ => cases hd
  | typeE8 =>
    cases t₂ using SimpleQuasiSplitType.byTag with
    | typeE8 => rfl
    | typeA_split _ _ => exact absurd ((has_deg3_iff e he).mp E8_has_deg3) (A_no_deg3 _)
    | typeB n₂ h₂ => exact absurd ((has_entry_iff e he (-2)).mpr (B_has_neg2 n₂ h₂)) E8_no_neg2
    | typeC n₂ h₂ => exact absurd ((has_entry_iff e he (-2)).mpr (C_has_neg2 n₂ h₂)) E8_no_neg2
    | typeD_split n₂ h₂ => exact absurd ((has_deg3_two_leaves_iff e he).mpr (D_has_deg3_two_leaves n₂ h₂)) E8_no_deg3_two_leaves
    | typeG2 => change 8 = 2 at hr; omega
    | typeF4 => change 8 = 4 at hr; omega
    | typeE6 _ => change 8 = 6 at hr; omega
    | typeE7 => change 8 = 7 at hr; omega
    | typeD4_triality b => cases b <;> cases hd
    | _ => cases hd

/-! ### Step 4: Subgroup conjugacy in groups of order 1, 2, or 6 -/

private theorem conj_subgroups_of_order_1_2_6 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 6)
    (H₁ H₂ : Subgroup G) (hcard : Nat.card H₁ = Nat.card H₂) :
    ∃ g : G, ∀ u : G, u ∈ H₁ ↔ g * u * g⁻¹ ∈ H₂ := by
  have hdvd : Nat.card H₁ ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H₁
  have hpos : 0 < Nat.card H₁ := Nat.card_pos
  by_cases h1 : Nat.card H₁ = 1
  · refine ⟨1, fun u => ?_⟩
    simp only [one_mul, inv_one, mul_one]
    have hH1 : H₁ = ⊥ := Subgroup.card_eq_one.mp h1
    have hH2 : H₂ = ⊥ := Subgroup.card_eq_one.mp (hcard.symm.trans h1)
    rw [hH1, hH2]
  · by_cases htop : Nat.card H₁ = Nat.card G
    · refine ⟨1, fun u => ?_⟩
      simp only [one_mul, inv_one, mul_one]
      have hH1 : H₁ = ⊤ := Subgroup.eq_top_of_card_eq H₁ htop
      have hH2 : H₂ = ⊤ := Subgroup.eq_top_of_card_eq H₂ (hcard.symm.trans htop)
      rw [hH1, hH2]
    · have hG6 : Nat.card G = 6 := by
        rcases hG with h | h | h
        · have := Nat.le_of_dvd (by omega) hdvd; omega
        · have hle := Nat.le_of_dvd (by omega) hdvd
          have : Nat.card H₁ = 1 ∨ Nat.card H₁ = 2 := by
            rcases Nat.dvd_prime Nat.prime_two |>.mp (h ▸ hdvd) with h' | h' <;> omega
          omega
        · exact h
      have h23 : Nat.card H₁ = 2 ∨ Nat.card H₁ = 3 := by
        have hdvd6 : Nat.card H₁ ∣ 6 := hG6 ▸ hdvd
        have hle6 := Nat.le_of_dvd (by omega) hdvd6
        have hne4 : Nat.card H₁ ≠ 4 := fun h4 => by rw [h4] at hdvd6; exact absurd hdvd6 (by decide)
        have hne5 : Nat.card H₁ ≠ 5 := fun h5 => by rw [h5] at hdvd6; exact absurd hdvd6 (by decide)
        omega
      rcases h23 with h2 | h3
      · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hfac : (6 : ℕ).factorization 2 = 1 := by
          rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by decide) (by decide)]
          simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two,
            Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by decide), add_zero]
        let P₁ : Sylow 2 G :=
          Sylow.ofCard H₁ (by rw [h2, hG6, hfac, pow_one])
        let P₂ : Sylow 2 G :=
          Sylow.ofCard H₂ (by rw [← hcard, h2, hG6, hfac, pow_one])
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P₁ P₂
        refine ⟨g, fun u => ?_⟩
        have hP1 : (P₁ : Subgroup G) = H₁ := rfl
        have hP2 : (P₂ : Subgroup G) = H₂ := rfl
        have hconj : ((g • P₁ : Sylow 2 G) : Subgroup G) = H₂ := by rw [hg, hP2]
        rw [← hconj, ← hP1]
        constructor
        · intro hu
          exact ⟨u, hu, rfl⟩
        · rintro ⟨v, hv, hvu⟩
          have hveq : v = u := by
            have : g * v * g⁻¹ = g * u * g⁻¹ := hvu
            exact mul_left_cancel (mul_right_cancel this)
          exact hveq ▸ hv
      · have heq : H₁ = H₂ := by
          by_contra hne
          have hinf_lt : Nat.card (H₁ ⊓ H₂ : Subgroup G) < 3 := by
            have hle := Subgroup.card_dvd_of_le (inf_le_left : H₁ ⊓ H₂ ≤ H₁)
            have hne3 : Nat.card (H₁ ⊓ H₂ : Subgroup G) ≠ 3 := by
              intro h3'
              have he1 : (H₁ ⊓ H₂ : Subgroup G) = H₁ :=
                Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)
              have hle12 : H₁ ≤ H₂ := he1 ▸ inf_le_right
              exact hne (Subgroup.eq_of_le_of_card_ge hle12 (by omega))
            have := Nat.le_of_dvd (by omega) (h3 ▸ hle)
            omega
          have hinf1 : Nat.card (H₁ ⊓ H₂ : Subgroup G) = 1 := by
            have hd := Subgroup.card_dvd_of_le (inf_le_left : H₁ ⊓ H₂ ≤ H₁)
            have hp : 0 < Nat.card (H₁ ⊓ H₂ : Subgroup G) := Nat.card_pos
            rw [h3] at hd
            rcases (Nat.dvd_prime Nat.prime_three).mp hd with h' | h' <;> omega
          have hinf_bot : (H₁ ⊓ H₂ : Subgroup G) = ⊥ := Subgroup.card_eq_one.mp hinf1
          have hinj : Function.Injective (fun p : H₁ × H₂ => (p.1 : G) * (p.2 : G)) := by
            rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq_mul
            dsimp only at heq_mul
            have hmem : a₂⁻¹ * a₁ ∈ (H₁ ⊓ H₂ : Subgroup G) := by
              refine ⟨H₁.mul_mem (H₁.inv_mem ha₂) ha₁, ?_⟩
              have : a₂⁻¹ * a₁ = b₂ * b₁⁻¹ := by
                rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
                exact heq_mul
              rw [this]
              exact H₂.mul_mem hb₂ (H₂.inv_mem hb₁)
            rw [hinf_bot, Subgroup.mem_bot, inv_mul_eq_one] at hmem
            subst hmem
            have hb : b₁ = b₂ := mul_left_cancel heq_mul
            subst hb
            rfl
          have hle6 : Nat.card (H₁ × H₂) ≤ Nat.card G :=
            Nat.card_le_card_of_injective _ hinj
          rw [Nat.card_prod, h3, ← hcard, h3, hG6] at hle6
          omega
        refine ⟨1, fun u => ?_⟩
        simp only [one_mul, inv_one, mul_one, heq]

/-! ### Step 5: Main classification theorem -/

private def autSubgroup : Subgroup (Perm I) where
  carrier := {u : Perm I | preserves A u}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {u v} hu hv i j => (hu (v i) (v j)).trans (hv i j)
  inv_mem' := fun {u} hu i j => by
    have h1 := hu (u⁻¹ i) (u⁻¹ j)
    have h2 : u (u⁻¹ i) = i := u.apply_symm_apply i
    have h3 : u (u⁻¹ j) = j := u.apply_symm_apply j
    rw [h2, h3] at h1
    exact h1.symm

theorem classify (h : finiteType A) (inv : ∀ g, preserves A (ρ g)) :
    (∃! t : Tag, realizes A ρ t) ∧
    ∀ t : Tag, realizes A ρ t →
      Nat.card {u : Perm I // preserves A u} = t.diagramAutOrder ∧
      (∀ p : ℕ, Nat.Prime p → ∃! k : ℕ, row p k t) ∧
      ∀ H : Subgroup (Perm I), (∀ u ∈ H, preserves A u) →
        Nat.card H = t.deltaOrder →
        ∃ e : Perm I, preserves A e ∧ ∀ u : Perm I,
          u ∈ ρ.range ↔ e * u * e⁻¹ ∈ H := by
  let n := Fintype.card I
  let eI : I ≃ Fin n := Fintype.equivFin I
  let A' : Matrix (Fin n) (Fin n) ℤ := fun i j => A (eI.symm i) (eI.symm j)
  have hfin' : finiteType A' := by
    obtain ⟨⟨i₀⟩, hdiag, hoff, hzero, hconn, d, hd_pos, hsym, hpos⟩ := h
    refine ⟨⟨eI i₀⟩, fun i => hdiag _, fun i j hij => hoff _ _ (fun h => hij (eI.symm.injective h)),
      fun i j => hzero _ _, fun i j => ?_, d ∘ eI.symm, fun i => hd_pos _,
      fun i j => hsym _ _, fun x hx => ?_⟩
    · have hp := hconn (eI.symm i) (eI.symm j)
      have hmap : ∀ u v, Relation.ReflTransGen (fun r s => A r s ≠ 0) u v →
          Relation.ReflTransGen (fun r s => A' r s ≠ 0) (eI u) (eI v) := by
        intro u v hp'
        induction hp' with
        | refl => exact .refl
        | @tail b c _ hbc ih =>
          exact ih.tail (by simp only [A', Equiv.symm_apply_apply]; exact hbc)
      simpa only [Equiv.apply_symm_apply] using hmap _ _ hp
    · have hx' : (x ∘ eI) ≠ 0 := by
        intro h0; apply hx; funext i
        have := congrFun h0 (eI.symm i)
        simpa only [Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] using this
      have hp := hpos (x ∘ eI) hx'
      have hsum_eq : (∑ i, ∑ j, (x ∘ eI) i * d i * (A i j : ℚ) * (x ∘ eI) j) =
          ∑ i, ∑ j, x i * (d ∘ eI.symm) i * (A' i j : ℚ) * x j := by
        rw [← Equiv.sum_comp eI.symm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp eI.symm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Function.comp_apply, Equiv.apply_symm_apply, A']
      rwa [hsum_eq] at hp
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr h.1
  have hfc : A'.IsFiniteCartan := to_isFiniteCartan A' hfin'
  have hind : A'.IsIndecomposable := to_isIndecomposable A' hfin'
  have hclass := (Conjectures.Liuxiv.CartanDiagramOrder n A' hn_pos hfc hind).1
  -- Bijection between {u : Perm I // preserves A u} and {σ : Perm (Fin n) // preserves A' σ}
  let autEquiv : {u : Perm I // preserves A u} ≃
      {σ : Perm (Fin n) // ∀ i j, A' (σ i) (σ j) = A' i j} :=
    { toFun := fun ⟨u, hu⟩ => ⟨eI.symm.trans (u.trans eI), fun i j => by
        simp only [A', Equiv.trans_apply, Equiv.symm_apply_apply]; exact hu _ _⟩
      invFun := fun ⟨σ, hσ⟩ => ⟨eI.trans (σ.trans eI.symm), fun i j => by
        have h1 := hσ (eI i) (eI j)
        simpa only [A', Equiv.trans_apply, Equiv.symm_apply_apply] using h1⟩
      left_inv := fun ⟨u, _⟩ => Subtype.ext (Equiv.ext fun i => by simp)
      right_inv := fun ⟨σ, _⟩ => Subtype.ext (Equiv.ext fun i => by simp) }
  have hcard_aut : Nat.card {u : Perm I // preserves A u} =
      Nat.card {σ : Perm (Fin n) // ∀ i j, A' (σ i) (σ j) = A' i j} := Nat.card_congr autEquiv
  have hrange_le : ρ.range ≤ autSubgroup A := by
    rintro _ ⟨g, rfl⟩; exact inv g
  have hcard_aut_sub : Nat.card (autSubgroup A) = Nat.card {u : Perm I // preserves A u} := rfl
  have hdvd_range : Nat.card ρ.range ∣ Nat.card {u : Perm I // preserves A u} := by
    rw [← hcard_aut_sub]
    exact Subgroup.card_dvd_of_le hrange_le
  have hpos_range : 0 < Nat.card ρ.range := Nat.card_pos
  -- Construct witness t : Tag with realizes A ρ t AND diagramAutOrder match
  have hex : ∃ t : Tag, realizes A ρ t ∧ Nat.card {u : Perm I // preserves A u} = t.diagramAutOrder := by
    have lift_iso : ∀ {r : ℕ} {B : Matrix (Fin r) (Fin r) ℤ},
        (∃ e : Fin n ≃ Fin r, ∀ i j, A' i j = B (e i) (e j)) →
        ∃ e : I ≃ Fin r, ∀ i j, A i j = B (e i) (e j) := by
      rintro r B ⟨e, he⟩
      refine ⟨eI.trans e, fun i j => ?_⟩
      have h1 := he (eI i) (eI j)
      simpa only [A', Equiv.symm_apply_apply, Equiv.trans_apply] using h1
    rcases hclass with ⟨hsame, hsize⟩ | ⟨h2, hsame, hsize⟩ | ⟨h3, hsame, hsize⟩ |
        ⟨h4, hsame, hsize⟩ | ⟨hsame, hsize⟩ | ⟨hsame, hsize⟩ | ⟨hsame, hsize⟩ |
        ⟨hsame, hsize⟩ | ⟨hsame, hsize⟩
    · -- A n
      rw [← hcard_aut] at hsize
      by_cases hn1 : n = 1
      · simp only [hn1, ↓reduceIte] at hsize
        have hr1 : Nat.card ρ.range = 1 := by
          have := Nat.le_of_dvd (by omega) (hsize ▸ hdvd_range); omega
        refine ⟨.typeA_split 2 (by omega), ⟨?_, hr1⟩, hsize⟩
        obtain ⟨e, he⟩ := lift_iso hsame
        exact ⟨e.trans (finCongr hn1), fun i j => by
          have h1 := he i j
          change A i j = CartanMatrix.A 1 ((finCongr hn1) (e i)) ((finCongr hn1) (e j))
          simpa only [Equiv.trans_apply, finCongr_apply, CartanMatrix.A, Matrix.of_apply,
            Fin.ext_iff, Fin.val_cast] using h1⟩
      · simp only [hn1, ↓reduceIte] at hsize
        have h12 : Nat.card ρ.range = 1 ∨ Nat.card ρ.range = 2 := by
          rcases (Nat.dvd_prime Nat.prime_two).mp (hsize ▸ hdvd_range) with h' | h' <;> omega
        rcases h12 with hr1 | hr2
        · refine ⟨.typeA_split (n + 1) (by omega), ⟨?_, hr1⟩, ?_⟩
          · obtain ⟨e, he⟩ := lift_iso hsame
            exact ⟨e, he⟩
          · rw [hsize]; change 2 = if n + 1 = 2 then 1 else 2; split_ifs <;> omega
        · refine ⟨.typeA_twisted (n + 1) (by omega), ⟨?_, hr2⟩, hsize⟩
          obtain ⟨e, he⟩ := lift_iso hsame
          exact ⟨e, he⟩
    · -- B n
      rw [← hcard_aut] at hsize
      have hr1 : Nat.card ρ.range = 1 := by
        have := Nat.le_of_dvd (by omega) (hsize ▸ hdvd_range); omega
      exact ⟨.typeB n h2, ⟨lift_iso hsame, hr1⟩, hsize⟩
    · -- C n
      rw [← hcard_aut] at hsize
      have hr1 : Nat.card ρ.range = 1 := by
        have := Nat.le_of_dvd (by omega) (hsize ▸ hdvd_range); omega
      exact ⟨.typeC n h3, ⟨lift_iso hsame, hr1⟩, hsize⟩
    · -- D n
      rw [← hcard_aut] at hsize
      by_cases hn4 : n = 4
      · simp only [hn4, ↓reduceIte] at hsize
        have hsame4 : ∃ e : I ≃ Fin 4, ∀ i j, A i j = CartanMatrix.D 4 (e i) (e j) := by
          obtain ⟨e, he⟩ := lift_iso hsame
          exact ⟨e.trans (finCongr hn4), fun i j => by
            have h1 := he i j
            simpa only [Equiv.trans_apply, finCongr_apply, CartanMatrix.D, Matrix.of_apply,
              Fin.ext_iff, Fin.val_cast, hn4] using h1⟩
        have hdvd6 : Nat.card ρ.range ∣ 6 := hsize ▸ hdvd_range
        have hle6 := Nat.le_of_dvd (by omega) hdvd6
        have hcases : Nat.card ρ.range = 1 ∨ Nat.card ρ.range = 2 ∨
            Nat.card ρ.range = 3 ∨ Nat.card ρ.range = 6 := by
          have hne4 : Nat.card ρ.range ≠ 4 := fun h4 => by rw [h4] at hdvd6; exact absurd hdvd6 (by decide)
          have hne5 : Nat.card ρ.range ≠ 5 := fun h5 => by rw [h5] at hdvd6; exact absurd hdvd6 (by decide)
          omega
        rcases hcases with hr1 | hr2 | hr3 | hr6
        · exact ⟨.typeD_split 4 (by omega), ⟨hsame4, hr1⟩, hsize⟩
        · exact ⟨.typeD_twisted 4 (by omega), ⟨hsame4, hr2⟩, hsize⟩
        · exact ⟨.typeD4_triality false, ⟨hsame4, hr3⟩, hsize⟩
        · exact ⟨.typeD4_triality true, ⟨hsame4, hr6⟩, hsize⟩
      · simp only [hn4, ↓reduceIte] at hsize
        have h12 : Nat.card ρ.range = 1 ∨ Nat.card ρ.range = 2 := by
          rcases (Nat.dvd_prime Nat.prime_two).mp (hsize ▸ hdvd_range) with h' | h' <;> omega
        rcases h12 with hr1 | hr2
        · refine ⟨.typeD_split n h4, ⟨lift_iso hsame, hr1⟩, ?_⟩
          rw [hsize]; change 2 = if n = 4 then 6 else 2; simp only [hn4, ↓reduceIte]
        · refine ⟨.typeD_twisted n h4, ⟨lift_iso hsame, hr2⟩, ?_⟩
          rw [hsize]; change 2 = if n = 4 then 6 else 2; simp only [hn4, ↓reduceIte]
    · -- E 6
      rw [← hcard_aut] at hsize
      have h12 : Nat.card ρ.range = 1 ∨ Nat.card ρ.range = 2 := by
        rcases (Nat.dvd_prime Nat.prime_two).mp (hsize ▸ hdvd_range) with h' | h' <;> omega
      rcases h12 with hr1 | hr2
      · exact ⟨.typeE6 false, ⟨lift_iso hsame, hr1⟩, hsize⟩
      · exact ⟨.typeE6 true, ⟨lift_iso hsame, hr2⟩, hsize⟩
    · -- E 7
      rw [← hcard_aut] at hsize
      have hr1 : Nat.card ρ.range = 1 := by
        have := Nat.le_of_dvd (by omega) (hsize ▸ hdvd_range); omega
      exact ⟨.typeE7, ⟨lift_iso hsame, hr1⟩, hsize⟩
    · -- E 8
      rw [← hcard_aut] at hsize
      have hr1 : Nat.card ρ.range = 1 := by
        have := Nat.le_of_dvd (by omega) (hsize ▸ hdvd_range); omega
      exact ⟨.typeE8, ⟨lift_iso hsame, hr1⟩, hsize⟩
    · -- F 4
      rw [← hcard_aut] at hsize
      have hr1 : Nat.card ρ.range = 1 := by
        have := Nat.le_of_dvd (by omega) (hsize ▸ hdvd_range); omega
      exact ⟨.typeF4, ⟨lift_iso hsame, hr1⟩, hsize⟩
    · -- G 2
      rw [← hcard_aut] at hsize
      have hr1 : Nat.card ρ.range = 1 := by
        have := Nat.le_of_dvd (by omega) (hsize ▸ hdvd_range); omega
      exact ⟨.typeG2, ⟨lift_iso hsame, hr1⟩, hsize⟩
  obtain ⟨t₀, ht₀_real, ht₀_aut⟩ := hex
  have huniq : ∀ t : Tag, realizes A ρ t → t = t₀ := by
    intro t ⟨⟨et, het⟩, htd⟩
    obtain ⟨⟨et₀, het₀⟩, ht₀d⟩ := ht₀_real
    refine tag_unique (et.symm.trans et₀) (fun i j => ?_) (htd.symm.trans ht₀d)
    have h1 := het (et.symm i) (et.symm j)
    rw [et.apply_symm_apply, et.apply_symm_apply] at h1
    exact h1.symm.trans (het₀ (et.symm i) (et.symm j))
  refine ⟨⟨t₀, ht₀_real, huniq⟩, ?_⟩
  intro t ht
  have htt₀ : t = t₀ := huniq t ht
  subst htt₀
  refine ⟨ht₀_aut, row_unique t, ?_⟩
  intro H hH hHcard
  have hH_le : H ≤ autSubgroup A := fun u hu => hH u hu
  have hG_cases : Nat.card (autSubgroup A) = 1 ∨ Nat.card (autSubgroup A) = 2 ∨
      Nat.card (autSubgroup A) = 6 := by
    rw [hcard_aut_sub, ht₀_aut]
    cases t using SimpleQuasiSplitType.byTag with
    | typeA_split k _ =>
      change (if k = 2 then 1 else 2) = 1 ∨ (if k = 2 then 1 else 2) = 2 ∨ (if k = 2 then 1 else 2) = 6
      split_ifs <;> omega
    | typeD_split k _ | typeD_twisted k _ =>
      change (if k = 4 then 6 else 2) = 1 ∨ (if k = 4 then 6 else 2) = 2 ∨ (if k = 4 then 6 else 2) = 6
      split_ifs <;> omega
    | typeA_twisted _ _ | typeE6 _ => right; left; rfl
    | typeD4_triality _ => right; right; rfl
    | typeB _ _ | typeC _ _ | typeG2 | typeF4 | typeE7 | typeE8 => left; rfl
  let H₁ : Subgroup (autSubgroup A) := ρ.range.subgroupOf (autSubgroup A)
  let H₂ : Subgroup (autSubgroup A) := H.subgroupOf (autSubgroup A)
  have hcard1 : Nat.card H₁ = Nat.card ρ.range :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hrange_le).toEquiv
  have hcard2 : Nat.card H₂ = Nat.card H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH_le).toEquiv
  obtain ⟨⟨e, he⟩, hconj⟩ := conj_subgroups_of_order_1_2_6 hG_cases H₁ H₂
    (by rw [hcard1, hcard2, ht₀_real.2, hHcard])
  refine ⟨e, he, fun u => ?_⟩
  by_cases hu : preserves A u
  · exact hconj ⟨u, hu⟩
  · constructor
    · intro hmem; exact absurd (hrange_le hmem) hu
    · intro hmem
      have hconj_pres : preserves A (e * u * e⁻¹) := hH _ hmem
      have hu_pres : preserves A u := by
        have h1 := (autSubgroup A).mul_mem ((autSubgroup A).inv_mem he)
          ((autSubgroup A).mul_mem hconj_pres he)
        have h2 : e⁻¹ * (e * u * e⁻¹ * e) = u := by group
        rwa [h2] at h1
      exact absurd hu_pres hu

end Liuxiv.CartanActionTable
end
