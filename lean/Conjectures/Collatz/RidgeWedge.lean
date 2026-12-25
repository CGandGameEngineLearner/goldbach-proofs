import Mathlib

open Finset

private lemma sectorBound {ι : Type} (S : Finset ι) (U V : ι → ℝ) (A B : ℝ)
    (ha : 0 < A) (hb : 0 < B)
    (h : ∀ x ∈ S, 0 < U x ∧ U x ≤ A ∧ 0 ≤ V x ∧ A*V x ≤ B*U x)
    (det : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      V x*U y+1 ≤ V y*U x ∨ V y*U x+1 ≤ V x*U y) :
    (S.card : ℝ) ≤ A*B+1 := by
  let f := fun x => A^2 * V x / U x
  have sep (x) (hx : x ∈ S) (y) (hy : y ∈ S) (d : V x*U y+1 ≤ V y*U x) :
      ⌊f x⌋₊ < ⌊f y⌋₊ := by
    obtain ⟨px,qx,vx,_⟩ := h x hx
    obtain ⟨py,qy,_,_⟩ := h y hy
    have z : f x+1 ≤ f y := by
      dsimp [f]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left d (sq_nonneg A),
        mul_le_mul qx qy py.le ha.le]
    have w := Nat.floor_le (show 0 ≤ f x from div_nonneg (mul_nonneg (sq_nonneg _) vx) px.le)
    exact_mod_cast (by linarith [Nat.lt_floor_add_one (f y)] : (⌊f x⌋₊ : ℝ) < ⌊f y⌋₊)
  have c : S.card ≤ (range (⌊A*B⌋₊+1)).card := by
    apply card_le_card_of_injOn (fun x => ⌊f x⌋₊)
    · intro x hx
      obtain ⟨px,_,_,b⟩ := h x hx
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.floor_mono
      apply (div_le_iff₀ px).mpr
      nlinarith only [mul_le_mul_of_nonneg_left b ha.le]
    · intro x hx y hy he
      by_contra ne
      rcases det x hx y hy ne with t|t
      · exact (sep x hx y hy t).ne he
      · exact (sep y hy x hx t).ne he.symm
  rw [card_range] at c
  have cc : (S.card : ℝ) ≤ ⌊A*B⌋₊ + (1:ℝ) := by exact_mod_cast c
  linarith [Nat.floor_le (mul_pos ha hb).le]

theorem Conjectures.Collatz.RidgeWedge : (by
  classical
  exact (∀ α R t : ℝ, 0 < R → 0 < t → ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, 0 < z.2 ∧ (z.2 : ℝ) ≤ R ∧ 0 < (z.1 : ℝ) - α * (z.2 : ℝ) ∧ (z.1 : ℝ) - α * (z.2 : ℝ) ≤ t) → (∀ u ∈ S, ∀ v ∈ S, u ≠ v → u.1 * v.2 ≠ v.1 * u.2) → (S.card : ℝ) ≤ 2 + 2 * R * t)) := by
  intro α R t hr ht S h det
  let k := fun u : ℕ × ℕ => (u.2 : ℝ)
  let b := fun u : ℕ × ℕ => (u.1 : ℝ) - α * k u
  let P := fun u => R*b u ≤ t*k u
  have d (u) (hu : u ∈ S) (v) (hv : v ∈ S) (ne : u ≠ v) :
      b u*k v+1 ≤ b v*k u ∨ b v*k u+1 ≤ b u*k v := by
    dsimp [b,k]
    rcases lt_or_gt_of_ne (det u hu v hv ne) with f|f
    · left
      have l : (u.1:ℝ)*v.2+1 ≤ (v.1:ℝ)*u.2 := by exact_mod_cast f
      linarith
    · right
      have l : (v.1:ℝ)*u.2+1 ≤ (u.1:ℝ)*v.2 := by exact_mod_cast f
      linarith
  have a := sectorBound (S.filter P) k b R t hr ht (by
    intro u hu
    obtain ⟨hu,p⟩ := mem_filter.mp hu
    obtain ⟨x,y,z,_⟩ := h u hu
    exact ⟨by unfold k; positivity,y,z.le,p⟩)
    (fun u hu v hv => d u (mem_filter.mp hu).1 v (mem_filter.mp hv).1)
  have c := sectorBound (S.filter (fun u => ¬ P u)) b k t R ht hr (by
    intro u hu
    obtain ⟨hu,p⟩ := mem_filter.mp hu
    obtain ⟨_,_,z,w⟩ := h u hu
    exact ⟨z,w,by unfold k; positivity,(lt_of_not_ge p).le⟩) (by
      intro u hu v hv ne
      rw [mul_comm (k u),mul_comm (k v)]
      exact (d u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 ne).symm)
  rw [← card_filter_add_card_filter_not (s := S) P, Nat.cast_add]
  linarith
