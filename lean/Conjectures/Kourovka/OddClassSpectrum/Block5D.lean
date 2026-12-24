import Conjectures.Kourovka.OddClassSpectrum.Block5DBase

namespace OddSpectrum.Block5D

open scoped Matrix
open Finset

-- Section 6: Mid block (n = 2)

def Q (lam : Vec3 →ₗ[K] Vec5) : ℕ := ∑ y : Vec3, if isRay3 y ∧ lam y ⬝ᵥ g5 y = 0 then 1 else 0
def U (lam : Vec3 →ₗ[K] Vec5) (v : Vec5) : ℕ := ∑ y : Vec3, eta lam v y
def D (d : Vec5) : ℕ := ∑ y : Vec3, eta 0 d y

theorem U_eq (lam : Vec3 →ₗ[K] Vec5) (v : Vec5) :
    U lam v = (∑ y : Vec3, if y ≠ 0 ∧ (lam y + v) ⬝ᵥ g5 y = 0 then 1 else 0) + (if v = 0 then 81 else 0) := by
  unfold U; rw [← add_sum_erase _ _ (mem_univ (0 : Vec3))]
  have h0 : eta lam v 0 = if v = 0 then 81 else 0 := by simp [eta]
  have hrest : (∑ y ∈ univ.erase (0 : Vec3), eta lam v y) =
      ∑ y : Vec3, if y ≠ 0 ∧ (lam y + v) ⬝ᵥ g5 y = 0 then 1 else 0 := by
    rw [← add_sum_erase _ _ (mem_univ (0 : Vec3))]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
    exact sum_congr rfl fun y hy => by have hy0 := (mem_erase.mp hy).1; simp [eta, hy0]
  rw [h0, hrest, add_comm]

theorem D_eq (d : Vec5) : D d = (∑ y : Vec3, if y ≠ 0 ∧ d ⬝ᵥ g5 y = 0 then 1 else 0) + (if d = 0 then 81 else 0) := by
  simpa [D, U] using U_eq 0 d

theorem D_eq_two_zCount (d : Vec5) : D d = 2 * zCount d + (if d = 0 then 81 else 0) := by
  rw [D_eq, sum_ne_zero_dot_g5]

theorem sum_card_border1Ker_lam (lam : Vec3 →ₗ[K] Vec5) :
    (∑ y : Vec3, Nat.card (border1Ker y (lam y))) = 755 + 16 * Q lam := by
  have h := sum_card_border1Ker_shift lam 0
  simp only [add_zero] at h; rw [h]
  have heta : (∑ y : Vec3, eta lam 0 y) = 81 + 2 * Q lam := by
    have hu := U_eq lam 0; simp only [U, add_zero, ↓reduceIte] at hu; rw [hu, add_comm]
    refine congrArg (81 + ·) ?_
    have h1 : (∑ y : Vec3, if y ≠ 0 ∧ lam y ⬝ᵥ g5 y = 0 then (1 : ℕ) else 0) =
        ∑ y : Vec3, if y ≠ 0 then (if lam y ⬝ᵥ g5 y = 0 then 1 else 0) else 0 :=
      sum_congr rfl fun y _ => by
        by_cases hy : y ≠ 0
        · by_cases h0 : lam y ⬝ᵥ g5 y = 0
          · rw [ite_eq_left ⟨hy, h0⟩, ite_eq_left hy, ite_eq_left h0]
          · rw [ite_eq_right (fun hh => h0 hh.2), ite_eq_left hy, ite_eq_right h0]
        · rw [ite_eq_right (fun hh => hy hh.1), ite_eq_right hy]
    have h2 : Q lam = ∑ y : Vec3, if isRay3 y then (if lam y ⬝ᵥ g5 y = 0 then 1 else 0) else 0 :=
      sum_congr rfl fun y _ => by
        by_cases hy : isRay3 y
        · by_cases h0 : lam y ⬝ᵥ g5 y = 0
          · rw [ite_eq_left ⟨hy, h0⟩, ite_eq_left hy, ite_eq_left h0]
          · rw [ite_eq_right (fun hh => h0 hh.2), ite_eq_left hy, ite_eq_right h0]
        · rw [ite_eq_right (fun hh => hy hh.1), ite_eq_right hy]
    rw [h1, h2]; exact sum_ne_zero_eq_two_mul_sum_ray3 _ fun y => by
      simp only [map_neg, neg_dotProduct, g5_neg, neg_eq_zero]
  rw [heta]; ring

def midC (a b c : Vec5) : Fin 2 → Vec5 := ![-a - b, c]
def midD (a b c : Vec5) : Fin 2 → Vec5 := ![0, c - (b - a)]
def B2 (lam : Vec3 →ₗ[K] Vec5) (a b c : Vec5) : Orthog.Pencil (SpaceV 2) (SpaceW 2) :=
  pencilN 2 lam (midC a b c) (midD a b c)

def h2 (l1 l2 : (K × Vec3) →ₗ[K] K) (z e : K) : SpaceV 2 →ₗ[K] SpaceW 2 where
  toFun v :=
    (![z * v.2.2.1 + e * v.1 1, l1 (1, 0) * v.1 0 + l2 (1, 0) * v.2.1 0],
     fun k => l1 (0, Pi.single k 1) * v.1 0 + l2 (0, Pi.single k 1) * v.2.1 0)
  map_add' _ _ := by apply Prod.ext <;> ext k <;> fin_cases k <;> simp <;> ring
  map_smul' _ _ := by apply Prod.ext <;> ext k <;> fin_cases k <;> simp <;> ring

theorem dualEquivW_h2 (l1 l2 : (K × Vec3) →ₗ[K] K) (z e : K) (x : Fin 2 → K) (y : Vec3) (v : SpaceV 2) :
    dualEquivW 2 (x, y) (h2 l1 l2 z e v) =
      v.1 0 * l1 (x 1, y) + v.2.1 0 * l2 (x 1, y) + v.2.2.1 * (z * x 0) + v.1 1 * (e * x 0) := by
  have hl (l : (K × Vec3) →ₗ[K] K) :
      l (x 1, y) = x 1 * l (1, 0) + ∑ k : Fin 3, y k * l (0, Pi.single k 1) := by
    have hxy : (x 1, y) = x 1 • ((1 : K), (0 : Vec3)) + ∑ k : Fin 3, y k • ((0 : K), Pi.single k (1 : K)) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · ext k; simp [Prod.snd_sum, Pi.single_apply]
    conv_lhs => rw [hxy]
    rw [map_add, map_smul, map_sum, smul_eq_mul]
    congr 1; exact sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
  rw [hl l1, hl l2]
  change (x ⬝ᵥ (h2 l1 l2 z e v).1) + (y ⬝ᵥ (h2 l1 l2 z e v).2) = _
  simp only [h2, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

def midT (lam : Vec3 →ₗ[K] Vec5) (a b c : Vec5) : ℕ :=
  81 * Q lam + 9 * U lam c + U lam a + U lam b + D (c - (b - a))

def midX (lam : Vec3 →ₗ[K] Vec5) (c : Vec5) (l1 l2 : (K × Vec3) →ₗ[K] K) : ℕ :=
  (∑ y : Vec3, if isRay3 y ∧ (l1 (0, y) ≠ 0 ∨ l2 (0, y) ≠ 0) then
    (if lam y ⬝ᵥ g5 y = 0 then 81 else 9) else 0) +
  (∑ y : Vec3, if l1 (1, y) ≠ 0 ∨ l2 (1, y) ≠ 0 then
    (if y = 0 then (if c = 0 then 729 else 81) else (if (lam y + c) ⬝ᵥ g5 y = 0 then 9 else 1)) else 0)

def midJ (lam : Vec3 →ₗ[K] Vec5) (a b c : Vec5) (l1 l2 : (K × Vec3) →ₗ[K] K) (z e : K) : ℕ :=
  midX lam c l1 l2 + (if z ≠ e then U lam a else 0) +
    (if z ≠ -e then U lam b else 0) + (if e ≠ 0 then D (c - (b - a)) else 0)

private theorem sum_spaceW2_even (F : SpaceW 2 → ℕ) (heven : ∀ ξ, F (-ξ) = F ξ) :
    (∑ ξ : SpaceW 2, F ξ) =
      (∑ y : Vec3, F (![0, 0], y)) + 2 * (∑ y : Vec3, F (![0, 1], y)) +
      2 * (∑ y : Vec3, F (![1, 1], y)) + 2 * (∑ y : Vec3, F (![1, 2], y)) +
      2 * (∑ y : Vec3, F (![1, 0], y)) := by
  have hneg (x : Fin 2 → K) : (∑ y : Vec3, F (-x, y)) = ∑ y : Vec3, F (x, y) :=
    Fintype.sum_equiv (Equiv.neg Vec3) _ _ fun y => by
      have h := heven (-x, y); simp only [Prod.neg_mk, neg_neg] at h; exact h.symm
  have h02 : (![0, 2] : Fin 2 → K) = -![0, 1] := by ext i; fin_cases i <;> decide
  have h22 : (![2, 2] : Fin 2 → K) = -![1, 1] := by ext i; fin_cases i <;> decide
  have h21 : (![2, 1] : Fin 2 → K) = -![1, 2] := by ext i; fin_cases i <;> decide
  have h20 : (![2, 0] : Fin 2 → K) = -![1, 0] := by ext i; fin_cases i <;> decide
  let ep : (Fin 2 → K) ≃ K × K :=
    { toFun := fun x => (x 0, x 1), invFun := fun p => ![p.1, p.2]
      left_inv := fun x => funext fun i => by fin_cases i <;> rfl, right_inv := fun _ => rfl }
  rw [Fintype.sum_prod_type]
  have hx (g : (Fin 2 → K) → ℕ) :
      (∑ x : Fin 2 → K, g x) = g ![0, 0] + (g ![0, 1] + g ![0, 2]) +
        (g ![1, 1] + g ![2, 2]) + (g ![1, 2] + g ![2, 1]) + (g ![1, 0] + g ![2, 0]) := by
    rw [Fintype.sum_equiv ep _ (fun p : K × K => g ![p.1, p.2])
      (fun x => by congr 1; ext i; fin_cases i <;> rfl), Fintype.sum_prod_type]
    change ∑ a : Fin 3, ∑ b : Fin 3, g ![a, b] = _
    simp only [Fin.sum_univ_three]; ac_rfl
  rw [hx, h02, h22, h21, h20, hneg, hneg, hneg, hneg]; ring

private theorem mid_row_01 (lam : Vec3 →ₗ[K] Vec5) (a b c : Vec5) (y : Vec3) :
    noDropRow lam (midC a b c) (midD a b c) ![0, 1] y 1 = lam y + c := by
  ext k; simp [noDropRow, midC, midD, Fin.sum_univ_two]

private theorem mid_row_11 (lam : Vec3 →ₗ[K] Vec5) (a b c : Vec5) (y : Vec3) :
    noDropRow lam (midC a b c) (midD a b c) ![1, 1] y 0 = lam y + a := by
  ext k; simp only [noDropRow, midC, midD, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    lt_irrefl, show (0 : Fin 2) < 1 by decide, ↓reduceIte, Pi.zero_apply]
  linear_combination -a k * (by decide : (3 : K) = 0)

private theorem mid_row_12 (lam : Vec3 →ₗ[K] Vec5) (a b c : Vec5) (y : Vec3) :
    noDropRow lam (midC a b c) (midD a b c) ![1, 2] y 0 = lam y + b := by
  ext k; simp only [noDropRow, midC, midD, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    lt_irrefl, show (0 : Fin 2) < 1 by decide, ↓reduceIte, Pi.zero_apply]
  linear_combination -a k * (by decide : (3 : K) = 0)

private theorem mid_drops_10 : drops (![1, 0] : Fin 2 → K) = {1} := by
  ext i; fin_cases i <;> simp [drops, isDrop, prevCoord]

private theorem mid_zeroCount_10 : zeroCount (![1, 0] : Fin 2 → K) = 1 := by
  unfold zeroCount
  rw [show univ.filter (fun i : Fin 2 => (![1, 0] : Fin 2 → K) i = 0) = {1} by ext i; fin_cases i <;> simp, card_singleton]

private theorem mid_lo1 : ∀ i : Fin 2, i < 1 → (![0, 1] : Fin 2 → K) i = 0 := fun i hi => by
  fin_cases i; rfl; exact absurd hi (by decide)
private theorem mid_hi1 : ∀ i : Fin 2, 1 ≤ i → (![0, 1] : Fin 2 → K) i ≠ 0 := fun i hi => by
  fin_cases i; exact absurd hi (by decide); decide
private theorem mid_lo0 (eps : K) : ∀ i : Fin 2, i < 0 → (![1, eps] : Fin 2 → K) i = 0 := fun _ hi => by omega
private theorem mid_hi0 {eps : K} (he : eps ≠ 0) : ∀ i : Fin 2, 0 ≤ i → (![1, eps] : Fin 2 → K) i ≠ 0 := fun i _ => by
  fin_cases i; exact one_ne_zero; exact he

theorem mass_B2_zero (lam : Vec3 →ₗ[K] Vec5) (a b c : Vec5)
    (l1 l2 : (K × Vec3) →ₗ[K] K) (z e : K) :
    Orthog.mass (B2 lam a b c) (h2 l1 l2 z e) 0 = 63723 + 16 * midT lam a b c := by
  rw [Orthog.mass_zero (dualEquivW 2), sum_spaceW2_even _ fun ξ => by rw [dualEquivW_neg, radical_neg]]
  have h00 : (∑ y : Vec3, Nat.card (Orthog.radical (B2 lam a b c) (dualEquivW 2 (![0, 0], y)))) = 81 * (755 + 16 * Q lam) := by
    have hx0 : (![0, 0] : Fin 2 → K) = 0 := by ext i; fin_cases i <;> rfl
    simp_rw [hx0, B2, card_radical_zero, ← mul_sum, sum_card_border1Ker_lam]; rfl
  have h01 : (∑ y : Vec3, Nat.card (Orthog.radical (B2 lam a b c) (dualEquivW 2 (![0, 1], y)))) = 9 * (107 + 8 * U lam c) := by
    simp_rw [B2, card_radical_noDrop _ _ _ mid_lo1 mid_hi1, mid_row_01, ← mul_sum, sum_card_border1Ker_shift]; rfl
  have h11 : (∑ y : Vec3, Nat.card (Orthog.radical (B2 lam a b c) (dualEquivW 2 (![1, 1], y)))) = 107 + 8 * U lam a := by
    simp_rw [B2, card_radical_noDrop _ _ _ (mid_lo0 1) (mid_hi0 one_ne_zero), mid_row_11, Fin.val_zero, pow_zero, one_mul, sum_card_border1Ker_shift]; rfl
  have h12 : (∑ y : Vec3, Nat.card (Orthog.radical (B2 lam a b c) (dualEquivW 2 (![1, 2], y)))) = 107 + 8 * U lam b := by
    simp_rw [B2, card_radical_noDrop _ _ _ (mid_lo0 2) (mid_hi0 (by decide)), mid_row_12, Fin.val_zero, pow_zero, one_mul, sum_card_border1Ker_shift]; rfl
  have h10 : (∑ y : Vec3, Nat.card (Orthog.radical (B2 lam a b c) (dualEquivW 2 (![1, 0], y)))) = 107 + 8 * D (c - (b - a)) := by
    simp_rw [B2, card_radical_singleDrop _ _ _ mid_drops_10, mid_zeroCount_10, Nat.sub_self, pow_zero, one_mul]
    have hs := sum_card_border1Ker_shift 0 (c - (b - a)); simp only [LinearMap.zero_apply, zero_add] at hs; exact hs
  rw [h00, h01, h11, h12, h10]; unfold midT; ring

private theorem actionMiss_free_AB0 {lam : Vec3 →ₗ[K] Vec5} {a b c : Vec5}
    {l1 l2 : (K × Vec3) →ₗ[K] K} {z e : K} {x : Fin 2 → K} {y : Vec3}
    (hx0 : x 0 = 0)
    (hvA : ∃ v ∈ Orthog.radical (B2 lam a b c) (dualEquivW 2 (x, y)), v.1 0 = 1 ∧ v.2.1 0 = 0)
    (hvB : ∃ v ∈ Orthog.radical (B2 lam a b c) (dualEquivW 2 (x, y)), v.1 0 = 0 ∧ v.2.1 0 = 1) :
    actionMiss (B2 lam a b c) (h2 l1 l2 z e) (dualEquivW 2 (x, y)) =
      if l1 (x 1, y) ≠ 0 ∨ l2 (x 1, y) ≠ 0 then
        Nat.card (Orthog.radical (B2 lam a b c) (dualEquivW 2 (x, y))) else 0 := by
  unfold actionMiss
  have hact (v : SpaceV 2) : dualEquivW 2 (x, y) (h2 l1 l2 z e v) = v.1 0 * l1 (x 1, y) + v.2.1 0 * l2 (x 1, y) := by
    rw [dualEquivW_h2, hx0]; simp
  by_cases hl : l1 (x 1, y) ≠ 0 ∨ l2 (x 1, y) ≠ 0
  · rw [ite_eq_left hl, ite_eq_right fun hall => by
      rcases hvA with ⟨vA, hA, hA1, hA2⟩; rcases hvB with ⟨vB, hB, hB1, hB2⟩
      have eA := hall vA hA; have eB := hall vB hB
      rw [hact, hA1, hA2] at eA; rw [hact, hB1, hB2] at eB
      simp only [one_mul, zero_mul, add_zero, zero_add] at eA eB
      rcases hl with h | h; exact h eA; exact h eB]
  · have h1 : l1 (x 1, y) = 0 := by by_contra h; exact hl (Or.inl h)
    have h2' : l2 (x 1, y) = 0 := by by_contra h; exact hl (Or.inr h)
    rw [ite_eq_right hl, ite_eq_left fun v _ => by rw [hact, h1, h2']; simp]

private theorem mid_actionMiss_1eps (lam : Vec3 →ₗ[K] Vec5) (a b c : Vec5)
    (l1 l2 : (K × Vec3) →ₗ[K] K) (z e eps : K) (heps : eps ≠ 0) (v : Vec5)
    (hrow : ∀ y, noDropRow lam (midC a b c) (midD a b c) ![1, eps] y 0 = lam y + v) :
    (∑ y : Vec3, actionMiss (B2 lam a b c) (h2 l1 l2 z e) (dualEquivW 2 (![1, eps], y))) =
      9 * (if z ≠ eps * e then U lam v else 0) := by
  have hpt (y : Vec3) : actionMiss (B2 lam a b c) (h2 l1 l2 z e) (dualEquivW 2 (![1, eps], y)) =
      if z ≠ eps * e then 9 * eta lam v y else 0 := by
    have hact : ∀ w ∈ Orthog.radical (B2 lam a b c) (dualEquivW 2 (![1, eps], y)),
        dualEquivW 2 (![1, eps], y) (h2 l1 l2 z e w) = (z - eps * e) * w.2.2.1 := fun w hw => by
      have hp := (mem_radical_pencilN_iff lam (midC a b c) (midD a b c) ![1, eps] y w).mp hw
      have hA0 : w.1 0 = 0 := by simpa [prevCoord] using hp.2.1 0
      have hB0 : w.2.1 0 = 0 := by simpa [prevCoord] using hp.1 0
      have hA1 : eps * w.1 1 + w.2.2.1 = 0 := by simpa [prevCoord] using hp.2.1 1
      have hsol : w.1 1 = -(eps * w.2.2.1) := (solve_zmod3_mul heps).mp (by linear_combination hA1)
      rw [dualEquivW_h2, hA0, hB0, hsol]; simp only [zero_mul, zero_add, Matrix.cons_val_zero, mul_one]; ring
    rw [actionMiss_eq_of_coord _ _ _ (z - eps * e) (fun w => w.2.2.1) hact _
      (by rw [B2, radical_noDrop_exists_Z_ne_zero_iff lam _ _ (mid_lo0 eps) (mid_hi0 heps), hrow])]
    rw [B2, card_radical_noDrop _ _ _ (mid_lo0 eps) (mid_hi0 heps), hrow, Fin.val_zero, pow_zero, one_mul, ← card_border1Ker_shift_snd]
    by_cases hze : z ≠ eps * e
    · have hsub : z - eps * e ≠ 0 := sub_ne_zero.mpr hze
      rw [ite_eq_left hze]
      by_cases hp : (y ≠ 0 ∧ (lam y + v) ⬝ᵥ g5 y = 0) ∨ (y = 0 ∧ lam y + v = 0)
      · rw [ite_eq_left ⟨hsub, hp⟩, ite_eq_left hp]
      · rw [ite_eq_right (fun hh => hp hh.2), ite_eq_right hp]
    · have hsub : ¬(z - eps * e ≠ 0) := fun h => hze (sub_ne_zero.mp h)
      rw [ite_eq_right hze, ite_eq_right (fun hh => hsub hh.1)]
  simp_rw [hpt]; by_cases hze : z ≠ eps * e
  · rw [ite_eq_left hze]; unfold U; rw [mul_sum]; exact sum_congr rfl fun _ _ => ite_eq_left hze
  · rw [ite_eq_right hze, mul_zero]; exact sum_eq_zero fun _ _ => ite_eq_right hze

theorem mass_B2_one (lam : Vec3 →ₗ[K] Vec5) (a b c : Vec5)
    (l1 l2 : (K × Vec3) →ₗ[K] K) (z e : K) :
    Orthog.mass (B2 lam a b c) (h2 l1 l2 z e) 1 + 18 * midJ lam a b c l1 l2 z e =
      63723 + 16 * midT lam a b c := by
  have hsum : (∑ ξ : SpaceW 2, actionMiss (B2 lam a b c) (h2 l1 l2 z e) (dualEquivW 2 ξ)) =
      18 * midJ lam a b c l1 l2 z e := by
    rw [sum_spaceW2_even _ fun ξ => by rw [dualEquivW_neg, actionMiss_neg]]
    have h00 : (∑ y : Vec3, actionMiss (B2 lam a b c) (h2 l1 l2 z e) (dualEquivW 2 (![0, 0], y))) =
        18 * ∑ y : Vec3, if isRay3 y ∧ (l1 (0, y) ≠ 0 ∨ l2 (0, y) ≠ 0) then
          (if lam y ⬝ᵥ g5 y = 0 then 81 else 9) else 0 := by
      have hx0 : (![0, 0] : Fin 2 → K) = 0 := by ext i; fin_cases i <;> rfl
      have hpt (y : Vec3) : actionMiss (B2 lam a b c) (h2 l1 l2 z e) (dualEquivW 2 (![0, 0], y)) =
          if y ≠ 0 then (if l1 (0, y) ≠ 0 ∨ l2 (0, y) ≠ 0 then
            9 * (if lam y ⬝ᵥ g5 y = 0 then 81 else 9) else 0) else 0 := by
        let eqv := radicalZeroEquiv lam (midC a b c) (midD a b c) y
        rw [actionMiss_free_AB0 rfl
          ⟨(eqv.symm (Pi.single 0 1, 0, 0)).val, by rw [hx0]; exact (eqv.symm _).property, by simp [eqv, radicalZeroEquiv]⟩
          ⟨(eqv.symm (0, Pi.single 0 1, 0)).val, by rw [hx0]; exact (eqv.symm _).property, by simp [eqv, radicalZeroEquiv]⟩]
        change (if l1 (0, y) ≠ 0 ∨ l2 (0, y) ≠ 0 then _ else 0) = _
        by_cases hy : y = 0
        · subst hy
          have h01 : l1 (0, 0) = 0 := map_zero l1
          have h02 : l2 (0, 0) = 0 := map_zero l2
          rw [ite_eq_right (by rintro (h | h); exact h h01; exact h h02), ite_eq_right (not_not.mpr rfl)]
        · rw [ite_eq_left hy]; by_cases hl : l1 (0, y) ≠ 0 ∨ l2 (0, y) ≠ 0
          · rw [ite_eq_left hl, ite_eq_left hl, hx0, B2, card_radical_zero, card_border1Ker, ite_eq_right hy]
            split_ifs <;> decide
          · rw [ite_eq_right hl, ite_eq_right hl]
      simp_rw [hpt]
      rw [sum_ne_zero_eq_two_mul_sum_ray3 _ fun y => by
        have h1 : (l1 (0, -y) ≠ 0 ∨ l2 (0, -y) ≠ 0) ↔ (l1 (0, y) ≠ 0 ∨ l2 (0, y) ≠ 0) := by
          have hn : ((0 : K), -y) = -((0 : K), y) := by simp
          rw [hn, map_neg, map_neg, neg_ne_zero, neg_ne_zero]
        have h2 : (lam (-y) ⬝ᵥ g5 (-y) = 0) ↔ (lam y ⬝ᵥ g5 y = 0) := by
          rw [map_neg, neg_dotProduct, g5_neg, neg_eq_zero]
        simp only [h1, h2]]
      rw [show (18 : ℕ) = 2 * 9 by decide, mul_assoc]
      refine congrArg (2 * ·) ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      by_cases hr : isRay3 y
      · by_cases hl : l1 (0, y) ≠ 0 ∨ l2 (0, y) ≠ 0
        · rw [ite_eq_left hr, ite_eq_left hl]
          have hrl : isRay3 y ∧ (l1 (0, y) ≠ 0 ∨ l2 (0, y) ≠ 0) := ⟨hr, hl⟩
          rw [ite_eq_left (t := if lam y ⬝ᵥ g5 y = 0 then 81 else 9) hrl]
        · rw [ite_eq_left hr, ite_eq_right hl, ite_eq_right (fun hh => hl hh.2), mul_zero]
      · rw [ite_eq_right hr, ite_eq_right (fun hh => hr hh.1), mul_zero]
    have h01 : (∑ y : Vec3, actionMiss (B2 lam a b c) (h2 l1 l2 z e) (dualEquivW 2 (![0, 1], y))) =
        9 * ∑ y : Vec3, if l1 (1, y) ≠ 0 ∨ l2 (1, y) ≠ 0 then
          (if y = 0 then (if c = 0 then 729 else 81) else (if (lam y + c) ⬝ᵥ g5 y = 0 then 9 else 1)) else 0 := by
      rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
      let eqv := radicalNoDropEquiv lam (midC a b c) (midD a b c) mid_lo1 mid_hi1 y
      let u0 : {i : Fin 2 // i < 1} → K := fun _ => 1
      rw [actionMiss_free_AB0 rfl
        ⟨(eqv.symm (u0, 0, 0)).val, (eqv.symm _).property,
          congrFun (congrArg Prod.fst (eqv.apply_symm_apply (u0, 0, 0))) ⟨0, by decide⟩,
          congrFun (congrArg (fun t => t.2.1) (eqv.apply_symm_apply (u0, 0, 0))) ⟨0, by decide⟩⟩
        ⟨(eqv.symm (0, u0, 0)).val, (eqv.symm _).property,
          congrFun (congrArg Prod.fst (eqv.apply_symm_apply (0, u0, 0))) ⟨0, by decide⟩,
          congrFun (congrArg (fun t => t.2.1) (eqv.apply_symm_apply (0, u0, 0))) ⟨0, by decide⟩⟩]
      change (if l1 (1, y) ≠ 0 ∨ l2 (1, y) ≠ 0 then _ else 0) = _
      by_cases hl : l1 (1, y) ≠ 0 ∨ l2 (1, y) ≠ 0
      · rw [ite_eq_left hl, ite_eq_left hl, B2, card_radical_noDrop _ _ _ mid_lo1 mid_hi1, mid_row_01, card_border1Ker]
        by_cases hy : y = 0
        · subst hy; simp [map_zero]
        · rw [ite_eq_right hy, ite_eq_right hy]; rfl
      · rw [ite_eq_right hl, ite_eq_right hl, mul_zero]
    have h11 := mid_actionMiss_1eps lam a b c l1 l2 z e 1 one_ne_zero a (mid_row_11 lam a b c)
    simp only [one_mul] at h11
    have h12 := mid_actionMiss_1eps lam a b c l1 l2 z e 2 (by decide) b (mid_row_12 lam a b c)
    have h2e : (2 : K) * e = -e := by linear_combination e * (by decide : (3 : K) = 0)
    rw [h2e] at h12
    have h10 : (∑ y : Vec3, actionMiss (B2 lam a b c) (h2 l1 l2 z e) (dualEquivW 2 (![1, 0], y))) =
        9 * (if e ≠ 0 then D (c - (b - a)) else 0) := by
      have hpt (y : Vec3) : actionMiss (B2 lam a b c) (h2 l1 l2 z e) (dualEquivW 2 (![1, 0], y)) =
          if e ≠ 0 then 9 * eta 0 (c - (b - a)) y else 0 := by
        have hact : ∀ v ∈ Orthog.radical (B2 lam a b c) (dualEquivW 2 (![1, 0], y)),
            dualEquivW 2 (![1, 0], y) (h2 l1 l2 z e v) = e * v.1 1 := fun v hv => by
          have hp := (mem_radical_pencilN_iff lam (midC a b c) (midD a b c) ![1, 0] y v).mp hv
          have hA0 : v.1 0 = 0 := by simpa [prevCoord] using hp.2.1 0
          have hB0 : v.2.1 0 = 0 := by simpa [prevCoord] using hp.1 0
          have hZ : v.2.2.1 = 0 := radical_drop_Z_eq_zero lam _ _ (by simp [isDrop, prevCoord] : isDrop ![1, 0] 1) y hv
          rw [dualEquivW_h2, hA0, hB0, hZ]; simp [mul_comm]
        rw [actionMiss_eq_of_coord _ _ _ e (fun v => v.1 1) hact _
          (by rw [B2, radical_singleDrop_exists_A_ne_zero_iff lam _ _ mid_drops_10])]
        rw [B2, card_radical_singleDrop _ _ _ mid_drops_10, mid_zeroCount_10, Nat.sub_self, pow_zero, one_mul]
        have hsnd := card_border1Ker_shift_snd 0 (c - (b - a)) y
        simp only [LinearMap.zero_apply, zero_add] at hsnd; rw [← hsnd]
        by_cases he : e ≠ 0
        · rw [ite_eq_left he]
          by_cases hp : (y ≠ 0 ∧ (c - (b - a)) ⬝ᵥ g5 y = 0) ∨ (y = 0 ∧ c - (b - a) = 0)
          · rw [ite_eq_left ⟨he, hp⟩, ite_eq_left hp]; rfl
          · rw [ite_eq_right (fun hh => hp hh.2), ite_eq_right hp]
        · rw [ite_eq_right he, ite_eq_right (fun hh => he hh.1)]
      simp_rw [hpt]; by_cases he : e ≠ 0
      · rw [ite_eq_left he]; unfold D; rw [mul_sum]; exact sum_congr rfl fun _ _ => ite_eq_left he
      · rw [ite_eq_right he, mul_zero]; exact sum_eq_zero fun _ _ => ite_eq_right he
    rw [h00, h01, h11, h12, h10]; unfold midJ midX; ring
  rw [← hsum, mass_one_add_sum_actionMiss (dualEquivW 2), mass_B2_zero]

theorem hasCount_mid_block (lam : Vec3 →ₗ[K] Vec5) (a b c : Vec5)
    (l1 l2 : (K × Vec3) →ₗ[K] K) (z e : K)
    (m f : ℕ) (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m)
    (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    {t : ℕ} (ht : t + 48 * f * midJ lam a b c l1 l2 z e = m * (63723 + 16 * midT lam a b c)) :
    HasCount t :=
  hasCount_prime_aux_central (B2 lam a b c) (h2 l1 l2 z e)
    (pencilN_alt 2 lam _ _) (Or.inl (pencilN_ne_zero (by decide) lam _ _))
    m f hm hf hlt hq (mass_B2_zero lam a b c l1 l2 z e) (mass_B2_one lam a b c l1 l2 z e) ht

-- Section 7: Unified central formula (n = 3, 4, 5), mod-3 invariance, and (X, K0, a, b) decomposition

abbrev kappa := Q

def centralAction {n : ℕ} (sigma : Fin n → K) (e : Vec3) : SpaceV n →ₗ[K] SpaceW n where
  toFun v := (v.2.2.1 • sigma, v.2.2.1 • e)
  map_add' _ _ := by apply Prod.ext <;> simp [add_smul]
  map_smul' _ _ := by apply Prod.ext <;> simp [mul_smul]

theorem dualEquivW_centralAction {n : ℕ} (sigma : Fin n → K) (e : Vec3)
    (x : Fin n → K) (y : Vec3) (v : SpaceV n) :
    dualEquivW n (x, y) (centralAction sigma e v) = ((x ⬝ᵥ sigma) + (y ⬝ᵥ e)) * v.2.2.1 := by
  change (x ⬝ᵥ (v.2.2.1 • sigma)) + (y ⬝ᵥ (v.2.2.1 • e)) = _
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

def u0 (lam : Vec3 →ₗ[K] Vec5) (e : Vec3) : ℕ :=
  ∑ y : Vec3, if isRay3 y ∧ lam y ⬝ᵥ g5 y = 0 ∧ y ⬝ᵥ e ≠ 0 then 1 else 0

def signK (b : Bool) : K := if b then 1 else 2

def tailVec {n : ℕ} (j : Fin n) (eps : {i : Fin n // j < i} → Bool) : Fin n → K :=
  fun i => if h : j < i then signK (eps ⟨i, h⟩) else if i = j then 1 else 0

def tailSum {n : ℕ} (H : Fin n → Vec5) (j : Fin n) (eps : {i : Fin n // j < i} → Bool) : Vec5 :=
  ∑ i : Fin n, if h : j < i then signK (eps ⟨i, h⟩) • H i else 0

def tailPhase {n : ℕ} (sigma : Fin n → K) (j : Fin n) (eps : {i : Fin n // j < i} → Bool) : K :=
  sigma j + ∑ i : Fin n, if h : j < i then signK (eps ⟨i, h⟩) * sigma i else 0

def pDigit {n : ℕ} (lam : Vec3 →ₗ[K] Vec5) (H : Fin n → Vec5) (cj : Vec5) (j : Fin n) : ℕ :=
  ∑ eps : {i : Fin n // j < i} → Bool, ∑ y : Vec3, eta lam (cj + tailSum H j eps) y

def bDigit {n : ℕ} (lam : Vec3 →ₗ[K] Vec5) (H : Fin n → Vec5) (cj : Vec5)
    (sigma : Fin n → K) (e : Vec3) (j : Fin n) : ℕ :=
  ∑ eps : {i : Fin n // j < i} → Bool, ∑ y : Vec3,
    if tailPhase sigma j eps + y ⬝ᵥ e ≠ 0 then eta lam (cj + tailSum H j eps) y else 0

theorem tailSum_congr {n : ℕ} {H1 H2 : Fin n → Vec5} {j : Fin n}
    (hH : ∀ i : Fin n, j < i → H1 i = H2 i) (eps : {i : Fin n // j < i} → Bool) :
    tailSum H1 j eps = tailSum H2 j eps :=
  sum_congr rfl fun i _ => by by_cases h : j < i <;> simp [h, hH]

theorem pDigit_congr_H {n : ℕ} (lam : Vec3 →ₗ[K] Vec5) {H1 H2 : Fin n → Vec5} (cj : Vec5) {j : Fin n}
    (hH : ∀ i : Fin n, j < i → H1 i = H2 i) : pDigit lam H1 cj j = pDigit lam H2 cj j :=
  sum_congr rfl fun eps _ => by rw [tailSum_congr hH eps]

theorem bDigit_congr_H {n : ℕ} (lam : Vec3 →ₗ[K] Vec5) {H1 H2 : Fin n → Vec5} (cj : Vec5)
    (sigma : Fin n → K) (e : Vec3) {j : Fin n}
    (hH : ∀ i : Fin n, j < i → H1 i = H2 i) : bDigit lam H1 cj sigma e j = bDigit lam H2 cj sigma e j :=
  sum_congr rfl fun eps _ => by rw [tailSum_congr hH eps]

private theorem sum_g5_mul (i j : Fin 5) : (∑ y : Vec3, g5 y i * g5 y j) = 0 := by
  rw [← sumVec3_eq]; revert i j; decide

private theorem sum_coord_g5_mul (k : Fin 3) (i j : Fin 5) : (∑ y : Vec3, y k * (g5 y i * g5 y j)) = 0 := by
  rw [← sumVec3_eq]; revert k i j; decide

theorem sum_eta_mod3 (lam : Vec3 →ₗ[K] Vec5) (v : Vec5) :
    (∑ y : Vec3, eta lam v y) % 3 = (2 * kappa lam) % 3 := by
  have hind (t : K) : ((if t = 0 then (1 : ℕ) else 0 : ℕ) : K) = 1 - t ^ 2 := by fin_cases t <;> decide
  have hdiff (y : Vec3) : ((eta lam v y : ℕ) : K) - ((eta lam 0 y : ℕ) : K) =
      (lam y ⬝ᵥ g5 y) ^ 2 - ((lam y + v) ⬝ᵥ g5 y) ^ 2 := by
    unfold eta
    by_cases hy : y = 0
    · subst hy; simp only [↓reduceIte, g5_zero, dotProduct_zero, zero_pow (by decide : 2 ≠ 0), sub_self]
      have h81 : ((81 : ℕ) : K) = 0 := by decide
      by_cases hv : v = 0
      · rw [ite_eq_left hv, sub_self]
      · rw [ite_eq_right hv, Nat.cast_zero, h81, sub_self]
    · rw [ite_eq_right hy, ite_eq_right hy, add_zero, hind, hind]; ring
  have hsum_v2 : (∑ y : Vec3, (v ⬝ᵥ g5 y) ^ 2) = 0 := by
    have h1 : (∑ y : Vec3, (v ⬝ᵥ g5 y) ^ 2) = ∑ i : Fin 5, ∑ j : Fin 5, (v i * v j) * ∑ y : Vec3, g5 y i * g5 y j := by
      simp_rw [sq, dotProduct, sum_mul, mul_sum]
      rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun y _ => by ring
    rw [h1]; exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [sum_g5_mul, mul_zero]
  have hsum_lv : (∑ y : Vec3, (lam y ⬝ᵥ g5 y) * (v ⬝ᵥ g5 y)) = 0 := by
    have h1 : (∑ y : Vec3, (lam y ⬝ᵥ g5 y) * (v ⬝ᵥ g5 y)) =
        ∑ k : Fin 3, ∑ i : Fin 5, ∑ j : Fin 5, (lam (Pi.single k 1) i * v j) * ∑ y : Vec3, y k * (g5 y i * g5 y j) := by
      have hpt (y : Vec3) : (lam y ⬝ᵥ g5 y) * (v ⬝ᵥ g5 y) =
          ∑ k : Fin 3, ∑ i : Fin 5, ∑ j : Fin 5, (lam (Pi.single k 1) i * v j) * (y k * (g5 y i * g5 y j)) := by
        rw [lam_apply_eq_sum lam y, sum_dotProduct, sum_mul]
        refine sum_congr rfl fun k _ => ?_
        rw [smul_dotProduct, smul_eq_mul, dotProduct, dotProduct, mul_assoc]
        simp_rw [sum_mul, mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      simp_rw [hpt]
      rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun j _ => by rw [mul_sum]
    rw [h1]; exact sum_eq_zero fun k _ => sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [sum_coord_g5_mul, mul_zero]
  have hcast : ((∑ y : Vec3, eta lam v y : ℕ) : K) = ((∑ y : Vec3, eta lam 0 y : ℕ) : K) := by
    apply sub_eq_zero.mp
    rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    simp_rw [hdiff, add_dotProduct]
    have hexp : (∑ y : Vec3, ((lam y ⬝ᵥ g5 y) ^ 2 - (lam y ⬝ᵥ g5 y + v ⬝ᵥ g5 y) ^ 2)) =
        -(2 : K) * (∑ y : Vec3, (lam y ⬝ᵥ g5 y) * (v ⬝ᵥ g5 y)) - ∑ y : Vec3, (v ⬝ᵥ g5 y) ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [hexp, hsum_lv, hsum_v2]; ring
  have h0 : (∑ y : Vec3, eta lam 0 y) = 81 + 2 * kappa lam := by
    have hs := sum_card_border1Ker_shift lam 0
    have hl := sum_card_border1Ker_lam lam
    simp only [add_zero] at hs; unfold kappa; omega
  have hcast2 : ((∑ y : Vec3, eta lam v y : ℕ) : K) = ((2 * kappa lam : ℕ) : K) := by
    rw [hcast, h0, Nat.cast_add, show ((81 : ℕ) : K) = 0 by decide, zero_add]
  exact (ZMod.natCast_eq_natCast_iff' _ _ 3).mp hcast2

private theorem card_gt_fin {n : ℕ} (j : Fin n) : Fintype.card {i : Fin n // j < i} = n - 1 - j.val := by
  let e : {i : Fin n // j < i} ≃ Fin (n - 1 - j.val) :=
    { toFun := fun i => ⟨i.val.val - j.val - 1, by have := i.property; have := i.val.isLt; omega⟩
      invFun := fun k => ⟨⟨j.val + 1 + k.val, by have := k.isLt; omega⟩, by change j.val < j.val + 1 + k.val; omega⟩
      left_inv := fun ⟨⟨i, _⟩, hi⟩ => Subtype.ext (Fin.ext (by change j.val + 1 + (i - j.val - 1) = i; have : j.val < i := hi; omega))
      right_inv := fun ⟨k, _⟩ => Fin.ext (by change j.val + 1 + k - j.val - 1 = k; omega) }
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem pDigit_mod3 {n : ℕ} (lam : Vec3 →ₗ[K] Vec5) (H : Fin n → Vec5) (cj : Vec5) (j : Fin n) :
    pDigit lam H cj j % 3 = (2 ^ (n - 1 - j.val) * (2 * kappa lam)) % 3 := by
  refine (ZMod.natCast_eq_natCast_iff' _ _ 3).mp ?_
  unfold pDigit; rw [Nat.cast_sum]
  have hcongr : (∑ eps : {i : Fin n // j < i} → Bool, ((∑ y : Vec3, eta lam (cj + tailSum H j eps) y : ℕ) : K)) =
      ∑ _eps : {i : Fin n // j < i} → Bool, ((2 * kappa lam : ℕ) : K) :=
    sum_congr rfl fun eps _ => (ZMod.natCast_eq_natCast_iff' _ _ 3).mpr (sum_eta_mod3 lam _)
  rw [hcongr, sum_const, card_univ, Fintype.card_pi]
  simp only [Fintype.card_bool, prod_const, card_univ, card_gt_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]

-- No-drop orbit decomposition and unified central actionMiss sum (all n)

private theorem signK_ne_zero (b : Bool) : signK b ≠ 0 := by cases b <;> decide
private theorem signK_inj {b1 b2 : Bool} (h : signK b1 = signK b2) : b1 = b2 := by revert b1 b2 h; decide
private theorem signK_decide {a : K} (ha : a ≠ 0) : signK (decide (a = 1)) = a := by revert a ha; decide

private theorem tailVec_lo {n : ℕ} (j : Fin n) (eps : {i : Fin n // j < i} → Bool)
    {i : Fin n} (hi : i < j) : tailVec j eps i = 0 := by
  unfold tailVec; rw [dite_eq_right (not_lt_of_gt hi), ite_eq_right (ne_of_lt hi)]

private theorem tailVec_hi {n : ℕ} (j : Fin n) (eps : {i : Fin n // j < i} → Bool)
    {i : Fin n} (hi : j ≤ i) : tailVec j eps i ≠ 0 := by
  unfold tailVec
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [dite_eq_right (lt_irrefl _), ite_eq_left rfl]; decide
  · rw [dite_eq_left hlt]; exact signK_ne_zero _

private theorem tailVec_dot {n : ℕ} (sigma : Fin n → K) (j : Fin n) (eps : {i : Fin n // j < i} → Bool) :
    tailVec j eps ⬝ᵥ sigma = tailPhase sigma j eps := by
  unfold dotProduct tailPhase
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j)]
  have hj : tailVec j eps j * sigma j = sigma j := by simp [tailVec]
  rw [hj, dite_eq_right (lt_irrefl j), zero_add]; congr 1
  refine sum_congr rfl fun i hi => ?_
  have hne := (mem_erase.mp hi).1
  unfold tailVec
  by_cases hgt : j < i
  · rw [dite_eq_left hgt, dite_eq_left hgt]
  · rw [dite_eq_right hgt, ite_eq_right hne, zero_mul, dite_eq_right hgt]

private theorem noDropRow_tailVec {n : ℕ} (lam : Vec3 →ₗ[K] Vec5) (c d : Fin n → Vec5)
    (j : Fin n) (eps : {i : Fin n // j < i} → Bool) (y : Vec3) :
    noDropRow lam c d (tailVec j eps) y j = lam y + (c j + tailSum (fun i => c i - d i) j eps) := by
  unfold noDropRow tailSum
  have hj : tailVec j eps j = 1 := by simp [tailVec]
  rw [hj, one_smul, add_assoc]; congr 2
  refine sum_congr rfl fun i _ => ?_
  by_cases hgt : j < i
  · rw [ite_eq_left hgt, dite_eq_left hgt]; unfold tailVec; rw [dite_eq_left hgt]
  · rw [ite_eq_right hgt, dite_eq_right hgt]

private theorem noDrop_iff_tail {n : ℕ} (x : Fin n → K) :
    (x ≠ 0 ∧ drops x = ∅) ↔ ∃ j : Fin n, (∀ i < j, x i = 0) ∧ (∀ i, j ≤ i → x i ≠ 0) := by
  constructor
  · rintro ⟨hx0, hde⟩
    have hne : (univ.filter (fun i : Fin n => x i ≠ 0)).Nonempty := by
      by_contra hempty; apply hx0; ext i
      by_contra hxi; exact hempty ⟨i, mem_filter.mpr ⟨mem_univ i, hxi⟩⟩
    let j := (univ.filter (fun i : Fin n => x i ≠ 0)).min' hne
    have hj_ne : x j ≠ 0 := (mem_filter.mp (min'_mem _ hne)).2
    have hlo : ∀ i < j, x i = 0 := fun i hi => by
      by_contra hxi; exact not_lt_of_ge (min'_le _ i (mem_filter.mpr ⟨mem_univ i, hxi⟩)) hi
    have hhi : ∀ k : ℕ, (hk : k < n) → j.val ≤ k → x ⟨k, hk⟩ ≠ 0 := by
      intro k hk hjk
      induction k with
      | zero => have h0 : (⟨0, hk⟩ : Fin n) = j := Fin.ext (by change 0 = j.val; omega); rw [h0]; exact hj_ne
      | succ m ih =>
        rcases eq_or_lt_of_le hjk with heq | hlt
        · have hm : (⟨m + 1, hk⟩ : Fin n) = j := Fin.ext heq.symm; rw [hm]; exact hj_ne
        · have hprev : x ⟨m, by omega⟩ ≠ 0 := ih (by omega) (by omega)
          intro hz
          have hd : ⟨m + 1, hk⟩ ∈ drops x := mem_filter.mpr ⟨mem_univ _,
            ⟨by unfold prevCoord; rw [dite_eq_left (Nat.succ_pos m)]; exact hprev, hz⟩⟩
          rw [hde] at hd; exact notMem_empty _ hd
    exact ⟨j, hlo, fun i hi => hhi i.val i.isLt hi⟩
  · rintro ⟨j, hlo, hhi⟩
    refine ⟨fun hz => hhi j (le_refl j) (congrFun hz j), eq_empty_iff_forall_notMem.mpr fun i hi => ?_⟩
    have hd := (mem_filter.mp hi).2
    by_cases hle : i ≤ j
    · exact hd.1 (prevCoord_noDrop_le hlo hle)
    · exact hhi i (le_of_lt (not_le.mp hle)) hd.2

private theorem sum_noDrop_even {n : ℕ} (F : (Fin n → K) → ℕ) (heven : ∀ x, F (-x) = F x) :
    (∑ x : Fin n → K, if x ≠ 0 ∧ drops x = ∅ then F x else 0) =
      ∑ j : Fin n, 2 * ∑ eps : {i : Fin n // j < i} → Bool, F (tailVec j eps) := by
  let Dom := Σ j : Fin n, Bool × ({i : Fin n // j < i} → Bool)
  let Cod := {x : Fin n → K // x ≠ 0 ∧ drops x = ∅}
  let g : Dom → Cod := fun ⟨j, s, eps⟩ =>
    ⟨if s then tailVec j eps else -tailVec j eps, (noDrop_iff_tail _).mpr ⟨j,
      fun i hi => by cases s <;> simp [tailVec_lo j eps hi],
      fun i hi => by cases s <;> simp [tailVec_hi j eps hi]⟩⟩
  have hbij : Function.Bijective g := by
    refine ⟨fun ⟨j1, s1, e1⟩ ⟨j2, s2, e2⟩ h => ?_, fun ⟨x, hx⟩ => ?_⟩
    · have hv : (if s1 then tailVec j1 e1 else -tailVec j1 e1) = if s2 then tailVec j2 e2 else -tailVec j2 e2 :=
        congrArg Subtype.val h
      have hj : j1 = j2 := by
        rcases lt_trichotomy j1 j2 with hlt | rfl | hgt
        · exfalso; have h0 := congrFun hv j1
          cases s1 <;> cases s2 <;> simp only [↓reduceIte, Bool.false_eq_true, Pi.neg_apply,
            tailVec_lo j2 e2 hlt, neg_zero] at h0
          · exact tailVec_hi j1 e1 (le_refl j1) (neg_eq_zero.mp h0)
          · exact tailVec_hi j1 e1 (le_refl j1) (neg_eq_zero.mp h0)
          · exact tailVec_hi j1 e1 (le_refl j1) h0
          · exact tailVec_hi j1 e1 (le_refl j1) h0
        · rfl
        · exfalso; have h0 := congrFun hv j2
          cases s1 <;> cases s2 <;> simp only [↓reduceIte, Bool.false_eq_true, Pi.neg_apply,
            tailVec_lo j1 e1 hgt, neg_zero] at h0
          · exact tailVec_hi j2 e2 (le_refl j2) (neg_eq_zero.mp h0.symm)
          · exact tailVec_hi j2 e2 (le_refl j2) h0.symm
          · exact tailVec_hi j2 e2 (le_refl j2) (neg_eq_zero.mp h0.symm)
          · exact tailVec_hi j2 e2 (le_refl j2) h0.symm
      subst hj
      have hs : s1 = s2 := by
        have h0 := congrFun hv j1
        cases s1 <;> cases s2 <;> simp [tailVec] at h0 ⊢; all_goals exact absurd h0 (by decide)
      subst hs
      have he : e1 = e2 := funext fun ⟨i, hi⟩ => by
        have h0 := congrFun hv i
        cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, Pi.neg_apply, tailVec, dite_eq_left hi] at h0
        · exact signK_inj (neg_inj.mp h0)
        · exact signK_inj h0
      subst he; rfl
    · obtain ⟨j, hlo, hhi⟩ := (noDrop_iff_tail x).mp hx
      let s := decide (x j = 1)
      let eps : {i : Fin n // j < i} → Bool := fun i => decide ((if s then x i.val else -x i.val) = 1)
      refine ⟨⟨j, s, eps⟩, Subtype.ext (funext fun i => ?_)⟩
      change (if s then tailVec j eps else -tailVec j eps) i = x i
      rcases lt_trichotomy i j with hlt | heq | hgt
      · cases hs : s <;> simp [tailVec_lo j eps hlt, hlo i hlt]
      · subst heq
        have hine := hhi i (le_refl i)
        by_cases h1 : x i = 1
        · have hs : s = true := by simp [s, h1]
          rw [hs]; simp [tailVec, h1]
        · have h2 : x i = 2 := by generalize x i = a at hine h1; revert a hine h1; decide
          have hs : s = false := by simp [s, h1]
          rw [hs]; simp [tailVec, h2]; decide
      · have hine := hhi i (le_of_lt hgt)
        by_cases hs : s = true
        · rw [hs]; dsimp only [eps]; rw [hs]; simp only [↓reduceIte, tailVec, dite_eq_left hgt]; exact signK_decide hine
        · have hsf : s = false := Bool.eq_false_iff.mpr hs
          rw [hsf]; dsimp only [eps]; rw [hsf]
          simp only [Bool.false_eq_true, ↓reduceIte, Pi.neg_apply, tailVec, dite_eq_left hgt]
          rw [signK_decide (neg_ne_zero.mpr hine), neg_neg]
  have hcoe : (∑ x : Fin n → K, if x ≠ 0 ∧ drops x = ∅ then F x else 0) = ∑ x : Cod, F x.val := by
    rw [← sum_filter, ← sum_coe_sort]
    let eC : {x : Fin n → K // x ∈ univ.filter (fun x : Fin n → K => x ≠ 0 ∧ drops x = ∅)} ≃ Cod :=
      { toFun := fun x => ⟨x.val, (mem_filter.mp x.property).2⟩
        invFun := fun x => ⟨x.val, mem_filter.mpr ⟨mem_univ _, x.property⟩⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact Fintype.sum_equiv eC _ _ fun _ => rfl
  rw [hcoe, ← Fintype.sum_equiv (Equiv.ofBijective g hbij)
    (fun d => F (g d).val) (fun x : Cod => F x.val) (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have h1 : (∑ eps : {i : Fin n // j < i} → Bool, F (g ⟨j, true, eps⟩).val) =
      ∑ eps : {i : Fin n // j < i} → Bool, F (tailVec j eps) := rfl
  have h2 : (∑ eps : {i : Fin n // j < i} → Bool, F (g ⟨j, false, eps⟩).val) =
      ∑ eps : {i : Fin n // j < i} → Bool, F (tailVec j eps) :=
    sum_congr rfl fun eps _ => heven (tailVec j eps)
  rw [h1, h2, two_mul]

theorem sum_actionMiss_central {n : ℕ} (lam : Vec3 →ₗ[K] Vec5) (c d : Fin n → Vec5)
    (sigma : Fin n → K) (e : Vec3) :
    (∑ ξ : SpaceW n, actionMiss (pencilN n lam c d) (centralAction sigma e) (dualEquivW n ξ)) =
      18 * (9 ^ n * u0 lam e + ∑ j : Fin n, 9 ^ j.val * bDigit lam (fun i => c i - d i) (c j) sigma e j) := by
  let F : (Fin n → K) → ℕ := fun x =>
    ∑ y : Vec3, actionMiss (pencilN n lam c d) (centralAction sigma e) (dualEquivW n (x, y))
  have hFeven (x : Fin n → K) : F (-x) = F x :=
    Fintype.sum_equiv (Equiv.neg Vec3) _ _ fun y => by
      change actionMiss _ _ (dualEquivW n (-x, y)) = actionMiss _ _ (dualEquivW n (x, -y))
      have h : (-x, y) = -(x, -y) := by simp
      rw [h, dualEquivW_neg, actionMiss_neg]
  have hsplit : (∑ ξ : SpaceW n, actionMiss (pencilN n lam c d) (centralAction sigma e) (dualEquivW n ξ)) =
      F 0 + ∑ x : Fin n → K, if x ≠ 0 ∧ drops x = ∅ then F x else 0 := by
    rw [Fintype.sum_prod_type]
    change (∑ x : Fin n → K, F x) = _
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin n → K))]
    refine congrArg (F 0 + ·) ?_
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin n → K))]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
    refine sum_congr rfl fun x hx => ?_
    have hx0 := (mem_erase.mp hx).1
    by_cases hde : drops x = ∅
    · rw [ite_eq_left ⟨hx0, hde⟩]
    · rw [ite_eq_right (fun hh => hde hh.2)]
      obtain ⟨i0, hi0⟩ := nonempty_iff_ne_empty.mpr hde
      exact sum_eq_zero fun y _ => by
        unfold actionMiss
        exact ite_eq_left fun v hv => by
          rw [dualEquivW_centralAction, radical_drop_Z_eq_zero lam c d (mem_filter.mp hi0).2 y hv, mul_zero]
  have hF0 : F 0 = 18 * (9 ^ n * u0 lam e) := by
    have hpt (y : Vec3) : actionMiss (pencilN n lam c d) (centralAction sigma e) (dualEquivW n (0, y)) =
        if y ≠ 0 then (if lam y ⬝ᵥ g5 y = 0 ∧ y ⬝ᵥ e ≠ 0 then 9 * 9 ^ n else 0) else 0 := by
      rw [actionMiss_eq_of_coord _ _ _ (0 ⬝ᵥ sigma + y ⬝ᵥ e) (fun v => v.2.2.1)
        (fun v _ => dualEquivW_centralAction sigma e 0 y v) _ (radical_zero_exists_Z_ne_zero_iff lam c d y)]
      rw [zero_dotProduct, zero_add, card_radical_zero, card_border1Ker]
      by_cases hy : y = 0
      · subst hy; simp
      · rw [ite_eq_left hy, ite_eq_right hy]
        by_cases hlg : lam y ⬝ᵥ g5 y = 0
        · by_cases hye : y ⬝ᵥ e ≠ 0
          · rw [ite_eq_left ⟨hye, Or.inl ⟨hy, hlg⟩⟩, ite_eq_left hlg, ite_eq_left ⟨hlg, hye⟩, mul_comm]
          · rw [ite_eq_right (fun hh => hye hh.1), ite_eq_right (fun hh => hye hh.2)]
        · rw [ite_eq_right (fun hh => by rcases hh.2 with ⟨_, h⟩ | ⟨h, _⟩; exact hlg h; exact hy h),
            ite_eq_right (fun hh => hlg hh.1)]
    change (∑ y : Vec3, _) = _; simp_rw [hpt]
    rw [sum_ne_zero_eq_two_mul_sum_ray3 _ fun y => by
      have h1 : (lam (-y) ⬝ᵥ g5 (-y) = 0) ↔ (lam y ⬝ᵥ g5 y = 0) := by
        rw [map_neg, neg_dotProduct, g5_neg, neg_eq_zero]
      have h2 : ((-y) ⬝ᵥ e ≠ 0) ↔ (y ⬝ᵥ e ≠ 0) := by rw [neg_dotProduct, neg_ne_zero]
      simp only [h1, h2]]
    rw [show 18 * (9 ^ n * u0 lam e) = 2 * ((9 * 9 ^ n) * u0 lam e) by ring]
    refine congrArg (2 * ·) ?_; unfold u0; rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases hr : isRay3 y
    · by_cases hc : lam y ⬝ᵥ g5 y = 0 ∧ y ⬝ᵥ e ≠ 0
      · rw [ite_eq_left hr, ite_eq_left hc, ite_eq_left ⟨hr, hc⟩, mul_one]
      · rw [ite_eq_left hr, ite_eq_right hc, ite_eq_right (fun hh => hc hh.2), mul_zero]
    · rw [ite_eq_right hr, ite_eq_right (fun hh => hr hh.1), mul_zero]
  have hFtail (j : Fin n) (eps : {i : Fin n // j < i} → Bool) :
      F (tailVec j eps) = 9 * 9 ^ j.val * ∑ y : Vec3,
        if tailPhase sigma j eps + y ⬝ᵥ e ≠ 0 then eta lam (c j + tailSum (fun i => c i - d i) j eps) y else 0 := by
    have hlo : ∀ i : Fin n, i < j → tailVec j eps i = 0 := fun i hi => tailVec_lo j eps hi
    have hhi : ∀ i : Fin n, j ≤ i → tailVec j eps i ≠ 0 := fun i hi => tailVec_hi j eps hi
    rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
    rw [actionMiss_eq_of_coord _ _ _ (tailVec j eps ⬝ᵥ sigma + y ⬝ᵥ e) (fun v => v.2.2.1)
      (fun v _ => dualEquivW_centralAction sigma e _ y v) _ (radical_noDrop_exists_Z_ne_zero_iff lam c d hlo hhi y)]
    rw [tailVec_dot, card_radical_noDrop lam c d hlo hhi, noDropRow_tailVec]
    by_cases hp : tailPhase sigma j eps + y ⬝ᵥ e ≠ 0
    · rw [ite_eq_left hp, mul_comm 9 (9 ^ j.val), mul_assoc, ← card_border1Ker_shift_snd]
      by_cases hq : (y ≠ 0 ∧ (lam y + (c j + tailSum (fun i => c i - d i) j eps)) ⬝ᵥ g5 y = 0) ∨
          (y = 0 ∧ lam y + (c j + tailSum (fun i => c i - d i) j eps) = 0)
      · rw [ite_eq_left ⟨hp, hq⟩, ite_eq_left hq]
      · rw [ite_eq_right (fun hh => hq hh.2), ite_eq_right hq, mul_zero]
    · rw [ite_eq_right hp, ite_eq_right (fun hh => hp hh.1), mul_zero]
  rw [hsplit, hF0, sum_noDrop_even F hFeven]
  simp_rw [hFtail, ← mul_sum]; unfold bDigit
  rw [mul_add]; refine congrArg (18 * (9 ^ n * u0 lam e) + ·) ?_
  rw [mul_sum]; conv_rhs => rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

-- Bool-support weight reduction and general mass 0 formula

def supp {n : ℕ} (x : Fin n → K) : Fin n → Bool := fun i => decide (x i ≠ 0)
def prevBool {n : ℕ} (b : Fin n → Bool) (i : Fin n) : Bool :=
  if h : 0 < i.val then b ⟨i.val - 1, by omega⟩ else false
def dropsBool {n : ℕ} (b : Fin n → Bool) : Finset (Fin n) :=
  univ.filter (fun i => prevBool b i = true ∧ b i = false)
def zerosBool {n : ℕ} (b : Fin n → Bool) : ℕ := (univ.filter (fun i => b i = false)).card
def pow2Ones {n : ℕ} (b : Fin n → Bool) : ℕ := ∏ i : Fin n, if b i then 2 else 1

private theorem drops_eq_dropsBool {n : ℕ} (x : Fin n → K) : drops x = dropsBool (supp x) := by
  ext i; simp only [drops, dropsBool, mem_filter, mem_univ, true_and, isDrop, supp, decide_eq_false_iff_not, not_not]
  refine and_congr_left fun _ => ?_; unfold prevCoord prevBool; split_ifs <;> simp [supp]

private theorem zeroCount_eq_zerosBool {n : ℕ} (x : Fin n → K) : zeroCount x = zerosBool (supp x) := by
  unfold zeroCount zerosBool supp; congr 1; ext i; simp

private def sumBoolVec : ∀ {n : ℕ}, ((Fin n → Bool) → ℕ) → ℕ
  | 0, f => f Fin.elim0
  | _ + 1, f => sumBoolVec (fun bs => f (Fin.cons false bs)) + sumBoolVec (fun bs => f (Fin.cons true bs))

private theorem sumBoolVec_eq : ∀ {n : ℕ} (f : (Fin n → Bool) → ℕ), sumBoolVec f = ∑ b : Fin n → Bool, f b
  | 0, f => by rw [Fintype.sum_unique]; dsimp only [sumBoolVec]; exact congrArg f (funext fun i => Fin.elim0 i)
  | m + 1, f => by
    let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2, invFun := fun b => (b 0, fun i => b i.succ)
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun b => funext (Fin.cases rfl fun _ => rfl) }
    rw [← Fintype.sum_equiv e (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp only [sumBoolVec]; rw [sumBoolVec_eq, sumBoolVec_eq, add_comm]

private theorem sum_supp_eq : ∀ {n : ℕ} (f : (Fin n → Bool) → ℕ),
    (∑ x : Fin n → K, f (supp x)) = ∑ b : Fin n → Bool, pow2Ones b * f b
  | 0, f => by
    rw [Fintype.sum_unique, Fintype.sum_unique]
    simp only [pow2Ones, univ_eq_empty, prod_empty, one_mul]; exact congrArg f (funext fun i => Fin.elim0 i)
  | m + 1, f => by
    let eK : (K × (Fin m → K)) ≃ (Fin (m + 1) → K) :=
      { toFun := fun p => Fin.cons p.1 p.2, invFun := fun x => (x 0, fun i => x i.succ)
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun x => funext (Fin.cases rfl fun _ => rfl) }
    let eB : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2, invFun := fun b => (b 0, fun i => b i.succ)
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun b => funext (Fin.cases rfl fun _ => rfl) }
    have hsupp (a : K) (xs : Fin m → K) : supp (Fin.cons a xs) = Fin.cons (decide (a ≠ 0)) (supp xs) := by
      ext i; refine Fin.cases rfl (fun _ => rfl) i
    have hpow (b0 : Bool) (bs : Fin m → Bool) : pow2Ones (Fin.cons b0 bs) = (if b0 then 2 else 1) * pow2Ones bs := by
      unfold pow2Ones; rw [Fin.prod_univ_succ]; rfl
    have hsumK (g : K → ℕ) : (∑ a : K, g a) = g 0 + g 1 + g 2 := Fin.sum_univ_three g
    rw [← Fintype.sum_equiv eK (fun p => f (supp (Fin.cons p.1 p.2))) (fun x => f (supp x)) (fun _ => rfl),
      ← Fintype.sum_equiv eB (fun p => pow2Ones (Fin.cons p.1 p.2) * f (Fin.cons p.1 p.2)) _ (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, hsumK]
    simp_rw [hsupp, hpow]
    have h0 : decide ((0 : K) ≠ 0) = false := by decide
    have h1 : decide ((1 : K) ≠ 0) = true := by decide
    have h2 : decide ((2 : K) ≠ 0) = true := by decide
    rw [h0, h1, h2, sum_supp_eq (fun bs => f (Fin.cons false bs)), sum_supp_eq (fun bs => f (Fin.cons true bs))]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_assoc, ← mul_sum]; ring

def noDropW (n : ℕ) : ℕ := ∑ j : Fin n, 2 * 2 ^ (n - 1 - j.val) * 9 ^ j.val
def singleW (n : ℕ) (i : Fin n) : ℕ :=
  ∑ b : Fin n → Bool, if dropsBool b = {i} then pow2Ones b * 9 ^ (zerosBool b - 1) else 0
def doubleW (n : ℕ) : ℕ :=
  ∑ b : Fin n → Bool, if (dropsBool b).card = 2 then pow2Ones b * 9 ^ (zerosBool b - 1) else 0

theorem mass_central_zero {n : ℕ} (lam : Vec3 →ₗ[K] Vec5) (c d : Fin n → Vec5)
    (sigma : Fin n → K) (e : Vec3)
    (hle2 : ∀ b : Fin n → Bool, (dropsBool b).card ≤ 2)
    (hcompat : ∀ b : Fin n → Bool, ∀ i1 i2 : Fin n, i1 < i2 → dropsBool b = {i1, i2} → Compatible5 (d i1) (d i2)) :
    Orthog.mass (pencilN n lam c d) (centralAction sigma e) 0 =
      (755 * 9 ^ n + 107 * (noDropW n + ∑ i : Fin n, singleW n i) + 35 * doubleW n) +
      16 * (9 ^ n * kappa lam +
        (∑ j : Fin n, 9 ^ j.val * pDigit lam (fun i => c i - d i) (c j) j) +
        (∑ i : Fin n, singleW n i * zCount (d i))) +
      ∑ i : Fin n, if d i = 0 then 648 * singleW n i else 0 := by
  let F : (Fin n → K) → ℕ := fun x =>
    ∑ y : Vec3, Nat.card (Orthog.radical (pencilN n lam c d) (dualEquivW n (x, y)))
  have hFeven (x : Fin n → K) : F (-x) = F x :=
    Fintype.sum_equiv (Equiv.neg Vec3) _ _ fun y => by
      change Nat.card (Orthog.radical _ (dualEquivW n (-x, y))) = Nat.card (Orthog.radical _ (dualEquivW n (x, -y)))
      have h : (-x, y) = -(x, -y) := by simp
      rw [h, dualEquivW_neg, radical_neg]
  rw [Orthog.mass_zero (dualEquivW n), Fintype.sum_prod_type]
  change (∑ x : Fin n → K, F x) = _
  have hpart (x : Fin n → K) : F x =
      (if x = 0 then F x else 0) + (if x ≠ 0 ∧ drops x = ∅ then F x else 0) +
      (if (drops x).card = 1 then F x else 0) + (if (drops x).card = 2 then F x else 0) := by
    by_cases hx0 : x = 0
    · subst hx0
      have hd0 : drops (0 : Fin n → K) = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
        have hp := (mem_filter.mp hi).2.1; unfold prevCoord at hp; split_ifs at hp <;> exact hp rfl
      simp [hd0]
    · have hle := drops_eq_dropsBool x ▸ hle2 (supp x)
      rcases (by omega : (drops x).card = 0 ∨ (drops x).card = 1 ∨ (drops x).card = 2) with h0 | h1 | h2
      · have hde := card_eq_zero.mp h0; simp [hx0, hde]
      · have hne : drops x ≠ ∅ := fun h => by rw [h, card_empty] at h1; omega
        simp [hx0, hne, h1]
      · have hne : drops x ≠ ∅ := fun h => by rw [h, card_empty] at h2; omega
        simp [hx0, hne, h2]
  rw [sum_congr rfl fun x _ => hpart x]; simp only [sum_add_distrib]
  have hS0 : (∑ x : Fin n → K, if x = 0 then F x else 0) = 9 ^ n * (755 + 16 * kappa lam) := by
    rw [sum_ite_eq' univ (0 : Fin n → K) F, ite_eq_left (mem_univ _)]
    change (∑ y : Vec3, Nat.card (Orthog.radical (pencilN n lam c d) (dualEquivW n (0, y)))) = _
    simp_rw [card_radical_zero, ← mul_sum, sum_card_border1Ker_lam]
  have hSnd : (∑ x : Fin n → K, if x ≠ 0 ∧ drops x = ∅ then F x else 0) =
      107 * noDropW n + 16 * ∑ j : Fin n, 9 ^ j.val * pDigit lam (fun i => c i - d i) (c j) j := by
    rw [sum_noDrop_even F hFeven]
    have hterm (j : Fin n) : (2 * ∑ eps : {i : Fin n // j < i} → Bool, F (tailVec j eps)) =
        107 * (2 * 2 ^ (n - 1 - j.val) * 9 ^ j.val) +
        16 * (9 ^ j.val * pDigit lam (fun i => c i - d i) (c j) j) := by
      have heps (eps : {i : Fin n // j < i} → Bool) :
          F (tailVec j eps) = 9 ^ j.val * (107 + 8 * ∑ y : Vec3, eta lam (c j + tailSum (fun i => c i - d i) j eps) y) := by
        change (∑ y : Vec3, _) = _
        simp_rw [card_radical_noDrop lam c d (fun i hi => tailVec_lo j eps hi) (fun i hi => tailVec_hi j eps hi),
          noDropRow_tailVec, ← mul_sum, sum_card_border1Ker_shift]
      simp_rw [heps, mul_add, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_pi]
      simp only [Fintype.card_bool, prod_const, card_univ, card_gt_fin, smul_eq_mul]
      unfold pDigit; ring
    simp_rw [hterm, sum_add_distrib, ← mul_sum]; rfl
  have hS1 : (∑ x : Fin n → K, if (drops x).card = 1 then F x else 0) =
      107 * (∑ i : Fin n, singleW n i) + 16 * (∑ i : Fin n, singleW n i * zCount (d i)) +
      ∑ i : Fin n, if d i = 0 then 648 * singleW n i else 0 := by
    have hpt (x : Fin n → K) : (if (drops x).card = 1 then F x else 0) =
        ∑ i : Fin n, if drops x = {i} then 9 ^ (zeroCount x - 1) * (107 + 16 * zCount (d i) + (if d i = 0 then 648 else 0)) else 0 := by
      by_cases hc : (drops x).card = 1
      · obtain ⟨i0, hi0⟩ := card_eq_one.mp hc
        rw [ite_eq_left hc, sum_eq_single i0 (fun i _ hne => ite_eq_right fun h => hne (singleton_injective (hi0.symm.trans h)).symm)
          (fun h => absurd (mem_univ _) h), ite_eq_left hi0]
        change (∑ y : Vec3, _) = _
        simp_rw [card_radical_singleDrop lam c d hi0, ← mul_sum, sum_card_border1Ker]
      · rw [ite_eq_right hc]
        exact (sum_eq_zero fun i _ => ite_eq_right fun h => hc (by rw [h, card_singleton])).symm
    simp_rw [hpt]; rw [sum_comm]
    have hinner (i : Fin n) :
        (∑ x : Fin n → K, if drops x = {i} then 9 ^ (zeroCount x - 1) * (107 + 16 * zCount (d i) + (if d i = 0 then 648 else 0)) else 0) =
        107 * singleW n i + 16 * (singleW n i * zCount (d i)) + (if d i = 0 then 648 * singleW n i else 0) := by
      have h1 : (∑ x : Fin n → K, if drops x = {i} then 9 ^ (zeroCount x - 1) * (107 + 16 * zCount (d i) + (if d i = 0 then 648 else 0)) else 0) =
          (∑ x : Fin n → K, if dropsBool (supp x) = {i} then 9 ^ (zerosBool (supp x) - 1) else 0) *
          (107 + 16 * zCount (d i) + (if d i = 0 then 648 else 0)) := by
        rw [sum_mul]; refine sum_congr rfl fun x _ => by
          rw [drops_eq_dropsBool, zeroCount_eq_zerosBool]
          by_cases h : dropsBool (supp x) = {i}
          · rw [ite_eq_left h, ite_eq_left h]
          · rw [ite_eq_right h, ite_eq_right h, zero_mul]
      rw [h1, sum_supp_eq (fun b => if dropsBool b = {i} then 9 ^ (zerosBool b - 1) else 0)]
      have hw : (∑ b : Fin n → Bool, pow2Ones b * if dropsBool b = {i} then 9 ^ (zerosBool b - 1) else 0) = singleW n i :=
        sum_congr rfl fun b _ => by split_ifs <;> simp
      rw [hw]; split_ifs <;> ring
    simp_rw [hinner, sum_add_distrib, ← mul_sum]
  have hS2 : (∑ x : Fin n → K, if (drops x).card = 2 then F x else 0) = 35 * doubleW n := by
    have hpt (x : Fin n → K) : (if (drops x).card = 2 then F x else 0) =
        if (dropsBool (supp x)).card = 2 then 35 * 9 ^ (zerosBool (supp x) - 1) else 0 := by
      rw [← drops_eq_dropsBool, ← zeroCount_eq_zerosBool]
      by_cases hc : (drops x).card = 2
      · rw [ite_eq_left hc, ite_eq_left hc]
        obtain ⟨a, b, hab, hpair⟩ := card_eq_two.mp hc
        have hord : ∃ i1 i2 : Fin n, i1 < i2 ∧ drops x = {i1, i2} := by
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact ⟨a, b, hlt, hpair⟩
          · exact ⟨b, a, hgt, by rw [hpair, pair_comm]⟩
        obtain ⟨i1, i2, hlt, hd⟩ := hord
        have hcomp := hcompat (supp x) i1 i2 hlt (drops_eq_dropsBool x ▸ hd)
        have hge2 : 2 ≤ zeroCount x := by
          have hsub : drops x ⊆ univ.filter (fun i : Fin n => x i = 0) :=
            fun i hi => mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2.2⟩
          have hcard := card_le_card hsub; rw [hd, card_pair (ne_of_lt hlt)] at hcard; exact hcard
        change (∑ y : Vec3, _) = _
        simp_rw [card_radical_doubleDrop lam c d (ne_of_lt hlt) hd, ← mul_sum, hcomp.sum_card_border2Ker]
        have hexp : 3 ^ (2 * zeroCount x - 3) * 105 = 35 * 9 ^ (zeroCount x - 1) := by
          have h9 : 9 ^ (zeroCount x - 1) = 3 ^ (2 * (zeroCount x - 1)) := by
            rw [pow_mul]; rfl
          have hsub : 2 * (zeroCount x - 1) = (2 * zeroCount x - 3) + 1 := by omega
          rw [h9, hsub, pow_succ]; ring
        exact hexp
      · rw [ite_eq_right hc, ite_eq_right hc]
    simp_rw [hpt, sum_supp_eq (fun b => if (dropsBool b).card = 2 then 35 * 9 ^ (zerosBool b - 1) else 0)]
    unfold doubleW; rw [mul_sum]
    refine sum_congr rfl fun b _ => by split_ifs <;> ring
  rw [hS0, hSnd, hS1, hS2]; ring

-- Fast Bool-weight evaluations for n = 3, 4, 5

private theorem check_bool_all {n : ℕ} (P : (Fin n → Bool) → Prop) [DecidablePred P]
    (h : sumBoolVec (fun b => if P b then 0 else 1) = 0) : ∀ b, P b := by
  rw [sumBoolVec_eq, sum_eq_zero_iff] at h
  intro b; by_contra hp; have hb := h b (mem_univ b); rw [ite_eq_right hp] at hb; exact one_ne_zero hb

private theorem drops3_le1 : ∀ b : Fin 3 → Bool, (dropsBool b).card ≤ 1 :=
  check_bool_all _ (by decide)
private theorem noDropW_3 : noDropW 3 = 206 := by decide
private theorem singleW_3_0 : singleW 3 0 = 0 := by unfold singleW; rw [← sumBoolVec_eq]; decide
private theorem singleW_3_1 : singleW 3 1 = 22 := by unfold singleW; rw [← sumBoolVec_eq]; decide
private theorem singleW_3_2 : singleW 3 2 = 22 := by unfold singleW; rw [← sumBoolVec_eq]; decide
private theorem doubleW_3 : doubleW 3 = 0 := by unfold doubleW; rw [← sumBoolVec_eq]; decide

private theorem drops4_spec : ∀ b : Fin 4 → Bool,
    (dropsBool b).card ≤ 2 ∧ ((dropsBool b).card = 2 → dropsBool b = {1, 3}) :=
  check_bool_all _ (by decide)
private theorem noDropW_4 : noDropW 4 = 1870 := by decide
private theorem singleW_4_0 : singleW 4 0 = 0 := by unfold singleW; rw [← sumBoolVec_eq]; decide
private theorem singleW_4_1 : singleW 4 1 = 206 := by unfold singleW; rw [← sumBoolVec_eq]; decide
private theorem singleW_4_2 : singleW 4 2 = 242 := by unfold singleW; rw [← sumBoolVec_eq]; decide
private theorem singleW_4_3 : singleW 4 3 = 206 := by unfold singleW; rw [← sumBoolVec_eq]; decide
private theorem doubleW_4 : doubleW 4 = 36 := by unfold doubleW; rw [← sumBoolVec_eq]; decide

private theorem drops5_spec : ∀ b : Fin 5 → Bool,
    (dropsBool b).card ≤ 2 ∧ ((dropsBool b).card = 2 →
      dropsBool b = {1, 3} ∨ dropsBool b = {1, 4} ∨ dropsBool b = {2, 4}) :=
  check_bool_all _ (by decide)
private theorem noDropW_5 : noDropW 5 = 16862 := by decide
private theorem singleW_5_0 : singleW 5 0 = 0 := by unfold singleW; rw [← sumBoolVec_eq]; decide
private theorem singleW_5_1 : singleW 5 1 = 1870 := by unfold singleW; rw [← sumBoolVec_eq]; decide
private theorem singleW_5_2 : singleW 5 2 = 2266 := by unfold singleW; rw [← sumBoolVec_eq]; decide
private theorem singleW_5_3 : singleW 5 3 = 2266 := by unfold singleW; rw [← sumBoolVec_eq]; decide
private theorem singleW_5_4 : singleW 5 4 = 1870 := by unfold singleW; rw [← sumBoolVec_eq]; decide
private theorem doubleW_5 : doubleW 5 = 1188 := by unfold doubleW; rw [← sumBoolVec_eq]; decide

private theorem pair_eq_lt {n : ℕ} {i1 i2 a b : Fin n} (h12 : i1 < i2) (hab : a < b)
    (heq : ({i1, i2} : Finset (Fin n)) = {a, b}) : i1 = a ∧ i2 = b := by
  have hm1 : i1 ∈ ({a, b} : Finset (Fin n)) := heq ▸ mem_insert_self i1 {i2}
  have hm2 : i2 ∈ ({a, b} : Finset (Fin n)) := heq ▸ mem_insert_of_mem (mem_singleton_self i2)
  rcases mem_insert.mp hm1 with rfl | h1b <;> rcases mem_insert.mp hm2 with rfl | h2b
  · exact absurd h12 (lt_irrefl _)
  · exact ⟨rfl, mem_singleton.mp h2b⟩
  · have := mem_singleton.mp h1b; subst this; exact absurd (lt_trans h12 hab) (lt_irrefl _)
  · have h1 := mem_singleton.mp h1b; have h2 := mem_singleton.mp h2b; subst h1 h2; exact absurd h12 (lt_irrefl _)

-- Public n = 3, 4, 5 block formulas and HasCount wrappers

def blockA3 (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 3 → Vec5) : ℕ :=
  let H := fun i => c i - d i
  577145 + 16 * (729 * kappa lam +
    (pDigit lam H (c 0) 0 + 9 * pDigit lam H (c 1) 1 + 81 * pDigit lam H (c 2) 2) +
    (22 * zCount (d 1) + 22 * zCount (d 2))) +
    (if d 1 = 0 then 648 * 22 else 0) + (if d 2 = 0 then 648 * 22 else 0)

def blockJ3 (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 3 → Vec5) (sigma : Fin 3 → K) (e : Vec3) : ℕ :=
  let H := fun i => c i - d i
  729 * u0 lam e + (bDigit lam H (c 0) sigma e 0 + 9 * bDigit lam H (c 1) sigma e 1 + 81 * bDigit lam H (c 2) sigma e 2)

theorem mass_block3_zero (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 3 → Vec5) (sigma : Fin 3 → K) (e : Vec3) :
    Orthog.mass (pencilN 3 lam c d) (centralAction sigma e) 0 = blockA3 lam c d := by
  rw [mass_central_zero lam c d sigma e (fun b => le_trans (drops3_le1 b) (by decide))
    (fun b i1 i2 hlt hd => by have := drops3_le1 b; rw [hd, card_pair (ne_of_lt hlt)] at this; omega)]
  simp only [Fin.sum_univ_three, noDropW_3, singleW_3_0, singleW_3_1, singleW_3_2, doubleW_3,
    Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, mul_zero, ite_self, zero_add, add_zero]
  unfold blockA3; ring

theorem mass_block3_one (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 3 → Vec5) (sigma : Fin 3 → K) (e : Vec3) :
    Orthog.mass (pencilN 3 lam c d) (centralAction sigma e) 1 + 18 * blockJ3 lam c d sigma e = blockA3 lam c d := by
  have h := mass_one_add_sum_actionMiss (dualEquivW 3) (pencilN 3 lam c d) (centralAction sigma e)
  rw [sum_actionMiss_central, mass_block3_zero] at h
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] at h
  norm_num at h; exact h

theorem hasCount_block3 (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 3 → Vec5) (sigma : Fin 3 → K) (e : Vec3)
    (m f : ℕ) (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m) (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    {t : ℕ} (ht : t + 48 * f * blockJ3 lam c d sigma e = m * blockA3 lam c d) : HasCount t :=
  hasCount_prime_aux_central (pencilN 3 lam c d) (centralAction sigma e)
    (pencilN_alt 3 lam c d) (Or.inl (pencilN_ne_zero (by decide) lam c d))
    m f hm hf hlt hq (mass_block3_zero lam c d sigma e) (mass_block3_one lam c d sigma e) ht

def blockA4 (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 4 → Vec5) : ℕ :=
  let H := fun i => c i - d i
  5224883 + 16 * (6561 * kappa lam +
    (pDigit lam H (c 0) 0 + 9 * pDigit lam H (c 1) 1 + 81 * pDigit lam H (c 2) 2 + 729 * pDigit lam H (c 3) 3) +
    (206 * zCount (d 1) + 242 * zCount (d 2) + 206 * zCount (d 3))) +
    (if d 2 = 0 then 648 * 242 else 0)

def blockJ4 (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 4 → Vec5) (sigma : Fin 4 → K) (e : Vec3) : ℕ :=
  let H := fun i => c i - d i
  6561 * u0 lam e + (bDigit lam H (c 0) sigma e 0 + 9 * bDigit lam H (c 1) sigma e 1 +
    81 * bDigit lam H (c 2) sigma e 2 + 729 * bDigit lam H (c 3) sigma e 3)

theorem mass_block4_zero (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 4 → Vec5) (sigma : Fin 4 → K) (e : Vec3)
    (h13 : Compatible5 (d 1) (d 3)) :
    Orthog.mass (pencilN 4 lam c d) (centralAction sigma e) 0 = blockA4 lam c d := by
  rw [mass_central_zero lam c d sigma e (fun b => (drops4_spec b).1) (fun b i1 i2 hlt hd => by
    have h2 := (drops4_spec b).2 (by rw [hd, card_pair (ne_of_lt hlt)])
    obtain ⟨rfl, rfl⟩ := pair_eq_lt hlt (by decide : (1 : Fin 4) < 3) (hd.symm.trans h2); exact h13)]
  simp only [Fin.sum_univ_four, noDropW_4, singleW_4_0, singleW_4_1, singleW_4_2, singleW_4_3, doubleW_4,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by rfl,
    zero_mul, mul_zero, ite_self, zero_add, add_zero, h13.ne_zero_left, h13.ne_zero_right, ↓reduceIte]
  unfold blockA4; ring

theorem mass_block4_one (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 4 → Vec5) (sigma : Fin 4 → K) (e : Vec3)
    (h13 : Compatible5 (d 1) (d 3)) :
    Orthog.mass (pencilN 4 lam c d) (centralAction sigma e) 1 + 18 * blockJ4 lam c d sigma e = blockA4 lam c d := by
  have h := mass_one_add_sum_actionMiss (dualEquivW 4) (pencilN 4 lam c d) (centralAction sigma e)
  rw [sum_actionMiss_central, mass_block4_zero lam c d sigma e h13] at h
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by rfl] at h
  norm_num at h; exact h

theorem hasCount_block4 (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 4 → Vec5) (sigma : Fin 4 → K) (e : Vec3)
    (h13 : Compatible5 (d 1) (d 3))
    (m f : ℕ) (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m) (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    {t : ℕ} (ht : t + 48 * f * blockJ4 lam c d sigma e = m * blockA4 lam c d) : HasCount t :=
  hasCount_prime_aux_central (pencilN 4 lam c d) (centralAction sigma e)
    (pencilN_alt 4 lam c d) (Or.inl (pencilN_ne_zero (by decide) lam c d))
    m f hm hf hlt hq (mass_block4_zero lam c d sigma e h13) (mass_block4_one lam c d sigma e h13) ht

def blockA5 (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 5 → Vec5) : ℕ :=
  let H := fun i => c i - d i
  47312913 + 16 * (59049 * kappa lam +
    (pDigit lam H (c 0) 0 + 9 * pDigit lam H (c 1) 1 + 81 * pDigit lam H (c 2) 2 +
     729 * pDigit lam H (c 3) 3 + 6561 * pDigit lam H (c 4) 4) +
    (1870 * zCount (d 1) + 2266 * zCount (d 2) + 2266 * zCount (d 3) + 1870 * zCount (d 4)))

def blockJ5 (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 5 → Vec5) (sigma : Fin 5 → K) (e : Vec3) : ℕ :=
  let H := fun i => c i - d i
  59049 * u0 lam e + (bDigit lam H (c 0) sigma e 0 + 9 * bDigit lam H (c 1) sigma e 1 +
    81 * bDigit lam H (c 2) sigma e 2 + 729 * bDigit lam H (c 3) sigma e 3 + 6561 * bDigit lam H (c 4) sigma e 4)

theorem mass_block5_zero (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 5 → Vec5) (sigma : Fin 5 → K) (e : Vec3)
    (h13 : Compatible5 (d 1) (d 3)) (h14 : Compatible5 (d 1) (d 4)) (h24 : Compatible5 (d 2) (d 4)) :
    Orthog.mass (pencilN 5 lam c d) (centralAction sigma e) 0 = blockA5 lam c d := by
  rw [mass_central_zero lam c d sigma e (fun b => (drops5_spec b).1) (fun b i1 i2 hlt hd => by
    rcases (drops5_spec b).2 (by rw [hd, card_pair (ne_of_lt hlt)]) with h2 | h2 | h2
    · obtain ⟨rfl, rfl⟩ := pair_eq_lt hlt (by decide : (1 : Fin 5) < 3) (hd.symm.trans h2); exact h13
    · obtain ⟨rfl, rfl⟩ := pair_eq_lt hlt (by decide : (1 : Fin 5) < 4) (hd.symm.trans h2); exact h14
    · obtain ⟨rfl, rfl⟩ := pair_eq_lt hlt (by decide : (2 : Fin 5) < 4) (hd.symm.trans h2); exact h24)]
  simp only [Fin.sum_univ_five, noDropW_5, singleW_5_0, singleW_5_1, singleW_5_2, singleW_5_3, singleW_5_4, doubleW_5,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 by rfl, show (4 : Fin 5).val = 4 by rfl,
    zero_mul, mul_zero, ite_self, zero_add, add_zero, h13.ne_zero_left, h13.ne_zero_right,
    h24.ne_zero_left, h24.ne_zero_right, ↓reduceIte]
  unfold blockA5; ring

theorem mass_block5_one (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 5 → Vec5) (sigma : Fin 5 → K) (e : Vec3)
    (h13 : Compatible5 (d 1) (d 3)) (h14 : Compatible5 (d 1) (d 4)) (h24 : Compatible5 (d 2) (d 4)) :
    Orthog.mass (pencilN 5 lam c d) (centralAction sigma e) 1 + 18 * blockJ5 lam c d sigma e = blockA5 lam c d := by
  have h := mass_one_add_sum_actionMiss (dualEquivW 5) (pencilN 5 lam c d) (centralAction sigma e)
  rw [sum_actionMiss_central, mass_block5_zero lam c d sigma e h13 h14 h24] at h
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).val = 3 by rfl, show (4 : Fin 5).val = 4 by rfl] at h
  norm_num at h; exact h

theorem hasCount_block5 (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 5 → Vec5) (sigma : Fin 5 → K) (e : Vec3)
    (h13 : Compatible5 (d 1) (d 3)) (h14 : Compatible5 (d 1) (d 4)) (h24 : Compatible5 (d 2) (d 4))
    (m f : ℕ) (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m) (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    {t : ℕ} (ht : t + 48 * f * blockJ5 lam c d sigma e = m * blockA5 lam c d) : HasCount t :=
  hasCount_prime_aux_central (pencilN 5 lam c d) (centralAction sigma e)
    (pencilN_alt 5 lam c d) (Or.inl (pencilN_ne_zero (by decide) lam c d))
    m f hm hf hlt hq (mass_block5_zero lam c d sigma e h13 h14 h24) (mass_block5_one lam c d sigma e h13 h14 h24) ht

-- (X, K0, a, b) low-3-digit decomposition for n = 4 and n = 5

def lowX (p0 p1 p2 : ℕ) : ℕ := p0 / 3 + 9 * (p1 / 3) + 81 * (p2 / 3)
def lowK0 (p0 p1 p2 b0 b1 b2 : ℕ) : ℤ := (b0 + 9 * b1 + 81 * b2 : ℤ) - 2 * (lowX p0 p1 p2 : ℤ)

def highA4 (lam : Vec3 →ₗ[K] Vec5) (p3 z3 : ℕ) : ℕ :=
  5224883 + 16 * (6561 * kappa lam +
    ((8 * (2 * kappa lam)) % 3 + 9 * ((4 * (2 * kappa lam)) % 3) + 81 * ((2 * (2 * kappa lam)) % 3)) +
    4 * (206 + 242) + 729 * p3 + 206 * z3)

def highB4 (lam : Vec3 →ₗ[K] Vec5) (e : Vec3) (b3 : ℕ) : ℕ := 6561 * u0 lam e + 729 * b3

theorem blockA4_decomp (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 4 → Vec5)
    (hd2 : d 2 ≠ 0) (hz1 : zCount (d 1) = 4) (hz2 : zCount (d 2) = 4) :
    let H := fun i => c i - d i
    blockA4 lam c d = highA4 lam (pDigit lam H (c 3) 3) (zCount (d 3)) +
      48 * lowX (pDigit lam H (c 0) 0) (pDigit lam H (c 1) 1) (pDigit lam H (c 2) 2) := by
  intro H
  have hr0 := pDigit_mod3 lam H (c 0) 0
  have hr1 := pDigit_mod3 lam H (c 1) 1
  have hr2 := pDigit_mod3 lam H (c 2) 2
  have hd0 : pDigit lam H (c 0) 0 = 3 * (pDigit lam H (c 0) 0 / 3) + pDigit lam H (c 0) 0 % 3 := (Nat.div_add_mod _ 3).symm
  have hd1 : pDigit lam H (c 1) 1 = 3 * (pDigit lam H (c 1) 1 / 3) + pDigit lam H (c 1) 1 % 3 := (Nat.div_add_mod _ 3).symm
  have hd2' : pDigit lam H (c 2) 2 = 3 * (pDigit lam H (c 2) 2 / 3) + pDigit lam H (c 2) 2 % 3 := (Nat.div_add_mod _ 3).symm
  unfold blockA4 highA4 lowX
  rw [ite_eq_right hd2, add_zero, hz1, hz2]
  change 5224883 + 16 * (6561 * kappa lam + (pDigit lam H (c 0) 0 + 9 * pDigit lam H (c 1) 1 +
    81 * pDigit lam H (c 2) 2 + 729 * pDigit lam H (c 3) 3) + (206 * 4 + 242 * 4 + 206 * zCount (d 3))) = _
  conv_lhs => rw [hd0, hd1, hd2', hr0, hr1, hr2]
  norm_num; ring

theorem blockJ4_decomp (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 4 → Vec5) (sigma : Fin 4 → K) (e : Vec3) :
    let H := fun i => c i - d i
    (blockJ4 lam c d sigma e : ℤ) = (highB4 lam e (bDigit lam H (c 3) sigma e 3) : ℤ) +
      2 * (lowX (pDigit lam H (c 0) 0) (pDigit lam H (c 1) 1) (pDigit lam H (c 2) 2) : ℤ) +
      lowK0 (pDigit lam H (c 0) 0) (pDigit lam H (c 1) 1) (pDigit lam H (c 2) 2)
        (bDigit lam H (c 0) sigma e 0) (bDigit lam H (c 1) sigma e 1) (bDigit lam H (c 2) sigma e 2) := by
  intro H; unfold blockJ4 highB4 lowK0; push_cast; ring

theorem hasCount_block4_decomp (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 4 → Vec5) (sigma : Fin 4 → K) (e : Vec3)
    (h13 : Compatible5 (d 1) (d 3)) (hd2 : d 2 ≠ 0) (hz1 : zCount (d 1) = 4) (hz2 : zCount (d 2) = 4)
    (m f : ℕ) (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m) (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    {t : ℕ}
    (ht : let H := fun i => c i - d i
      let X := lowX (pDigit lam H (c 0) 0) (pDigit lam H (c 1) 1) (pDigit lam H (c 2) 2)
      let K0 := lowK0 (pDigit lam H (c 0) 0) (pDigit lam H (c 1) 1) (pDigit lam H (c 2) 2)
        (bDigit lam H (c 0) sigma e 0) (bDigit lam H (c 1) sigma e 1) (bDigit lam H (c 2) sigma e 2)
      (t : ℤ) + 48 * (f : ℤ) * ((highB4 lam e (bDigit lam H (c 3) sigma e 3) : ℤ) + 2 * (X : ℤ) + K0) =
        (m : ℤ) * ((highA4 lam (pDigit lam H (c 3) 3) (zCount (d 3)) : ℤ) + 48 * (X : ℤ))) :
    HasCount t := by
  refine hasCount_block4 lam c d sigma e h13 m f hm hf hlt hq ?_
  have hA := blockA4_decomp lam c d hd2 hz1 hz2
  have hJ := blockJ4_decomp lam c d sigma e
  zify; rw [hA, hJ]; push_cast; exact ht

def highA5 (lam : Vec3 →ₗ[K] Vec5) (p3 p4 z3 z4 : ℕ) : ℕ :=
  47312913 + 16 * (59049 * kappa lam +
    ((16 * (2 * kappa lam)) % 3 + 9 * ((8 * (2 * kappa lam)) % 3) + 81 * ((4 * (2 * kappa lam)) % 3)) +
    4 * (1870 + 2266) + 729 * p3 + 6561 * p4 + 2266 * z3 + 1870 * z4)

def highB5 (lam : Vec3 →ₗ[K] Vec5) (e : Vec3) (b3 b4 : ℕ) : ℕ := 59049 * u0 lam e + 729 * b3 + 6561 * b4

theorem blockA5_decomp (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 5 → Vec5)
    (hz1 : zCount (d 1) = 4) (hz2 : zCount (d 2) = 4) :
    let H := fun i => c i - d i
    blockA5 lam c d = highA5 lam (pDigit lam H (c 3) 3) (pDigit lam H (c 4) 4) (zCount (d 3)) (zCount (d 4)) +
      48 * lowX (pDigit lam H (c 0) 0) (pDigit lam H (c 1) 1) (pDigit lam H (c 2) 2) := by
  intro H
  have hr0 := pDigit_mod3 lam H (c 0) 0
  have hr1 := pDigit_mod3 lam H (c 1) 1
  have hr2 := pDigit_mod3 lam H (c 2) 2
  have hd0 : pDigit lam H (c 0) 0 = 3 * (pDigit lam H (c 0) 0 / 3) + pDigit lam H (c 0) 0 % 3 := (Nat.div_add_mod _ 3).symm
  have hd1 : pDigit lam H (c 1) 1 = 3 * (pDigit lam H (c 1) 1 / 3) + pDigit lam H (c 1) 1 % 3 := (Nat.div_add_mod _ 3).symm
  have hd2 : pDigit lam H (c 2) 2 = 3 * (pDigit lam H (c 2) 2 / 3) + pDigit lam H (c 2) 2 % 3 := (Nat.div_add_mod _ 3).symm
  unfold blockA5 highA5 lowX
  rw [hz1, hz2]
  change 47312913 + 16 * (59049 * kappa lam + (pDigit lam H (c 0) 0 + 9 * pDigit lam H (c 1) 1 +
    81 * pDigit lam H (c 2) 2 + 729 * pDigit lam H (c 3) 3 + 6561 * pDigit lam H (c 4) 4) +
    (1870 * 4 + 2266 * 4 + 2266 * zCount (d 3) + 1870 * zCount (d 4))) = _
  conv_lhs => rw [hd0, hd1, hd2, hr0, hr1, hr2]
  norm_num; ring

theorem blockJ5_decomp (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 5 → Vec5) (sigma : Fin 5 → K) (e : Vec3) :
    let H := fun i => c i - d i
    (blockJ5 lam c d sigma e : ℤ) =
      (highB5 lam e (bDigit lam H (c 3) sigma e 3) (bDigit lam H (c 4) sigma e 4) : ℤ) +
      2 * (lowX (pDigit lam H (c 0) 0) (pDigit lam H (c 1) 1) (pDigit lam H (c 2) 2) : ℤ) +
      lowK0 (pDigit lam H (c 0) 0) (pDigit lam H (c 1) 1) (pDigit lam H (c 2) 2)
        (bDigit lam H (c 0) sigma e 0) (bDigit lam H (c 1) sigma e 1) (bDigit lam H (c 2) sigma e 2) := by
  intro H; unfold blockJ5 highB5 lowK0; push_cast; ring

theorem hasCount_block5_decomp (lam : Vec3 →ₗ[K] Vec5) (c d : Fin 5 → Vec5) (sigma : Fin 5 → K) (e : Vec3)
    (h13 : Compatible5 (d 1) (d 3)) (h14 : Compatible5 (d 1) (d 4)) (h24 : Compatible5 (d 2) (d 4))
    (hz1 : zCount (d 1) = 4) (hz2 : zCount (d 2) = 4)
    (m f : ℕ) (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m) (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    {t : ℕ}
    (ht : let H := fun i => c i - d i
      let X := lowX (pDigit lam H (c 0) 0) (pDigit lam H (c 1) 1) (pDigit lam H (c 2) 2)
      let K0 := lowK0 (pDigit lam H (c 0) 0) (pDigit lam H (c 1) 1) (pDigit lam H (c 2) 2)
        (bDigit lam H (c 0) sigma e 0) (bDigit lam H (c 1) sigma e 1) (bDigit lam H (c 2) sigma e 2)
      (t : ℤ) + 48 * (f : ℤ) *
        ((highB5 lam e (bDigit lam H (c 3) sigma e 3) (bDigit lam H (c 4) sigma e 4) : ℤ) + 2 * (X : ℤ) + K0) =
        (m : ℤ) * ((highA5 lam (pDigit lam H (c 3) 3) (pDigit lam H (c 4) 4) (zCount (d 3)) (zCount (d 4)) : ℤ) +
          48 * (X : ℤ))) :
    HasCount t := by
  refine hasCount_block5 lam c d sigma e h13 h14 h24 m f hm hf hlt hq ?_
  have hA := blockA5_decomp lam c d hz1 hz2
  have hJ := blockJ5_decomp lam c d sigma e
  zify; rw [hA, hJ]; push_cast; exact ht

end OddSpectrum.Block5D
