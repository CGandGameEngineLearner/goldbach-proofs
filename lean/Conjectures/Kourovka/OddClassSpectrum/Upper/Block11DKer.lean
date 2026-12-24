import Conjectures.Kourovka.OddClassSpectrum.Core
import Conjectures.Kourovka.OddClassSpectrum.Upper.Lib01
import Conjectures.Kourovka.OddClassSpectrum.Upper.Lib02

namespace OddSpectrum.Upper.Block11D

open OddSpectrum.Upper
open Matrix

abbrev K := ZMod 3

-- Section 1: 11x11 Alternating Pencil E11, Directions, and 27-vector Partition

def unpackMat11 (m : ℕ) : Matrix (Fin 11) (Fin 11) K :=
  fun i j => ((matCell (matRow m i.val) j.val : ℕ) : K)

def unpackVec11 (v : ℕ) : Fin 11 → K :=
  fun j => ((matCell v j.val : ℕ) : K)

def E11_U : Matrix (Fin 11) (Fin 11) K := unpackMat11 pencilU
def E11_V : Matrix (Fin 11) (Fin 11) K := unpackMat11 pencilV
def E11_W : Matrix (Fin 11) (Fin 11) K := unpackMat11 pencilW

def E11_basis (m : Fin 3) : Matrix (Fin 11) (Fin 11) K :=
  match m.val with
  | 0 => E11_U
  | 1 => E11_V
  | _ => E11_W

def E11 (y : Fin 3 → K) : Matrix (Fin 11) (Fin 11) K :=
  fun i j => y 0 * E11_U i j + y 1 * E11_V i j + y 2 * E11_W i j

def dirBase (c : Fin 3) : Fin 11 → K :=
  fun e =>
    match e.val with
    | 0 => if c.val = 2 then 2 else 1
    | 1 => if c.val = 1 then 2 else 1
    | 9 | 10 => 0
    | _ => 1

def dirShift (j : Fin 3) : Fin 11 → K :=
  match j.val with
  | 0 => 0
  | 1 => ![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 2]
  | _ => ![0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 0]

def dir (a : Fin 9) : Fin 11 → K :=
  dirBase ⟨a.val / 3, by omega⟩ + dirShift ⟨a.val % 3, by omega⟩

theorem dir_ne_zero : ∀ (a : Fin 9) (e : Fin 9), dir a ⟨e.val, by omega⟩ ≠ 0 := by
  decide +kernel

theorem dir_col8 : ∀ a : Fin 9, dir a 8 = 1 := by
  decide +kernel

theorem dir_eq_unpack : ∀ (a : Fin 8) (e : Fin 11),
    dir ⟨a.val, by omega⟩ e = ((matCell (matRow directions a.val) e.val : ℕ) : K) := by
  decide +kernel

theorem dir_col10_of_mod1 : ∀ a : Fin 8, a.val % 3 = 1 → dir ⟨a.val, by omega⟩ 10 = 2 := by
  decide +kernel

theorem dir_col10_of_ne_mod1 : ∀ a : Fin 8, a.val % 3 ≠ 1 → dir ⟨a.val, by omega⟩ 10 = 0 := by
  decide +kernel

theorem dir_col9_of_mod2 : ∀ a : Fin 8, a.val % 3 = 2 → dir ⟨a.val, by omega⟩ 9 = 2 := by
  decide +kernel

theorem dir_col9_of_ne_mod2 : ∀ a : Fin 8, a.val % 3 ≠ 2 → dir ⟨a.val, by omega⟩ 9 = 0 := by
  decide +kernel

theorem E11_U_diag : ∀ i : Fin 11, E11_U i i = 0 := by decide +kernel
theorem E11_V_diag : ∀ i : Fin 11, E11_V i i = 0 := by decide +kernel
theorem E11_W_diag : ∀ i : Fin 11, E11_W i i = 0 := by decide +kernel
theorem E11_U_skew : ∀ i j : Fin 11, E11_U j i = -E11_U i j := by decide +kernel
theorem E11_V_skew : ∀ i j : Fin 11, E11_V j i = -E11_V i j := by decide +kernel
theorem E11_W_skew : ∀ i j : Fin 11, E11_W j i = -E11_W i j := by decide +kernel

theorem E11_diag (y : Fin 3 → K) (i : Fin 11) : E11 y i i = 0 := by
  simp only [E11, E11_U_diag, E11_V_diag, E11_W_diag, mul_zero, add_zero]

theorem E11_skew (y : Fin 3 → K) (i j : Fin 11) : E11 y j i = -E11 y i j := by
  unfold E11
  rw [E11_U_skew, E11_V_skew, E11_W_skew]
  ring

theorem E11_basis_diag (m : Fin 3) (i : Fin 11) : E11_basis m i i = 0 := by
  fin_cases m
  · exact E11_U_diag i
  · exact E11_V_diag i
  · exact E11_W_diag i

theorem E11_basis_skew (m : Fin 3) (i j : Fin 11) : E11_basis m j i = -E11_basis m i j := by
  fin_cases m
  · exact E11_U_skew i j
  · exact E11_V_skew i j
  · exact E11_W_skew i j

theorem E11_eq_sum_basis (y : Fin 3 → K) (i j : Fin 11) :
    E11 y i j = ∑ m : Fin 3, y m * E11_basis m i j := by
  rw [Fin.sum_univ_three]
  rfl

theorem E11_zero : E11 0 = 0 := by
  ext i j
  simp [E11]

theorem E11_smul (s : K) (y : Fin 3 → K) : E11 (s • y) = s • E11 y := by
  ext i j
  simp only [E11, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem skew_quad_zero (M : Matrix (Fin 11) (Fin 11) K)
    (hsk : ∀ i j, M j i = -M i j) (r : Fin 11 → K) :
    (∑ i : Fin 11, ∑ j : Fin 11, M i j * r i * r j) = 0 := by
  let S := ∑ i : Fin 11, ∑ j : Fin 11, M i j * r i * r j
  have hneg : S = -S := by
    calc S = ∑ j : Fin 11, ∑ i : Fin 11, M i j * r i * r j := Finset.sum_comm
      _ = ∑ j : Fin 11, ∑ i : Fin 11, -(M j i * r j * r i) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [hsk j i]
          ring
      _ = -S := by simp only [Finset.sum_neg_distrib]; rfl
  have h2 : (2 : K) * S = 0 := by
    have h1 : S + S = 0 := by
      calc S + S = S + -S := by conv_rhs => rw [← hneg]
        _ = 0 := add_neg_cancel S
    calc (2 : K) * S = S + S := by ring
      _ = 0 := h1
  exact (mul_eq_zero.mp h2).resolve_left (by decide)

theorem skew_dot_mulVec (M : Matrix (Fin 11) (Fin 11) K)
    (hsk : ∀ i j, M j i = -M i j) (u v : Fin 11 → K) :
    dotProduct u (M *ᵥ v) = -dotProduct (M *ᵥ u) v := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hsk j i]
  ring

theorem skew_self_dot_mulVec (M : Matrix (Fin 11) (Fin 11) K)
    (hsk : ∀ i j, M j i = -M i j) (v : Fin 11 → K) :
    dotProduct (M *ᵥ v) v = 0 := by
  have h := skew_quad_zero M hsk v
  rw [← h]
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def excRay : Fin 3 → K := ![1, 0, 0]

theorem ordZeroCol_lt : ∀ k : Fin 12, getRayE k.val < 8 := by decide +kernel

def ordZeroCol (k : Fin 12) : Fin 8 := ⟨getRayE k.val, ordZeroCol_lt k⟩

def ordRay (k : Fin 12) : Fin 3 → K :=
  ![((getRayU k.val : ℕ) : K), ((getRayV k.val : ℕ) : K), ((getRayW k.val : ℕ) : K)]

theorem ordZeroCol_list :
    List.ofFn (fun k : Fin 12 => (ordZeroCol k).val) = [0, 1, 2, 3, 0, 0, 1, 4, 5, 1, 6, 7] := by
  decide +kernel

theorem ordRay_u_zero : ∀ k : Fin 12, ordRay k 0 = 0 ↔ k.val < 4 := by decide +kernel

theorem E11_excRay : E11 excRay = E11_U := by
  ext i j
  simp [E11, excRay]

-- Complete 27-vector partition of Fin 3 -> K into 0, +-excRay, and +-ordRay k

abbrev NZK := {s : K // s ≠ 0}

def rayParamToVec : Unit ⊕ NZK ⊕ (Fin 12 × NZK) → (Fin 3 → K)
  | Sum.inl () => 0
  | Sum.inr (Sum.inl s) => s.1 • excRay
  | Sum.inr (Sum.inr ⟨k, s⟩) => s.1 • ordRay k

theorem rayParamToVec_inj : Function.Injective rayParamToVec := by decide +kernel

theorem rayParamToVec_surj : Function.Surjective rayParamToVec := by
  intro y
  have h : ∃ p : Unit ⊕ NZK ⊕ (Fin 12 × NZK), rayParamToVec p = y := by
    revert y
    decide +kernel
  exact h

noncomputable def vec3Equiv : (Unit ⊕ NZK ⊕ (Fin 12 × NZK)) ≃ (Fin 3 → K) :=
  Equiv.ofBijective rayParamToVec ⟨rayParamToVec_inj, rayParamToVec_surj⟩

theorem sum_vec3 {M : Type*} [AddCommMonoid M] (f : (Fin 3 → K) → M) :
    (∑ y : Fin 3 → K, f y) =
      f 0 + (∑ s : NZK, f (s.1 • excRay)) +
        ∑ k : Fin 12, ∑ s : NZK, f (s.1 • ordRay k) := by
  rw [← Equiv.sum_comp vec3Equiv]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, add_assoc]
  rfl

theorem card_nzk : Fintype.card NZK = 2 := by decide +kernel

theorem sum_nzk_const {M : Type*} [AddCommMonoid M] (c : M) :
    (∑ _ : NZK, c) = 2 • c := by
  rw [Finset.sum_const, Finset.card_univ, card_nzk]

-- Section 2: Bit-unpacking bridge for Lib01 matrix checks and kernel structure on all 27 vectors

theorem matCell_zero (j : ℕ) : matCell 0 j = 0 := by
  simp [matCell]

theorem matCell_shiftRight2 (x i : ℕ) :
    matCell (Nat.shiftRight x 2) i = matCell x (i + 1) := by
  unfold matCell
  change ((x >>> 2) >>> (2 * i)) &&& 3 = (x >>> (2 * (i + 1))) &&& 3
  rw [← Nat.shiftRight_add]
  have h : 2 + 2 * i = 2 * (i + 1) := by omega
  rw [h]

theorem vecDot_cast_K (x y n : ℕ) :
    ((vecDot x y n : ℕ) : K) =
      ∑ j : Fin n, ((matCell x j.val : ℕ) : K) * ((matCell y j.val : ℕ) : K) := by
  induction n generalizing x y with
  | zero => simp [vecDot]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    change (((x &&& 3) * (y &&& 3) + vecDot (Nat.shiftRight x 2) (Nat.shiftRight y 2) k : ℕ) : K) = _
    rw [Nat.cast_add, Nat.cast_mul, ih]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_succ, matCell_shiftRight2]

theorem testBit_lor_shiftLeft {a b s k : ℕ} (hb : b < 2 ^ s) :
    (Nat.lor (Nat.shiftLeft a s) b).testBit k =
      if k < s then b.testBit k else a.testBit (k - s) := by
  change ((a <<< s) ||| b).testBit k = _
  rw [Nat.testBit_lor, Nat.testBit_shiftLeft]
  by_cases hks : k < s
  · have hge : ¬(s ≤ k) := by omega
    simp [hks, hge]
  · have hle : s ≤ k := by omega
    have hbf : b.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hle))
    simp [hks, hle, hbf]

theorem evalPencilRowLoop_lt (u v w ru rv rw : ℕ) :
    ∀ n : ℕ, evalPencilRowLoop u v w ru rv rw n < 2 ^ (2 * n)
  | 0 => by simp [evalPencilRowLoop]
  | j + 1 => by
    unfold evalPencilRowLoop; dsimp only
    have ih := evalPencilRowLoop_lt u v w ru rv rw j
    have hc : (u * matCell ru j + v * matCell rv j + w * matCell rw j) % 3 < 4 :=
      lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have hsh : ((u * matCell ru j + v * matCell rv j + w * matCell rw j) % 3) <<< (2 * j) < 2 ^ (2 * (j + 1)) := by
      rw [Nat.shiftLeft_eq]
      calc _ * 2 ^ (2 * j) < 4 * 2 ^ (2 * j) := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 2 ^ (2 * (j + 1)) := by rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]; ring
    exact Nat.or_lt_two_pow hsh (lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega)))

theorem evalPencilRowLoop_testBit (u v w ru rv rw : ℕ) :
    ∀ (n j t : ℕ), j < n → t < 2 →
      (evalPencilRowLoop u v w ru rv rw n).testBit (2 * j + t) =
        ((u * matCell ru j + v * matCell rv j + w * matCell rw j) % 3).testBit t
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, t, hj, ht => by
    unfold evalPencilRowLoop; dsimp only
    change (Nat.lor (Nat.shiftLeft ((u * matCell ru k + v * matCell rv k + w * matCell rw k) % 3) (2 * k))
      (evalPencilRowLoop u v w ru rv rw k)).testBit (2 * j + t) = _
    rw [testBit_lor_shiftLeft (evalPencilRowLoop_lt u v w ru rv rw k)]
    by_cases hjk : j < k
    · rw [ite_eq_left (show 2 * j + t < 2 * k by omega)]
      exact evalPencilRowLoop_testBit u v w ru rv rw k j t hjk ht
    · have heq : j = k := by omega
      subst heq
      rw [ite_eq_right (show ¬(2 * j + t < 2 * j) by omega), show 2 * j + t - 2 * j = t by omega]

theorem matCell_evalPencilRowLoop (u v w ru rv rw n j : ℕ) (hj : j < n) :
    matCell (evalPencilRowLoop u v w ru rv rw n) j =
      (u * matCell ru j + v * matCell rv j + w * matCell rw j) % 3 := by
  apply Nat.eq_of_testBit_eq; intro t
  change (((evalPencilRowLoop u v w ru rv rw n) >>> (2 * j)) &&& (2 ^ 2 - 1)).testBit t = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases ht : t < 2
  · rw [decide_eq_true ht, Bool.and_true]
    exact evalPencilRowLoop_testBit u v w ru rv rw n j t hj ht
  · have hlt : (u * matCell ru j + v * matCell rv j + w * matCell rw j) % 3 < 2 ^ t :=
      lt_of_lt_of_le (lt_trans (Nat.mod_lt _ (by decide)) (by decide : 3 < 2 ^ 2))
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [decide_eq_false ht, Bool.and_false, Nat.testBit_lt_two_pow hlt]

theorem evalPencilLoop_lt (u v w : ℕ) :
    ∀ n : ℕ, evalPencilLoop u v w n < 2 ^ (24 * n)
  | 0 => by simp [evalPencilLoop]
  | i + 1 => by
    unfold evalPencilLoop; dsimp only
    have ih := evalPencilLoop_lt u v w i
    have hr := evalPencilRowLoop_lt u v w (matRow pencilU i) (matRow pencilV i) (matRow pencilW i) 11
    have hr24 : evalPencilRowLoop u v w (matRow pencilU i) (matRow pencilV i) (matRow pencilW i) 11 < 2 ^ 24 :=
      lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega))
    have hsh : (evalPencilRowLoop u v w (matRow pencilU i) (matRow pencilV i) (matRow pencilW i) 11) <<< (24 * i) <
        2 ^ (24 * (i + 1)) := by
      rw [Nat.shiftLeft_eq]
      calc _ * 2 ^ (24 * i) < 2 ^ 24 * 2 ^ (24 * i) := Nat.mul_lt_mul_of_pos_right hr24 (by positivity)
        _ = 2 ^ (24 * (i + 1)) := by rw [← pow_add]; congr 1; omega
    exact Nat.or_lt_two_pow hsh (lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega)))

theorem evalPencilLoop_testBit (u v w : ℕ) :
    ∀ (n i t : ℕ), i < n → t < 22 →
      (evalPencilLoop u v w n).testBit (24 * i + t) =
        (evalPencilRowLoop u v w (matRow pencilU i) (matRow pencilV i) (matRow pencilW i) 11).testBit t
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, t, hi, ht => by
    unfold evalPencilLoop; dsimp only
    change (Nat.lor (Nat.shiftLeft (evalPencilRowLoop u v w (matRow pencilU k) (matRow pencilV k) (matRow pencilW k) 11) (24 * k))
      (evalPencilLoop u v w k)).testBit (24 * i + t) = _
    rw [testBit_lor_shiftLeft (evalPencilLoop_lt u v w k)]
    by_cases hik : i < k
    · rw [ite_eq_left (show 24 * i + t < 24 * k by omega)]
      exact evalPencilLoop_testBit u v w k i t hik ht
    · have heq : i = k := by omega
      subst heq
      rw [ite_eq_right (show ¬(24 * i + t < 24 * i) by omega), show 24 * i + t - 24 * i = t by omega]

theorem matRow_evalPencil (u v w i : ℕ) (hi : i < 11) :
    matRow (evalPencil u v w) i =
      evalPencilRowLoop u v w (matRow pencilU i) (matRow pencilV i) (matRow pencilW i) 11 := by
  apply Nat.eq_of_testBit_eq; intro t
  change (((evalPencilLoop u v w 11) >>> (24 * i)) &&& (2 ^ 22 - 1)).testBit t = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases ht : t < 22
  · rw [decide_eq_true ht, Bool.and_true]
    exact evalPencilLoop_testBit u v w 11 i t hi ht
  · have hlt := evalPencilRowLoop_lt u v w (matRow pencilU i) (matRow pencilV i) (matRow pencilW i) 11
    have hlt2 : evalPencilRowLoop u v w (matRow pencilU i) (matRow pencilV i) (matRow pencilW i) 11 < 2 ^ t :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [decide_eq_false ht, Bool.and_false, Nat.testBit_lt_two_pow hlt2]

theorem evalPencil_unpack_entry (k : Fin 12) (i j : Fin 11) :
    unpackMat11 (evalPencil (getRayU k.val) (getRayV k.val) (getRayW k.val)) i j =
      E11 (ordRay k) i j := by
  unfold unpackMat11
  rw [matRow_evalPencil _ _ _ i.val i.isLt, matCell_evalPencilRowLoop _ _ _ _ _ _ 11 j.val j.isLt,
    ZMod.natCast_mod]
  simp only [Nat.cast_add, Nat.cast_mul, E11, ordRay, E11_U, E11_V, E11_W, unpackMat11]
  rfl

theorem evalPencil_unpack (k : Fin 12) :
    unpackMat11 (evalPencil (getRayU k.val) (getRayV k.val) (getRayW k.val)) = E11 (ordRay k) := by
  ext i j
  exact evalPencil_unpack_entry k i j

-- Exceptional ray kernel structure (rank 4, dim ker = 7, rows/cols 0, 1, 8 zero, coord 9 nonzero)

theorem E11_U_row_zero_0 : ∀ j : Fin 11, E11_U 0 j = 0 := by decide +kernel
theorem E11_U_row_zero_1 : ∀ j : Fin 11, E11_U 1 j = 0 := by decide +kernel
theorem E11_U_row_zero_8 : ∀ j : Fin 11, E11_U 8 j = 0 := by decide +kernel

theorem freeCol7_lt : ∀ m : Fin 7, freeCol7 m.val < 11 := by decide +kernel

def excFreeCol (j : Fin 7) : Fin 11 := ⟨freeCol7 j.val, freeCol7_lt j⟩

def excKerVec (j : Fin 7) : Fin 11 → K := unpackVec11 (matRow excKer7 j.val)

theorem excKerVec_mem : ∀ (j : Fin 7) (i : Fin 11), (E11_U *ᵥ excKerVec j) i = 0 := by
  decide +kernel

theorem excKerVec_free : ∀ (i j : Fin 7), excKerVec i (excFreeCol j) = if i = j then 1 else 0 := by
  decide +kernel

def excSub4Inv : Matrix (Fin 4) (Fin 4) K :=
  fun i j => ((matCell (matRow excInv4 i.val) j.val : ℕ) : K)

theorem excSub4_left_inv : ∀ (i j : Fin 4),
    (∑ m : Fin 4, excSub4Inv i m * E11_U ⟨m.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) =
      if i = j then 1 else 0 := by
  decide +kernel

theorem sum_fin11_expand (f : Fin 11 → K) :
    (∑ c : Fin 11, f c) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + 0)))))))))) = _
  ring

theorem E11_U_ker_eq_zero_of_free_zero (r : Fin 11 → K)
    (hr : E11_U *ᵥ r = 0) (hf : ∀ j : Fin 7, r (excFreeCol j) = 0) : r = 0 := by
  have hmid : ∀ j : Fin 4, r ⟨j.val + 2, by omega⟩ = 0 := by
    intro j
    have hrow (m : Fin 4) :
        (∑ l : Fin 4, E11_U ⟨m.val + 2, by omega⟩ ⟨l.val + 2, by omega⟩ * r ⟨l.val + 2, by omega⟩) = 0 := by
      have h0 : (∑ c : Fin 11, E11_U ⟨m.val + 2, by omega⟩ c * r c) = 0 :=
        congrFun hr ⟨m.val + 2, by omega⟩
      rw [sum_fin11_expand] at h0
      have hr0 : r 0 = 0 := hf 0
      have hr1 : r 1 = 0 := hf 1
      have hr6 : r 6 = 0 := hf 2
      have hr7 : r 7 = 0 := hf 3
      have hr8 : r 8 = 0 := hf 4
      have hr9 : r 9 = 0 := hf 5
      have hr10 : r 10 = 0 := hf 6
      rw [hr0, hr1, hr6, hr7, hr8, hr9, hr10] at h0
      rw [Fin.sum_univ_four]
      change E11_U ⟨m.val + 2, by omega⟩ 2 * r 2 + E11_U ⟨m.val + 2, by omega⟩ 3 * r 3 +
        E11_U ⟨m.val + 2, by omega⟩ 4 * r 4 + E11_U ⟨m.val + 2, by omega⟩ 5 * r 5 = 0
      linear_combination h0
    calc r ⟨j.val + 2, by omega⟩
        = ∑ l : Fin 4, (if j = l then (1 : K) else 0) * r ⟨l.val + 2, by omega⟩ := by simp
      _ = ∑ l : Fin 4, (∑ m : Fin 4, excSub4Inv j m * E11_U ⟨m.val + 2, by omega⟩ ⟨l.val + 2, by omega⟩) *
            r ⟨l.val + 2, by omega⟩ := by
          refine Finset.sum_congr rfl fun l _ => by rw [excSub4_left_inv]
      _ = ∑ m : Fin 4, excSub4Inv j m *
            (∑ l : Fin 4, E11_U ⟨m.val + 2, by omega⟩ ⟨l.val + 2, by omega⟩ * r ⟨l.val + 2, by omega⟩) := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by simp [hrow]
  ext c
  fin_cases c
  · exact hf 0
  · exact hf 1
  · exact hmid 0
  · exact hmid 1
  · exact hmid 2
  · exact hmid 3
  · exact hf 2
  · exact hf 3
  · exact hf 4
  · exact hf 5
  · exact hf 6

def E11_U_kerEquiv : {r : Fin 11 → K // E11_U *ᵥ r = 0} ≃ (Fin 7 → K) where
  toFun r j := r.1 (excFreeCol j)
  invFun v := ⟨fun c => ∑ j : Fin 7, v j * excKerVec j c, by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    calc (∑ c : Fin 11, E11_U i c * ∑ j : Fin 7, v j * excKerVec j c)
        = ∑ j : Fin 7, v j * ∑ c : Fin 11, E11_U i c * excKerVec j c := by
            simp only [Finset.mul_sum, mul_left_comm]
            exact Finset.sum_comm
      _ = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have h := excKerVec_mem j i
          change (∑ c : Fin 11, E11_U i c * excKerVec j c) = 0 at h
          rw [h, mul_zero]⟩
  left_inv r := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply E11_U_ker_eq_zero_of_free_zero
    · rw [Matrix.mulVec_sub, r.2, sub_zero]
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      calc (∑ c : Fin 11, E11_U i c * ∑ j : Fin 7, r.1 (excFreeCol j) * excKerVec j c)
          = ∑ j : Fin 7, r.1 (excFreeCol j) * ∑ c : Fin 11, E11_U i c * excKerVec j c := by
              simp only [Finset.mul_sum, mul_left_comm]
              exact Finset.sum_comm
        _ = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have h := excKerVec_mem j i
            change (∑ c : Fin 11, E11_U i c * excKerVec j c) = 0 at h
            rw [h, mul_zero]
    · intro j
      simp only [Pi.sub_apply]
      have hs : (∑ l : Fin 7, r.1 (excFreeCol l) * excKerVec l (excFreeCol j)) = r.1 (excFreeCol j) := by
        simp [excKerVec_free]
      rw [hs, sub_self]
  right_inv v := by
    ext j
    simp [excKerVec_free]

theorem card_ker_E11_U : Nat.card {r : Fin 11 → K // E11_U *ᵥ r = 0} = 3 ^ 7 := by
  rw [Nat.card_congr E11_U_kerEquiv, Nat.card_pi]
  simp

theorem E11_U_ker_coord9 : ∃ r : Fin 11 → K,
    E11_U *ᵥ r = 0 ∧ r 0 = 0 ∧ r 1 = 0 ∧ r 8 = 0 ∧ r 9 = 1 := by
  refine ⟨excKerVec 5, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; exact excKerVec_mem 5 i
  · exact excKerVec_free 5 0
  · exact excKerVec_free 5 1
  · exact excKerVec_free 5 4
  · exact excKerVec_free 5 5

-- Preimage vectors for dirShift under E11_U and projection inverse for dirBase on cols {0,1,8}

def excShiftPre (j : Fin 3) : Fin 11 → K :=
  match j.val with
  | 0 => 0
  | 1 => -unpackVec11 (matRow excPreH 0)
  | _ => -unpackVec11 (matRow excPreH 1)

theorem E11_U_mulVec_shiftPre : ∀ (j : Fin 3) (i : Fin 11),
    (E11_U *ᵥ excShiftPre j) i = dirShift j i := by decide +kernel

theorem dirShift_dot_shiftPre : ∀ (j l : Fin 3),
    dotProduct (dirShift j) (excShiftPre l) = 0 := by decide +kernel

def baseProjColFin (j : Fin 3) : Fin 11 :=
  match j.val with
  | 0 => 0
  | 1 => 1
  | _ => 8

theorem dir_baseProj_eq : ∀ (a : Fin 8) (m : Fin 3),
    dir ⟨a.val, by omega⟩ (baseProjColFin m) = dirBase ⟨a.val / 3, by omega⟩ (baseProjColFin m) := by
  decide +kernel

def baseProjInvMat : Matrix (Fin 3) (Fin 3) K :=
  fun i j => ((matCell (matRow baseDirProjInv i.val) j.val : ℕ) : K)

theorem baseProj_right_inv : ∀ (i j : Fin 3),
    (∑ m : Fin 3, dirBase i (baseProjColFin m) * baseProjInvMat m j) =
      if i = j then 1 else 0 := by decide +kernel

theorem baseProj_left_inv : ∀ (i j : Fin 3),
    (∑ m : Fin 3, baseProjInvMat i m * dirBase m (baseProjColFin j)) =
      if i = j then 1 else 0 := by decide +kernel

theorem mulVec_single_one_apply (M : Matrix (Fin 11) (Fin 11) K) (c i : Fin 11) :
    (M *ᵥ Pi.single c (1 : K)) i = M i c := by
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem E11_U_col_baseProj_zero (m : Fin 3) :
    E11_U *ᵥ (Pi.single (baseProjColFin m) (1 : K)) = 0 := by
  ext i
  rw [mulVec_single_one_apply, E11_U_skew]
  fin_cases m
  · simp [baseProjColFin, E11_U_row_zero_0]
  · simp [baseProjColFin, E11_U_row_zero_1]
  · simp [baseProjColFin, E11_U_row_zero_8]

-- Ordinary rays: unpack Lib01.form_ray0..11 cleanly

def rayInvPacked (k : Fin 12) : ℕ :=
  match k.val with
  | 0 => rayInv0 | 1 => rayInv1 | 2 => rayInv2 | 3 => rayInv3
  | 4 => rayInv4 | 5 => rayInv5 | 6 => rayInv6 | 7 => rayInv7
  | 8 => rayInv8 | 9 => rayInv9 | 10 => rayInv10 | _ => rayInv11

def raySolPacked (k : Fin 12) : ℕ :=
  match k.val with
  | 0 => raySol0 | 1 => raySol1 | 2 => raySol2 | 3 => raySol3
  | 4 => raySol4 | 5 => raySol5 | 6 => raySol6 | 7 => raySol7
  | 8 => raySol8 | 9 => raySol9 | 10 => raySol10 | _ => raySol11

def rayPairPacked (k : Fin 12) : ℕ :=
  match k.val with
  | 0 => rayPair0 | 1 => rayPair1 | 2 => rayPair2 | 3 => rayPair3
  | 4 => rayPair4 | 5 => rayPair5 | 6 => rayPair6 | 7 => rayPair7
  | 8 => rayPair8 | 9 => rayPair9 | 10 => rayPair10 | _ => rayPair11

theorem form_ray_all (k : Fin 12) :
    formValid directions triangles (getRayE k.val)
      (evalPencil (getRayU k.val) (getRayV k.val) (getRayW k.val))
      (rayInvPacked k) (raySolPacked k) (rayPairPacked k) (getRayFlags k.val) = true := by
  fin_cases k
  · exact form_ray0
  · exact form_ray1
  · exact form_ray2
  · exact form_ray3
  · exact form_ray4
  · exact form_ray5
  · exact form_ray6
  · exact form_ray7
  · exact form_ray8
  · exact form_ray9
  · exact form_ray10
  · exact form_ray11

theorem invOK_spec {e a b n : ℕ} (h : invOK e a b n = true) :
    ∀ m < n,
      vecDot (matRow b (m / 11)) (matRow a (m % 11)) 11 % 3 =
        if m / 11 = m % 11 ∧ m / 11 ≠ e then 2 else 0 := by
  induction n with
  | zero => intro m hm; omega
  | succ k ih =>
    simp only [invOK, Bool.and_eq_true] at h
    intro m hm
    by_cases hmk : m = k
    · subst hmk
      have h1 := Nat.eq_of_beq_eq_true h.1
      change vecDot (matRow b (m / 11)) (matRow a (m % 11)) 11 % 3 =
        if (m / 11).beq (m % 11) = true ∧ (!(m / 11).beq e) = true then 2 else 0 at h1
      rw [h1]
      by_cases hij : m / 11 = m % 11 <;> by_cases hie : m / 11 = e <;> simp_all
    · exact ih h.2 m (by omega)

theorem imageOK_spec {e a d u n : ℕ} (h : imageOK e a d u n = true) :
    ∀ m < n,
      matCell (matRow u (m / 11)) e = 0 ∧
      (vecDot (matRow u (m / 11)) (matRow a (m % 11)) 11 +
        if m % 11 = e then 0
        else matCell (matRow d (m / 11)) e * matCell (matRow d (m / 11)) (m % 11)) % 3 = 0 := by
  induction n with
  | zero => intro m hm; omega
  | succ k ih =>
    simp only [imageOK, Bool.and_eq_true] at h
    intro m hm
    by_cases hmk : m = k
    · subst hmk
      have hc := Nat.eq_of_beq_eq_true h.1.1.2
      have hd := Nat.eq_of_beq_eq_true h.1.2
      refine ⟨hc, ?_⟩
      change (vecDot (matRow u (m / 11)) (matRow a (m % 11)) 11 +
        if (m % 11).beq e = true then 0 else matCell (matRow d (m / 11)) e * matCell (matRow d (m / 11)) (m % 11)) % 3 = 0 at hd
      by_cases hje : m % 11 = e <;> simpa [hje] using hd
    · exact ih h.2 m (by omega)

theorem formOK_spec {e d u t n : ℕ} (h : formOK e d u t n = true) :
    ∀ m < n,
      (vecDot (matRow u (m / 8)) (matRow d (m % 8)) 11 * matCell (matRow d (m % 8)) e) % 3 =
        matCell t m := by
  induction n with
  | zero => intro m hm; omega
  | succ k ih =>
    simp only [formOK, Bool.and_eq_true] at h
    intro m hm
    by_cases hmk : m = k
    · subst hmk
      exact Nat.eq_of_beq_eq_true h.1
    · exact ih h.2 m (by omega)

theorem bitsOK_spec {z t flags n : ℕ} (h : bitsOK z t flags n = true) :
    ∀ hIdx < n,
      let slot := Nat.shiftRight z (9 * hIdx)
      let i := Nat.land slot 7
      let j := Nat.land (Nat.shiftRight slot 3) 7
      let l := Nat.land (Nat.shiftRight slot 6) 7
      let s := triangle t i j + triangle t j l + triangle t l i
      (if s % 3 = 0 then 0 else 1) = Nat.land (Nat.shiftRight flags hIdx) 1 := by
  induction n generalizing z flags with
  | zero => intro hIdx hh; omega
  | succ k ih =>
    simp only [bitsOK, Bool.and_eq_true] at h
    intro hIdx hh
    cases hIdx with
    | zero =>
      have h1 := Nat.eq_of_beq_eq_true h.1
      change (if (triangle t (Nat.land z 7) (Nat.land (Nat.shiftRight z 3) 7) +
        triangle t (Nat.land (Nat.shiftRight z 3) 7) (Nat.land (Nat.shiftRight z 6) 7) +
        triangle t (Nat.land (Nat.shiftRight z 6) 7) (Nat.land z 7)) % 3 == 0 then 0 else 1) =
        Nat.land flags 1 at h1
      simpa using h1
    | succ r =>
      have h2 := ih h.2 r (by omega)
      have hsh1 : Nat.shiftRight (Nat.shiftRight z 9) (9 * r) = Nat.shiftRight z (9 * (r + 1)) := by
        change (z >>> 9) >>> (9 * r) = z >>> (9 * (r + 1))
        rw [← Nat.shiftRight_add]
        have heq : 9 + 9 * r = 9 * (r + 1) := by omega
        rw [heq]
      have hsh2 : Nat.shiftRight (Nat.shiftRight flags 1) r = Nat.shiftRight flags (r + 1) := by
        change (flags >>> 1) >>> r = flags >>> (r + 1)
        rw [← Nat.shiftRight_add]
        have heq : 1 + r = r + 1 := by omega
        rw [heq]
      simpa only [hsh1, hsh2] using h2

def ordInvMat (k : Fin 12) : Matrix (Fin 11) (Fin 11) K := unpackMat11 (rayInvPacked k)
def ordSolVec (k : Fin 12) (i : Fin 8) : Fin 11 → K := unpackVec11 (matRow (raySolPacked k) i.val)
def ordPairMat (k : Fin 12) (i j : Fin 8) : K := ((triangle (rayPairPacked k) i.val j.val : ℕ) : K)

def normDir (e : Fin 8) (i : Fin 8) : Fin 11 → K :=
  dir ⟨i.val, by omega⟩ ⟨e.val, by omega⟩ • dir ⟨i.val, by omega⟩

theorem normDir_at_e (e i : Fin 8) : normDir e i ⟨e.val, by omega⟩ = 1 := by
  have hne : dir ⟨i.val, by omega⟩ ⟨e.val, by omega⟩ ≠ 0 :=
    dir_ne_zero ⟨i.val, by omega⟩ ⟨e.val, by omega⟩
  simp only [normDir, Pi.smul_apply, smul_eq_mul]
  generalize hx : dir ⟨i.val, by omega⟩ ⟨e.val, by omega⟩ = x at hne ⊢
  fin_cases x
  · exact absurd rfl hne
  · rfl
  · rfl

theorem E11_ord_row_zero (k : Fin 12) (j : Fin 11) :
    E11 (ordRay k) ⟨(ordZeroCol k).val, by omega⟩ j = 0 := by
  have hf := form_ray_all k
  simp only [formValid, Bool.and_eq_true] at hf
  have hrow := Nat.eq_of_beq_eq_true hf.1.1.1.1
  rw [← evalPencil_unpack k]
  unfold unpackMat11
  change ((matCell (matRow (evalPencil (getRayU k.val) (getRayV k.val) (getRayW k.val)) (getRayE k.val)) j.val : ℕ) : K) = 0
  rw [hrow, matCell_zero]
  rfl

theorem E11_ord_left_inv (k : Fin 12) (i j : Fin 11) :
    (ordInvMat k * E11 (ordRay k)) i j =
      if i = j ∧ i.val ≠ (ordZeroCol k).val then 1 else 0 := by
  have hf := form_ray_all k
  simp only [formValid, Bool.and_eq_true] at hf
  have hinv := invOK_spec hf.1.1.1.2 (11 * i.val + j.val) (by omega)
  have hdiv : (11 * i.val + j.val) / 11 = i.val := by omega
  have hmod : (11 * i.val + j.val) % 11 = j.val := by omega
  rw [hdiv, hmod] at hinv
  have hdot := vecDot_cast_K (matRow (rayInvPacked k) i.val)
    (matRow (evalPencil (getRayU k.val) (getRayV k.val) (getRayW k.val)) j.val) 11
  have hcast : ((vecDot (matRow (rayInvPacked k) i.val)
      (matRow (evalPencil (getRayU k.val) (getRayV k.val) (getRayW k.val)) j.val) 11 : ℕ) : K) =
      if i = j ∧ i.val ≠ (ordZeroCol k).val then (2 : K) else 0 := by
    have hmodK : ((vecDot (matRow (rayInvPacked k) i.val)
        (matRow (evalPencil (getRayU k.val) (getRayV k.val) (getRayW k.val)) j.val) 11 % 3 : ℕ) : K) =
        ((vecDot (matRow (rayInvPacked k) i.val)
        (matRow (evalPencil (getRayU k.val) (getRayV k.val) (getRayW k.val)) j.val) 11 : ℕ) : K) := by
      rw [ZMod.natCast_mod]
    rw [← hmodK, hinv]
    change ((if i.val = j.val ∧ i.val ≠ (ordZeroCol k).val then 2 else 0 : ℕ) : K) = _
    by_cases hij : i = j <;> by_cases hie : i.val = (ordZeroCol k).val
    · simp [hij]
    · simp [hij]
    · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hv]
    · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hv]
  have hmul : (ordInvMat k * E11 (ordRay k)) i j =
      -∑ l : Fin 11, ((matCell (matRow (rayInvPacked k) i.val) l.val : ℕ) : K) *
        ((matCell (matRow (evalPencil (getRayU k.val) (getRayV k.val) (getRayW k.val)) j.val) l.val : ℕ) : K) := by
    simp only [Matrix.mul_apply, ordInvMat, ← evalPencil_unpack k, unpackMat11, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsk := E11_skew (ordRay k) j l
    rw [← evalPencil_unpack k] at hsk
    unfold unpackMat11 at hsk
    rw [hsk]
    ring
  rw [hmul, ← hdot, hcast]
  split_ifs <;> decide

theorem E11_ord_ker_eq_span (k : Fin 12) (r : Fin 11 → K) :
    E11 (ordRay k) *ᵥ r = 0 ↔
      r = r ⟨(ordZeroCol k).val, by omega⟩ • Pi.single (⟨(ordZeroCol k).val, by omega⟩ : Fin 11) (1 : K) := by
  let e : Fin 11 := ⟨(ordZeroCol k).val, by omega⟩
  constructor
  · intro hr
    ext i
    have hmul : ((ordInvMat k * E11 (ordRay k)) *ᵥ r) i = 0 := by
      rw [← Matrix.mulVec_mulVec, hr, Matrix.mulVec_zero]
      rfl
    have hsum : ((ordInvMat k * E11 (ordRay k)) *ᵥ r) i =
        if i.val ≠ (ordZeroCol k).val then r i else 0 := by
      simp only [Matrix.mulVec, dotProduct, E11_ord_left_inv]
      by_cases hie : i.val = (ordZeroCol k).val
      · simp [hie]
      · simp [hie]
    by_cases hi : i = e
    · rw [hi]; simp [e]
    · have hne : i.val ≠ (ordZeroCol k).val := fun h => hi (Fin.ext h)
      rw [hsum, ite_eq_left hne] at hmul
      simp [hi, e, hmul]
  · intro hr
    rw [hr, Matrix.mulVec_smul]
    ext i
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mulVec_single_one_apply]
    rw [E11_skew (ordRay k) e i, E11_ord_row_zero k i, neg_zero, mul_zero]

def E11_ord_kerEquiv (k : Fin 12) : {r : Fin 11 → K // E11 (ordRay k) *ᵥ r = 0} ≃ K where
  toFun r := r.1 ⟨(ordZeroCol k).val, by omega⟩
  invFun c := ⟨c • Pi.single (⟨(ordZeroCol k).val, by omega⟩ : Fin 11) (1 : K), by
    rw [E11_ord_ker_eq_span]
    simp⟩
  left_inv r := by
    apply Subtype.ext
    exact ((E11_ord_ker_eq_span k r.1).mp r.2).symm
  right_inv c := by simp

theorem card_ker_E11_ord (k : Fin 12) :
    Nat.card {r : Fin 11 → K // E11 (ordRay k) *ᵥ r = 0} = 3 := by
  rw [Nat.card_congr (E11_ord_kerEquiv k), Nat.card_zmod]

theorem E11_ord_im_of_zero (k : Fin 12) (v : Fin 11 → K)
    (hv : v ⟨(ordZeroCol k).val, by omega⟩ = 0) :
    ∃ r : Fin 11 → K, E11 (ordRay k) *ᵥ r = v := by
  refine ⟨-(ordInvMat k)ᵀ *ᵥ v, ?_⟩
  ext i
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply]
  have hentry (j : Fin 11) :
      (∑ l : Fin 11, E11 (ordRay k) i l * -(ordInvMat k j l)) =
        if j = i ∧ j.val ≠ (ordZeroCol k).val then 1 else 0 := by
    have hli := E11_ord_left_inv k j i
    simp only [Matrix.mul_apply] at hli
    rw [← hli]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [E11_skew (ordRay k) i l]
    ring
  simp_rw [hentry]
  by_cases hi : i.val = (ordZeroCol k).val
  · have heq : i = ⟨(ordZeroCol k).val, by omega⟩ := Fin.ext hi
    rw [heq, hv]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h
    · exact absurd (congrArg Fin.val h.1) h.2
    · exact zero_mul _
  · rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem ordSolVec_at_e (k : Fin 12) (i : Fin 8) :
    ordSolVec k i ⟨(ordZeroCol k).val, by omega⟩ = 0 := by
  have hf := form_ray_all k
  simp only [formValid, Bool.and_eq_true] at hf
  have him := imageOK_spec hf.1.1.2 (11 * i.val) (by omega)
  have hdiv : 11 * i.val / 11 = i.val := by omega
  rw [hdiv] at him
  unfold ordSolVec unpackVec11
  change ((matCell (matRow (raySolPacked k) i.val) (getRayE k.val) : ℕ) : K) = 0
  rw [him.1]
  rfl

theorem E11_ord_mulVec_sol (k : Fin 12) (i : Fin 8) :
    E11 (ordRay k) *ᵥ ordSolVec k i =
      Pi.single (⟨(ordZeroCol k).val, by omega⟩ : Fin 11) (1 : K) - normDir (ordZeroCol k) i := by
  have hf := form_ray_all k
  simp only [formValid, Bool.and_eq_true] at hf
  ext j
  have him := imageOK_spec hf.1.1.2 (11 * i.val + j.val) (by omega)
  have hdiv : (11 * i.val + j.val) / 11 = i.val := by omega
  have hmod : (11 * i.val + j.val) % 11 = j.val := by omega
  rw [hdiv, hmod] at him
  have hdot := vecDot_cast_K (matRow (raySolPacked k) i.val)
    (matRow (evalPencil (getRayU k.val) (getRayV k.val) (getRayW k.val)) j.val) 11
  have hcast0 : (((vecDot (matRow (raySolPacked k) i.val)
      (matRow (evalPencil (getRayU k.val) (getRayV k.val) (getRayW k.val)) j.val) 11 +
      if j.val = getRayE k.val then 0
      else matCell (matRow directions i.val) (getRayE k.val) *
        matCell (matRow directions i.val) j.val) : ℕ) : K) = 0 := by
    rw [← ZMod.natCast_mod, him.2]
    rfl
  rw [Nat.cast_add, hdot] at hcast0
  have hmul : (E11 (ordRay k) *ᵥ ordSolVec k i) j =
      ∑ l : Fin 11, ((matCell (matRow (raySolPacked k) i.val) l.val : ℕ) : K) *
        ((matCell (matRow (evalPencil (getRayU k.val) (getRayV k.val) (getRayW k.val)) j.val) l.val : ℕ) : K) := by
    simp only [Matrix.mulVec, dotProduct, ← evalPencil_unpack k, unpackMat11, ordSolVec, unpackVec11]
    refine Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [hmul]
  have hdir1 := dir_eq_unpack i ⟨(ordZeroCol k).val, by omega⟩
  have hdir2 := dir_eq_unpack i j
  by_cases hje : j = ⟨(ordZeroCol k).val, by omega⟩
  · rw [hje] at hcast0 ⊢
    simp only [ordZeroCol, ↓reduceIte, Nat.cast_zero, add_zero] at hcast0
    simp only [Pi.sub_apply, Pi.single_eq_same, normDir_at_e, sub_self]
    exact hcast0
  · have hnev : j.val ≠ getRayE k.val := fun h => hje (Fin.ext h)
    simp only [hnev, ↓reduceIte, Nat.cast_mul] at hcast0
    have hnorm : normDir (ordZeroCol k) i j =
        ((matCell (matRow directions i.val) (getRayE k.val) : ℕ) : K) *
        ((matCell (matRow directions i.val) j.val : ℕ) : K) := by
      simp only [normDir, Pi.smul_apply, smul_eq_mul]
      rw [hdir1, hdir2]
      rfl
    simp only [Pi.sub_apply, Pi.single_eq_of_ne hje, zero_sub, hnorm]
    exact eq_neg_of_add_eq_zero_left hcast0

theorem ordPairMat_eq_dot (k : Fin 12) (i j : Fin 8) :
    ordPairMat k i j = dotProduct (ordSolVec k i) (normDir (ordZeroCol k) j) := by
  have hf := form_ray_all k
  simp only [formValid, Bool.and_eq_true] at hf
  have hfm := formOK_spec hf.1.2 (8 * i.val + j.val) (by omega)
  have hdiv : (8 * i.val + j.val) / 8 = i.val := by omega
  have hmod : (8 * i.val + j.val) % 8 = j.val := by omega
  rw [hdiv, hmod] at hfm
  unfold ordPairMat triangle
  have hcast : ((matCell (rayPairPacked k) (8 * i.val + j.val) : ℕ) : K) =
      ((vecDot (matRow (raySolPacked k) i.val) (matRow directions j.val) 11 : ℕ) : K) *
        ((matCell (matRow directions j.val) (getRayE k.val) : ℕ) : K) := by
    rw [← hfm, ZMod.natCast_mod, Nat.cast_mul]
  change ((matCell (rayPairPacked k) (8 * i.val + j.val) : ℕ) : K) = _
  rw [hcast, vecDot_cast_K]
  simp only [dotProduct, ordSolVec, unpackVec11, normDir, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dir_eq_unpack j ⟨(ordZeroCol k).val, by omega⟩, dir_eq_unpack j l]
  change _ * _ * ((matCell (matRow directions j.val) (getRayE k.val) : ℕ) : K) =
    _ * (((matCell (matRow directions j.val) (getRayE k.val) : ℕ) : K) * _)
  ring

theorem ordPairMat_skew (k : Fin 12) (i j : Fin 8) :
    ordPairMat k j i = -ordPairMat k i j := by
  rw [ordPairMat_eq_dot, ordPairMat_eq_dot]
  have hsub (a b : Fin 8) :
      dotProduct (ordSolVec k a) (normDir (ordZeroCol k) b) =
        -dotProduct (ordSolVec k a) (E11 (ordRay k) *ᵥ ordSolVec k b) := by
    rw [E11_ord_mulVec_sol, dotProduct_sub, dotProduct_single, mul_one, ordSolVec_at_e, zero_sub, neg_neg]
  rw [hsub j i, hsub i j, skew_dot_mulVec (E11 (ordRay k)) (E11_skew (ordRay k)), dotProduct_comm]

theorem ordPairMat_diag (k : Fin 12) (i : Fin 8) : ordPairMat k i i = 0 := by
  have h := ordPairMat_skew k i i
  have h2 : (2 : K) * ordPairMat k i i = 0 := by
    calc (2 : K) * ordPairMat k i i = ordPairMat k i i + ordPairMat k i i := by ring
      _ = ordPairMat k i i + -ordPairMat k i i := by conv_rhs => rw [← h]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by decide)

theorem land_7_lt_8 (n : ℕ) : Nat.land n 7 < 8 := by
  change n &&& (2 ^ 3 - 1) < 2 ^ 3
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

def triA (hIdx : ℕ) : Fin 8 := ⟨Nat.land (Nat.shiftRight triangles (9 * hIdx)) 7, land_7_lt_8 _⟩
def triB (hIdx : ℕ) : Fin 8 := ⟨Nat.land (Nat.shiftRight (Nat.shiftRight triangles (9 * hIdx)) 3) 7, land_7_lt_8 _⟩
def triC (hIdx : ℕ) : Fin 8 := ⟨Nat.land (Nat.shiftRight (Nat.shiftRight triangles (9 * hIdx)) 6) 7, land_7_lt_8 _⟩

theorem ordRay_flags_spec (k : Fin 12) (hIdx : ℕ) (hh : hIdx < 20) :
    Nat.land (Nat.shiftRight (getRayFlags k.val) hIdx) 1 =
      if ordPairMat k (triA hIdx) (triB hIdx) + ordPairMat k (triB hIdx) (triC hIdx) +
         ordPairMat k (triC hIdx) (triA hIdx) = 0 then 0 else 1 := by
  have hf := form_ray_all k
  simp only [formValid, Bool.and_eq_true] at hf
  have hb := bitsOK_spec hf.2 hIdx hh
  dsimp only at hb
  rw [← hb]
  have heq : (ordPairMat k (triA hIdx) (triB hIdx) + ordPairMat k (triB hIdx) (triC hIdx) +
        ordPairMat k (triC hIdx) (triA hIdx) = 0) ↔
      (triangle (rayPairPacked k) (triA hIdx).val (triB hIdx).val +
        triangle (rayPairPacked k) (triB hIdx).val (triC hIdx).val +
        triangle (rayPairPacked k) (triC hIdx).val (triA hIdx).val) % 3 = 0 := by
    unfold ordPairMat
    rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_iff_mod_eq_zero
  change (if (triangle (rayPairPacked k) (triA hIdx).val (triB hIdx).val +
      triangle (rayPairPacked k) (triB hIdx).val (triC hIdx).val +
      triangle (rayPairPacked k) (triC hIdx).val (triA hIdx).val) % 3 = 0 then 0 else 1) = _
  by_cases hz : (ordPairMat k (triA hIdx) (triB hIdx) + ordPairMat k (triB hIdx) (triC hIdx) +
      ordPairMat k (triC hIdx) (triA hIdx) = 0)
  · rw [ite_eq_left hz, ite_eq_left (heq.mp hz)]
  · rw [ite_eq_right hz, ite_eq_right (fun h => hz (heq.mpr h))]

-- Section 3: Bordered Drop-Support Kernel & Subset Loss Dictionary Bridge

section BorderedRank
open scoped Classical

def validDirSet (S : Finset (Fin 8)) : Prop :=
  1 ≤ S.card ∧ S.card ≤ 4 ∧
  (S.filter (fun s => s.val % 3 = 1)).card ≤ 1 ∧
  (S.filter (fun s => s.val % 3 = 2)).card ≤ 1

def colorCount (S : Finset (Fin 8)) : ℕ :=
  (S.image (fun s : Fin 8 => s.val / 3)).card

def borderKer (S : Finset (Fin 8)) (y : Fin 3 → K) : Type :=
  {p : (S → K) × (Fin 11 → K) //
    (∀ s : S, dotProduct (dir ⟨s.1.val, by omega⟩) p.2 = 0) ∧
    E11 y *ᵥ p.2 = fun e => ∑ s : S, p.1 s * dir ⟨s.1.val, by omega⟩ e}

theorem card_fiber_of_surj {V U : Type*} [AddCommGroup V] [Module K V] [Finite V]
    [AddCommGroup U] [Module K U] [Finite U]
    (f : V →ₗ[K] U) (hf : Function.Surjective f) (b : U) :
    Nat.card {v : V // f v = b} * Nat.card U = Nat.card V := by
  obtain ⟨v0, hv0⟩ := hf b
  let e : {v : V // f v = b} ≃ LinearMap.ker f :=
    { toFun := fun v => ⟨v.1 - v0, by rw [LinearMap.mem_ker, map_sub, v.2, hv0, sub_self]⟩
      invFun := fun w => ⟨w.1 + v0, by rw [map_add, LinearMap.mem_ker.mp w.2, zero_add, hv0]⟩
      left_inv := fun v => Subtype.ext (sub_add_cancel v.1 v0)
      right_inv := fun w => Subtype.ext (add_sub_cancel_right w.1 v0) }
  rw [Nat.card_congr e]
  have hq : Nat.card U = Nat.card (V ⧸ LinearMap.ker f) :=
    (Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv).symm
  rw [hq]
  have hmul := AddSubgroup.card_mul_index (LinearMap.ker f).toAddSubgroup
  rw [AddSubgroup.index_eq_card] at hmul
  exact hmul

-- (A) y = 0: borderKer S 0 has cardinality 3 ^ (11 - S.card), i.e., p_0(S) = S.card

theorem dir_lin_indep_of_valid {S : Finset (Fin 8)} (hS : validDirSet S)
    (β : S → K) (h0 : ∀ e : Fin 11, (∑ s : S, β s * dir ⟨s.1.val, by omega⟩ e) = 0) :
    β = 0 := by
  have h1_zero : ∀ s : S, s.1.val % 3 = 1 → β s = 0 := by
    intro s hs
    have h10 := h0 10
    have hterm : ∀ t : S, t ≠ s → β t * dir ⟨t.1.val, by omega⟩ 10 = 0 := by
      intro t hts
      have hne : t.1.val % 3 ≠ 1 := by
        intro ht1
        have hmem1 : s.1 ∈ S.filter (fun x => x.val % 3 = 1) := Finset.mem_filter.mpr ⟨s.2, hs⟩
        have hmem2 : t.1 ∈ S.filter (fun x => x.val % 3 = 1) := Finset.mem_filter.mpr ⟨t.2, ht1⟩
        exact hts (Subtype.ext (Finset.card_le_one.mp hS.2.2.1 t.1 hmem2 s.1 hmem1))
      rw [dir_col10_of_ne_mod1 t.1 hne, mul_zero]
    rw [Finset.sum_eq_single s (fun t _ hts => hterm t hts) (fun h => absurd (Finset.mem_univ s) h)] at h10
    rw [dir_col10_of_mod1 s.1 hs] at h10
    exact (mul_eq_zero.mp h10).resolve_right (by decide)
  have h2_zero : ∀ s : S, s.1.val % 3 = 2 → β s = 0 := by
    intro s hs
    have h9 := h0 9
    have hterm : ∀ t : S, t ≠ s → β t * dir ⟨t.1.val, by omega⟩ 9 = 0 := by
      intro t hts
      have hne : t.1.val % 3 ≠ 2 := by
        intro ht2
        have hmem1 : s.1 ∈ S.filter (fun x => x.val % 3 = 2) := Finset.mem_filter.mpr ⟨s.2, hs⟩
        have hmem2 : t.1 ∈ S.filter (fun x => x.val % 3 = 2) := Finset.mem_filter.mpr ⟨t.2, ht2⟩
        exact hts (Subtype.ext (Finset.card_le_one.mp hS.2.2.2 t.1 hmem2 s.1 hmem1))
      rw [dir_col9_of_ne_mod2 t.1 hne, mul_zero]
    rw [Finset.sum_eq_single s (fun t _ hts => hterm t hts) (fun h => absurd (Finset.mem_univ s) h)] at h9
    rw [dir_col9_of_mod2 s.1 hs] at h9
    exact (mul_eq_zero.mp h9).resolve_right (by decide)
  ext s
  by_cases hs1 : s.1.val % 3 = 1
  · exact h1_zero s hs1
  by_cases hs2 : s.1.val % 3 = 2
  · exact h2_zero s hs2
  have hs0 : s.1.val % 3 = 0 := by omega
  let col : Fin 3 := ⟨s.1.val / 3, by omega⟩
  have hcol_sum (m : Fin 3) :
      (∑ c : Fin 3, (∑ t : S, if t.1.val / 3 = c.val then β t else 0) * dirBase c (baseProjColFin m)) = 0 := by
    have hm := h0 (baseProjColFin m)
    calc (∑ c : Fin 3, (∑ t : S, if t.1.val / 3 = c.val then β t else 0) * dirBase c (baseProjColFin m))
        = ∑ t : S, ∑ c : Fin 3, (if t.1.val / 3 = c.val then β t else 0) * dirBase c (baseProjColFin m) := by
            simp only [Finset.sum_mul]; exact Finset.sum_comm
      _ = ∑ t : S, β t * dirBase ⟨t.1.val / 3, by omega⟩ (baseProjColFin m) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_eq_single (⟨t.1.val / 3, by omega⟩ : Fin 3)]
            · simp
            · intro c _ hc
              have hne : t.1.val / 3 ≠ c.val := fun h => hc (Fin.ext h).symm
              rw [ite_eq_right hne, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ t : S, β t * dir ⟨t.1.val, by omega⟩ (baseProjColFin m) := by
            refine Finset.sum_congr rfl fun t _ => by rw [dir_baseProj_eq]
      _ = 0 := hm
  have hsum_col : (∑ t : S, if t.1.val / 3 = col.val then β t else 0) = 0 := by
    calc (∑ t : S, if t.1.val / 3 = col.val then β t else 0)
        = ∑ c : Fin 3, (∑ t : S, if t.1.val / 3 = c.val then β t else 0) *
            (if c = col then (1 : K) else 0) := by simp
      _ = ∑ c : Fin 3, (∑ t : S, if t.1.val / 3 = c.val then β t else 0) *
            (∑ m : Fin 3, dirBase c (baseProjColFin m) * baseProjInvMat m col) := by
          refine Finset.sum_congr rfl fun c _ => by rw [baseProj_right_inv c col]
      _ = ∑ m : Fin 3, (∑ c : Fin 3, (∑ t : S, if t.1.val / 3 = c.val then β t else 0) *
            dirBase c (baseProjColFin m)) * baseProjInvMat m col := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by
          refine Finset.sum_eq_zero fun m _ => by rw [hcol_sum m, zero_mul]
  rw [Finset.sum_eq_single s] at hsum_col
  · simpa [col] using hsum_col
  · intro t _ hts
    by_cases htc : t.1.val / 3 = col.val
    · rw [ite_eq_left htc]
      by_cases ht1 : t.1.val % 3 = 1
      · exact h1_zero t ht1
      by_cases ht2 : t.1.val % 3 = 2
      · exact h2_zero t ht2
      have ht0 : t.1.val % 3 = 0 := by omega
      have hteq : t = s := Subtype.ext (Fin.ext (by dsimp [col] at htc; omega))
      exact absurd hteq hts
    · rw [ite_eq_right htc]
  · intro h; exact absurd (Finset.mem_univ s) h

theorem card_borderKer_zero {S : Finset (Fin 8)} (hS : validDirSet S) :
    Nat.card (borderKer S 0) = 3 ^ (11 - S.card) := by
  let evalMap : (Fin 11 → K) →ₗ[K] (S → K) :=
    { toFun := fun r s => dotProduct (dir ⟨s.1.val, by omega⟩) r
      map_add' := fun r1 r2 => by ext s; exact dotProduct_add _ r1 r2
      map_smul' := fun c r => by ext s; exact dotProduct_smul c _ r }
  have hsurj : Function.Surjective evalMap := by
    intro target
    let tBase : Fin 3 → K := fun c =>
      if h : (⟨3 * c.val, by omega⟩ : Fin 8) ∈ S then target ⟨⟨3 * c.val, by omega⟩, h⟩ else 0
    let r018 : Fin 3 → K := fun m => ∑ c : Fin 3, baseProjInvMat m c * tBase c
    let r10 : K := ∑ s : S, if s.1.val % 3 = 1 then 2 * (target s - tBase ⟨s.1.val / 3, by omega⟩) else 0
    let r9 : K := ∑ s : S, if s.1.val % 3 = 2 then 2 * (target s - tBase ⟨s.1.val / 3, by omega⟩) else 0
    let r : Fin 11 → K :=
      r018 0 • Pi.single 0 1 + r018 1 • Pi.single 1 1 + r018 2 • Pi.single 8 1 +
      r9 • Pi.single 9 1 + r10 • Pi.single 10 1
    refine ⟨r, ?_⟩
    ext s
    have hdot_base : ∀ (c : Fin 3),
        dirBase c 0 * r018 0 + dirBase c 1 * r018 1 + dirBase c 8 * r018 2 = tBase c := by
      intro c
      have hs : (∑ m : Fin 3, dirBase c (baseProjColFin m) * r018 m) = tBase c := by
        calc (∑ m : Fin 3, dirBase c (baseProjColFin m) * ∑ d : Fin 3, baseProjInvMat m d * tBase d)
            = ∑ d : Fin 3, (∑ m : Fin 3, dirBase c (baseProjColFin m) * baseProjInvMat m d) * tBase d := by
                simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
                exact Finset.sum_comm
          _ = ∑ d : Fin 3, (if c = d then (1 : K) else 0) * tBase d := by
                refine Finset.sum_congr rfl fun d _ => by rw [baseProj_right_inv]
          _ = tBase c := by simp
      rw [Fin.sum_univ_three] at hs
      exact hs
    have hdot_r : dotProduct (dir ⟨s.1.val, by omega⟩) r =
        dir ⟨s.1.val, by omega⟩ 0 * r018 0 + dir ⟨s.1.val, by omega⟩ 1 * r018 1 +
        dir ⟨s.1.val, by omega⟩ 8 * r018 2 + dir ⟨s.1.val, by omega⟩ 9 * r9 +
        dir ⟨s.1.val, by omega⟩ 10 * r10 := by
      simp only [r, dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
      ring
    have h018_0 : dir ⟨s.1.val, by omega⟩ 0 = dirBase ⟨s.1.val / 3, by omega⟩ 0 := dir_baseProj_eq s.1 0
    have h018_1 : dir ⟨s.1.val, by omega⟩ 1 = dirBase ⟨s.1.val / 3, by omega⟩ 1 := dir_baseProj_eq s.1 1
    have h018_8 : dir ⟨s.1.val, by omega⟩ 8 = dirBase ⟨s.1.val / 3, by omega⟩ 8 := dir_baseProj_eq s.1 2
    change dotProduct (dir ⟨s.1.val, by omega⟩) r = target s
    rw [hdot_r, h018_0, h018_1, h018_8, hdot_base]
    by_cases hs1 : s.1.val % 3 = 1
    · have h9 : dir ⟨s.1.val, by omega⟩ 9 = 0 := dir_col9_of_ne_mod2 s.1 (by omega)
      have h10 : dir ⟨s.1.val, by omega⟩ 10 = 2 := dir_col10_of_mod1 s.1 hs1
      have hr10 : r10 = 2 * (target s - tBase ⟨s.1.val / 3, by omega⟩) := by
        dsimp only [r10]
        rw [Finset.sum_eq_single s]
        · rw [ite_eq_left hs1]
        · intro t _ hts
          by_cases ht1 : t.1.val % 3 = 1
          · have h1 : s.1 ∈ S.filter (fun x => x.val % 3 = 1) := Finset.mem_filter.mpr ⟨s.2, hs1⟩
            have h2 : t.1 ∈ S.filter (fun x => x.val % 3 = 1) := Finset.mem_filter.mpr ⟨t.2, ht1⟩
            exact absurd (Subtype.ext (Finset.card_le_one.mp hS.2.2.1 t.1 h2 s.1 h1)) hts
          · rw [ite_eq_right ht1]
        · intro h; exact absurd (Finset.mem_univ s) h
      rw [h9, h10, hr10]
      have h22 : (2 : K) * (2 : K) = 1 := by decide
      calc tBase ⟨s.1.val / 3, by omega⟩ + 0 * r9 + 2 * (2 * (target s - tBase ⟨s.1.val / 3, by omega⟩))
          = tBase ⟨s.1.val / 3, by omega⟩ + (2 * 2) * (target s - tBase ⟨s.1.val / 3, by omega⟩) := by ring
        _ = target s := by rw [h22]; ring
    by_cases hs2 : s.1.val % 3 = 2
    · have h9 : dir ⟨s.1.val, by omega⟩ 9 = 2 := dir_col9_of_mod2 s.1 hs2
      have h10 : dir ⟨s.1.val, by omega⟩ 10 = 0 := dir_col10_of_ne_mod1 s.1 (by omega)
      have hr9 : r9 = 2 * (target s - tBase ⟨s.1.val / 3, by omega⟩) := by
        dsimp only [r9]
        rw [Finset.sum_eq_single s]
        · rw [ite_eq_left hs2]
        · intro t _ hts
          by_cases ht2 : t.1.val % 3 = 2
          · have h1 : s.1 ∈ S.filter (fun x => x.val % 3 = 2) := Finset.mem_filter.mpr ⟨s.2, hs2⟩
            have h2 : t.1 ∈ S.filter (fun x => x.val % 3 = 2) := Finset.mem_filter.mpr ⟨t.2, ht2⟩
            exact absurd (Subtype.ext (Finset.card_le_one.mp hS.2.2.2 t.1 h2 s.1 h1)) hts
          · rw [ite_eq_right ht2]
        · intro h; exact absurd (Finset.mem_univ s) h
      rw [h9, h10, hr9]
      have h22 : (2 : K) * (2 : K) = 1 := by decide
      calc tBase ⟨s.1.val / 3, by omega⟩ + 2 * (2 * (target s - tBase ⟨s.1.val / 3, by omega⟩)) + 0 * r10
          = tBase ⟨s.1.val / 3, by omega⟩ + (2 * 2) * (target s - tBase ⟨s.1.val / 3, by omega⟩) := by ring
        _ = target s := by rw [h22]; ring
    · have hs0 : s.1.val % 3 = 0 := by omega
      rw [dir_col9_of_ne_mod2 s.1 (by omega), dir_col10_of_ne_mod1 s.1 (by omega),
        zero_mul, zero_mul, add_zero, add_zero]
      dsimp only [tBase]
      have hval : 3 * (s.1.val / 3) = s.1.val := by omega
      have hmul : (⟨3 * (s.1.val / 3), by omega⟩ : Fin 8) = s.1 := Fin.ext hval
      have hmem : (⟨3 * (s.1.val / 3), by omega⟩ : Fin 8) ∈ S := hmul.symm ▸ s.2
      rw [dite_eq_left hmem]
      congr 1
      exact Subtype.ext hmul
  let e : borderKer S 0 ≃ {r : Fin 11 → K // evalMap r = 0} :=
    { toFun := fun p => ⟨p.1.2, by ext s; exact p.2.1 s⟩
      invFun := fun r => ⟨(0, r.1), fun s => congrFun r.2 s, by
        ext i; simp [E11_zero]⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · change 0 = p.1.1
          exact (dir_lin_indep_of_valid hS p.1.1 fun i => by
            have h := congrFun p.2.2 i
            simp only [E11_zero, Matrix.zero_mulVec, Pi.zero_apply] at h
            exact h.symm).symm
        · rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  have hf := card_fiber_of_surj evalMap hsurj 0
  have hcV : Nat.card (Fin 11 → K) = 3 ^ 11 := by rw [Nat.card_pi]; simp
  have hcU : Nat.card (S → K) = 3 ^ S.card := by rw [Nat.card_pi]; simp
  rw [hcV, hcU] at hf
  have hle : S.card ≤ 11 := by have := hS.2.1; omega
  have hpow : 3 ^ (11 - S.card) * 3 ^ S.card = 3 ^ 11 := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (hf.trans hpow.symm)

-- (B) y = excRay: borderKer S excRay has cardinality 3 ^ (S.card + 7 - 2 * colorCount S), i.e., p_*(S) = 2 + c

theorem card_borderKer_exc {S : Finset (Fin 8)} (_hS : S.Nonempty) :
    Nat.card (borderKer S excRay) = 3 ^ (S.card + 7 - 2 * colorCount S) := by
  let cols : Finset (Fin 3) := S.image (fun s : Fin 8 => ⟨s.val / 3, by omega⟩)
  have hcols_card : cols.card = colorCount S := by
    unfold colorCount cols
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    congr 1
    ext x
    simp
  let colorSumMap : (S → K) →ₗ[K] (cols → K) :=
    { toFun := fun β c => ∑ s : S, if s.1.val / 3 = c.1.val then β s else 0
      map_add' := fun β1 β2 => by
        ext c
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
      map_smul' := fun a β => by
        ext c
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp }
  have hcolSum_surj : Function.Surjective colorSumMap := by
    intro t
    have hex : ∀ c : cols, ∃ s : S, s.1.val / 3 = c.1.val := by
      intro c
      obtain ⟨a, haS, hac⟩ := Finset.mem_image.mp c.2
      exact ⟨⟨a, haS⟩, congrArg Fin.val hac⟩
    let rep : cols → S := fun c => Classical.choose (hex c)
    have hrep : ∀ c : cols, (rep c).1.val / 3 = c.1.val := fun c => Classical.choose_spec (hex c)
    refine ⟨fun s => if h : ∃ c : cols, rep c = s then t (Classical.choose h) else 0, ?_⟩
    ext c
    change (∑ s : S, if s.1.val / 3 = c.1.val then
      (if h : ∃ c' : cols, rep c' = s then t (Classical.choose h) else 0) else 0) = t c
    rw [Finset.sum_eq_single (rep c)]
    · rw [ite_eq_left (hrep c), dite_eq_left ⟨c, rfl⟩]
      have hc' : Classical.choose (⟨c, rfl⟩ : ∃ c' : cols, rep c' = rep c) = c := by
        have hspec := Classical.choose_spec (⟨c, rfl⟩ : ∃ c' : cols, rep c' = rep c)
        have hdiv := hrep (Classical.choose (⟨c, rfl⟩ : ∃ c' : cols, rep c' = rep c))
        rw [hspec, hrep c] at hdiv
        exact Subtype.ext (Fin.ext hdiv.symm)
      rw [hc']
    · intro s _ hne
      by_cases hdiv : s.1.val / 3 = c.1.val
      · rw [ite_eq_left hdiv]
        by_cases hex' : ∃ c' : cols, rep c' = s
        · exfalso
          obtain ⟨c', hc'⟩ := hex'
          have hceq : c' = c := by
            have hd := hrep c'
            rw [hc', hdiv] at hd
            exact Subtype.ext (Fin.ext hd.symm)
          rw [hceq] at hc'
          exact hne hc'.symm
        · rw [dite_eq_right hex']
      · rw [ite_eq_right hdiv]
    · intro h; exact absurd (Finset.mem_univ _) h
  let kerUMod := LinearMap.ker (Matrix.toLin' E11_U)
  let baseEval : kerUMod →ₗ[K] (cols → K) :=
    { toFun := fun r c => dotProduct (dirBase c.1) r.1
      map_add' := fun r1 r2 => by ext c; exact dotProduct_add _ r1.1 r2.1
      map_smul' := fun a r => by ext c; exact dotProduct_smul a _ r.1 }
  have hbaseEval_surj : Function.Surjective baseEval := by
    intro t
    let tExt : Fin 3 → K := fun c => if h : c ∈ cols then t ⟨c, h⟩ else 0
    let r : Fin 11 → K := ∑ m : Fin 3, (∑ d : Fin 3, baseProjInvMat m d * tExt d) •
      Pi.single (baseProjColFin m) 1
    have hrmem : r ∈ kerUMod := by
      rw [LinearMap.mem_ker]
      change E11_U *ᵥ r = 0
      simp only [r, Matrix.mulVec_sum, Matrix.mulVec_smul, E11_U_col_baseProj_zero, smul_zero,
        Finset.sum_const_zero]
    refine ⟨⟨r, hrmem⟩, ?_⟩
    ext c
    change dotProduct (dirBase c.1) r = t c
    simp only [r, dotProduct_sum, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
    calc (∑ m : Fin 3, (∑ d : Fin 3, baseProjInvMat m d * tExt d) * dirBase c.1 (baseProjColFin m))
        = ∑ d : Fin 3, (∑ m : Fin 3, dirBase c.1 (baseProjColFin m) * baseProjInvMat m d) * tExt d := by
            simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
            exact Finset.sum_comm
      _ = ∑ d : Fin 3, (if c.1 = d then (1 : K) else 0) * tExt d := by
            refine Finset.sum_congr rfl fun d _ => by rw [baseProj_right_inv]
      _ = tExt c.1 := by simp
      _ = t c := by simp [tExt, c.2]
  let vShift (β : S → K) : Fin 11 → K :=
    fun e => ∑ s : S, β s * excShiftPre ⟨s.1.val % 3, by omega⟩ e
  have hE11_vShift (β : S → K) :
      E11_U *ᵥ vShift β = fun e => ∑ s : S, β s * dirShift ⟨s.1.val % 3, by omega⟩ e := by
    ext i
    simp only [Matrix.mulVec, dotProduct, vShift]
    calc (∑ c : Fin 11, E11_U i c * ∑ s : S, β s * excShiftPre ⟨s.1.val % 3, by omega⟩ c)
        = ∑ s : S, β s * (E11_U *ᵥ excShiftPre ⟨s.1.val % 3, by omega⟩) i := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
            exact Finset.sum_comm
      _ = ∑ s : S, β s * dirShift ⟨s.1.val % 3, by omega⟩ i := by
            refine Finset.sum_congr rfl fun s _ => by rw [E11_U_mulVec_shiftPre]
  let rhsBase (β : S → K) : cols → K := fun c => -dotProduct (dirBase c.1) (vShift β)
  let totalType := Σ β : LinearMap.ker colorSumMap, {r' : kerUMod // baseEval r' = rhsBase β.1}
  let e : borderKer S excRay ≃ totalType :=
    { toFun := fun p =>
        let β := p.1.1
        let r := p.1.2
        let r' := r - vShift β
        have hEr' : E11_U *ᵥ r' =
            fun e => ∑ s : S, β s * dirBase ⟨s.1.val / 3, by omega⟩ e := by
          ext i
          rw [Matrix.mulVec_sub, hE11_vShift]
          have hp : (E11_U *ᵥ r) i = ∑ s : S, β s * dir ⟨s.1.val, by omega⟩ i := by
            rw [← E11_excRay]; exact congrFun p.2.2 i
          simp only [Pi.sub_apply, hp, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          change β s * (dirBase ⟨s.1.val / 3, by omega⟩ i + dirShift ⟨s.1.val % 3, by omega⟩ i) -
            β s * dirShift ⟨s.1.val % 3, by omega⟩ i = _
          ring
        have hβker : β ∈ LinearMap.ker colorSumMap := by
          rw [LinearMap.mem_ker]
          ext c
          have hproj (m : Fin 3) :
              (∑ d : Fin 3, (∑ s : S, if s.1.val / 3 = d.val then β s else 0) *
                dirBase d (baseProjColFin m)) = 0 := by
            have hz : (E11_U *ᵥ r') (baseProjColFin m) = 0 := by
              simp only [Matrix.mulVec, dotProduct]
              fin_cases m <;> simp [baseProjColFin, E11_U_row_zero_0, E11_U_row_zero_1, E11_U_row_zero_8]
            rw [hEr'] at hz
            calc (∑ d : Fin 3, (∑ s : S, if s.1.val / 3 = d.val then β s else 0) *
                    dirBase d (baseProjColFin m))
                = ∑ s : S, ∑ d : Fin 3, (if s.1.val / 3 = d.val then β s else 0) *
                    dirBase d (baseProjColFin m) := by
                    simp only [Finset.sum_mul]; exact Finset.sum_comm
              _ = ∑ s : S, β s * dirBase ⟨s.1.val / 3, by omega⟩ (baseProjColFin m) := by
                    refine Finset.sum_congr rfl fun s _ => ?_
                    rw [Finset.sum_eq_single (⟨s.1.val / 3, by omega⟩ : Fin 3)]
                    · simp
                    · intro d _ hd
                      have hne : s.1.val / 3 ≠ d.val := fun h => hd (Fin.ext h).symm
                      rw [ite_eq_right hne, zero_mul]
                    · intro h; exact absurd (Finset.mem_univ _) h
              _ = 0 := hz
          change (∑ s : S, if s.1.val / 3 = c.1.val then β s else 0) = 0
          calc (∑ s : S, if s.1.val / 3 = c.1.val then β s else 0)
              = ∑ d : Fin 3, (∑ s : S, if s.1.val / 3 = d.val then β s else 0) *
                  (if d = c.1 then (1 : K) else 0) := by simp
            _ = ∑ d : Fin 3, (∑ s : S, if s.1.val / 3 = d.val then β s else 0) *
                  (∑ m : Fin 3, dirBase d (baseProjColFin m) * baseProjInvMat m c.1) := by
                refine Finset.sum_congr rfl fun d _ => by rw [baseProj_right_inv d c.1]
            _ = ∑ m : Fin 3, (∑ d : Fin 3, (∑ s : S, if s.1.val / 3 = d.val then β s else 0) *
                  dirBase d (baseProjColFin m)) * baseProjInvMat m c.1 := by
                simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
                exact Finset.sum_comm
            _ = 0 := by
                refine Finset.sum_eq_zero fun m _ => by rw [hproj m, zero_mul]
        have hr'ker : r' ∈ kerUMod := by
          rw [LinearMap.mem_ker]
          change E11_U *ᵥ r' = 0
          rw [hEr']
          ext i
          simp only [Pi.zero_apply]
          have hgroup : (∑ s : S, β s * dirBase ⟨s.1.val / 3, by omega⟩ i) =
              ∑ c : cols, (colorSumMap β c) * dirBase c.1 i := by
            simp only [colorSumMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            have hmem : (⟨s.1.val / 3, by omega⟩ : Fin 3) ∈ cols :=
              Finset.mem_image.mpr ⟨s.1, s.2, rfl⟩
            rw [Finset.sum_eq_single ⟨⟨s.1.val / 3, by omega⟩, hmem⟩]
            · simp
            · intro c _ hc
              have hne : s.1.val / 3 ≠ c.1.val := fun h => hc (Subtype.ext (Fin.ext h)).symm
              rw [ite_eq_right hne, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hgroup, LinearMap.mem_ker.mp hβker]
          simp
        have hbe : baseEval ⟨r', hr'ker⟩ = rhsBase β := by
          ext c
          obtain ⟨a, haS, hac⟩ := Finset.mem_image.mp c.2
          have hdot0 := p.2.1 ⟨a, haS⟩
          have hshift_r' : dotProduct (dirShift ⟨a.val % 3, by omega⟩) r' = 0 := by
            have h1 : dirShift ⟨a.val % 3, by omega⟩ = E11_U *ᵥ excShiftPre ⟨a.val % 3, by omega⟩ := by
              ext i; exact (E11_U_mulVec_shiftPre _ i).symm
            rw [h1, ← neg_neg (dotProduct _ _), ← skew_dot_mulVec E11_U E11_U_skew]
            have hzr' : E11_U *ᵥ r' = 0 := LinearMap.mem_ker.mp hr'ker
            rw [hzr', dotProduct_zero, neg_zero]
          have hshift_v : dotProduct (dirShift ⟨a.val % 3, by omega⟩) (vShift β) = 0 := by
            simp only [dotProduct, vShift, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun s _ => ?_
            have hsp := dirShift_dot_shiftPre ⟨a.val % 3, by omega⟩ ⟨s.1.val % 3, by omega⟩
            calc (∑ x : Fin 11, dirShift ⟨a.val % 3, by omega⟩ x *
                    (β s * excShiftPre ⟨s.1.val % 3, by omega⟩ x))
                = β s * dotProduct (dirShift ⟨a.val % 3, by omega⟩)
                    (excShiftPre ⟨s.1.val % 3, by omega⟩) := by
                  simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              _ = 0 := by rw [hsp, mul_zero]
          have hdir_split : dotProduct (dir ⟨a.val, by omega⟩) r =
              dotProduct (dirBase c.1) r' + dotProduct (dirBase c.1) (vShift β) := by
            have hcol : (⟨a.val / 3, by omega⟩ : Fin 3) = c.1 := hac
            have hrr : r = r' + vShift β := (sub_add_cancel r (vShift β)).symm
            rw [hrr]
            change dotProduct (dirBase ⟨a.val / 3, by omega⟩ + dirShift ⟨a.val % 3, by omega⟩) (r' + vShift β) = _
            rw [hcol, add_dotProduct, dotProduct_add, dotProduct_add, hshift_r', hshift_v, add_zero, add_zero]
          rw [hdir_split] at hdot0
          exact eq_neg_of_add_eq_zero_left hdot0
        ⟨⟨β, hβker⟩, ⟨⟨r', hr'ker⟩, hbe⟩⟩
      invFun := fun q =>
        let β := q.1.1
        let r' := q.2.1.1
        let r := r' + vShift β
        ⟨(β, r), by
          constructor
          · intro s
            have hcolmem : (⟨s.1.val / 3, by omega⟩ : Fin 3) ∈ cols :=
              Finset.mem_image.mpr ⟨s.1, s.2, rfl⟩
            have hbe := congrFun q.2.2 ⟨⟨s.1.val / 3, by omega⟩, hcolmem⟩
            have hshift_r' : dotProduct (dirShift ⟨s.1.val % 3, by omega⟩) r' = 0 := by
              have h1 : dirShift ⟨s.1.val % 3, by omega⟩ = E11_U *ᵥ excShiftPre ⟨s.1.val % 3, by omega⟩ := by
                ext i; exact (E11_U_mulVec_shiftPre _ i).symm
              rw [h1, ← neg_neg (dotProduct _ _), ← skew_dot_mulVec E11_U E11_U_skew]
              have hzr' : E11_U *ᵥ r' = 0 := LinearMap.mem_ker.mp q.2.1.2
              rw [hzr', dotProduct_zero, neg_zero]
            have hshift_v : dotProduct (dirShift ⟨s.1.val % 3, by omega⟩) (vShift β) = 0 := by
              simp only [dotProduct, vShift, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun t _ => ?_
              have hsp := dirShift_dot_shiftPre ⟨s.1.val % 3, by omega⟩ ⟨t.1.val % 3, by omega⟩
              calc (∑ x : Fin 11, dirShift ⟨s.1.val % 3, by omega⟩ x *
                      (β t * excShiftPre ⟨t.1.val % 3, by omega⟩ x))
                  = β t * dotProduct (dirShift ⟨s.1.val % 3, by omega⟩)
                      (excShiftPre ⟨t.1.val % 3, by omega⟩) := by
                    simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                _ = 0 := by rw [hsp, mul_zero]
            change dotProduct (dirBase ⟨s.1.val / 3, by omega⟩ + dirShift ⟨s.1.val % 3, by omega⟩)
              (r' + vShift β) = 0
            rw [add_dotProduct, dotProduct_add, dotProduct_add, hshift_r', hshift_v, add_zero, add_zero]
            change baseEval q.2.1 ⟨⟨s.1.val / 3, by omega⟩, hcolmem⟩ + _ = 0
            rw [hbe]
            exact neg_add_cancel _
          · rw [E11_excRay, Matrix.mulVec_add, hE11_vShift]
            have hzr' : E11_U *ᵥ r' = 0 := LinearMap.mem_ker.mp q.2.1.2
            rw [hzr', zero_add]
            ext i
            have hbase0 : (∑ s : S, β s * dirBase ⟨s.1.val / 3, by omega⟩ i) = 0 := by
              have hgroup : (∑ s : S, β s * dirBase ⟨s.1.val / 3, by omega⟩ i) =
                  ∑ c : cols, (colorSumMap β c) * dirBase c.1 i := by
                simp only [colorSumMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun s _ => ?_
                have hmem : (⟨s.1.val / 3, by omega⟩ : Fin 3) ∈ cols :=
                  Finset.mem_image.mpr ⟨s.1, s.2, rfl⟩
                rw [Finset.sum_eq_single ⟨⟨s.1.val / 3, by omega⟩, hmem⟩]
                · simp
                · intro c _ hc
                  have hne : s.1.val / 3 ≠ c.1.val := fun h => hc (Subtype.ext (Fin.ext h)).symm
                  rw [ite_eq_right hne, zero_mul]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hgroup, LinearMap.mem_ker.mp q.1.2]
              simp
            have hsplit : (∑ s : S, β s * dir ⟨s.1.val, by omega⟩ i) =
                (∑ s : S, β s * dirBase ⟨s.1.val / 3, by omega⟩ i) +
                (∑ s : S, β s * dirShift ⟨s.1.val % 3, by omega⟩ i) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ => ?_
              change β s * (dirBase ⟨s.1.val / 3, by omega⟩ i + dirShift ⟨s.1.val % 3, by omega⟩ i) = _
              ring
            rw [hsplit, hbase0, zero_add]⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (sub_add_cancel p.1.2 (vShift p.1.1)))
      right_inv := fun q => by
        rcases q with ⟨⟨β, hβ⟩, ⟨⟨r', hr'⟩, hbe⟩⟩
        refine Sigma.ext rfl ?_
        apply heq_of_eq
        apply Subtype.ext
        apply Subtype.ext
        exact add_sub_cancel_right r' (vShift β) }
  rw [Nat.card_congr e, Nat.card_sigma]
  have hfib (β : LinearMap.ker colorSumMap) :
      Nat.card {r' : kerUMod // baseEval r' = rhsBase β.1} = 3 ^ (7 - cols.card) := by
    have hf := card_fiber_of_surj baseEval hbaseEval_surj (rhsBase β.1)
    have hkerU_card : Nat.card kerUMod = 3 ^ 7 := by
      have heq : kerUMod ≃ {r : Fin 11 → K // E11_U *ᵥ r = 0} :=
        { toFun := fun x => ⟨x.1, LinearMap.mem_ker.mp x.2⟩
          invFun := fun x => ⟨x.1, LinearMap.mem_ker.mpr x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr heq, card_ker_E11_U]
    have hcols_c : Nat.card (cols → K) = 3 ^ cols.card := by rw [Nat.card_pi]; simp
    rw [hkerU_card, hcols_c] at hf
    have hle7 : cols.card ≤ 7 := by
      have : cols.card ≤ Fintype.card (Fin 3) := Finset.card_le_univ cols
      simp only [Fintype.card_fin] at this
      omega
    have hpow : 3 ^ (7 - cols.card) * 3 ^ cols.card = 3 ^ 7 := by
      rw [← pow_add, Nat.sub_add_cancel hle7]
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (hf.trans hpow.symm)
  have hβ_card : Nat.card (LinearMap.ker colorSumMap) = 3 ^ (S.card - cols.card) := by
    have hf := card_fiber_of_surj colorSumMap hcolSum_surj 0
    have heq : {β : S → K // colorSumMap β = 0} ≃ LinearMap.ker colorSumMap :=
      { toFun := fun x => ⟨x.1, LinearMap.mem_ker.mpr x.2⟩
        invFun := fun x => ⟨x.1, LinearMap.mem_ker.mp x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq] at hf
    have hcS : Nat.card (S → K) = 3 ^ S.card := by rw [Nat.card_pi]; simp
    have hcC : Nat.card (cols → K) = 3 ^ cols.card := by rw [Nat.card_pi]; simp
    rw [hcS, hcC] at hf
    have hleS : cols.card ≤ S.card := Finset.card_image_le
    have hpow : 3 ^ (S.card - cols.card) * 3 ^ cols.card = 3 ^ S.card := by
      rw [← pow_add, Nat.sub_add_cancel hleS]
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (hf.trans hpow.symm)
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    hβ_card, ← pow_add]
  have hleS : cols.card ≤ S.card := Finset.card_image_le
  have hle7 : cols.card ≤ 7 := by
    have : cols.card ≤ Fintype.card (Fin 3) := Finset.card_le_univ cols
    simp only [Fintype.card_fin] at this
    omega
  congr 1
  omega

-- (C) y = ordRay k: T_ij + T_jk + T_ki != 0 lemma for S nonempty, |S| <= 4

theorem skew_fin_card_ker {m : ℕ} (hm : m ≤ 3) (M : Matrix (Fin m) (Fin m) K)
    (hdiag : ∀ i, M i i = 0) (hsk : ∀ i j, M j i = -M i j) :
    Nat.card {x : Fin m → K // M *ᵥ x = 0} =
      if ∃ i j : Fin m, M i j ≠ 0 then 3 ^ (m - 2) else 3 ^ m := by
  by_cases hne : ∃ i j : Fin m, M i j ≠ 0
  · rw [ite_eq_left hne]
    match m with
    | 0 => rcases hne with ⟨i, _⟩; exact Fin.elim0 i
    | 1 =>
      rcases hne with ⟨i, j, hij⟩
      have heq : i = j := Subsingleton.elim i j
      subst heq
      exact absurd (hdiag i) hij
    | 2 =>
      have h01 : M 0 1 ≠ 0 := by
        rcases hne with ⟨i, j, hij⟩
        fin_cases i <;> fin_cases j
        · exact absurd (hdiag 0) hij
        · exact hij
        · change M 1 0 ≠ 0 at hij
          rw [hsk 0 1] at hij
          exact fun h => hij (by rw [h, neg_zero])
        · exact absurd (hdiag 1) hij
      have h10 : M 1 0 = -M 0 1 := hsk 0 1
      have htriv : ∀ x : Fin 2 → K, M *ᵥ x = 0 ↔ x = 0 := by
        intro x
        constructor
        · intro hx
          have h0 := congrFun hx 0
          have h1 := congrFun hx 1
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hdiag, zero_mul, zero_add, add_zero, Pi.zero_apply, h10] at h0 h1
          have hx1 : x 1 = 0 := (mul_eq_zero.mp h0).resolve_left h01
          have hx0 : x 0 = 0 := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr h01)
          ext a; fin_cases a <;> assumption
        · intro hx; rw [hx, Matrix.mulVec_zero]
      let e : {x : Fin 2 → K // M *ᵥ x = 0} ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨0, Matrix.mulVec_zero M⟩
          left_inv := fun x => Subtype.ext ((htriv x.1).mp x.2).symm
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_unique]
      rfl
    | 3 =>
      let a := M 0 1
      let b := M 0 2
      let c := M 1 2
      have h10 : M 1 0 = -a := hsk 0 1
      have h20 : M 2 0 = -b := hsk 0 2
      have h21 : M 2 1 = -c := hsk 1 2
      have habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
        rcases hne with ⟨i, j, hij⟩
        fin_cases i <;> fin_cases j
        · exact absurd (hdiag 0) hij
        · exact Or.inl hij
        · exact Or.inr (Or.inl hij)
        · change M 1 0 ≠ 0 at hij
          rw [h10] at hij
          exact Or.inl (fun h => hij (by rw [h, neg_zero]))
        · exact absurd (hdiag 1) hij
        · exact Or.inr (Or.inr hij)
        · change M 2 0 ≠ 0 at hij
          rw [h20] at hij
          exact Or.inr (Or.inl (fun h => hij (by rw [h, neg_zero])))
        · change M 2 1 ≠ 0 at hij
          rw [h21] at hij
          exact Or.inr (Or.inr (fun h => hij (by rw [h, neg_zero])))
        · exact absurd (hdiag 2) hij
      have hker_iff (x : Fin 3 → K) : M *ᵥ x = 0 ↔
          a * x 1 + b * x 2 = 0 ∧ -a * x 0 + c * x 2 = 0 ∧ -b * x 0 + -c * x 1 = 0 := by
        constructor
        · intro hx
          refine ⟨?_, ?_, ?_⟩
          · have h := congrFun hx 0
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdiag, zero_mul, zero_add, Pi.zero_apply] at h
            exact h
          · have h := congrFun hx 1
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdiag, zero_mul, add_zero, Pi.zero_apply, h10] at h
            exact h
          · have h := congrFun hx 2
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdiag, zero_mul, add_zero, Pi.zero_apply, h20, h21] at h
            exact h
        · rintro ⟨h0, h1, h2⟩
          ext i
          fin_cases i
          · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdiag] using h0
          · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdiag, h10] using h1
          · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdiag, h20, h21] using h2
      let v : Fin 3 → K := ![c, -b, a]
      have hv_ker : M *ᵥ v = 0 := by
        rw [hker_iff]
        refine ⟨by simp [v]; ring, by simp [v]; ring, by simp [v]; ring⟩
      have hspan : ∀ x : Fin 3 → K, M *ᵥ x = 0 → ∃ t : K, x = t • v := by
        intro x hx
        rcases (hker_iff x).mp hx with ⟨h0, h1, h2⟩
        rcases habc with ha | hb | hc
        · refine ⟨x 2 * a⁻¹, ?_⟩
          ext i
          fin_cases i
          · change x 0 = x 2 * a⁻¹ * c
            have : a * x 0 = c * x 2 := by linear_combination -h1
            calc x 0 = a⁻¹ * (a * x 0) := by rw [inv_mul_cancel_left₀ ha]
              _ = a⁻¹ * (c * x 2) := by rw [this]
              _ = x 2 * a⁻¹ * c := by ring
          · change x 1 = x 2 * a⁻¹ * -b
            have : a * x 1 = -(b * x 2) := by linear_combination h0
            calc x 1 = a⁻¹ * (a * x 1) := by rw [inv_mul_cancel_left₀ ha]
              _ = a⁻¹ * -(b * x 2) := by rw [this]
              _ = x 2 * a⁻¹ * -b := by ring
          · change x 2 = x 2 * a⁻¹ * a
            rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
        · refine ⟨-(x 1 * b⁻¹), ?_⟩
          ext i
          fin_cases i
          · change x 0 = -(x 1 * b⁻¹) * c
            have : b * x 0 = -(c * x 1) := by linear_combination -h2
            calc x 0 = b⁻¹ * (b * x 0) := by rw [inv_mul_cancel_left₀ hb]
              _ = b⁻¹ * -(c * x 1) := by rw [this]
              _ = -(x 1 * b⁻¹) * c := by ring
          · change x 1 = -(x 1 * b⁻¹) * -b
            calc x 1 = x 1 * (b⁻¹ * b) := by rw [inv_mul_cancel₀ hb, mul_one]
              _ = -(x 1 * b⁻¹) * -b := by ring
          · change x 2 = -(x 1 * b⁻¹) * a
            have : b * x 2 = -(a * x 1) := by linear_combination h0
            calc x 2 = b⁻¹ * (b * x 2) := by rw [inv_mul_cancel_left₀ hb]
              _ = b⁻¹ * -(a * x 1) := by rw [this]
              _ = -(x 1 * b⁻¹) * a := by ring
        · refine ⟨x 0 * c⁻¹, ?_⟩
          ext i
          fin_cases i
          · change x 0 = x 0 * c⁻¹ * c
            rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
          · change x 1 = x 0 * c⁻¹ * -b
            have : c * x 1 = -(b * x 0) := by linear_combination -h2
            calc x 1 = c⁻¹ * (c * x 1) := by rw [inv_mul_cancel_left₀ hc]
              _ = c⁻¹ * -(b * x 0) := by rw [this]
              _ = x 0 * c⁻¹ * -b := by ring
          · change x 2 = x 0 * c⁻¹ * a
            have : c * x 2 = a * x 0 := by linear_combination h1
            calc x 2 = c⁻¹ * (c * x 2) := by rw [inv_mul_cancel_left₀ hc]
              _ = c⁻¹ * (a * x 0) := by rw [this]
              _ = x 0 * c⁻¹ * a := by ring
      have hv_ne : v ≠ 0 := by
        intro hv0
        rcases habc with ha | hb | hc
        · exact ha (congrFun hv0 2)
        · exact hb (neg_eq_zero.mp (congrFun hv0 1))
        · exact hc (congrFun hv0 0)
      let e : K ≃ {x : Fin 3 → K // M *ᵥ x = 0} :=
        Equiv.ofBijective (fun t => ⟨t • v, by rw [Matrix.mulVec_smul, hv_ker, smul_zero]⟩)
          ⟨fun t1 t2 h => by
            have heq : (t1 - t2) • v = 0 := by
              rw [sub_smul]
              exact sub_eq_zero.mpr (congrArg Subtype.val h)
            exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right hv_ne),
           fun x => by
            obtain ⟨t, ht⟩ := hspan x.1 x.2
            exact ⟨t, Subtype.ext ht.symm⟩⟩
      rw [← Nat.card_congr e, Nat.card_zmod]
      rfl
    | _ + 4 => omega
  · rw [ite_eq_right hne]
    push Not at hne
    have hM0 : M = 0 := by ext i j; exact hne i j
    let e : {x : Fin m → K // M *ᵥ x = 0} ≃ (Fin m → K) :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, by rw [hM0, Matrix.zero_mulVec]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_pi]
    simp

def hasActiveTriple (k : Fin 12) (S : Finset (Fin 8)) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧
    ordPairMat k a b + ordPairMat k b c + ordPairMat k c a ≠ 0

theorem dir_sq_one (a : Fin 9) (e : Fin 9) :
    dir a ⟨e.val, by omega⟩ * dir a ⟨e.val, by omega⟩ = 1 := by
  have hne := dir_ne_zero a e
  generalize hx : dir a ⟨e.val, by omega⟩ = x at hne ⊢
  fin_cases x
  · exact absurd rfl hne
  · rfl
  · rfl

theorem card_borderKer_ord (k : Fin 12) {S : Finset (Fin 8)} (hS : S.Nonempty) (hcard : S.card ≤ 4) :
    Nat.card (borderKer S (ordRay k)) =
      if hasActiveTriple k S then 3 ^ (S.card + 11 - 14) else 3 ^ (S.card + 11 - 12) := by
  let eCol := ordZeroCol k
  let e11 : Fin 11 := ⟨eCol.val, by omega⟩
  have hsq (s : S) : dir ⟨s.1.val, by omega⟩ e11 * dir ⟨s.1.val, by omega⟩ e11 = 1 :=
    dir_sq_one ⟨s.1.val, by omega⟩ ⟨eCol.val, by omega⟩
  have hrow0 (j : Fin 11) : E11 (ordRay k) e11 j = 0 := E11_ord_row_zero k j
  have hsol_e (s : Fin 8) : ordSolVec k s e11 = 0 := ordSolVec_at_e k s
  have hker_shift (β : S → K) (r : Fin 11 → K)
      (hEr : E11 (ordRay k) *ᵥ r = fun e => ∑ s : S, β s * dir ⟨s.1.val, by omega⟩ e) :
      let γ : S → K := fun s => dir ⟨s.1.val, by omega⟩ e11 * β s
      (∑ s : S, γ s) = 0 ∧
      E11 (ordRay k) *ᵥ (fun l => r l + ∑ s : S, γ s * ordSolVec k s.1 l) = 0 := by
    intro γ
    have hsumγ : (∑ s : S, γ s) = 0 := by
      have he := congrFun hEr e11
      have h0 : (E11 (ordRay k) *ᵥ r) e11 = 0 := by
        simp only [Matrix.mulVec, dotProduct, hrow0, zero_mul, Finset.sum_const_zero]
      rw [h0] at he
      calc (∑ s : S, γ s) = ∑ s : S, β s * dir ⟨s.1.val, by omega⟩ e11 :=
            Finset.sum_congr rfl fun s _ => mul_comm _ _
        _ = 0 := he.symm
    refine ⟨hsumγ, ?_⟩
    ext i
    have hadd : (E11 (ordRay k) *ᵥ fun l => r l + ∑ s : S, γ s * ordSolVec k s.1 l) i =
        (E11 (ordRay k) *ᵥ r) i + ∑ s : S, γ s * (E11 (ordRay k) *ᵥ ordSolVec k s.1) i := by
      simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hadd, congrFun hEr i]
    have hsol : ∀ s : S, γ s * (E11 (ordRay k) *ᵥ ordSolVec k s.1) i =
        γ s * (Pi.single e11 (1 : K) : Fin 11 → K) i - β s * dir ⟨s.1.val, by omega⟩ i := by
      intro s
      rw [E11_ord_mulVec_sol k s.1]
      change γ s * ((Pi.single e11 (1 : K) : Fin 11 → K) i - normDir eCol s.1 i) = _
      simp only [normDir, Pi.smul_apply, smul_eq_mul, γ]
      calc dir ⟨s.1.val, by omega⟩ e11 * β s *
              ((Pi.single e11 (1 : K) : Fin 11 → K) i - dir ⟨s.1.val, by omega⟩ e11 * dir ⟨s.1.val, by omega⟩ i)
          = dir ⟨s.1.val, by omega⟩ e11 * β s * (Pi.single e11 (1 : K) : Fin 11 → K) i -
              (dir ⟨s.1.val, by omega⟩ e11 * dir ⟨s.1.val, by omega⟩ e11) *
              (β s * dir ⟨s.1.val, by omega⟩ i) := by ring
        _ = _ := by rw [hsq s, one_mul]
    simp_rw [hsol]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsumγ, zero_mul, zero_sub, add_neg_cancel]
    rfl
  have hdot_form (c : K) (γ : S → K) (s : S) :
      dotProduct (normDir eCol s.1)
        (fun l => (c • (Pi.single e11 (1 : K) : Fin 11 → K)) l - ∑ t : S, γ t * ordSolVec k t.1 l) =
        c + ∑ t : S, ordPairMat k s.1 t.1 * γ t := by
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, Pi.smul_apply, smul_eq_mul]
    have h1 : (∑ l : Fin 11, normDir eCol s.1 l * (c * (Pi.single e11 (1 : K) : Fin 11 → K) l)) = c := by
      rw [Finset.sum_eq_single e11]
      · simp [e11, normDir_at_e]
      · intro l _ hle; simp [hle]
      · intro h; exact absurd (Finset.mem_univ e11) h
    have h2 : (∑ l : Fin 11, normDir eCol s.1 l * ∑ t : S, γ t * ordSolVec k t.1 l) =
        -∑ t : S, ordPairMat k s.1 t.1 * γ t := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hT := ordPairMat_eq_dot k t.1 s.1
      have hsk := ordPairMat_skew k s.1 t.1
      calc (∑ l : Fin 11, normDir eCol s.1 l * (γ t * ordSolVec k t.1 l))
          = dotProduct (ordSolVec k t.1) (normDir eCol s.1) * γ t := by
            simp only [dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ => by ring
        _ = -(ordPairMat k s.1 t.1 * γ t) := by rw [← hT, hsk]; ring
    rw [h1, h2, sub_neg_eq_add]
  let sysType := {p : K × (S → K) //
    (∑ s : S, p.2 s) = 0 ∧ ∀ s : S, p.1 + ∑ t : S, ordPairMat k s.1 t.1 * p.2 t = 0}
  let e1 : borderKer S (ordRay k) ≃ sysType :=
    { toFun := fun p =>
        let γ : S → K := fun s => dir ⟨s.1.val, by omega⟩ e11 * p.1.1 s
        let r' : Fin 11 → K := fun l => p.1.2 l + ∑ s : S, γ s * ordSolVec k s.1 l
        have hks := hker_shift p.1.1 p.1.2 p.2.2
        have hr'eq : r' = r' e11 • Pi.single e11 (1 : K) := (E11_ord_ker_eq_span k r').mp hks.2
        have hcond : ∀ s : S, r' e11 + ∑ t : S, ordPairMat k s.1 t.1 * γ t = 0 := by
          intro s
          have hdot0 : dotProduct (normDir eCol s.1) p.1.2 = 0 := by
            simp only [normDir, smul_dotProduct, p.2.1 s, smul_zero]
          have hpr : p.1.2 = fun l => (r' e11 • Pi.single e11 (1 : K)) l - ∑ t : S, γ t * ordSolVec k t.1 l := by
            ext l; rw [← congrFun hr'eq l]; simp [r']
          rw [hpr, hdot_form] at hdot0
          exact hdot0
        ⟨(r' e11, γ), hks.1, hcond⟩
      invFun := fun q =>
        let c := q.1.1
        let γ := q.1.2
        let β : S → K := fun s => dir ⟨s.1.val, by omega⟩ e11 * γ s
        let r : Fin 11 → K := fun l => (c • Pi.single e11 (1 : K)) l - ∑ t : S, γ t * ordSolVec k t.1 l
        ⟨(β, r), by
          constructor
          · intro s
            have hdot : dotProduct (normDir eCol s.1) r = 0 := by
              rw [hdot_form c γ s, q.2.2 s]
            simp only [normDir, smul_dotProduct, smul_eq_mul] at hdot
            exact (mul_eq_zero.mp hdot).resolve_left
              (dir_ne_zero ⟨s.1.val, by omega⟩ ⟨eCol.val, by omega⟩)
          · ext i
            have hce : (E11 (ordRay k) *ᵥ (c • Pi.single e11 (1 : K))) i = 0 := by
              have h0 : E11 (ordRay k) *ᵥ (c • Pi.single e11 (1 : K)) = 0 := by
                rw [E11_ord_ker_eq_span]; simp [e11, eCol]
              exact congrFun h0 i
            have hsub : (E11 (ordRay k) *ᵥ r) i =
                (E11 (ordRay k) *ᵥ (c • Pi.single e11 (1 : K))) i -
                ∑ t : S, γ t * (E11 (ordRay k) *ᵥ ordSolVec k t.1) i := by
              simp only [r, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              refine Finset.sum_congr rfl fun l _ => by ring
            rw [hsub, hce, zero_sub]
            have hsol : ∀ t : S, γ t * (E11 (ordRay k) *ᵥ ordSolVec k t.1) i =
                γ t * (Pi.single e11 (1 : K) : Fin 11 → K) i - β t * dir ⟨t.1.val, by omega⟩ i := by
              intro t
              rw [E11_ord_mulVec_sol k t.1]
              change γ t * ((Pi.single e11 (1 : K) : Fin 11 → K) i - normDir eCol t.1 i) = _
              simp only [normDir, Pi.smul_apply, smul_eq_mul, β]
              ring
            simp_rw [hsol]
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, q.2.1, zero_mul, zero_sub, neg_neg]⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · ext s
          change dir ⟨s.1.val, by omega⟩ e11 * (dir ⟨s.1.val, by omega⟩ e11 * p.1.1 s) = p.1.1 s
          calc _ = (dir ⟨s.1.val, by omega⟩ e11 * dir ⟨s.1.val, by omega⟩ e11) * p.1.1 s := by ring
            _ = p.1.1 s := by rw [hsq s, one_mul]
        · ext l
          have hks := hker_shift p.1.1 p.1.2 p.2.2
          have hr'eq := (E11_ord_ker_eq_span k _).mp hks.2
          have hl := congrFun hr'eq l
          change ((p.1.2 e11 + ∑ s : S, dir ⟨s.1.val, by omega⟩ e11 * p.1.1 s * ordSolVec k s.1 e11) •
              Pi.single e11 (1 : K)) l -
            ∑ t : S, (dir ⟨t.1.val, by omega⟩ e11 * p.1.1 t) * ordSolVec k t.1 l = p.1.2 l
          rw [← hl]
          ring
      right_inv := fun q => by
        apply Subtype.ext
        apply Prod.ext
        · change ((q.1.1 • Pi.single e11 (1 : K)) e11 - ∑ t : S, q.1.2 t * ordSolVec k t.1 e11) +
            ∑ s : S, (dir ⟨s.1.val, by omega⟩ e11 * (dir ⟨s.1.val, by omega⟩ e11 * q.1.2 s)) *
              ordSolVec k s.1 e11 = q.1.1
          simp [hsol_e]
        · ext s
          change dir ⟨s.1.val, by omega⟩ e11 * (dir ⟨s.1.val, by omega⟩ e11 * q.1.2 s) = q.1.2 s
          calc _ = (dir ⟨s.1.val, by omega⟩ e11 * dir ⟨s.1.val, by omega⟩ e11) * q.1.2 s := by ring
            _ = q.1.2 s := by rw [hsq s, one_mul] }
  rw [Nat.card_congr e1]
  obtain ⟨s0, hs0⟩ := hS
  let S' : Finset (Fin 8) := S.erase s0
  have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hs0
  have hS'_le3 : S'.card ≤ 3 := by omega
  let eFin : Fin S'.card ≃ S' := (Fintype.equivFinOfCardEq (Fintype.card_coe S')).symm
  have hsum_split : ∀ f : S → K,
      (∑ t : S, f t) =
        f ⟨s0, hs0⟩ + ∑ j : Fin S'.card, f ⟨(eFin j).1, Finset.mem_of_mem_erase (eFin j).2⟩ := by
    intro f
    have h1 : (∑ t : S, f t) = ∑ a ∈ S, if h : a ∈ S then f ⟨a, h⟩ else 0 := by
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun t _ => by simp [t.2]
    rw [h1, ← Finset.add_sum_erase S _ hs0, dite_eq_left hs0]
    congr 1
    rw [← Finset.sum_attach S']
    change (∑ x : S', if h : x.1 ∈ S then f ⟨x.1, h⟩ else 0) = _
    rw [← Equiv.sum_comp eFin]
    refine Finset.sum_congr rfl fun j _ => by simp [Finset.mem_of_mem_erase (eFin j).2]
  let M : Matrix (Fin S'.card) (Fin S'.card) K := fun i j =>
    ordPairMat k (eFin i).1 (eFin j).1 + ordPairMat k (eFin j).1 s0 + ordPairMat k s0 (eFin i).1
  have hMdiag : ∀ i, M i i = 0 := by
    intro i
    dsimp only [M]
    rw [ordPairMat_diag, zero_add, ordPairMat_skew k s0 (eFin i).1, neg_add_cancel]
  have hMsk : ∀ i j, M j i = -M i j := by
    intro i j
    dsimp only [M]
    rw [ordPairMat_skew k (eFin i).1 (eFin j).1,
      ordPairMat_skew k (eFin j).1 s0,
      ordPairMat_skew k s0 (eFin i).1]
    ring
  let e2 : sysType ≃ {x : Fin S'.card → K // M *ᵥ x = 0} :=
    { toFun := fun q => ⟨fun i => q.1.2 ⟨(eFin i).1, Finset.mem_of_mem_erase (eFin i).2⟩, by
        ext i
        have hiS : (eFin i).1 ∈ S := Finset.mem_of_mem_erase (eFin i).2
        have hEq0 := q.2.2 ⟨s0, hs0⟩
        have hEqI := q.2.2 ⟨(eFin i).1, hiS⟩
        have hγ0 : q.1.2 ⟨s0, hs0⟩ = -∑ j : Fin S'.card,
            q.1.2 ⟨(eFin j).1, Finset.mem_of_mem_erase (eFin j).2⟩ := by
          have hsum := q.2.1
          rw [hsum_split q.1.2] at hsum
          exact eq_neg_of_add_eq_zero_left hsum
        have hdiff : (∑ t : S, (ordPairMat k (eFin i).1 t.1 - ordPairMat k s0 t.1) * q.1.2 t) = 0 := by
          simp only [sub_mul, Finset.sum_sub_distrib]
          linear_combination hEqI - hEq0
        rw [hsum_split, hγ0, ordPairMat_diag, sub_zero, mul_neg, Finset.mul_sum,
          ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib] at hdiff
        change (M *ᵥ fun i => q.1.2 ⟨(eFin i).1, Finset.mem_of_mem_erase (eFin i).2⟩) i = 0
        refine Eq.trans ?_ hdiff
        simp only [Matrix.mulVec, dotProduct, M]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ordPairMat_skew k s0 (eFin i).1, ordPairMat_skew k (eFin j).1 s0]
        ring⟩
      invFun := fun x =>
        let γ : S → K := fun s =>
          if hs : s.1 = s0 then -∑ j : Fin S'.card, x.1 j
          else x.1 (eFin.symm ⟨s.1, Finset.mem_erase.mpr ⟨hs, s.2⟩⟩)
        let c : K := -∑ t : S, ordPairMat k s0 t.1 * γ t
        have hγ_rest : ∀ j : Fin S'.card,
            γ ⟨(eFin j).1, Finset.mem_of_mem_erase (eFin j).2⟩ = x.1 j := by
          intro j
          have hne := (Finset.mem_erase.mp (eFin j).2).1
          simp only [γ, dite_eq_right hne]
          exact congrArg x.1 (by convert Equiv.symm_apply_apply eFin j)
        have hsumγ : (∑ t : S, γ t) = 0 := by
          rw [hsum_split γ]
          simp only [hγ_rest]
          have hγ0 : γ ⟨s0, hs0⟩ = -∑ j : Fin S'.card, x.1 j := by simp [γ]
          rw [hγ0, neg_add_cancel]
        ⟨(c, γ), hsumγ, by
          intro s
          by_cases hs : s.1 = s0
          · have heq : s = ⟨s0, hs0⟩ := Subtype.ext hs
            subst heq
            exact neg_add_cancel _
          · let i : Fin S'.card := eFin.symm ⟨s.1, Finset.mem_erase.mpr ⟨hs, s.2⟩⟩
            have hi : (eFin i).1 = s.1 := congrArg Subtype.val (Equiv.apply_symm_apply eFin _)
            have hMx := congrFun x.2 i
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, hi] at hMx
            change (-∑ t : S, ordPairMat k s0 t.1 * γ t) + ∑ t : S, ordPairMat k s.1 t.1 * γ t = 0
            rw [← sub_eq_neg_add, ← Finset.sum_sub_distrib]
            have h1 : (∑ t : S, (ordPairMat k s.1 t.1 * γ t - ordPairMat k s0 t.1 * γ t)) =
                ∑ t : S, (ordPairMat k s.1 t.1 - ordPairMat k s0 t.1) * γ t :=
              Finset.sum_congr rfl fun t _ => by ring
            rw [h1, hsum_split]
            have hγ0 : γ ⟨s0, hs0⟩ = -∑ j : Fin S'.card, x.1 j := by simp [γ]
            simp only [hγ_rest, hγ0, ordPairMat_diag, sub_zero, mul_neg, Finset.mul_sum,
              ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            rw [← hMx]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [ordPairMat_skew k s0 s.1, ordPairMat_skew k (eFin j).1 s0]
            ring⟩
      left_inv := fun q => by
        apply Subtype.ext
        have hγ : ∀ s : S,
            (if hs : s.1 = s0 then -∑ j : Fin S'.card, q.1.2 ⟨(eFin j).1, Finset.mem_of_mem_erase (eFin j).2⟩
              else q.1.2 ⟨(eFin (eFin.symm ⟨s.1, Finset.mem_erase.mpr ⟨hs, s.2⟩⟩)).1,
                Finset.mem_of_mem_erase (eFin (eFin.symm ⟨s.1, Finset.mem_erase.mpr ⟨hs, s.2⟩⟩)).2⟩) = q.1.2 s := by
          intro s
          by_cases hs : s.1 = s0
          · rw [dite_eq_left hs]
            have heq : s = ⟨s0, hs0⟩ := Subtype.ext hs
            rw [heq]
            have hsum := q.2.1
            rw [hsum_split q.1.2] at hsum
            exact (eq_neg_of_add_eq_zero_left hsum).symm
          · rw [dite_eq_right hs]
            have hv : (eFin (eFin.symm ⟨s.1, Finset.mem_erase.mpr ⟨hs, s.2⟩⟩)).1 = s.1 :=
              congrArg Subtype.val (Equiv.apply_symm_apply eFin _)
            exact congrArg q.1.2 (Subtype.ext hv)
        apply Prod.ext
        · change (-∑ t : S, ordPairMat k s0 t.1 * _) = q.1.1
          simp_rw [hγ]
          exact (eq_neg_of_add_eq_zero_left (q.2.2 ⟨s0, hs0⟩)).symm
        · ext s; exact hγ s
      right_inv := fun x => by
        apply Subtype.ext
        ext i
        have hne := (Finset.mem_erase.mp (eFin i).2).1
        change (if hs : (eFin i).1 = s0 then _ else x.1 (eFin.symm ⟨(eFin i).1, _⟩)) = x.1 i
        rw [dite_eq_right hne]
        exact congrArg x.1 (by convert Equiv.symm_apply_apply eFin i) }
  rw [Nat.card_congr e2, skew_fin_card_ker hS'_le3 M hMdiag hMsk]
  have hiff : (∃ i j : Fin S'.card, M i j ≠ 0) ↔ hasActiveTriple k S := by
    constructor
    · rintro ⟨i, j, hij⟩
      have hiS : (eFin i).1 ∈ S := Finset.mem_of_mem_erase (eFin i).2
      have hjS : (eFin j).1 ∈ S := Finset.mem_of_mem_erase (eFin j).2
      have hi0 : (eFin i).1 ≠ s0 := (Finset.mem_erase.mp (eFin i).2).1
      have hj0 : (eFin j).1 ≠ s0 := (Finset.mem_erase.mp (eFin j).2).1
      have hijn : (eFin i).1 ≠ (eFin j).1 := fun h => by
        have h1 : i = j := eFin.injective (Subtype.ext h)
        subst h1
        exact hij (hMdiag i)
      let cyc (x y z : Fin 8) : K := ordPairMat k x y + ordPairMat k y z + ordPairMat k z x
      have hcyc_swap12 (x y z : Fin 8) : cyc y x z = -cyc x y z := by
        dsimp only [cyc]
        rw [ordPairMat_skew k x y, ordPairMat_skew k z y, ordPairMat_skew k x z]
        ring
      have hcyc_rot (x y z : Fin 8) : cyc y z x = cyc x y z := by dsimp only [cyc]; ring
      have hnonzero : cyc (eFin i).1 (eFin j).1 s0 ≠ 0 := hij
      have hsort : ∀ x y z : Fin 8, x ∈ S → y ∈ S → z ∈ S →
          x ≠ y → y ≠ z → x ≠ z → cyc x y z ≠ 0 → hasActiveTriple k S := by
        intro x y z hx hy hz hxy hyz hxz hnz
        rcases lt_or_gt_of_ne hxy with h1 | h1
        · rcases lt_or_gt_of_ne hyz with h2 | h2
          · exact ⟨x, hx, y, hy, z, hz, h1, h2, hnz⟩
          · rcases lt_or_gt_of_ne hxz with h3 | h3
            · refine ⟨x, hx, z, hz, y, hy, h3, h2, ?_⟩
              change cyc x z y ≠ 0
              have : cyc x z y = -cyc x y z := by rw [← hcyc_rot, hcyc_swap12, hcyc_rot]
              rw [this]; exact neg_ne_zero.mpr hnz
            · refine ⟨z, hz, x, hx, y, hy, h3, h1, ?_⟩
              change cyc z x y ≠ 0
              rw [hcyc_rot, hcyc_rot]; exact hnz
        · rcases lt_or_gt_of_ne hxz with h2 | h2
          · refine ⟨y, hy, x, hx, z, hz, h1, h2, ?_⟩
            change cyc y x z ≠ 0
            rw [hcyc_swap12]; exact neg_ne_zero.mpr hnz
          · rcases lt_or_gt_of_ne hyz with h3 | h3
            · refine ⟨y, hy, z, hz, x, hx, h3, h2, ?_⟩
              change cyc y z x ≠ 0
              rw [hcyc_rot]; exact hnz
            · refine ⟨z, hz, y, hy, x, hx, h3, h1, ?_⟩
              change cyc z y x ≠ 0
              have : cyc z y x = -cyc x y z := by rw [hcyc_rot, hcyc_swap12, ← hcyc_rot]
              rw [this]; exact neg_ne_zero.mpr hnz
      exact hsort _ _ _ hiS hjS hs0 hijn hj0 hi0 hnonzero
    · rintro ⟨a, ha, b, hb, c, hc, hab, hbc, hnz⟩
      by_contra hall
      push Not at hall
      have hM0 : ∀ x y : Fin 8, x ∈ S → y ∈ S →
          ordPairMat k x y + ordPairMat k y s0 + ordPairMat k s0 x = 0 := by
        intro x y hx hy
        by_cases hx0 : x = s0
        · subst hx0; rw [ordPairMat_diag, add_zero, ordPairMat_skew k x y, add_neg_cancel]
        by_cases hy0 : y = s0
        · subst hy0; rw [ordPairMat_diag, add_zero, ordPairMat_skew k y x, neg_add_cancel]
        let i := eFin.symm ⟨x, Finset.mem_erase.mpr ⟨hx0, hx⟩⟩
        let j := eFin.symm ⟨y, Finset.mem_erase.mpr ⟨hy0, hy⟩⟩
        have h := hall i j
        dsimp only [M] at h
        have hi : (eFin i).1 = x := congrArg Subtype.val (Equiv.apply_symm_apply eFin _)
        have hj : (eFin j).1 = y := congrArg Subtype.val (Equiv.apply_symm_apply eFin _)
        rwa [hi, hj] at h
      have h1 := hM0 a b ha hb
      have h2 := hM0 b c hb hc
      have h3 := hM0 c a hc ha
      have hsum : ordPairMat k a b + ordPairMat k b c + ordPairMat k c a = 0 := by
        have hs1 := ordPairMat_skew k a s0
        have hs2 := ordPairMat_skew k b s0
        have hs3 := ordPairMat_skew k c s0
        linear_combination h1 + h2 + h3 - (hs1 + hs2 + hs3)
      exact hnz hsum
  have h14 : S'.card - 2 = S.card + 11 - 14 := by omega
  have h12 : S'.card = S.card + 11 - 12 := by omega
  by_cases ha : hasActiveTriple k S
  · rw [ite_eq_left (hiff.mpr ha), ite_eq_left ha, h14]
  · rw [ite_eq_right (fun h => ha (hiff.mp h)), ite_eq_right ha, h12]

-- Subset loss functions matching Lib01.dictionary

noncomputable def subsetLossA (S : Finset (Fin 8)) : ℕ :=
  let z := 9 ^ 4 - 9 ^ (5 - S.card)
  let ww := 2 * (9 ^ 2 - 9 ^ (3 - colorCount S))
  let g := (Finset.univ.filter (fun k : Fin 12 => hasActiveTriple k S)).card
  81 * (z + ww) + 16 * g

noncomputable def subsetLossB (S : Finset (Fin 8)) : ℕ :=
  let z := 9 ^ 4 - 9 ^ (5 - S.card)
  let g0 := (Finset.univ.filter (fun k : Fin 12 => k.val < 4 ∧ hasActiveTriple k S)).card
  81 * z + 16 * g0

theorem subsetLossA_lt (S : Finset (Fin 8)) : subsetLossA S < 2 ^ 20 := by
  unfold subsetLossA
  dsimp only
  have h1 : 9 ^ 4 - 9 ^ (5 - S.card) ≤ 9 ^ 4 := Nat.sub_le _ _
  have h2 : 2 * (9 ^ 2 - 9 ^ (3 - colorCount S)) ≤ 2 * 9 ^ 2 :=
    Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
  have h3 : (Finset.univ.filter (fun k : Fin 12 => hasActiveTriple k S)).card ≤ 12 := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin 12)) (fun k => hasActiveTriple k S)
    simpa using this
  omega

theorem subsetLossB_lt (S : Finset (Fin 8)) : subsetLossB S < 2 ^ 20 := by
  unfold subsetLossB
  dsimp only
  have h1 : 9 ^ 4 - 9 ^ (5 - S.card) ≤ 9 ^ 4 := Nat.sub_le _ _
  have h3 : (Finset.univ.filter (fun k : Fin 12 => k.val < 4 ∧ hasActiveTriple k S)).card ≤ 12 := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin 12)) (fun k => k.val < 4 ∧ hasActiveTriple k S)
    simpa using this
  omega

theorem subsetLoss_singleton_zero :
    subsetLossA ({0} : Finset (Fin 8)) = 0 ∧ subsetLossB ({0} : Finset (Fin 8)) = 0 := by
  have hc : colorCount ({0} : Finset (Fin 8)) = 1 := by
    unfold colorCount; simp
  have hnt : ∀ k : Fin 12, ¬hasActiveTriple k ({0} : Finset (Fin 8)) := by
    rintro k ⟨a, ha, b, hb, _, _, hab, _, _⟩
    simp only [Finset.mem_singleton] at ha hb
    subst ha hb
    exact lt_irrefl _ hab
  constructor
  · unfold subsetLossA
    have hf : (Finset.univ.filter (fun k : Fin 12 => hasActiveTriple k {0})).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _; exact hnt k
    simp [hc, hf]
  · unfold subsetLossB
    have hf : (Finset.univ.filter (fun k : Fin 12 => k.val < 4 ∧ hasActiveTriple k {0})).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ h; exact hnt k h.2
    simp [hf]

-- Section 3b: Dictionary Bitmask Bridge (Lib01.dictionary <-> subsetLossA/B)

def maskToSet (m : ℕ) : Finset (Fin 8) :=
  Finset.univ.filter (fun s : Fin 8 => m.testBit s.val)

theorem mem_maskToSet {m : ℕ} {s : Fin 8} :
    s ∈ maskToSet m ↔ m.testBit s.val = true := by
  simp [maskToSet]

theorem pop_eq_card (m n : ℕ) :
    pop m n = (Finset.univ.filter (fun i : Fin n => m.testBit i.val)).card := by
  induction n generalizing m with
  | zero => simp [pop]
  | succ k ih =>
    unfold pop
    rw [ih (Nat.shiftRight m 1)]
    have hsplit : (Finset.univ.filter (fun i : Fin (k + 1) => m.testBit i.val)).card =
        (if m.testBit 0 then 1 else 0) +
          (Finset.univ.filter (fun i : Fin k => (Nat.shiftRight m 1).testBit i.val)).card := by
      have hbi : (Finset.univ.filter (fun i : Fin (k + 1) => m.testBit i.val)) =
          (if m.testBit 0 then {0} else ∅) ∪
            (Finset.univ.filter (fun i : Fin k => (Nat.shiftRight m 1).testBit i.val)).map
              ⟨Fin.succ, Fin.succ_injective k⟩ := by
        ext x
        refine Fin.cases ?_ ?_ x
        · by_cases h0 : m.testBit 0 = true
          · simp [h0]
          · simp [h0]
        · intro j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          have hne0 : Fin.succ j ≠ 0 := Fin.succ_ne_zero j
          have hmem0 : Fin.succ j ∉ (if m.testBit 0 then ({0} : Finset (Fin (k + 1))) else ∅) := by
            split_ifs <;> simp [hne0]
          simp only [hmem0, false_or]
          constructor
          · intro h
            refine ⟨j, ?_, rfl⟩
            change (m >>> 1).testBit j.val = true
            rw [Nat.testBit_shiftRight]
            simpa [Nat.add_comm] using h
          · rintro ⟨j', hj', heq⟩
            have hjj := Fin.succ_injective k heq
            subst hjj
            change (m >>> 1).testBit j'.val = true at hj'
            rw [Nat.testBit_shiftRight] at hj'
            simpa [Nat.add_comm] using hj'
      rw [hbi, Finset.card_union_of_disjoint, Finset.card_map]
      · congr 1
        split_ifs <;> simp
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx2 with ⟨j, _, rfl⟩
        split_ifs at hx1
        · exact Fin.succ_ne_zero j (Finset.mem_singleton.mp hx1)
        · exact absurd hx1 (Finset.notMem_empty _)
    rw [hsplit]
    congr 1
    change m &&& 1 = if m.testBit 0 = true then 1 else 0
    rw [Nat.and_one_is_mod, Nat.testBit_zero]
    have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
    have hcases : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hcases with h | h <;> simp [h]

theorem pop_mask_mod1 (m : ℕ) :
    pop (Nat.land m 146) 8 = ((maskToSet m).filter (fun s => s.val % 3 = 1)).card := by
  rw [pop_eq_card]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_maskToSet]
  change (m &&& 146).testBit s.val = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true]
  have h146 : ∀ x : Fin 8, ((146 : ℕ).testBit x.val = true) ↔ x.val % 3 = 1 := by decide +kernel
  rw [h146 s]

theorem pop_mask_mod2 (m : ℕ) :
    pop (Nat.land m 36) 8 = ((maskToSet m).filter (fun s => s.val % 3 = 2)).card := by
  rw [pop_eq_card]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_maskToSet]
  change (m &&& 36).testBit s.val = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true]
  have h36 : ∀ x : Fin 8, ((36 : ℕ).testBit x.val = true) ↔ x.val % 3 = 2 := by decide +kernel
  rw [h36 s]

theorem land_shiftRight_one_eq_one_iff (x k : ℕ) :
    Nat.land (Nat.shiftRight x k) 1 = 1 ↔ x.testBit k = true := by
  change (x >>> k) &&& 1 = 1 ↔ _
  rw [Nat.and_one_is_mod]
  have h0 : (x >>> k).testBit 0 = x.testBit k := by rw [Nat.testBit_shiftRight, Nat.add_zero]
  rw [← h0, Nat.testBit_zero]
  have hlt : (x >>> k) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hc : (x >>> k) % 2 = 0 ∨ (x >>> k) % 2 = 1 := by omega
  rcases hc with h | h <;> simp [h]

theorem colorCount_maskToSet (m : ℕ) :
    colorCount (maskToSet m) =
      (if Nat.land m 7 == 0 then 0 else 1) +
      (if Nat.land m 56 == 0 then 0 else 1) +
      (if Nat.land m 192 == 0 then 0 else 1) := by
  unfold colorCount
  have hsub : (maskToSet m).image (fun s : Fin 8 => s.val / 3) ⊆ ({0, 1, 2} : Finset ℕ) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
    have : s.val / 3 = 0 ∨ s.val / 3 = 1 ∨ s.val / 3 = 2 := by omega
    rcases this with h | h | h <;> simp [h]
  have hcard : ((maskToSet m).image (fun s : Fin 8 => s.val / 3)).card =
      (if 0 ∈ (maskToSet m).image (fun s : Fin 8 => s.val / 3) then 1 else 0) +
      (if 1 ∈ (maskToSet m).image (fun s : Fin 8 => s.val / 3) then 1 else 0) +
      (if 2 ∈ (maskToSet m).image (fun s : Fin 8 => s.val / 3) then 1 else 0) := by
    have hfilt : ((maskToSet m).image (fun s : Fin 8 => s.val / 3)) =
        ({0, 1, 2} : Finset ℕ).filter (fun c => c ∈ (maskToSet m).image (fun s : Fin 8 => s.val / 3)) := by
      ext c; simp only [Finset.mem_filter, iff_and_self]; exact fun hc => hsub hc
    conv_lhs => rw [hfilt, Finset.card_filter]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    omega
  rw [hcard]
  have hmem_iff (c mask : ℕ) (hmlt : mask < 2 ^ 8)
      (hmask : ∀ s : Fin 8, mask.testBit s.val = true ↔ s.val / 3 = c) :
      (c ∈ (maskToSet m).image (fun s : Fin 8 => s.val / 3)) ↔ Nat.land m mask ≠ 0 := by
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨s, hs, rfl⟩
      intro h0
      have htb : (m &&& mask).testBit s.val = false := by
        change (Nat.land m mask).testBit s.val = false; rw [h0]; simp
      rw [Nat.testBit_and, mem_maskToSet.mp hs, (hmask s).mpr rfl] at htb
      exact absurd htb (by decide)
    · intro hne
      have hex : ∃ k : ℕ, (m &&& mask).testBit k = true := by
        by_contra hall; push Not at hall; apply hne
        apply Nat.eq_of_testBit_eq; intro k
        have hk := hall k; simp only [Bool.not_eq_true] at hk; simpa using hk
      rcases hex with ⟨k, hk⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hk
      have hk8 : k < 8 := by
        by_contra hge
        have hlt : mask < 2 ^ k := lt_of_lt_of_le hmlt (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hlt] at hk; exact absurd hk.2 (by decide)
      exact Finset.mem_image.mpr ⟨⟨k, hk8⟩, mem_maskToSet.mpr hk.1, (hmask ⟨k, hk8⟩).mp hk.2⟩
  have h0 := hmem_iff 0 7 (by decide) (by decide +kernel)
  have h1 := hmem_iff 1 56 (by decide) (by decide +kernel)
  have h2 := hmem_iff 2 192 (by decide) (by decide +kernel)
  by_cases c0 : Nat.land m 7 = 0 <;> by_cases c1 : Nat.land m 56 = 0 <;> by_cases c2 : Nat.land m 192 = 0 <;>
    simp_all

theorem indexBitsRayOK_spec {rf h mask12 n : ℕ} (hok : indexBitsRayOK rf h mask12 n = true) :
    ∀ k < n,
      Nat.land (Nat.shiftRight (Nat.shiftRight rf (Nat.mul 20 k)) h) 1 =
        Nat.land (Nat.shiftRight mask12 k) 1 := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [indexBitsRayOK, Bool.and_eq_true] at hok
    intro k hk
    by_cases hkm : k = m
    · subst hkm; exact Nat.eq_of_beq_eq_true hok.1
    · exact ih hok.2 k (by omega)

theorem indexMatchesFormLoop_spec {tri rf idx n : ℕ} (hok : indexMatchesFormLoop tri rf idx n = true) :
    ∀ h < n,
      let t := Nat.land (Nat.shiftRight tri (Nat.mul 9 h)) 511
      let a := Nat.land t 7
      let b := Nat.land (Nat.shiftRight t 3) 7
      let c := Nat.land (Nat.shiftRight t 6) 7
      let slot := Nat.land (Nat.shiftRight idx (Nat.mul 20 h)) 1048575
      a < b ∧ b < c ∧ c ≤ 7 ∧
      Nat.land slot 255 = Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 c)) ∧
      ∀ k < 12,
        Nat.land (Nat.shiftRight (Nat.shiftRight rf (Nat.mul 20 k)) h) 1 =
          Nat.land (Nat.shiftRight (Nat.shiftRight slot 8) k) 1 := by
  induction n with
  | zero => intro h hh; omega
  | succ m ih =>
    simp only [indexMatchesFormLoop, Bool.and_eq_true] at hok
    intro h hh
    by_cases hhm : h = m
    · subst hhm
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact Nat.le_of_ble_eq_true hok.1.1.1.1.1
      · exact Nat.le_of_ble_eq_true hok.1.1.1.1.2
      · exact Nat.le_of_ble_eq_true hok.1.1.1.2
      · exact Nat.eq_of_beq_eq_true hok.1.1.2
      · exact indexBitsRayOK_spec hok.1.2
    · exact ih hok.2 h (by omega)

theorem tri_land511_eq (h : ℕ) :
    let t := Nat.land (Nat.shiftRight triangles (Nat.mul 9 h)) 511
    Nat.land t 7 = (triA h).val ∧
    Nat.land (Nat.shiftRight t 3) 7 = (triB h).val ∧
    Nat.land (Nat.shiftRight t 6) 7 = (triC h).val := by
  have hsh (x s : ℕ) (hs : s ≤ 6) :
      Nat.land (Nat.shiftRight (Nat.land x 511) s) 7 = Nat.land (Nat.shiftRight x s) 7 := by
    apply Nat.eq_of_testBit_eq; intro k
    change (((x &&& (2 ^ 9 - 1)) >>> s) &&& (2 ^ 3 - 1)).testBit k = ((x >>> s) &&& (2 ^ 3 - 1)).testBit k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < 3
    · have hk9 : s + k < 9 := by omega
      simp [hk, hk9]
    · simp [hk]
  exact ⟨by simpa [triA] using hsh _ 0 (by omega), hsh _ 3 (by omega), hsh _ 6 (by omega)⟩

theorem indexSlot_spec (h : ℕ) (hh : h < 20) :
    triA h < triB h ∧ triB h < triC h ∧
    let slot := Nat.land (Nat.shiftRight indexBits (Nat.mul 20 h)) 1048575
    Nat.land slot 255 =
      Nat.lor (Nat.shiftLeft 1 (triA h).val)
        (Nat.lor (Nat.shiftLeft 1 (triB h).val) (Nat.shiftLeft 1 (triC h).val)) ∧
    ∀ k : Fin 12,
      (Nat.shiftRight slot 8).testBit k.val = true ↔
        ordPairMat k (triA h) (triB h) + ordPairMat k (triB h) (triC h) +
          ordPairMat k (triC h) (triA h) ≠ 0 := by
  have him := indexMatchesFormLoop_spec indexBits_from_form h hh
  have ht := tri_land511_eq h
  dsimp only at him ht
  rw [ht.1, ht.2.1, ht.2.2] at him
  refine ⟨him.1, him.2.1, him.2.2.2.1, fun k => ?_⟩
  have hbit := him.2.2.2.2 k.val k.isLt
  have hrf : Nat.land (Nat.shiftRight (Nat.shiftRight rayFlagsAll (Nat.mul 20 k.val)) h) 1 =
      Nat.land (Nat.shiftRight (getRayFlags k.val) h) 1 := by
    unfold getRayFlags
    apply Nat.eq_of_testBit_eq; intro j
    change (((rayFlagsAll >>> (20 * k.val)) >>> h) &&& (2 ^ 1 - 1)).testBit j =
      ((((rayFlagsAll >>> (20 * k.val)) &&& (2 ^ 20 - 1)) >>> h) &&& (2 ^ 1 - 1)).testBit j
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
    by_cases hj : j < 1
    · have hj20 : h + j < 20 := by omega
      simp [hj, hj20]
    · simp [hj]
  rw [hrf, ordRay_flags_spec k h hh] at hbit
  rw [← land_shiftRight_one_eq_one_iff, ← hbit]
  split_ifs with hz <;> simp [hz]

theorem defect_testBit_iff (m : ℕ) (k : Fin 12) :
    ∀ n off : ℕ, off + n ≤ 20 →
      ((defect (Nat.shiftRight indexBits (20 * off)) m n).testBit k.val = true ↔
        ∃ h, off ≤ h ∧ h < off + n ∧
          triA h ∈ maskToSet m ∧ triB h ∈ maskToSet m ∧ triC h ∈ maskToSet m ∧
          ordPairMat k (triA h) (triB h) + ordPairMat k (triB h) (triC h) +
            ordPairMat k (triC h) (triA h) ≠ 0)
  | 0, off, _ => by
    simp only [defect, Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists]
    intro h hh; omega
  | n + 1, off, hle => by
    unfold defect
    dsimp only
    have hsh : Nat.shiftRight (Nat.shiftRight indexBits (20 * off)) 20 =
        Nat.shiftRight indexBits (20 * (off + 1)) := by
      change (indexBits >>> (20 * off)) >>> 20 = indexBits >>> (20 * (off + 1))
      rw [← Nat.shiftRight_add]
      rfl
    rw [hsh]
    change (_ ||| defect (Nat.shiftRight indexBits (20 * (off + 1))) m n).testBit k.val = true ↔ _
    rw [Nat.testBit_lor, Bool.or_eq_true, defect_testBit_iff m k n (off + 1) (by omega)]
    have hslot := indexSlot_spec off (by omega)
    dsimp only at hslot
    have hkey_eq : Nat.land (Nat.shiftRight indexBits (20 * off)) 255 =
        Nat.land (Nat.land (Nat.shiftRight indexBits (Nat.mul 20 off)) 1048575) 255 := by
      apply Nat.eq_of_testBit_eq; intro j
      change (_ &&& (2 ^ 8 - 1)).testBit j = ((_ &&& (2 ^ 20 - 1)) &&& (2 ^ 8 - 1)).testBit j
      simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < 8
      · have hj20 : j < 20 := by omega
        simp [hj, hj20]
      · simp [hj]
    have hmask12_eq : Nat.land (Nat.shiftRight (Nat.shiftRight indexBits (20 * off)) 8) 4095 =
        Nat.shiftRight (Nat.land (Nat.shiftRight indexBits (Nat.mul 20 off)) 1048575) 8 := by
      apply Nat.eq_of_testBit_eq; intro j
      change ((_ >>> 8) &&& (2 ^ 12 - 1)).testBit j = ((_ &&& (2 ^ 20 - 1)) >>> 8).testBit j
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < 12
      · have hj20 : 8 + j < 20 := by omega
        simp [hj, hj20]
      · have hj20 : ¬(8 + j < 20) := by omega
        simp [hj, hj20]
    have hkey_mem : Nat.beq (Nat.land m (Nat.land (Nat.shiftRight indexBits (20 * off)) 255))
          (Nat.land (Nat.shiftRight indexBits (20 * off)) 255) = true ↔
        triA off ∈ maskToSet m ∧ triB off ∈ maskToSet m ∧ triC off ∈ maskToSet m := by
      rw [hkey_eq, hslot.2.2.1]
      have htb_want (j : ℕ) :
          (Nat.lor (Nat.shiftLeft 1 (triA off).val)
            (Nat.lor (Nat.shiftLeft 1 (triB off).val) (Nat.shiftLeft 1 (triC off).val))).testBit j = true ↔
            j = (triA off).val ∨ j = (triB off).val ∨ j = (triC off).val := by
        change ((1 <<< (triA off).val) ||| ((1 <<< (triB off).val) ||| (1 <<< (triC off).val))).testBit j = true ↔ _
        simp only [Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
        omega
      constructor
      · intro hbeq
        have heq := Nat.eq_of_beq_eq_true hbeq
        have hget (s : Fin 8) (hs : s = triA off ∨ s = triB off ∨ s = triC off) : s ∈ maskToSet m := by
          rw [mem_maskToSet]
          have h1 := congrArg (fun x => x.testBit s.val) heq
          have h2 : (Nat.lor (Nat.shiftLeft 1 (triA off).val)
            (Nat.lor (Nat.shiftLeft 1 (triB off).val) (Nat.shiftLeft 1 (triC off).val))).testBit s.val = true :=
            (htb_want s.val).mpr (by rcases hs with rfl | rfl | rfl <;> simp)
          change (m &&& _).testBit s.val = _ at h1
          rw [Nat.testBit_and, h2, Bool.and_true] at h1
          exact h1
        exact ⟨hget _ (Or.inl rfl), hget _ (Or.inr (Or.inl rfl)), hget _ (Or.inr (Or.inr rfl))⟩
      · rintro ⟨ha, hb, hc⟩
        rw [Nat.beq_eq]
        apply Nat.eq_of_testBit_eq
        intro j
        change (m &&& _).testBit j = _
        rw [Nat.testBit_and]
        cases hkj : (Nat.lor (Nat.shiftLeft 1 (triA off).val)
            (Nat.lor (Nat.shiftLeft 1 (triB off).val) (Nat.shiftLeft 1 (triC off).val))).testBit j
        · simp
        · rw [Bool.and_true]
          rcases (htb_want j).mp hkj with rfl | rfl | rfl
          · exact mem_maskToSet.mp ha
          · exact mem_maskToSet.mp hb
          · exact mem_maskToSet.mp hc
    have hhead : (if Nat.beq (Nat.land m (Nat.land (Nat.shiftRight indexBits (20 * off)) 255))
          (Nat.land (Nat.shiftRight indexBits (20 * off)) 255) = true
        then Nat.land (Nat.shiftRight (Nat.shiftRight indexBits (20 * off)) 8) 4095 else 0).testBit k.val = true ↔
        triA off ∈ maskToSet m ∧ triB off ∈ maskToSet m ∧ triC off ∈ maskToSet m ∧
        ordPairMat k (triA off) (triB off) + ordPairMat k (triB off) (triC off) +
          ordPairMat k (triC off) (triA off) ≠ 0 := by
      by_cases hkm : Nat.beq (Nat.land m (Nat.land (Nat.shiftRight indexBits (20 * off)) 255))
          (Nat.land (Nat.shiftRight indexBits (20 * off)) 255) = true
      · rw [ite_eq_left hkm, hmask12_eq, hslot.2.2.2 k]
        rcases hkey_mem.mp hkm with ⟨ha, hb, hc⟩
        simp [ha, hb, hc]
      · rw [ite_eq_right hkm, Nat.zero_testBit]
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨ha, hb, hc, _⟩
        exact hkm (hkey_mem.mpr ⟨ha, hb, hc⟩)
    rw [hhead]
    constructor
    · rintro (⟨ha, hb, hc, hnz⟩ | ⟨h, hlo, hhi, ha, hb, hc, hnz⟩)
      · exact ⟨off, le_refl _, by omega, ha, hb, hc, hnz⟩
      · exact ⟨h, by omega, by omega, ha, hb, hc, hnz⟩
    · rintro ⟨h, hlo, hhi, ha, hb, hc, hnz⟩
      by_cases hoff : h = off
      · subst hoff; exact Or.inl ⟨ha, hb, hc, hnz⟩
      · exact Or.inr ⟨h, by omega, by omega, ha, hb, hc, hnz⟩

theorem hasTriple_spec {a b c n : ℕ} (ha : a < 8) (hb : b < 8) (hc : c < 8)
    (h : hasTriple triangles a b c n = true) :
    ∃ hIdx < n, (triA hIdx).val = a ∧ (triB hIdx).val = b ∧ (triC hIdx).val = c := by
  induction n with
  | zero => simp [hasTriple] at h
  | succ m ih =>
    simp only [hasTriple, Bool.or_eq_true] at h
    rcases h with heq | hrest
    · have ht := Nat.eq_of_beq_eq_true heq
      have htri := tri_land511_eq m
      dsimp only at htri
      refine ⟨m, Nat.lt_succ_self m, ?_, ?_, ?_⟩
      · rw [← htri.1, ht]
        change (a + 8 * b + 64 * c) &&& (2 ^ 3 - 1) = a
        rw [Nat.and_two_pow_sub_one_eq_mod]; omega
      · rw [← htri.2.1, ht]
        change ((a + 8 * b + 64 * c) >>> 3) &&& (2 ^ 3 - 1) = b
        rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]; omega
      · rw [← htri.2.2, ht]
        change ((a + 8 * b + 64 * c) >>> 6) &&& (2 ^ 3 - 1) = c
        rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]; omega
    · rcases ih hrest with ⟨hIdx, hh, h1, h2, h3⟩
      exact ⟨hIdx, by omega, h1, h2, h3⟩

theorem triplesCoverMaskLoop_spec {m n : ℕ} (hok : triplesCoverMaskLoop triangles m n = true) :
    ∀ a b c : Fin 8, 64 * a.val + 8 * b.val + c.val < n →
      a < b → b < c → a ∈ maskToSet m → b ∈ maskToSet m → c ∈ maskToSet m →
      ∃ hIdx < 20, triA hIdx = a ∧ triB hIdx = b ∧ triC hIdx = c := by
  induction n with
  | zero => intro _ _ _ hlt; omega
  | succ k ih =>
    simp only [triplesCoverMaskLoop, Bool.and_eq_true] at hok
    intro a b c hlt hab hbc ha hb hc
    by_cases heq : 64 * a.val + 8 * b.val + c.val = k
    · have hdiv64 : k / 64 = a.val := by omega
      have hrem : k % 64 = 8 * b.val + c.val := by omega
      have hdiv8 : (k % 64) / 8 = b.val := by omega
      have hmod8 : (k % 64) % 8 = c.val := by omega
      have hbit (s : Fin 8) (hs : s ∈ maskToSet m) : Nat.land (Nat.shiftRight m s.val) 1 = 1 :=
        (land_shiftRight_one_eq_one_iff m s.val).mpr (mem_maskToSet.mp hs)
      have hcond : ((((k.div 64 + 1).ble ((k.mod 64).div 8) = true ∧
          ((k.mod 64).div 8 + 1).ble ((k.mod 64).mod 8) = true) ∧
          ((m.shiftRight (k.div 64)).land 1).beq 1 = true) ∧
          ((m.shiftRight ((k.mod 64).div 8)).land 1).beq 1 = true) ∧
          ((m.shiftRight ((k.mod 64).mod 8)).land 1).beq 1 = true := by
        change ((((k / 64 + 1).ble ((k % 64) / 8) = true ∧
          ((k % 64) / 8 + 1).ble ((k % 64) % 8) = true) ∧
          ((m.shiftRight (k / 64)).land 1).beq 1 = true) ∧
          ((m.shiftRight ((k % 64) / 8)).land 1).beq 1 = true) ∧
          ((m.shiftRight ((k % 64) % 8)).land 1).beq 1 = true
        rw [hdiv64, hdiv8, hmod8, hbit a ha, hbit b hb, hbit c hc]
        simp only [Nat.ble_eq]
        exact ⟨⟨⟨⟨hab, hbc⟩, rfl⟩, rfl⟩, rfl⟩
      have hht := hok.1
      rw [ite_eq_left hcond] at hht
      change hasTriple triangles (k / 64) ((k % 64) / 8) ((k % 64) % 8) 20 = true at hht
      rw [hdiv64, hdiv8, hmod8] at hht
      rcases hasTriple_spec a.isLt b.isLt c.isLt hht with ⟨hIdx, hh, h1, h2, h3⟩
      exact ⟨hIdx, hh, Fin.ext h1, Fin.ext h2, Fin.ext h3⟩
    · exact ih hok.2 a b c (by omega) hab hbc ha hb hc

theorem triplesComplete_spec {n : ℕ} (hok : triplesComplete triangles dictionary n = true) :
    ∀ m < n, dictEntry dictionary m ≠ 0 →
      ∀ a b c : Fin 8, a < b → b < c →
        a ∈ maskToSet m → b ∈ maskToSet m → c ∈ maskToSet m →
        ∃ hIdx < 20, triA hIdx = a ∧ triB hIdx = b ∧ triC hIdx = c := by
  induction n with
  | zero => intro m hm; omega
  | succ k ih =>
    simp only [triplesComplete, Bool.and_eq_true] at hok
    intro m hm hne
    by_cases hmk : m = k
    · subst hmk
      have hnb : Nat.beq (dictEntry dictionary m) 0 = false :=
        Bool.eq_false_iff.mpr fun h => hne (Nat.eq_of_beq_eq_true h)
      have hc := hok.1
      rw [hnb] at hc
      exact fun a b c hab hbc ha hb hc' =>
        triplesCoverMaskLoop_spec hc a b c (by omega) hab hbc ha hb hc'
    · exact ih hok.2 m (by omega) hne

theorem dictCertify_spec {n : ℕ} (hok : dictCertify indexBits dictionary n = true) :
    ∀ m < n, dictEntry dictionary m ≠ 0 →
      1 ≤ m ∧ pop m 8 ≤ 4 ∧ pop (Nat.land m 146) 8 ≤ 1 ∧ pop (Nat.land m 36) 8 ≤ 1 ∧
      dictEntry dictionary m = dictValue indexBits m := by
  induction n with
  | zero => intro m hm; omega
  | succ k ih =>
    simp only [dictCertify, Bool.and_eq_true] at hok
    intro m hm hne
    by_cases hmk : m = k
    · subst hmk
      have hnb : Nat.beq (dictEntry dictionary m) 0 = false :=
        Bool.eq_false_iff.mpr fun h => hne (Nat.eq_of_beq_eq_true h)
      have hc := hok.1
      simp only [hnb, Bool.false_or, Bool.and_eq_true] at hc
      exact ⟨Nat.le_of_ble_eq_true hc.1.1.1.1,
        Nat.le_of_ble_eq_true hc.1.1.1.2,
        Nat.le_of_ble_eq_true hc.1.1.2,
        Nat.le_of_ble_eq_true hc.1.2,
        Nat.eq_of_beq_eq_true hc.2⟩
    · exact ih hok.2 m (by omega) hne

theorem dictionary_spec (m : ℕ) (hm : m < 256) (hne : dictEntry dictionary m ≠ 0) :
    validDirSet (maskToSet m) ∧
    dictEntry dictionary m =
      subsetLossA (maskToSet m) + Nat.shiftLeft (subsetLossB (maskToSet m)) 64 + 1 := by
  have hc := dictCertify_spec dict_valid m hm hne
  have htr := triplesComplete_spec dict_triples_complete m hm hne
  have hcard_pos : 1 ≤ (maskToSet m).card := by
    by_contra h0
    have hcard0 : (maskToSet m).card = 0 := by omega
    have hemp : maskToSet m = ∅ := Finset.card_eq_zero.mp hcard0
    have hm0 : m = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 8
      · have hnot : (⟨k, hk⟩ : Fin 8) ∉ maskToSet m := by rw [hemp]; exact Finset.notMem_empty _
        rw [mem_maskToSet, Bool.not_eq_true] at hnot
        simpa using hnot
      · have hlt : m < 2 ^ k :=
          lt_of_lt_of_le (show m < 2 ^ 8 by omega) (Nat.pow_le_pow_right (by decide) (by omega))
        simpa using Nat.testBit_lt_two_pow hlt
    omega
  have hpop8 : pop m 8 = (maskToSet m).card := pop_eq_card m 8
  have hvalid : validDirSet (maskToSet m) := by
    refine ⟨hcard_pos, ?_, ?_, ?_⟩
    · rw [← hpop8]; exact hc.2.1
    · rw [← pop_mask_mod1]; exact hc.2.2.1
    · rw [← pop_mask_mod2]; exact hc.2.2.2.1
  have hdef_iff (k : Fin 12) :
      (defect indexBits m 20).testBit k.val = true ↔ hasActiveTriple k (maskToSet m) := by
    have hd := defect_testBit_iff m k 20 0 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add, Nat.zero_le, true_and] at hd
    change (defect indexBits m 20).testBit k.val = true ↔ _ at hd
    rw [hd]
    constructor
    · rintro ⟨hIdx, hh, ha, hb, hc', hnz⟩
      have hslot := indexSlot_spec hIdx hh
      exact ⟨triA hIdx, ha, triB hIdx, hb, triC hIdx, hc', hslot.1, hslot.2.1, hnz⟩
    · rintro ⟨a, ha, b, hb, c, hc', hab, hbc, hnz⟩
      rcases htr a b c hab hbc ha hb hc' with ⟨hIdx, hh, rfl, rfl, rfl⟩
      exact ⟨hIdx, hh, ha, hb, hc', hnz⟩
  have hg12 : pop (defect indexBits m 20) 12 =
      (Finset.univ.filter (fun k : Fin 12 => hasActiveTriple k (maskToSet m))).card := by
    rw [pop_eq_card]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdef_iff]
  have hg4 : pop (Nat.land (defect indexBits m 20) 15) 4 =
      (Finset.univ.filter (fun k : Fin 12 => k.val < 4 ∧ hasActiveTriple k (maskToSet m))).card := by
    rw [pop_eq_card]
    refine Finset.card_bij (fun (i : Fin 4) _ => (⟨i.val, by omega⟩ : Fin 12)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨i.isLt, (hdef_iff ⟨i.val, by omega⟩).mp ?_⟩
      change ((defect indexBits m 20) &&& 15).testBit i.val = true at hi
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      exact hi.1
    · intro i1 _ i2 _ heq
      exact Fin.ext (congrArg (fun x : Fin 12 => x.val) heq)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨⟨k.val, hk.1⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change ((defect indexBits m 20) &&& (2 ^ 4 - 1)).testBit k.val = true
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, (hdef_iff k).mpr hk.2]
      simp [hk.1]
  refine ⟨hvalid, ?_⟩
  rw [hc.2.2.2.2]
  unfold dictValue subsetLossA subsetLossB
  dsimp only
  rw [hpop8, ← colorCount_maskToSet m, hg12, hg4]

end BorderedRank

end OddSpectrum.Upper.Block11D
