import Mathlib
import Conjectures.CenterManuscripts.QuinticFixedEquation.Crit
import Conjectures.CenterManuscripts.QuinticFixedEquation.Bool
import Conjectures.CenterManuscripts.QuinticFixedEquation.Points

/-! The subalgebra A' cut out by the second digit conditions, and the forward direction (P10). -/

open Polynomial

namespace QFE
noncomputable section

def good (k : ℕ) (z : EN k 3) : Prop :=
  ∃ (g : ℚ) (v : ℚ[X]), v.natDegree < dd k ∧ lin k v ∧ z = mkN k 3 (C g + Jq k ^ 2 * v)

theorem good_add (k : ℕ) (a b : EN k 3) (ha : good k a) (hb : good k b) : good k (a + b) := by
  obtain ⟨g1, v1, d1, l1, rfl⟩ := ha
  obtain ⟨g2, v2, d2, l2, rfl⟩ := hb
  refine ⟨g1 + g2, v1 + v2, lt_of_le_of_lt (natDegree_add_le _ _) (max_lt d1 d2),
    lin_add k _ _ l1 l2, ?_⟩
  rw [← map_add, C_add]; congr 1; ring

theorem good_mul (k : ℕ) (a b : EN k 3) (ha : good k a) (hb : good k b) : good k (a * b) := by
  obtain ⟨g1, v1, d1, l1, rfl⟩ := ha
  obtain ⟨g2, v2, d2, l2, rfl⟩ := hb
  refine ⟨g1 * g2, C g1 * v2 + C g2 * v1, lt_of_le_of_lt (natDegree_add_le _ _)
    (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) d2) (lt_of_le_of_lt (natDegree_C_mul_le _ _) d1)),
    lin_add k _ _ (lin_smul k _ _ l2) (lin_smul k _ _ l1), ?_⟩
  rw [← map_mul, mkN_eq_iff]
  exact ⟨Jq k * v1 * v2, by rw [C_mul]; ring⟩

theorem good_int (k : ℕ) (r : ℤ) : good k (r : EN k 3) :=
  ⟨r, 0, by rw [natDegree_zero]; exact dd_pos k, lin_zero k, by simp⟩

theorem ap_mul (k : ℕ) (a b : BB k) (ha : good k (rhoN k 3 a)) (hb : good k (rhoN k 3 b)) :
    good k (rhoN k 3 (a * b)) := by
  rw [map_mul]; exact good_mul k _ _ ha hb

theorem ap_add (k : ℕ) (a b : BB k) (ha : good k (rhoN k 3 a)) (hb : good k (rhoN k 3 b)) :
    good k (rhoN k 3 (a + b)) := by
  rw [map_add]; exact good_add k _ _ ha hb

theorem ap_alg (k : ℕ) (r : ℤ) : good k (rhoN k 3 (algebraMap ℤ (BB k) r)) := by
  rw [eq_intCast, map_intCast]; exact good_int k r

def Ap (k : ℕ) : Subalgebra ℤ (BB k) :=
  { carrier := {b | good k (rhoN k 3 b)}
    mul_mem' := fun {a b} ha hb => ap_mul k a b ha hb, add_mem' := fun {a b} ha hb => ap_add k a b ha hb
    algebraMap_mem' := fun r => ap_alg k r }

theorem mem_Ap (k : ℕ) (b : BB k) : b ∈ Ap k ↔ good k (rhoN k 3 b) := Iff.rfl

theorem solve17 (k : ℕ) (z : EN k 3) (a : ℕ) (P : ℚ[X]) (h : (a : EN k 3) + 17 * z = mkN k 3 P) :
    z = mkN k 3 (C (1 / 17) * (P - C (a : ℚ))) := by
  have h17 : mkN k 3 (C (1 / 17)) * 17 = 1 := by
    rw [← map_ofNat (mkN k 3) 17, ← map_ofNat C 17, ← map_mul, ← C_mul]; norm_num
  rw [map_mul, map_sub, ← h]
  have ha : mkN k 3 (C (a : ℚ)) = (a : EN k 3) := by
    rw [← map_natCast (mkN k 3) a, ← map_natCast C a]
  rw [ha]
  linear_combination (-z) * h17

theorem rho2_Un (k : ℕ) (n : Fin k → ℤ) :
    rhoN k 2 (Un k n) = mkN k 2 (1 + Jq k * Lp k (-1) n) := by
  rw [Un_form, rho2_unit, ev]
  congr 1
  norm_num

theorem rho3_Un (k : ℕ) (n : Fin k → ℤ) :
    ∃ M, rhoN k 3 (Un k n) = mkN k 3 (1 + Jq k * Lp k (-1) n + Jq k ^ 2 * M) :=
  lift2 k _ _ (by rw [pr32_rho, rho2_Un])

theorem rho3_Xn (k : ℕ) (n : Fin k → ℤ) :
    rhoN k 3 (Xn k n) = mkN k 3 (C (-7 / 17) + Jq k ^ 2 * (C (-1 / 17) * (Lp k (-1) n) ^ 2)) := by
  obtain ⟨M, hM⟩ := rho3_Un k n
  have h := jetx k _ _ _ _ hM (Un_x k n)
  rw [map_add, map_mul, map_ofNat, map_ofNat] at h
  have h' := solve17 k (rhoN k 3 (Xn k n)) 7 (-(Jq k ^ 2 * (Lp k (-1) n) ^ 2)) (by rw [← h]; norm_num)
  rw [h']
  congr 1
  rw [show (C (-7 / 17) : ℚ[X]) = C (1 / 17) * C (-7) by rw [← C_mul]; norm_num,
    show (C (-1 / 17) : ℚ[X]) = C (1 / 17) * C (-1) by rw [← C_mul]; norm_num]
  simp only [map_neg, map_one, Nat.cast_ofNat]
  ring

theorem rho3_Yn (k : ℕ) (n : Fin k → ℤ) :
    rhoN k 3 (Yn k n) = mkN k 3 (C (-14 / 17) + Jq k ^ 2 * 0) := by
  obtain ⟨M, hM⟩ := rho3_Un k n
  have h := jety k _ _ _ _ hM (Un_y k n)
  rw [map_add, map_mul, map_ofNat, map_ofNat] at h
  have h' := solve17 k (rhoN k 3 (Yn k n)) 14 0 (by rw [map_zero, ← h]; norm_num)
  rw [h']
  congr 1
  rw [show (C (-14 / 17) : ℚ[X]) = C (1 / 17) * C (-14) by rw [← C_mul]; norm_num]
  simp only [map_neg, Nat.cast_ofNat]
  ring

theorem Xn_mem (k : ℕ) (n : Fin k → ℤ) (hn : lin k (C (-1 / 17) * (Lp k (-1) n) ^ 2)) :
    Xn k n ∈ Ap k :=
  ⟨-7 / 17, _, lt_of_le_of_lt (natDegree_C_mul_le _ _) (Lsq_natDeg k (-1) n), hn, rho3_Xn k n⟩

theorem Yn_mem (k : ℕ) (n : Fin k → ℤ) : Yn k n ∈ Ap k :=
  ⟨-14 / 17, 0, by rw [natDegree_zero]; exact dd_pos k, lin_zero k, rho3_Yn k n⟩

theorem Xn_inj (k : ℕ) (n n' : Fin k → ℤ) (h : Xn k n = Xn k n') : n = n' := by
  have e := congrArg (rhoN k 3) h
  rw [rho3_Xn, rho3_Xn, mkN_eq_iff] at e
  have e' : mkN k 3 (0 + Jq k * 0 + Jq k ^ 2 *
      (C (-1 / 17) * (Lp k (-1) n) ^ 2 - C (-1 / 17) * (Lp k (-1) n') ^ 2)) = 0 := by
    rw [mkN_eq_zero]
    convert e using 1
    ring
  have hd : (C (-1 / 17) * (Lp k (-1) n) ^ 2 - C (-1 / 17) * (Lp k (-1) n') ^ 2).degree <
      (Jq k).degree := by
    apply deg_lt_of_natDeg
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_) <;>
      exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (Lsq_natDeg k (-1) _)
  have h0 : (0 : ℚ[X]).degree < (Jq k).degree := by
    rw [degree_zero]; exact WithBot.bot_lt_iff_ne_bot.mpr (by rw [Jq_degree]; simp)
  obtain ⟨-, -, h2⟩ := digits3 k 0 0 _ h0 h0 hd e'
  funext i
  have := congrArg (fun p : ℚ[X] => p.coeff (3 ^ (i : ℕ))) h2
  simp only [coeff_sub, coeff_C_mul, Lsq_c1, coeff_zero] at this
  have h3 : ((n i : ℤ) : ℚ) = ((n' i : ℤ) : ℚ) := by linear_combination (17 / 2) * this
  exact_mod_cast h3

end
end QFE
