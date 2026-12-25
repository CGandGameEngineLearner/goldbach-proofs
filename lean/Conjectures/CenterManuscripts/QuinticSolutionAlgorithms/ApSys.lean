import Mathlib
import Conjectures.CenterManuscripts.QuinticNormalParameter
import Conjectures.CenterManuscripts.QuinticFixedEquation.Back
import Conjectures.CenterManuscripts.QuinticFixedEquation.Count
import Conjectures.CenterManuscripts.QuinticSolutionAlgorithms.CircuitComp

open Polynomial QFE

namespace QuinticSolAlg

noncomputable section

/-! ## Cross-term coefficient of `(Lp k (-1) n)^2` -/

lemma base3_pair_eq_aux {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : 3 ^ a + 3 ^ b = 3 ^ c + 3 ^ d) : a = c ∧ b = d := by
  have hlt_pow : ∀ x y : ℕ, x < y → 3 ^ x + 3 ^ x < 3 ^ y := by
    intro x y hxy
    have h1 : 3 ^ (x + 1) ≤ 3 ^ y := Nat.pow_le_pow_right (by decide) hxy
    rw [pow_succ] at h1
    have hpos : 0 < 3 ^ x := by positivity
    omega
  have hbd : b = d := by
    rcases lt_trichotomy b d with h1 | h1 | h1
    · exfalso
      have hle : 3 ^ a ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hab
      have h2 := hlt_pow b d h1
      have hpos : 0 < 3 ^ c := by positivity
      omega
    · exact h1
    · exfalso
      have hle : 3 ^ c ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hcd
      have h2 := hlt_pow d b h1
      have hpos : 0 < 3 ^ a := by positivity
      omega
  subst hbd
  have hac : 3 ^ a = 3 ^ c := by omega
  exact ⟨Nat.pow_right_injective (by decide : 1 < 3) hac, rfl⟩

lemma base3_single_ne_pair_aux (a b c : ℕ) : 3 ^ a ≠ 3 ^ b + 3 ^ c := by
  have hodd : ∀ x : ℕ, Odd (3 ^ x) := fun x => Odd.pow (by decide : Odd 3)
  intro h
  have hev : Even (3 ^ b + 3 ^ c) := (hodd b).add_odd (hodd c)
  rw [← h] at hev
  exact (Nat.not_even_iff_odd.mpr (hodd a)) hev

lemma Lsq_c12 (k : ℕ) (n : Fin k → ℤ) {i j : Fin k} (hij : i < j) :
    ((Lp k (-1) n) ^ 2).coeff (3 ^ i.val + 3 ^ j.val) = 8 * (n i : ℚ) * (n j : ℚ) := by
  classical
  have hLp : Lp k (-1) n = C (-1 / 2 : ℚ) + ∑ a : Fin k, C (2 * (n a : ℚ)) * X ^ (3 ^ a.val) := by
    unfold Lp
    simp only [Int.cast_neg, Int.cast_one, neg_div]
  set S : ℚ[X] := ∑ a : Fin k, C (2 * (n a : ℚ)) * X ^ (3 ^ a.val)
  have hS_coeff : ∀ d : ℕ, S.coeff d = ∑ a : Fin k, if d = 3 ^ a.val then 2 * (n a : ℚ) else 0 := by
    intro d
    simp only [S, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  have hS_sq : ∀ d : ℕ, (S * S).coeff d =
      ∑ a : Fin k, ∑ b : Fin k,
        if d = 3 ^ a.val + 3 ^ b.val then (2 * (n a : ℚ)) * (2 * (n b : ℚ)) else 0 := by
    intro d
    unfold S
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hmul : (C (2 * (n a : ℚ)) * X ^ (3 ^ a.val)) * (C (2 * (n b : ℚ)) * X ^ (3 ^ b.val)) =
        C ((2 * (n a : ℚ)) * (2 * (n b : ℚ))) * X ^ (3 ^ a.val + 3 ^ b.val) := by
      simp only [C_mul, pow_add]; ring
    rw [hmul, coeff_C_mul, coeff_X_pow]
    split_ifs <;> ring
  have h0 : 3 ^ i.val + 3 ^ j.val ≠ 0 := by positivity
  have hlin0 : S.coeff (3 ^ i.val + 3 ^ j.val) = 0 := by
    rw [hS_coeff]
    exact Finset.sum_eq_zero fun a _ => ite_eq_right_iff.mpr fun h =>
      absurd h.symm (base3_single_ne_pair_aux a.val i.val j.val)
  have hsq_val : (S * S).coeff (3 ^ i.val + 3 ^ j.val) = 8 * (n i : ℚ) * (n j : ℚ) := by
    rw [hS_sq]
    have hhit : ∀ a b : Fin k,
        (3 ^ i.val + 3 ^ j.val = 3 ^ a.val + 3 ^ b.val) ↔ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
      intro a b
      constructor
      · intro h
        rcases le_total a.val b.val with hab | hba
        · obtain ⟨h1, h2⟩ := base3_pair_eq_aux (le_of_lt hij) hab h
          exact Or.inl ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
        · rw [add_comm (3 ^ a.val)] at h
          obtain ⟨h1, h2⟩ := base3_pair_eq_aux (le_of_lt hij) hba h
          exact Or.inr ⟨Fin.ext h2.symm, Fin.ext h1.symm⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact add_comm _ _
    have houter : ∀ a : Fin k,
        (∑ b : Fin k, if 3 ^ i.val + 3 ^ j.val = 3 ^ a.val + 3 ^ b.val
          then (2 * (n a : ℚ)) * (2 * (n b : ℚ)) else 0) =
        (if a = i then (2 * (n i : ℚ)) * (2 * (n j : ℚ)) else 0) +
        (if a = j then (2 * (n j : ℚ)) * (2 * (n i : ℚ)) else 0) := by
      intro a
      simp only [hhit a]
      by_cases hai : a = i
      · subst hai
        have hij' : a ≠ j := ne_of_lt hij
        simp [hij', Fintype.sum_ite_eq']
      · by_cases haj : a = j
        · subst haj
          have hji' : a ≠ i := ne_of_gt hij
          simp [hai, hji', Fintype.sum_ite_eq']
        · simp [hai, haj]
    rw [Finset.sum_congr rfl (fun a _ => houter a), Finset.sum_add_distrib,
      Fintype.sum_ite_eq', Fintype.sum_ite_eq']
    ring
  rw [hLp, sq, add_mul, mul_add, mul_add, coeff_add, coeff_add, coeff_add,
    coeff_C_mul, coeff_C_mul, coeff_mul_C, coeff_C, ite_eq_right_iff.mpr (fun h => absurd h h0),
    hlin0, hsq_val]
  ring

/-! ## Polynomial linear predicate `sysPred` on the `Jq^2` digit `v : ℚ[X]` -/

def gatePred (g : RawGate) (v : ℚ[X]) : Prop :=
  if g.1 = 0 then v.coeff (3 ^ g.2.1) + 8 * (g.2.2.2.2 : ℚ) * v.coeff 0 = 0
  else if g.1 = 1 then v.coeff (3 ^ g.2.1) - v.coeff (3 ^ g.2.2.1) - v.coeff (3 ^ g.2.2.2.1) = 0
  else if g.1 = 2 then 2 * v.coeff (3 ^ g.2.1) + v.coeff (2 * 3 ^ g.2.2.1) = 0
  else if g.1 = 3 then 4 * v.coeff (3 ^ g.2.1) + v.coeff (3 ^ g.2.2.1 + 3 ^ g.2.2.2.1) = 0
  else True

def sysPred (s : Sys) (v : ℚ[X]) : Prop :=
  (∀ g ∈ (compileSys s).1.2, gatePred g v) ∧
  (∀ w ∈ (compileSys s).2, v.coeff (3 ^ w) = 0)

lemma sysPred_zero (s : Sys) : sysPred s 0 := by
  refine ⟨fun g _ => ?_, fun w _ => by simp⟩
  unfold gatePred
  split_ifs <;> simp

lemma sysPred_add (s : Sys) {v w : ℚ[X]} (hv : sysPred s v) (hw : sysPred s w) :
    sysPred s (v + w) := by
  refine ⟨fun g hg => ?_, fun u hu => by rw [coeff_add, hv.2 u hu, hw.2 u hu, add_zero]⟩
  have h1 := hv.1 g hg
  have h2 := hw.1 g hg
  unfold gatePred at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> simp only [coeff_add] <;> first | trivial | linarith

lemma sysPred_smul (s : Sys) (c : ℚ) {v : ℚ[X]} (hv : sysPred s v) :
    sysPred s (C c * v) := by
  refine ⟨fun g hg => ?_, fun u hu => by rw [coeff_C_mul, hv.2 u hu, mul_zero]⟩
  have h1 := hv.1 g hg
  unfold gatePred at h1 ⊢
  split_ifs at h1 ⊢ <;> simp only [coeff_C_mul] <;> first | trivial | linear_combination c * h1

lemma sysPred_Lsq_iff (s : Sys) (n : Fin (compiledN s) → ℤ) :
    sysPred s (C (-1 / 17 : ℚ) * (Lp (compiledN s) (-1) n) ^ 2) ↔
    (∀ g ∈ (compileSys s).1.2, rawGateHolds n g) ∧
    (∀ w ∈ (compileSys s).2, ∀ hw : w < compiledN s, n ⟨w, hw⟩ = 0) := by
  obtain ⟨hwf, hws_lt, _⟩ := compileSys_spec s
  let N := compiledN s
  have hN_eq : (compileSys s).1.2.length + s.1 = compiledN s := hwf.2.1
  set gs := (compileSys s).1.2
  have hrev_len : gs.reverse.length = gs.length := List.length_reverse
  constructor
  · rintro ⟨hg, hw⟩
    refine ⟨fun g hgmem => ?_, fun w hwmem hwlt => ?_⟩
    · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hgmem)
      rw [hrev_len] at hidx
      have hgk := hwf.2.2 idx hidx
      dsimp only at hgk
      rw [hget] at hgk
      have hpred := hg g hgmem
      have hkN : g.2.1 < compiledN s := by omega
      unfold gatePred at hpred
      unfold rawGateHolds
      rcases hgk.2 with h0 | ⟨h1, hi, hj⟩ | ⟨h2, hi⟩ | ⟨h3, hij, hj⟩
      · simp only [h0, ↓reduceIte, coeff_C_mul] at hpred
        rw [show g.2.1 = (⟨g.2.1, hkN⟩ : Fin (compiledN s)).val from rfl, Lsq_c1, Lsq_c0] at hpred
        simp only [hkN, ↓reduceDIte, h0, ↓reduceIte]
        have hQ : (n ⟨g.2.1, hkN⟩ : ℚ) = (g.2.2.2.2 : ℚ) := by linarith
        exact_mod_cast hQ
      · have hiN : g.2.2.1 < compiledN s := lt_trans hi hkN
        have hjN : g.2.2.2.1 < compiledN s := lt_trans hj hkN
        simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, coeff_C_mul] at hpred
        rw [show g.2.1 = (⟨g.2.1, hkN⟩ : Fin (compiledN s)).val from rfl,
          show g.2.2.1 = (⟨g.2.2.1, hiN⟩ : Fin (compiledN s)).val from rfl,
          show g.2.2.2.1 = (⟨g.2.2.2.1, hjN⟩ : Fin (compiledN s)).val from rfl,
          Lsq_c1, Lsq_c1, Lsq_c1] at hpred
        simp only [hkN, ↓reduceDIte, h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hiN, hjN]
        have hQ : (n ⟨g.2.1, hkN⟩ : ℚ) = (n ⟨g.2.2.1, hiN⟩ : ℚ) + (n ⟨g.2.2.2.1, hjN⟩ : ℚ) := by
          linarith
        exact_mod_cast hQ
      · have hiN : g.2.2.1 < compiledN s := lt_trans hi hkN
        simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
          coeff_C_mul] at hpred
        rw [show g.2.1 = (⟨g.2.1, hkN⟩ : Fin (compiledN s)).val from rfl,
          show g.2.2.1 = (⟨g.2.2.1, hiN⟩ : Fin (compiledN s)).val from rfl, Lsq_c1, Lsq_c2] at hpred
        simp only [hkN, ↓reduceDIte, h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          ↓reduceIte, hiN]
        have hQ : (n ⟨g.2.1, hkN⟩ : ℚ) = (n ⟨g.2.2.1, hiN⟩ : ℚ) ^ 2 := by linarith
        exact_mod_cast hQ
      · have hiN : g.2.2.1 < compiledN s := lt_trans (lt_trans hij hj) hkN
        have hjN : g.2.2.2.1 < compiledN s := lt_trans hj hkN
        simp only [h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, coeff_C_mul] at hpred
        have hlt_fin : (⟨g.2.2.1, hiN⟩ : Fin (compiledN s)) < ⟨g.2.2.2.1, hjN⟩ := hij
        rw [show g.2.1 = (⟨g.2.1, hkN⟩ : Fin (compiledN s)).val from rfl,
          show g.2.2.1 = (⟨g.2.2.1, hiN⟩ : Fin (compiledN s)).val from rfl,
          show g.2.2.2.1 = (⟨g.2.2.2.1, hjN⟩ : Fin (compiledN s)).val from rfl,
          Lsq_c1, Lsq_c12 (compiledN s) n hlt_fin] at hpred
        simp only [hkN, ↓reduceDIte, h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hiN, hjN]
        have hQ : (n ⟨g.2.1, hkN⟩ : ℚ) = (n ⟨g.2.2.1, hiN⟩ : ℚ) * (n ⟨g.2.2.2.1, hjN⟩ : ℚ) := by
          linarith
        exact_mod_cast hQ
    · have h0 := hw w hwmem
      rw [coeff_C_mul, show w = (⟨w, hwlt⟩ : Fin (compiledN s)).val from rfl, Lsq_c1] at h0
      have hQ : (n ⟨w, hwlt⟩ : ℚ) = 0 := by linarith
      exact_mod_cast hQ
  · rintro ⟨hg, hw⟩
    refine ⟨fun g hgmem => ?_, fun w hwmem => ?_⟩
    · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hgmem)
      rw [hrev_len] at hidx
      have hgk := hwf.2.2 idx hidx
      dsimp only at hgk
      rw [hget] at hgk
      have hhold := hg g hgmem
      have hkN : g.2.1 < compiledN s := by omega
      unfold rawGateHolds at hhold
      unfold gatePred
      rcases hgk.2 with h0 | ⟨h1, hi, hj⟩ | ⟨h2, hi⟩ | ⟨h3, hij, hj⟩
      · simp only [hkN, ↓reduceDIte, h0, ↓reduceIte] at hhold
        simp only [h0, ↓reduceIte, coeff_C_mul]
        rw [show g.2.1 = (⟨g.2.1, hkN⟩ : Fin (compiledN s)).val from rfl, Lsq_c1, Lsq_c0, hhold]
        ring
      · have hiN : g.2.2.1 < compiledN s := lt_trans hi hkN
        have hjN : g.2.2.2.1 < compiledN s := lt_trans hj hkN
        simp only [hkN, ↓reduceDIte, h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hiN, hjN] at hhold
        simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, coeff_C_mul]
        rw [show g.2.1 = (⟨g.2.1, hkN⟩ : Fin (compiledN s)).val from rfl,
          show g.2.2.1 = (⟨g.2.2.1, hiN⟩ : Fin (compiledN s)).val from rfl,
          show g.2.2.2.1 = (⟨g.2.2.2.1, hjN⟩ : Fin (compiledN s)).val from rfl,
          Lsq_c1, Lsq_c1, Lsq_c1, hhold]
        push_cast; ring
      · have hiN : g.2.2.1 < compiledN s := lt_trans hi hkN
        simp only [hkN, ↓reduceDIte, h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          ↓reduceIte, hiN] at hhold
        simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
          coeff_C_mul]
        rw [show g.2.1 = (⟨g.2.1, hkN⟩ : Fin (compiledN s)).val from rfl,
          show g.2.2.1 = (⟨g.2.2.1, hiN⟩ : Fin (compiledN s)).val from rfl, Lsq_c1, Lsq_c2, hhold]
        push_cast; ring
      · have hiN : g.2.2.1 < compiledN s := lt_trans (lt_trans hij hj) hkN
        have hjN : g.2.2.2.1 < compiledN s := lt_trans hj hkN
        simp only [hkN, ↓reduceDIte, h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hiN, hjN] at hhold
        simp only [h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, coeff_C_mul]
        have hlt_fin : (⟨g.2.2.1, hiN⟩ : Fin (compiledN s)) < ⟨g.2.2.2.1, hjN⟩ := hij
        rw [show g.2.1 = (⟨g.2.1, hkN⟩ : Fin (compiledN s)).val from rfl,
          show g.2.2.1 = (⟨g.2.2.1, hiN⟩ : Fin (compiledN s)).val from rfl,
          show g.2.2.2.1 = (⟨g.2.2.2.1, hjN⟩ : Fin (compiledN s)).val from rfl,
          Lsq_c1, Lsq_c12 (compiledN s) n hlt_fin, hhold]
        push_cast; ring
    · have hwlt : w < compiledN s := hws_lt w hwmem
      rw [coeff_C_mul, show w = (⟨w, hwlt⟩ : Fin (compiledN s)).val from rfl, Lsq_c1, hw w hwmem hwlt]
      simp

/-! ## Subalgebra `ApSys s ≤ BB (compiledN s)` -/

def goodSys (s : Sys) (z : EN (compiledN s) 3) : Prop :=
  ∃ (γ : ℚ) (v : ℚ[X]), v.natDegree < dd (compiledN s) ∧ sysPred s v ∧
    z = mkN (compiledN s) 3 (C γ + Jq (compiledN s) ^ 2 * v)

lemma goodSys_C (s : Sys) (γ : ℚ) : goodSys s (mkN (compiledN s) 3 (C γ)) :=
  ⟨γ, 0, by rw [natDegree_zero]; exact dd_pos _, sysPred_zero s, by simp⟩

lemma goodSys_add (s : Sys) {a b : EN (compiledN s) 3} (ha : goodSys s a) (hb : goodSys s b) :
    goodSys s (a + b) := by
  obtain ⟨g1, v1, d1, l1, rfl⟩ := ha
  obtain ⟨g2, v2, d2, l2, rfl⟩ := hb
  refine ⟨g1 + g2, v1 + v2, lt_of_le_of_lt (natDegree_add_le _ _) (max_lt d1 d2),
    sysPred_add s l1 l2, ?_⟩
  rw [← map_add, C_add]; congr 1; ring

lemma goodSys_mul (s : Sys) {a b : EN (compiledN s) 3} (ha : goodSys s a) (hb : goodSys s b) :
    goodSys s (a * b) := by
  obtain ⟨g1, v1, d1, l1, rfl⟩ := ha
  obtain ⟨g2, v2, d2, l2, rfl⟩ := hb
  refine ⟨g1 * g2, C g1 * v2 + C g2 * v1, lt_of_le_of_lt (natDegree_add_le _ _)
    (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) d2)
      (lt_of_le_of_lt (natDegree_C_mul_le _ _) d1)),
    sysPred_add s (sysPred_smul s g1 l2) (sysPred_smul s g2 l1), ?_⟩
  rw [← map_mul, mkN_eq_iff]
  exact ⟨Jq (compiledN s) * v1 * v2, by rw [C_mul]; ring⟩

/-- Build the additive submonoid of `goodSys` via `Submodule.span` of `{z | goodSys s z}`
    (which equals `{z | goodSys s z}` since it is closed under 0, +, smul). -/
def goodSysSubmod (s : Sys) : Submodule ℚ (EN (compiledN s) 3) :=
  Submodule.span ℚ {z | goodSys s z}

lemma mem_goodSysSubmod_iff (s : Sys) (z : EN (compiledN s) 3) :
    z ∈ goodSysSubmod s ↔ goodSys s z := by
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => simpa using goodSys_C s 0
    | add x y _ _ hx hy => exact goodSys_add s hx hy
    | smul c x _ hx =>
      have hsm : c • x = mkN (compiledN s) 3 (C c) * x := by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        change c • mkN (compiledN s) 3 p = mkN (compiledN s) 3 (C c) * mkN (compiledN s) 3 p
        rw [← map_mul, C_mul']; rfl
      rw [hsm]
      exact goodSys_mul s (goodSys_C s c) hx
  · intro hz; exact Submodule.subset_span hz

def ApSys (s : Sys) : Subalgebra ℤ (BB (compiledN s)) :=
  { ((goodSysSubmod s).toAddSubmonoid).comap (rhoN (compiledN s) 3).toAddMonoidHom with
    mul_mem' := fun {a b} ha hb => by
      change rhoN (compiledN s) 3 (a * b) ∈ goodSysSubmod s
      rw [map_mul, mem_goodSysSubmod_iff]
      exact goodSys_mul s ((mem_goodSysSubmod_iff s _).mp ha) ((mem_goodSysSubmod_iff s _).mp hb)
    one_mem' := by
      change rhoN (compiledN s) 3 1 ∈ goodSysSubmod s
      rw [map_one, mem_goodSysSubmod_iff]
      simpa using goodSys_C s 1
    algebraMap_mem' := fun r => by
      change rhoN (compiledN s) 3 (algebraMap ℤ (BB (compiledN s)) r) ∈ goodSysSubmod s
      rw [eq_intCast, map_intCast, mem_goodSysSubmod_iff]
      have h : (r : EN (compiledN s) 3) = mkN (compiledN s) 3 (C (r : ℚ)) := by simp
      rw [h]; exact goodSys_C s r }

lemma mem_ApSys_iff (s : Sys) (b : BB (compiledN s)) :
    b ∈ ApSys s ↔ goodSys s (rhoN (compiledN s) 3 b) :=
  mem_goodSysSubmod_iff s (rhoN (compiledN s) 3 b)

lemma Xn_mem_ApSys_iff (s : Sys) (n : Fin (compiledN s) → ℤ) :
    Xn (compiledN s) n ∈ ApSys s ↔
    (∀ g ∈ (compileSys s).1.2, rawGateHolds n g) ∧
    (∀ w ∈ (compileSys s).2, ∀ hw : w < compiledN s, n ⟨w, hw⟩ = 0) := by
  rw [mem_ApSys_iff, ← sysPred_Lsq_iff s n]
  constructor
  · rintro ⟨γ, v, hvd, hvpred, hρ⟩
    rw [rho3_Xn, mkN_eq_iff] at hρ
    have e' : mkN (compiledN s) 3 (C (-7 / 17 - γ) + Jq (compiledN s) * 0 +
        Jq (compiledN s) ^ 2 * (C (-1 / 17) * (Lp (compiledN s) (-1) n) ^ 2 - v)) = 0 := by
      rw [mkN_eq_zero]
      convert hρ using 1
      rw [C_sub]; ring
    have hd2 : (C (-1 / 17) * (Lp (compiledN s) (-1) n) ^ 2 - v).degree < (Jq (compiledN s)).degree := by
      apply deg_lt_of_natDeg
      exact lt_of_le_of_lt (natDegree_sub_le _ _)
        (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) (Lsq_natDeg (compiledN s) (-1) n)) hvd)
    have hd0 : (C (-7 / 17 - γ)).degree < (Jq (compiledN s)).degree :=
      deg_lt_of_natDeg _ _ (by rw [natDegree_C]; exact dd_pos _)
    have hd1 : (0 : ℚ[X]).degree < (Jq (compiledN s)).degree := by
      rw [degree_zero]; exact WithBot.bot_lt_iff_ne_bot.mpr (by rw [Jq_degree]; simp)
    obtain ⟨-, -, h2⟩ := digits3 (compiledN s) _ _ _ hd0 hd1 hd2 e'
    rw [sub_eq_zero] at h2
    rwa [h2]
  · intro hpred
    exact ⟨-7 / 17, _, lt_of_le_of_lt (natDegree_C_mul_le _ _) (Lsq_natDeg _ (-1) n), hpred,
      rho3_Xn _ n⟩

lemma Yn_mem_ApSys (s : Sys) (n : Fin (compiledN s) → ℤ) :
    Yn (compiledN s) n ∈ ApSys s := by
  rw [mem_ApSys_iff]
  exact ⟨-14 / 17, 0, by rw [natDegree_zero]; exact dd_pos _, sysPred_zero s, rho3_Yn _ n⟩

lemma back_BB (k : ℕ) (xb yb : BB k)
    (hx2_ex : ∃ γ : ℚ, rhoN k 2 xb = mkN k 2 (C γ))
    (hq : qq (io k xb) (io k yb)) :
    ∃ n : Fin k → ℤ, xb = Xn k n ∧ yb = Yn k n := by
  have := isDomainAway (FA k) (FA_ne k)
  have := charZeroAway (FA k) (FA_ne k)
  have := intClosedAway (FA k) (FA_ne k)
  have hres := qq_res k xb yb hq
  obtain ⟨u, ⟨hf, hg, hdvd, h17⟩, -⟩ := Conjectures.CenterManuscripts.QuinticNormalParameter (BB k)
    (not_unit_17 (FA k) (FA_prim k)) 0 xb yb hres
  have hux : u * (7 + 17 * xb) = (u - 1) ^ 2 * (u - 2) := by
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_add, eval_ofNat,
      Nat.cast_zero, mul_zero, zero_mul, add_zero, mul_one] at hg
    linear_combination -hg
  have huy : u * (14 + 17 * yb) = (u - 1) ^ 3 * (u - 2) ^ 2 := by
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_add, eval_ofNat] at hf
    linear_combination -hf
  obtain ⟨v, hv⟩ := hdvd
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hv
    exact (show (4 : BB k) ≠ 0 by exact_mod_cast (by norm_num : (4 : ℕ) ≠ 0)) hv
  obtain ⟨sgn, hs, a, ha, kk, n, hu⟩ := divisor_four k u v hv.symm
  have hc := cong17 k sgn a kk n (hu ▸ h17)
  obtain ⟨γ, hx2⟩ := hx2_ex
  have hu2 : rhoN k 2 u = ev k ((sgn : ℚ) * 2 ^ a * 2 ^ kk) (Lp k kk n) := by
    rw [hu, rho2_unit]
  by_cases hL : Lp k kk n = 0
  · exfalso
    have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) hL
    simp only [Lp_coeff0, coeff_zero] at h0
    have hk : kk = 0 := by
      have : (kk : ℚ) = 0 := by linarith
      exact_mod_cast this
    rw [hk] at hc
    exact zmod_case0 sgn hs a ha hc
  have hw := crit k u xb _ (Lp k kk n) hL (Lp_natDeg k kk n) hu2 γ hx2 hux
  obtain ⟨rfl, rfl⟩ := w_one sgn hs a kk hw
  have ha1 := zmod_case1 a ha hc
  subst ha1
  have hU : u = Un k n := by rw [hu, Un_form]; rfl
  subst hU
  have h17' : (17 : BB k) ≠ 0 := by exact_mod_cast (by norm_num : (17 : ℕ) ≠ 0)
  have ex : xb = Xn k n := by
    have := mul_left_cancel₀ hu0 (hux.trans (Un_x k n).symm)
    exact mul_left_cancel₀ h17' (add_left_cancel this)
  have ey : yb = Yn k n := by
    have := mul_left_cancel₀ hu0 (huy.trans (Un_y k n).symm)
    exact mul_left_cancel₀ h17' (add_left_cancel this)
  exact ⟨n, ex, ey⟩

/-- Backward classification for `ApSys s`: every quintic point in `ApSys s` comes from a valid
    circuit wire assignment `n : Fin (compiledN s) → ℤ`. -/
theorem back_ApSys (s : Sys) (xb yb : BB (compiledN s))
    (hx : xb ∈ ApSys s) (hy : yb ∈ ApSys s)
    (hq : qq (io (compiledN s) xb) (io (compiledN s) yb)) :
    ∃ n : Fin (compiledN s) → ℤ,
      xb = Xn (compiledN s) n ∧ yb = Yn (compiledN s) n ∧
      (∀ g ∈ (compileSys s).1.2, rawGateHolds n g) ∧
      (∀ w ∈ (compileSys s).2, ∀ hw : w < compiledN s, n ⟨w, hw⟩ = 0) := by
  obtain ⟨γ, vv, _, _, hρ⟩ := (mem_ApSys_iff s xb).mp hx
  have hx2 : rhoN (compiledN s) 2 xb = mkN (compiledN s) 2 (C γ) := by
    rw [← pr32_rho, hρ, pr32_mk, mkN_eq_iff]
    exact ⟨vv, by ring⟩
  obtain ⟨n, ex, ey⟩ := back_BB (compiledN s) xb yb ⟨γ, hx2⟩ hq
  rw [ex] at hx
  obtain ⟨hg_n, hw_n⟩ := (Xn_mem_ApSys_iff s n).mp hx
  exact ⟨n, ex, ey, hg_n, hw_n⟩

end
end QuinticSolAlg
