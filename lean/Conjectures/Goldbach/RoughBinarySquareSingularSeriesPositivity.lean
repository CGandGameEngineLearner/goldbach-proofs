import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Interval.Finset.Nat

-- Adapted from Goldbach Proofs, Apache-2.0, commit 6a2150d0d8:
-- Conjectures/Goldbach/Kloosterman1926QuaternaryDiagonalQuadraticForms/LocalDensity.lean
-- Specialize its finite-field calculation to the unit binary form over ZMod p.
namespace BinarySquareLocalCount
section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem card_sqrt_fiber (hF : ringChar F ≠ 2) (d : F) :
    (Fintype.card {y : F // y ^ 2 = d} : ℤ) = quadraticChar F d + 1 := by
  rw [Fintype.card_subtype]
  simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts hF d

private def sqSubEquiv (h₂ : (2 : F) ≠ 0) {d : F} (hd : d ≠ 0) :
    {v : F × F // v.1 ^ 2 - v.2 ^ 2 = d} ≃ {u : F // u ≠ 0} where
  toFun v := ⟨v.1.1 - v.1.2, by
    intro he
    have h := v.property
    rw [sub_eq_zero.mp he, sub_self] at h
    exact hd h.symm⟩
  invFun u := ⟨((d / u.val + u.val) / 2, (d / u.val - u.val) / 2), by
    field_simp [h₂, u.property]
    ring⟩
  left_inv v := by
    have hu : v.1.1 - v.1.2 ≠ 0 := by
      intro he
      have h := v.property
      rw [sub_eq_zero.mp he, sub_self] at h
      exact hd h.symm
    have hv : d / (v.1.1 - v.1.2) = v.1.1 + v.1.2 := by
      apply (div_eq_iff hu).mpr
      linear_combination -v.property
    apply Subtype.ext
    change ((d / (v.1.1 - v.1.2) + (v.1.1 - v.1.2)) / 2,
      (d / (v.1.1 - v.1.2) - (v.1.1 - v.1.2)) / 2) = v.1
    rw [hv]
    apply Prod.ext <;> dsimp <;> field_simp [h₂] <;> ring
  right_inv u := by
    apply Subtype.ext
    change (d / u.val + u.val) / 2 - (d / u.val - u.val) / 2 = u.val
    field_simp [h₂, u.property]
    ring

private theorem sum_quadraticChar_sq_sub (hF : ringChar F ≠ 2) (d : F) :
    ∑ x : F, quadraticChar F (x ^ 2 - d) =
      if d = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  by_cases hd : d = 0
  · subst d
    simp only [sub_zero, ite_true]
    have hh : (Finset.univ.filter fun x : F => ¬x = 0).card = Fintype.card F - 1 := by
      rw [← Fintype.card_subtype, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    calc
      _ = ∑ x : F, if x ≠ 0 then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x = 0
        · simp [hx]
        · simp [hx, quadraticChar_sq_one' hx]
      _ = (Fintype.card F : ℤ) - 1 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one, hh, Nat.cast_sub Fintype.card_pos]
        norm_num
  · have h₂ : (2 : F) ≠ 0 := Ring.two_ne_zero hF
    have hcard : (Fintype.card {v : F × F // v.1 ^ 2 - v.2 ^ 2 = d} : ℤ) =
        (Fintype.card F : ℤ) - 1 := by
      rw [Fintype.card_congr (sqSubEquiv h₂ hd), Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      rw [Nat.cast_sub Fintype.card_pos]
      norm_num
    have hsum : (Fintype.card {v : F × F // v.1 ^ 2 - v.2 ^ 2 = d} : ℤ) =
        ∑ x : F, (quadraticChar F (x ^ 2 - d) + 1) := by
      let e : {v : F × F // v.1 ^ 2 - v.2 ^ 2 = d} ≃
          Σ x : F, {y : F // y ^ 2 = x ^ 2 - d} :=
        (Equiv.subtypeProdEquivSigmaSubtype fun x y : F => x ^ 2 - y ^ 2 = d).trans
          (Equiv.sigmaCongrRight fun _ =>
            Equiv.subtypeEquivRight (fun _ => by
              constructor <;> intro h <;> linear_combination -h))
      rw [Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ => card_sqrt_fiber hF _
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hsum
    rw [ite_eq_right hd]
    linarith

private def binaryValue (a b : F) (v : F × F) : F := a * v.1 ^ 2 + b * v.2 ^ 2

private def binaryCount (a b d : F) : ℤ :=
  Fintype.card {v : F × F // binaryValue a b v = d}

private theorem binary_count_formula (hF : ringChar F ≠ 2) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (d : F) :
    binaryCount a b d = (Fintype.card F : ℤ) +
      quadraticChar F (-(a * b)) * ((if d = 0 then (Fintype.card F : ℤ) else 0) - 1) := by
  let e : {v : F × F // binaryValue a b v = d} ≃
      Σ x : F, {y : F // y ^ 2 = (d - a * x ^ 2) / b} :=
    (Equiv.subtypeProdEquivSigmaSubtype fun x y => binaryValue a b (x, y) = d).trans
      (Equiv.sigmaCongrRight fun _ => Equiv.subtypeEquivRight fun _ => by
        rw [eq_div_iff hb, mul_comm _ b, eq_sub_iff_add_eq, add_comm]
        rfl)
  unfold binaryCount
  rw [Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]
  have hchar : quadraticChar F (-a / b) = quadraticChar F (-(a * b)) := by
    have h : (-a / b) * b ^ 2 = -(a * b) := by field_simp [hb]
    rw [← h, map_mul, quadraticChar_sq_one' hb, mul_one]
  have hterm (x : F) : (d - a * x ^ 2) / b = (-a / b) * (x ^ 2 - d / a) := by
    field_simp [ha, hb]
    ring
  simp_rw [card_sqrt_fiber hF, hterm, map_mul, hchar]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_quadraticChar_sq_sub hF, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.card_univ]
  rw [show (if d / a = 0 then (Fintype.card F : ℤ) - 1 else -1) =
      (if d = 0 then (Fintype.card F : ℤ) else 0) - 1 by
    by_cases ht : d = 0 <;> simp [ha, ht]]
  exact add_comm _ _

end FiniteField
end BinarySquareLocalCount

open BinarySquareLocalCount in
private theorem sqPair (p : ℕ) [Fact p.Prime] (N : ℤ) (hp : 3 ≤ p) :
    (((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun t => t.1 ^ 2 + t.2 ^ 2 = (N : ZMod p))).card : ℤ) =
      (p : ℤ) + legendreSym p (-1) * ((if (p : ℤ) ∣ N then (p : ℤ) else 0) - 1) := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h := binary_count_formula hc (a := 1) (b := 1) one_ne_zero one_ne_zero (N : ZMod p)
  rw [← Fintype.card_subtype]
  simpa only [binaryCount, binaryValue, one_mul, ZMod.card, legendreSym, Int.cast_neg,
    Int.cast_one, ZMod.intCast_zmod_eq_zero_iff_dvd] using h


private theorem sqFiber (p : ℕ) [Fact p.Prime] (N : ℤ) (hp : 3 ≤ p)
    {β : Type} [Fintype β] (f : β → ZMod p) :
    (((Finset.univ : Finset (ZMod p × ZMod p × β)).filter
      (fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧
        t.1 + t.2.1 + 2 * f t.2.2 = (2 * N : ZMod p))).card : ℤ) =
      (Fintype.card β : ℤ) * ((p : ℤ) - 2) +
      ((Finset.univ.filter (fun z : β => f z = (N : ZMod p))).card : ℤ) := by
  classical
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hh : ((2 : ℕ) : ZMod p) = 0 := by simpa using hz
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp ((ZMod.natCast_eq_zero_iff _ _).mp hh)
  let I := fun (x y : ZMod p) (z : β) =>
    if x ≠ 0 ∧ y ≠ 0 ∧ x + y + 2 * f z = (2 * N : ZMod p) then (1 : ℤ) else 0
  have fixed (z : β) : (∑ x, ∑ y, I x y z) =
      (p : ℤ) - 2 + (if f z = (N : ZMod p) then 1 else 0) := by
    let c : ZMod p := 2 * N - 2 * f z
    have hc : c = 0 ↔ f z = (N : ZMod p) := by
      rw [show c = 2 * (N : ZMod p) - 2 * f z from rfl,
        sub_eq_zero, mul_right_inj' h2, eq_comm]
    have hx (x : ZMod p) : (∑ y, I x y z) =
        (1 - (if x = 0 then 1 else 0) - (if x = c then 1 else 0)) +
        (if x = 0 then (if c = 0 then 1 else 0) else 0) := by
      have hy (y : ZMod p) : x + y + 2 * f z = 2 * (N : ZMod p) ↔ y = c - x := by
        calc
          _ ↔ x + y = c := eq_sub_iff_add_eq.symm
          x + y = c ↔ y = c - x := by rw [add_comm x y]; exact eq_sub_iff_add_eq.symm
      rw [Finset.sum_eq_single (c - x)]
      · have he : c - x ≠ 0 ↔ x ≠ c := by rw [sub_ne_zero, ne_comm]
        simp only [I, hy, he]
        by_cases h : x = 0
        · subst x
          by_cases h' : c = 0
          · simp [h']
          · simp [h', Ne.symm h']
        · by_cases h' : x = c
          · subst x
            simp [h]
          · simp [h, h']
      · intro y _ hn
        simp [I, hy, hn]
      · simp
    simp_rw [hx]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Fintype.sum_ite_eq', Fintype.sum_ite_eq', Fintype.sum_ite_eq',
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    simp only [hc]
    ring
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  change (∑ x, ∑ y, ∑ z, I x y z) = _
  have swap (x : ZMod p) : (∑ y, ∑ z, I x y z) = ∑ z, ∑ y, I x y z := Finset.sum_comm
  simp_rw [swap]
  rw [Finset.sum_comm]
  simp_rw [fixed]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]


theorem Conjectures.Goldbach.RoughBinarySquareSingularSeriesPositivity : (by
  classical
  exact
    (∀ (p : ℕ) [Fact p.Prime] (N : ℤ),
      3 ≤ p →
      let Np : ℕ :=
        ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
          (fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧
            t.1 + t.2.1 + 2 * t.2.2 ^ 2 = (2 * N : ZMod p))).card
      (Np : ℤ) = ((p : ℤ) - 1) ^ 2 + legendreSym p N ∧
      (1 : ℝ) - 1 / (((p : ℝ) - 1) ^ 2) ≤ (Np : ℝ) / (((p : ℝ) - 1) ^ 2)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (N : ℤ),
      3 ≤ p →
      let Mp : ℕ :=
        ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧
            t.1 + t.2.1 + 2 * (t.2.2.1 ^ 2 + t.2.2.2 ^ 2) = (2 * N : ZMod p))).card
      ((p : ℤ) ∣ N →
        (Mp : ℤ) = (p : ℤ) * ((p : ℤ) - 1) ^ 2 + ((p : ℤ) - 1) * legendreSym p (-1)) ∧
      (¬ ((p : ℤ) ∣ N) →
        (Mp : ℤ) = (p : ℤ) * ((p : ℤ) - 1) ^ 2 - legendreSym p (-1)) ∧
      (1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        (Mp : ℝ) / ((p : ℝ) * (((p : ℝ) - 1) ^ 2))) ∧
    (∀ (P : ℕ), 3 ≤ P →
      (9 : ℝ) / 16 ≤
        ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime,
          ((1 : ℝ) - 1 / (((p : ℝ) - 1) ^ 2)) ∧
      (4 : ℝ) / 3 ≤
        2 * ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime,
          ((1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1))))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p _ N hp
    let A := ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
      (fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.1 + t.2.1 + 2 * t.2.2 ^ 2 = (2 * N : ZMod p))).card
    have e : (A : ℤ) = ((p : ℤ) - 1) ^ 2 + legendreSym p N := by
      have hf := sqFiber p N hp (fun x : ZMod p => x ^ 2)
      have hs : ((Finset.univ.filter (fun x : ZMod p => x ^ 2 = (N : ZMod p))).card : ℤ) =
          legendreSym p N + 1 := by
        simpa only [Set.toFinset_ofPred] using legendreSym.card_sqrts p (by omega) N
      rw [ZMod.card, hs] at hf
      exact hf.trans (by ring)
    refine ⟨e, ?_⟩
    have hχ : -1 ≤ legendreSym p N := by
      by_cases h : (N : ZMod p) = 0
      · rw [(legendreSym.eq_zero_iff p N).mpr h]; decide
      rcases legendreSym.eq_one_or_neg_one p h with he|he <;> omega
    have hb : ((p : ℤ) - 1) ^ 2 - 1 ≤ A := by omega
    have hr : ((p : ℝ) - 1) ^ 2 - 1 ≤ (A : ℝ) := by exact_mod_cast hb
    have hpos : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
    rw [le_div_iff₀ (pow_pos (sub_pos.mpr hpos) 2), sub_mul, one_mul,
      div_mul_cancel₀ _ (pow_pos (sub_pos.mpr hpos) 2).ne']
    exact hr
  · intro p _ N hp
    let A := ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
      (fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.1 + t.2.1 + 2 * (t.2.2.1 ^ 2 + t.2.2.2 ^ 2) =
        (2 * N : ZMod p))).card
    have e : (A : ℤ) = (p : ℤ) * ((p : ℤ) - 1) ^ 2 +
        legendreSym p (-1) * ((if (p : ℤ) ∣ N then (p : ℤ) else 0) - 1) := by
      have hf := sqFiber p N hp (fun x : ZMod p × ZMod p => x.1 ^ 2 + x.2 ^ 2)
      rw [Fintype.card_prod, ZMod.card, sqPair p N hp] at hf
      exact hf.trans (by push_cast; ring)
    refine ⟨fun h => e.trans (by rw [ite_eq_left h]; ring), fun h => e.trans (by rw [ite_eq_right h]; ring), ?_⟩
    have hb : (p : ℤ) * ((p : ℤ) - 1) ^ 2 - (p - 1 : ℤ) ≤ A := by
      have hn : ((-1 : ℤ) : ZMod p) ≠ 0 := by simp
      rcases legendreSym.eq_one_or_neg_one p hn with he | he <;>
        rw [e, he] <;> split <;> simp <;> omega
    have hr : (p : ℝ) * ((p : ℝ) - 1) ^ 2 - (p - 1 : ℝ) ≤ A := by exact_mod_cast hb
    have hpos : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
    have h1 := sub_pos.mpr hpos
    have h0 : 0 < (p : ℝ) := by linarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < p * ((p : ℝ)-1)^2)]
    convert hr using 1
    field_simp
  · intro P hP
    have bound (c : ℝ) (f : ℕ → ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 2/3) (h3 : c + 1/6 ≤ f 3)
        (h5 : ∀ p : ℕ, 5 ≤ p → 1 - 1 / ((p : ℝ) * (p-2)) ≤ f p) :
        c ≤ ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, f p := by
      have aux (s : Finset ℕ) : ∀ b : ℕ, 3 ≤ b →
          (∀ q ∈ s, 3 ≤ q ∧ q ≤ b ∧ q % 2 = 1) →
          c + 1 / (2 * (b : ℝ)) ≤ ∏ q ∈ s, f q := by
        induction s using Finset.induction_on_max with
        | empty =>
          intro b hb _
          have h : (3 : ℝ) ≤ b := by exact_mod_cast hb
          rw [Finset.prod_empty]
          have ht : 1 / (2 * (b : ℝ)) ≤ 1/6 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        | insert p s hlt ih =>
          intro b hb hs
          obtain ⟨hp,hpb,hodd⟩ := hs p (Finset.mem_insert_self _ _)
          have hps : p ∉ s := fun h => lt_irrefl _ (hlt p h)
          have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
          have hpbR : (p : ℝ) ≤ b := by exact_mod_cast hpb
          rw [Finset.prod_insert hps]
          refine le_trans (add_le_add_right (show 1 / (2 * (b : ℝ)) ≤ 1 / (2 * (p : ℝ))
            from one_div_le_one_div_of_le (by linarith) (by linarith)) c) ?_
          by_cases he : p = 3
          · have hem : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
              intro q hq
              have h := (hs q (Finset.mem_insert_of_mem hq)).1
              have := hlt q hq
              omega)
            rw [hem, Finset.prod_empty, mul_one, he]
            norm_num at h3 ⊢
            exact h3
          have hp5 : 5 ≤ p := by omega
          have hp5R : (5 : ℝ) ≤ p := by exact_mod_cast hp5
          have ia := ih (p-2) (by omega) (by
            intro q hq
            obtain ⟨hq3,_,hqo⟩ := hs q (Finset.mem_insert_of_mem hq)
            have := hlt q hq
            omega)
          rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat] at ia
          have hpp : 0 < (p : ℝ) - 2 := by linarith
          have hp0 : 0 < (p : ℝ) := by linarith
          have hd : (1 : ℝ) ≤ (p : ℝ) * (p - 2) := by nlinarith
          have hdn : 0 ≤ 1 - 1 / ((p : ℝ) * (p-2)) :=
            sub_nonneg.mpr ((div_le_one (by positivity)).mpr hd)
          have hcap : c + 1 / (2 * ((p : ℝ)-2)) ≤ 1 := by
            have ht : 1 / (2 * ((p : ℝ)-2)) ≤ 1/6 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith
          have hdif : 1 / (2 * ((p : ℝ)-2)) - 1 / (2 * (p : ℝ)) =
              1 / ((p : ℝ) * (p-2)) := by field_simp; ring
          have hnon : 0 ≤ c + 1 / (2 * ((p : ℝ)-2)) := by positivity
          refine le_trans ?_ (mul_le_mul (h5 p hp5) ia hnon (hdn.trans (h5 p hp5)))
          have hmul := mul_le_mul_of_nonneg_left hcap
            (show 0 ≤ 1 / ((p : ℝ) * (p-2)) by positivity)
          linarith only [hmul,hdif]
      refine le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / (2 * (P : ℝ))))
        (aux _ P hP ?_)
      intro q hq
      obtain ⟨hq',hpr⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq3,hqP⟩ := Finset.mem_Icc.mp hq'
      exact ⟨hq3,hqP,Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))⟩
    constructor
    · refine le_trans (by norm_num : (9 : ℝ)/16 ≤ 7/12)
        (bound _ (fun p => 1 - 1 / (((p : ℝ) - 1)^2)) (by norm_num) (by norm_num) (by norm_num) ?_)
      intro p hp
      have hh : (5 : ℝ) ≤ p := by exact_mod_cast hp
      exact sub_le_sub_left (one_div_le_one_div_of_le
        (mul_pos (by linarith) (by linarith)) (by nlinarith)) _
    · have hc := bound (2/3) (fun p => 1 - 1 / ((p : ℝ) * (p-1))) (by norm_num) (le_refl _) (by norm_num) (by
        intro p hp
        have hh : (5 : ℝ) ≤ p := by exact_mod_cast hp
        exact sub_le_sub_left (one_div_le_one_div_of_le
          (mul_pos (by linarith) (by linarith)) (by nlinarith)) _)
      linarith only [hc]
