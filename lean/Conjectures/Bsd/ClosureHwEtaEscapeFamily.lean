import Mathlib
import Conjectures.Bsd.ClosureHwCoverSpreadLowerFamily
import Conjectures.Bsd.ClosureHwPairDiagCostReward

/- The `eta -> 0`, `rank = true` fee escape is real but paid
for logarithmically by cost: for every prime `p in S` and every
`j >= 5` there is a legal four-slot layout with `rank = true`,
`eta = (2j)^{-1}`, `fee = 1/(4 j^2)`, `zeta = 1`, `k = 1`, whose
cost is between `400000 log j` and `10000000 (1 + log j)`.  So
`card * fee -> 0` while `cost` grows like `log (1/eta)` through
the taxLog term, and `(sum sqrt diag)^2 <= 4 cost` throughout:
the quadratic tradeoff `cost^2/(N fee)` vastly overestimates
the diag term on this family.  Uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open ClosureHwCoverSpreadLowerFamilyAux

namespace ClosureHwEtaEscapeFamilyAux

lemma eta_le_tenth {j : ℕ} (hj : 5 ≤ j) :
    (2 * (j : ℝ))⁻¹ ≤ 1 / 10 := by
  have hjR : (5 : ℝ) ≤ j := by exact_mod_cast hj
  rw [inv_le_iff_one_le_mul₀ (by positivity : (0:ℝ) < 2 * j)]
  nlinarith only [hjR]

def recipeJ (j : ℕ) (hj : 5 ≤ j) : Recipe :=
  ⟨true, 1, (2 * (j : ℝ))⁻¹, le_refl 1, fun h => by simp at h,
    by
      have hjR : (5 : ℝ) ≤ j := by exact_mod_cast hj
      positivity,
    eta_le_tenth hj,
    ⟨j, rfl⟩⟩

def returnJ (p : Nat.Primes) : Return :=
  ⟨p, 1, 1, one_pos, Or.inl rfl⟩

def layoutJ (p : Nat.Primes) (j : ℕ) (hj : 5 ≤ j) :
    Layout Bool Empty :=
  ⟨recipeJ j hj, returnJ p, slot0 p, fun a => a.elim⟩

lemma legalJ {S : Set Nat.Primes} {p : Nat.Primes} (hp : p ∈ S)
    (j : ℕ) (hj : 5 ≤ j) : (layoutJ p j hj).Legal S := by
  have hL := logp_ge_half p
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i <;>
      refine ⟨by simp [layoutJ, slot0, returnJ, Return.gap],
        rfl, by
          simp [layoutJ, slot0, returnJ, Return.gap]
          congr 1
          ring, rfl, rfl, by simp [layoutJ, slot0, returnJ]⟩
  · intro _
    exact ⟨rfl, fun j => rfl⟩
  · intro i j' t ht ht'
    obtain ⟨i1, b⟩ := i
    obtain ⟨i2, b'⟩ := j'
    cases i1 <;> cases b <;> cases i2 <;> cases b' <;>
      simp only [Prod.mk.injEq, Bool.false_eq_true,
        Bool.true_eq_false, and_false, false_and] at *
    all_goals
      first
        | rfl
        | (exfalso
           simp only [layoutJ, slot0, Strip.band, Set.mem_Ioc] at ht ht'
           norm_num at ht ht'
           linarith only [ht.1, ht.2, ht'.1, ht'.2, hL])
  · intro i j'
    cases i <;> cases j' <;>
      simp [layoutJ, slot0, returnJ] <;> linarith only [hL]
  · intro a
    exact a.elim
  · intro a
    exact a.elim
  · intro a
    exact a.elim

lemma slot_diag_le (p : Nat.Primes) {j : ℕ} (hj : 5 ≤ j)
    (q : Bool × Bool) :
    (slot0 p q).diag (recipeJ j hj) ≤
      400000 * (4 + Real.log j) := by
  have hjR : (5 : ℝ) ≤ j := by exact_mod_cast hj
  have hm_pos : (0:ℝ) < (slot0 p q).m := (slot0 p q).weight
  have hm_le : (slot0 p q).m ≤ 1 := by
    have hm_eq : (slot0 p q).m =
        if q.2 then Real.exp (-logp p) else 1 := rfl
    rw [hm_eq]
    split
    · exact Real.exp_le_one_iff.mpr (by
        have h := logp_pos p
        linarith only [h])
    · exact le_refl 1
  have hℓ : (slot0 p q).ℓ = 1 / 10 := rfl
  have hb : (slot0 p q).b = 2000 := rfl
  have hN : (recipeJ j hj).N = 1 := rfl
  have hη : (recipeJ j hj).η = (2 * (j : ℝ))⁻¹ := rfl
  have hlog_arg : Real.log (2 * ((recipeJ j hj).N : ℝ) /
        ((recipeJ j hj).η * (1 / 10))) =
      Real.log (40 * (j : ℝ)) := by
    rw [hN, hη]
    congr 1
    field_simp
    ring
  have hlog_le : Real.log (40 * (j : ℝ)) ≤ 4 + Real.log j := by
    have hj_pos : (0 : ℝ) < j := by linarith only [hjR]
    have hsplit : Real.log (40 * (j : ℝ)) =
        Real.log 40 + Real.log j :=
      Real.log_mul (by norm_num) hj_pos.ne'
    have h40 : Real.log 40 ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 : (27 : ℝ) / 10 ≤ Real.exp 1 := by
        linarith only [Real.exp_one_gt_d9]
      have hpow : ((27 : ℝ) / 10) ^ 4 ≤ (Real.exp 1) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) h1 4
      have heq : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [heq]
      norm_num at hpow ⊢
      linarith only [hpow]
    linarith only [hsplit, h40]
  have hlog_nonneg : (0 : ℝ) ≤ Real.log (40 * (j : ℝ)) := by
    apply Real.log_nonneg
    nlinarith only [hjR]
  unfold Strip.diag Strip.taxLog
  rw [hℓ, hb, hlog_arg]
  have hm2 : ((2000 : ℝ) * (slot0 p q).m) ^ 2 ≤ 2000 ^ 2 := by
    have h : (2000 : ℝ) * (slot0 p q).m ≤ 2000 := by
      nlinarith only [hm_le, hm_pos]
    nlinarith only [h, hm_pos, sq_nonneg ((slot0 p q).m - 1)]
  nlinarith only [hm2, hlog_le, hlog_nonneg,
    mul_nonneg (show (0:ℝ) ≤ (1:ℝ) / 10 by norm_num)
      (sub_nonneg.mpr hlog_le),
    mul_nonneg (show (0:ℝ) ≤ (1:ℝ) / 10 * (2000:ℝ) ^ 2 by norm_num)
      (sub_nonneg.mpr hlog_le)]

lemma slot_lin_le (p : Nat.Primes) {j : ℕ} (hj : 5 ≤ j)
    (q : Bool × Bool) :
    (slot0 p q).lin (recipeJ j hj) ≤ 400400 := by
  have hm_pos : (0:ℝ) < (slot0 p q).m := (slot0 p q).weight
  have hm_le : (slot0 p q).m ≤ 1 := by
    have hm_eq : (slot0 p q).m =
        if q.2 then Real.exp (-logp p) else 1 := rfl
    rw [hm_eq]
    split
    · exact Real.exp_le_one_iff.mpr (by
        have h := logp_pos p
        linarith only [h])
    · exact le_refl 1
  have hsqrt_le : Real.sqrt ((recipeJ j hj).η) ≤ 1 := by
    have hη : (recipeJ j hj).η = (2 * (j : ℝ))⁻¹ := rfl
    rw [hη]
    have h := Real.sqrt_le_sqrt (eta_le_tenth hj)
    have h2 : Real.sqrt (1 / 10 : ℝ) ≤ 1 := by
      have h3 := Real.sqrt_le_sqrt (show (1:ℝ) / 10 ≤ 1 by norm_num)
      rwa [Real.sqrt_one] at h3
    linarith only [h, h2]
  have hℓ : (slot0 p q).ℓ = 1 / 10 := rfl
  have hb : (slot0 p q).b = 2000 := rfl
  have hC1 : (slot0 p q).C = 1 := rfl
  have hN : (recipeJ j hj).N = 1 := rfl
  unfold Strip.lin Strip.tail
  rw [hℓ, hb, hC1, hN]
  norm_num only [Nat.cast_one]
  have hbracket : (2000 : ℝ) / 1 + ((1 + 1) ^ 2)⁻¹ +
      Real.sqrt ((recipeJ j hj).η) ≤ 2002 := by
    nlinarith only [hsqrt_le]
  have hbracket_nonneg : (0:ℝ) ≤ (2000 : ℝ) / 1 +
      ((1 + 1) ^ 2)⁻¹ + Real.sqrt ((recipeJ j hj).η) := by positivity
  nlinarith only [hm_le, hm_pos, hbracket, hbracket_nonneg,
    mul_nonneg (sub_nonneg.mpr hm_le) hbracket_nonneg]

lemma slot_cost_le_J (p : Nat.Primes) {j : ℕ} (hj : 5 ≤ j)
    (q : Bool × Bool) :
    (slot0 p q).cost (recipeJ j hj) ≤
      400000 * (4 + Real.log j) + 400401 := by
  unfold Strip.cost
  have hN : (recipeJ j hj).N = 1 := rfl
  have hfee : (recipeJ j hj).fee = ((2 * (j : ℝ))⁻¹) ^ 2 := by
    unfold Recipe.fee
    simp only [recipeJ, if_true]
  rw [hN, hfee]
  norm_num only [Nat.cast_one, one_mul]
  have hfee_le : ((2 * (j : ℝ))⁻¹) ^ 2 ≤ 1 := by
    have h := eta_le_tenth hj
    have hnn : (0 : ℝ) ≤ (2 * (j : ℝ))⁻¹ := by positivity
    nlinarith only [h, hnn]
  linarith only [slot_diag_le p hj q, slot_lin_le p hj q, hfee_le]

lemma cost_bounds (p : Nat.Primes) {j : ℕ} (hj : 5 ≤ j) :
    400000 * Real.log j ≤ (layoutJ p j hj).cost ∧
    (layoutJ p j hj).cost ≤ 10000000 * (1 + Real.log j) := by
  have hjR : (5 : ℝ) ≤ j := by exact_mod_cast hj
  have hlogj_pos : (0 : ℝ) < Real.log j := by
    apply Real.log_pos
    linarith only [hjR]
  have hcost_sum : (layoutJ p j hj).cost =
      ∑ q, (slot0 p q).cost (recipeJ j hj) := rfl
  constructor
  · -- lower bound from the (false,false) slot diag
    have hterm_le : (slot0 p (false, false)).cost (recipeJ j hj) ≤
        (layoutJ p j hj).cost := by
      rw [hcost_sum]
      apply Finset.single_le_sum (f := fun q => (slot0 p q).cost (recipeJ j hj))
      · intro q _
        have h := (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1
          (slot0 p q) (recipeJ j hj)).2.2.2.2.2.1
        exact h.le
      · exact Finset.mem_univ _
    have hdiag_le_cost :
        (slot0 p (false, false)).diag (recipeJ j hj) ≤
          (slot0 p (false, false)).cost (recipeJ j hj) := by
      have h := (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1
        (slot0 p (false, false)) (recipeJ j hj)).2.2.2.2.2.2
      have hlin := (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1
        (slot0 p (false, false)) (recipeJ j hj)).2.2.2.2.1
      have hfee_pos : (0 : ℝ) < (recipeJ j hj).fee := by
        unfold Recipe.fee
        simp only [recipeJ, if_true]
        positivity
      have hN : ((recipeJ j hj).N : ℝ) = 1 := by norm_num [recipeJ]
      rw [h, hN]
      norm_num
      linarith only [hlin, hfee_pos]
    have hdiag_eq :
        (slot0 p (false, false)).diag (recipeJ j hj) =
          400000 * Real.log (40 * (j : ℝ)) := by
      have hℓ : (slot0 p (false, false)).ℓ = 1 / 10 := rfl
      have hb : (slot0 p (false, false)).b = 2000 := rfl
      have hm : (slot0 p (false, false)).m = 1 := rfl
      have hN : (recipeJ j hj).N = 1 := rfl
      have hη : (recipeJ j hj).η = (2 * (j : ℝ))⁻¹ := rfl
      have hlog_arg : Real.log (2 * ((recipeJ j hj).N : ℝ) /
            ((recipeJ j hj).η * (1 / 10))) =
          Real.log (40 * (j : ℝ)) := by
        rw [hN, hη]
        congr 1
        have hj_ne : (j : ℝ) ≠ 0 := by
          have hjR : (5 : ℝ) ≤ j := by exact_mod_cast hj
          positivity
        field_simp
        ring
      unfold Strip.diag Strip.taxLog
      rw [hℓ, hb, hm, hlog_arg]
      norm_num
    have hlog_ge : Real.log (j : ℝ) ≤ Real.log (40 * (j : ℝ)) := by
      apply Real.log_le_log (by linarith only [hjR])
      nlinarith only [hjR]
    linarith only [hterm_le, hdiag_le_cost, hdiag_eq, hlog_ge,
      hlogj_pos]
  · rw [hcost_sum]
    have hsum_le : (∑ q, (slot0 p q).cost (recipeJ j hj)) ≤
        4 * (400000 * (4 + Real.log j) + 400401) := by
      have h := Finset.sum_le_card_nsmul (Finset.univ :
        Finset (Bool × Bool)) (fun q => (slot0 p q).cost (recipeJ j hj))
        (400000 * (4 + Real.log j) + 400401)
        (fun q _ => slot_cost_le_J p hj q)
      rw [nsmul_eq_mul] at h
      have hcard : ((Finset.univ : Finset (Bool × Bool)).card : ℝ) =
          4 := by norm_num [Finset.card_univ, Fintype.card_prod]
      rw [hcard] at h
      exact h
    linarith only [hsum_le, hlogj_pos]

end ClosureHwEtaEscapeFamilyAux

open ClosureHwEtaEscapeFamilyAux in
theorem Conjectures.Bsd.ClosureHwEtaEscapeFamily : (∀ (S : Set Nat.Primes) (p : Nat.Primes), p ∈ S → ∀ j : ℕ, 5 ≤ j → ∃ L : OAI.NumberTheory.RankCircuits.Assembly.Layout Bool Empty, L.Legal S ∧ L.d.rank = true ∧ L.d.η = (2 * (j : ℝ))⁻¹ ∧ L.d.fee = 1 / (4 * (j : ℝ) ^ 2) ∧ L.ret.p = p ∧ L.ret.k = 1 ∧ L.ret.ζ = 1 ∧ ((Finset.univ : Finset (Bool × Bool)).card : ℝ) = 4 ∧ 400000 * Real.log (j : ℝ) ≤ L.cost ∧ L.cost ≤ 10000000 * (1 + Real.log (j : ℝ)) ∧ (∑ q, Real.sqrt ((L.slot q).diag L.d)) ^ 2 ≤ 4 * L.cost) ∧ (∀ ε : ℝ, 0 < ε → ∃ j : ℕ, 5 ≤ j ∧ 1 / (4 * (j : ℝ) ^ 2) < ε ∧ 4 / (4 * (j : ℝ) ^ 2) < ε) := by
  constructor
  · intro S p hp j hj
    refine ⟨layoutJ p j hj, legalJ hp j hj, rfl, rfl, ?_, rfl, rfl, rfl,
      by norm_num [Finset.card_univ, Fintype.card_prod], (cost_bounds p hj).1, (cost_bounds p hj).2, ?_⟩
    · unfold Recipe.fee
      simp only [layoutJ, recipeJ, if_true]
      have hj_ne : (j : ℝ) ≠ 0 := by
        have hjR : (5 : ℝ) ≤ j := by exact_mod_cast hj
        positivity
      field_simp
      ring
    · obtain ⟨-, hdiagSq, -, hpair_le_card, -⟩ :=
        Conjectures.Bsd.ClosureHwPairDiagCostReward.1
          (layoutJ p j hj) (legalJ hp j hj)
      have hN : ((layoutJ p j hj).d.N : ℝ) = 1 := by
        norm_num [layoutJ, recipeJ]
      have hcard : ((Finset.univ : Finset (Bool × Bool)).card : ℝ) =
          4 := by norm_num [Finset.card_univ, Fintype.card_prod]
      have hcost_nonneg : (0 : ℝ) ≤ (layoutJ p j hj).cost := by
        have h := (cost_bounds p hj).1
        have hjR : (5 : ℝ) ≤ j := by exact_mod_cast hj
        have hlogj : (0 : ℝ) ≤ Real.log j :=
          Real.log_nonneg (by linarith only [hjR])
        linarith only [h, hlogj]
      rw [hN] at hdiagSq
      norm_num at hdiagSq
      calc (∑ q, Real.sqrt (((layoutJ p j hj).slot q).diag
              (layoutJ p j hj).d)) ^ 2
          ≤ (((Finset.univ : Finset Bool).card : ℝ) *
              ((1 + Real.exp (-(layoutJ p j hj).ret.gap / 2)) ^ 2 /
                (1 + Real.exp (-(layoutJ p j hj).ret.gap)))) *
              (layoutJ p j hj).cost := hdiagSq
        _ ≤ 4 * (layoutJ p j hj).cost := by
            apply mul_le_mul_of_nonneg_right _ hcost_nonneg
            rw [← hcard]
            exact hpair_le_card
  · intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt (max 5 (1 / ε))
    have hj5 : 5 ≤ j := by
      have h1 : (5 : ℝ) < j := lt_of_le_of_lt (le_max_left _ _) hj
      exact_mod_cast le_of_lt h1
    refine ⟨j, hj5, ?_, ?_⟩
    · have hjR : (5 : ℝ) ≤ j := by exact_mod_cast hj5
      have hj_pos : (0 : ℝ) < j := by linarith only [hjR]
      have h1 : 1 / ε < (j : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hj
      have hfee_eq : (1 : ℝ) / (4 * (j : ℝ) ^ 2) =
          (1 / (2 * j)) * (1 / (2 * j)) := by
        field_simp
        ring
      rw [hfee_eq]
      have ha : (1 : ℝ) / (2 * j) < ε := by
        rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2 * j)]
        have h2 : (1 : ℝ) / ε * ε = 1 := by field_simp
        nlinarith only [h1, hε, h2, hj_pos,
          mul_pos hε (sub_pos.mpr h1)]
      have hb : (1 : ℝ) / (2 * j) ≤ 1 := by
        rw [div_le_one (by positivity : (0:ℝ) < 2 * j)]
        linarith only [hjR]
      have hc : (0 : ℝ) < 1 / (2 * (j : ℝ)) := by positivity
      nlinarith only [ha, hb, hc, hε,
        mul_pos hc (sub_pos.mpr ha),
        mul_nonneg (sub_nonneg.mpr hb) hε.le]
    · have hjR : (5 : ℝ) ≤ j := by exact_mod_cast hj5
      have h1 : 1 / ε < (j : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hj
      have hj_pos : (0 : ℝ) < j := by linarith only [hjR]
      have hfee : (4 : ℝ) / (4 * (j : ℝ) ^ 2) = 1 / (j : ℝ) ^ 2 := by
        field_simp
      rw [hfee]
      have ha : (1 : ℝ) / (j : ℝ) < ε := by
        rw [div_lt_iff₀ hj_pos]
        have h2 : (1 : ℝ) / ε * ε = 1 := by field_simp
        nlinarith only [h1, hε, h2, hj_pos,
          mul_pos hε (sub_pos.mpr h1)]
      have hb : (1 : ℝ) / (j : ℝ) ≤ 1 := by
        rw [div_le_one hj_pos]
        linarith only [hjR]
      have hc : (0 : ℝ) < 1 / (j : ℝ) := by positivity
      have heq : (1 : ℝ) / (j : ℝ) ^ 2 =
          (1 / (j : ℝ)) * (1 / (j : ℝ)) := by
        field_simp
      rw [heq]
      nlinarith only [ha, hb, hc, hε,
        mul_pos hc (sub_pos.mpr ha),
        mul_nonneg (sub_nonneg.mpr hb) hε.le]
