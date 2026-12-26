import Mathlib
import Conjectures.Bsd.ClosureHwCoverCostRatioP
import Conjectures.Bsd.ClosureHwBlemishExactCostCover

/- Two-slot spread family: low slots at `x = 0` and
`x = logp p - 1/5` give `cover >= 20000 sqrt p` with bounded cost
and zero layout error at `theta = pi/2`, so no uniform cover ratio
`A` and no uniform layoutBlemish coefficient ratio `B` exist for
unbounded `S`.  This closes the uniform-ratio route, not Budgets. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwCoverSpreadLowerFamilyAux

def recipe0 : Recipe :=
  ⟨false, 1, 1 / 10, le_refl 1, fun _ => rfl, by norm_num,
    by norm_num, ⟨5, by norm_num⟩⟩

def return0 (p : Nat.Primes) : Return :=
  ⟨p, 1, 1, one_pos, Or.inl rfl⟩

def slot0 (p : Nat.Primes) (j : Bool × Bool) : Strip where
  x := (if j.1 then logp p - 1 / 5 else 0) -
    (if j.2 then 2 * logp p else 0)
  ℓ := 1 / 10
  m := if j.2 then Real.exp (-logp p) else 1
  C := 1
  b := 2000
  σ := 1
  pos := by norm_num
  short := le_refl _
  weight := by split <;> positivity
  clip := one_pos
  bank := by norm_num
  sign := Or.inl rfl

def layout0 (p : Nat.Primes) : Layout Bool Empty :=
  ⟨recipe0, return0 p, slot0 p, fun a => a.elim⟩

lemma logp_ge_half (p : Nat.Primes) : (1 : ℝ) / 2 ≤ logp p :=
  half_le_logp p

lemma exp_log_div_two (x : ℝ) (hx : 0 < x) :
    Real.exp (Real.log x / 2) = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  congr 1
  ring

lemma legal0 {S : Set Nat.Primes} {p : Nat.Primes} (hp : p ∈ S) :
    (layout0 p).Legal S := by
  have hL := logp_ge_half p
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i <;>
      refine ⟨by simp [layout0, slot0, return0, Return.gap],
        rfl, by
          simp [layout0, slot0, return0, Return.gap]
          congr 1
          ring, rfl, rfl, by simp [layout0, slot0, return0]⟩
  · intro h
    simp [layout0, recipe0] at h
  · intro j j' t ht ht'
    obtain ⟨i, b⟩ := j
    obtain ⟨i', b'⟩ := j'
    cases i <;> cases b <;> cases i' <;> cases b' <;>
      simp only [Prod.mk.injEq, Bool.false_eq_true,
        Bool.true_eq_false, and_false, false_and] at *
    all_goals
      first
        | rfl
        | (exfalso
           simp only [layout0, slot0, Strip.band, Set.mem_Ioc] at ht ht'
           norm_num at ht ht'
           linarith only [ht.1, ht.2, ht'.1, ht'.2, hL])
  · intro i j
    cases i <;> cases j <;>
      simp [layout0, slot0, return0] <;> linarith only [hL]
  · intro a
    exact a.elim
  · intro a
    exact a.elim
  · intro a
    exact a.elim

lemma exp_neg_tenth_ge : (9 : ℝ) / 10 ≤ Real.exp (-1 / 10) := by
  have h := Real.add_one_le_exp (-1 / 10 : ℝ)
  linarith only [h]

lemma one_sub_exp_neg_tenth_ge :
    (1 : ℝ) / 11 ≤ 1 - Real.exp (-1 / 10) := by
  have h1 : (11 : ℝ) / 10 ≤ Real.exp (1 / 10) := by
    have h := Real.add_one_le_exp (1 / 10 : ℝ)
    linarith only [h]
  have hmul : Real.exp (-1 / 10) * Real.exp (1 / 10) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hpos : (0:ℝ) < Real.exp (-1 / 10) := Real.exp_pos _
  have hle : Real.exp (-1 / 10) ≤ 10 / 11 := by
    nlinarith only [hmul, h1, hpos]
  linarith only [hle]

lemma log200_le : Real.log 200 ≤ 6 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (27 : ℝ) / 10 ≤ Real.exp 1 := by
    linarith only [Real.exp_one_gt_d9]
  have hpow : ((27 : ℝ) / 10) ^ 6 ≤ (Real.exp 1) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) h1 6
  have heq : Real.exp 6 = (Real.exp 1) ^ 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [heq]
  norm_num at hpow ⊢
  linarith only [hpow]

lemma slot_cost_le (p : Nat.Primes) (j : Bool × Bool) :
    (slot0 p j).cost recipe0 ≤ 2800401 := by
  have hm_pos : (0:ℝ) < (slot0 p j).m := (slot0 p j).weight
  have hm_le : (slot0 p j).m ≤ 1 := by
    have hm_eq : (slot0 p j).m =
        if j.2 then Real.exp (-logp p) else 1 := rfl
    rw [hm_eq]
    split
    · exact Real.exp_le_one_iff.mpr (by
        have h := logp_pos p
        linarith only [h])
    · exact le_refl 1
  have hlog200_nonneg : (0:ℝ) ≤ Real.log 200 :=
    Real.log_nonneg (by norm_num)
  have hsqrt_le : Real.sqrt (1 / 10) ≤ 1 := by
    have h := Real.sqrt_le_sqrt (show (1:ℝ) / 10 ≤ 1 by norm_num)
    rwa [Real.sqrt_one] at h
  have hℓ : (slot0 p j).ℓ = 1 / 10 := rfl
  have hb : (slot0 p j).b = 2000 := rfl
  have hC1 : (slot0 p j).C = 1 := rfl
  have hN : recipe0.N = 1 := rfl
  have hη : recipe0.η = 1 / 10 := rfl
  have hdiag : (slot0 p j).diag recipe0 ≤ 2400000 := by
    unfold Strip.diag Strip.taxLog
    rw [hℓ, hb, hN, hη]
    norm_num only [Nat.cast_one]
    have hm2 : ((2000 : ℝ) * (slot0 p j).m) ^ 2 ≤ 2000 ^ 2 := by
      have h : (2000 : ℝ) * (slot0 p j).m ≤ 2000 := by
        nlinarith only [hm_le, hm_pos]
      nlinarith only [h, hm_pos, sq_nonneg ((slot0 p j).m - 1)]
    nlinarith only [hm2, log200_le, hlog200_nonneg,
      mul_nonneg (show (0:ℝ) ≤ (1:ℝ) / 10 * (2000:ℝ) ^ 2 by norm_num)
        (sub_nonneg.mpr log200_le)]
  have hlin : (slot0 p j).lin recipe0 ≤ 400400 := by
    unfold Strip.lin Strip.tail
    rw [hℓ, hb, hC1, hN, hη]
    norm_num only [Nat.cast_one]
    have hbracket : (2000 : ℝ) / 1 + ((1 + 1) ^ 2)⁻¹ +
        Real.sqrt (1 / 10) ≤ 2002 := by
      nlinarith only [hsqrt_le]
    have hbracket_nonneg : (0:ℝ) ≤ (2000 : ℝ) / 1 +
        ((1 + 1) ^ 2)⁻¹ + Real.sqrt (1 / 10) := by positivity
    nlinarith only [hm_le, hm_pos, hbracket, hbracket_nonneg,
      mul_nonneg (sub_nonneg.mpr hm_le) hbracket_nonneg]
  unfold Strip.cost
  have hfee : recipe0.fee = 1 := rfl
  rw [hN, hfee]
  norm_num only [Nat.cast_one, one_mul]
  linarith only [hdiag, hlin]

lemma family_bounds {S : Set Nat.Primes} {p : Nat.Primes}
    (hp : p ∈ S) :
    (layout0 p).Legal S ∧ (layout0 p).ret.p = p ∧
      (layout0 p).ret.k = 1 ∧ (layout0 p).d.N = 1 ∧
      (layout0 p).d.rank = false ∧
      20000 * Real.sqrt (p.val : ℝ) ≤ (layout0 p).cover ∧
      (layout0 p).cost ≤ 12000000 ∧ 0 < (layout0 p).cost ∧
      (1 / 1000) * Real.sqrt (p.val : ℝ) * (layout0 p).cost ≤
        (layout0 p).cover ∧
      layoutError (layout0 p) (fun _ : Nat.Primes => Real.pi / 2) =
        0 ∧
      ∀ C : ℝ, 0 < C → 1000000 * C * (p.val : ℝ) *
          Real.sqrt (p.val : ℝ) ≤
        (2 * C + 2 * C * Real.exp ((logp (layout0 p).ret.p +
            (layout0 p).ret.gap) / 2) / Real.log 2) *
          ((Finset.univ : Finset (Bool × Bool)).card : ℝ) *
          ((Real.log 20 + Real.log (((layout0 p).d.N : ℝ) /
            (layout0 p).d.η)) / (32 * Real.log 20)) *
          layoutBlemish (layout0 p) := by
  have hlegal := legal0 hp
  have hp_pos : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hsqrt_pos : (0:ℝ) < Real.sqrt (p.val : ℝ) :=
    Real.sqrt_pos.mpr hp_pos
  obtain ⟨-, -, -, hcover_eq, -⟩ :=
    Conjectures.Bsd.ClosureHwCoverCostRatioP (layout0 p) S hlegal
  -- X and Y lower bounds
  have hX_ge : 100 * Real.sqrt (p.val : ℝ) ≤
      ∑ i, ((layout0 p).slot (i, false)).ℓ *
        ((layout0 p).slot (i, false)).m *
        ((layout0 p).slot (i, false)).b *
        Real.exp (((layout0 p).slot (i, false)).x / 2) := by
    rw [Fintype.sum_bool]
    have hterm_false_nonneg : (0:ℝ) ≤
        ((layout0 p).slot (false, false)).ℓ *
          ((layout0 p).slot (false, false)).m *
          ((layout0 p).slot (false, false)).b *
          Real.exp (((layout0 p).slot (false, false)).x / 2) := by
      simp only [layout0, slot0]
      positivity
    have hterm_true : ((layout0 p).slot (true, false)).ℓ *
          ((layout0 p).slot (true, false)).m *
          ((layout0 p).slot (true, false)).b *
          Real.exp (((layout0 p).slot (true, false)).x / 2) =
        200 * (Real.exp (-1 / 10) * Real.sqrt (p.val : ℝ)) := by
      simp only [layout0, slot0, Bool.false_eq_true, if_false,
        if_true, sub_zero]
      have hexp : Real.exp ((logp p - 1 / 5) / 2) =
          Real.exp (-1 / 10) * Real.sqrt (p.val : ℝ) := by
        rw [show (logp p - 1 / 5) / 2 =
            -1 / 10 + logp p / 2 by ring, Real.exp_add]
        congr 1
        unfold logp
        rw [exp_log_div_two _ hp_pos]
      rw [hexp]
      ring
    have hge : 100 * Real.sqrt (p.val : ℝ) ≤
        200 * (Real.exp (-1 / 10) * Real.sqrt (p.val : ℝ)) := by
      nlinarith only [exp_neg_tenth_ge, hsqrt_pos,
        mul_nonneg (sub_nonneg.mpr exp_neg_tenth_ge) hsqrt_pos.le]
    linarith only [hterm_false_nonneg, hterm_true, hge]
  have hY_ge : (100 : ℝ) ≤
      ∑ i, ((layout0 p).slot (i, false)).m *
        ((layout0 p).slot (i, false)).b *
        Real.exp (-((layout0 p).slot (i, false)).x / 2) *
        (1 - Real.exp (-((layout0 p).slot (i, false)).ℓ)) := by
    rw [Fintype.sum_bool]
    have hterm_true_nonneg : (0:ℝ) ≤
        ((layout0 p).slot (true, false)).m *
          ((layout0 p).slot (true, false)).b *
          Real.exp (-((layout0 p).slot (true, false)).x / 2) *
          (1 - Real.exp (-((layout0 p).slot (true, false)).ℓ)) := by
      simp only [layout0, slot0, Bool.false_eq_true, if_false,
        if_true]
      have hfac : (0:ℝ) ≤ 1 - Real.exp (-(1 / 10 : ℝ)) := by
        linarith only [one_sub_exp_neg_tenth_ge]
      positivity
    have hterm_false : ((layout0 p).slot (false, false)).m *
          ((layout0 p).slot (false, false)).b *
          Real.exp (-((layout0 p).slot (false, false)).x / 2) *
          (1 - Real.exp (-((layout0 p).slot (false, false)).ℓ)) =
        2000 * (1 - Real.exp (-1 / 10)) := by
      simp only [layout0, slot0, Bool.false_eq_true, if_false,
        sub_zero]
      norm_num
    have hge : (100 : ℝ) ≤ 2000 * (1 - Real.exp (-1 / 10)) := by
      linarith only [one_sub_exp_neg_tenth_ge]
    linarith only [hterm_true_nonneg, hterm_false, hge]
  have hcover_ge : 20000 * Real.sqrt (p.val : ℝ) ≤
      (layout0 p).cover := by
    rw [hcover_eq]
    have hfac : (2 : ℝ) ≤ 2 * (1 + Real.exp (-(layout0 p).ret.gap)) := by
      have h := Real.exp_pos (-(layout0 p).ret.gap)
      linarith only [h]
    have hX_nonneg : (0:ℝ) ≤ 100 * Real.sqrt (p.val : ℝ) := by
      positivity
    have hprod := mul_le_mul hX_ge hY_ge (by norm_num)
      (le_trans hX_nonneg hX_ge)
    nlinarith only [hfac, hprod, hsqrt_pos,
      mul_nonneg (sub_nonneg.mpr hfac)
        (mul_nonneg (le_trans hX_nonneg hX_ge) (by norm_num : (0:ℝ) ≤ 100))]
  have hcost_le : (layout0 p).cost ≤ 12000000 := by
    unfold Layout.cost
    have hsum : (∑ j, ((layout0 p).slot j).cost (layout0 p).d) ≤
        ∑ _j : Bool × Bool, (2800401 : ℝ) :=
      Finset.sum_le_sum fun j _ => slot_cost_le p j
    refine le_trans hsum ?_
    simp [Finset.sum_const, Finset.card_univ]
    norm_num
  have hcost_pos : 0 < (layout0 p).cost := by
    unfold Layout.cost
    refine Finset.sum_pos (fun j _ => ?_)
      ⟨(false, false), Finset.mem_univ _⟩
    exact (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1
      ((layout0 p).slot j) (layout0 p).d).2.2.2.2.2.1
  have hratio : (1 / 1000) * Real.sqrt (p.val : ℝ) *
      (layout0 p).cost ≤ (layout0 p).cover := by
    have h : (1 / 1000) * Real.sqrt (p.val : ℝ) *
        (layout0 p).cost ≤
        (1 / 1000) * Real.sqrt (p.val : ℝ) * 12000000 :=
      mul_le_mul_of_nonneg_left hcost_le (by positivity)
    linarith only [h, hcover_ge, hsqrt_pos]
  have herror : layoutError (layout0 p)
      (fun _ : Nat.Primes => Real.pi / 2) = 0 := by
    have hcos : Real.cos (2 * (Real.pi / 2)) = -1 := by
      rw [show 2 * (Real.pi / 2) = Real.pi by ring]
      exact Real.cos_pi
    show (Real.sqrt (1 + 1 * Real.cos (2 * (1 : ℝ) *
        (Real.pi / 2))) + (1 - 1) / 2 * (1 / 10)) *
        (layout0 p).cover = 0
    norm_num only [one_mul, mul_one, sub_self, zero_div]
    rw [hcos]
    norm_num
  refine ⟨hlegal, rfl, rfl, rfl, rfl, hcover_ge, hcost_le,
    hcost_pos, hratio, herror, ?_⟩
  intro C hC
  -- layoutBlemish lower bound
  have hblemish_ge : (40000000 : ℝ) ≤ layoutBlemish (layout0 p) := by
    have hexact := (Conjectures.Bsd.ClosureHwBlemishExactCostCover.2
      (layout0 p)).1
    rw [hexact]
    have hsingle := Finset.single_le_sum
      (f := fun i : Bool × Bool =>
        64 * (((layout0 p).slot i).m * ((layout0 p).slot i).b) ^ 2 *
          (1 - Real.exp (-((layout0 p).slot i).ℓ)) *
          Real.log (2 / ((layout0 p).slot i).ℓ))
      (fun i _ => by
        have hfac : (0:ℝ) ≤
            1 - Real.exp (-((layout0 p).slot i).ℓ) := by
          simp only [layout0, slot0]
          linarith only [one_sub_exp_neg_tenth_ge]
        have hlog : (0:ℝ) ≤ Real.log (2 / ((layout0 p).slot i).ℓ) := by
          simp only [layout0, slot0]
          apply Real.log_nonneg
          norm_num
        positivity)
      (Finset.mem_univ (false, false))
    refine le_trans ?_ hsingle
    simp only [layout0, slot0, Bool.false_eq_true, if_false]
    norm_num only [one_mul]
    have hlog20 : (2 : ℝ) ≤ Real.log 20 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h1 : Real.exp 1 ≤ 14 / 5 := by
        linarith only [Real.exp_one_lt_d9]
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hsq]
      nlinarith only [h1, Real.exp_pos 1]
    nlinarith only [one_sub_exp_neg_tenth_ge, hlog20,
      mul_nonneg (sub_nonneg.mpr one_sub_exp_neg_tenth_ge)
        (show (0:ℝ) ≤ Real.log 20 by linarith only [hlog20])]
  -- coefficient factor lower bound
  have hgap : (layout0 p).ret.gap = 2 * logp p := by
    simp [layout0, return0, Return.gap]
  have hexp_span : Real.exp ((logp (layout0 p).ret.p +
      (layout0 p).ret.gap) / 2) =
      (p.val : ℝ) * Real.sqrt (p.val : ℝ) := by
    have hret : (layout0 p).ret.p = p := rfl
    rw [hret, hgap,
      show (logp p + 2 * logp p) / 2 = logp p + logp p / 2 by ring,
      Real.exp_add]
    unfold logp
    rw [Real.exp_log hp_pos, exp_log_div_two _ hp_pos]
  have hlog2_pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith only [Real.log_two_lt_d9]
  have hcoeff_ge : 2 * C * (p.val : ℝ) * Real.sqrt (p.val : ℝ) ≤
      2 * C + 2 * C * Real.exp ((logp (layout0 p).ret.p +
        (layout0 p).ret.gap) / 2) / Real.log 2 := by
    rw [hexp_span]
    have hdiv : 2 * C * ((p.val : ℝ) * Real.sqrt (p.val : ℝ)) ≤
        2 * C * ((p.val : ℝ) * Real.sqrt (p.val : ℝ)) /
          Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      nlinarith only [hC, hp_pos, hsqrt_pos, hlog2_le,
        mul_nonneg (mul_nonneg hC.le hp_pos.le) hsqrt_pos.le]
    have heq : 2 * C * ((p.val : ℝ) * Real.sqrt (p.val : ℝ)) /
        Real.log 2 =
        2 * C * ((p.val : ℝ) * Real.sqrt (p.val : ℝ)) / Real.log 2 :=
      rfl
    nlinarith only [hdiv, hC]
  have hcard : ((Finset.univ : Finset (Bool × Bool)).card : ℝ) = 4 := by
    simp
  have hF_ge : (1 : ℝ) / 32 ≤
      (Real.log 20 + Real.log (((layout0 p).d.N : ℝ) /
        (layout0 p).d.η)) / (32 * Real.log 20) := by
    have hlog20_pos : (0:ℝ) < Real.log 20 :=
      Real.log_pos (by norm_num)
    have harg : ((layout0 p).d.N : ℝ) / (layout0 p).d.η = 10 := by
      simp [layout0, recipe0]
    rw [harg]
    have hlog10 : (0:ℝ) ≤ Real.log 10 :=
      Real.log_nonneg (by norm_num)
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 32 * Real.log 20)]
    nlinarith only [hlog10, hlog20_pos]
  have hcoeff_nonneg : (0:ℝ) ≤
      2 * C + 2 * C * Real.exp ((logp (layout0 p).ret.p +
        (layout0 p).ret.gap) / 2) / Real.log 2 := by
    have hdiv_nonneg : (0:ℝ) ≤ 2 * C *
        Real.exp ((logp (layout0 p).ret.p +
          (layout0 p).ret.gap) / 2) / Real.log 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le)
        (Real.exp_pos _).le) hlog2_pos.le
    linarith only [hdiv_nonneg, hC]
  have hcard_nonneg : (0:ℝ) ≤
      ((Finset.univ : Finset (Bool × Bool)).card : ℝ) := by
    rw [hcard]; norm_num
  have hF_nonneg : (0:ℝ) ≤
      (Real.log 20 + Real.log (((layout0 p).d.N : ℝ) /
        (layout0 p).d.η)) / (32 * Real.log 20) :=
    le_trans (by norm_num) hF_ge
  have hstep1 := mul_le_mul hcoeff_ge (le_of_eq hcard.symm)
    (by norm_num) hcoeff_nonneg
  have hstep2 := mul_le_mul hstep1 hF_ge (by norm_num)
    (mul_nonneg hcoeff_nonneg hcard_nonneg)
  have hprod := mul_le_mul hstep2 hblemish_ge (by norm_num)
    (mul_nonneg (mul_nonneg hcoeff_nonneg hcard_nonneg) hF_nonneg)
  have hmono : (0:ℝ) ≤ C * (p.val : ℝ) * Real.sqrt (p.val : ℝ) :=
    mul_nonneg (mul_nonneg hC.le hp_pos.le) hsqrt_pos.le
  nlinarith only [hprod, hmono]

end ClosureHwCoverSpreadLowerFamilyAux

open ClosureHwCoverSpreadLowerFamilyAux in
theorem Conjectures.Bsd.ClosureHwCoverSpreadLowerFamily : (∀ (S : Set Nat.Primes) (p : Nat.Primes), p ∈ S → ∃ L : OAI.NumberTheory.RankCircuits.Assembly.Layout Bool Empty, L.Legal S ∧ L.ret.p = p ∧ L.ret.k = 1 ∧ L.d.N = 1 ∧ L.d.rank = false ∧ 20000 * Real.sqrt (p.val : ℝ) ≤ L.cover ∧ L.cost ≤ 12000000 ∧ 0 < L.cost ∧ (1 / 1000) * Real.sqrt (p.val : ℝ) * L.cost ≤ L.cover ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L (fun _ : Nat.Primes => Real.pi / 2) = 0 ∧ ∀ C : ℝ, 0 < C → 1000000 * C * (p.val : ℝ) * Real.sqrt (p.val : ℝ) ≤ (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * ((Finset.univ : Finset (Bool × Bool)).card : ℝ) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L) ∧ (∀ (S : Set Nat.Primes), (∀ M : ℕ, ∃ p : Nat.Primes, p ∈ S ∧ M < p.val) → ¬ ∃ A : ℝ, ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → L.cover ≤ A * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L (fun _ : Nat.Primes => Real.pi / 2))) ∧ (∀ (S : Set Nat.Primes) (C : ℝ), 0 < C → (∀ M : ℕ, ∃ p : Nat.Primes, p ∈ S ∧ M < p.val) → ¬ ∃ B : ℝ, ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ B * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L (fun _ : Nat.Primes => Real.pi / 2))) := by
  refine ⟨fun S p hp => ⟨layout0 p, family_bounds hp⟩, ?_, ?_⟩
  · intro S hunb hA
    obtain ⟨A, hA⟩ := hA
    obtain ⟨M, hM⟩ := exists_nat_gt ((1000 * |A|) ^ 2)
    obtain ⟨p, hpS, hpM⟩ := hunb M
    obtain ⟨-, -, -, -, -, -, -, hcost_pos, hratio, herror, -⟩ :=
      family_bounds hpS
    have hle := hA (layout0 p) (legal0 hpS)
    rw [herror, show (layout0 p).cost + 0 = (layout0 p).cost by ring] at hle
    have hsqrt_gt : 1000 * |A| < Real.sqrt (p.val : ℝ) := by
      have h1 : (1000 * |A|) ^ 2 < (p.val : ℝ) := by
        refine lt_trans hM ?_
        exact_mod_cast hpM
      have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hgt : A * (layout0 p).cost <
        (1 / 1000) * Real.sqrt (p.val : ℝ) * (layout0 p).cost := by
      have h1 : A ≤ |A| := le_abs_self A
      have h2 : (1000 : ℝ) * A < Real.sqrt (p.val : ℝ) := by
        nlinarith only [hsqrt_gt, h1]
      have h3 := mul_lt_mul_of_pos_right h2 hcost_pos
      nlinarith only [h3]
    linarith only [hle, hratio, hgt]
  · intro S C hC hunb hB
    obtain ⟨B, hB⟩ := hB
    obtain ⟨M, hM⟩ := exists_nat_gt ((12 * |B| / C + 1) ^ 2)
    obtain ⟨p, hpS, hpM⟩ := hunb M
    obtain ⟨-, -, -, -, -, -, hcost_le, hcost_pos, -, herror,
      hcoeff⟩ := family_bounds hpS
    have hle := hB (layout0 p) (legal0 hpS)
    rw [herror, show (layout0 p).cost + 0 = (layout0 p).cost by ring] at hle
    have hcoeff' := hcoeff C hC
    have hp_pos : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
    have hp_ge_one : (1:ℝ) ≤ p.val := by
      exact_mod_cast p.property.pos
    have hsqrt_gt : 12 * |B| / C + 1 < Real.sqrt (p.val : ℝ) := by
      have h1 : (12 * |B| / C + 1) ^ 2 < (p.val : ℝ) := by
        refine lt_trans hM ?_
        exact_mod_cast hpM
      have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
      have hnonneg : (0:ℝ) ≤ 12 * |B| / C + 1 := by positivity
      rwa [Real.sqrt_sq hnonneg] at h2
    have hgt : B * (layout0 p).cost <
        1000000 * C * (p.val : ℝ) * Real.sqrt (p.val : ℝ) := by
      have hBcost : B * (layout0 p).cost ≤ |B| * 12000000 := by
        refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self B)
          hcost_pos.le) ?_
        exact mul_le_mul_of_nonneg_left hcost_le (abs_nonneg B)
      have hsqrt_pos : (0:ℝ) < Real.sqrt (p.val : ℝ) :=
        Real.sqrt_pos.mpr hp_pos
      have h1 : 12 * |B| < C * Real.sqrt (p.val : ℝ) := by
        have h := mul_lt_mul_of_pos_left hsqrt_gt hC
        rw [mul_add, mul_one] at h
        have heq : C * (12 * |B| / C) = 12 * |B| := by
          field_simp
        linarith only [h, heq, hC]
      nlinarith only [hBcost, h1, hp_ge_one, hsqrt_pos, hC,
        mul_nonneg (sub_nonneg.mpr hp_ge_one)
          (mul_nonneg hC.le hsqrt_pos.le)]
    linarith only [hle, hcoeff', hgt]
