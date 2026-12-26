import Mathlib
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M10DeployWorkerLayoutPack

/-!
Deploy Ballot and Divide for `FlatsIndstepDeployApiV1`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/HeckeWeil/Flats/Deploy/{Ballot,Divide}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.FlatsIndstepDeployApiV1

open scoped Classical
open Finset
open Conjectures.Bsd.ShaFlatsIndstepV1

namespace ScaleDeploy.Theater

open Script Seg

/-! ### Ballot (`Deploy/Ballot.lean`) -/

namespace Ballot

abbrev Row (c : Scale) := c.Size × Bool
abbrev Column (c : Scale) := Option (Tick c × c.Page)
abbrev Keys (c : Scale) (n : ℕ) := c.Size → Fin n → Column c
def ceiling (c : Scale) := 2 ^ (10 * c.h)
abbrev Weight (c : Scale) := Fin (ceiling c + 1)

lemma ceiling_pos (c : Scale) : 0 < ceiling c := pow_pos (by decide : 0 < 2) _

lemma one_lt_ceiling_succ (c : Scale) : 1 < ceiling c + 1 := by
  have := ceiling_pos c; omega

def one (c : Scale) : Weight c := ⟨1, one_lt_ceiling_succ c⟩

def accrue {c : Scale} (b : Bool) (w : Weight c) :=
  if b then w.val + w.val / c.h + 1 else (w.val - w.val / c.h) + 1

def step {c : Scale} (q : Bool × Weight c) : Weight c :=
  ⟨min (ceiling c) (accrue q.1 q.2), Nat.lt_succ_of_le (min_le_left ..)⟩

lemma clog_ceiling_succ_le (c : Scale) : Nat.clog 2 (ceiling c + 1) ≤ 10 * c.h + 1 := by
  apply ScaleAux.clog_le_of_le_pow
  unfold ceiling
  rw [pow_succ, mul_two]
  have := pow_pos (by decide : 0 < 2) (10 * c.h)
  omega

lemma step_gates {c : Scale} : Gates (step (c := c)) (c.h ^ 8) := by
  apply GatesAux.via_fin
  let S := Bool × Weight c
  let D0 := Deck.own S
  have hb : Cost D0 (fun q : S => q.1 = true) 0 :=
    CostAux.map (CostAux.fst (CostAux.own S)) GatesAux.true_eq
  have hw : Cost D0 (fun q : S => q.2.val) 0 :=
    CostAux.fin_val (CostAux.snd (CostAux.own S))
  have hdiv : Cost D0 (fun q : S => q.2.val / c.h) 0 := by
    have h1 := CostAux.map hw (GatesAux.divTwo (10000 * c.dp))
    refine CostAux.congr (CostAux.le h1 (by omega)) (fun q => ?_)
    exact congrArg (fun d => q.2.val / d) (ScaleAux.h_pow2 c).symm
  have hadd := CostAux.succNat (CostAux.addNat hw hdiv)
  have hsub := CostAux.succNat (CostAux.subNat hw hdiv)
  have hacc := CostAux.iteNat hb hadd hsub
  have hmin := CostAux.minNat (CostAux.const D0 (ceiling c)) hacc
  -- Span bounds
  have hsp_w : span (fun q : S => q.2.val) ≤ 10 * c.h + 1 :=
    span_le_of_lt (fun q => q.2.isLt.trans_le
      ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
        (ScaleAux.two_pow_le_two_pow_iff (clog_ceiling_succ_le c))))
  have hsp_div : span (fun q : S => q.2.val / c.h) ≤ 10 * c.h + 1 :=
    span_le_of_lt (fun q => (Nat.div_le_self _ _).trans_lt
      (q.2.isLt.trans_le ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
        (ScaleAux.two_pow_le_two_pow_iff (clog_ceiling_succ_le c)))))
  have hsp_add : span (fun q : S => q.2.val + q.2.val / c.h) ≤ 10 * c.h + 2 :=
    span_le_of_lt (fun q => by
      have h1 : q.2.val < 2 ^ (10 * c.h + 1) := q.2.isLt.trans_le
        ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
          (ScaleAux.two_pow_le_two_pow_iff (clog_ceiling_succ_le c)))
      have h2 : q.2.val / c.h < 2 ^ (10 * c.h + 1) := (Nat.div_le_self _ _).trans_lt h1
      rw [show 10 * c.h + 2 = (10 * c.h + 1) + 1 by omega, pow_succ, mul_two]; omega)
  have hsp_add1 : span (fun q : S => (q.2.val + q.2.val / c.h).succ) ≤ 10 * c.h + 3 :=
    span_le_of_lt (fun q => by
      have h1 : q.2.val + q.2.val / c.h < 2 ^ (10 * c.h + 2) := by
        have ha : q.2.val < 2 ^ (10 * c.h + 1) := q.2.isLt.trans_le
          ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
            (ScaleAux.two_pow_le_two_pow_iff (clog_ceiling_succ_le c)))
        have hb' : q.2.val / c.h < 2 ^ (10 * c.h + 1) := (Nat.div_le_self _ _).trans_lt ha
        rw [show 10 * c.h + 2 = (10 * c.h + 1) + 1 by omega, pow_succ, mul_two]; omega
      have hp : 1 ≤ 2 ^ (10 * c.h + 2) := pow_pos (by decide : 0 < 2) _
      rw [show 10 * c.h + 3 = (10 * c.h + 2) + 1 by omega, pow_succ, mul_two]; omega)
  have hsp_sub : span (fun q : S => q.2.val - q.2.val / c.h) ≤ 10 * c.h + 1 :=
    span_le_of_lt (fun q => (Nat.sub_le _ _).trans_lt
      (q.2.isLt.trans_le ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
        (ScaleAux.two_pow_le_two_pow_iff (clog_ceiling_succ_le c)))))
  have hsp_sub1 : span (fun q : S => (q.2.val - q.2.val / c.h).succ) ≤ 10 * c.h + 2 :=
    span_le_of_lt (fun q => by
      have h1 : q.2.val - q.2.val / c.h < 2 ^ (10 * c.h + 1) := (Nat.sub_le _ _).trans_lt
        (q.2.isLt.trans_le ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
          (ScaleAux.two_pow_le_two_pow_iff (clog_ceiling_succ_le c))))
      have hp : 1 ≤ 2 ^ (10 * c.h + 1) := pow_pos (by decide : 0 < 2) _
      rw [show 10 * c.h + 2 = (10 * c.h + 1) + 1 by omega, pow_succ, mul_two]; omega)
  have hsp_ceil : span (fun _ : S => ceiling c) ≤ 10 * c.h + 1 :=
    span_le_of_lt (fun _ => by
      unfold ceiling; rw [pow_succ, mul_two]
      have := pow_pos (by decide : 0 < 2) (10 * c.h); omega)
  have hsp_acc : span (fun q : S => if q.1 = true then (q.2.val + q.2.val / c.h).succ
      else (q.2.val - q.2.val / c.h).succ) ≤ 10 * c.h + 3 :=
    span_le_of_lt (fun q => by
      split
      · exact (span_lt (fun q : S => (q.2.val + q.2.val / c.h).succ) q).trans_le
          (ScaleAux.two_pow_le_two_pow_iff hsp_add1)
      · exact (span_lt (fun q : S => (q.2.val - q.2.val / c.h).succ) q).trans_le
          (ScaleAux.two_pow_le_two_pow_iff (by omega)))
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hh_big : 2 ^ 20 ≤ c.h := by
    rw [ScaleAux.h_pow2 c]; exact ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hbound : 2 ^ 15 * (10 * c.h + 3) ≤ c.h ^ 8 := by
    have h1 : 10 * c.h + 3 ≤ 11 * c.h := by omega
    have h2 : 2 ^ 15 * 11 ≤ c.h := by omega
    have hh1 : 1 ≤ c.h := ScaleAux.h_pos c
    calc 2 ^ 15 * (10 * c.h + 3) ≤ 2 ^ 15 * (11 * c.h) := Nat.mul_le_mul_left _ h1
      _ = (2 ^ 15 * 11) * c.h := by ring
      _ ≤ c.h * c.h := Nat.mul_le_mul_right c.h h2
      _ = c.h ^ 2 := (pow_two c.h).symm
      _ ≤ c.h ^ 8 := Nat.pow_le_pow_right hh1 (by decide)
  refine CostAux.congr (CostAux.le hmin (by omega)) (fun q => ?_)
  rcases q with ⟨b, w⟩
  cases b <;> simp [step, accrue]

def score {c : Scale} (now : Row c → Weight c) (b : Bool) :=
  ∑ r, (step (decide (b = r.2), now r)).val

def vote {c : Scale} (now : Row c → Weight c) := decide (score now true < score now false)

lemma score_gates {c : Scale} (b : Bool) :
    Gates (fun now : Row c → Weight c => score now b) (c.h ^ 10) := by
  let S := Row c → Weight c
  let D0 := Deck.own S
  have hterm (r : Row c) : Cost D0 (fun now : S => (step (decide (b = r.2), now r)).val) (c.h ^ 8) := by
    have h1 := CostAux.fin_val (CostAux.map
      (CostAux.pair (CostAux.const D0 (decide (b = r.2))) (CostAux.eval (CostAux.own S) r))
      (step_gates (c := c)))
    exact CostAux.le h1 (by omega)
  have hsum := CostAux.sumNat (D := D0)
    (f := fun (now : S) (r : Row c) => (step (decide (b = r.2), now r)).val)
    (ks := fun _ => c.h ^ 8) Finset.univ hterm
  refine CostAux.le hsum ?_
  have hcard : (Finset.univ : Finset (Row c)).card = 2 * c.maxInputs := by
    simp [Row, Fintype.card_prod, Fintype.card_fin, mul_comm]
  simp only [Finset.sum_const, smul_eq_mul, hcard]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have h2mi : 2 * c.maxInputs ≤ c.h := by
    rw [ScaleAux.maxInputs_pow2 c, ScaleAux.h_pow2 c]
    calc 2 * 2 ^ (128 * c.dp) = 2 ^ (1 + 128 * c.dp) := by rw [pow_add, pow_one]
      _ ≤ 2 ^ (10000 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hsp : span (fun now : S => ∑ r : Row c, (step (decide (b = r.2), now r)).val) ≤ 11 * c.h := by
    apply span_le_of_lt
    intro now
    have hle : (∑ r : Row c, (step (decide (b = r.2), now r)).val) ≤
        2 * c.maxInputs * (ceiling c + 1) := by
      calc (∑ r : Row c, (step (decide (b = r.2), now r)).val)
          ≤ ∑ _r : Row c, (ceiling c + 1) := Finset.sum_le_sum (fun r _ => (step _).isLt.le)
        _ = 2 * c.maxInputs * (ceiling c + 1) := by
            simp [Row, Fintype.card_prod, Fintype.card_fin, mul_comm]
    have hceil : ceiling c + 1 ≤ 2 ^ (10 * c.h + 1) :=
      (Nat.le_pow_clog (by decide : 1 < 2) _).trans (ScaleAux.two_pow_le_two_pow_iff (clog_ceiling_succ_le c))
    have h2m : 2 * c.maxInputs ≤ 2 ^ (1 + 128 * c.dp) := by
      rw [ScaleAux.maxInputs_pow2 c, pow_add, pow_one]
    calc (∑ r : Row c, (step (decide (b = r.2), now r)).val)
        ≤ 2 ^ (1 + 128 * c.dp) * 2 ^ (10 * c.h + 1) := hle.trans (Nat.mul_le_mul h2m hceil)
      _ = 2 ^ (1 + 128 * c.dp + (10 * c.h + 1)) := (pow_add 2 _ _).symm
      _ < 2 ^ (11 * c.h) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hh1 : 1 ≤ c.h := ScaleAux.h_pos c
  have h16 : 16 * (11 * c.h) ≤ c.h ^ 8 := by
    have : 176 ≤ c.h := by rw [ScaleAux.h_pow2 c]; exact (by decide : 176 ≤ 2 ^ 8).trans (ScaleAux.two_pow_le_two_pow_iff (by omega))
    calc 16 * (11 * c.h) = 176 * c.h := by ring
      _ ≤ c.h * c.h := Nat.mul_le_mul_right c.h this
      _ = c.h ^ 2 := (pow_two c.h).symm
      _ ≤ c.h ^ 8 := Nat.pow_le_pow_right hh1 (by decide)
  have h2le : 2 ≤ c.h := by omega
  calc 2 * c.maxInputs * c.h ^ 8 + 2 * c.maxInputs * (16 * span _)
      ≤ c.h * c.h ^ 8 + c.h * c.h ^ 8 := by gcongr; exact (Nat.mul_le_mul_left 16 hsp).trans h16
    _ = 2 * c.h ^ 9 := by ring
    _ ≤ c.h * c.h ^ 9 := Nat.mul_le_mul_right _ h2le
    _ = c.h ^ 10 := by ring

lemma vote_gates {c : Scale} : Gates (vote (c := c)) (c.h ^ 12) := by
  let S := Row c → Weight c
  let D0 := Deck.own S
  have ht : Cost D0 (fun now : S => score now true) (c.h ^ 10) := score_gates true
  have hf : Cost D0 (fun now : S => score now false) (c.h ^ 10) := score_gates false
  have hlt := CostAux.ltNat ht hf
  have hdec := CostAux.decide_wire _ hlt
  refine CostAux.le hdec ?_
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hsp (b : Bool) : span (fun now : S => score now b) ≤ 11 * c.h := by
    apply span_le_of_lt
    intro now
    have hle : score now b ≤ 2 * c.maxInputs * (ceiling c + 1) := by
      unfold score
      calc (∑ r : Row c, (step (decide (b = r.2), now r)).val)
          ≤ ∑ _r : Row c, (ceiling c + 1) := Finset.sum_le_sum (fun r _ => (step _).isLt.le)
        _ = 2 * c.maxInputs * (ceiling c + 1) := by
            simp [Row, Fintype.card_prod, Fintype.card_fin, mul_comm]
    have hceil : ceiling c + 1 ≤ 2 ^ (10 * c.h + 1) :=
      (Nat.le_pow_clog (by decide : 1 < 2) _).trans (ScaleAux.two_pow_le_two_pow_iff (clog_ceiling_succ_le c))
    have h2m : 2 * c.maxInputs ≤ 2 ^ (1 + 128 * c.dp) := by
      rw [ScaleAux.maxInputs_pow2 c, pow_add, pow_one]
    calc score now b ≤ 2 ^ (1 + 128 * c.dp) * 2 ^ (10 * c.h + 1) := hle.trans (Nat.mul_le_mul h2m hceil)
      _ = 2 ^ (1 + 128 * c.dp + (10 * c.h + 1)) := (pow_add 2 _ _).symm
      _ < 2 ^ (11 * c.h) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hspt := hsp true
  have hspf := hsp false
  have hh1 : 1 ≤ c.h := ScaleAux.h_pos c
  have h352 : 16 * (11 * c.h) ≤ c.h ^ 10 := by
    have : 176 ≤ c.h := by rw [ScaleAux.h_pow2 c]; exact (by decide : 176 ≤ 2 ^ 8).trans (ScaleAux.two_pow_le_two_pow_iff (by omega))
    calc 16 * (11 * c.h) = 176 * c.h := by ring
      _ ≤ c.h * c.h := Nat.mul_le_mul_right c.h this
      _ = c.h ^ 2 := (pow_two c.h).symm
      _ ≤ c.h ^ 10 := Nat.pow_le_pow_right hh1 (by decide)
  have h3le : 3 ≤ c.h ^ 2 := by
    have : 2 ≤ c.h := by omega
    calc 3 ≤ 4 := by decide
      _ = 2 ^ 2 := by decide
      _ ≤ c.h ^ 2 := Nat.pow_le_pow_left this 2
  have hmax : 16 * max (span (fun now : S => score now true)) (span (fun now : S => score now false)) ≤ c.h ^ 10 :=
    (Nat.mul_le_mul_left 16 (max_le hspt hspf)).trans h352
  calc c.h ^ 10 + c.h ^ 10 + 16 * max _ _ ≤ 3 * c.h ^ 10 := by omega
    _ ≤ c.h ^ 2 * c.h ^ 10 := Nat.mul_le_mul_right _ h3le
    _ = c.h ^ 12 := by ring

lemma cheap {c : Scale} (now : Row c → Weight c) :
    score now (vote now) ≤ ∑ r, ((now r).val + 1) := by
  have h : score now true + score now false ≤ 2 * ∑ r, ((now r).val + 1) := by
    unfold score; rw [← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro r _
    simp only [step]
    refine (Nat.add_le_add (min_le_right ..) (min_le_right ..)).trans ?_
    have := Nat.div_le_self (now r).val c.h
    cases r.2 <;> simp [accrue] <;> omega
  by_cases t : score now true < score now false <;> simp [vote, t] <;> omega

section PostDef
variable {c : Scale} {n : ℕ} (k : Keys c n)

def report (x : Bits n) (r : Row c) (j : Fin n) :=
  (k r.1 j, decide (x j = r.2))

def post (x : Bits n) : Bits n :=
  let current := fun r => scan (one c) step (report k x r)
  fun j => vote (fun r => current r j)

end PostDef

lemma post_gates {c : Scale} {n : ℕ} (hn : n ≤ c.taskCost) :
    Gates (fun q : Keys c n × Bits n => post q.1 q.2) (c.E / c.J ^ 8) := by
  let S := Keys c n × Bits n
  let D0 := Deck.own S
  have hk : Cost D0 (fun q : S => q.1) 0 := CostAux.fst (CostAux.own S)
  have hx : Cost D0 (fun q : S => q.2) 0 := CostAux.snd (CostAux.own S)
  let curF : S → Row c → Fin n → Weight c :=
    fun q r => scan (one c) step (report q.1 q.2 r)
  have hrep (r : Row c) : Cost D0 (fun q : S => report q.1 q.2 r) (∑ _j : Fin n, 1) := by
    refine CostAux.pi fun j => ?_
    have hkj : Cost D0 (fun q : S => q.1 r.1 j) 0 := CostAux.eval (CostAux.eval hk r.1) j
    have hxj : Cost D0 (fun q : S => q.2 j) 0 := CostAux.eval hx j
    have hdec : Cost D0 (fun q : S => decide (q.2 j = r.2)) 1 := by
      cases r.2
      · have h1 := CostAux.map hxj GatesAux.notBool
        exact CostAux.congr (CostAux.le h1 (by omega)) (fun q => by cases q.2 j <;> rfl)
      · exact CostAux.congr (CostAux.le hxj (by omega)) (fun q => by cases q.2 j <;> rfl)
    exact CostAux.le (CostAux.pair hkj hdec) (by omega)
  have hcur : Cost D0 curF
      (∑ _r : Row c, (n + 2 ^ (shield 50) * sortCost n
        (width (Column c) + width Bool + width (Weight c) + c.h ^ 8))) := by
    refine CostAux.pi fun r => ?_
    have hs := CostAux.map (hrep r)
      (scan_gates (α := Column c) (β := Bool) (γ := Weight c) (one c) step step_gates)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
    exact hs
  have hv_inner : Cost (deckAdd D0 curF) (fun (q : S) (j : Fin n) => vote (fun r => curF q r j))
      (∑ _j : Fin n, c.h ^ 12) := by
    refine CostAux.pi fun j => ?_
    have hnow : Cost (deckAdd D0 curF) (fun (q : S) (r : Row c) => curF q r j) 0 := by
      have h1 : Cost (deckAdd D0 curF) (fun (q : S) (r : Row c) => curF q r j) (∑ _r : Row c, 0) :=
        CostAux.pi fun r => CostAux.eval (CostAux.eval (CostAux.last D0 curF) r) j
      exact CostAux.le h1 (by simp)
    exact CostAux.le (CostAux.map hnow vote_gates) (by omega)
  have htot := CostAux.bind hcur hv_inner
  refine CostAux.le htot ?_
  have hcardR : (Finset.univ : Finset (Row c)).card = 2 * c.maxInputs := by
    simp [Row, Fintype.card_prod, Fintype.card_fin, mul_comm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hcardR]
  unfold sortCost
  rw [shield_eq, shield_eq]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have htc := taskCost_pow2 c
  have h1n : 1 + n ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ + 1) := by
    have : 1 ≤ c.taskCost := by rw [htc]; exact pow_pos (by decide : 0 < 2) _
    calc 1 + n ≤ 2 * c.taskCost := by omega
      _ = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ + 1) := by
          rw [htc, pow_succ, mul_comm]
  have hclogn : Nat.clog 2 n ≤ 2 * c.h := by
    apply ScaleAux.clog_le_of_le_pow
    exact (Nat.le_add_left n 1).trans (h1n.trans (ScaleAux.two_pow_le_two_pow_iff (by omega)))
  have h1log : 1 + Nat.clog 2 n ≤ 2 ^ (10002 * c.dp) := by
    have h2 : Nat.clog 2 n ≤ 2 * 2 ^ (10000 * c.dp) := by rwa [ScaleAux.h_pow2 c] at hclogn
    have hp : 1 ≤ 2 ^ (10000 * c.dp) := pow_pos (by decide : 0 < 2) _
    calc 1 + Nat.clog 2 n ≤ 4 * 2 ^ (10000 * c.dp) := by omega
      _ = 2 ^ (2 + 10000 * c.dp) := by rw [pow_add]; ring
      _ ≤ 2 ^ (10002 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hwCol : width (Column c) ≤ 3 * c.h := by
    simp only [Column, Tick, width_option, width_prod, width_fin]
    have hp := clog_pageCount_le c
    have hT : Nat.clog 2 c.T = c.dT := by rw [c.T_eq, Nat.clog_pow 2 _ (by decide)]
    rw [hT]; omega
  have hwW : width (Weight c) ≤ 10 * c.h + 1 := by
    rw [width_fin]; exact clog_ceiling_succ_le c
  have hWbig : 1 + Nat.clog 2 n + (width (Column c) + width Bool + width (Weight c) + c.h ^ 8) ≤
      2 ^ (90000 * c.dp) := by
    rw [width_bool]
    have hh8 : c.h ^ 8 = 2 ^ (80000 * c.dp) := by
      rw [ScaleAux.h_pow2 c, ← pow_mul, mul_comm (10000 * c.dp) 8]; congr 1; omega
    have h16h : 16 * c.h ≤ 2 ^ (80000 * c.dp) := by
      rw [ScaleAux.h_pow2 c]
      calc 16 * 2 ^ (10000 * c.dp) = 2 ^ (4 + 10000 * c.dp) := by rw [pow_add]; ring
        _ ≤ 2 ^ (80000 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    have hp : 2 ≤ 2 ^ (80000 * c.dp) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (80000 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    have h3 : 1 + Nat.clog 2 n + (width (Column c) + 1 + width (Weight c) + c.h ^ 8) ≤
        4 * 2 ^ (80000 * c.dp) := by omega
    calc _ ≤ 4 * 2 ^ (80000 * c.dp) := h3
      _ = 2 ^ (2 + 80000 * c.dp) := by rw [pow_add]; ring
      _ ≤ 2 ^ (90000 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hterm1 : 2 * c.maxInputs * n ≤ c.E / c.J ^ 8 / 4 := by
    rw [E_div_J_pow2 c 8 (by decide), show (4 : ℕ) = 2 ^ 2 by decide, Nat.pow_div (by omega) (by decide)]
    calc 2 * c.maxInputs * n ≤ 2 * 2 ^ (128 * c.dp) * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ) := by
          rw [ScaleAux.maxInputs_pow2 c, ← htc]; gcongr
      _ = 2 ^ (1 + 128 * c.dp + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ)) := by
          rw [pow_add, pow_add, pow_one]
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hterm2 : 2 * c.maxInputs * (2 ^ 50 * (2 ^ 64 * (1 + n) * (1 + Nat.clog 2 n) ^ 2 *
      (1 + Nat.clog 2 n + (width (Column c) + width Bool + width (Weight c) + c.h ^ 8)))) ≤ c.E / c.J ^ 8 / 4 := by
    rw [E_div_J_pow2 c 8 (by decide), show (4 : ℕ) = 2 ^ 2 by decide, Nat.pow_div (by omega) (by decide)]
    calc _ ≤ 2 * 2 ^ (128 * c.dp) * (2 ^ 50 * (2 ^ 64 *
            2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ + 1) *
            (2 ^ (10002 * c.dp)) ^ 2 * 2 ^ (90000 * c.dp))) := by
          rw [ScaleAux.maxInputs_pow2 c]; gcongr
      _ = 2 ^ (1 + 128 * c.dp + 50 + 64 +
            (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ + 1) +
            2 * (10002 * c.dp) + 90000 * c.dp) := by
          rw [← pow_mul, mul_comm (10002 * c.dp) 2]
          simp only [← pow_add, pow_one]; ring_nf
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hterm3 : n * c.h ^ 12 ≤ c.E / c.J ^ 8 / 4 := by
    rw [E_div_J_pow2 c 8 (by decide), show (4 : ℕ) = 2 ^ 2 by decide, Nat.pow_div (by omega) (by decide)]
    calc n * c.h ^ 12 ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ) * (2 ^ (10000 * c.dp)) ^ 12 := by
          rw [← htc, ← ScaleAux.h_pow2 c]; gcongr
      _ = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ + 12 * (10000 * c.dp)) := by
          rw [← pow_mul, mul_comm (10000 * c.dp) 12, ← pow_add]
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  rw [mul_add]
  omega

section BallotProof
variable {c : Scale} {n : ℕ} (k : Keys c n)

def meter (x : Bits n) (r : Row c) :=
  states (one c) step (report k x r)

def now (x : Bits n) (j : Fin n) (r : Row c) :=
  meter k x r (k r.1 j) j.castSucc

lemma post_congr (x y : Bits n) (j : Fin n) (h : ∀ i < j, x i = y i) :
    post k x j = post k y j := by
  change vote (now k x j) = vote (now k y j)
  congr 1; funext r
  suffices ∀ i : Fin (n + 1), i.val ≤ j.val →
      meter k x r (k r.1 j) i = meter k y r (k r.1 j) i from this _ le_rfl
  intro i
  unfold meter
  induction i using Fin.induction with
  | zero => intro; rfl
  | succ i ih =>
    intro hle
    have l : i < j := hle
    rw [states_step, states_step, ih l.le,
      show report k x r i = report k y r i by simp [report, h i l]]

lemma posted : ∃! x, x = post k x := by
  let x := wellFounded_lt.fix (C := fun _ => Bool) (fun j f =>
    post k (fun i => if h : i < j then f i h else false) j)
  have e : x = post k x := by
    funext j; unfold x; rw [WellFounded.fix_eq]
    exact post_congr k _ x j (fun i h => dite_eq_left h)
  refine ⟨x, e, fun y (hy : y = post k y) => ?_⟩
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [hy, e]
    exact post_congr k y x j ih

variable (x : Bits n)

lemma meter_step (r : Row c) (a : Column c) (j : Fin n) :
    meter k x r a j.succ =
      if k r.1 j = a then step (decide (x j = r.2), meter k x r a j.castSucc)
      else meter k x r a j.castSucc := by
  unfold meter; rw [states_step]; by_cases h : k r.1 j = a <;> simp [report, h]

lemma row_step (r : Row c) (j : Fin n) :
    (∑ a, (meter k x r a j.succ).val) + (now k x j r).val =
      (∑ a, (meter k x r a j.castSucc).val) +
      (step (decide (x j = r.2), now k x j r)).val := by
  conv_lhs => rw [← sum_erase_add _ _ (mem_univ (k r.1 j))]
  conv_rhs => rw [← sum_erase_add _ _ (mem_univ (k r.1 j))]
  rw [meter_step, ite_eq_left rfl]
  rw [add_right_comm]
  unfold now
  congr 2
  exact sum_congr rfl (fun a ha => by rw [meter_step, ite_eq_right (mem_erase.mp ha).1.symm])

def total (i : Fin (n + 1)) :=
  ∑ r, ∑ a, (meter k x r a i).val

lemma total_le (hp : x = post k x) (i : Fin (n + 1)) :
    total k x i ≤ Fintype.card (Row c) * (Fintype.card (Column c) + i.val) := by
  induction i using Fin.induction with
  | zero => simp [total, meter, states_zero, one]
  | succ j ih =>
    have h : total k x j.succ + (∑ r, (now k x j r).val) =
        total k x j.castSucc + score (now k x j) (x j) := by
      rw [total, total, score, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun r _ => row_step ..)
    rw [show x j = vote (now k x j) from congrFun hp j] at h
    have cst := cheap (now k x j)
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at cst
    rw [Fin.val_succ, ← add_assoc, mul_add _ _ 1, mul_one]
    rw [Fin.val_castSucc] at ih; omega

lemma meter_lt (hn : n ≤ c.taskCost) (hp : x = post k x)
    (r : Row c) (a : Column c) (i : Fin (n + 1)) :
    (meter k x r a i).val < ceiling c := by
  have h : (meter k x r a i).val ≤ total k x i :=
    le_trans (single_le_sum (f := fun a => (meter k x r a i).val)
      (by intros; omega) (mem_univ a)) <|
      single_le_sum (f := fun r => ∑ a, (meter k x r a i).val)
        (by intros; omega) (mem_univ r)
  refine (h.trans (total_le k x hp i)).trans_lt ?_
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hcardR : Fintype.card (Row c) = 2 * c.maxInputs := by
    simp [Row, Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hcardC : Fintype.card (Column c) ≤ c.taskCost + 1 := by
    simp only [Column, Tick, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h1 := tick_slot_card_le c
    simp only [Tick, Nat.card_prod, Nat.card_fin] at h1
    have hT1 : 1 ≤ c.T := ScaleAux.T_pos c
    have : c.T * c.pageCount ≤ c.T * (c.pageCount * c.T) :=
      Nat.mul_le_mul_left c.T (Nat.le_mul_of_pos_right _ hT1)
    omega
  have hi : i.val ≤ c.taskCost := (Nat.le_of_lt_succ i.isLt).trans hn
  have hsum : Fintype.card (Column c) + i.val ≤ 2 ^ (2 * c.h) := by
    have h1 : 1 ≤ c.taskCost := by rw [taskCost_pow2 c]; exact pow_pos (by decide : 0 < 2) _
    calc Fintype.card (Column c) + i.val ≤ 4 * c.taskCost := by omega
      _ = 2 ^ (2 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ)) := by
          rw [taskCost_pow2 c, pow_add]; ring
      _ ≤ 2 ^ (2 * c.h) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  rw [hcardR, ceiling]
  calc 2 * c.maxInputs * (Fintype.card (Column c) + i.val)
      ≤ 2 ^ (1 + 128 * c.dp) * 2 ^ (2 * c.h) := by
        rw [ScaleAux.maxInputs_pow2 c, pow_add, pow_one]; exact Nat.mul_le_mul_left _ hsum
    _ = 2 ^ (1 + 128 * c.dp + 2 * c.h) := (pow_add 2 _ _).symm
    _ < 2 ^ (10 * c.h) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)

lemma meter_pos (r : Row c) (a : Column c) (i : Fin (n + 1)) :
    0 < (meter k x r a i).val := by
  induction i using Fin.induction with
  | zero => exact Nat.zero_lt_one
  | succ j ih =>
    rw [meter_step]
    split
    · exact lt_min (ceiling_pos c) (by unfold accrue; split <;> exact Nat.zero_lt_succ _)
    · exact ih

open Real

lemma log_gain {h u v : ℝ} (b : Bool) (big : 2 ≤ h) (pos : 0 < u)
    (inc : u * ((if b then h + 1 else h - 1) / h) ≤ v) :
    (if b then 2 * h else 0) + h ^ 2 * log u ≤ (h + 2) + h ^ 2 * log v := by
  have hh : 0 < h := by linarith
  let z := (if b then h + 1 else h - 1) / h
  have pz : 0 < z := div_pos (by split <;> linarith) hh
  have l := log_le_log (mul_pos pos pz) inc
  rw [log_mul pos.ne' pz.ne'] at l
  have t := log_le_sub_one_of_pos (inv_pos.mpr pz)
  rw [log_inv] at t
  have bound : (if b then 2 * h else 0) - (h + 2) ≤ h ^ 2 * (1 - z⁻¹) := by
    have d : 0 < (if b then h + 1 else h - 1) := by split <;> linarith
    unfold z
    rw [inv_div]
    field_simp
    split <;> linarith
  have hz : log u + (1 - z⁻¹) ≤ log v := by linarith
  linarith [mul_le_mul_of_nonneg_left hz (sq_nonneg h)]

lemma accrued {c : Scale} (b : Bool) (w : Weight c) :
    (w.val : ℝ) * ((if b then (c.h : ℝ) + 1 else (c.h : ℝ) - 1) / (c.h : ℝ)) ≤ accrue b w := by
  have hh : 0 < c.h := ScaleAux.h_pos c
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  unfold accrue
  split
  · have hi : (w.val : ℝ) < (↑(w.val / c.h : ℕ) + 1) * (c.h : ℝ) := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self (w.val / c.h))
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linarith
  · have lo : (↑(w.val / c.h : ℕ) : ℝ) * c.h ≤ ↑w.val := by
      exact_mod_cast Nat.div_mul_le_self w.val c.h
    rw [Nat.cast_add, Nat.cast_sub (Nat.div_le_self ..), Nat.cast_one]
    linarith

def visits (s : c.Size) (a : Column c) :=
  ∑ j, if k s j = a then 1 else (0 : ℕ)

def wins (s : c.Size) (b : Bool) (a : Column c) :=
  ∑ j, if k s j = a ∧ x j = b then 1 else (0 : ℕ)

lemma discrepancy (hn : n ≤ c.taskCost) (hp : x = post k x)
    (s : c.Size) (b : Bool) (a : Column c) :
    2 * c.h * wins k x s b a ≤ (c.h + 2) * visits k s a + 10 * c.h ^ 3 := by
  let w := meter k x (s, b) a
  let credit i := (c.h : ℝ) ^ 2 * Real.log (w i).val
  have h2h : 2 ≤ c.h := by
    have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
    have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
    have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
    omega
  have inc (j : Fin n) :
      (2 * (c.h : ℝ)) * (if k s j = a ∧ x j = b then 1 else 0) + credit j.castSucc ≤
      ((c.h : ℝ) + 2) * (if k s j = a then 1 else 0) + credit j.succ := by
    by_cases e : k s j = a
    · have hg : (w j.succ).val = accrue (decide (x j = b)) (w j.castSucc) := by
        have eq : (w j.succ).val = min (ceiling c) (accrue (decide (x j = b)) (w j.castSucc)) := by
          unfold w; rw [meter_step, ite_eq_left e]; rfl
        have : (w j.succ).val < ceiling c := meter_lt k x hn hp ..
        omega
      unfold credit; rw [hg]
      have := log_gain (decide (x j = b)) (by exact_mod_cast h2h)
        (by exact_mod_cast (meter_pos ..)) (accrued _ (w j.castSucc))
      simpa [e] using this
    · unfold credit w; rw [meter_step, ite_eq_right e]
      simp [e]
  have total := sum_le_sum (s := univ) (fun j _ => inc j)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum _ _ ((c.h : ℝ) + 2)] at total
  have cancel := (Fin.sum_univ_castSucc credit).symm.trans (Fin.sum_univ_succ credit)
  have c0 : credit 0 = 0 := by simp [credit, w, meter, states_zero, one]
  rw [c0] at cancel
  have cap : credit (Fin.last n) ≤ 10 * (c.h : ℝ) ^ 3 := by
    have bound : Real.log (w (Fin.last n)).val ≤ Real.log (2 ^ (10 * c.h)) :=
      log_le_log (by exact_mod_cast meter_pos k x (s, b) a (Fin.last n))
        (by exact_mod_cast (meter_lt k x hn hp (s, b) a (Fin.last n)).le)
    rw [log_pow] at bound
    replace bound := bound.trans (mul_le_of_le_one_right (by positivity)
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]))
    push_cast at bound
    exact (mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans_eq (by ring)
  apply (Nat.cast_le (α := ℝ)).mp
  unfold visits wins; push_cast
  linarith only [total, cancel, cap]

end BallotProof
end Ballot

/-! ### Divide (`Deploy/Divide.lean`) -/

open Ballot

abbrev Tree (c : Scale) (n : ℕ) := Fin c.dT → Bits n

def start {c : Scale} {n : ℕ} : Casting c n := fun _ => ⟨0, ScaleAux.T_pos c⟩

def halve {c : Scale} {n : ℕ} (g : Casting c n) (x : Bits n) : Casting c n :=
  fun j => slotOf c (2 * (g j).val + if x j then 1 else 0)

def levels {c : Scale} {n : ℕ} (x : Tree c n) :=
  run c.dT (start (c := c)) (fun i g => halve g (x i))

def keys {c : Scale} {n : ℕ} (r : c.Roster n) (g : Casting c n) : Keys c n :=
  fun s j => if s ≤ (r.jobs j).size then some (g j, ((r.jobs j).src s).1) else none

def assign {c : Scale} {n : ℕ} (r : c.Roster n) (x : Tree c n) : Prop × Casting c n :=
  let all := levels x
  (∀ i, x i = post (keys r (all i.castSucc)) (x i), all (Fin.last _))

lemma halve_gates {c : Scale} {n : ℕ} :
    Gates (fun p : Casting c n × Bits n => halve p.1 p.2) (n * (2 ^ 10 * (1 + c.dT))) := by
  let S := Casting c n × Bits n
  let D0 := Deck.own S
  have hg : Cost D0 (fun p : S => p.1) 0 := CostAux.fst (CostAux.own S)
  have hx : Cost D0 (fun p : S => p.2) 0 := CostAux.snd (CostAux.own S)
  have hpi : Cost D0 (fun p : S => halve p.1 p.2) (∑ _j : Fin n, 2 ^ 10 * (1 + c.dT)) := by
    refine CostAux.pi fun j => ?_
    have hgj : Cost D0 (fun p : S => (p.1 j).val) 0 := CostAux.fin_val (CostAux.eval hg j)
    have h2g : Cost D0 (fun p : S => 2 * (p.1 j).val) 0 := by
      have h1 := CostAux.map hgj (GatesAux.twoMul 1)
      exact CostAux.congr (CostAux.le h1 (by omega)) (fun p => by simp)
    have hxj : Cost D0 (fun p : S => p.2 j = true) 0 :=
      CostAux.map (CostAux.eval hx j) GatesAux.true_eq
    have hbit : Cost D0 (fun p : S => if p.2 j = true then (1 : ℕ) else 0) 0 := by
      have h1 := CostAux.map (CostAux.eval hx j) GatesAux.boolNat
      exact CostAux.congr (CostAux.le h1 (by omega)) (fun p => by cases p.2 j <;> rfl)
    have hsum := CostAux.addNat h2g hbit
    have hlt := CostAux.ltNat hsum (CostAux.const D0 c.T)
    have hsp1 : span (fun p : S => 2 * (p.1 j).val) ≤ c.dT + 1 :=
      span_le_of_lt (fun p => by
        have hltT : (p.1 j).val < 2 ^ c.dT := by simpa [c.T_eq] using (p.1 j).isLt
        rw [pow_succ, mul_two]; omega)
    have hsp2 : span (fun p : S => if p.2 j = true then (1 : ℕ) else 0) ≤ 1 :=
      span_le_of_lt (fun p => by split <;> decide)
    have hsp_s : span (fun p : S => 2 * (p.1 j).val + if p.2 j = true then 1 else 0) ≤ c.dT + 2 :=
      span_le_of_lt (fun p => by
        have hltT : (p.1 j).val < 2 ^ c.dT := by simpa [c.T_eq] using (p.1 j).isLt
        have hp : 1 ≤ 2 ^ c.dT := pow_pos (by decide : 0 < 2) _
        rw [show c.dT + 2 = c.dT + 1 + 1 by omega, pow_succ, pow_succ]; split <;> omega)
    have hspT : span (fun _ : S => c.T) ≤ c.dT + 1 :=
      span_le_of_lt (fun _ => by rw [c.T_eq, pow_succ, mul_two]; have := pow_pos (by decide : 0 < 2) c.dT; omega)
    have hsl := CostAux.ditePin
      (fun (p : S) (h : 2 * (p.1 j).val + (if p.2 j = true then 1 else 0) < c.T) =>
        (⟨2 * (p.1 j).val + (if p.2 j = true then 1 else 0), h⟩ : Fin c.T))
      (fun (_ : S) _ => (⟨0, ScaleAux.T_pos c⟩ : Fin c.T))
      hlt
      (CostAux.fin (fun w => w.2) (CostAux.pull hsum Subtype.val))
      (CostAux.const _ (⟨0, ScaleAux.T_pos c⟩ : Fin c.T))
    have hwT : width (Fin c.T) = c.dT := by rw [width_fin, c.T_eq, Nat.clog_pow 2 _ (by decide)]
    exact CostAux.congr (CostAux.le hsl (by rw [hwT]; omega)) (fun p => by
      cases h : p.2 j <;> simp [halve, slotOf, h])
  refine CostAux.le hpi ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, le_rfl]

lemma keys_gates {c : Scale} {n : ℕ} (hn : n ≤ c.taskCost) :
    Gates (fun q : c.Roster n × Casting c n => keys q.1 q.2) (c.E / c.J ^ 8) := by
  let S := c.Roster n × Casting c n
  let D0 := Deck.own S
  have hr : Cost D0 (fun q : S => q.1) 0 := CostAux.fst (CostAux.own S)
  have hre : Cost D0 (fun q : S => Scale.rosterEquiv c n q.1) 0 := hr
  have hjobs : Cost D0 (fun q : S => q.1.jobs) 0 := CostAux.fst hre
  have hg : Cost D0 (fun q : S => q.2) 0 := CostAux.snd (CostAux.own S)
  have hpi : Cost D0 (fun q : S => keys q.1 q.2)
      (∑ _s : c.Size, ∑ _j : Fin n, (128 * (1 + Nat.clog 2 c.maxInputs) + 4 * width (Column c))) := by
    refine CostAux.pi fun s => CostAux.pi fun j => ?_
    have hact := CostAux.map hr (active_occ_gates (j, s))
    have hje : Cost D0 (fun q : S => Scale.jobEquiv c (q.1.jobs j)) 0 := CostAux.eval hjobs j
    have hpg := CostAux.fst (CostAux.eval (CostAux.snd (CostAux.snd hje)) s)
    have hsome := CostAux.map (CostAux.pair (CostAux.eval hg j) hpg) GatesAux.someOpt
    have hite := CostAux.itePin hact hsome (CostAux.const D0 (none : Column c))
    have hite' : Cost D0 (fun q : S => if active q.1 (j, s) then some (q.2 j, ((q.1.jobs j).src s).1) else none)
        (128 * (1 + Nat.clog 2 c.maxInputs) + 4 * width (Column c)) :=
      CostAux.le hite (by dsimp only [Column]; omega)
    exact CostAux.congr hite' (fun q => by
      simp only [keys, active]; by_cases h : s ≤ (q.1.jobs j).size <;> simp [h])
  refine CostAux.le hpi ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hwCol : width (Column c) ≤ 3 * c.h := by
    simp only [Column, Tick, width_option, width_prod, width_fin]
    have hp := clog_pageCount_le c
    have hT : Nat.clog 2 c.T = c.dT := by rw [c.T_eq, Nat.clog_pow 2 _ (by decide)]
    rw [hT]; omega
  have hmi_log : Nat.clog 2 c.maxInputs ≤ c.h := by
    rw [ScaleAux.maxInputs_pow2 c, Nat.clog_pow 2 _ (by decide), ScaleAux.h_pow2 c]
    have := Nat.lt_two_pow_self (n := 10000 * c.dp); omega
  have hA : c.maxInputs * n ≤ c.taskCost * c.maxInputs := by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ hn
  exact task_small_term c hA (by omega)

lemma assign_gates {c : Scale} {n : ℕ} (hn : n ≤ c.taskCost) :
    Gates (fun q : c.Roster n × Tree c n => assign q.1 q.2) (c.E / c.J ^ 7) := by
  let S := c.Roster n × Tree c n
  let D0 := Deck.own S
  have hr : Cost D0 (fun q : S => q.1) 0 := CostAux.fst (CostAux.own S)
  have hx : Cost D0 (fun q : S => q.2) 0 := CostAux.snd (CostAux.own S)
  let allF : S → Fin (c.dT + 1) → Casting c n := fun q => levels q.2
  have hall : Cost D0 allF (∑ _i : Fin c.dT, n * (2 ^ 10 * (1 + c.dT))) := by
    have hrun := CostAux.run_wire (D := D0) (ks := fun _ => n * (2 ^ 10 * (1 + c.dT)))
      (fun _ : S => start (c := c))
      (fun (q : S) i g => halve g (q.2 i))
      (CostAux.const D0 _) (fun i => by
        let prevF : S → Casting c n := fun q => run c.dT (start (c := c)) (fun j g => halve g (q.2 j)) i.castSucc
        have hprev := CostAux.last D0 prevF
        have hxi := CostAux.eval (CostAux.weaken hx prevF) i
        have h1 := CostAux.map (CostAux.pair hprev hxi) (halve_gates (c := c) (n := n))
        exact CostAux.le h1 (by omega))
    exact CostAux.le hrun (by simp)
  let D1 := deckAdd D0 allF
  have hr1 : Cost D1 (fun q : S => q.1) 0 := CostAux.weaken hr allF
  have hx1 : Cost D1 (fun q : S => q.2) 0 := CostAux.weaken hx allF
  have ha1 : Cost D1 allF 0 := CostAux.last D0 allF
  have hcheck_pi : Cost D1 (fun (q : S) (i : Fin c.dT) =>
      q.2 i = post (keys q.1 (allF q i.castSucc)) (q.2 i))
      (∑ _i : Fin c.dT, (c.E / c.J ^ 8 + c.E / c.J ^ 8 + 2 * n)) := by
    refine CostAux.pi fun i => ?_
    have hxi : Cost D1 (fun q : S => q.2 i) 0 := CostAux.eval hx1 i
    have hgi : Cost D1 (fun q : S => allF q i.castSucc) 0 := CostAux.eval ha1 i.castSucc
    have hki := CostAux.map (CostAux.pair hr1 hgi) (keys_gates hn)
    have hpi := CostAux.map (CostAux.pair hki hxi) (post_gates hn)
    have heq := CostAux.map (CostAux.pair hxi hpi) (GatesAux.eq_pin (α := Bits n))
    rw [width_fun, width_bool, Nat.card_fin, mul_one] at heq
    exact CostAux.le heq (by omega)
  have hcheck := CostAux.map hcheck_pi (GatesAux.allFin (ι := Fin c.dT))
  have hlast : Cost D1 (fun q : S => allF q (Fin.last c.dT)) 0 := CostAux.eval ha1 (Fin.last c.dT)
  have htot := CostAux.bind hall (CostAux.pair hcheck hlast)
  refine CostAux.le htot ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.card_fin, add_zero]
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
  have hdt_pow : c.dT ≤ 2 ^ (4 * c.dS) := by
    rw [c.dT_eq, c.S_eq, ← pow_mul, mul_comm c.dS 4]
  have h1 : c.dT * (n * (2 ^ 10 * (1 + c.dT))) ≤ c.E / c.J ^ 8 := by
    rw [E_div_J_pow2 c 8 (by decide)]
    have hdT1 : 1 + c.dT ≤ 2 * c.dT := by omega
    calc c.dT * (n * (2 ^ 10 * (1 + c.dT)))
        ≤ c.dT * (c.taskCost * (2 ^ 10 * (2 * c.dT))) := by gcongr
      _ = 2 ^ 11 * (c.dT * c.dT) * c.taskCost := by ring
      _ ≤ 2 ^ 11 * (2 ^ (4 * c.dS) * 2 ^ (4 * c.dS)) *
          2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ) := by rw [← taskCost_pow2 c]; gcongr
      _ = 2 ^ (11 + 4 * c.dS + 4 * c.dS + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ)) := by
          simp only [← pow_add]; ring_nf
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have h2n : 2 * n ≤ c.E / c.J ^ 8 := by
    rw [E_div_J_pow2 c 8 (by decide)]
    calc 2 * n ≤ 2 * c.taskCost := by omega
      _ = 2 ^ (1 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 9 * c.dJ)) := by
          rw [taskCost_pow2 c, pow_add, pow_one]
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have h1le : 1 ≤ c.E / c.J ^ 8 := by rw [E_div_J_pow2 c 8 (by decide)]; exact pow_pos (by decide : 0 < 2) _
  have h4dt : 5 * c.dT ≤ 2 ^ (4 * c.dS + 3) := by
    calc 5 * c.dT ≤ 2 ^ 3 * 2 ^ (4 * c.dS) := Nat.mul_le_mul (by decide) hdt_pow
      _ = 2 ^ (4 * c.dS + 3) := by rw [← pow_add, add_comm]
  have hfinal : 5 * c.dT * (c.E / c.J ^ 8) ≤ c.E / c.J ^ 7 := by
    rw [E_div_J_pow2 c 8 (by decide), E_div_J_pow2 c 7 (by decide)]
    calc 5 * c.dT * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ)
        ≤ 2 ^ (4 * c.dS + 3) * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ) :=
          Nat.mul_le_mul_right _ h4dt
      _ = 2 ^ (4 * c.dS + 3 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - 8 * c.dJ)) := (pow_add 2 _ _).symm
      _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hmid : c.dT * (c.E / c.J ^ 8 + c.E / c.J ^ 8 + 2 * n) ≤ c.dT * (3 * (c.E / c.J ^ 8)) :=
    Nat.mul_le_mul_left c.dT (by omega)
  have hdt_le : c.dT ≤ c.dT * (c.E / c.J ^ 8) := Nat.le_mul_of_pos_right _ h1le
  have h1_le : c.E / c.J ^ 8 ≤ c.dT * (c.E / c.J ^ 8) := Nat.le_mul_of_pos_left _ (by omega)
  have hring : c.dT * (c.E / c.J ^ 8) + c.dT * (3 * (c.E / c.J ^ 8)) + c.dT * (c.E / c.J ^ 8) =
      5 * c.dT * (c.E / c.J ^ 8) := by ring
  omega

section DivideProof
variable {c : Scale} {n : ℕ} (r : c.Roster n)

lemma assign_unique : ∃! x, (assign r x).1 := by
  choose cut good uniq using (fun g => posted (keys r g))
  let path := run c.dT start (fun _ g => halve g (cut g))
  have recu (i : Fin c.dT) : path i.succ = halve (path i.castSucc) (cut (path i.castSucc)) :=
    run_succ ..
  let x := fun i : Fin c.dT => cut (path i.castSucc)
  have e : levels x = path := by
    funext i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [recu, levels, run_succ]
      exact congrArg (fun g => halve g (x i)) ih
  refine ⟨x, fun i => ?_, fun y hy => ?_⟩
  · rw [e]; exact good _
  · have yi (i) : y i = cut (levels y i.castSucc) := uniq _ _ (hy i)
    have e' : levels y = path := by
      funext i
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        rw [recu, levels, run_succ]
        change halve (levels y _) _ = _
        rw [yi, ih]
    simpa only [e'] using funext yi

lemma sum_visits (g : Casting c n) (t : Tick c) (p : c.Page) :
    (∑ s, visits (keys r g) s (some (t, p))) = load r g t p := by
  unfold visits load
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [keys, Scale.Job.uses]
  by_cases h : g j = t <;> simp [h]

lemma fork (hn : n ≤ c.taskCost) (g : Casting c n) (x : Bits n)
    (posted : x = post (keys r g) x)
    (fit : ∀ j, 2 * (g j).val + 1 < c.T)
    (t : Tick c) (p : c.Page) :
    ∃ s : Tick c, 2 * c.h * load r (halve g x) t p ≤
      (c.h + 2) * load r g s p + c.maxInputs * (10 * c.h ^ 3) := by
  let s : Tick c := ⟨t.val / 2, by omega⟩
  let b := decide (t.val % 2 = 1)
  have iff (j) : halve g x j = t ↔ g j = s ∧ x j = b := by
    have := fit j
    rw [Fin.ext_iff, Fin.ext_iff (a := g j)]
    cases hj : x j
    · have f : 2 * (g j).val < c.T := by omega
      simp [halve, hj, slotOf, f, s, b]; omega
    · simp [halve, hj, slotOf, this, s, b]; omega
  use s
  rw [← sum_visits, ← sum_visits]
  have eq (i) : visits (keys r (halve g x)) i (some (t, p)) =
      wins (keys r g) x i b (some (s, p)) := by
    unfold visits wins
    apply sum_congr rfl
    intro j _
    simp only [keys]
    by_cases a : i ≤ (r.jobs j).size <;>
      simp only [a, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq, iff] <;>
      split_ifs <;> tauto
  have total := sum_le_sum (s := univ) fun i _ =>
    discrepancy _ _ hn posted i b (some (s, p))
  rw [mul_left_comm c.maxInputs 10]
  simpa only [← eq, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] using total

def rent (c : Scale) := c.T ^ 2 / c.s

lemma rent_pow2 (c : Scale) : rent c = 2 ^ (2 * c.dT - c.S) := by
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c
  unfold rent
  rw [c.T_eq, ← pow_mul, mul_comm c.dT 2, c.s_eq, Nat.pow_div (by omega) (by decide)]

lemma maximum (c : Scale) : c.quota + c.dT * rent c ≤ c.T ^ 2 := by
  unfold Scale.quota
  have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
  have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c
  have h1 : c.dT * rent c ≤ c.T ^ 2 / c.r ^ shield 1100 := by
    rw [rent_pow2 c, shield_eq, c.T_eq, c.r_eq, ← pow_mul, mul_comm c.dT 2,
      ← pow_mul, mul_comm c.R 1100, Nat.pow_div (by omega) (by decide)]
    have hdT_le : c.dT ≤ 2 ^ (4 * c.dS) := by rw [c.dT_eq, c.S_eq, ← pow_mul, mul_comm c.dS 4]
    calc c.dT * 2 ^ (2 * c.dT - c.S) ≤ 2 ^ (4 * c.dS) * 2 ^ (2 * c.dT - c.S) :=
          Nat.mul_le_mul_right _ hdT_le
      _ = 2 ^ (4 * c.dS + (2 * c.dT - c.S)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 * c.dT - 1100 * c.R) := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have h2 := Nat.div_le_self (c.T ^ 2) (c.r ^ shield 1100)
  omega

lemma scale_load {c : Scale} {i u v : ℕ} (hi : i < c.dT)
    (small : 2 ^ i * u ≤ c.quota + i * rent c)
    (split : 2 * c.h * v ≤ (c.h + 2) * u + c.maxInputs * (10 * c.h ^ 3)) :
    2 ^ (i + 1) * v ≤ c.quota + (i + 1) * rent c := by
  have cap : c.quota + i * rent c ≤ c.T ^ 2 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi.le) _).trans (maximum c)
  have bound : 2 * c.T ^ 2 + 2 ^ i * (c.maxInputs * (10 * c.h ^ 3)) ≤ c.h * (rent c) := by
    have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
    have hdS := ScaleAux.dS_ge c; have hS := ScaleAux.S_ge c; have hdp := ScaleAux.dp_ge c
    have hdJ := ScaleAux.dJ_ge c; have hdT := ScaleAux.dT_ge c; have hh := ScaleAux.h_ge c
    rw [rent_pow2 c]; nth_rw 2 [ScaleAux.h_pow2 c]; rw [← pow_add]
    have h1 : 2 * c.T ^ 2 ≤ 2 ^ (10000 * c.dp + (2 * c.dT - c.S) - 1) := by
      rw [c.T_eq, ← pow_mul, mul_comm c.dT 2]
      calc 2 * 2 ^ (2 * c.dT) = 2 ^ (1 + 2 * c.dT) := by rw [pow_add, pow_one]
        _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
    have h2 : 2 ^ i * (c.maxInputs * (10 * c.h ^ 3)) ≤ 2 ^ (10000 * c.dp + (2 * c.dT - c.S) - 1) := by
      have h10 : 10 ≤ 2 ^ 4 := by decide
      have hi2 : 2 ^ i ≤ 2 ^ c.dT := ScaleAux.two_pow_le_two_pow_iff hi.le
      calc 2 ^ i * (c.maxInputs * (10 * c.h ^ 3))
          ≤ 2 ^ c.dT * (2 ^ (128 * c.dp) * (2 ^ 4 * (2 ^ (10000 * c.dp)) ^ 3)) := by
            rw [ScaleAux.maxInputs_pow2 c, ScaleAux.h_pow2 c]; gcongr
        _ = 2 ^ (c.dT + 128 * c.dp + 4 + 3 * (10000 * c.dp)) := by
            rw [← pow_mul, mul_comm (10000 * c.dp) 3]; simp only [← pow_add]; ring_nf
        _ ≤ _ := ScaleAux.two_pow_le_two_pow_iff (by omega)
    have hsum : 2 ^ (10000 * c.dp + (2 * c.dT - c.S) - 1) +
        2 ^ (10000 * c.dp + (2 * c.dT - c.S) - 1) = 2 ^ (10000 * c.dp + (2 * c.dT - c.S)) := by
      rw [← two_mul, ← pow_succ', show 10000 * c.dp + (2 * c.dT - c.S) - 1 + 1 =
        10000 * c.dp + (2 * c.dT - c.S) by omega]
    omega
  rw [pow_succ]
  apply le_of_mul_le_mul_left _ (ScaleAux.h_pos c)
  linarith only [Nat.mul_le_mul_left (2 ^ i) split,
    Nat.mul_le_mul_left c.h small, small, cap, bound]

lemma balanced (hn : n ≤ c.taskCost) (x : Tree c n) (h : (assign r x).1)
    (hload : ∀ p, (∑ j, (r.jobs j).uses p) ≤ c.quota) :
    Balanced r (assign r x).2 := by
  intro t p
  have bound (i : Fin (c.dT + 1)) :
      (∀ j, (levels x i j).val < 2 ^ i.val) ∧
      (∀ t, 2 ^ i.val * load r (levels x i) t p ≤ c.quota + i.val * rent c) := by
    induction i using Fin.induction with
    | zero =>
      refine ⟨fun _ => Nat.zero_lt_one, fun t => ?_⟩
      rw [Fin.val_zero, pow_zero, one_mul, zero_mul, add_zero]
      refine le_trans ?_ (hload p)
      exact sum_le_sum fun j _ => by split; exact le_rfl; exact Nat.zero_le _
    | succ i ih =>
      let g := levels x i.castSucc
      have fit (j) : 2 * (g j).val + 1 < 2 ^ (i.val + 1) := by
        have : (g j).val < 2 ^ i.val := ih.1 j
        rw [pow_succ]; omega
      have cap : 2 ^ (i.val + 1) ≤ c.T := by
        rw [c.T_eq]; exact ScaleAux.two_pow_le_two_pow_iff i.isLt
      rw [Fin.val_succ, show levels x i.succ = halve g (x i) from run_succ ..]
      constructor
      · intro j
        have b : 2 * (g j).val + (if x i j then 1 else 0) < 2 ^ (i.val + 1) := by
          have := fit j; split <;> omega
        simp only [halve, slotOf, dite_eq_left (b.trans_le cap)]
        exact b
      · intro t
        obtain ⟨s, sp⟩ := fork r hn g (x i) (h i) (fun j => (fit j).trans_le cap) t p
        exact scale_load i.isLt (ih.2 s) sp
  have q := (bound (Fin.last _)).2 t
  rw [Fin.val_last, ← c.T_eq] at q
  exact le_of_mul_le_mul_left ((q.trans (maximum c)).trans_eq (pow_two _)) (ScaleAux.T_pos c)

end DivideProof
end ScaleDeploy.Theater
end Conjectures.Bsd.FlatsIndstepDeployApiV1
