import Conjectures.CenterManuscripts.RankReflectionData
import Conjectures.CenterManuscripts.RankMomentCutoff
import Conjectures.CenterManuscripts.RankMellinJets

/- SPDX-License-Identifier: Apache-2.0

The reciprocal square root, logarithm and kernel integral are adapted from
Goldbach's RankFiniteQuadrature. We use the enclosure operations already
available through RankReflectionData and evaluate signed coefficient
functions directly at each required index. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RationalMellin
open Computable FieldSysCommon
variable {X : Type} [Primcodable X]
namespace Eff
/-- Rational test for a lower or upper bound on the reciprocal square root. -/
lemma invRoot {N : X → ℕ} (cN : Computable N) (hN : ∀ x, 0 < N x) :
    Eff (fun x => (Real.sqrt (N x:ℝ))⁻¹) := by
  let a := fun w : X × ℚ × ℚ => max 0 w.2.1
  let b := fun w : X × ℚ × ℚ => max 0 w.2.2
  let l := fun w : X × ℚ × ℚ => if (N w.1:ℚ) * (a w)^2 ≤ 1 then a w else 0
  let u := fun w : X × ℚ × ℚ => if 1 ≤ (N w.1:ℚ) * (b w)^2 then b w else 1
  have ca : Computable a := qmax.comp (Computable.const _) (fst.comp snd)
  have cb : Computable b := qmax.comp (Computable.const _) (snd.comp snd)
  have cs {f : X × ℚ × ℚ → ℚ} (c : Computable f) :
      Computable (fun w => (N w.1:ℚ) * (f w)^2) :=
    qmul.comp (natC.comp (cN.comp fst)) (qpow.comp c (Computable.const 2))
  have cl : Computable l :=
    (Computable.cond (qle.comp (cs ca) (Computable.const 1)) ca (Computable.const 0)).of_eq
      (by intro w; simp [l, Bool.cond_decide])
  have cu : Computable u :=
    (Computable.cond (qle.comp (Computable.const 1) (cs cb)) cb (Computable.const 1)).of_eq
      (by intro w; simp [u, Bool.cond_decide])
  have eq (x : X) : (N x:ℝ)*((Real.sqrt (N x:ℝ))⁻¹)^2 = 1 := by
    rw [inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀]
    exact_mod_cast (hN x).ne'
  apply ofGap cl cu
  · intro x k
    have hn : (1:ℝ) ≤ N x := by exact_mod_cast hN x
    have hp : 0 < (N x:ℝ) := by linarith
    have hr : 0 < (Real.sqrt (N x:ℝ))⁻¹ := by positivity
    have ha : 0 ≤ (a (x,k):ℝ) := by exact_mod_cast le_max_left (0:ℚ) k.1
    have hb : 0 ≤ (b (x,k):ℝ) := by exact_mod_cast le_max_left (0:ℚ) k.2
    rw [and_assoc.symm]
    constructor
    · unfold l
      split
      · rename_i h
        have hh : (N x:ℝ)*(a (x,k):ℝ)^2 ≤ 1 := by exact_mod_cast h
        have ht := le_of_mul_le_mul_left (hh.trans_eq (eq x).symm) hp
        exact ⟨ha,by nlinarith⟩
      · simp [hr.le]
    · unfold u
      split
      · rename_i h
        have hh : 1 ≤ (N x:ℝ)*(b (x,k):ℝ)^2 := by exact_mod_cast h
        have ht := le_of_mul_le_mul_left ((eq x).trans_le hh) hp
        nlinarith
      · simp only [Rat.cast_one]
        have ht := le_of_mul_le_mul_left ((eq x).trans_le (hn.trans_eq (mul_one (N x:ℝ)).symm)) hp
        nlinarith
  · intro x e he
    have hn : 0 < (N x:ℝ) := by exact_mod_cast hN x
    let z := (Real.sqrt (N x:ℝ))⁻¹
    have hz : 0 < z := by unfold z; positivity
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show max 0 (z-e/2) < z by rw [max_lt_iff]; constructor <;> linarith)
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show z < z+e/2 by linarith)
    have q0 := (le_max_left _ _).trans hq.le
    have q1 := (le_max_right _ _).trans hq.le
    have r0 : 0 ≤ (r:ℝ) := hz.le.trans hr.le
    have hq2 : (N x:ℚ)*q^2 ≤ 1 := by
      exact_mod_cast (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0 hq'.le 2) hn.le).trans_eq (eq x)
    have hr2 : 1 ≤ (N x:ℚ)*r^2 := by
      exact_mod_cast (eq x).symm.trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hr.le 2) hn.le)
    refine ⟨(q,r),?_⟩
    simp only [u,l,a,b,max_eq_right (show 0 ≤ q by exact_mod_cast q0),
      max_eq_right (show 0 ≤ r by exact_mod_cast r0),if_pos hq2,if_pos hr2]
    linarith

set_option maxHeartbeats 450000 in
lemma log1p {q : X → ℚ} (cq : Computable q) (hq : ∀ x, 0 ≤ q x) :
    Eff (fun x => Real.log (1 + (q x:ℝ))) := by
  let r := fun z : X × ℚ => max 0 z.2
  have cr : Computable r := qmax.comp (Computable.const _) snd
  have cg : Eff fun z : X × ℚ => (1 + max 0 (z.2:ℝ))⁻¹ := by
    have c : Computable (fun z => (1 + r z)⁻¹) := qinv.comp (qadd.comp (Computable.const 1) cr)
    simpa [r] using rat c (fun z => by unfold r; positivity)
  have h := integrate cq hq (F := fun _ _ => 1) (G := fun _ t => (1+t)⁻¹) one cg
    (fun _ _ _ _ _ _ => le_rfl) (by
      intro x a ha b hb hab
      change 0 ≤ a at ha
      exact inv_anti₀ (by positivity) (add_le_add le_rfl hab)) (fun _ _ _ => by norm_num)
    (by intro x t ht; positivity)
    (by
      intro x
      simp only [one_mul]
      apply ContinuousOn.inv₀ ((continuous_const.add continuous_id).continuousOn)
      intro t ht
      change 0 ≤ t at ht
      change (1:ℝ) + t ≠ 0
      positivity)
  convert h using 1
  ext x
  have hx : 0 ≤ (q x:ℝ) := by exact_mod_cast hq x
  have hi := intervalIntegral.integral_comp_add_left (a := 0) (b := (q x:ℝ))
    (fun y : ℝ => y⁻¹) 1
  rw [add_zero, integral_inv_of_pos (by norm_num) (by positivity),div_one] at hi
  simpa using hi.symm

def coef (N n : ℕ) := (2 * Real.pi / Real.sqrt (N:ℝ)) * (n:ℝ)
def ker (N j n : ℕ) (t : ℝ) := Real.exp (-coef N n * t) * Real.log t ^ j

lemma coef_nn (N n : ℕ) : 0 ≤ coef N n := by unfold coef; positivity

lemma coefEff {N n : X → ℕ} (cN : Computable N) (hN : ∀ x, 0 < N x)
    (cn : Computable n) : Eff (fun x => coef (N x) (n x)) := by
  have ht : Eff (fun _ : X => (2:ℝ)) := by simpa using nat (Computable.const (α := X) 2)
  simpa only [coef,div_eq_mul_inv] using ((ht.mul pi).mul (invRoot cN hN)).mul (nat cn)

set_option maxHeartbeats 650000 in
lemma moment {N j k n : X → ℕ} (cN : Computable N) (hN : ∀ x, 0 < N x)
    (cj : Computable j) (ck : Computable k) (cn : Computable n) :
    Eff (fun x => ∫ t in (1:ℝ)..(1+(k x:ℝ)), ker (N x) (j x) (n x) t) := by
  let A := fun x => coef (N x) (n x)
  let r := fun z : X × ℚ => max 0 z.2
  have cr : Computable r := qmax.comp (Computable.const _) snd
  have pr : ∀ z, 0 ≤ r z := fun _ => le_max_left _ _
  let F := fun (x : X) (t : ℝ) => Real.log (1+t) ^ j x
  let G := fun (x : X) (t : ℝ) => Real.exp (-(A x*(1+t)))
  have cF : Eff fun w : X × ℚ => F w.1 (max 0 (w.2:ℝ)) := by
    simpa [F,r] using (log1p cr pr).pow (cj.comp fst)
  have cG : Eff fun w : X × ℚ => G w.1 (max 0 (w.2:ℝ)) := by
    have hA : Eff A := coefEff cN hN cn
    simpa only [r,Rat.cast_max,Rat.cast_zero,G] using
      ((hA.comp (y := Prod.fst) fst).mul (one.add (rat cr pr))).expNeg
  have hf (x) : MonotoneOn (F x) (Set.Ici 0) := by
    intro a ha b hb hab
    change 0 ≤ a at ha
    exact pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ 1 + a))
      (Real.log_le_log (by positivity) (add_le_add le_rfl hab)) _
  have hg (x) : AntitoneOn (G x) (Set.Ici 0) := by
    intro a ha b hb hab
    exact Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hab) (coef_nn _ _)))
  have pf (x : X) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ F x t :=
    pow_nonneg (Real.log_nonneg (by linarith)) _
  have pg (x : X) (t : ℝ) (_ht : 0 ≤ t) : 0 ≤ G x t := (Real.exp_pos _).le
  have hc (x) : ContinuousOn (fun t => F x t * G x t) (Set.Ici 0) := by
    have hs : Continuous (fun t : ℝ => 1+t) := continuous_const.add continuous_id
    have hlog := hs.continuousOn.log (s := Set.Ici 0)
      (fun t ht => by change 0 ≤ t at ht; change (1:ℝ) + t ≠ 0; positivity)
    exact (hlog.pow _).mul ((continuous_const.mul hs).neg.rexp.continuousOn)
  have h := integrate (natC.comp ck) (by intro x; positivity) cF cG hf hg pf pg hc
  convert h using 1
  ext x
  rw [Rat.cast_natCast]
  simpa only [add_zero,ker,G,F,A,neg_mul,mul_neg,mul_comm] using
    (intervalIntegral.integral_comp_add_left (a := 0) (b := (k x:ℝ))
      (ker (N x) (j x) (n x)) 1).symm

end Eff
end RationalMellin

namespace OrderCertificate
open RationalMellin Computable EffectiveReflection
variable {X : Type} [Primcodable X]

def J (N j K : ℕ) (b : ℕ → ℤ) : ℝ :=
  ∫ t in (1:ℝ)..(K:ℝ), (∑ n ∈ Finset.range K, (b (n+1):ℝ) * v N (n+1) t) * Real.log t^j

def I (N j : ℕ) (b : ℕ → ℤ) : ℝ :=
  ∫ t in Set.Ioi (1:ℝ), F N b t * Real.log t^j

private lemma table (N j K : ℕ) (b : ℕ → ℤ) (hN : 0 < N) (hl : 2 ≤ K) :
    J N j K b = ∑ i ∈ Finset.range K, (b (i+1):ℝ) *
      ∫ t in (1:ℝ)..(1+(K.pred:ℝ)), Eff.ker (N.pred+1) j (i+1) t := by
  let W := fun (i : ℕ) (t : ℝ) => (b (i+1):ℝ) * Eff.ker N j (i+1) t
  have hb : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hi (i : ℕ) : IntervalIntegrable (W i) volume 1 (K:ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb]
    have hlog : ContinuousOn Real.log (Set.Icc (1:ℝ) K) := by
      apply Real.continuousOn_log.mono
      intro t ht
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    exact continuousOn_const.mul
      (((continuous_const.mul continuous_id).rexp.continuousOn).mul (hlog.pow j))
  have hh : 1 + ((K.pred):ℝ) = (K:ℝ) := by
    exact_mod_cast (show 1 + K.pred = K by rw [Nat.pred_eq_sub_one]; omega)
  rw [hh, show N.pred + 1 = N from Nat.succ_pred_eq_of_pos hN]
  simp only [← intervalIntegral.integral_const_mul]
  change _ = ∑ i ∈ Finset.range K, ∫ t in (1:ℝ)..(K:ℝ), W i t
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hi i)]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [W,Eff.ker,Eff.coef,v]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by simp only [neg_mul,mul_assoc]

lemma quadrature {N j K : X → ℕ} {b : X → ℕ → ℤ}
    (cN : Computable N) (cj : Computable j) (cK : Computable K) (cb : Computable₂ b) :
    ∃ Q : X × ℕ → ℚ, Computable Q ∧ ∀ x, 0 < N x → 2 ≤ K x → ∀ s,
      |(Q (x,s):ℝ) - J (N x) (j x) (K x) (b x)| ≤ (1/2:ℝ)^s := by
  have cn : Computable (fun z : X × ℕ => (N z.1).pred+1) :=
    Primrec.succ.to_comp.comp (Primrec.pred.to_comp.comp (cN.comp fst))
  have ck := Primrec.pred.to_comp.comp (cK.comp (fst (β:=ℕ)))
  have ci : Computable (fun z : X × ℕ => z.2+1) := Primrec.succ.to_comp.comp snd
  have em := Eff.moment cn (fun _ => Nat.succ_pos _) (cj.comp fst) ck ci
  have cc := intC.comp (cb.comp fst ci)
  have hp := Eff.rat (qmax.comp (Computable.const 0) cc) (fun _ => le_max_left _ _)
  have hn := Eff.rat (qmax.comp (Computable.const 0) (qneg.comp cc)) (fun _ => le_max_left _ _)
  obtain ⟨Q,cQ,h⟩ := approximate (Eff.sum cK (hp.mul em)) (Eff.sum cK (hn.mul em))
  refine ⟨Q,cQ,fun x hx hk s => ?_⟩
  rw [table _ _ _ _ hx hk]
  have a := h x s
  rw [← Finset.sum_sub_distrib] at a
  convert a using 3
  apply Finset.sum_congr rfl
  intro i _
  simp only [← sub_mul,Rat.cast_max,Rat.cast_zero,Rat.cast_neg,Rat.cast_intCast]
  rcases le_total 0 (b x (i+1):ℝ) with hi|hi
  · rw [max_eq_right hi,max_eq_left (neg_nonpos.mpr hi),sub_zero]
  · rw [max_eq_left hi,max_eq_right (neg_nonneg.mpr hi),zero_sub,neg_neg]

end OrderCertificate
end


theorem OrderCertificate.jets {L g : ℂ → ℂ} (hl : Differentiable ℂ L) (hg : AnalyticAt ℂ g 1)
    (hne : g 1 ≠ 0) (k : ℕ) :
    analyticOrderAt L 1 ≤ (k : ℕ∞) ↔
      ∃ j : ℕ, j ≤ k ∧ iteratedDeriv j (fun z => g z * L z) 1 ≠ 0 := by
  have hL := hl.analyticAt 1
  have he : analyticOrderAt (g * L) 1 = analyticOrderAt L 1 := by
    rw [analyticOrderAt_mul hg hL, hg.analyticOrderAt_eq_zero.mpr hne, zero_add]
  have hk (a : ℕ∞) : a ≤ k ↔ ¬ ((k+1 : ℕ) : ℕ∞) ≤ a := by
    cases a with
    | top => simp
    | coe n => rw [ENat.natCast_le_natCast, ENat.natCast_le_natCast]; omega
  rw [← he, hk, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hg.mul hL)]
  rw [not_forall]
  simp only [not_imp, Nat.lt_succ_iff]
  rfl

namespace OrderCertificate
open Computable FieldSysCommon EffectiveReflection RationalMellin

private def visible (w : Bool) (k j s : ℕ) (q : ℚ) : Prop :=
  j ≤ k ∧ 1 + (-1 : ℚ)^j * (if w then 1 else -1) ≠ 0 ∧ 2 * (1/2:ℚ)^s < |q|

private theorem visible_iff {x : ℝ} {q : ℕ → ℚ}
    (h : ∀ s, |(q s : ℝ) - x| ≤ 2 * (1/2:ℝ)^s) (w : Bool) (k j : ℕ) :
    (∃ s, visible w k j s (q s)) ↔
      j ≤ k ∧ (1 + (-1 : ℝ)^j * (if w then 1 else -1)) * x ≠ 0 := by
  have sig : 1 + (-1 : ℚ)^j * (if w then 1 else -1) ≠ 0 ↔
      1 + (-1 : ℝ)^j * (if w then 1 else -1) ≠ 0 := by
    cases w <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> norm_cast
  have bound (s : ℕ) : 2 * (1/2:ℚ)^s < |q s| ↔ 2 * (1/2:ℝ)^s < |(q s:ℝ)| := by
    rw [show ∀ a b : ℚ, a < b ↔ (a:ℝ) < (b:ℝ) from fun _ _ => Rat.cast_lt.symm]
    push_cast
    rfl
  rw [mul_ne_zero_iff]
  constructor
  · rintro ⟨s,hj,hw,hs⟩
    refine ⟨hj,sig.mp hw,fun e => ?_⟩
    exact (not_le.mpr ((bound s).mp hs)) (by simpa only [e,sub_zero] using h s)
  · rintro ⟨hj,hw,hx⟩
    obtain ⟨s,hs⟩ := exists_pow_lt_of_lt_one
      (show 0 < |x| / 4 from div_pos (abs_pos.mpr hx) (by norm_num))
      (show (1/2:ℝ) < 1 by norm_num)
    refine ⟨s,hj,sig.mpr hw,(bound s).mpr ?_⟩
    have hi := abs_sub_abs_le_abs_sub x (q s:ℝ)
    rw [abs_sub_comm] at hi
    linarith [h s]

theorem testable {α : Type} [Primcodable α] (G : α → Prop) (I : α → ℕ → ℝ)
    (Q : α × ℕ × ℕ → ℚ) (cQ : Computable Q)
    (hQ : ∀ a, G a → ∀ j s : ℕ, |(Q (a,j,s) : ℝ) - I a j| ≤ 2 * (1/2:ℝ)^s)
    (w : α → Bool) (cw : Computable w) :
    ∃ test : α × ℕ × ℕ → Bool, Computable test ∧ ∀ a, G a → ∀ k : ℕ,
      ((∃ s : ℕ, test (a,k,s) = true) ↔ ∃ j : ℕ, j ≤ k ∧
        ((1 + (-1 : ℝ)^j * (if w a then 1 else -1)) * I a j) ≠ 0) := by
  classical
  let P (z : α × ℕ × ℕ) :=
    let js := Nat.unpair z.2.2
    visible (w z.1) z.2.1 js.1 js.2 (Q (z.1,js))
  have cp : ComputablePred P := by
    have c : Computable (fun z : α × ℕ × ℕ => Nat.unpair z.2.2) :=
      Primrec.unpair.to_comp.comp (snd.comp snd)
    have cs : Computable (fun z : α × ℕ × ℕ => if w z.1 then (1:ℚ) else -1) :=
      ((cw.comp fst).cond (const 1) (const (-1))).of_eq fun _ => Bool.cond_eq_ite ..
    have cf := qadd.comp (const 1) (qmul.comp (qpow.comp (const (-1)) (fst.comp c)) cs)
    have ce := qmul.comp (const 2) (qpow.comp (const (1/2)) (snd.comp c))
    have cq := cQ.comp (fst.pair c)
    have le : ComputablePred (fun z : α × ℕ × ℕ => (Nat.unpair z.2.2).1 ≤ z.2.1) :=
      compPred (p := fun t : ℕ × ℕ => t.1 ≤ t.2) Primrec.nat_le.computablePred
        ((fst.comp c).pair (fst.comp snd))
    exact andPred le (andPred (equalPred cf (const 0)).not
      ((orPred (lessPred ce cq) (lessPred ce (qneg.comp cq))).of_eq fun _ => lt_abs.symm))
  refine ⟨_,cp.decide,fun a ha k => ?_⟩
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨(Nat.unpair s).1,(visible_iff (q := fun n => Q (a,(Nat.unpair s).1,n))
      (hQ a ha _) _ _ _).mp ⟨(Nat.unpair s).2,hs⟩⟩
  · rintro ⟨j,hj⟩
    obtain ⟨s,hs⟩ := (visible_iff (q := fun n => Q (a,j,n)) (hQ a ha j) (w a) k j).mpr hj
    exact ⟨Nat.pair j s,by simpa only [P,Nat.unpair_pair] using hs⟩
end OrderCertificate

open Conjectures.CenterManuscripts RankDirichletAux Computable OrderCertificate in
theorem Conjectures.CenterManuscripts.RankOrderCertificates : (by
  classical
  exact let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∃ test : A × ℕ × ℕ → Bool, Computable test ∧ ∀ a : A, ∀ [h : (W a).IsElliptic], ∀ L : ℂ → ℂ, Differentiable ℂ L → (∀ s : ℂ, 3 / 2 < s.re → L s = (W a).LSeries s) → ∀ k : ℕ, ((∃ s : ℕ, test (a,k,s) = true) ↔ analyticOrderAt L 1 ≤ (k : ℕ∞))) := by
  classical
  obtain ⟨d,cd,hd⟩ := RankReflectionData
  obtain ⟨c,cc,hc⟩ := RankDirichletCoefficients
  obtain ⟨cut,ct,ht⟩ := RankMomentCutoff
  let N := fun z : Tuple5 × ℕ × ℕ => (d z.1).1
  let j := fun z : Tuple5 × ℕ × ℕ => z.2.1
  let K := fun z : Tuple5 × ℕ × ℕ => cut (N z,j z,z.2.2)
  let b := fun z : Tuple5 × ℕ × ℕ => fun n => c (z.1,n)
  have cN : Computable N := fst.comp (cd.comp fst)
  have cj : Computable j := fst.comp snd
  have cK : Computable K := ct.comp (cN.pair (cj.pair (snd.comp snd)))
  have cb : Computable₂ b := cc.comp ((fst.comp fst).pair snd)
  obtain ⟨Q,cQ,hQ⟩ := quadrature cN cj cK cb
  let G := fun a : Tuple5 => (curveOf a).IsElliptic
  let moments := fun (a : Tuple5) (i : ℕ) => I (d a).1 i (fun n => c (a,n))
  let out := fun z : Tuple5 × ℕ × ℕ => Q (z,z.2.2)
  have co : Computable out := cQ.comp (Computable.id.pair (snd.comp snd))
  have ho (a : Tuple5) (ha : G a) (i s : ℕ) :
      |(out (a,i,s):ℝ) - moments a i| ≤ 2 * (1/2:ℝ)^s := by
    have hn := (@hd a ha).1
    obtain ⟨hK,he⟩ := ht (d a).1 i s hn
    have e₁ := hQ (a,i,s) hn hK s
    have e₂ := he (fun n => c (a,n)) (@hc a ha).2
    rw [abs_sub_comm] at e₂
    rw [two_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add e₁ e₂)
  obtain ⟨test,ctest,h⟩ := testable G moments out co ho (fun a => (d a).2) (snd.comp cd)
  refine ⟨test,ctest,fun a ha L hl he k => ?_⟩
  obtain ⟨hn,hfe⟩ := @hd a ha
  obtain ⟨eqc,bnd⟩ := @hc a ha
  have e : (fun n => c (a,n)) = (fun n => (curveOf a).LFunction n) := funext eqc
  change EffectiveReflection.Bound (fun n => c (a,n)) at bnd
  rw [e] at bnd
  obtain ⟨g,hg,hne,hjet⟩ := @RankMellinJets a ha (d a).1 (d a).2 L hn bnd hfe hl he
  rw [h a ha k,jets hl hg hne]
  apply exists_congr
  intro i
  rw [hjet]
  apply and_congr_right
  intro _
  unfold moments
  rw [e]
  exact Complex.ofReal_ne_zero.symm
