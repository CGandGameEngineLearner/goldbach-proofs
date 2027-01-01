import Conjectures.EdgePublic.FerroTrueOrbitDensity.Scale
import Conjectures.EdgePublic.FerroTrueOrbitDensity.WordSeries

noncomputable section
namespace FTOD.Clock
open Matrix Finset NormedSpace Equiv
open scoped Classical
open scoped Matrix.Norms.L2Operator

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]

private def leftMove (u : Perm A) : FSM.Mat (Perm A) :=
  fun x y => if u * y = x then 1 else 0

private theorem leftMove_mul (u v : Perm A) : leftMove u * leftMove v = leftMove (u*v) := by
  ext x y
  simp only [Matrix.mul_apply, leftMove, mul_ite, mul_one, mul_zero, sum_ite_eq,mem_univ,
    ite_true, mul_assoc]

private theorem leftMove_sum (τ : I → Perm A) (n : ℕ) :
    ∑ p : Fin n → I, leftMove (FSM.net τ p) = (∑ i, leftMove (τ i))^n := by
  induction n with
  | zero =>
    ext a b
    simp [FSM.net, leftMove, Matrix.one_apply, eq_comm]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => I)).sum_comp, Fintype.sum_prod_type]
    simp only [FSM.snoc, ← leftMove_mul, ← Finset.mul_sum, ih]
    rw [← Finset.sum_mul, pow_succ']

private theorem leftMove_exp (τ : I → Perm A) (g : ℝ) (x y : Perm A) :
    exp (g • ∑ i, leftMove (τ i)) x y = FSM.ww τ g (x*y⁻¹) := by
  let M := g • ∑ i, leftMove (τ i)
  have h : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • M^n) (exp M) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) M).hasSum
  have he := Pi.hasSum.mp (Pi.hasSum.mp h x) y
  refine he.tsum_eq.symm.trans (tsum_congr fun n => ?_)
  rw [show M^n = g^n • (∑ i, leftMove (τ i))^n from smul_pow _ _ _,
    ← leftMove_sum]
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,leftMove,
    ← eq_mul_inv_iff_mul_eq]
  ring

theorem ww_add (τ : I → Perm A) (g h : ℝ) (x : Perm A) :
    FSM.ww τ (g+h) x = ∑ y, FSM.ww τ g (x*y⁻¹) * FSM.ww τ h y := by
  have hc := ((Commute.refl (∑ i, leftMove (τ i))).smul_left g).smul_right h
  have he := leftMove_exp τ (g+h) x 1
  rw [add_smul,Matrix.exp_add_of_commute _ _ hc,Matrix.mul_apply,inv_one,mul_one] at he
  simpa only [leftMove_exp,inv_one,mul_one] using he.symm

theorem sum_add (τ : I → Perm A) (g h : ℝ) (F : Perm A → ℝ) :
    (∑ x, FSM.ww τ (g+h) x * F x) =
      ∑ y, FSM.ww τ h y * ∑ u, FSM.ww τ g u * F (u*y) := by
  simp only [ww_add,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulRight y) _ _ fun u => ?_).symm
  simp only [Equiv.coe_mulRight,mul_inv_cancel_right]
  ring

theorem ww_zero (τ : I → Perm A) (x : Perm A) :
    FSM.ww τ 0 x = if x = 1 then 1 else 0 := by
  have h := leftMove_exp τ 0 x 1
  simpa only [zero_smul,exp_zero,Matrix.one_apply,inv_one,mul_one] using h.symm

def packet (τ : I → Perm A) (g : ℝ) (n : ℕ) (p : Fin n → Perm A) :=
  ∏ i, FSM.ww τ g (p i)

def joined {n : ℕ} (p : Fin n → Perm A) :=
  ((List.finRange n).map p).prod

theorem packet_snoc (τ : I → Perm A) (g : ℝ) {n : ℕ} (p : Fin n → Perm A) (x : Perm A) :
    packet τ g (n+1) (Fin.snocEquiv (fun _ : Fin (n+1) => Perm A) (x,p)) =
      packet τ g n p * FSM.ww τ g x := by
  simp only [packet,Fin.prod_univ_castSucc,Fin.snocEquiv_apply,Fin.snoc_last,
    Fin.snoc_castSucc]

omit [Fintype A] [DecidableEq A] in
theorem joined_snoc {n : ℕ} (p : Fin n → Perm A) (x : Perm A) :
    joined (Fin.snocEquiv (fun _ : Fin (n+1) => Perm A) (x,p)) = joined p * x := by
  simp [joined,List.finRange_succ_last,List.map_map,Function.comp_def]

theorem joined_sum (τ : I → Perm A) (g : ℝ) (n : ℕ) (F : Perm A → ℝ) :
    (∑ p, packet τ g n p * F (joined p)) = ∑ x, FSM.ww τ (n*g) x * F x := by
  induction n generalizing F with
  | zero => simp [packet,joined,ww_zero,ite_mul]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sum_add,
      ← (Fin.snocEquiv (fun _ : Fin (n+1) => Perm A)).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [← ih (fun u => F (u*x)), mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [packet_snoc,joined_snoc]
    ring

end FTOD.Clock

end

noncomputable section
namespace FTOD.Clock
open Finset Equiv
open scoped Classical

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]
variable (τ : I → Perm A)

structure Stable (U : Perm A → ℝ) : Prop where
  pos : ∀ u, 0 ≤ U u
  cost : ∀ u v i, U (u * τ i * v) ≤ 2 * U (u*v)

def observe (t : ℝ) (U : Perm A → ℝ) := ∑ x, FSM.ww τ t x * U x

private def eventSum (U : Perm A → ℝ) (P : Perm A → Prop) (u : Perm A) (n : ℕ) :=
  ∑ w : Fin n → I, if P (FSM.net τ w) then U (u * FSM.net τ w) else 0

variable {τ} {U : Perm A → ℝ}

private theorem pushEvent (hu : Stable τ U) {D : Finset I} {P Q : Perm A → Prop}
    (step : ∀ i v, P (τ i * v) → P v ∨ i ∈ D ∧ Q v) (u : Perm A) (n : ℕ) :
    eventSum τ U P u (n+1) ≤
      2 * D.card * eventSum τ U Q u n + ∑ i, eventSum τ U P (u * τ i) n := by
  have he : eventSum τ U P u (n+1) =
      ∑ i, ∑ w : Fin n → I, if P (τ i * FSM.net τ w)
        then U (u * τ i * FSM.net τ w) else 0 := by
    unfold eventSum
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => I)).sum_comp,Fintype.sum_prod_type]
    simp only [FSM.snoc,mul_assoc]
  have hb : 2 * (D.card:ℝ) * eventSum τ U Q u n =
      ∑ i : I, if i ∈ D then 2 * eventSum τ U Q u n else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,nsmul_eq_mul]
    ring
  rw [he,hb, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ D
  · rw [ite_eq_left hi,eventSum,eventSum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    generalize FSM.net τ w = v
    split
    · rename_i h
      rcases step i v h with hp|⟨_,hq⟩
      · rw [ite_eq_left hp]
        exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (by split; exact hu.pos _; exact le_rfl))
      rw [ite_eq_left hq]
      exact (hu.cost u v i).trans (le_add_of_nonneg_right (by split; exact hu.pos _; exact le_rfl))
    exact add_nonneg (mul_nonneg (by norm_num) (by split; exact hu.pos _; exact le_rfl))
      (by split; exact hu.pos _; exact le_rfl)
  rw [ite_eq_right hi,zero_add,eventSum]
  refine sum_le_sum fun w _ => ?_
  split
  · rename_i h
    rw [ite_eq_left ((step _ _ h).resolve_right (fun h => hi h.1))]
  split
  · exact hu.pos _
  exact le_rfl

private theorem oneHit (hu : Stable τ U) {D : Finset I} {P : Perm A → Prop}
    (hz : ¬P 1) (hs : ∀ i v, P (τ i * v) → P v ∨ i ∈ D) (u : Perm A) (n : ℕ) :
    eventSum τ U P u (n+1) ≤ ((n:ℝ)+1) * (2 * D.card) * wordSum τ U u n := by
  have step (v : Perm A) (r : ℕ) :
      eventSum τ U P v (r+1) ≤ 2 * D.card * wordSum τ U v r +
        ∑ i, eventSum τ U P (v * τ i) r := by
    have h := pushEvent hu (P:=P) (Q:=fun _ => True) (D:=D)
      (fun i x hp => (hs i x hp).imp_right (fun h => ⟨h,trivial⟩)) v r
    simpa only [eventSum, wordSum, ite_true] using h
  induction n generalizing u with
  | zero =>
    refine (step u 0).trans_eq ?_
    simp [eventSum,FSM.net,hz]
  | succ n ih =>
    refine (step u (n+1)).trans ((add_le_add le_rfl (sum_le_sum (fun i _ =>
      ih (u * τ i)))).trans_eq ?_)
    rw [← mul_sum, ← wordSum_succ]
    push_cast
    ring

private theorem twoHit (hu : Stable τ U) {D : Finset I} {P Q : Perm A → Prop}
    (hz : ¬P 1) (hs : ∀ i v, P (τ i * v) → P v ∨ i ∈ D)
    (hw : ¬ Q 1) (ht : ∀ i v, Q (τ i * v) → Q v ∨ i ∈ D ∧ P v)
    (u : Perm A) (n : ℕ) :
    eventSum τ U Q u (n+2) ≤ ((n:ℝ)+2) * ((n:ℝ)+1) * (2 * D.card)^2 *
      wordSum τ U u n := by
  induction n generalizing u with
  | zero =>
    have he (v) : eventSum τ U Q v 1 = 0 := by
      have h : ∀ i, ¬ Q (τ i) := by
        intro i h
        exact (ht i 1 (by simpa using h)).elim hw fun e => hz e.2
      unfold eventSum
      rw [← (Fin.snocEquiv (fun _ : Fin (0+1) => I)).sum_comp,Fintype.sum_prod_type]
      simp only [FSM.snoc]
      simp [FSM.net,h]
    refine (pushEvent hu ht u 1).trans ?_
    simp only [he,sum_const_zero,add_zero]
    have hm := mul_le_mul_of_nonneg_left (oneHit hu hz hs u 0)
      (by positivity : 0 ≤ 2*(D.card:ℝ))
    refine hm.trans ?_
    have hh := mul_nonneg (sq_nonneg (2*(D.card:ℝ))) (wordSum_nonneg τ hu.pos u 0)
    push_cast
    linarith only [hh]
  | succ n ih =>
    refine (pushEvent hu ht u (n+2)).trans ((add_le_add
      (mul_le_mul_of_nonneg_left (oneHit hu hz hs u (n+1)) (by positivity))
      (sum_le_sum fun i _ => ih (u * τ i))).trans ?_)
    rw [← mul_sum, ← wordSum_succ]
    have hh := mul_nonneg (mul_nonneg (by positivity : 0 ≤ (n:ℝ)+2)
      (sq_nonneg (2*(D.card:ℝ)))) (wordSum_nonneg τ hu.pos u (n+1))
    push_cast
    linarith only [hh]

private theorem event_bound {t : ℝ} (ht : 0 ≤ t) (P : Perm A → Prop) (c : ℝ) (r : ℕ)
    (hz : ∀ n < r, eventSum τ U P 1 n = 0)
    (hb : ∀ n : ℕ, eventSum τ U P 1 (n+r) ≤
      ((n+r).factorial:ℝ) / (n.factorial:ℝ) * c^r * wordSum τ U 1 n) :
    observe τ t (fun x => if P x then U x else 0) ≤ (t*c)^r * observe τ t U := by
  have ht₀ (f : Perm A → ℝ) : observe τ t f = FSM.totf τ t f := by
    rw [observe,FSM.tot_eq]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [ht₀,ht₀]
  let F := fun x => if P x then U x else 0
  have he : Summable (fun n => t^n/(n.factorial:ℝ) * eventSum τ U P 1 n) := by
    simpa only [eventSum,one_mul,F] using FSM.tot_summable τ t F
  have hf : FSM.totf τ t F = ∑' n, t^n/(n.factorial:ℝ) * eventSum τ U P 1 n := by
    simp only [FSM.totf,eventSum,one_mul,F]
  change FSM.totf τ t F ≤ _
  rw [hf, ← he.sum_add_tsum_nat_add r,sum_eq_zero (fun i hi => by
    rw [hz i (mem_range.mp hi),mul_zero]),zero_add,FSM.totf,← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ ((summable_nat_add_iff r).mpr he)
    ((FSM.tot_summable τ t U).mul_left _)
  intro n
  refine (mul_le_mul_of_nonneg_left (hb n) (by positivity :
    0 ≤ t^(n+r) / ((n+r).factorial:ℝ))).trans_eq ?_
  rw [pow_add,mul_pow]
  simp only [wordSum,one_mul]
  field_simp

theorem move_one {t : ℝ} (ht : 0 ≤ t) (hu : Stable τ U)
    {D : Finset I} {P : Perm A → Prop} (hz : ¬ P 1)
    (hs : ∀ i v, P (τ i * v) → P v ∨ i ∈ D) :
    observe τ t (fun x => if P x then U x else 0) ≤
      (t*(2*D.card)) * observe τ t U := by
  have h := event_bound (τ:=τ) (U:=U) ht P (2*D.card) 1
  rw [pow_one (t * (2*D.card : ℝ))] at h
  apply h
  · intro n hn
    obtain rfl : n = 0 := by omega
    simp [eventSum,FSM.net,hz]
  intro n
  refine (oneHit hu hz hs 1 n).trans_eq ?_
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_one,mul_div_cancel_right₀ _
    (show (n.factorial:ℝ) ≠ 0 by positivity)]

theorem move_two {t : ℝ} (ht : 0 ≤ t) (hu : Stable τ U)
    {D : Finset I} {P Q : Perm A → Prop} (hz : ¬P 1)
    (hs : ∀ i v, P (τ i * v) → P v ∨ i ∈ D)
    (hw : ¬ Q 1) (hq : ∀ i v, Q (τ i * v) → Q v ∨ i ∈ D ∧ P v) :
    observe τ t (fun x => if Q x then U x else 0) ≤
      (t*(2*D.card))^2 * observe τ t U := by
  refine event_bound ht Q _ 2 ?_ ?_
  · intro n hn
    interval_cases n
    · simp [eventSum,FSM.net,hw]
    have h : ∀ i, ¬ Q (τ i) := by
      intro i h
      exact (hq i 1 (by simpa using h)).elim hw fun e => hz e.2
    unfold eventSum
    rw [← (Fin.snocEquiv (fun _ : Fin (0+1) => I)).sum_comp,Fintype.sum_prod_type]
    simp only [FSM.snoc]
    simp [FSM.net,h]
  intro n
  refine (twoHit hu hz hs hw hq 1 n).trans_eq ?_
  rw [Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  field_simp
  ring

end FTOD.Clock

end
