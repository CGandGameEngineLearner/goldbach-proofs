import Mathlib
import Conjectures.Collatz.ScaleEnvelope
import Conjectures.Collatz.ScaleProfile

open Real Filter Finset

namespace CycleTail

private def run (T : ℕ → ℕ) (n x : ℕ) := Nat.rec (motive:=fun _ => ℕ) x (fun _ y => T y) n

private lemma add (T : ℕ → ℕ) (i j x : ℕ) :
    run T (i+j) x = run T j (run T i x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg T ih

private def periodic (T : ℕ → ℕ) (r x : ℕ) : Bool :=
  decide (0 < x ∧ 0 < ((Icc 1 r).filter (fun i => run T i x = x)).card)

private lemma periods {T : ℕ → ℕ} {r x : ℕ} : periodic T r x = true ↔
    0 < x ∧ ∃ i, 0 < i ∧ i ≤ r ∧ run T i x = x := by
  simp only [periodic,decide_eq_true_eq,card_pos,Finset.Nonempty,mem_filter,mem_Icc]
  simp only [and_assoc,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]

private def layer (T : ℕ → ℕ) (r y : ℕ) :=
  periodic T r (run T 2 y) && !(periodic T r (T y))

/-- A point of exact entrance time two cannot lose that status when the
period bound is enlarged. Any return of the predecessor would transport
the original shorter period back to it. -/
private lemma layer_mono {T : ℕ → ℕ} {r s y : ℕ} (h : r ≤ s)
    (inr : layer T r y = true) : layer T s y = true := by
  simp only [layer,Bool.and_eq_true,Bool.not_eq_true'] at inr ⊢
  obtain ⟨pos,a,pa,ar,per⟩ := periods.mp inr.1
  refine ⟨periods.mpr ⟨pos,a,pa,ar.trans h,per⟩, ?_⟩
  by_contra! back
  have back : periodic T s (T y) = true := by
    cases q : periodic T s (T y) with
    | true => rfl
    | false => exact False.elim (back q)
  obtain ⟨py,b,pb,_,ret⟩ := periods.mp back
  change run T a (run T 1 (T y)) = run T 1 (T y) at per
  have cyc : run T a (T y) = T y := by
    calc
      _ = run T (b+a) (T y) := by rw [add,ret]
      _ = run T (1+a+(b-1)) (T y) := by rw [show b+a=1+a+(b-1) by omega]
      _ = T y := by
        rw [add,add T 1 a,per,←add,show 1+(b-1)=b by omega,ret]
  have q : periodic T r (T y) = true := periods.mpr ⟨py,a,pa,ar,cyc⟩
  exact Bool.false_ne_true (inr.2.symm.trans q)

private def count (T : ℕ → ℕ) (n r : ℕ) :=
  ((Ico (2^n) (2^(n+1))).filter fun x => layer T r (run T n x) = true).card

private lemma count_mono {T : ℕ → ℕ} {n r s : ℕ} (h : r ≤ s) :
    count T n r ≤ count T n s := by
  apply card_le_card
  intro x hx
  obtain ⟨hx,a⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,layer_mono h a⟩
private lemma three : 0 < log 3 := Real.log_pos (by norm_num)

/-- The binomial lower estimate in logarithmic coordinates, with no
division and a uniform interpretation even at degree zero. -/
private lemma lower {A j d : ℕ} (pj : 0 < j)
    (h : 0 < d → j^d ≤ A*(4*d)^d) :
    (d:ℝ)*(log j - log (4*d)) ≤ log (1+(A:ℝ)) := by
  by_cases pd : d = 0
  · rw [pd,Nat.cast_zero,zero_mul]
    exact Real.log_nonneg (by simp)
  have pos : 0 < d := by omega
  have est : (j:ℝ)^d ≤ (1+A)*(4*(d:ℝ))^d := by
    have t : (j:ℝ)^d ≤ A*(4*(d:ℝ))^d := by exact_mod_cast h pos
    exact t.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have b := Real.log_le_log (by positivity) est
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at b
  linarith only [b]

private lemma upper {A d j : ℕ} (pj : 0 < j) (pd : 0 < d)
    (size : d ≤ 2*j) (profile : A*d^d ≤ (4*j)^d) :
    log (1+(A:ℝ)) ≤ log 2 + (d:ℝ)*log (4*((j:ℝ)/d)) := by
  let y := 4*((j:ℝ)/d)
  have h : 1 ≤ y := by
    unfold y
    rw [←mul_div_assoc,one_le_div (by positivity)]
    exact_mod_cast (show d ≤ 4*j by omega)
  have p : (A:ℝ) ≤ y^d := by
    unfold y
    rw [←mul_div_assoc,div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast profile
  have u := Real.log_le_log (by positivity : 0 < 1+(A:ℝ))
    (show 1+(A:ℝ) ≤ 2*y^d by linarith only [p,one_le_pow₀ h (n:=d)])
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at u
  exact u

private lemma size_log {z : ℕ} (p : 0 < z) :
    (Nat.log 3 (4*z):ℝ)*log 3 ≤ log 4+log z := by
  have d := Nat.pow_log_le_self 3 (show 4*z ≠ 0 by omega)
  have e := Real.log_le_log (by positivity : (0:ℝ) < 3^(Nat.log 3 (4*z)))
    (by exact_mod_cast d : (3:ℝ)^(Nat.log 3 (4*z)) ≤ 4*(z:ℝ))
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity)] at e
  exact e

/-- Comparing the same period cutoff at a longer sampling time
recovers a sublinear degree even without a diagonal lower estimate. -/
private lemma thin {Q : ℕ → ℝ} {D : ℕ → ℕ}
    (slow : Tendsto (fun j : ℕ => Q j / j) atTop (nhds 0))
    (sample : ∀ j, 0 < j → (D j:ℝ) ≤ Q (24*j)) :
    ∀ C : ℝ, 0 < C → ∀ᶠ j : ℕ in atTop, C*D j ≤ (j:ℝ) := by
  intro C pc
  have h := slow.eventually_le_const (by positivity : (0:ℝ) < 1/(24*C))
  have late : Tendsto (fun j : ℕ => 24*j) atTop atTop :=
    tendsto_atTop_mono (fun j => show id j ≤ 24*j by dsimp;omega) tendsto_id
  filter_upwards [late.eventually h,eventually_gt_atTop (0:ℕ)] with j u pj
  change Q (24*j) / ((24*j:ℕ):ℝ) ≤ 1/(24*C) at u
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at u
  push_cast at u
  linarith only [u,mul_le_mul_of_nonneg_left (sample j pj) pc.le]

private lemma scale {z : ℕ} :
    let D := Nat.log 3 (4*z)
    (D:ℝ)*log 3 - log 4 ≤ log (1+(z:ℝ)) ∧
    log (1+(z:ℝ)) ≤ (D:ℝ)*log 3 + log 3 := by
  intro D
  have e : 1+z ≤ 3^(D+1) := by
    have h : 4*z < 3^(D+1) := Nat.lt_pow_succ_log_self (by decide : 1<3) _
    omega
  have top := Real.log_le_log (by positivity : 0 < 1+(z:ℝ))
    (by exact_mod_cast e : 1+(z:ℝ) ≤ 3^(D+1))
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at top
  refine ⟨?_,by linarith only [top]⟩
  rcases eq_zero_or_pos z with z|p
  · subst z
    simp [D,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  exact sub_le_iff_le_add'.mpr ((size_log p).trans (add_le_add le_rfl
    (Real.log_le_log (by positivity) (by linarith : (z:ℝ) ≤ 1+z))))

private lemma linear {j d A : ℕ} (pj : 0 < j) (fit : 12*d ≤ j)
    (estimate : 0 < d → j^d ≤ A*(4*d)^d) :
    (d:ℝ) ≤ log (1+(A:ℝ)) := by
  by_cases z : d=0
  · rw [z,Nat.cast_zero];exact Real.log_nonneg (by simp)
  have pd := Nat.pos_of_ne_zero z
  have h := Real.log_le_log (by positivity : (0:ℝ)<3*(4*d))
    (show (3:ℝ)*(4*d) ≤ j by linarith only [show (12:ℝ)*d ≤ j by exact_mod_cast fit])
  rw [Real.log_mul (by norm_num) (by positivity)] at h
  have e : 1 ≤ log j-log (4*d) := by linarith [Real.log_three_gt_d9]
  exact (le_mul_of_one_le_right (by positivity) e).trans (lower pj estimate)

end CycleTail
namespace CycleTail

private lemma aspect {g : ℕ → ℝ} (big : Tendsto g atTop atTop)
    (thin : Tendsto (fun j : ℕ => g j/j) atTop (nhds 0)) :
    Tendsto (fun j : ℕ => (j:ℝ)/g j) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  let a := max 1 b
  have pa : 0 < a := lt_of_lt_of_le one_pos (le_max_left _ _)
  filter_upwards [big.eventually (eventually_gt_atTop 0),eventually_gt_atTop (0:ℕ),
    thin.eventually_le_const (show 0 < 1/a by positivity)] with j pj j0 e
  change g j/j ≤ 1/a at e
  apply le_trans (le_max_right 1 b)
  rw [le_div_iff₀ pj]
  rw [div_le_div_iff₀ (by positivity) pa] at e
  linarith only [e]

/-- Monotonicity below the linear transition, using the secant bound for log. -/
private lemma growth {x y j : ℝ} (px : 0 < x) (le : x ≤ y) (fit : 12*y ≤ j) :
    x*(log j - log (4*x)) ≤ y*(log j - log (4*y)) := by
  have py := px.trans_le le
  have h := Real.log_le_log (by positivity : (0:ℝ) < 3*(4*y))
    (show (3:ℝ)*(4*y) ≤ j by linarith only [fit])
  rw [Real.log_mul (by norm_num) (by positivity)] at h
  have m : 1 ≤ log j-log (4*y) := by linarith [Real.log_three_gt_d9]
  have a := Real.log_le_sub_one_of_pos (show 0 < y/x by positivity)
  rw [Real.log_div py.ne' px.ne'] at a
  have b := mul_le_mul_of_nonneg_right a px.le
  rw [sub_mul (y/x) 1,div_mul_cancel₀ _ px.ne'] at b
  rw [Real.log_mul (by norm_num) px.ne',Real.log_mul (by norm_num) py.ne']
  rw [Real.log_mul (by norm_num) py.ne'] at m
  linarith only [b,mul_le_mul_of_nonneg_left m (sub_nonneg.mpr le)]

private lemma light {j g d q : ℝ} (pj : 0 < j) (pg : 0 < g) (pd : 0 < d)
    (large : 1 ≤ g) (upper : q ≤ log 2 + d*log (4*(j/d))) :
    q ≤ d*log (j/g) + 5*g := by
  rw [show 4*(j/d)=(j/g)*(4*g/d) by field_simp,
    Real.log_mul (by positivity) (by positivity)] at upper
  have hint := Real.log_le_self (show 0 ≤ 4*g/d by positivity)
  have cost := mul_le_mul_of_nonneg_right hint pd.le
  rw [div_mul_cancel₀ _ pd.ne'] at cost
  linarith only [cost,large,upper,Real.log_two_lt_d9]

private lemma overBound {j g d q c ε : ℝ} (pj : 0 < j) (pg : 0 < g)
    (pc : 0 ≤ c) (pe : 0 < ε) (cover : 12*d ≤ j)
    (floor : d*(log j-log (4*d)) ≤ q)
    (upper : log 3*q ≤ (c+ε/4)*g*log (j/g))
    (late : (c+ε/2)*log (4*((c+ε/2)/log 3)) < ε/4*log (j/g)) :
    d*log 3 ≤ (c+ε/2)*g := by
  have p := three
  let a := (c+ε/2)/log 3
  have pa : 0 < a := by unfold a;positivity
  have eq : log 3*(a*g)=(c+ε/2)*g := by unfold a;field_simp
  by_contra! too
  have lt : a*g ≤ d := by
    apply le_of_mul_le_mul_left _ p
    linarith only [too,eq]
  have u := mul_le_mul_of_nonneg_left
    ((growth (mul_pos pa pg) lt cover).trans floor) p.le
  rw [←mul_assoc,eq,show 4*(a*g)=g*(4*a) by ring,
    Real.log_mul pg.ne' (by positivity)] at u
  change (c+ε/2)*log (4*a) < ε/4*log (j/g) at late
  rw [Real.log_div pj.ne' pg.ne'] at upper late
  linarith only [u,upper,mul_lt_mul_of_pos_left late pg]

end CycleTail

theorem Conjectures.Collatz.ScaleIndex : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let A : ℕ → ℕ → ℕ := fun n r : ℕ => ((I n).filter (fun x => Y r (Tn n x) = true)).card; let Q : ℕ → ℝ := fun j => Real.log (1 + (A j j : ℝ)); let H : ℕ → ℕ := fun r => ((Finset.Icc 3 (6 ^ r)).filter (fun z => P r z = true)).sup (fun z => z); let h : ℕ → ℝ := fun j => Real.log (1 + (H j : ℝ)); ∀ g : ℕ → ℝ, Filter.Tendsto g Filter.atTop Filter.atTop → Filter.Tendsto (fun j : ℕ => g j / (j : ℝ)) Filter.atTop (nhds 0) → ∀ c : ℝ, 0 ≤ c → ((∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j : ℕ, N ≤ j → h j ≤ (c + ε) * g j) ↔ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j : ℕ, N ≤ j → Real.log 3 * Q j ≤ (c + ε) * g j * Real.log ((j : ℝ) / g j))))) := by
  classical
  intro T Tn P Y I A Q H h g big thin c pc
  let D := fun j => Nat.log 3 (4*H j)
  have le (j) : D j ≤ 2*j := (Conjectures.Collatz.ScaleEnvelope j).2.2
  have sample (j) (pj : 0 < j) : (D j:ℝ) ≤ Q (24*j) := by
    have fit : 12*D j ≤ 24*j := by have := le j;omega
    refine CycleTail.linear (A:=A (24*j) (24*j)) (by omega) fit fun p => ?_
    have mono : A (24*j) j ≤ A (24*j) (24*j) :=
      CycleTail.count_mono (T:=T) (n:=24*j) (r:=j) (s:=24*j) (by omega)
    exact ((Conjectures.Collatz.ScaleProfile (24*j) j).2.2 p fit).trans
      (Nat.mul_le_mul_right _ mono)
  have top (j) (pj : 0 < j) (p : 0 < D j) :
      Q j ≤ log 2 + (D j:ℝ)*log (4*((j:ℝ)/D j)) :=
    CycleTail.upper (A:=A j j) pj p (le j) ((Conjectures.Collatz.ScaleProfile j j).2.1 p (le j))
  have bot (j) (pj : 0 < j) (fit : 12*D j ≤ j) :
      (D j:ℝ)*(log j - log (4*D j)) ≤ Q j :=
    CycleTail.lower (A:=A j j) pj (fun p => (Conjectures.Collatz.ScaleProfile j j).2.2 p fit)
  have zero (j) (z : D j=0) : Q j=0 := by
    have e : A j j=0 := (Conjectures.Collatz.ScaleProfile j j).1 z
    simp [Q,e]
  let L := fun j : ℕ => log ((j:ℝ)/g j)
  have aspect := CycleTail.aspect big thin
  have tends : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp aspect
  have lg := CycleTail.three
  constructor
  · intro bound ε pe
    obtain ⟨N,small⟩ := bound (ε/4) (by positivity)
    apply eventually_atTop.mp
    filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ),
      big.eventually (eventually_ge_atTop 1),
      big.eventually (eventually_ge_atTop (log 4/(ε/4))),
      tends.eventually (eventually_ge_atTop 0),
      tends.eventually (eventually_ge_atTop (5*log 3/(ε/2)))] with j jN j0 g1 fit ln pay
    have pg : 0 < g j := one_pos.trans_le g1
    have pL : 0 ≤ log ((j:ℝ)/g j) := ln
    rcases eq_zero_or_pos (D j) with z|p
    · rw [zero j z,mul_zero];positivity
    have u := CycleTail.light (j:=(j:ℝ)) (by positivity) pg
      (by positivity : 0 < (D j:ℝ)) g1 (top j j0 p)
    have dh : (D j:ℝ)*log 3-log 4 ≤ h j := (CycleTail.scale (z:=H j)).1
    have smallD : (D j:ℝ)*log 3 ≤ (c+ε/2)*g j := by
      linarith only [dh,small j jN,(div_le_iff₀ (by positivity : 0<ε/4)).mp fit]
    have fee : 5*log 3 ≤ log ((j:ℝ)/g j)*(ε/2) :=
      (div_le_iff₀ (by positivity)).mp pay
    linarith only [mul_le_mul_of_nonneg_left u lg.le,
      mul_le_mul_of_nonneg_right smallD pL,mul_le_mul_of_nonneg_left fee pg.le]
  intro bound ε pe
  have slow : Tendsto (fun j : ℕ => Q j/j) atTop (nhds 0) := by
    have grow : Tendsto (fun j : ℕ => L j / ((j:ℝ)/g j)) atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp aspect
    have cost := grow.const_mul ((c+1)/log 3)
    rw [mul_zero] at cost
    refine squeeze_zero' (Eventually.of_forall (fun j => div_nonneg
      (show 0 ≤ Q j from Real.log_nonneg (by simp)) (by positivity))) ?_ cost
    obtain ⟨n,cap⟩ := bound 1 one_pos
    filter_upwards [eventually_ge_atTop n,big.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop (0:ℕ)] with j jn gj jp
    rw [div_div_eq_mul_div,←mul_div_assoc,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold L
    rw [le_div_iff₀ lg]
    linarith only [cap j jn]
  obtain ⟨N,small⟩ := bound (ε/4) (by positivity)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ),
    CycleTail.thin slow sample 12 (by norm_num),big.eventually (eventually_gt_atTop 0),
    big.eventually (eventually_ge_atTop (log 3/(ε/2))),
    tends.eventually (eventually_gt_atTop ((c+ε/2)*log (4*((c+ε/2)/log 3))/(ε/4)))]
    with j jN j0 fit pg pay late
  have dj : 12*D j ≤ j := by exact_mod_cast fit
  have u := CycleTail.overBound (j:=(j:ℝ)) (by positivity) pg pc pe fit (bot j j0 dj)
    (small j jN) (by rw [mul_comm (ε/4)];exact (div_lt_iff₀ (by positivity)).mp late)
  have dh : h j ≤ (D j:ℝ)*log 3+log 3 := (CycleTail.scale (z:=H j)).2
  linarith only [u,dh,(div_le_iff₀ (by positivity : 0<ε/2)).mp pay]
