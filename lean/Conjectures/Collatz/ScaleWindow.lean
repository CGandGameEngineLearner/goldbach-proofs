import Mathlib
import Conjectures.Collatz.ScaleEnvelope
import Conjectures.Collatz.ScaleProfile
import Conjectures.Collatz.PeakLength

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

private lemma power_loss {C ε : ℝ} (pc : 0 < C) (pe : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, 0 < t ∧ log (C*t^2) ≤ ε*t := by
  have a : Tendsto (fun t : ℝ => log C/t) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have b : Tendsto (fun t : ℝ => log t/t) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have q : Tendsto (fun t : ℝ => log C/t+2*(log t/t)) atTop (nhds 0) := by
    simpa using a.add (b.const_mul 2)
  filter_upwards [eventually_gt_atTop (0:ℝ),q.eventually_le_const pe] with t pt r
  refine ⟨pt,?_⟩
  rw [Real.log_mul pc.ne' (by positivity),Real.log_pow]
  push_cast
  rw [←mul_div_assoc,←add_div] at r
  exact (div_le_iff₀ pt).mp r

/-- Inverting the entropy penalty d log(j / 4d). A rough first pass
bounds d by a multiple of log² j, so that log(4d) costs only o(log j). -/
private lemma inverse {c ε : ℝ} (pc : 0 < c) (pe : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, 0 < j ∧ ∀ (d : ℕ) (Q : ℝ), 12*d ≤ j →
      (d:ℝ)*(log j - log (4*d)) ≤ Q → log 3*Q ≤ c*(log j)^2 →
      ((d:ℝ)+1)*log 3 ≤ (c+ε)*log j := by
  have ht : Tendsto (fun j : ℕ => log j) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have u := three
  have loss := power_loss (C:=4*c/(log 3)^2) (ε:=ε/2/(c+ε/2))
    (by positivity) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually loss,
    ht.eventually (eventually_ge_atTop (log 3/(ε/2)))] with j pj h k
  have pt := h.1
  have late := (div_le_iff₀ (by positivity)).mp k
  refine ⟨pj,?_⟩
  intro d Q dj lowerQ upperQ
  rcases eq_or_ne d 0 with z|nz
  · rw [z,Nat.cast_zero]
    linarith only [u,late,mul_pos pc pt]
  have pd : 0 < d := Nat.pos_of_ne_zero nz
  have a := Real.log_le_log (by positivity : (0:ℝ) < 3*(4*d))
    (show (3:ℝ)*(4*d) ≤ j by
      linarith only [show (12:ℝ)*d ≤ j by exact_mod_cast dj])
  rw [Real.log_mul (by norm_num) (by positivity)] at a
  have b := (mul_le_mul_of_nonneg_left lowerQ u.le).trans upperQ
  have rough : 4*(d:ℝ) ≤ 4*c/(log 3)^2*(log j)^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [b,mul_le_mul_of_nonneg_left a
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) u.le)]
  have fine := (Real.log_le_log (by positivity) rough).trans h.2
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at fine
  have paid : (d:ℝ)*log 3 ≤ (c+ε/2)*log j := by
    apply le_of_mul_le_mul_right _ (show 0 < log j-log (4*d) by linarith only [a,u])
    linarith only [b,mul_le_mul_of_nonneg_right fine pt.le]
  linarith only [paid,late]

end CycleTail

namespace CycleTail

private lemma basic {T : ℕ → ℕ} {r x : ℕ} (h : periodic T r x = true) :
    ∃ p : ℕ, 0 < p ∧ p ≤ r ∧ run T p x = x ∧
      ∀ i, 0 < i → i < p → run T i x ≠ x := by
  classical
  obtain ⟨_,a,ha,ar,ret⟩ := periods.mp h
  have witness : ∃ p, 0 < p ∧ run T p x = x := ⟨a,ha,ret⟩
  exact ⟨Nat.find witness,(Nat.find_spec witness).1,(Nat.find_min' witness ⟨ha,ret⟩).trans ar,
    (Nat.find_spec witness).2,fun i hi lt cyc => Nat.find_min witness lt ⟨hi,cyc⟩⟩

private lemma peak {T : ℕ → ℕ} {p x : ℕ} (hx : 1 ≤ x)
    (hp : 0 < p) (ret : run T p x = x) :
    let z := (range p).sup (fun i => run T i x)
    x ≤ z ∧ 1 ≤ z ∧ run T p z = z := by
  intro z
  have xz : x ≤ z := le_sup (f := fun i => run T i x) (mem_range.mpr hp)
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_sup (range p) (nonempty_range_iff.mpr hp.ne')
    (fun i => run T i x)
  refine ⟨xz,hx.trans xz,?_⟩
  change z = run T i x at eq
  rw [eq,←add,add_comm i,add,ret]

private lemma top {A d j : ℕ} (pj : 0 < j)
    (zero : d=0 → A=0) (profile : 0 < d → A*d^d ≤ (4*j)^d) :
    log (1+(A:ℝ)) ≤ log 2 + (d:ℝ)*log (4*j) := by
  have le : A ≤ (4*j)^d := by
    by_cases z : d = 0
    · rw [zero z];exact Nat.zero_le _
    have pd := Nat.pos_of_ne_zero z
    exact (Nat.le_mul_of_pos_right A (by positivity : 0 < d^d)).trans (profile pd)
  have e : 1 ≤ (4*j)^d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have t : (1:ℝ)+A ≤ 2*(4*(j:ℝ))^d := by
    exact_mod_cast (show 1+A ≤ 2*(4*j)^d by omega)
  have u := Real.log_le_log (by positivity) t
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at u
  exact u

private lemma digit {x a j : ℕ} (hj : 4 ≤ j) (hx : x ≤ j^a) :
    (Nat.log 3 (4*x):ℝ)*log 3 ≤ ((a:ℝ)+1)*log j := by
  by_cases z : x = 0
  · simp only [z,mul_zero,Nat.log_zero_right,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (Real.log_natCast_nonneg j)
  have d := Nat.pow_log_le_self 3 (show 4*x ≠ 0 by omega)
  have p : 3^(Nat.log 3 (4*x)) ≤ j^(a+1) := by
    rw [pow_succ,mul_comm _ j]
    exact d.trans (Nat.mul_le_mul hj hx)
  have t := Real.log_le_log (by positivity : (0:ℝ)<3^(Nat.log 3 (4*x)))
    (by exact_mod_cast p : (3:ℝ)^(Nat.log 3 (4*x)) ≤ (j:ℝ)^(a+1))
  rw [Real.log_pow,Real.log_pow,Nat.cast_add,Nat.cast_one] at t
  exact t

private lemma height {A d j a : ℕ} (large : 4 ≤ j)
    (estimate : log (1+(A:ℝ)) ≤ log 2 + (d:ℝ)*log (4*j))
    (bound : (d:ℝ)*log 3 ≤ ((a:ℝ)+1)*log j) :
    log (1+(A:ℝ)) ≤ (1+2*((a:ℝ)+1))*(log j)^2 := by
  have pj : (3:ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
  have t : 1 ≤ log 3 := by linarith [Real.log_three_gt_d9]
  have q := t.trans (Real.log_le_log (by norm_num) pj)
  have u : log (4*j) ≤ 2*log j := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [Real.log_le_log (by norm_num) (by exact_mod_cast large : (4:ℝ) ≤ j)]
  have dd : (d:ℝ) ≤ ((a:ℝ)+1)*log j :=
    (le_mul_of_one_le_right (by positivity) t).trans bound
  nlinarith only [estimate,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_right dd (Real.log_natCast_nonneg j), Real.log_two_lt_d9,
    sq_nonneg (log j-1),q]

private lemma convert_bound {M W a : ℕ} {c : ℝ} (mp : 1 ≤ M) (large : 48 ≤ W)
    (cp : 0 < c) (choice : 2*c ≤ a)
    (raw : log M ≤ c*log ((48*W:ℕ):ℝ)) : M ≤ W^a := by
  have pos : 0 < W := by omega
  have price : log ((48*W:ℕ):ℝ) ≤ 2*log W := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [Real.log_le_log (by norm_num) (by exact_mod_cast large : (48:ℝ) ≤ W)]
  have le : (M:ℝ) ≤ (W:ℝ)^a := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    linarith only [raw,mul_le_mul_of_nonneg_left price cp.le,
      mul_le_mul_of_nonneg_right choice (Real.log_natCast_nonneg W)]
  exact_mod_cast le

end CycleTail

namespace CycleTail

private lemma depth_mono {T : ℕ → ℕ} (halve : ∀ x, T (2*x) = x) (r : ℕ) :
    Monotone (fun n => count T n r) := by
  refine monotone_nat_of_le_succ fun n => ?_
  unfold count
  apply card_le_card_of_injOn (fun x => 2*x)
  · intro x hx
    obtain ⟨hx,y⟩ := mem_filter.mp hx
    obtain ⟨a,b⟩ := mem_Ico.mp hx
    apply mem_filter.mpr
    constructor
    · dsimp
      apply mem_Ico.mpr
      rw [pow_succ 2 (n+1),pow_succ 2 n]
      omega
    · dsimp
      rw [Nat.add_comm n 1,add,show run T 1 (2*x) = x from halve x]
      exact y
  exact fun x _ y _ e => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e

/-- A single large value of a nondecreasing counting function controls
an entire interval up to any preassigned power of its starting point. -/
private lemma windows {Q : ℕ → ℝ} {u : ℝ} (hu : 0 < u) (hQ : Monotone Q) :
    (¬ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ j : ℕ, N ≤ j → Q j ≤ c*(log j)^2) ↔
    (∀ c : ℝ, 0 < c → ∀ b L : ℕ, 2 ≤ b → ∃ n : ℕ, 2 ≤ n ∧ L ≤ n ∧
      ∀ j : ℕ, n ≤ j → j ≤ n^b → c*(log j)^2 < u*Q j) := by
  constructor
  · intro fail c pc b L pb
    have pos : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
    have large : ∃ n : ℕ, max 2 L ≤ n ∧ c*(b:ℝ)^2/u*(log n)^2 < Q n := by
      by_contra! all
      exact fail ⟨_,by positivity,_,all⟩
    obtain ⟨n,long,peak⟩ := large
    obtain ⟨pn,ln⟩ := max_le_iff.mp long
    refine ⟨n,pn,ln,?_⟩
    intro j nj top
    have pj : 0 < j := by omega
    have est := Real.log_le_log (by positivity : (0:ℝ) < j)
      (by exact_mod_cast top : (j:ℝ) ≤ (n:ℝ)^b)
    rw [Real.log_pow] at est
    rw [div_mul_eq_mul_div,div_lt_iff₀ hu] at peak
    calc
      c*(log j)^2 ≤ c*((b:ℝ)*log n)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg j) est _) pc.le
      _ < u*Q n := by linarith only [peak]
      _ ≤ u*Q j := mul_le_mul_of_nonneg_left (hQ nj) hu.le
  rintro win ⟨c,pc,N,lim⟩
  obtain ⟨n,pn,nn,all⟩ := win (u*c) (by positivity) 2 N le_rfl
  have h := all n le_rfl (Nat.le_self_pow (by decide) _)
  linarith only [h,mul_le_mul_of_nonneg_left (lim n nn) hu.le]

end CycleTail

private theorem degreeBound : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let A : ℕ → ℕ → ℕ := fun n r : ℕ => ((I n).filter (fun x => Y r (Tn n x) = true)).card; let Q : ℕ → ℝ := fun j => Real.log (1 + (A j j : ℝ)); ∀ c ε : ℝ, 0 < c → 0 < ε → ∃ N : ℕ, ∀ j : ℕ, N ≤ j → Real.log 3 * Q j ≤ c * (Real.log (j : ℝ)) ^ 2 → ∀ x p : ℕ, 1 ≤ x → 0 < p → 24 * p ≤ j → Tn p x = x → Real.log (x : ℝ) ≤ (c + ε) * Real.log (j : ℝ))) := by
  classical
  intro T Tn P Y I A Q c ε pc pe
  let H := fun r => ((Icc 3 (6^r)).filter (fun z => P r z = true)).sup (fun z => z)
  let D := fun r => Nat.log 3 (4*H r)
  obtain ⟨N,late⟩ := eventually_atTop.mp (CycleTail.inverse pc pe)
  refine ⟨N,?_⟩
  intro j jN small x p xp pp long per
  have h := Conjectures.Collatz.ScaleEnvelope p
  have dp : 12*D p ≤ j := by
    have le : D p ≤ 2*p := h.2.2
    omega
  have lower : 0 < D p → j^(D p) ≤ A j j*(4*D p)^(D p) := by
    intro pos
    have mono : A j p ≤ A j j := CycleTail.count_mono (T:=T) (n:=j) (r:=p) (s:=j) (by omega)
    exact ((Conjectures.Collatz.ScaleProfile j p).2.2 pos dp).trans
      (Nat.mul_le_mul_right _ mono)
  have u := late j jN
  have bound := u.2 (D p) (Q j) dp (CycleTail.lower u.1 lower) small
  have high : x < 3^(D p+1) := by
    by_cases tiny : x ≤ 2
    · rw [pow_succ]
      have : 0 < 3^D p := by positivity
      omega
    have hit : P p x = true :=
      (CycleTail.periods (T:=T) (r:=p) (x:=x)).mpr ⟨xp,p,pp,le_rfl,per⟩
    have m : x ≤ H p := h.1 x (by omega) hit
    exact lt_of_le_of_lt (show x ≤ 4*H p by omega)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _)
  have w := Real.log_le_log (show (0:ℝ) < x by exact_mod_cast xp)
    (show (x:ℝ) ≤ 3^(D p+1) by exact_mod_cast high.le)
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at w
  exact w.trans bound

private theorem heightCriterion : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x p => x ≥ 1 ∧ p > 0 ∧ Tn p x = x ∧ (∀ i : ℕ, 0 < i → i < p → Tn i x ≠ x); let M : ℕ → ℕ → ℕ := fun p x => (Finset.range p).sup (fun i => Tn i x); let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let A : ℕ → ℕ → ℕ := fun n r : ℕ => ((I n).filter (fun x => Y r (Tn n x) = true)).card; let Q : ℕ → ℝ := fun j => Real.log (1 + (A j j : ℝ)); ((∃ a b : ℕ, ∀ x p : ℕ, C x p → b < W p x → M p x ≤ (W p x) ^ a) ↔ (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ j : ℕ, N ≤ j → Q j ≤ c * (Real.log (j : ℝ)) ^ 2)))) := by
  classical
  intro T Tn O W C M P Y I A Q
  let H := fun r => ((Icc 3 (6^r)).filter (fun z => P r z = true)).sup (fun z => z)
  let D := fun r => Nat.log 3 (4*H r)
  have len (x p) (h : C x p) : p ≤ 2*W p x :=
    Conjectures.Collatz.PeakLength x p h.1 h.2.1 h.2.2.1
  constructor
  · rintro ⟨a,b,poly⟩
    let e := a+1
    refine ⟨1+2*((e:ℝ)+1),by positivity,max 4 (H (2*b)),?_⟩
    intro j hj
    obtain ⟨large,long⟩ := max_le_iff.mp hj
    have pj : 0 < j := by omega
    have je : j ≤ j^e := Nat.le_self_pow (by unfold e;omega) j
    have jet := Conjectures.Collatz.ScaleEnvelope j
    have bound : H j ≤ j^e := by
      rcases eq_zero_or_pos (H j) with z|pos
      · exact z.le.trans (Nat.zero_le _)
      obtain ⟨b3,hit⟩ := jet.2.1 pos
      obtain ⟨p,pp,pj',ret,primitive⟩ := CycleTail.basic (T:=T) (r:=j) (x:=H j) hit
      have hx : 1 ≤ H j := pos
      have cyc : C (H j) p := ⟨hx,pp,ret,primitive⟩
      rcases le_or_gt (W p (H j)) b with few|many
      · have short := (len _ _ cyc).trans (Nat.mul_le_mul_left 2 few)
        have h : P (2*b) (H j) = true :=
          (CycleTail.periods (T:=T) (r:=2*b) (x:=H j)).mpr ⟨pos,p,pp,short,ret⟩
        exact ((Conjectures.Collatz.ScaleEnvelope (2*b)).1 _ b3 h).trans (long.trans je)
      have mx : H j ≤ M p (H j) := (CycleTail.peak (T:=T) hx pp ret).1
      have w : W p (H j) ≤ p := (card_filter_le _ _).trans (card_range p).le
      exact (mx.trans (poly _ _ cyc many)).trans ((Nat.pow_le_pow_left (w.trans pj') a).trans
        (Nat.pow_le_pow_right pj (Nat.le_succ _)))
    have pr := Conjectures.Collatz.ScaleProfile j j
    exact CycleTail.height (A:=A j j) (d:=D j) large (CycleTail.top pj pr.1
      (fun pos => pr.2.1 pos jet.2.2)) (CycleTail.digit large bound)
  rintro ⟨c,pc,N,small⟩
  let γ := log 3*c
  have pg : 0 < γ := mul_pos CycleTail.three pc
  obtain ⟨n,pass⟩ := degreeBound γ 1 pg one_pos
  obtain ⟨a,ha⟩ := exists_nat_ge (2*(γ+1))
  refine ⟨a,max 48 (max n N),?_⟩
  intro x p cyc big
  let w := W p x
  have a1 : 48 ≤ w := (le_max_left _ _).trans big.le
  have a2 : max n N ≤ w := (le_max_right _ _).trans big.le
  have large : n ≤ 48*w := by omega
  have fit : 24*p ≤ 48*w := by have e1 : p ≤ 2*w := len _ _ cyc;omega
  have val : log 3*Q (48*w) ≤ γ*(log ((48*w:ℕ):ℝ))^2 := by
    unfold γ
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (small _ (by omega)) CycleTail.three.le
  have z := CycleTail.peak (T:=T) (p:=p) (x:=x) cyc.1 cyc.2.1 cyc.2.2.1
  exact CycleTail.convert_bound (M:=M p x) z.2.1 a1 (by positivity) ha
    (pass _ large val (M p x) p z.2.1 cyc.2.1 fit z.2.2)

theorem Conjectures.Collatz.ScaleWindow : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x p => x ≥ 1 ∧ p > 0 ∧ Tn p x = x ∧ (∀ i : ℕ, 0 < i → i < p → Tn i x ≠ x); let M : ℕ → ℕ → ℕ := fun p x => (Finset.range p).sup (fun i => Tn i x); let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let A : ℕ → ℕ → ℕ := fun n r : ℕ => ((I n).filter (fun x => Y r (Tn n x) = true)).card; let Q : ℕ → ℝ := fun j => Real.log (1 + (A j j : ℝ)); ((¬ (∃ a b : ℕ, ∀ x p : ℕ, C x p → b < W p x → M p x ≤ (W p x) ^ a)) ↔ (∀ c : ℝ, 0 < c → ∀ b L : ℕ, 2 ≤ b → ∃ n : ℕ, 2 ≤ n ∧ L ≤ n ∧ ∀ j : ℕ, n ≤ j → j ≤ n ^ b → c * (Real.log (j : ℝ)) ^ 2 < Real.log 3 * Q j)))) := by
  classical
  intro T Tn O W C M P Y I A Q
  have half (x : ℕ) : T (2*x) = x := by simp [T]
  have mono : Monotone Q := by
    intro n m nm
    have h : A n n ≤ A m m := (CycleTail.depth_mono half n nm).trans
      (CycleTail.count_mono nm)
    exact Real.log_le_log (by positivity : 0 < 1+(A n n : ℝ))
      (add_le_add le_rfl (Nat.cast_le.mpr h))
  exact (not_congr heightCriterion).trans
    (CycleTail.windows (Real.log_pos (by norm_num)) mono)
