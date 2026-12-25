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

/-- An asymptotic form of the upper counting bound that permits
zero degrees and needs no division by a vanishing sequence. -/
private lemma flatten {d A : ℕ → ℕ}
    (le : ∀ j, d j ≤ 2*j)
    (a : ∀ j, d j = 0 → A j = 0)
    (b : ∀ j, 0 < d j → A j * d j ^ d j ≤ (4*j)^(d j))
    (sub : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, (d j:ℝ) ≤ ε*j)
    (ε : ℝ) (pe : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, log (1+(A j:ℝ)) ≤ ε*j := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1:ℝ)).and (power_loss (C:=4) (by norm_num) (half_pos pe)))
  have bp := (hB _ le_rfl).2.1
  have large := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (log 2/(ε/2)))
  filter_upwards [large,eventually_gt_atTop (0:ℕ),sub (1/B) (by positivity)] with j u pj e
  have q := (div_le_iff₀ (by positivity)).mp u
  rcases eq_zero_or_pos (d j) with z|p
  · rw [a j z,Nat.cast_zero,add_zero,log_one];positivity
  let x := (j:ℝ)/d j
  have lim : B ≤ x := by
    unfold x
    rw [le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div,le_div_iff₀ bp] at e
    linarith only [e]
  obtain ⟨lb,px,w⟩ := hB x lim
  have l : log (4*x) ≤ ε/2*x :=
    (Real.log_le_log (by positivity) (by nlinarith only [lb,sq_nonneg (x-1)])).trans w
  have cost := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) (d j))
  have disp : (d j:ℝ)*(ε/2*x)=ε/2*j := by unfold x;field_simp
  rw [disp] at cost
  exact (upper pj p (le j) (b j p)).trans (by linarith only [cost,q])

private lemma size_log {z : ℕ} (p : 0 < z) :
    (Nat.log 3 (4*z):ℝ)*log 3 ≤ log 4+log z := by
  have d := Nat.pow_log_le_self 3 (show 4*z ≠ 0 by omega)
  have e := Real.log_le_log (by positivity : (0:ℝ) < 3^(Nat.log 3 (4*z)))
    (by exact_mod_cast d : (3:ℝ)^(Nat.log 3 (4*z)) ≤ 4*(z:ℝ))
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity)] at e
  exact e
private lemma climb {j A d z : ℕ} (pj : 0 < j) (pz : 0 < z)
    (dj : 12*d ≤ j) (high : z < 3^(d+1)) (est : 0 < d → j^d ≤ A*(4*d)^d) :
    log z ≤ log (1+(A:ℝ)) + log 3 := by
  have logz := Real.log_le_log (by positivity : (0:ℝ)<z)
    (by exact_mod_cast high.le : (z:ℝ) ≤ 3^(d+1))
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at logz
  rcases eq_zero_or_pos d with h|h
  · rw [h,Nat.cast_zero] at logz
    linarith only [logz,Real.log_nonneg (by simp : (1:ℝ) ≤ 1+A)]
  have cmp := Real.log_le_log (by positivity : (0:ℝ) < 3*(4*d))
    (show (3:ℝ)*(4*d) ≤ j by linarith only [show (12:ℝ)*d ≤ j by exact_mod_cast dj])
  rw [Real.log_mul (by norm_num) (by positivity)] at cmp
  linarith only [logz,lower pj est,mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg (α:=ℝ) d)]

end CycleTail

theorem Conjectures.Collatz.ScaleSubexp : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x p => x ≥ 1 ∧ p > 0 ∧ Tn p x = x ∧ (∀ i : ℕ, 0 < i → i < p → Tn i x ≠ x); let M : ℕ → ℕ → ℕ := fun p x => (Finset.range p).sup (fun i => Tn i x); let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let A : ℕ → ℕ → ℕ := fun n r : ℕ => ((I n).filter (fun x => Y r (Tn n x) = true)).card; let Q : ℕ → ℝ := fun j => Real.log (1 + (A j j : ℝ)); ((∀ ε : ℝ, 0 < ε → ∃ b : ℕ, ∀ x p : ℕ, C x p → b < W p x → Real.log (M p x : ℝ) ≤ ε * (W p x : ℝ)) ↔ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j : ℕ, N ≤ j → Q j ≤ ε * (j : ℝ))))) := by
  classical
  intro T Tn O W C M P Y I A Q
  let H := fun r => ((Icc 3 (6^r)).filter (fun z => P r z = true)).sup (fun z => z)
  let D := fun r => Nat.log 3 (4*H r)
  have len (x p) (h : C x p) : p ≤ 2*W p x :=
    Conjectures.Collatz.PeakLength x p h.1 h.2.1 h.2.2.1
  have le (j : ℕ) : D j ≤ 2*j := (Conjectures.Collatz.ScaleEnvelope j).2.2
  constructor
  · intro small ε pe
    apply eventually_atTop.mp
    refine CycleTail.flatten (d:=D) (A:=fun j => A j j) le
      (fun j => (Conjectures.Collatz.ScaleProfile j j).1)
      (fun j h => (Conjectures.Collatz.ScaleProfile j j).2.1 h (le j)) ?_ ε pe
    intro δ pd
    let γ := δ*log 3/2
    have pg : 0 < γ := half_pos (mul_pos pd CycleTail.three)
    obtain ⟨b,far⟩ := small γ pg
    have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop ((log 4+log (H (2*b)))/γ))
    filter_upwards [grow] with j jlarge
    have ample := (div_le_iff₀ pg).mp jlarge
    rcases eq_zero_or_pos (H j) with z|pos
    · simp only [D,z,mul_zero,Nat.log_zero_right,Nat.cast_zero]
      positivity
    obtain ⟨b3,hit⟩ := (Conjectures.Collatz.ScaleEnvelope j).2.1 pos
    obtain ⟨p,pp,pj,ret,primitive⟩ := CycleTail.basic (T:=T) (r:=j) (x:=H j) hit
    have cyc : C (H j) p := ⟨pos,pp,ret,primitive⟩
    have logH : log (H j) ≤ log (H (2*b)) + γ*j := by
      rcases le_or_gt (W p (H j)) b with few|many
      · have short := (len _ _ cyc).trans (Nat.mul_le_mul_left 2 few)
        have h : P (2*b) (H j) = true :=
          (CycleTail.periods (T:=T) (r:=2*b) (x:=H j)).mpr ⟨pos,p,pp,short,ret⟩
        have v : H j ≤ H (2*b) := (Conjectures.Collatz.ScaleEnvelope (2*b)).1 _ b3 h
        exact (Real.log_le_log (by positivity) (Nat.cast_le.mpr v)).trans
          (le_add_of_nonneg_right (by positivity))
      have mx : H j ≤ M p (H j) := (CycleTail.peak (T:=T) pos pp ret).1
      have w : W p (H j) ≤ j := (card_filter_le _ _).trans ((card_range p).le.trans pj)
      exact (((Real.log_le_log (by positivity) (Nat.cast_le.mpr mx)).trans
        (far _ _ cyc many)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr w) pg.le)).trans
          (le_add_of_nonneg_left (Real.log_natCast_nonneg _))
    apply le_of_mul_le_mul_right _ CycleTail.three
    have pay : (D j:ℝ)*log 3 ≤ log 4+log (H j) := CycleTail.size_log pos
    unfold γ at logH ample
    linarith only [pay,logH,ample]
  intro tiny ε pe
  obtain ⟨N,late⟩ := tiny (ε/96) (by positivity)
  obtain ⟨B,hB⟩ := exists_nat_ge (log 3/(ε/2))
  refine ⟨max N B,?_⟩
  intro x p cyc huge
  let w := W p x
  have wn : N ≤ w := (le_max_left _ _).trans huge.le
  have wb : B ≤ w := (le_max_right _ _).trans huge.le
  have lp : p ≤ 2*w := len x p cyc
  have pp : 0 < p := cyc.2.1
  have pj : 0 < 48*w := by omega
  have place : 12*D p ≤ 48*w := by have := le p;omega
  obtain ⟨_,pos,ret⟩ := CycleTail.peak (T:=T) (p:=p) (x:=x) cyc.1 pp cyc.2.2.1
  have mp : 0 < M p x := pos
  have top : M p x < 3^(D p+1) := by
    by_cases a : 2 < M p x
    · have h : P p (M p x) = true :=
        (CycleTail.periods (T:=T) (r:=p) (x:=M p x)).mpr ⟨mp,p,pp,le_rfl,ret⟩
      have m : M p x ≤ H p := (Conjectures.Collatz.ScaleEnvelope p).1 _ a h
      exact lt_of_le_of_lt (show M p x ≤ 4*H p by omega)
        (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _)
    rw [pow_succ]
    have : 0 < 3^D p := by positivity
    omega
  have est (h : 0 < D p) : (48*w)^(D p) ≤ A (48*w) (48*w)*(4*D p)^(D p) := by
    have mono : A (48*w) p ≤ A (48*w) (48*w) :=
      CycleTail.count_mono (T:=T) (n:=48*w) (r:=p) (s:=48*w) (by omega)
    exact ((Conjectures.Collatz.ScaleProfile (48*w) p).2.2 h place).trans
      (Nat.mul_le_mul_right _ mono)
  have key : log (M p x) ≤ Q (48*w)+log 3 := CycleTail.climb pj mp place top est
  have big := late (48*w) (by omega)
  push_cast at big
  have fee := (div_le_iff₀ (by positivity)).mp (hB.trans (Nat.cast_le.mpr wb))
  change log (M p x) ≤ ε*w
  linarith only [big,key,fee]
