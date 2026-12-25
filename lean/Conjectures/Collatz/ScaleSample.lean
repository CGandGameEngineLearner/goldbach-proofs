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

theorem Conjectures.Collatz.ScaleSample : (by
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
