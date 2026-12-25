import Mathlib
import Conjectures.Collatz.RidgeArc
import Conjectures.Collatz.PeakHarmonic

open MeasureTheory Finset Real

namespace LogTails

/-- A finite logarithmic tail estimate implies a first moment bound.
Keeping the cutoff free allows optimization against a known discrepancy. -/
private lemma integrate {ι : Type*} (I : Finset ι) (p : ι → ℝ)
    (cap : ∀ i ∈ I, p i ≤ 1) (A B : ℝ)
    (tail : ∀ t : ℝ, 0 < t → t ≤ 1 → ((I.filter fun i => t ≤ p i).card : ℝ) ≤ A - B*log t)
    {c : ℝ} (cp : 0 < c) (cu : c ≤ 1) :
    ∑ i ∈ I, p i ≤ I.card*c + ((1-c)*A - B*(1*log 1-c*log c-1+c)) := by
  classical
  let f := fun (i : ι) => {x : ℝ | x ≤ p i}.indicator (fun _ => (1:ℝ))
  have nn (i : ι) (x : ℝ) : 0 ≤ f i x := by
    simp only [f,Set.indicator,Set.mem_ofPred_eq]
    split <;> norm_num
  have ok (i : ι) (_hi : i ∈ I) : IntervalIntegrable (f i) volume c 1 := by
    apply Antitone.intervalIntegrable
    intro x y xy
    by_cases h : y ≤ p i
    · simp [f,h,xy.trans h]
    · simpa [f,h] using nn i x
  have total : IntervalIntegrable (fun t => ∑ i ∈ I, f i t) volume c 1 := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum I ok
  have lg : IntervalIntegrable log volume c 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le cu]
    exact Real.continuousOn_log.mono fun x hx => (cp.trans_le hx.1).ne'
  have layer : ∀ i ∈ I, p i ≤ c + ∫ x in c..1, f i x := by
    intro i hi
    rcases le_total (p i) c with h|h
    · exact h.trans (le_add_of_nonneg_right (intervalIntegral.integral_nonneg cu (fun x _ => nn i x)))
    unfold f
    rw [intervalIntegral.integral_indicator (show p i ∈ Set.Icc c 1 from ⟨h,cap i hi⟩),
      intervalIntegral.integral_const,smul_eq_mul]
    linarith
  have major : (∫ t in c..1, ∑ i ∈ I, f i t) ≤ ∫ t in c..1, A - B*log t := by
    apply intervalIntegral.integral_mono_on cu total (intervalIntegrable_const.sub (lg.const_mul B))
    intro t ht
    simpa [f,Set.indicator,sum_boole] using tail t (cp.trans_le ht.1) ht.2
  rw [intervalIntegral.integral_finsetSum ok,
    intervalIntegral.integral_sub intervalIntegrable_const (lg.const_mul B),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,integral_log] at major
  apply (sum_le_sum layer).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl major

end LogTails

open Finset Real

namespace ComplementaryArc

variable {A : ℕ} {Y : ℕ → ℕ}

private def J (Y : ℕ → ℕ) (u v : ℕ) := (Ico u v).filter (fun i => Y i % 2 = 1)

private lemma join {u v w : ℕ} (a : u ≤ v) (b : v ≤ w) :
    (J Y u v).card + (J Y v w).card = (J Y u w).card := by
  unfold J
  rw [← card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
      ← filter_union,Ico_union_Ico_eq_Ico a b]

private lemma split {u v : ℕ} (a : u ≤ v) (b : v ≤ A+u)
    (per : ∀ i, Y (A+i) = Y i) (g : ℕ → ℝ) :
    (∑ i ∈ J Y u v, g (Y i)) + (∑ i ∈ J Y v (A+u), g (Y i)) =
      ∑ i ∈ J Y 0 A, g (Y i) := by
  let f := fun i => if Y i % 2 = 1 then g (Y i) else (0:ℝ)
  have e (s t : ℕ) : (∑ i ∈ J Y s t, g (Y i)) = ∑ i ∈ Ico s t, f i := sum_filter _ _
  rw [e,e,e,sum_Ico_consecutive f a b,sum_Ico_eq_sub f (by omega),Nat.Ico_zero_eq_range,
    sum_range_add]
  simp [f,per]

private lemma count {u v : ℕ} (a : u ≤ v) (b : v ≤ A+u)
    (per : ∀ i, Y (A+i) = Y i) :
    (J Y u v).card + (J Y v (A+u)).card = (J Y 0 A).card := by
  have h := split a b per (fun _ => 1)
  simp at h
  exact_mod_cast h

/-- Use lower bounds for the height increments on the complementary arc.
This gives a one-sided estimate on any arc with just one full-cycle defect. -/
private lemma rise {h : ℕ → ℝ} {a : ℝ} (per : ∀ i, Y (A+i) = Y i)
    (perh : ∀ i, h (A+i) = h i)
    (step : ∀ i, (if Y i % 2 = 1 then a else 0) - 1 ≤ h (i+1) - h i)
    {s n : ℕ} (sn : s ≤ n) (na : n ≤ A) :
    h n - h s ≤ a*(J Y s n).card - ((n:ℝ)-s) +
      ((A:ℝ)-a*(J Y 0 A).card) := by
  have low := sum_le_sum (s:=Ico n (A+s)) (fun i _ => step i)
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Nat.card_Ico,Nat.cast_sub (by omega),Nat.cast_add,sum_Ico_sub h (by omega),perh] at low
  have eq : ((J Y s n).card:ℝ)+(J Y n (A+s)).card = (J Y 0 A).card :=
    by exact_mod_cast count sn (by omega) per
  unfold J at *
  rw [← eq]
  linarith only [low]

private lemma height_step (y z : ℕ) (py : 0 < y) (pz : 0 < z)
    (odd : y % 2 = 1 → 2*z = 3*y+1) (even : y % 2 ≠ 1 → 2*z = y) :
    (if y % 2 = 1 then log 3/log 2 else 0) - 1 ≤ log z/log 2 - log y/log 2 := by
  have l : 0 < log 2 := Real.log_pos (by norm_num)
  rw [← sub_div,le_div_iff₀ l,sub_mul,one_mul]
  have e := Real.log_mul (show (2:ℝ) ≠ 0 by norm_num) (show (z:ℝ) ≠ 0 by positivity)
  split
  next h =>
    rw [div_mul_cancel₀ _ l.ne']
    have a := Real.log_le_log (by positivity : (0:ℝ) < 3*y)
      (by exact_mod_cast (show 3*y ≤ 2*z by rw [odd h];omega) : (3:ℝ)*y ≤ 2*z)
    rw [Real.log_mul (by norm_num) (by positivity)] at a
    linarith only [e,a]
  next h =>
    rw [show (2:ℝ)*z = y by exact_mod_cast even h] at e
    linarith only [e]

end ComplementaryArc

open Real Finset Filter

namespace PeakBudget

private lemma alpha_range :
    1 < log 3/log 2 ∧ log 3/log 2 < 2 := by
  have p : 0 < log 2 := Real.log_pos (by norm_num)
  rw [one_lt_div p,div_lt_iff₀ p]
  constructor
  · exact Real.log_lt_log (by norm_num) (by norm_num)
  · have h := Real.log_lt_log (by norm_num : (0:ℝ) < 3) (show (3:ℝ)<2^2 by norm_num)
    rwa [Real.log_pow,Nat.cast_ofNat] at h

private lemma gap (p q : ℕ) (hq : 0 < q) :
    0 < |(q:ℝ)*(log 3/log 2)-p| := by
  apply abs_pos.mpr
  intro eq
  have h := sub_eq_zero.mp eq
  rw [← mul_div_assoc,div_eq_iff (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',
    ← Real.log_pow,← Real.log_pow] at h
  have e : 3^q = (2:ℕ)^p :=
    by exact_mod_cast (Real.log_injOn_pos (by simp) (by simp) h)
  have cop : Nat.Coprime (3^q) (2^p) :=
    ((by decide : Nat.Coprime 3 2).pow_left q).pow_right p
  rw [← e] at cop
  exact (Nat.one_lt_pow hq.ne' (by decide : 1 < 3)).ne' (by simpa using cop)

private lemma choose_block {η : ℝ} (pe : 0 < η) :
    ∃ p q : ℕ, 0 < q ∧ p.Coprime q ∧
      1/(q:ℝ) + |(q:ℝ)*(log 3/log 2)-p| ≤ η := by
  let a := log 3 / log 2
  obtain ⟨lo,hi⟩ : 1 < a ∧ a < 2 := alpha_range
  obtain ⟨N,hn⟩ := exists_nat_one_div_lt (half_pos pe)
  let S := Icc 1 (N+1) ×ˢ Icc 0 (2*(N+1)+1)
  obtain ⟨z,hz,least⟩ := exists_min_image S (fun z => |(z.1:ℝ)*a-z.2|)
    (show S.Nonempty from ⟨(1,0),by simp [S]⟩)
  have h := gap z.2 z.1 (mem_Icc.mp (mem_product.mp hz).1).1
  obtain ⟨n,small⟩ := exists_nat_one_div_lt (lt_min (half_pos pe) (lt_min h one_pos))
  obtain ⟨r,err,_⟩ := Real.exists_rat_abs_sub_le_and_den_le a (Nat.succ_pos n)
  let q := r.den
  have qp : 0 < q := r.den_pos
  have est : |(q:ℝ)*a-r.num| < min (η/2) (min |(z.1:ℝ)*a-z.2| 1) := by
    have eq : |(q:ℝ)*a-r.num| = |a-r| * (q:ℝ) := by
      rw [Rat.cast_def]
      calc
        _ = |(a - (r.num:ℝ)/q)*q| := by rw [sub_mul,div_mul_cancel₀ _ (by positivity),mul_comm a]
        _ = _ := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
    rw [eq]
    apply (mul_le_mul_of_nonneg_right err (Nat.cast_nonneg q)).trans_lt
    rw [div_mul_eq_div_div]
    rw [div_mul_cancel₀ _ (by positivity : (r.den:ℝ) ≠ 0)]
    refine lt_of_le_of_lt ?_ small
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨tiny,nz,u⟩ := lt_min_iff.mp est |>.imp_right lt_min_iff.mp
  have e := abs_lt.mp u
  have ps : 0 ≤ r.num := by
    have t : (1:ℝ) ≤ q := by exact_mod_cast qp
    have w := mul_le_mul_of_nonneg_left lo.le (Nat.cast_nonneg (α:=ℝ) q)
    exact_mod_cast (show (0:ℝ) ≤ r.num by linarith)
  have pn : (r.num.natAbs:ℝ) = r.num := by rw [← Int.cast_natCast,Int.natAbs_of_nonneg ps]
  have qt : N+1 ≤ q := by
    by_contra! qn
    have pu : r.num.natAbs ≤ 2*(N+1)+1 := by
      have k := mul_le_mul_of_nonneg_left hi.le (Nat.cast_nonneg (α:=ℝ) q)
      exact_mod_cast (show (r.num.natAbs:ℝ) ≤ 2*((N:ℝ)+1)+1 by
        linarith [show (q:ℝ) < N+1 by exact_mod_cast qn])
    have m := least (q,r.num.natAbs) (mem_product.mpr
      ⟨mem_Icc.mpr ⟨qp,qn.le⟩,mem_Icc.mpr ⟨Nat.zero_le _,pu⟩⟩)
    exact (not_le.mpr nz) (by simpa only [pn] using m)
  refine ⟨r.num.natAbs,q,qp,r.reduced,?_⟩
  rw [pn]
  have w : 1/(q:ℝ) ≤ 1/((N:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast qt)
  linarith only [w,hn,tiny]

/-- Isolate the excursion above a given level containing a global maximum. -/
private lemma excursion (F : ℕ → ℕ) {A u : ℕ} (ap : 0 < A)
    (a : F 0 ≤ u) (b : F A ≤ u) (c : u < (range A).sup F) :
    ∃ s n e, s < n ∧ n < e ∧ e ≤ A ∧ F n = (range A).sup F ∧ F s ≤ u ∧ F e ≤ u ∧
      ∀ i ∈ Ioo s e, u < F i := by
  obtain ⟨n,hn,eq⟩ := exists_mem_eq_sup (range A) (nonempty_range_iff.mpr ap.ne') F
  have nA := mem_range.mp hn
  have high := c.trans_eq eq
  let S := (Icc 0 n).filter fun i => F i ≤ u
  let E := (Icc n A).filter fun i => F i ≤ u
  have ns : S.Nonempty := ⟨0,by simp [S,a]⟩
  have es : E.Nonempty := ⟨A,by simp [E,b,nA.le]⟩
  obtain ⟨hs,lo⟩ := mem_filter.mp (max'_mem S ns)
  obtain ⟨he,hi⟩ := mem_filter.mp (min'_mem E es)
  have sn := (mem_Icc.mp hs).2.lt_of_ne (by intro h; rw [h] at lo;omega)
  have en := (mem_Icc.mp he).1.lt_of_ne (by intro h; rw [← h] at hi;omega)
  refine ⟨_,n,_,sn,en,(mem_Icc.mp he).2,eq.symm,lo,hi,?_⟩
  intro i h
  obtain ⟨si,ie⟩ := mem_Ioo.mp h
  by_contra! m
  rcases le_total i n with g|g
  · exact (not_le.mpr si) (le_max' S _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le i,g⟩,m⟩))
  · exact (not_le.mpr ie) (min'_le E _ (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨g,ie.le.trans (mem_Icc.mp he).2⟩,m⟩))

/-- The polynomial baseline has negligible log height compared with a large cycle. -/
private lemma polynomial {c δ : ℝ} (cp : 0 < c) (dp : 0 < δ) :
    ∀ᶠ k : ℝ in atTop, ∀ x : ℝ, 0 < x → x ≤ c*k^2 →
      log (k*x)/log 2 ≤ δ*k := by
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (log c / (δ*log 2/2)),
    Real.isLittleO_log_id_atTop.bound (show 0 < δ*log 2/6 by positivity)] with k kp h hk
  intro x xp cap
  rw [Real.norm_eq_abs,id_eq,Real.norm_eq_abs,abs_of_pos kp] at hk
  have a := Real.log_le_log xp cap
  rw [Real.log_mul cp.ne' (by positivity),Real.log_pow,Nat.cast_ofNat] at a
  rw [Real.log_mul kp.ne' xp.ne',div_le_iff₀ lp]
  linarith only [a,(div_le_iff₀ (by positivity)).mp h,(le_abs_self (log k)).trans hk]

private lemma small_defect {x k c d : ℝ} (xp : 0 < x) (kp : 0 < k) 
    (big : c ≤ k*(3*log 2)) (quad : k^2 ≤ c*x)
    (bound : 3*x*log 2*d ≤ k) : d ≤ 1 := by
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have w : k ≤ 3*x*log 2 := by
    apply le_of_mul_le_mul_left _ kp
    linarith only [quad,mul_le_mul_of_nonneg_right big xp.le]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*x*log 2)
  simpa using bound.trans w

private lemma combine {ε q r β x k l u j d z : ℝ}
    (ep : 0 < ε) (bp : 0 < β) (kp : 0 < k) (qp : 0 < q) (lp : 0 ≤ l) (lk : l ≤ k)
    (tune : log 2*r ≤ ε/4)
    (drift : d ≤ 1) (loss : k/10 - β*(ε/4)*k ≤ z)
    (cost : 2*log 2*(q+1)+1+1/β ≤ ε/2*k)
    (mass : 3*x*log 2*d ≤ (1/(2*log 2)+r/2)*(k-l) + q*(1+d)/2 + l/k)
    (rise : z+u+β*j ≤ β*(l+1)+d) :
    6*(log 2)^2*x*d + (k/10+u)/β + j ≤ (1+ε)*k := by
  have pl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have m : 6*(log 2)^2*x*d ≤ (1+ε/4)*(k-l)+2*log 2*(q+1) := by
    have e := mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ 2*log 2)
    rw [mul_add (2*log 2),mul_add (2*log 2),← mul_assoc (2*log 2) (1/(2*log 2)+r/2)] at e
    have simpl : 2*log 2*(1/(2*log 2)+r/2) = 1+log 2*r := by field_simp
    rw [simpl] at e
    linarith only [e,mul_le_mul_of_nonneg_right tune (sub_nonneg.mpr lk),
      mul_le_mul_of_nonneg_left drift (show 0 ≤ log 2*q by positivity),
      mul_le_mul_of_nonneg_left ((div_le_one kp).mpr lk) pl.le]
  have h : (k/10+u)/β+j ≤ l+1+1/β+ε/4*k := by
    rw [← le_sub_iff_add_le, div_le_iff₀ bp]
    have inv : 1/β*β = 1 := div_mul_cancel₀ _ bp.ne'
    linarith only [rise,loss,drift,inv]
  linarith only [m,h,cost,mul_nonneg ep.le lp]

private lemma baseline {k x m : ℕ} {b : ℝ} (pk : 0 < k) (px : 0 < x)
    (hp : 2^k ≤ m^10) (small : log ((k:ℝ)*x)/log 2 ≤ min (1/20) b * k) :
    k*x < m ∧ (k:ℝ)/10-b*k ≤ log ((m:ℝ)/((k:ℝ)*x))/log 2 := by
  have pm : 0 < m := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn] at hp
    have a : 0 < 2^k := by positivity
    norm_num at hp
  have big := Real.log_le_log (by positivity : (0:ℝ) < 2^k)
    (by exact_mod_cast hp : (2:ℝ)^k ≤ (m:ℝ)^10)
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at big
  have pl : 0 < log 2 := Real.log_pos (by norm_num)
  have est : (k:ℝ)/10 ≤ log m/log 2 := (le_div_iff₀ pl).mpr (by linarith)
  have p : 0 < (k:ℝ) := by positivity
  constructor
  · have key := small.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) p.le)
    have strict : log ((k:ℝ)*x)/log 2 < log m/log 2 := by linarith only [p,est,key]
    exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      ((div_lt_div_iff_of_pos_right pl).mp strict)
  · rw [Real.log_div (by positivity) (by positivity),sub_div]
    exact sub_le_sub est (small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) p.le))

end PeakBudget

private theorem shellMass : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let J : ℕ → ℕ → ℕ → Finset ℕ := fun x s e => (Finset.Ico s e).filter (fun i => X i x % 2 = 1); ∀ x A : ℕ, C x A → ∀ s e : ℕ, s ≤ e → e ≤ s + A → ∀ p q : ℕ, 0 < q → Nat.Coprime p q → ∀ m : ℕ, 0 < m → (∀ i ∈ J x s e, m ≤ X i x) → let L : ℝ := ((J x s e).card : ℝ); let b : ℝ := 1 / (2 * Real.log 2) + (1 / (q : ℝ) + |(q : ℝ) * a - (p : ℝ)|) / 2; (∑ i ∈ J x s e, (m : ℝ) / (X i x : ℝ)) ≤ b * L + (q : ℝ) * (1 + D A x) / 2)) := by
  classical
  intro T X O W C a D J x n cycle s e se len p q qp cop m mp lower L b
  let R := fun i => (m:ℝ)/X i x
  have cap (i) (h : i ∈ J x s e) : R i ≤ 1 := by
    have xp := mp.trans_le (lower i h)
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast lower i h)
  let A := L*(1/(q:ℝ) + |(q:ℝ)*a-p|) + q*(1+D n x)
  let B := L/log 2
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  have aux (t : ℝ) (tp : 0 < t) (tu : t ≤ 1) :
      (((J x s e).filter fun i => t ≤ R i).card:ℝ) ≤ A-B*log t := by
    let y := log m/log 2
    let u := -log t/log 2
    have up : 0 ≤ u := div_nonneg (neg_nonneg.mpr (Real.log_nonpos tp.le tu)) lp.le
    have gap := Conjectures.Collatz.RidgeArc x n cycle s e se len p q qp cop y u up
    let h := fun i => log (X i x)/log 2
    change (((J x s e).filter fun i => y ≤ h i ∧ h i ≤ y+u).card:ℝ) ≤
      L*(u + 1/(q:ℝ) + |(q:ℝ)*a-p|) + q*(1+D n x) at gap
    have inc : ((J x s e).filter fun i => t ≤ R i) ⊆
        ((J x s e).filter fun i => y ≤ h i ∧ h i ≤ y+u) := by
      intro i hi
      obtain ⟨mem,w⟩ := mem_filter.mp hi
      have ix := mp.trans_le (lower i mem)
      have xp : 0 < (X i x:ℝ) := by positivity
      have bnd := Real.log_le_log (mul_pos tp xp) ((le_div_iff₀ xp).mp w)
      rw [Real.log_mul tp.ne' xp.ne'] at bnd
      refine mem_filter.mpr ⟨mem,div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) (by exact_mod_cast lower i mem)) lp.le,?_⟩
      unfold h y u
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) lp.le
    refine (show _ ≤ _ from (Nat.cast_le (α:=ℝ)).mpr (card_le_card inc)).trans (gap.trans ?_)
    unfold A B u
    exact le_of_eq (by ring)
  have w := LogTails.integrate _ R cap A B aux (c:=(1:ℝ)/2) (by norm_num) (by norm_num)
  rw [one_div,Real.log_one,Real.log_inv] at w
  refine w.trans (le_of_eq ?_)
  change L * (2:ℝ)⁻¹ + _ = _
  unfold b A B
  field_simp
  ring

private theorem wingBudget : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let Btm : ℕ → ℕ → Prop := fun x A => C x A ∧ ∀ i < A, x ≤ X i x; let J : ℕ → ℕ → ℕ → Finset ℕ := fun x s e => (Finset.Ico s e).filter (fun i => X i x % 2 = 1); let M : ℕ → ℕ → ℕ := fun A x => (Finset.range A).sup (fun i => X i x); let Wing : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun x A R s n e => s < n ∧ n < e ∧ e ≤ A ∧ X n x = M A x ∧ X s x ≤ R * x ∧ X e x ≤ R * x ∧ (∀ i ∈ Finset.Ioo s e, R * x < X i x); let U : ℕ → ℕ → ℕ → ℕ := fun x s n => ((Finset.Ico s n).filter (fun i => X i x % 2 = 0)).card; ∀ x A R s n e : ℕ, Btm x A → 0 < R → Wing x A R s n e → ∀ p q : ℕ, 0 < q → Nat.Coprime p q → let b : ℝ := 1 / (2 * Real.log 2) + (1 / (q : ℝ) + |(q : ℝ) * a - (p : ℝ)|) / 2; let k : ℝ := (W A x : ℝ); let l : ℝ := (((J x (s + 1) e).card) : ℝ); 3 * (x : ℝ) * Real.log 2 * D A x ≤ b * (k - l) + (q : ℝ) * (1 + D A x) / 2 + l / (R : ℝ) ∧ Real.log ((M A x : ℝ) / ((R : ℝ) * (x : ℝ))) / Real.log 2 + (U x s n : ℝ) + (a - 1) * ((J x n e).card : ℝ) ≤ (a - 1) * (l + 1) + D A x)) := by
  classical
  intro T X O W C a D Btm J M Wing U x A R s n e BT rp wing p q qp cop b k l
  obtain ⟨sn,ne,ea,mx,low,_,above⟩ := wing
  obtain ⟨cyc,bt⟩ := BT
  obtain ⟨xp,ap,ret,_⟩ := id cyc
  let Y := fun i => X i x
  have start : Y 0 = x := rfl
  have nextY (i) : Y (i+1) = T (Y i) := rfl
  have per (i) : Y (A+i) = Y i := by
    induction i with
    | zero => exact ret
    | succ i ih => rw [← Nat.add_assoc,nextY,nextY i,ih]
  have floorY (i) (hi : i < A + (s+1)) : x ≤ Y i := by
    by_cases h : i < A
    · exact bt i h
    rw [show i = A+(i-A) by omega,per]
    exact bt _ (by omega)
  have py (i) : 0 < Y i := by
    induction i with
    | zero => exact xp
    | succ i ih =>
      rw [nextY]
      unfold T
      split <;> omega
  have zero : J x 0 A = O A x := by simp [J,O]
  have total (u v) (uv : u ≤ v) (va : v ≤ A+u) :
      (J x u v).card + (J x v (A+u)).card = W A x := by
    change _ = (O A x).card
    rw [← zero]
    exact ComplementaryArc.count uv va per
  have log2 : 0 < log 2 := Real.log_pos (by norm_num)
  constructor
  · obtain ⟨_,_,harm⟩ := Conjectures.Collatz.PeakHarmonic x A xp ap ret
    have split := ComplementaryArc.split (u:=s+1) (v:=e) (by omega) (by omega)
      per (fun y => (x:ℝ)/y)
    change (∑ i ∈ J x (s+1) e, (x:ℝ)/Y i) +
      (∑ i ∈ J x e (A+(s+1)), (x:ℝ)/Y i) = ∑ i ∈ J x 0 A, (x:ℝ)/Y i at split
    have cap := shellMass x A cyc e (A+(s+1)) (by omega)
      (by omega) p q qp cop x xp (fun i hi => floorY i (mem_Ico.mp (mem_filter.mp hi).1).2)
    have number : ((J x e (A+(s+1))).card:ℝ) = k-l := by
      rw [eq_sub_iff_add_eq,add_comm]
      unfold k l
      exact_mod_cast total (s+1) e (by omega) (by omega)
    change (∑ i ∈ J x e (A+(s+1)), (x:ℝ)/Y i) ≤
      b*((J x e (A+(s+1))).card:ℝ) + q*(1+D A x)/2 at cap
    rw [number] at cap
    have short : (∑ i ∈ J x (s+1) e, (x:ℝ)/Y i) ≤ l/R := by
      calc
        _ ≤ ∑ _i ∈ J x (s+1) e, (1:ℝ)/R := by
          apply sum_le_sum
          intro i hi
          obtain ⟨a1,a2⟩ := mem_Ico.mp (mem_filter.mp hi).1
          have h := above i (mem_Ioo.mpr ⟨by omega,a2⟩)
          rw [div_le_div_iff₀ (by exact_mod_cast py i) (by positivity),one_mul,mul_comm]
          exact_mod_cast h.le
        _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold l; ring
    have harm' := mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) x)
    change (x:ℝ)*(D A x * log 2) ≤ (x:ℝ)*((∑ i ∈ O A x, 1/(Y i:ℝ))/3) at harm'
    rw [← zero,← mul_div_assoc,Finset.mul_sum] at harm'
    simp only [← mul_div_assoc,mul_one] at harm'
    linarith only [harm',short,cap,split]
  · let h := fun i => log (Y i)/log 2
    have step (i) : (if Y i % 2 = 1 then a else 0) - 1 ≤ h (i+1) - h i := by
      refine ComplementaryArc.height_step (Y i) (Y (i+1)) (py i) (py (i+1)) ?_ ?_
      · intro o
        rw [nextY]
        unfold T
        split <;> omega
      · intro v
        rw [nextY]
        unfold T
        split <;> omega
    have rise := ComplementaryArc.rise per (h:=h) (by intro i; simp [h,per]) step sn.le
      (by omega)
    change h n - h s ≤ a*((J x s n).card:ℝ) - ((n:ℝ)-s) +
      ((A:ℝ)-a*(J x 0 A).card) at rise
    rw [zero] at rise
    have rel : (U x s n:ℝ) + (J x s n).card = (n:ℝ)-s := by
      have q1 := card_filter_add_card_filter_not (s:=Ico s n) (fun i => X i x % 2 = 1)
      have f : ((Ico s n).filter fun i => ¬ X i x % 2 = 1) =
          ((Ico s n).filter fun i => X i x % 2 = 0) := by
        apply filter_congr
        intro i _
        omega
      rw [f,Nat.card_Ico] at q1
      rw [add_comm,← Nat.cast_sub sn.le]
      exact_mod_cast q1
    have link : ((J x s n).card:ℝ)+(J x n e).card ≤ l+1 := by
      have c1 : (J x s n).card + (J x n e).card = (J x s e).card :=
        ComplementaryArc.join (Y:=Y) sn.le ne.le
      have c2 : (J x s (s+1)).card + (J x (s+1) e).card = (J x s e).card :=
        ComplementaryArc.join (Y:=Y) (u:=s) (v:=s+1) (w:=e) (by omega) (by omega)
      have c3 : (J x s (s+1)).card ≤ 1 := by
        exact (card_filter_le _ _).trans (by simp)
      unfold l
      exact_mod_cast (show (J x s n).card+(J x n e).card ≤ (J x (s+1) e).card+1 by omega)
    have larg : 0 ≤ a-1 := sub_nonneg.mpr ((one_le_div log2).mpr
      (Real.log_le_log (by norm_num) (by norm_num)))
    have cut : log ((M A x:ℝ)/((R:ℝ)*x)) / log 2 ≤ h n - h s := by
      change Y n = M A x at mx
      have compare := Real.log_le_log (by exact_mod_cast py s : 0 < (Y s:ℝ))
        (show (Y s:ℝ) ≤ (R:ℝ)*x by exact_mod_cast low)
      unfold h
      rw [← mx,Real.log_div (by exact_mod_cast (py n).ne') (by positivity),← sub_div]
      exact div_le_div_of_nonneg_right (sub_le_sub_left compare _) log2.le
    change _ ≤ _ + ((A:ℝ)-a*(O A x).card)
    linarith only [cut,rel,rise,mul_le_mul_of_nonneg_left link larg]

theorem Conjectures.Collatz.RidgeSquare : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let Btm : ℕ → ℕ → Prop := fun x A => C x A ∧ ∀ i < A, x ≤ X i x; let J : ℕ → ℕ → ℕ → Finset ℕ := fun x s e => (Finset.Ico s e).filter (fun i => X i x % 2 = 1); let M : ℕ → ℕ → ℕ := fun A x => (Finset.range A).sup (fun i => X i x); let Wing : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun x A R s n e => s < n ∧ n < e ∧ e ≤ A ∧ X n x = M A x ∧ X s x ≤ R * x ∧ X e x ≤ R * x ∧ (∀ i ∈ Finset.Ioo s e, R * x < X i x); let U : ℕ → ℕ → ℕ → ℕ := fun x s n => ((Finset.Ico s n).filter (fun i => X i x % 2 = 0)).card; ∀ c : ℕ, 0 < c → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x A : ℕ, Btm x A → N < W A x → W A x ^ 2 ≤ c * x → x ≤ c * W A x ^ 2 → 2 ^ (W A x) ≤ M A x ^ 10 → ∃ s n e : ℕ, Wing x A (W A x) s n e ∧ 6 * (Real.log 2) ^ 2 * (x : ℝ) * D A x + ((W A x : ℝ) / 10 + (U x s n : ℝ)) / (a - 1) + ((J x n e).card : ℝ) ≤ (1 + ε) * (W A x : ℝ))) := by
  classical
  intro T X O W C a D Btm J M Wing U c cp ε ep
  have pl : 0 < log 2 := Real.log_pos (by norm_num)
  let β := a-1
  have bp : 0 < β := sub_pos.mpr PeakBudget.alpha_range.1
  obtain ⟨p,q,qp,cop,err⟩ := PeakBudget.choose_block (by positivity : 0 < ε/4/log 2)
  let r := 1/(q:ℝ) + |(q:ℝ)*a-p|
  let P := 2*log 2*(q+1)+1+1/β
  have tune : log 2*r ≤ ε/4 := (mul_comm _ r).le.trans ((le_div_iff₀ pl).mp err)
  have gl : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have bound := PeakBudget.polynomial (by positivity : 0 < (c:ℝ))
    (by positivity : 0 < min (1/20) (β*(ε/4)))
  obtain ⟨N,good⟩ := eventually_atTop.1 ((gl.eventually bound).and
    ((gl.eventually (eventually_ge_atTop ((c:ℝ)/(3*log 2)))).and
      (gl.eventually (eventually_ge_atTop (P/(ε/2))))))
  refine ⟨N,?_⟩
  intro x A cycle many quad cap high
  let k := W A x
  have kp : 0 < k := Nat.zero_lt_of_lt many
  have xp := cycle.1.1
  have ap := cycle.1.2.1
  have ret := cycle.1.2.2.1
  obtain ⟨small,big,cost⟩ := good k many.le
  obtain ⟨ab,lost⟩ := PeakBudget.baseline kp xp high
    (small x (by positivity) (by exact_mod_cast cap))
  obtain ⟨s,n,e,wing⟩ := PeakBudget.excursion (fun i => X i x) ap
    (show X 0 x ≤ k*x from Nat.le_mul_of_pos_left x kp) (by rw [ret]; exact Nat.le_mul_of_pos_left _ kp) ab
  refine ⟨s,n,e,wing,?_⟩
  obtain ⟨mass,rise⟩ := wingBudget x A k s n e cycle kp wing p q qp cop
  have inc : J x (s+1) e ⊆ O A x := by
    intro i hi
    obtain ⟨a1,a2⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_Ico.mp a1).2.trans_le wing.2.2.1), a2⟩
  have smallD : D A x ≤ 1 := by
    refine PeakBudget.small_defect (k:=(k:ℝ)) (c:=(c:ℝ)) (x:=(x:ℝ))
      (by positivity) (by positivity) ((div_le_iff₀ (by positivity)).mp big) (by exact_mod_cast quad) ?_
    obtain ⟨_,_,harm⟩ := Conjectures.Collatz.PeakHarmonic x A xp ap ret
    have rsum : (x:ℝ)*(∑ i ∈ O A x, 1/(X i x:ℝ)) ≤ k := by
      rw [mul_sum]
      calc
        _ ≤ ∑ _i ∈ O A x, (1:ℝ) := by
          apply sum_le_sum
          intro i hi
          have z := cycle.2 i (mem_range.mp (mem_filter.mp hi).1)
          rw [← mul_div_assoc,mul_one,div_le_one (by exact_mod_cast xp.trans_le z)]
          exact_mod_cast z
        _ = k := by simp [k,W]
    change D A x * log 2 ≤ (∑ i ∈ O A x, 1/(X i x:ℝ))/3 at harm
    linarith only [rsum,mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) x)]
  have w : P ≤ ε/2*(k:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp cost
  exact PeakBudget.combine ep bp (by exact_mod_cast kp) (by exact_mod_cast qp)
    (by positivity) (by exact_mod_cast card_le_card inc) tune smallD lost w mass rise
