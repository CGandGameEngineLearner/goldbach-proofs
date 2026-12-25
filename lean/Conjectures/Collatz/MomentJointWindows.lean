import Mathlib

/- Extension of the Goldbach scalar twisted window test.
The finite-sum estimates here adapt my earlier proof of L-collatz-moment-twisted-test.
https://github.com/Esythium/goldbach-proofs/blob/1111e0b363983abfc60521ec23672f7bb58d5216/lean/Conjectures/Collatz/MomentTwistedTest.lean
The limit argument retains a full vector under nonnegative matrix transfer.
The reverse direction realizes the same delayed data at every time. -/

open Finset Filter
open scoped Topology

namespace JointWindows

private noncomputable def mass (ρ : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, ρ^i * f i

private lemma extend {ρ : ℝ} (p : 0 ≤ ρ) {f : ℕ → ℝ} (nn : ∀ i, 0 ≤ f i) :
    Monotone (fun n => mass ρ n f) := by
  intro n m hm
  exact sum_le_sum_of_subset_of_nonneg (range_mono hm)
    (fun i _ _ => mul_nonneg (pow_nonneg p _) (nn i))

/-- At arbitrarily high mass the last term is a negligible fraction.
Only finite sums enter this selection argument. -/
private lemma select {L ρ ε : ℝ} {C : ℕ → ℝ}
    (pL : 0 < L) (p : 0 < ρ) (inv : ρ*L = 1) (e : 0 < ε)
    (low : ∀ n, L^n ≤ C n)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (lim : Tendsto (fun n : ℕ => Real.log (C (f n)) / (f n : ℝ)) atTop (𝓝 (Real.log L))) :
    ∃ n : ℕ, 1 ≤ ε * mass ρ (n+1) C ∧ ρ^n * C n ≤ ε * mass ρ (n+1) C := by
  have cp (i) := (pow_pos pL i).trans_le (low i)
  have many (n : ℕ) : (n:ℝ) ≤ mass ρ n C := by
    calc
      _ = ∑ _i ∈ range n, (1:ℝ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => by
        simpa only [← mul_pow,inv,one_pow] using mul_le_mul_of_nonneg_left (low i) (pow_nonneg p.le i)
  obtain ⟨N,hn⟩ := exists_nat_gt (1/ε)
  have enough (i : ℕ) (h : N ≤ i) : 1 ≤ ε * mass ρ i C := by
    rw [mul_comm, ← div_le_iff₀ e]
    exact hn.le.trans ((Nat.cast_le.mpr h).trans (many i))
  have asc := extend p.le (fun i => (cp i).le)
  by_contra! bad
  have ratio (i) (h : N ≤ i) : ε * mass ρ i C ≤ ρ^i * C i :=
    (mul_le_mul_of_nonneg_left (asc (Nat.le_succ _)) e.le).trans
      (bad i (enough _ (by omega))).le
  have grow (i : ℕ) (h : N ≤ i) :
      (1+ε)^i / (1+ε)^N ≤ ε * mass ρ i C := by
    induction i,h using Nat.le_induction with
    | base => rw [div_self (by positivity)]; exact enough _ le_rfl
    | succ i hi ih =>
      rw [pow_succ, mul_div_right_comm]
      have m : mass ρ (i+1) C = mass ρ i C + ρ^i * C i := sum_range_succ _ _
      rw [m]
      linarith only [mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+ε),
        mul_le_mul_of_nonneg_left (ratio i hi) e.le]
  have log0 : Real.log L + Real.log ρ = 0 := by
    rw [← Real.log_mul pL.ne' p.ne', mul_comm,inv,Real.log_one]
  have gap := (lim.add_const (Real.log ρ)).eventually_lt
    ((tendsto_const_nhds (x := Real.log (1+ε))).sub
      ((tendsto_const_div_atTop_nhds_zero_nat (Real.log ((1+ε)^N))).comp hf.tendsto_atTop))
    (by linarith only [log0,Real.log_pos (show 1 < 1+ε by linarith)])
  obtain ⟨j,hj,nj,lt⟩ := ((eventually_ge_atTop N).and ((eventually_gt_atTop 0).and gap)).exists
  let i := f j
  have hi : N ≤ i := hj.trans (hf.id_le j)
  have ni : 0 < i := nj.trans_le (hf.id_le j)
  change Real.log (C i) / (i:ℝ) + Real.log ρ < Real.log (1+ε) - Real.log ((1+ε)^N) / (i:ℝ) at lt
  have b := Real.log_le_log (by positivity) ((grow i hi).trans (ratio i hi))
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_mul (by positivity) (cp i).ne',
    Real.log_pow] at b
  have d := mul_lt_mul_of_pos_right lt (by exact_mod_cast ni : 0 < (i:ℝ))
  simp only [add_mul,sub_mul,div_mul_cancel₀ _ (by positivity : (i:ℝ) ≠ 0)] at d
  simp only [Real.log_pow] at b d
  linarith only [b,d]

private lemma shift {ρ : ℝ} {f g : ℕ → ℝ} (h n : ℕ) (p : 0 ≤ ρ)
    (nn : ∀ i, 0 ≤ f i) (step : ∀ i, f (i+h) ≤ g i) :
    mass ρ n f ≤ mass ρ h f + ρ^h * mass ρ n g := by
  refine (extend p nn (show n ≤ h+n by omega)).trans ?_
  dsimp [mass]
  rw [sum_range_add, mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro i _
  rw [pow_add,mul_assoc,Nat.add_comm h i]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (step i) (pow_nonneg p _))
    (pow_nonneg p _)

private noncomputable def diff (C : ℕ → ℝ) : ℕ → ℝ
  | 0 => C 0
  | i+1 => C (i+1) - C i

private lemma summation (ρ : ℝ) (n : ℕ) (C : ℕ → ℝ) :
    mass ρ (n+1) (diff C) = (1-ρ)*mass ρ (n+1) C + ρ*(ρ^n*C n) := by
  have s : mass ρ (n+1) (diff C) = mass ρ (n+1) C - ρ*mass ρ n C := by
    unfold mass
    rw [sum_range_succ',sum_range_succ' (fun i => ρ^i*C i),mul_sum]
    simp only [diff,mul_sub,sum_sub_distrib]
    simp_rw [pow_succ' ρ, mul_assoc]
    ring
  rw [s, show mass ρ (n+1) C = mass ρ n C + ρ^n*C n from sum_range_succ _ _]
  ring

private lemma steps {ρ : ℝ} {X U' D T : ℕ → ℝ} (n : ℕ) (p : 0 ≤ ρ) (up : ∀ i, 0 ≤ U' i) (dp : ∀ i, 0 ≤ D i) (tp : ∀ i, 0 ≤ T i)
    (z : X 0 ≤ Real.sqrt (D 0 * T 0))
    (rec : ∀ i, X (i+1) ≤ U' i + Real.sqrt (D (i+1)*T (i+1))) :
    mass ρ (n+1) X ≤ ρ * mass ρ (n+1) U' +
      Real.sqrt (mass ρ (n+1) D * mass ρ (n+1) T) := by
  let U := fun i => Real.sqrt (D i * T i)
  have aux : mass ρ (n+1) X ≤ ρ*mass ρ n U' + mass ρ (n+1) U := by
    unfold mass
    rw [sum_range_succ', sum_range_succ' (fun i => ρ^i*U i),← add_assoc,
      mul_sum, ← sum_add_distrib]
    refine add_le_add (sum_le_sum fun i _ => ?_) ?_
    · exact (mul_le_mul_of_nonneg_left (rec i) (pow_nonneg p (i+1))).trans_eq (by
        dsimp [U];rw [pow_succ];ring)
    · simpa only [pow_zero,one_mul] using z
  have sq : mass ρ (n+1) U ≤ Real.sqrt (mass ρ (n+1) D * mass ρ (n+1) T) := by
    have d (i : ℕ) := mul_nonneg (pow_nonneg p i) (dp i)
    have t (i : ℕ) := mul_nonneg (pow_nonneg p i) (tp i)
    have b := Real.sum_sqrt_mul_sqrt_le (range (n+1)) d t
    rw [Real.sqrt_mul (show 0 ≤ mass ρ (n+1) D from sum_nonneg fun i _ => d i)]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) b
    intro i _
    change ρ^i * Real.sqrt (D i*T i) = _
    rw [← Real.sqrt_mul (d i), mul_mul_mul_comm,Real.sqrt_mul (mul_self_nonneg _),
      Real.sqrt_mul_self (pow_nonneg p i)]
  have ms := mul_le_mul_of_nonneg_left (extend p up (Nat.le_succ n)) p
  linarith only [aux,sq,ms]

private lemma positive {f : ℕ → ℝ} {ρ : ℝ} (n : ℕ) (p : 0 ≤ ρ)
    (nn : ∀ i, 0 ≤ f i) : 0 ≤ mass ρ n f :=
  sum_nonneg fun i _ => mul_nonneg (pow_nonneg p _) (nn i)

private lemma weighted_sum {m : ℕ} (W : Fin m → ℝ) (H : Fin m → ℕ → ℝ)
    (ρ : ℝ) (n : ℕ) :
    mass ρ n (fun s => ∑ k, W k * H k s) = ∑ k, W k * mass ρ n (H k) := by
  simp only [mass,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- Satisfy every row using the same limiting profile. -/
private lemma limit_profile {m b : ℕ} (Q : Fin m → Fin m → ℝ) (W : Fin b → Fin m → ℝ)
    (ρ D : ℝ) (B P : Fin m → ℝ) (Y R : Fin b → ℝ)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ v : Fin m → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧
      (∀ i, v i ≤ ρ * (∑ k, Q i k * v k) + Real.sqrt ((D+ε) * (ε*P i+B i))) ∧
      ∀ u, D ≤ ε*Y u + R u * (∑ k, W u k * v k)) :
    ∃ v : Fin m → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧
      (∀ i, v i ≤ ρ * (∑ k, Q i k * v k) + Real.sqrt (D*B i)) ∧
      ∀ u, D ≤ R u * (∑ k, W u k * v k) := by
  let eps := fun n : ℕ => (1:ℝ) / (n+1)
  choose v bd upper lower using
    fun n : ℕ => approx (eps n) (by unfold eps;positivity)
  have mem (n) : v n ∈ Set.Icc (0 : Fin m → ℝ) 1 :=
    ⟨fun i => (bd n i).1,fun i => (bd n i).2⟩
  obtain ⟨w,hw,φ,hφ,cv⟩ := isCompact_Icc.tendsto_subseq mem
  have ce : Tendsto (eps ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have p := ce.prodMk_nhds cv
  refine ⟨w,fun i => ⟨hw.1 i,hw.2 i⟩,?_,?_⟩
  · intro i
    let f := fun x : ℝ × (Fin m → ℝ) => ρ * (∑ k, Q i k * x.2 k) +
      Real.sqrt ((D+x.1)*(x.1*P i+B i))
    have cf : Continuous f := by unfold f;fun_prop
    have h := le_of_tendsto_of_tendsto' (tendsto_pi_nhds.mp cv i)
      ((cf.tendsto _).comp p) (fun n => upper (φ n) i)
    simpa [f] using h
  · intro u
    let f := fun x : ℝ × (Fin m → ℝ) => x.1*Y u + R u * (∑ k, W u k * x.2 k)
    have cf : Continuous f := by unfold f;fun_prop
    have h := ge_of_tendsto' ((cf.tendsto _).comp p) (fun n => lower (φ n) u)
    simpa [f] using h


end JointWindows

open JointWindows

theorem Conjectures.Collatz.MomentJointWindows : (by
  classical
  exact ∀ (m b : ℕ) (L : ℝ) (Q : Fin m → Fin m → ℝ)
      (l : Fin m → ℕ) (A : Fin m → ℝ) (h : Fin b → ℕ) (W : Fin b → Fin m → ℝ),
    1 < L → (∀ i k, 0 ≤ Q i k) → (∀ i, 0 < l i ∧ 0 ≤ A i) →
    (∀ u, 0 < h u) → (∀ u k, 0 ≤ W u k) →
    let ρ := 1 / L
    let D := 1 - ρ
    ((∃ (C : ℕ → ℝ) (H T : Fin m → ℕ → ℝ),
      C 0 = 1 ∧ Monotone C ∧ (∀ n, L^n ≤ C n) ∧
      (∃ f : ℕ → ℕ, StrictMono f ∧ Filter.Tendsto
        (fun n => Real.log (C (f n)) / (f n : ℝ)) Filter.atTop (nhds (Real.log L))) ∧
      (∀ i, H i 0 = 1 ∧ T i 0 = 1 ∧ T i (l i) = A i) ∧
      (∀ i s, 0 ≤ H i s ∧ H i s ≤ C s ∧ 0 ≤ T i s) ∧
      (∀ i s, H i (s+1) ≤ (∑ k, Q i k * H k s) +
        Real.sqrt ((C (s+1) - C s) * T i (s+1))) ∧
      (∀ i s, T i (s + l i) ≤ C s * A i) ∧
      (∀ u s, C (s + h u) - C (s + h u - 1) ≤ ∑ k, W u k * H k s)) ↔
    (∃ v : Fin m → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧
      (∀ i, v i ≤ ρ * (∑ k, Q i k * v k) + Real.sqrt (D * ρ^(l i) * A i)) ∧
      (∀ u, D ≤ ρ^(h u) * ∑ k, W u k * v k)))) := by
  intro m b L Q l A h W one qnn ca hh wnn ρ D
  have pL : 0 < L := by linarith
  have rp : 0 < ρ := by unfold ρ; positivity
  have inv : ρ*L = 1 := one_div_mul_cancel pL.ne'
  have r1 : ρ < 1 := (div_lt_one pL).mpr one
  constructor
  · rintro ⟨C,H,T,z,mono,low,⟨seq,hseq,lim⟩,init,bd,rec,tail,goal⟩
    have dp (i : ℕ) : 0 ≤ diff C i := by
      cases i with
      | zero => simp [diff,z]
      | succ i => exact sub_nonneg.mpr (mono (Nat.le_succ _))
    simp only [mul_assoc D]
    refine limit_profile Q W ρ D (fun i => ρ^(l i)*A i) (fun i => mass ρ (l i) (T i))
      (fun u => mass ρ (h u) (diff C)) (fun u => ρ^(h u)) ?_
    intro ε pe
    obtain ⟨n,big,last⟩ := JointWindows.select pL rp inv pe low seq hseq lim
    let Z := mass ρ (n+1) C
    have pz : 0 < Z := pos_of_mul_pos_right (zero_lt_one.trans_le big) pe.le
    -- The normalization and the selected endpoints are shared by all rows.
    let v := fun i => mass ρ (n+1) (H i) / Z
    have hit (i) : mass ρ (n+1) (H i) = v i * Z := (div_mul_cancel₀ _ pz.ne').symm
    have linear (B : Fin m → ℝ) :
        mass ρ (n+1) (fun s => ∑ k, B k * H k s) = (∑ k, B k * v k) * Z := by
      rw [weighted_sum,sum_mul]
      exact sum_congr rfl fun i _ => by rw [hit,mul_assoc]
    have cut {g : ℕ → ℝ} (i) (t : ∀ j, 0 ≤ g j) :
        mass ρ i g ≤ ε * mass ρ i g * Z := by
      rw [mul_right_comm]
      exact le_mul_of_one_le_left (positive _ rp.le t) big
    have u : mass ρ (n+1) (diff C) ≤ (D+ε) * Z := by
      rw [summation,add_mul]
      apply add_le_add le_rfl
      exact (mul_le_of_le_one_left (mul_nonneg (pow_nonneg rp.le _)
        ((pow_pos pL n).le.trans (low n))) r1.le).trans last
    refine ⟨v,?_,?_,?_⟩
    · intro i
      exact ⟨div_nonneg (positive _ rp.le (fun s => (bd i s).1)) pz.le,
        (div_le_one pz).mpr (sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (bd i s).2.1 (pow_nonneg rp.le _))⟩
    · intro i
      have tp (s) := (bd i s).2.2
      have t := shift (l i) (n+1) rp.le tp (tail i)
      have e : mass ρ (n+1) (fun s => C s * A i) = A i * Z := by
        unfold Z mass
        rw [mul_sum]
        exact sum_congr rfl fun s _ => by ring
      rw [e] at t
      have w : mass ρ (n+1) (T i) ≤ (ε * mass ρ (l i) (T i) + ρ^(l i) * A i) * Z := by
        rw [add_mul,mul_assoc (ρ^(l i))]
        exact t.trans (add_le_add (cut _ tp) le_rfl)
      have bound := steps n rp.le (fun s => sum_nonneg fun k _ =>
        mul_nonneg (qnn i k) (bd k s).1) dp tp
        (show H i 0 ≤ Real.sqrt (diff C 0 * T i 0) by simp [diff,z,(init i).1,(init i).2]) (rec i)
      rw [hit,linear] at bound
      apply le_of_mul_le_mul_right _ pz
      refine bound.trans ?_
      rw [add_mul,mul_assoc ρ]
      refine add_le_add le_rfl ?_
      have a := Real.sqrt_le_sqrt (mul_le_mul u w (positive _ rp.le tp)
        ((positive _ rp.le dp).trans u))
      rwa [mul_mul_mul_comm (D+ε) Z _ Z, Real.sqrt_mul' _ (mul_self_nonneg _),
        Real.sqrt_mul_self pz.le] at a
    · intro j
      have d (i) : diff C (i+h j) ≤ ∑ k, W j k * H k i := by
        have p := hh j
        rw [show i+h j = i+h j-1+1 by omega, diff, Nat.sub_add_cancel (by omega)]
        exact goal j i
      have a := shift (h j) (n+1) rp.le dp d
      rw [linear] at a
      apply le_of_mul_le_mul_right _ pz
      have lower : D*Z ≤ mass ρ (n+1) (diff C) := by
        rw [summation]
        exact le_add_of_nonneg_right (mul_nonneg rp.le (mul_nonneg (pow_nonneg rp.le _)
          ((pow_pos pL n).le.trans (low n))))
      rw [add_mul,mul_assoc (ρ^(h j))]
      exact lower.trans (a.trans (add_le_add (cut _ dp) le_rfl))
  · rintro ⟨v,hv,upper,lower⟩
    -- The static mode values give exact exponential witnesses after time zero.
    -- At time zero the initial value one dominates every coordinate of v.
    let C := fun s : ℕ => L^s
    let H := fun (i : Fin m) (s : ℕ) => if s = 0 then 1 else v i * C s
    let T := fun (i : Fin m) (s : ℕ) => if s = 0 then 1 else (ρ^(l i)*A i) * C s
    have cp (s) : 0 < C s := pow_pos pL s
    have shift (i s : ℕ) : ρ^i * C (s+i) = C s := by
      unfold C
      rw [pow_add,mul_left_comm,← mul_pow,inv,one_pow,mul_one]
    have dec (s) : C (s+1) - C s = D * C (s+1) := by
      have w := shift 1 s
      rw [pow_one] at w
      unfold D
      rw [sub_mul,one_mul,w]
    have force (B : Fin m → ℝ) (pos : ∀ i, 0 ≤ B i) (s : ℕ) :
        (∑ k, B k * v k)*C s ≤ ∑ k, B k * H k s := by
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pos i)
      by_cases hs : s = 0
      · subst s;simpa [H,C] using (hv i).2
      · simp [H,hs]
    have cost (i s) : T i (s+l i) = C s * A i := by
      have p := (ca i).1
      rw [show T i (s+l i) = (ρ^(l i)*A i)*C (s+l i) by
        simp only [T,ite_eq_right (show s+l i ≠ 0 by omega)],mul_right_comm,shift]
    refine ⟨C,H,T,pow_zero _,pow_right_mono₀ one.le,(fun n => le_rfl),
      ⟨id,strictMono_id,?_⟩,?_,?_,?_,fun i s => (cost i s).le,?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      change Real.log L = Real.log (L^n)/(n:ℝ)
      rw [Real.log_pow,mul_comm,mul_div_cancel_right₀ _ (by positivity)]
    · intro i
      refine ⟨by simp [H],by simp [T],?_⟩
      simpa [C] using cost i 0
    · intro i s
      by_cases hs : s = 0
      · subst s;simp [H,T,C]
      simp only [H,T,ite_eq_right hs]
      exact ⟨mul_nonneg (hv i).1 (cp _).le,
        mul_le_of_le_one_left (cp _).le (hv i).2,
        mul_nonneg (mul_nonneg (pow_nonneg rp.le _) (ca i).2) (cp _).le⟩
    · intro i s
      have f := mul_le_mul_of_nonneg_right (upper i) (cp (s+1)).le
      have id : ρ * C (s+1) = C s := by simpa using shift 1 s
      rw [add_mul,mul_right_comm ρ,id,mul_comm (C s),mul_assoc D] at f
      rw [dec,show T i (s+1) = (ρ^(l i)*A i) * C (s+1) by simp [T],
        mul_mul_mul_comm D _ (ρ^(l i)*A i),Real.sqrt_mul' _ (mul_self_nonneg _),
        Real.sqrt_mul_self (cp _).le]
      exact f.trans (add_le_add (force _ (qnn i) s) le_rfl)
    · intro u s
      have p := hh u
      have e : C (s+h u) - C (s+h u - 1) = D * C (s+h u) := by
        simpa only [Nat.sub_add_cancel (show 1 ≤ s+h u by omega)] using dec (s+h u-1)
      rw [e]
      refine (mul_le_mul_of_nonneg_right (lower u) (cp _).le).trans ?_
      rw [mul_right_comm,shift,mul_comm]
      exact force _ (wnn u) s
