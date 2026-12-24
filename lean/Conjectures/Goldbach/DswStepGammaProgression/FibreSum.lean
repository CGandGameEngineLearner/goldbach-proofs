import Conjectures.Goldbach.DswStepGammaProgression.Witt

noncomputable section
open Finset Equiv GammaDwork GammaProg.RH Function Filter
open scoped Classical Topology
namespace GammaProg.Orbit
open Joint Interior
variable {p b l k d j n D : ℕ} [Fact p.Prime] {x : Bar p}

lemma PeriodicSum.minus (T U : ℕ → ℤ) (h : PeriodicSum T) (g : PeriodicSum U) :
    PeriodicSum (fun n => T n - U n) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := g
  refine ⟨fun i => u i - v i,?_⟩
  intro n hn
  simp only [mul_sub,sum_sub_distrib,hu n hn,hv n hn]

lemma constant (a : ℤ) : PeriodicSum (fun _ => a) :=
  ((PeriodicSum.pulse_ok 1).mult a).congr (by intro i _;simp [PeriodicSum.pulse])

def filterWeight (Q l n : ℕ) (x : Bar p) : ℤ :=
  (if x ^ ((Q^n-1)/l) = 1 then (l:ℤ) else 0) - 1

lemma fixed_period {Q : ℕ} (hQ : 1 < Q) (hx : x^Q = x) (h0 : x ≠ 0) :
    x^(Q-1) = 1 := by
  apply mul_right_cancel₀ h0
  rw [← pow_succ,Nat.sub_add_cancel hQ.le,hx,one_mul]

lemma lift_period {Q : ℕ} (h : x^Q = x) (n : ℕ) : x^(Q^n) = x := by
  induction n with
  | zero => simp
  | succ i ih => rw [pow_succ,pow_mul,ih,h]

lemma weight_fixed {Q : ℕ} (hQ : 1 < Q) (h0 : x ≠ 0) (hx : x^Q = x)
    (hl : l.Prime) (hd : l ∣ Q-1) :
    PeriodicSum (fun n => filterWeight Q l n x) := by
  let y := x^((Q-1)/l)
  have hy : y^l = 1 := by
    rw [show y = _ from rfl,← pow_mul,Nat.div_mul_cancel hd]
    exact fixed_period hQ hx h0
  have he (n : ℕ) : x^((Q^n-1)/l) = y^n := by
    have hv (n : ℕ) : (Q^n-1)/l = Family.turns Q ((Q-1)/l) n := by
      rw [Avoid.order Q l hQ hd n,Nat.mul_div_cancel_left _ hl.pos]
    rw [hv]
    induction n with
    | zero => simp [Family.turns]
    | succ n ih =>
      unfold Family.turns at *
      rw [sum_range_succ,pow_add,ih,pow_mul,lift_period hx,pow_succ]
  apply PeriodicSum.minus _ _ _ (constant 1)
  by_cases ht : y = 1
  · exact (constant l).congr (by intro i _;simp only [he,ht,one_pow,ite_true])
  have hp : orderOf y = l := (Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one hy) |>.resolve_left
    (mt orderOf_eq_one_iff.mp ht)
  apply (PeriodicSum.pulse_ok l).congr
  intro i _
  simp only [PeriodicSum.pulse,he,← orderOf_dvd_iff_pow_eq_one,hp]

lemma weight_period {Q : ℕ} (hq : 1 < Q) (h0 : x ≠ 0) (hk : 0 < k) (hx : x^(Q^k) = x)
    (hl : l.Prime) (hd : l ∣ Q-1) :
    PeriodicSum (fun i => filterWeight Q l (k*i) x) := by
  have ht : l ∣ Q^k-1 := ⟨_,Avoid.order Q l hq hd k⟩
  apply (weight_fixed (one_lt_pow₀ hq hk.ne') h0 hx hl ht).congr
  intro i _
  rw [filterWeight,filterWeight,pow_mul]

def step (b : ℕ) (x : Bar p) := x^(p^b)

lemma step_iter (b i : ℕ) (x : Bar p) : (step b)^[i] x = x^((p^b)^i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [iterate_succ_apply',ih,pow_succ,pow_mul];rfl

lemma step_inj (b : ℕ) : Injective (step (p:=p) b) := by
  intro x y h
  exact (iterateFrobenius (Bar p) p b).injective (by
    rw [iterateFrobenius_def,iterateFrobenius_def]; exact h)

lemma weight_invariant (l b n j : ℕ) (x : Bar p) :
    filterWeight (p^b) l n ((step b)^[j] x) = filterWeight (p^b) l n x := by
  have hh (m : ℕ) : ((step b)^[j] x)^m = (step b)^[j] (x^m) := by
    rw [step_iter,step_iter,← pow_mul,mul_comm,pow_mul]
  have h1 : (step (p:=p) b)^[j] 1 = 1 := by rw [step_iter,one_pow]
  unfold filterWeight
  rw [hh]
  have ht (y : Bar p) : (step b)^[j] y = 1 ↔ y=1 := by
    nth_rw 1 [← h1]
    exact (step_inj b).iterate j |>.eq_iff
  simp only [ht]

def fieldSet (p b n : ℕ) [Fact p.Prime] : Finset (Bar p) :=
  univ.map (⟨Subtype.val,Subtype.val_injective⟩ : FExt p b n ↪ Bar p)

lemma field_mem (hb : 1 ≤ b) (hn : 1 ≤ n) :
    x ∈ fieldSet p b n ↔ x^((p^b)^n) = x := by
  rw [← pow_mul,← mem_fqSubfield_of_pos hb hn,fieldSet,Finset.mem_map]
  exact ⟨by rintro ⟨y,_,rfl⟩;exact y.property,fun h => ⟨⟨x,h⟩,mem_univ _,rfl⟩⟩

lemma field_period (hb : 1 ≤ b) (hn : 1 ≤ n) (x : Bar p) :
    x ∈ fieldSet p b n ↔ IsPeriodicPt (step b) n x := by
  rw [field_mem hb hn,IsPeriodicPt,IsFixedPt,step_iter]

def active (b D : ℕ) (x : Bar p) := x ≠ 0 ∧ x^((p^b)^D) ≠ x

lemma active_iter (b D j : ℕ) (x : Bar p) :
    active b D ((step b)^[j] x) ↔ active b D x := by
  have hh : (step (p:=p) b)^[j] 0 = 0 := by
    rw [step_iter,zero_pow (pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))]
  have he (m : ℕ) : ((step b)^[j] x)^m = (step b)^[j] (x^m) := by
    rw [step_iter,step_iter,← pow_mul,mul_comm,pow_mul]
  have hf := (step_inj (p:=p) b).iterate j
  rw [active,active,he,ne_eq,ne_eq,ne_eq,ne_eq,hf.eq_iff]
  have ht : (step b)^[j] x = 0 ↔ x = 0 := by nth_rw 1 [← hh]; exact hf.eq_iff
  rw [ht]

variable (Y : ℕ → Bar p → ℤ)

def locals (b D l : ℕ) (j : ℕ) (x : Bar p) : ℤ :=
  if active b D x then filterWeight (p^b) l j x * Y j x else 0

def sampledTotal (b D l : ℕ) (j : ℕ) :=
  ∑ x ∈ fieldSet p b j, locals Y b D l j x

structure Tested (b D : ℕ) : Prop where
  invariant : ∀ j, 1 ≤ j → ∀ x ∈ fieldSet p b j, active b D x →
    ∀ i, Y j ((step b)^[i] x) = Y j x
  integral : ∀ j, 1 ≤ j → ∀ x ∈ fieldSet p b j, active b D x →
    PeriodicSum (fun i => Y (j*i) x)

lemma tested_sum (hb : 1 ≤ b) (hl : l.Prime) (hd : l ∣ p^b-1) (h : Tested Y b D) :
    PeriodicSum (sampledTotal Y b D l) := by
  apply PeriodicSum.by_orbit (step b) (fun n => fieldSet p b n) (fun n hn => field_period hb hn)
  · intro j hj x hx i
    simp only [locals,active_iter,weight_invariant]
    split
    · rw [h.invariant _ hj _ hx (by assumption)]
    rfl
  intro j hj x hx
  by_cases ha : active b D x
  · have hh := weight_period (one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.ne_of_gt hb)) ha.1 hj
      ((field_mem hb hj).mp hx) hl hd
    exact (hh.prod (h.integral _ hj _ hx ha)).congr fun i _ => by rw [locals,ite_eq_left ha]
  exact (constant 0).congr fun i _ => by rw [locals,ite_eq_right ha]

def selected (b D l j : ℕ) : ℤ :=
  if D ∣ j then (D:ℤ) * sampledTotal Y b D l j else 0

lemma integral_selected (hb : 1 ≤ b) (hl : l.Prime) (hd : l ∣ p^b-1) (h : Tested Y b D) :
    IntegralTrace (selected Y b D l) := by
  apply PeriodicSum.integral
  refine ((PeriodicSum.pulse_ok D).prod (tested_sum Y hb hl hd h)).congr fun j _ => ?_
  simp [PeriodicSum.pulse,selected,ite_mul]

lemma selected_growth {S M : ℝ} (hb : 1 ≤ b) (hm : 0 ≤ M) (hs : 1 ≤ S)
    (hq : (p:ℝ)^b = S^2)
    (he : ∀ j, 1 ≤ j → D ∣ j → ∀ x ∈ fieldSet p b j, active b D x → |(Y j x:ℝ)| ≤ M*(S^k)^j) :
    Growth S (k+1) (selected Y b D l) := by
  refine ⟨D*((l:ℝ)+1)*M,by positivity,?_⟩
  intro j hj
  rw [selected]
  split
  · rename_i hd
    rw [Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast,sampledTotal,Int.cast_sum]
    have hh (x) (hx : x ∈ fieldSet p b j) :
        |(locals Y b D l j x:ℝ)| ≤ ((l:ℝ)+1)*(M*(S^k)^j) := by
      have hs' := zero_le_one.trans hs
      rw [locals]
      split
      · rename_i ha
        rw [Int.cast_mul,abs_mul]
        refine mul_le_mul ?_ (he j hj hd x hx ha) (abs_nonneg _) (by positivity)
        rw [filterWeight,Int.cast_sub,Int.cast_one]
        refine (abs_sub _ _).trans ?_
        split <;> simp
      rw [Int.cast_zero,abs_zero];positivity
    have hn : ((fieldSet p b j).card:ℝ) = (S^2)^j := by
      rw [fieldSet,card_map,card_univ,card_fqSubfield p b j hb hj,pow_mul,Nat.cast_pow,
        Nat.cast_pow,hq]
    apply (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hh))
      (Nat.cast_nonneg D)).trans
    rw [sum_const,nsmul_eq_mul,hn,show k+1+1=k+2 by omega,pow_add,mul_pow]
    exact le_of_eq (by ring)
  have hs' := zero_le_one.trans hs
  rw [Int.cast_zero,abs_zero]
  positivity
