import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Witt
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Uniform

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.FibreSum
section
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

end Orbit
end GammaProg
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Holes
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH Function Filter
open scoped Classical Topology
namespace GammaProg.Orbit
open Joint Interior
variable {p b l k d j n D : ℕ} [Fact p.Prime] {x : Bar p}

open Poles GpFruit.Nuclear
variable {r : ℝ}

def valU (x : (FExt p b D)ˣ) : Bar p := (x : FExt p b D).1

lemma valU_ne (x : (FExt p b D)ˣ) : valU x ≠ 0 :=
  fun h => x.ne_zero (Subtype.ext h)

lemma valU_inj : Injective (valU (p:=p) (b:=b) (D:=D)) :=
  fun _ _ h => Units.ext (Subtype.ext h)

lemma valU_mem (x : (FExt p b D)ˣ) : valU x ∈ fieldSet p b D :=
  mem_map.mpr ⟨x.val,mem_univ _,rfl⟩

def holes (p b D : ℕ) [Fact p.Prime] (hr : 1 < r) : Window p (FExt p b D)ˣ :=
  ⟨r,hr,unitLift,fun x => norm_teichLift_eq_one (valU_ne x)⟩

lemma separated (hb : 1 ≤ b) (hD : 1 ≤ D) (hr : 1 < r) :
    (holes p b D hr).Separated := by
  intro x y hxy
  let W := holes p b D hr
  have h (x) : W.z x ^ (p^(b*D)) = W.z x :=
    teichLift_pow_eq_self (Nat.mul_pos hb hD) ((mem_fqSubfield_of_pos hb hD).mp x.val.2)
  refine le_antisymm ((norm_sub_le_max_padicComplex _ _).trans
    (max_le (W.unit x).le (W.unit y).le)) (le_of_not_gt fun ht => hxy ?_)
  exact valU_inj (teichLift_injective (eq_of_pow_eq_self_of_norm_sub_lt_one
    (Nat.mul_pos hb hD) (h x) (h y) ht))

def cycle (hb : 1 ≤ b) (D : ℕ) (hr : 1 < r) (hs : ‖((p^b:ℕ):ℂ_[p])‖ * r ≤ 1) :
    (holes p b D hr).Loop (p^b) where
  big := one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.ne_of_gt hb)
  small := hs
  f x := x^(p^b)
  step x := by
    change teichLift p (valU (x^(p^b))) = teichLift p (valU x) ^ (p^b)
    simp [valU,teichLift_pow]

lemma cycled (hb : 1 ≤ b) (hD : 1 ≤ D) (hr : 1 < r) (hs : ‖((p^b:ℕ):ℂ_[p])‖ * r ≤ 1)
    (hd : D ∣ j) (x) : ((cycle hb D hr hs).f^[j]) x = x := by
  have he (i) : valU (((cycle hb D hr hs).f^[i]) x) = (step b)^[i] (valU x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',iterate_succ_apply' (step b),← ih]
      simp [cycle,valU,step]
  apply valU_inj
  rw [he]
  exact ((field_period hb hD _).mp (valU_mem x)).trans_dvd hd

lemma choose_holes (p : ℕ) [Fact p.Prime] (hb : 1 ≤ b) (hd : 1 ≤ d)
    {P : Scene p → Prop} (h : Available P) :
    ∃ D, 1 ≤ D ∧ d ∣ D ∧ ∃ r : ℝ, ∃ hr : 1 < r, ‖((p^b:ℕ):ℂ_[p])‖ * r ≤ 1 ∧
      P ⟨_,holes p b D hr⟩ := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨k,hk,hf⟩ := Toric.Spin.exists_fixed (fun a : t => (a.val : Bar p)) (b*d)
  have hD := Nat.mul_pos hd hk
  have hn : ‖((p^b:ℕ):ℂ_[p])‖ * (1:ℝ) < 1 := by
    rw [Mahler.norm_q,mul_one]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast (one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.ne_of_gt hb))
  have he : ∀ᶠ r : ℝ in 𝓝 1, ‖((p^b:ℕ):ℂ_[p])‖ * r < 1 :=
    (continuousAt_const.mul continuousAt_id).eventually (gt_mem_nhds hn)
  obtain ⟨r,⟨hp,hs⟩,hr⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s:=Set.Ioi (1:ℝ))
      (h.and he)).and self_mem_nhdsWithin).exists
  refine ⟨d*k,hD,dvd_mul_right _ _,r,hr,hs.le,hp _ rfl ⟨separated hb hD hr,?_⟩⟩
  intro a ha
  have hpa := hf ⟨a,ha⟩
  rw [Nat.mul_assoc] at hpa
  let x : FExt p b (d*k) := ⟨a,(mem_fqSubfield_of_pos hb hD).mpr hpa⟩
  exact ⟨Units.mk0 x (fun h => ht ((show a = 0 from congrArg Subtype.val h) ▸ ha)),rfl⟩

lemma cycle_size (hb : 1 ≤ b) (hD : 1 ≤ D) (hr : 1 < r) (hs : ‖((p^b:ℕ):ℂ_[p])‖ * r ≤ 1)
    (hj : 1 ≤ j) (hd : D ∣ j) : (holes p b D hr).Size ((p^b)^j) := by
  have h := PolesLemmas.size_power (cycle hb D hr hs).size hj
  refine ⟨h.big,h.small,fun x => ?_⟩
  have hx := ((field_period hb hD _).mp (valU_mem x)).trans_dvd hd
  change teichLift p (valU x) ^ ((p^b)^j) = _
  rw [← teichLift_pow,(field_mem hb hj).mp ((field_period hb hj _).mpr hx)]
  rfl

def unitSet (p b j : ℕ) [Fact p.Prime] := (fieldSet p b j).erase 0

lemma unitSum (b j : ℕ) (f : ℂ_[p] → ℂ_[p]) :
    ∑ x : (FExt p b j)ˣ, f (unitLift x) = ∑ a ∈ unitSet p b j, f (teichLift p a) := by
  apply sum_bij (fun x _ => valU x)
  · exact fun x _ => mem_erase.mpr ⟨valU_ne x,valU_mem x⟩
  · exact fun _ _ _ _ h => valU_inj h
  · intro a ha
    obtain ⟨h0,ha⟩ := mem_erase.mp ha
    obtain ⟨x,_,rfl⟩ := mem_map.mp ha
    exact ⟨Units.mk0 x (fun he => h0 (show x.val = 0 by rw [he];rfl)),mem_univ _,rfl⟩
  · exact fun _ _ => rfl

lemma without (hb : 1 ≤ b) (hD : 1 ≤ D) (hj : 1 ≤ j) (hd : D ∣ j)
    (f : ℂ_[p] → ℂ_[p]) :
    (∑ x : (FExt p b j)ˣ, f (unitLift x)) - ∑ y : (FExt p b D)ˣ, f (unitLift y) =
      ∑ x ∈ fieldSet p b j, if active b D x then f (teichLift p x) else 0 := by
  have ht : unitSet p b D ⊆ unitSet p b j := by
    intro a ha
    have hu := mem_erase.mp ha
    exact mem_erase.mpr ⟨hu.1,(field_period hb hj _).mpr
      (((field_period hb hD _).mp hu.2).trans_dvd hd)⟩
  rw [unitSum,unitSum,← sum_sdiff_eq_sub ht,← sum_filter]
  congr 1
  ext x
  rw [Finset.mem_filter,Finset.mem_sdiff,unitSet,unitSet,Finset.mem_erase,Finset.mem_erase,field_mem hb hD,active]
  tauto

open Interior.Frame
variable {I A : Type} {w : I → PosReal} [Fintype A] {F : Frame p w} {X : Family p w A}

lemma full_raw (hb : 1 ≤ b) (hD : 1 ≤ D) (hr : 1 < r) (hs : ‖((p^b:ℕ):ℂ_[p])‖ * r ≤ 1)
    (hj : 1 ≤ j) (hd : D ∣ j) (m : F.Morph (p^b) X.atPoint) (h : X.Covariant (p^b) F.Y)
    (hl : l.Prime) (hdv : l ∣ p^b-1) (a : TwistSet l) :
    (collection (cycle hb D hr hs) m h hl hdv a).raw j =
      ∑ x ∈ fieldSet p b j, if active b D x then
        Interior.signed F (X.twist (idx (p^b) l a)) (p^b) j (teichLift p x) else 0 := by
  have orth (i : ℕ) := sum_unitLift (p:=p) hb hj i
  simp only [pow_mul,Nat.cast_sub (show 1 ≤ (p^b)^j by
    exact Nat.one_le_pow _ _ (pow_pos (Fact.out : p.Prime).pos b)),Nat.cast_one] at orth
  rw [collection,raw_trace (cycle hb D hr hs) _ _ hj (cycled hb hD hr hs hd) (cycle_size hb hD hr hs hj hd) _ orth]
  exact without hb hD hj hd _

variable (Y : ℕ → Bar p → ℤ)
def Realized (F : Frame p w) (X : Family p w A) (b D : ℕ) :=
  ∀ j, 1 ≤ j → D ∣ j → ∀ x ∈ fieldSet p b j, active b D x →
    Interior.signed F X (p^b) j (teichLift p x) = (Y j x:ℂ_[p])

lemma sum_raw (hb : 1 ≤ b) (hD : 1 ≤ D) (hr : 1 < r) (hs : ‖((p^b:ℕ):ℂ_[p])‖ * r ≤ 1)
    (m : F.Morph (p^b) X.atPoint) (h : X.Covariant (p^b) F.Y)
    (hl : l.Prime) (hdv : l ∣ p^b-1) (hy : Realized Y F X b D) (j : ℕ) (hj : 1 ≤ j) :
    Wheel.sumRaw (collection (cycle hb D hr hs) m h hl hdv) D j = (selected Y b D l j:ℂ_[p]) := by
  rw [Wheel.sumRaw,selected]
  split
  · rename_i hd
    rw [Int.cast_mul,Int.cast_natCast,sampledTotal,Int.cast_sum]
    congr 1
    simp_rw [full_raw hb hD hr hs hj hd]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [locals]
    by_cases ha : active b D x
    · simp only [ite_eq_left ha]
      have he := fixed_period (one_lt_pow₀ (one_lt_pow₀ (Fact.out : p.Prime).one_lt
        (Nat.ne_of_gt hb)) (Nat.ne_of_gt hj)) ((field_mem hb hj).mp hx) ha.1
      have ht : teichLift p x ^ ((p^b)^j-1) = 1 := by rw [← teichLift_pow,he,teichLift_one]
      change amp F X (p^b) l j (teichLift p x) = _
      rw [amp_eval _ _ (cycle hb D hr hs).big hl hdv ht,hy j hj hd x hx ha]
      rw [← teichLift_pow,show (teichLift p (x ^ (((p^b)^j-1)/l)) = 1) = _ from propext (by rw [← teichLift_one (p:=p),teichLift_injective.eq_iff]),
        Int.cast_mul,filterWeight,Int.cast_sub,Int.cast_one]
      simp [apply_ite (Int.cast (R:=ℂ_[p]))]
    simp [ha]
  simp

variable {z : ℂ_[p]} {φ : Dual p w} {S : ℝ} {s : ℕ}

def Controlled (F : Frame p w) (X : Family p w A) (b s : ℕ) (S : ℝ) : Prop :=
  ∃ d, 1 ≤ d ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ D, 1 ≤ D → d ∣ D →
    Tested Y b D ∧ Realized Y F X b D ∧
    ∀ j, 1 ≤ j → D ∣ j → ∀ x ∈ fieldSet p b j, active b D x → |(Y j x:ℝ)| ≤ M*(S^s)^j

theorem at_prime (hb : 1 ≤ b) (m : F.Morph (p^b) X.atPoint) (h : X.Covariant (p^b) F.Y)
    (hl : l.Prime) (hdv : l ∣ p^b-1) (hsafe : F.Safe l) (seed : F.Prepared)
    (ht : F.TestAt φ) (he : X.Eigen φ z) (hz : z ≠ 0) (hs : 1 ≤ S) (hq : (p:ℝ)^b = S^2)
    (hc : Controlled Y F X b s S) (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ S^(s+2) := by
  obtain ⟨d,hd,M,hm,hc⟩ := hc
  obtain ⟨D,hD,hdd,r,hr,hr',hp⟩ := choose_holes p hb hd (seed.approve X (p^b) l z)
  obtain ⟨htest,hrz,hg⟩ := hc D hD hdd
  let L := cycle hb D hr hr'
  let _ : Nonempty (TwistSet l) := ⟨⟨1,mem_Ico.mpr ⟨le_rfl,hl.one_lt⟩⟩⟩
  have hi : Injective L.f := by
    intro x y hxy
    apply valU_inj
    apply step_inj b
    have he : ∀ x, step b (valU x) = valU (L.f x) := by
      intro x
      simp [L,cycle,step,valU]
    rw [he,he,hxy]
  have hone : (holes p b D hr).z 1 = 1 := by
    change teichLift p (valU (1 : (FExt p b D)ˣ)) = 1
    simp [valU]
  have hsep := separated (p:=p) hb hD hr
  exact Wheel.pole (collection L m h hl hdv) hD
    (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) hz
    (collection_test L m h hl hdv hsep hp hz hsafe)
    (collection_hit L m h hl hdv hsep hi hone hb ht he hz)
    (sum_raw Y hb hD hr hr' m h hl hdv hrz) ι (integral_selected Y hb hl hdv htest) hs
    (selected_growth Y hb hm hs hq hg)

lemma Controlled.up {C : Type} [Fintype C] {Z : Family p w C}
    (hc : Controlled Y F X b s S) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (h : ∀ x, Z.atPoint x = X.sampled (p^b) x k) :
    Controlled (fun j => Y (k*j)) F Z (b*k) s (S^k) := by
  obtain ⟨d,hd,M,hm,hc⟩ := hc
  refine ⟨d,hd,M,hm,fun D hD hdd => ?_⟩
  obtain ⟨ht,hr,hg⟩ := hc (k*D) (Nat.mul_pos hk hD) (dvd_mul_of_dvd_right hdd k)
  have he (x : Bar p) : active (b*k) D x → active b (k*D) x := by
    rw [active,active,pow_mul p,← pow_mul];exact id
  have hf (j) (hj : 1 ≤ j) {x : Bar p} (hx : x ∈ fieldSet p (b*k) j) :
      x ∈ fieldSet p b (k*j) := by
    rw [field_mem (Nat.mul_pos hb hk) hj,pow_mul p,← pow_mul] at hx
    exact (field_mem hb (Nat.mul_pos hk hj)).mpr hx
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro j hj x hx ha i
    have hh := ht.invariant _ (Nat.mul_pos hk hj) _ (hf j hj hx) (he x ha) (k*i)
    rw [step_iter,pow_mul (p^b)] at hh
    rw [step_iter,pow_mul p];exact hh
  · intro j hj x hx ha
    exact (ht.integral _ (Nat.mul_pos hk hj) _ (hf j hj hx) (he x ha)).congr
      (fun i _ => by rw [Nat.mul_assoc])
  · intro j hj hd x hx ha
    rw [Interior.signed,pow_mul,sample_power h]
    exact hr _ (Nat.mul_pos hk hj) (Nat.mul_dvd_mul_left _ hd) _ (hf j hj hx) (he x ha)
  · intro j hj hd x hx ha
    rw [← pow_mul S k s,Nat.mul_comm k s,pow_mul S s k,← pow_mul (S^s) k j]
    exact hg _ (Nat.mul_pos hk hj) (Nat.mul_dvd_mul_left _ hd) _ (hf j hj hx) (he x ha)

lemma Controlled.tensor {J C : Type} [Fintype C] {v : J → PosReal} {E : Frame p v}
    {Z : Family p v C} (hc : Controlled Y F X b s S)
    (h : ∀ (x : ℂ_[p]) (n : ℕ), 0 < n →
        Interior.signed E Z (p^b) n x = Interior.signed F X (p^b) n x ^ k) :
    Controlled (fun j x => Y j x ^ k) E Z b (s*k) S := by
  obtain ⟨d,hd,M,hm,hc⟩ := hc
  refine ⟨d,hd,M^k,pow_nonneg hm _,fun D hD hdd => ?_⟩
  obtain ⟨ht,hr,hg⟩ := hc D hD hdd
  refine ⟨⟨fun j hj x hx ha i => congrArg (fun a : ℤ => a^k) (ht.invariant j hj x hx ha i),
    fun j hj x hx ha => (ht.integral j hj x hx ha).raise k⟩,?_,?_⟩
  · intro j hj hd x hx ha
    rw [h _ _ hj,hr j hj hd x hx ha,Int.cast_pow]
  · intro j hj hd x hx ha
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hg j hj hd x hx ha) k
    rw [mul_pow,← pow_mul,Nat.mul_comm j k,pow_mul] at hh
    rw [Int.cast_pow,abs_pow,pow_mul];exact hh

theorem amplify (hb : 1 ≤ b) (m : F.Morph (p^b) X.atPoint) (h : X.Covariant (p^b) F.Y)
    (seed : F.Prepared) (ht : F.TestAt φ) (he : X.Eigen φ z) (hz : z ≠ 0)
    (hs : 1 ≤ S) (hq : (p:ℝ)^b = S^2) (hc : Controlled Y F X b s S)
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ S^s := by
  have hs' : 0 < S := zero_lt_one.trans_le hs
  have hh (n : ℕ) (hn : 1 ≤ n) : ‖ι z‖ ^ n ≤ S^(s*n+2) := by
    obtain ⟨J,v,C,hC,E,Z,θ,hsd,hm,hk,hf,hz',hr⟩ := Frame.tensor seed m h ht he hn
    obtain ⟨l,hl,hp,hsa⟩ := hsd.prime
    obtain ⟨k,hk',hd⟩ := Frame.multiple b hb hl hp
    obtain ⟨A,hA,T,hm',hg,ha,hp'⟩ := Frame.enlarge hm hk hz' hk'
    rw [← pow_mul] at hm' hg
    have hc' := Controlled.up _ (Controlled.tensor Y hc hr) hb hk' hp'
    have hq' : (p:ℝ)^(b*k) = (S^k)^2 := by
      rw [pow_mul,hq,← pow_mul,Nat.mul_comm 2 k,pow_mul]
    have hres := at_prime _ (Nat.mul_pos hb hk') hm' hg hp hd hsa hsd hf ha
      (pow_ne_zero _ (pow_ne_zero _ hz)) (one_le_pow₀ hs) hq' hc' ι
    rw [map_pow,map_pow,norm_pow,norm_pow,← pow_mul S k,Nat.mul_comm k,pow_mul] at hres
    exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt hk') (by positivity) hres
  by_contra! hbad
  have hw := (one_lt_div (show 0 < S^s by positivity)).mpr hbad
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (S^2) hw
  have hv := hk.trans_le (pow_le_pow_right₀ hw.le (Nat.le_succ k))
  rw [div_pow,lt_div_iff₀ (by positivity),← pow_mul,mul_comm,← pow_add] at hv
  exact hv.not_ge (hh (k+1) (Nat.succ_pos _))

end Orbit
end GammaProg
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.LiftFlow
section
noncomputable section
open Finset GammaDwork Equiv
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Flat GammaProg GammaProg.Stairs GammaProg.Joint
open Interior Silent.Tate Digits
open Nuclear.Cube.Bridge (Letters heights measure)
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)

variable {n m : ℕ} {S D H : Stage p B} {π τ : Perm (Option B)} {I : Finset (Option B)}

variable [LinearOrder (Option B)] (hp : 2 ≤ p) [NeZero n]

variable {A} (e : A ≃ Fin d ⊕ Fin l)

open Block
variable {φ : Sheet p A B 0 →L[ℂ_[p]] ℂ_[p]} {z : ℂ_[p]}

def bottomValue (S : Stage p B) (φ : Sheet p A B 0 →L[ℂ_[p]] ℂ_[p]) :
    Dual p (storey hb S e).W :=
  φ.comp ((Flat.get (origin (Option B))).comp ((storey hb S e).get 0))

lemma floor_walk (T : Tower p) (f : T.Walk) (x : Sp p T.W) :
    T.get 0 (T.down f x) = f 0 (T.get 1 x) := by
  rw [Tower.down,Tower.fold,sum_apply,map_sum,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · exact pull_push T.X 0 _
  intro i _ hi
  exact pull_push_other T.X hi _

lemma Direct.lower_vanish (hf : Direct e hb S φ) (x : Rank.Tate.Ball p (Room A B 1)) :
    φ (Flat.get (origin (Option B)) ((still e hb S).lower 0 x)) = 0 := by
  erw [Data.lower_apply (still e hb S) (origin (Option B)) x,map_sum]
  refine sum_eq_zero fun i _ => ?_
  erw [Data.edge_out _ _ _ (show i ∉ (origin (Option B)).val by simp [origin]),map_smul]
  apply smul_eq_zero.mpr
  right
  exact hf.2 i _

omit [LinearOrder (Option B)] in
lemma Direct.project_value (hf : Direct e hb S φ) (x : Sheet p A B 0) :
    φ (project e p B 0 x) = φ x := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hf.1
  rw [map_sub,project_idem,sub_self]

lemma Direct.delta_value (hf : Direct e hb S φ)
    (x : Rank.Tate.Ball p (Room A B 1)) :
    φ (Flat.get (origin (Option B)) ((Deformed.family hb S e 0).lower 0 x)) =
      φ (Flat.get (origin (Option B)) (Deformed.delta hb S e 0 x)) := by
  have ha := Direct.lower_vanish hb e hf x
  let f := φ.comp (Flat.get (origin (Option B)))
  exact (show f ((Deformed.family hb S e 0).lower 0 x) = f (Deformed.delta hb S e 0 x) by
    erw [Deformed.delta,sub_apply,map_sub f]
    exact (congrArg (fun z => f ((Deformed.family hb S e 0).lower 0 x) - z) ha |>.trans (sub_zero _)).symm)

lemma Direct.bottom (hf : Direct e hb S φ) (hn : φ ≠ 0) :
    (Deformed.ladder hb S e).frame.TestAt (bottomValue hb e S φ) := by
  let T := storey hb S e
  let C := Deformed.ladder hb S e
  let o := origin (Option B)
  constructor
  · intro x
    change φ (Flat.get o (T.get 0 (T.diag C.R x))) = φ (Flat.get o (T.get 0 x))
    rw [T.get_diag]
    change φ (Flat.get o ((Deformed.family hb S e 0).fullProj 0 _)) = _
    erw [Data.project (Deformed.family hb S e 0) o]
    exact Direct.project_value hb e hf _
  · intro x
    change φ (Flat.get o (T.get 0 (T.diag T.signMap x))) = _
    rw [T.get_diag,Tower.signMap,smul_apply,pow_zero,one_smul,one_apply_eq_self]
    rfl
  · intro x
    change φ (Flat.get o (T.get 0 (T.down C.D x))) = φ (Flat.get o (T.get 0 (T.down C.A x)))
    rw [floor_walk,floor_walk]
    exact Direct.delta_value hb e hf _
  · obtain ⟨x,hx⟩ : ∃ x, φ x ≠ 0 := by
      by_contra! he
      exact hn (ContinuousLinearMap.ext he)
    refine ⟨T.join 0 (put o x),T.down_zero _ _,T.down_zero _ _,?_⟩
    change φ (Flat.get o (Block.pull T.X 0 (Block.push T.X 0 (put o x)))) ≠ 0
    erw [pull_push T.X 0,Flat.get_put o]
    exact hx

lemma flow_get (h : Steps S S n 1) (a : ℂ_[p]) (t : ℕ) (x : Sp p (storey hb S e).W) :
    (storey hb S e).get t ((flow hb hp e h).atPoint a x) =
      ((sOp hb hp e h.move t).atPoint a) ((storey hb S e).get t x) := by
  let T := storey hb S e
  let f : T.Top := fun t => (sOp hb hp e h.move t).atPoint a
  have he : (flow hb hp e h).atPoint a = T.diag f := by
    apply T.ext
    intro u y
    rw [T.diag_at]
    exact T.packed_eval (sOp hb hp e h.move) a u y
  rw [he,T.get_diag]

lemma bottom_flow (h : Steps S S n 1) (x : Rank.Tate.Ball p (Room A B 0)) :
    Flat.get (origin (Option B)) ((shelfOp A hb hp h.move 0).atPoint 1 x) =
    transfer A hp hb S S n 1 0 ∅ (Flat.get (origin (Option B)) x) := by
  have he := shelf_move A hb hp h 1 0
  rw [teichLift_one,one_pow,shrink_one] at he
  rw [he]
  have hh := (ride hp hb A S S n 1).move (origin (Option B)) x
  rw [origin_eq (facePerm _ _ _)] at hh
  exact hh

lemma bottom_eigen (h : Steps S S n 1)
    (he : ∀ x, φ (transfer A hp hb S S n 1 0 ∅ x) = z * φ x) :
    (flow hb hp e h).Eigen (bottomValue hb e S φ) z := by
  intro x
  change φ (Flat.get _ ((storey hb S e).get 0 ((flow hb hp e h).atPoint 1 x))) = _
  rw [flow_get]
  exact (congrArg φ (bottom_flow hb hp h ((storey hb S e).get 0 x))).trans (he _)

lemma main_estimate [LinearOrder A] {r s : ℕ} (e' : A ≃ Fin d ⊕ Fin (r-d))
    (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B)
    (hc₀ : S.Past) (h : Steps S S n 1) (hf : Direct e' hb S φ) (hn : φ ≠ 0)
    (he : ∀ x, φ (transfer A hp hb S S n 1 0 ∅ x) = z * φ x) (hz : z ≠ 0)
    {R : ℝ} (hs : 1 ≤ R) (hq : (p:ℝ)^n = R^2)
    {Y : ℕ → Bar p → ℤ}
    (hc : Orbit.Controlled Y (Deformed.ladder hb S e').frame (flow hb hp e' h) n s R)
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ R^s :=
  Orbit.amplify Y (NeZero.pos n) (flow_morph hb hp e' h) (flow_rule hb hp e' h)
    (Deformed.prepared hb S e' hc₀ hr hd) (Direct.bottom hb e' hf hn) (bottom_eigen hb hp e' h he) hz hs hq hc ι

end GpFruit.Stage
namespace GammaProg.Interior.Tower
open GpFruit.Nuclear GpFruit.Nuclear.Block Joint
variable {p : ℕ} [Fact p.Prime] (T : Tower p)

lemma whole (x : Sp p T.W) :
    (∑ t ∈ range (T.N+1), T.join t (T.get t x)) = x := by
  have hh : T.diag (fun _ => 1) = 1 := by
    apply T.ext
    intro t v
    rw [T.diag_at,one_apply_eq_self,one_apply_eq_self]
  have hh' := DFunLike.congr_fun hh x
  simp only [diag,fold,sum_apply,ContinuousLinearMap.comp_apply,one_apply_eq_self] at hh'
  exact hh'

lemma components (U : Endo p T.W) (h : IsNuclear U) :
    nuclearTrace U = ∑ i ∈ range (T.N+1), nuclearTrace (((T.get i).comp U).comp (T.join i)) := by
  let g (i) := (T.join i).comp ((T.get i).comp U)
  have hg (i) : IsNuclear (g i) := (h.comp_left _).comp_left _
  have he : ∑ i ∈ range (T.N+1), g i = U := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sum_apply]
    exact T.whole (U x)
  exact (congrArg nuclearTrace he.symm).trans ((trace_sum _ g hg).trans
    (sum_congr rfl fun i _ => (nuclearTrace_comp_comm (h.comp_left (T.get i)) (T.join i)).symm))

lemma terms (U : Endo p T.W) (h : IsNuclear U) (P : T.Top) :
    nuclearTrace (T.sign * T.diag P * U) =
    ∑ i ∈ range (T.N+1), (-1:ℂ_[p])^i *
      nuclearTrace ((P i).comp (((T.get i).comp U).comp (T.join i))) := by
  rw [T.components (T.sign * T.diag P * U) (h.comp_left (T.sign * T.diag P))]
  apply sum_congr rfl
  intro i _
  rw [← nuclearTrace_smul]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply,mul_apply_eq_comp,sign,T.get_diag,signMap,smul_apply,
    one_apply_eq_self]
end GammaProg.Interior.Tower

end


noncomputable section
open Finset GammaDwork Equiv
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Flat GammaProg GammaProg.Stairs GammaProg.Joint
open Interior Silent.Tate Digits
open Nuclear.Cube.Bridge (Letters heights measure)
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)

variable {n m : ℕ} {S D H : Stage p B} {π τ : Perm (Option B)} {I : Finset (Option B)}

variable [LinearOrder (Option B)] (hp : 2 ≤ p) [NeZero n]

variable {A} (e : A ≃ Fin d ⊕ Fin l)

open Block
variable {j : ℕ} (h : Steps S S n 1) (a : Bar p)

lemma face_read (I : Face (Option B) t) (x : Sp p (storey hb S e).W) :
    Flat.get I ((storey hb S e).get t ((flow hb hp e h).atPoint (teichLift p a) x)) =
      transfer A hp hb (S.shrink a) (S.shrink (a^(p^n))) n 1 t I.val
        (Flat.get I ((storey hb S e).get t x)) := by
  rw [flow_get]
  let R := ride hp hb A (S.shrink a) (S.shrink (a^(p^n))) n 1
  have hf : facePerm R.π t I = I := by
    apply Subtype.ext
    ext i
    exact Digits.mem_send 1 I.val i
  have hm := R.move I ((storey hb S e).get t x)
  rw [hf] at hm
  erw [sOp,shelf_move A hb hp h a t]
  exact hm

omit [LinearOrder (Option B)] [NeZero n] in
include h in
lemma shifted_steps (hj : 1 ≤ j) :
    Steps (S.shrink a) (S.shrink (a^((p^n)^j))) (n*j) 1 := by
  have he := (h.repeat hj).shrink a
  rw [one_pow,pow_mul] at he
  exact he

lemma face_sample (I : Face (Option B) t) (x : Sp p (storey hb S e).W) (hj : 1 ≤ j) :
    Flat.get I ((storey hb S e).get t ((flow hb hp e h).sampled (p^n) (teichLift p a) j x)) =
      transfer A hp hb (S.shrink a) (S.shrink (a^((p^n)^j))) (n*j) 1 t I.val
        (Flat.get I ((storey hb S e).get t x)) := by
  induction j,hj using Nat.le_induction with
  | base =>
    rw [Family.sampled,Family.sampled,pow_zero,pow_one,mul_one,pow_one,Nat.mul_one]
    exact face_read hb hp e h a I x
  | succ j hj ih =>
    let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
    have hc := transfer_comp A hp hb (shifted_steps h a hj).move
      (h.shrink (a^((p^n)^j))).move I.property
    have hs : send (1 : Perm (Option B)) I.val = I.val := by
      ext i
      exact Digits.mem_send 1 I.val i
    rw [hs,one_mul,← pow_mul,← pow_succ] at hc
    rw [Family.sampled,mul_apply_eq_comp,← teichLift_pow,face_read]
    erw [ih,Nat.mul_succ,hc,← pow_mul a,← pow_succ]
    rfl

variable [NeZero j]
lemma sample_stage (g : Steps (S.shrink a) (S.shrink a) (n*j) 1) (ha : a^((p^n)^j) = a) (t : ℕ) :
    let T := storey hb S e
    ((T.get t).comp ((flow hb hp e h).sampled (p^n) (teichLift p a) j)).comp (T.join t) =
      (cube e hp hb g).fullOp t := by
  let T := storey hb S e
  let C := cube e hp hb g
  apply ContinuousLinearMap.ext
  intro x
  apply Flat.ext
  intro I
  have hm := C.move I x
  have hf : facePerm C.π t I = I := by
    apply Subtype.ext
    ext i
    exact Digits.mem_send 1 I.val i
  rw [hf] at hm
  have he := face_sample hb hp e h a I (T.join t x) (NeZero.pos j)
  rw [ha] at he
  have hy : (storey hb S e).get t (T.join t x) = x := pull_push T.X t _
  erw [hy] at he
  exact he.trans hm.symm

theorem flow_trace (g : Steps (S.shrink a) (S.shrink a) (n*j) 1) (ha : a^((p^n)^j) = a) :
    Interior.signed (Deformed.ladder hb S e).frame (flow hb hp e h) (p^n) j (teichLift p a) =
      (cube e hp hb g).alternating 1 := by
  let T := storey hb S e
  let C := cube e hp hb g
  let U := (flow hb hp e h).sampled (p^n) (teichLift p a) j
  have hn : IsNuclear U := Family.sampled_nuclear _ _ _ (NeZero.pos j)
  refine (T.terms U hn (Deformed.ladder hb S e).R).trans ?_
  refine sum_congr rfl fun i _ => congrArg ((-1:ℂ_[p])^i * ·) ?_
  have hh := C.trace_level i (le_refl 1)
  rw [pow_one] at hh
  refine Eq.trans ?_ hh
  have he := sample_stage hb hp e h a g ha i
  exact congrArg (fun M => nuclearTrace (((Deformed.ladder hb S e).R i).comp M)) he

end GpFruit.Stage
end


noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
open Joint Interior
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b] {α β : Fin m → Bar p}

theorem periodic_split (h : Regular b 1 α β) (hd : d ≤ n) :
    Orbit.PeriodicSum (signal b n d 1 α β) := by
  obtain ⟨g,hg,hs,hr,a,_,hv⟩ := h.polys (base p b) (base_card p b) n
  obtain ⟨hm,he⟩ := mem_mon_iff.mp hg
  have hi := Orbit.periodic (RingEquiv.refl _) (NeZero.pos b) hm a n d
  apply (hi.mult ((-1)^m * (-1)^d)).congr
  intro j hj
  simp only [signal_eq hs hd hr hv 1 hj,map_one,Units.val_one,one_pow,one_mul]

lemma rotate_trace {I A : Type} [Fintype A] {w : I → PosReal} {Q : ℕ}
    {F : Frame p w} {X : Family p w A} (h : F.Morph Q X.atPoint)
    (a : Bar p) (hj : 1 ≤ j) (ha : a^(Q^j) = a) :
    Interior.signed F X Q j (teichLift p (a^Q)) = Interior.signed F X Q j (teichLift p a) := by
  obtain _|k := j
  · omega
  let x := teichLift p a
  let M := X.atPoint x
  let P := F.G * F.R
  have hc : P * M = M * P := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [P,M,x,mul_apply_eq_comp,h.sign,h.proj]
  have hx : (x^Q)^(Q^k) = x := by
    rw [← pow_mul,← pow_succ',show x = teichLift p a from rfl,← teichLift_pow,ha]
  have hv := Frame.sample_add X x Q 1 k
  have h1 : X.sampled Q x 1 = M := by
    rw [Family.sampled,Family.sampled,pow_zero,pow_one,mul_one]
  rw [Nat.add_comm,pow_one,h1] at hv
  rw [Interior.signed,Interior.signed,teichLift_pow]
  change nuclearTrace (P * X.sampled Q (x^Q) (k+1)) = nuclearTrace (P * X.sampled Q x (k+1))
  rw [hv,Family.sampled,hx,← mul_assoc,hc,mul_assoc,← mul_assoc P]
  exact nuclearTrace_comp_comm (X.at_nuc x) _

def ray (b n d : ℕ) [NeZero b] (α β : Fin m → Bar p) (j : ℕ) (a : Bar p) :=
  signal b n d 1 α (fun i => a * β i) j

lemma dilate (h : Regular b 1 α β) {a : Bar p} (ha : a ∈ Orbit.fieldSet p b j) (hz : a ≠ 0)
    [NeZero j] : Regular (b*j) 1 α (fun i => a * β i) := by
  have hf := h.power j
  rw [one_pow] at hf
  have he := (Orbit.field_mem (NeZero.pos b) (NeZero.pos j)).mp ha
  rw [← pow_mul] at he
  refine ⟨hf.distinct,hf.roots,fun i => ?_,fun i => mul_ne_zero hz (hf.units i)⟩
  rw [mul_pow,he,hf.values]

lemma ray_period (h : Regular b 1 α β) (hd : d ≤ n) {a : Bar p}
    (ha : a ∈ Orbit.fieldSet p b j) (hz : a ≠ 0) (hj : 1 ≤ j) :
    Orbit.PeriodicSum (fun i => ray b n d α β (j*i) a) := by
  let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
  apply (periodic_split (dilate h ha hz) hd).congr
  intro i hi
  let _ : NeZero i := ⟨Nat.ne_of_gt hi⟩
  rw [ray,signal_pos,signal_pos,one_pow,one_pow]
  congr 1
  simp [Nat.mul_assoc]

variable {x y : Fin (t+1) → Bar p}
variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
variable (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b 1 x y)

omit [LinearOrder (Option (Fin t))] in
lemma straight : Stage.Steps (place h.distinct y 0) (place h.distinct y 0) b 1 := by
  have hh := place_cycle h.based
  rw [show rotate (1 : Perm (Fin (t+1))) = 1 by ext i; simp [rotate,permCongr_apply]] at hh
  exact hh

omit [LinearOrder (Positions n d)] in
lemma same_cube {r : ℕ} [NeZero r] {S T : Stage p (Fin t)} {π τ : Perm (Option (Fin t))}
    (g : Stage.Steps S S r π) (f : Stage.Steps T T r τ) (he : S = T) (htau : π = τ) :
    (Stage.cube (Equiv.refl (Positions n d)) hp ht g).alternating 1 =
      (Stage.cube (Equiv.refl (Positions n d)) hp ht f).alternating 1 := by
  subst T τ
  rfl

lemma straight_eq {r : ℕ} [NeZero r] (hr : Regular r 1 x y)
    (hd : d < t) (hn : d < n) :
    (Stage.cube (Equiv.refl (Positions n d)) hp ht (straight hr)).alternating 1 =
      (measured r n d 1 x y:ℂ_[p]) := by
  have hh := projected_cycle hp ht hn hr.based (restored p hd) 1
  refine (same_cube hp ht (straight hr) (place_cycle hr.based) rfl
    (by ext i; simp [rotate,permCongr_apply])).trans ?_
  rw [hr.projected hp hn]
  have hs : sign p (1 : Perm (Fin (t+1))) n = 1 := by simp [sign,Marked.twist]
  rw [hs,one_mul]
  simpa only [Nat.mul_one,one_pow] using hh

omit [LinearOrder (Option (Fin t))] [NeZero b] in
lemma shrink_place (a : Bar p) :
    (place h.distinct y 0).shrink a = place h.distinct (fun i => a * y i) 0 := by
  have he : (fun i => a*(place h.distinct y 0).β i) =
      (place h.distinct (fun i => a*y i) 0).β := by
    funext i
    simp [place,values]
  unfold Stage.shrink
  rw [he]
  rfl

abbrev wholeFrame (n d : ℕ) [LinearOrder (Positions n d)] :=
  (Stage.Deformed.ladder ht (place h.distinct y 0) (Equiv.refl (Positions n d))).frame

abbrev wholeFlow (n d : ℕ) [LinearOrder (Positions n d)] :=
  Stage.flow ht hp (Equiv.refl (Positions n d)) (straight h)

lemma realize_ray (hd : d < t) (hn : d < n) {a : Bar p} (hj : 1 ≤ j)
    (ha : a ∈ Orbit.fieldSet p b j) (hz : a ≠ 0) :
    Interior.signed (wholeFrame ht h n d) (wholeFlow hp ht h n d) (p^b) j (teichLift p a) =
      (ray b n d x y j a : ℂ_[p]) := by
  let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
  have hf := (Orbit.field_mem (NeZero.pos b) hj).mp ha
  have hg := Stage.shifted_steps (straight h) a hj
  rw [hf] at hg
  refine (Stage.flow_trace ht hp (Equiv.refl (Positions n d)) (straight h) a hg hf).trans ?_
  rw [ray,signal_pos,one_pow]
  have hw := dilate h ha hz
  exact (same_cube hp ht hg (straight hw) (shrink_place h a) rfl).trans (straight_eq hp ht hw hd hn)

open Function
include hp ht h in
lemma ray_tested (hd : d < t) (hn : d < n) (D : ℕ) :
    Orbit.Tested (ray b n d x y) b D := by
  refine ⟨?_,fun j hj a ha hz => ray_period h hn.le ha hz.1 hj⟩
  intro j hj a ha hz i
  have hh := (Orbit.field_period (NeZero.pos b) hj a).mp ha
  have hr (k : ℕ) : (Orbit.step b)^[k] a ∈ Orbit.fieldSet p b j :=
    (Orbit.field_period (NeZero.pos b) hj _).mpr (hh.apply_iterate k)
  have hs (k : ℕ) := ((Orbit.active_iter b D k a).mpr hz).1
  induction i with
  | zero => rfl
  | succ i ih =>
    refine Eq.trans ?_ ih
    apply Int.cast_injective (α:=ℂ_[p])
    rw [← realize_ray hp ht h hd hn hj (hr (i+1)) (hs _),
      ← realize_ray hp ht h hd hn hj (hr i) (hs _),iterate_succ_apply']
    exact rotate_trace (Stage.flow_morph ht hp (Equiv.refl (Positions n d)) (straight h)) _ hj
      ((Orbit.field_mem (NeZero.pos b) hj).mp (hr i))

def SparseRay (b n d s : ℕ) [NeZero b] (x y : Fin m → Bar p) (R : ℝ) :=
  ∃ (N H : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ j : ℕ, N ≤ j → 1 ≤ j →
    ∃ bad : Finset (Bar p), bad.card ≤ H ∧ ∀ a ∈ Orbit.fieldSet p b j,
      a ≠ 0 → a ∉ bad → |(ray b n d x y j a : ℝ)| ≤ M*(R^s)^j

lemma orbit_avoids {H D : ℕ} (hd : H.factorial ∣ D) (hj : 1 ≤ j)
    {a : Bar p} (ha : a ∈ Orbit.fieldSet p b j) (hz : Orbit.active b D a)
    (bad : Finset (Bar p)) (hb : bad.card ≤ H) :
    ∃ k, (Orbit.step b)^[k] a ∉ bad := by
  have hh := (Orbit.field_period (NeZero.pos b) hj a).mp ha
  let m := minimalPeriod (Orbit.step b) a
  have hm : 0 < m := hh.minimalPeriod_pos hj
  by_contra! hc
  have he : m ≤ bad.card := by
    let f : ℕ → Bar p := fun i => (Orbit.step b)^[i] a
    have hi : Set.InjOn f (range m : Set ℕ) :=
      iterate_injOn_Iio_minimalPeriod.mono (by intro i h;exact mem_range.mp h)
    have hs : (range m).image f ⊆ bad := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hc i
    simpa only [card_image_of_injOn hi,card_range] using card_le_card hs
  have hv : IsPeriodicPt (Orbit.step b) D a :=
    isPeriodicPt_iff_minimalPeriod_dvd.mpr ((Nat.dvd_factorial hm (he.trans hb)).trans hd)
  rw [IsPeriodicPt,IsFixedPt,Orbit.step_iter] at hv
  exact hz.2 hv

lemma ray_controlled (hd : d < t) (hn : d < n) {R : ℝ} (hg : SparseRay b n d s x y R) :
    Orbit.Controlled (ray b n d x y) (wholeFrame ht h n d) (wholeFlow hp ht h n d) b s R := by
  obtain ⟨N,H,M,hm,hg⟩ := hg
  refine ⟨(N+1)*H.factorial,Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _),M,hm,?_⟩
  intro D hD hdv
  have hf := ray_tested hp ht h hd hn D
  refine ⟨hf,fun j hj _ a ha hz => realize_ray hp ht h hd hn hj ha hz.1,?_⟩
  intro j hj h a ha hz
  have hn' := Nat.le_of_dvd hj ((dvd_mul_right (N+1) H.factorial).trans (hdv.trans h))
  obtain ⟨bad,hh,hu⟩ := hg j (by omega) hj
  obtain ⟨k,hk⟩ := orbit_avoids ((dvd_mul_left H.factorial (N+1)).trans hdv) hj ha hz bad hh
  rw [← hf.invariant j hj a ha hz k]
  exact hu _ ((Orbit.field_period (NeZero.pos b) hj _).mpr
    (((Orbit.field_period (NeZero.pos b) hj a).mp ha).apply_iterate k))
      ((Orbit.active_iter b D k a).mpr hz).1 hk

variable {τ : Perm (Fin (t+1))} {D : ℕ} [NeZero D]
variable {r : Finset ℂ_[p]} {u v : ℂ_[p] → ℕ} {z : ℂ_[p]}
include hp ht in
theorem positive_weight (hr : Regular b τ x y)
    (hd : d < t) (hn : t+1 ≤ n) (hD : τ^D = 1)
    (hd₀ : PowerData (signal b n d τ x y) r u v) (hz : z ∈ r) (ha : 0 < u z)
    (hw : Limited p b (n-(t+1)) z)
    {R : ℝ} (hs : 1 ≤ R) (hq : (p:ℝ)^b = R^2)
    (hg : SparseRay (b*D) n d (n-(t+1)) x y (R^D))
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ R^(n-(t+1)) := by
  obtain ⟨φ,hφ,hf,he⟩ := to_witness hp ht hr hd hn hD hd₀ hz ha hw
  have h' := hr.power D
  rw [hD] at h'
  have hq' : (p:ℝ)^(b*D) = (R^D)^2 := by rw [pow_mul,hq,← pow_mul,Nat.mul_comm 2 D,pow_mul]
  have hres := Stage.main_estimate ht hp (Equiv.refl (Positions n d))
    (r:=n) (by simpa) (by simpa) (prior_stage hr) (straight h') hf hφ he (pow_ne_zero D hw.ne)
    (one_le_pow₀ hs) hq' (ray_controlled hp ht h' hd (by omega) hg) ι
  rw [map_pow,norm_pow,← pow_mul R D,Nat.mul_comm D,pow_mul] at hres
  have h₀ := zero_le_one.trans hs
  exact le_of_pow_le_pow_left₀ (NeZero.ne D) (by positivity) hres

end GammaProg.Labels
end


noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
open Joint Interior
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b] {α β : Fin m → Bar p}

namespace Invert
variable {x y : Fin (t+1) → Bar p} {a : Bar p}
variable {I : Type} [Fintype I] {σ : Perm I}

def nodes (x : Fin (t+1) → Bar p) (i : Fin (t+1)) := (x i - x 0)⁻¹

def coeff (x y : Fin (t+1) → Bar p) (n : ℕ) (a : Bar p) (i : Fin (t+1)) :=
  if i = 0 then (a*y 0)⁻¹ else (-nodes x i)^n * y i / y 0

omit [NeZero b] in
lemma split (h : Regular b 1 x y) (ha : a^(p^b) = a) (hz : a ≠ 0) :
    Regular b 1 (nodes x) (coeff x y n a) := by
  have hx (i) : x i^(p^b) = x i := (h.roots i).symm
  have hy (i) : y i^(p^b) = y i := (h.values i).symm
  have hu (i) : nodes x i ^ (p^b) = nodes x i := by
    rw [nodes,inv_pow,sub_pow_char_pow,hx,hx]
  refine ⟨fun i j e => h.distinct (sub_left_inj.mp (inv_injective e)),
    fun i => (hu i).symm,fun i => ?_,fun i => ?_⟩
  · change coeff x y n a i = _
    rw [coeff]
    split
    · rw [inv_pow,mul_pow,ha,hy]
    rw [div_pow,mul_pow,hy,hy,← pow_mul,Nat.mul_comm n,pow_mul,← zero_sub (nodes x i),sub_pow_char_pow,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),hu]
  rw [coeff]
  split
  · exact inv_ne_zero (mul_ne_zero hz (h.units 0))
  rename_i hi
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr
    (inv_ne_zero (sub_ne_zero.mpr (h.distinct.ne hi))))) (h.units i)) (h.units 0)

def turn (h : Regular b 1 x y) (u : Descent.V σ p b) : Descent.V σ p b :=
  ⟨fun i => (u.val i - x 0)⁻¹,fun i => by
    rw [inv_pow,sub_pow_char_pow,← h.roots,← u.property];rfl⟩

def undo (h : Regular b 1 x y) (u : Descent.V σ p b) : Descent.V σ p b :=
  ⟨fun i => (u.val i)⁻¹ + x 0,fun i => by
    rw [add_pow_char_pow,inv_pow,← h.roots,← u.property];rfl⟩

omit [NeZero b] in
lemma at_zero (h : Regular b 1 x y) (u : Descent.V σ p b) :
    (∏ i, ((turn h u).val i - nodes x 0)) = (∏ i, (u.val i - x 0))⁻¹ := by
  simp [turn,nodes,prod_inv_distrib]

omit [NeZero b] in
lemma away (h : Regular b 1 x y) (u : Descent.V σ p b)
    (hu : (∏ i, (u.val i - x 0)) ≠ 0) {j : Fin (t+1)} (hj : j ≠ 0) :
    (∏ i, ((turn h u).val i - nodes x j)) =
      (-nodes x j)^Fintype.card I * (∏ i, (u.val i - x j)) / (∏ i, (u.val i - x 0)) := by
  have hj' := sub_ne_zero.mpr (h.distinct.ne hj)
  have he (i : I) : (turn h u).val i - nodes x j =
      -nodes x j * (u.val i - x j) / (u.val i - x 0) := by
    have hi := (prod_ne_zero_iff.mp hu) i (mem_univ _)
    change (u.val i - x 0)⁻¹ - (x j - x 0)⁻¹ = -(x j - x 0)⁻¹ * _ / _
    field_simp
    ring
  simp_rw [he,prod_div_distrib,prod_mul_distrib,prod_const,card_univ]

lemma good (h : Regular b 1 x y) (hz : a ≠ 0) (u : Descent.V σ p b) :
    u ∈ Table.words σ b x (fun i => a*y i) ↔
    turn h u ∈ Table.words σ b (nodes x) (coeff x y (Fintype.card I) a) := by
  have hf (j : Fin (t+1)) (hj : j ≠ 0) (hu : (∏ i, (u.val i - x 0)) = a*y 0) :
      ((∏ i, ((turn h u).val i - nodes x j)) = coeff x y (Fintype.card I) a j) ↔
      (∏ i, (u.val i - x j)) = a*y j := by
    have hj' := inv_ne_zero (sub_ne_zero.mpr (h.distinct.ne hj))
    have hc : (-nodes x j)^Fintype.card I ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hj')
    have hy := h.units 0
    rw [away h u (hu.trans_ne (mul_ne_zero hz hy)) hj,hu,coeff,ite_eq_right hj]
    rw [div_eq_iff (mul_ne_zero hz hy)]
    have he (c : Bar p) : c * y j / y 0 * (a*y 0) = c * (a*y j) := by field_simp
    rw [he,mul_right_inj' hc]
  simp only [Table.words,Toric.Table.words,mem_filter,mem_univ,true_and]
  constructor
  · intro H j
    by_cases hj : j = 0
    · subst j
      rw [at_zero h u,H 0,coeff,ite_eq_left rfl]
    exact (hf j hj (H 0)).mpr (H j)
  intro H j
  have hu := H 0
  rw [at_zero h u,coeff,ite_eq_left rfl,inv_inj] at hu
  by_cases hj : j = 0
  · subst j;exact hu
  exact (hf j hj hu).mp (H j)

lemma count (h : Regular b 1 x y) (hz : a ≠ 0) (σ : Perm I) :
    (Table.words σ b x (fun i => a*y i)).card =
    (Table.words σ b (nodes x) (coeff x y (Fintype.card I) a)).card := by
  apply card_bij (fun u _ => turn h u)
  · exact fun u hu => (good h hz u).mp hu
  · intro u _ v _ he
    apply Subtype.ext
    funext i
    exact sub_left_inj.mp (inv_injective (congrArg (fun z : Descent.V σ p b => z.val i) he))
  intro u hu
  have he : turn h (undo h u) = u := by
    apply Subtype.ext
    funext i
    simp [turn,undo]
  exact ⟨undo h u,(good h hz _).mpr (he.symm ▸ hu),he⟩

lemma transport (h : Regular b 1 x y) (hz : a ≠ 0) (hd : d ≤ n) :
    measured b n d 1 x (fun i => a*y i) =
    measured b n d 1 (nodes x) (coeff x y n a) := by
  have hh : ordered b n d x (fun i => a*y i) = ordered b n d (nodes x) (coeff x y n a) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [count h hz, Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.add_sub_of_le hd]
  rw [measured,measured,hh]

open GpFruit.Weak
abbrev ix (t : ℕ) := (finSuccEquiv t).symm

lemma estimate (h : Regular b 1 x y) (o : Rows n d) (ht : 2 ≤ t) (hn : t < n) (hd : d < t)
    (h9 : 9 ≤ p^b) (hq : 2*(t+1) ≤ p^b)
    (hr : regular n d 1 (p^b) (x ∘ ix t) (y ∘ ix t)) :
    |(measured b n d 1 x y:ℝ)| ≤ amplitude t o * Real.sqrt ((p^b:ℕ):ℝ) ^ (n-t-1) := by
  obtain ⟨g,hg,hs,hrg,c,_,hv⟩ := h.polys (base p b) (base_card p b) n
  obtain ⟨hm,he⟩ := mem_mon_iff.mp hg
  have hj (z : Bar p) : z ∈ (g.map (base p b)).roots ↔ ∃ j, x j = z := by
    rw [hrg,rootPoly_roots,bag,Multiset.mem_map]
    simp
  have hj' (z : Bar p) : z ∈ (g.map (base p b)).roots ↔ ∃ j, (x ∘ ix t) j = z := by
    rw [hj]
    exact ⟨fun ⟨i,hi⟩ => ⟨(ix t).symm i,by simpa using hi⟩,fun ⟨i,hi⟩ => ⟨ix t i,hi⟩⟩
  have hb := generic_bound (base p b) ht hn hd (by rwa [base_card]) (base_card p b)
    (by rwa [base_card]) hm he hs c (x ∘ ix t) (y ∘ ix t) hj'
    (fun i => congrFun hv.symm (ix t i)) 1 (h.distinct.comp (ix t).injective)
    (fun i => h.roots (ix t i)) (fun i => h.values (ix t i)) (fun i => h.units (ix t i)) o hr
  rw [base_card] at hb
  have hh : d ≤ n := by omega
  rw [← hv,measured_eq (base p b) (base_card p b) hh hs c 1 x hj,Int.cast_mul,Int.cast_mul,
    actual hh g c,abs_mul,abs_mul]
  simpa [Word.twist] using hb

lemma bypass (h : Regular b 1 x y) (o : Rows n d) (ht : 2 ≤ t) (hn : t < n) (hd : d < t)
    (h9 : 9 ≤ p^b) (hq : 2*(t+1) ≤ p^b)
    {H : Perm (Rows n d) → ℕ} (hH : threshold p n d t H) :
    ∃ bad : Finset (Bar p), bad.card ≤ ∑ σ, H σ ∧ ∀ a : Bar p, a^(p^b) = a → a ≠ 0 →
      a ∉ bad → |(measured b n d 1 x (fun i => a*y i):ℝ)| ≤
        amplitude t o * Real.sqrt ((p^b:ℕ):ℝ) ^ (n-t-1) := by
  have hr := split (n:=n) h (one_pow (p^b)) one_ne_zero
  let v (u : FExt p b 1) := (u.val*y 0)⁻¹
  have hi : Function.Injective v := fun u w he =>
    Subtype.ext (mul_right_cancel₀ (h.units 0) (inv_injective he))
  obtain ⟨s,hs,he⟩ := most (base_card p b) (nodes x ∘ ix t) (coeff x y n 1 ∘ ix t)
    1 rfl (hr.distinct.comp (ix t).injective) (fun i => hr.roots (ix t i))
    (fun i => hr.units (ix t i)) v hi (by simp [v]) hH
  refine ⟨s.image Subtype.val,card_image_le.trans hs,fun a ha hz hbad => ?_⟩
  let u : FExt p b 1 := ⟨a,(mem_fqSubfield_of_pos (NeZero.pos b) (le_refl 1)).mpr
    (by rwa [Nat.mul_one])⟩
  have hh := he u (fun hu => hz (congrArg Subtype.val hu)) (fun hu => hbad
    (mem_image.mpr ⟨u,hu,rfl⟩))
  have hh' : Toric.Table.extend none (coeff x y n 1 ∘ ix t) (v u) =
      coeff x y n a ∘ ix t := by
    funext i
    cases i <;> simp [Toric.Table.extend,ix,coeff,v,u]
  rw [hh'] at hh
  rw [transport h hz (by omega : d ≤ n)]
  exact estimate (split h ha hz) o ht hn hd h9 hq hh

theorem sparse (h : Regular b 1 x y) (ht : 2 ≤ t) (hn : t < n) (hd : d < t)
    {R : ℝ} (hs : 1 ≤ R) (hq : (p:ℝ)^b = R^2) :
    SparseRay b n d (n-(t+1)) x y R := by
  let o : Rows n d := Sum.inr ⟨0,by omega⟩
  let _ : Nonempty (Rows n d) := ⟨o⟩
  obtain ⟨H,hH⟩ := threshold_exists p n d t ht
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (9+2*(t+1)) (Fact.out : p.Prime).one_lt
  refine ⟨N,∑ σ, H σ,amplitude t o,amplitude_pos t o,fun j hj hj' => ?_⟩
  let _ : NeZero j := ⟨Nat.ne_of_gt hj'⟩
  have hp := hN.trans_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (hj.trans (Nat.le_mul_of_pos_left j (NeZero.pos b))))
  have hr := h.power j
  rw [one_pow] at hr
  obtain ⟨bad,hb,hg⟩ := bypass hr o ht hn hd (by omega) (by omega) hH
  refine ⟨bad,hb,fun a ha hz hbad => ?_⟩
  have hv := (Orbit.field_mem (NeZero.pos b) hj').mp ha
  rw [← pow_mul] at hv
  have hh := hg a hv hz hbad
  have hr' : 0 ≤ R := zero_le_one.trans hs
  rw [Nat.cast_pow,pow_mul,hq,← pow_mul R 2,Nat.mul_comm 2 j,pow_mul,Real.sqrt_sq
    (pow_nonneg hr' j),← pow_mul R j,Nat.mul_comm j,pow_mul, Nat.sub_sub] at hh
  rw [ray,signal_pos,one_pow]
  exact hh

end Invert

variable {τ : Perm (Fin (t+1))} {D : ℕ} [NeZero D] {x y : Fin (t+1) → Bar p}
variable {r : Finset ℂ_[p]} {u v : ℂ_[p] → ℕ} {z : ℂ_[p]}
variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
theorem positive_sharp (hp : 2 ≤ p) (ht : 2 ≤ t) (hr : Regular b τ x y)
    (hd : d < t) (hn : t+1 ≤ n)
    (hd₀ : PowerData (signal b n d τ x y) r u v) (hz : z ∈ r) (ha : 0 < u z)
    (hw : Limited p b (n-(t+1)) z)
    {R : ℝ} (hs : 1 ≤ R) (hq : (p:ℝ)^b = R^2)
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ R^(n-(t+1)) := by
  let D := orderOf τ
  let _ : NeZero D := ⟨(orderOf_pos τ).ne'⟩
  have hD : τ^D = 1 := pow_orderOf_eq_one τ
  have hr' := hr.power D
  rw [hD] at hr'
  have hq' : (p:ℝ)^(b*D) = (R^D)^2 := by rw [pow_mul,hq,← pow_mul,Nat.mul_comm 2 D,pow_mul]
  exact positive_weight hp (by simp;omega) hr hd hn hD hd₀ hz ha hw hs hq
    (Invert.sparse hr' ht hn hd (one_le_pow₀ hs) hq') ι

theorem positive_all (hp : 2 ≤ p) (ht : 2 ≤ t) (hr : Regular b τ x y)
    (hd : d < t) (hn : t+1 ≤ n)
    (hd₀ : PowerData (signal b n d τ x y) r u v) (hz : z ∈ r) (ha : 0 < u z)
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ Real.sqrt (p^b:ℕ) ^ (n-(t+1)) := by
  have hg := hr.growth (by omega) (show d < t+1 by omega) (n-(t+1))
  rw [Nat.add_sub_of_le hn] at hg
  obtain ⟨σ,hσ⟩ := hd₀.some_low hz (.inl ha.ne') hg ι
  have he := (hd₀.mass_stable σ z).1
  simp only [massAt,ite_eq_left hz] at he
  have hm : σ z ∈ r := by
    by_contra h
    rw [ite_eq_right h] at he
    omega
  rw [ite_eq_left hm] at he
  have hs : 1 ≤ Real.sqrt (p^b:ℕ) := Real.one_le_sqrt.mpr
    (Nat.one_le_cast.mpr (pow_pos (Fact.out : p.Prime).pos _))
  have hq : (p:ℝ)^b = Real.sqrt (p^b:ℕ)^2 := by rw [Real.sq_sqrt (by positivity),Nat.cast_pow]
  have hf := positive_sharp hp ht hr hd hn hd₀ hm (he.symm ▸ ha) hσ hs hq (σ.symm.trans ι)
  simpa only [RingEquiv.trans_apply,RingEquiv.symm_apply_apply] using hf

end GammaProg.Labels
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Sharp
section
/- Rank at the origin, including the last row. -/
section
noncomputable section
open Finset Equiv Module GpFruit.Thin.Ordered GpFruit
open scoped Classical
namespace GammaProg.Full
open GpFruit.Word.Column GpFruit.Word.Slots
variable {A B J K : Type} [Fintype A] [Fintype B] [Field K] [Fintype J] [LinearOrder J]
  {E : ℕ → Finset B} {D : Model.Arrows E K J} {h t d k r : ℕ} {β : J → K}
  {a : B → K} {s : B → Kˣ} {ι : J ↪ Option B}

open Rank
variable [LinearOrder A] [CharZero K]
variable [LinearOrder (Option B)]
variable {D : Model.Arrows (Sigil.shelves B) K J}
    (e : A ≃ Fin d ⊕ Fin (r-d)) (H : Preserves (Sigil.shelves B) D β A 0 h)
open GammaDwork
variable {p : ℕ} [Fact p.Prime]
variable {D₁ : Model.Arrows (Sigil.shelves B) ℂ_[p] J} {b₁ : J → ℂ_[p]}
    {a₁ : B → ℂ_[p]} {s₁ : B → ℂ_[p]ˣ}

theorem exact_component_ext
    (H : Preserves (Sigil.shelves B) D₁ b₁ A 0 h)
    (ha : Rank.Line.Nodes a₁) (hg : Clear a₁ s₁ b₁)
    (hj : Fintype.card J = Fintype.card B+1) (hb : 1 ≤ Fintype.card B)
    (hc : Model.Correct (Sigil.shelves B) a₁ s₁ ι D₁) :
    (finrank ℂ_[p] (Y (Sigil.shelves B) e J ℂ_[p] 0 h 0 ⧸ LinearMap.range (f e H 0)):ℤ) ≤
      Cancel.alt e B J p h := by
  have he := exact_all A ha hg hj hb (shelves_valid B) hc h
  refine rank_from_alt (b:=Fintype.card B) (f e H) ?_ ?_ ?_
  · rw [← hj]; exact all_top e H
  · exact fun t ht => kernel_le e H he (by omega)
  · exact fun t ht _ => image_le e H hb (shelves_valid B) ha hc hj ht

theorem sum_score_ext (hj : Fintype.card J = Fintype.card B+1)
    (hr : Fintype.card B+1 ≤ r) (hb : 1 ≤ Fintype.card B) (hd : d ≤ Fintype.card B)
    (ha : Rank.Line.Nodes a₁) (hg : Clear a₁ s₁ b₁)
    (hc : Model.Correct (Sigil.shelves B) a₁ s₁ ι D₁)
    (u : Finset ℕ) :
    (∑ h ∈ u, finrank ℂ_[p] (Y (Sigil.shelves B) e J ℂ_[p] 0 h 0 ⧸
      LinearMap.range (f e (preserves_full A b₁ h hj rfl hc) 0))) ≤
      Ranks.score (Fintype.card B+1) d (r-(Fintype.card B+1)) := by

  rcases hd.eq_or_lt with hd | hd
  · subst d
    let S := range (r-(Fintype.card B+1)+1)
    have hi (h : ℕ) := exact_component_ext e (preserves_full A b₁ h hj rfl hc) ha hg hj hb hc
    apply Int.ofNat_le.mp
    rw [Nat.cast_sum]
    refine le_trans (sum_le_sum fun i _ => hi i) ?_
    have hn (h : ℕ) : 0 ≤ Cancel.alt e B J p h := (Int.natCast_nonneg _).trans (hi h)
    have hh : ∑ i ∈ u, Cancel.alt e B J p i ≤ ∑ i ∈ S, Cancel.alt e B J p i := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂:=S))
        (fun i _ _ => hn i)) (le_of_eq ?_)
      symm
      apply sum_subset subset_union_right
      intro i _ hu
      exact Cancel.last_stop e p hb hr hj (by simp only [S,mem_range] at hu;omega)
    refine hh.trans ?_
    have hx := Cancel.last_sum e p hb hr hj
    dsimp only at hx
    have hg₀ : 0 ≤ ∑ i ∈ S, Cancel.alt e B J p i := sum_nonneg fun i _ => hn i
    unfold S at *
    rw [Ranks.score,ite_eq_left rfl,Nat.add_sub_cancel]
    omega
  · rw [Ranks.score,ite_eq_right (by omega : d+1 ≠ Fintype.card B+1),Nat.sub_zero]
    exact sum_bound e hj hr hd ha hg hc u
end Full
end GammaProg
end
end
section
noncomputable section
open Finset Equiv GammaDwork GammaProg Module
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Bridge Rank.Tate Thin.Ordered Word Silent.Tate
variable {p d k h r : ℕ} [Fact p.Prime] {A B V : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
variable {e : A ≃ Fin d ⊕ Fin k} {hb : 1 ≤ Fintype.card B} {S : Stage p B}
    {F : Sheet p A B 0 →L[ℂ_[p]] V}
variable [LinearOrder (Option B)] [LinearOrder A] {e' : A ≃ Fin d ⊕ Fin (r-d)}

theorem Witness.zero_score (H : Witness e' hb S 0 F)
    (hr : Fintype.card B + 1 ≤ r) (hd : d ≤ Fintype.card B) :
    Nuclear.Within F.toLinearMap.range
      (Ranks.score (Fintype.card B+1) d (r-(Fintype.card B+1))) := by
  let φ := (padicValSubring p).subtype
  apply bounded_spans
  intro h
  obtain ⟨hf,hm⟩ := Witness.levels (β:=0) H h
  exact ⟨hf,hm.trans (Full.sum_score_ext e' Fintype.card_option hr hb hd
    (Fiber.Symbol.alpha_nodes φ S) (Or.inr rfl) (stencil_correct hb S φ) (range h))⟩
end GpFruit.Stage
end
end
section
noncomputable section
open Finset GammaDwork Equiv
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Flat GammaProg GammaProg.Stairs GammaProg.Joint
open Interior Silent.Tate Digits
open Nuclear.Cube.Bridge (Letters heights measure)
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)

variable {A} [LinearOrder (Option B)] (e : A ≃ Fin d ⊕ Fin l)

variable {r : ℕ} [LinearOrder A] (e' : A ≃ Fin d ⊕ Fin (r-d))

lemma lowest_bound_ext (hr : Fintype.card B + 1 ≤ r) (hd : d ≤ Fintype.card B) :
    Nuclear.Within (ladder hb S e').frame.Z.toLinearMap.range
      (Ranks.score (Fintype.card B+1) d (r-(Fintype.card B+1))) := by
  apply ((lowest_witness hb S e').zero_score hr hd).sub
  rintro _ ⟨x,rfl⟩
  let y : Rank.Tate.Ball p (Room A B 0) := (storey hb S e').get 0 x
  refine ⟨get (origin (Option B)) y,?_⟩
  change (ladder hb S e').frame.Z ((storey hb S e').join 0 (put _ (get _ y))) = _
  rw [Data.put_origin]
  exact (ladder hb S e').concentrated x
lemma sown_ext (hr : Fintype.card B + 1 ≤ r) (hd : d ≤ Fintype.card B) :
    (ladder hb S e').frame.Seeds where
  base := (lowest_bound_ext hb S e' hr hd).1
  extend s := by
    let T := storey hb S e'
    let a (k : Block.tags T.X) : ℕ := (initial A B k.1).height k.2
    let n := s.sup a
    refine ⟨(range (T.N+1)).sigma (picks hb S e' n),?_,?_⟩
    · rintro ⟨t,j⟩ hj
      apply mem_sigma.mpr
      refine ⟨mem_range.mpr ?_,?_⟩
      · change t < Fintype.card (Option B) + 1
        exact Nat.lt_succ_of_le (j.1.property ▸ card_le_univ j.1.val)
      change j ∈ ((initial A B t).cut n).low
      apply (((initial A B t).cut n).mem _).mpr
      exact le_trans (le_of_eq ((initial A B t).value n j)) (le_sup (f:=a) hj)
    have he : crop hb S e' n = fun t => truncProj (picks hb S e' n t) :=
      funext (picks_eq hb S e' n)
    have hs := (crop_valid hb S e' n).stable
    rw [he,Tower.cut_diag] at hs
    exact hs

lemma prepared_ext (hs : S.Past) (hr : Fintype.card B + 1 ≤ r) (hd : d ≤ Fintype.card B) :
    (Deformed.ladder hb S e').frame.Prepared where
  base := (Deformed.finite_via hb S e' hs hr (fun _ _ hw => hw.zero_score hr hd)).1
  reference := ⟨_,sown_ext hb S e' hr hd,Deformed.related hb S e'⟩
end Stage
end GpFruit
end
end
noncomputable section
open Finset GammaDwork Equiv
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Flat GammaProg GammaProg.Stairs GammaProg.Joint
open Interior Silent.Tate Digits
open Nuclear.Cube.Bridge (Letters heights measure)
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)

variable {n m : ℕ} {S D H : Stage p B} {π τ : Perm (Option B)} {I : Finset (Option B)}

variable [LinearOrder (Option B)] (hp : 2 ≤ p) [NeZero n]

variable {A} (e : A ≃ Fin d ⊕ Fin l)

open Block
variable {φ : Sheet p A B 0 →L[ℂ_[p]] ℂ_[p]} {z : ℂ_[p]}

lemma main_estimate_ext [LinearOrder A] {r s : ℕ} (e' : A ≃ Fin d ⊕ Fin (r-d))
    (hr : Fintype.card B + 1 ≤ r) (hd : d ≤ Fintype.card B)
    (hc₀ : S.Past) (h : Steps S S n 1) (hf : Direct e' hb S φ) (hn : φ ≠ 0)
    (he : ∀ x, φ (transfer A hp hb S S n 1 0 ∅ x) = z * φ x) (hz : z ≠ 0)
    {R : ℝ} (hs : 1 ≤ R) (hq : (p:ℝ)^n = R^2)
    {Y : ℕ → Bar p → ℤ}
    (hc : Orbit.Controlled Y (Deformed.ladder hb S e').frame (flow hb hp e' h) n s R)
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ R^s :=
  Orbit.amplify Y (NeZero.pos n) (flow_morph hb hp e' h) (flow_rule hb hp e' h)
    (prepared_ext hb S e' hc₀ hr hd) (Direct.bottom hb e' hf hn) (bottom_eigen hb hp e' h he) hz hs hq hc ι

end GpFruit.Stage
end
/- LiftPositive -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
open GammaProg.Ranks
variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
variable {D : ℕ} [NeZero D]
variable {r : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} {z : ℂ_[p]}


open GpFruit.Rank.Tate
open GpFruit.Digits (send)
theorem to_witness_ext (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y)
    (hd : d ≤ t) (hn : t+1 ≤ n) (hD : τ^D = 1)
    (hd₀ : PowerData (probe b n d τ x y) r a c) (hz : z ∈ r) (ha : 0 < a z)
    (hw : Limited p b (n-(t+1)) z) :
    let S := place h.distinct y 0
    ∃ φ : Stage.Sheet p (Positions n d) (Fin t) 0 →L[ℂ_[p]] ℂ_[p],
      φ ≠ 0 ∧ Stage.Direct (Equiv.refl (Positions n d)) ht S φ ∧
      ∀ v, φ (Stage.transfer _ hp ht S S (b*D) 1 0 ∅ v) = z^D * φ v := by
  let C := board n d hp ht h
  let w := z⁻¹ * sign p τ n
  have hm : 0 < C.total.folded.even.dim w - C.total.folded.odd.dim w := by
    rw [((signed_probe h hp ht hd (by omega : d < n)).orders hd₀ hz).1,scale_dim,scale_dim] at ha
    exact ha
  have hl : 1 < ‖w⁻¹‖ * GpFruit.radius p (n-(t+1))^b := by
    unfold w
    rw [norm_inv,norm_mul,norm_inv,sign_norm,mul_one,inv_inv]
    exact hw
  have hb := Stage.ground_ext ht (place h.distinct y 0)
    (r:=n) (d:=d) (Equiv.refl (Positions n d)) (prior_stage h)
    (by simpa) (by simpa) C rfl rfl
  have hall := board_high hp ht h (by omega : d ≤ n) hn
  obtain ⟨φ,hφ,hk,hdiff,he⟩ := C.positive_dual none hb (pow_pos (GpFruit.radius_pos _ _) _)
    (hall false) (hall true) (mul_ne_zero (inv_ne_zero hw.ne) (sign_ne _ _ _)) hl hm
  exact ⟨φ,hφ,Stage.of_edges _ ht _ φ hk hdiff,by
    intro v
    have hi := scalar_iterate C φ he D v
    have hm' := (board_runs (n:=n) (d:=d) hp ht h D).iter 0 ∅ rfl
    change (board n d hp ht (h.power D)).T 0 ∅ = C.iterate 0 ∅ D at hm'
    rw [← hm',inv_pow,show w^D = (z^D)⁻¹ by unfold w; rw [mul_pow,
      sign_split p n hD,mul_one,inv_pow],inv_inv] at hi
    change φ (Stage.transfer _ hp ht (place h.distinct y 0) (place h.distinct y 0)
      (b*D) (rotate (τ^D)) 0 ∅ v) = _ at hi
    rwa [show rotate (τ^D) = 1 by ext i; simp [hD,rotate,permCongr_apply]] at hi⟩
end GammaProg.Labels
end
end

/- The ray of the corrected trace. -/
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
open Joint Interior
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b] {α β : Fin m → Bar p}
variable {x y : Fin (t+1) → Bar p}

def ray_ext (b n d : ℕ) [NeZero b] (x y : Fin (t+1) → Bar p) (j : ℕ) (a : Bar p) :=
  probe b n d 1 x (fun i => a * y i) j

lemma ray_period_ext (h : Regular b 1 x y) (hd : d ≤ n) {a : Bar p}
    (ha : a ∈ Orbit.fieldSet p b j) (hz : a ≠ 0) (hj : 1 ≤ j) :
    Orbit.PeriodicSum (fun i => ray_ext b n d x y (j*i) a) := by
  by_cases he : d = t
  · subst d
    have hs := Orbit.PeriodicSum.sum (range t)
      (fun i k => (-1:ℤ)^i * ray b n i x y (j*k) a)
      fun i hi => (ray_period h ((mem_range.mp hi).le.trans hd) ha hz hj).mult _
    refine (hs.mult (-((-1:ℤ)^t))).congr fun k _ => ?_
    simp only [ray_ext,probe_eq,crown,ray,neg_mul,mul_neg]
  simp only [ray_ext,probe,ite_eq_right he]
  exact ray_period h hd ha hz hj

variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
variable (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b 1 x y)


lemma straight_eq_ext {r : ℕ} [NeZero r] (hr : Regular r 1 x y)
    (hd : d ≤ t) (hn : d < n) :
    (Stage.cube (Equiv.refl (Positions n d)) hp ht (straight hr)).alternating 1 =
      (probe r n d 1 x y 1 : ℂ_[p]) := by
  refine (same_cube hp ht (straight hr) (place_cycle hr.based) rfl
    (by ext i; simp [rotate,permCongr_apply])).trans ?_
  have hh := signed_probe hr hp ht hd hn 1 le_rfl
  have hs : sign p (1 : Perm (Fin (t+1))) n = 1 := by simp [sign,Marked.twist]
  rw [scale_trace,scale_trace,hs,one_pow,one_mul,one_mul] at hh
  let C := board n d hp ht hr
  exact ((C.total.trace_eq (le_refl 1)).trans (C.trace_eq (le_refl 1))).symm.trans hh.symm

lemma realize_ray_ext (hd : d ≤ t) (hn : d < n) {a : Bar p} (hj : 1 ≤ j)
    (ha : a ∈ Orbit.fieldSet p b j) (hz : a ≠ 0) :
    Interior.signed (wholeFrame ht h n d) (wholeFlow hp ht h n d) (p^b) j (teichLift p a) =
      (ray_ext b n d x y j a : ℂ_[p]) := by
  let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
  have hf := (Orbit.field_mem (NeZero.pos b) hj).mp ha
  have hg := Stage.shifted_steps (straight h) a hj
  rw [hf] at hg
  refine (Stage.flow_trace ht hp (Equiv.refl (Positions n d)) (straight h) a hg hf).trans ?_
  have hu := probe_power (b:=b) (n:=n) (d:=d) (τ:=1) (x:=x) (y:=fun i => a*y i) j
  rw [one_pow] at hu
  rw [ray_ext,← hu]
  have hw := dilate h ha hz
  exact (same_cube hp ht hg (straight hw) (shrink_place h a) rfl).trans (straight_eq_ext hp ht hw hd hn)

open Function
include hp ht h in
lemma ray_tested_ext (hd : d ≤ t) (hn : d < n) (D : ℕ) :
    Orbit.Tested (ray_ext b n d x y) b D := by
  refine ⟨?_,fun j hj a ha hz => ray_period_ext h hn.le ha hz.1 hj⟩
  intro j hj a ha hz i
  have hh := (Orbit.field_period (NeZero.pos b) hj a).mp ha
  have hr (k : ℕ) : (Orbit.step b)^[k] a ∈ Orbit.fieldSet p b j :=
    (Orbit.field_period (NeZero.pos b) hj _).mpr (hh.apply_iterate k)
  have hs (k : ℕ) := ((Orbit.active_iter b D k a).mpr hz).1
  induction i with
  | zero => rfl
  | succ i ih =>
    refine Eq.trans ?_ ih
    apply Int.cast_injective (α:=ℂ_[p])
    rw [← realize_ray_ext hp ht h hd hn hj (hr (i+1)) (hs _),
      ← realize_ray_ext hp ht h hd hn hj (hr i) (hs _),iterate_succ_apply']
    exact rotate_trace (Stage.flow_morph ht hp (Equiv.refl (Positions n d)) (straight h)) _ hj
      ((Orbit.field_mem (NeZero.pos b) hj).mp (hr i))

def SparseRay_ext (b n d s : ℕ) [NeZero b] (x y : Fin (t+1) → Bar p) (R : ℝ) :=
  ∃ (N H : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ j : ℕ, N ≤ j → 1 ≤ j →
    ∃ bad : Finset (Bar p), bad.card ≤ H ∧ ∀ a ∈ Orbit.fieldSet p b j,
      a ≠ 0 → a ∉ bad → |(ray_ext b n d x y j a : ℝ)| ≤ M*(R^s)^j

lemma ray_controlled_ext (hd : d ≤ t) (hn : d < n) {R : ℝ} (hg : SparseRay_ext b n d s x y R) :
    Orbit.Controlled (ray_ext b n d x y) (wholeFrame ht h n d) (wholeFlow hp ht h n d) b s R := by
  obtain ⟨N,H,M,hm,hg⟩ := hg
  refine ⟨(N+1)*H.factorial,Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _),M,hm,?_⟩
  intro D hD hdv
  have hf := ray_tested_ext hp ht h hd hn D
  refine ⟨hf,fun j hj _ a ha hz => realize_ray_ext hp ht h hd hn hj ha hz.1,?_⟩
  intro j hj h a ha hz
  have hn' := Nat.le_of_dvd hj ((dvd_mul_right (N+1) H.factorial).trans (hdv.trans h))
  obtain ⟨bad,hh,hu⟩ := hg j (by omega) hj
  obtain ⟨k,hk⟩ := orbit_avoids ((dvd_mul_left H.factorial (N+1)).trans hdv) hj ha hz bad hh
  rw [← hf.invariant j hj a ha hz k]
  exact hu _ ((Orbit.field_period (NeZero.pos b) hj _).mpr
    (((Orbit.field_period (NeZero.pos b) hj a).mp ha).apply_iterate k))
      ((Orbit.active_iter b D k a).mpr hz).1 hk

variable {τ : Perm (Fin (t+1))} {D : ℕ} [NeZero D]
variable {r : Finset ℂ_[p]} {u v : ℂ_[p] → ℕ} {z : ℂ_[p]}
include hp ht in
theorem positive_weight_ext (hr : Regular b τ x y)
    (hd : d ≤ t) (hn : t+1 ≤ n) (hD : τ^D = 1)
    (hd₀ : PowerData (probe b n d τ x y) r u v) (hz : z ∈ r) (ha : 0 < u z)
    (hw : Limited p b (n-(t+1)) z)
    {R : ℝ} (hs : 1 ≤ R) (hq : (p:ℝ)^b = R^2)
    (hg : SparseRay_ext (b*D) n d (n-(t+1)) x y (R^D))
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ R^(n-(t+1)) := by
  obtain ⟨φ,hφ,hf,he⟩ := to_witness_ext hp ht hr hd hn hD hd₀ hz ha hw
  have h' := hr.power D
  rw [hD] at h'
  have hq' : (p:ℝ)^(b*D) = (R^D)^2 := by rw [pow_mul,hq,← pow_mul,Nat.mul_comm 2 D,pow_mul]
  have hres := Stage.main_estimate_ext ht hp (Equiv.refl (Positions n d))
    (r:=n) (by simpa) (by simpa) (prior_stage hr) (straight h') hf hφ he (pow_ne_zero D hw.ne)
    (one_le_pow₀ hs) hq' (ray_controlled_ext hp ht h' hd (by omega) hg) ι
  rw [map_pow,norm_pow,← pow_mul R D,Nat.mul_comm D,pow_mul] at hres
  have h₀ := zero_le_one.trans hs
  exact le_of_pow_le_pow_left₀ (NeZero.ne D) (by positivity) hres
end GammaProg.Labels
end

/- Estimates away from a bounded set of scalars. -/
section
open Finset GammaDwork Polynomial GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Weak
open Descent Table

variable {K J : Type} [Field K] [Fintype K] [Fintype J]
variable {p b r d m : ℕ} [Fact p.Prime] [NeZero b]
variable {g a : K[X]} (f : K →+* Bar p)
theorem generic_bound_ext (hm : 1 ≤ m) (hmr : m < r) (hd : d ≤ m)
    (h9 : 9 ≤ Fintype.card K) (hc : Fintype.card K = p^b) (hq : 2*(m+1) ≤ Fintype.card K)
    (hg : g.Monic) (hdeg : g.natDegree = m+1) [DecidableEq K] (hs : Squarefree g)
    (a : K[X]) (α β : Option (Fin m) → Bar p)
    (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z)
    (hβ : ∀ j, β j = (-1 : Bar p) ^ r * eval (α j) (a.map f))
    (τ : Equiv.Perm (Option (Fin m))) (hi : Function.Injective α)
    (ha : invariant τ (p^b) α) (hv : invariant τ (p^b) β) (hn : ∀ j, β j ≠ 0)
    (o : Rows r d) (hreg : regular r d τ (p^b) α β) :
    |GammaProg.prog r d g a| ≤ amplitude m o * Real.sqrt (Fintype.card K:ℝ) ^ (r-m-1) := by
  have hdr : d ≤ r := by omega
  have hcard := card_rows hdr
  have hJ : m+1 = Fintype.card (Option (Fin m)) := by simp
  let _ : Nontrivial (Rows r d) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let _ : Nonempty (Fin m) := Fintype.card_pos_iff.mp (by simp; omega)
  let W (i : Equiv.Perm (Fin d)) (j : Equiv.Perm (Fin (r-d))) : ℂ :=
    (words (Equiv.sumCongr i j) b α β).card
  let T (i : Equiv.Perm (Fin d)) (j : Equiv.Perm (Fin (r-d))) : ℂ :=
    (Silent.goodWords (Equiv.sumCongr i j) b α).card
  let M : ℂ := Fintype.card (Silent.UnitsV τ p b)
  let D := Sparse.constant o (Fin m) (Option (Fin m))
  have hx := congrArg (fun x : ℤ => (x:ℂ)) (GammaProg.Word.signedClass_words f hc hdr hs a α β hα hβ)
  have hy := congrArg (fun x : ℤ => (x:ℂ)) (GammaProg.Word.copSum_goodWords f hc hdr hs α hα)
  push_cast at hx hy
  have he : ‖(GammaProg.signedClass r d g a:ℂ)-(GammaProg.Word.copSum r d g:ℂ)/M‖ ≤
      D * Real.sqrt (Fintype.card K:ℝ) ^ (r-m-1) := by
    refine GammaProg.Word.average W T hx hy ?_
    intro i j
    have hw := Sparse.word_bound o (Equiv.sumCongr i j) τ hv hn
      (by simp : Fintype.card (Fin m) + 1 = Fintype.card (Option (Fin m)))
      ha hi (hreg _)
    rw [hcard,← hJ,← hc,← Nat.sub_sub] at hw
    exact hw
  have hu : ‖(GammaProg.Word.copSum r d g:ℂ)/M‖ ≤ GammaProg.Word.centerCost m (r-(m+1)) d :=
    by
      have hw := GammaProg.Word.uniform (by omega : 1 ≤ m) hd hg hdeg τ hJ h9 hq hc (r-(m+1))
      rw [Nat.add_sub_of_le hmr] at hw
      exact hw
  have h₁ : 1 ≤ Real.sqrt (Fintype.card K:ℝ) :=
    Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have h₂ : 0 ≤ GammaProg.Word.centerCost m (r-(m+1)) d := by unfold GammaProg.Word.centerCost; positivity
  rw [← GammaProg.actual hdr g a,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_intCast,
    amplitude,add_mul]
  exact (norm_le_norm_sub_add _ ((GammaProg.Word.copSum r d g:ℂ)/M)).trans
    (add_le_add he (hu.trans (le_mul_of_one_le_right h₂ (one_le_pow₀ h₁))))
lemma threshold_exists_ext (p r d m : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    [Nonempty (Rows r d)] : ∃ H, threshold p r d m H := by
  have h (σ : Equiv.Perm (Rows r d)) := few_excluded (Fin m) (none : Option (Fin m))
    (by rw [Fintype.card_option,Fintype.card_fin]; omega) (by simp)
    (padicResidueLift p) σ
  exact ⟨fun σ => (h σ).choose,fun σ => (h σ).choose_spec⟩
end GpFruit.Weak
end
end
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
open Joint Interior
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b] {α β : Fin m → Bar p}

namespace Invert
variable {x y : Fin (t+1) → Bar p} {a : Bar p}
variable {I : Type} [Fintype I] {σ : Perm I}
open GpFruit.Weak
lemma estimate_ext (h : Regular b 1 x y) (o : Rows n d) (ht : 1 ≤ t) (hn : t < n) (hd : d ≤ t)
    (h9 : 9 ≤ p^b) (hq : 2*(t+1) ≤ p^b)
    (hr : regular n d 1 (p^b) (x ∘ ix t) (y ∘ ix t)) :
    |(measured b n d 1 x y:ℝ)| ≤ amplitude t o * Real.sqrt ((p^b:ℕ):ℝ) ^ (n-t-1) := by
  obtain ⟨g,hg,hs,hrg,c,_,hv⟩ := h.polys (base p b) (base_card p b) n
  obtain ⟨hm,he⟩ := mem_mon_iff.mp hg
  have hj (z : Bar p) : z ∈ (g.map (base p b)).roots ↔ ∃ j, x j = z := by
    rw [hrg,rootPoly_roots,bag,Multiset.mem_map]
    simp
  have hj' (z : Bar p) : z ∈ (g.map (base p b)).roots ↔ ∃ j, (x ∘ ix t) j = z := by
    rw [hj]
    exact ⟨fun ⟨i,hi⟩ => ⟨(ix t).symm i,by simpa using hi⟩,fun ⟨i,hi⟩ => ⟨ix t i,hi⟩⟩
  have hb := generic_bound_ext (base p b) ht hn hd (by rwa [base_card]) (base_card p b)
    (by rwa [base_card]) hm he hs c (x ∘ ix t) (y ∘ ix t) hj'
    (fun i => congrFun hv.symm (ix t i)) 1 (h.distinct.comp (ix t).injective)
    (fun i => h.roots (ix t i)) (fun i => h.values (ix t i)) (fun i => h.units (ix t i)) o hr
  rw [base_card] at hb
  have hh : d ≤ n := by omega
  rw [← hv,measured_eq (base p b) (base_card p b) hh hs c 1 x hj,Int.cast_mul,Int.cast_mul,
    actual hh g c,abs_mul,abs_mul]
  simpa [Word.twist] using hb

lemma bypass_ext (h : Regular b 1 x y) (o : Rows n d) (ht : 1 ≤ t) (hn : t < n) (hd : d ≤ t)
    (h9 : 9 ≤ p^b) (hq : 2*(t+1) ≤ p^b)
    {H : Perm (Rows n d) → ℕ} (hH : threshold p n d t H) :
    ∃ bad : Finset (Bar p), bad.card ≤ ∑ σ, H σ ∧ ∀ a : Bar p, a^(p^b) = a → a ≠ 0 →
      a ∉ bad → |(measured b n d 1 x (fun i => a*y i):ℝ)| ≤
        amplitude t o * Real.sqrt ((p^b:ℕ):ℝ) ^ (n-t-1) := by
  have hr := split (n:=n) h (one_pow (p^b)) one_ne_zero
  let v (u : FExt p b 1) := (u.val*y 0)⁻¹
  have hi : Function.Injective v := fun u w he =>
    Subtype.ext (mul_right_cancel₀ (h.units 0) (inv_injective he))
  obtain ⟨s,hs,he⟩ := most (base_card p b) (nodes x ∘ ix t) (coeff x y n 1 ∘ ix t)
    1 rfl (hr.distinct.comp (ix t).injective) (fun i => hr.roots (ix t i))
    (fun i => hr.units (ix t i)) v hi (by simp [v]) hH
  refine ⟨s.image Subtype.val,card_image_le.trans hs,fun a ha hz hbad => ?_⟩
  let u : FExt p b 1 := ⟨a,(mem_fqSubfield_of_pos (NeZero.pos b) (le_refl 1)).mpr
    (by rwa [Nat.mul_one])⟩
  have hh := he u (fun hu => hz (congrArg Subtype.val hu)) (fun hu => hbad
    (mem_image.mpr ⟨u,hu,rfl⟩))
  have hh' : Toric.Table.extend none (coeff x y n 1 ∘ ix t) (v u) =
      coeff x y n a ∘ ix t := by
    funext i
    cases i <;> simp [Toric.Table.extend,ix,coeff,v,u]
  rw [hh'] at hh
  rw [transport h hz (by omega : d ≤ n)]
  exact estimate_ext (split h ha hz) o ht hn hd h9 hq hh

theorem sparse_ext (h : Regular b 1 x y) (ht : 1 ≤ t) (hn : t < n) (hd : d ≤ t)
    {R : ℝ} (hs : 1 ≤ R) (hq : (p:ℝ)^b = R^2) :
    SparseRay_ext b n d (n-(t+1)) x y R := by
  let o : Rows n d := Sum.inr ⟨0,by omega⟩
  let _ : Nonempty (Rows n d) := ⟨o⟩
  obtain ⟨H,hH⟩ := threshold_exists_ext p n d t ht
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (9+2*(t+1)) (Fact.out : p.Prime).one_lt
  let C : ℝ := ((t+(n-(t+1))).choose (n-(t+1)) : ℕ)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨N,∑ σ, H σ,amplitude t o + C,add_nonneg (amplitude_pos t o) hc,fun j hj hj' => ?_⟩
  let _ : NeZero j := ⟨Nat.ne_of_gt hj'⟩
  have hp := hN.trans_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (hj.trans (Nat.le_mul_of_pos_left j (NeZero.pos b))))
  have hr := h.power j
  rw [one_pow] at hr
  obtain ⟨bad,hb,hg⟩ := bypass_ext hr o ht hn hd (by omega) (by omega) hH
  refine ⟨bad,hb,fun a ha hz hbad => ?_⟩
  have hv := (Orbit.field_mem (NeZero.pos b) hj').mp ha
  rw [← pow_mul] at hv
  have hh := hg a hv hz hbad
  have hr' : 0 ≤ R := zero_le_one.trans hs
  rw [Nat.cast_pow,pow_mul,hq,← pow_mul R 2,Nat.mul_comm 2 j,pow_mul,Real.sqrt_sq
    (pow_nonneg hr' j),← pow_mul R j,Nat.mul_comm j,pow_mul, Nat.sub_sub] at hh
  have hi : |(signal b n d 1 x (fun i => a*y i) j:ℝ)| ≤
      amplitude t o * (R^(n-(t+1)))^j := by
    rw [signal_pos,one_pow]
    exact hh
  have hc' : |(signal b n d 1 x (fun i => a*y i) j:ℝ) - (ray_ext b n d x y j a:ℝ)| ≤ C := by
    rw [ray_ext]
    rcases hd.eq_or_lt with hd|hd
    · subst d
      have hdist := probe_distance (dilate h ha hz) (n-(t+1))
      rw [Nat.add_sub_of_le hn] at hdist
      have hu := probe_power (b:=b) (n:=n) (d:=t) (τ:=1) (x:=x) (y:=fun i => a*y i) j
      have hw := signal_power (b:=b) (n:=n) (d:=t) (j:=j) (π:=1) (α:=x) (β:=fun i => a*y i) 1
      rw [one_pow] at hu
      rw [one_pow,mul_one] at hw
      rwa [← hu,← hw]
    rw [probe_lt hd,sub_self,abs_zero]
    exact hc
  rw [add_mul]
  have hu := hc'.trans (le_mul_of_one_le_right hc (show 1 ≤ (R^(n-(t+1)))^j from one_le_pow₀ (one_le_pow₀ hs)))
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp hi).1,(abs_le.mp hu).2],
    by linarith [(abs_le.mp hi).2,(abs_le.mp hu).1]⟩)

end Invert

variable {τ : Perm (Fin (t+1))} {D : ℕ} [NeZero D] {x y : Fin (t+1) → Bar p}
variable {r : Finset ℂ_[p]} {u v : ℂ_[p] → ℕ} {z : ℂ_[p]}
variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
theorem positive_sharp_ext (hp : 2 ≤ p) (ht : 1 ≤ t) (hr : Regular b τ x y)
    (hd : d ≤ t) (hn : t+1 ≤ n)
    (hd₀ : PowerData (probe b n d τ x y) r u v) (hz : z ∈ r) (ha : 0 < u z)
    (hw : Limited p b (n-(t+1)) z)
    {R : ℝ} (hs : 1 ≤ R) (hq : (p:ℝ)^b = R^2)
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ R^(n-(t+1)) := by
  let D := orderOf τ
  let _ : NeZero D := ⟨(orderOf_pos τ).ne'⟩
  have hD : τ^D = 1 := pow_orderOf_eq_one τ
  have hr' := hr.power D
  rw [hD] at hr'
  have hq' : (p:ℝ)^(b*D) = (R^D)^2 := by rw [pow_mul,hq,← pow_mul,Nat.mul_comm 2 D,pow_mul]
  exact positive_weight_ext hp (by simp;omega) hr hd hn hD hd₀ hz ha hw hs hq
    (Invert.sparse_ext hr' ht hn hd (one_le_pow₀ hs) hq') ι

theorem positive_all_ext (hp : 2 ≤ p) (ht : 1 ≤ t) (hr : Regular b τ x y)
    (hd : d ≤ t) (hn : t+1 ≤ n)
    (hd₀ : PowerData (probe b n d τ x y) r u v) (hz : z ∈ r) (ha : 0 < u z)
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ Real.sqrt (p^b:ℕ) ^ (n-(t+1)) := by
  have hg := growth_probe hr ht hd (n-(t+1))
  rw [Nat.add_sub_of_le hn] at hg
  obtain ⟨σ,hσ⟩ := hd₀.some_low hz (.inl ha.ne') hg ι
  have he := (hd₀.mass_stable σ z).1
  simp only [massAt,ite_eq_left hz] at he
  have hm : σ z ∈ r := by
    by_contra h
    rw [ite_eq_right h] at he
    omega
  rw [ite_eq_left hm] at he
  have hs : 1 ≤ Real.sqrt (p^b:ℕ) := Real.one_le_sqrt.mpr
    (Nat.one_le_cast.mpr (pow_pos (Fact.out : p.Prime).pos _))
  have hq : (p:ℝ)^b = Real.sqrt (p^b:ℕ)^2 := by rw [Real.sq_sqrt (by positivity),Nat.cast_pow]
  have hf := positive_sharp_ext hp ht hr hd hn hd₀ hm (he.symm ▸ ha) hσ hs hq (σ.symm.trans ι)
  simpa only [RingEquiv.trans_apply,RingEquiv.symm_apply_apply] using hf
end GammaProg.Labels
end

end
