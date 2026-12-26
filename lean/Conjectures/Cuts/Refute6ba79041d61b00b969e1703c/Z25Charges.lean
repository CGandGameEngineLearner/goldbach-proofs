import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z24Clock

section PartCharges
noncomputable section
namespace Shape
open Quarter
open scoped Classical
variable {K k j : ℕ} {ω : Pick K}

lemma Scale.bpos (h : Scale K) : 0 < base K :=
  lt_of_le_of_ne (by positivity) (by
    intro h0
    have hh := h.Lpos
    rw [blockL,←h0,Real.log_zero] at hh; exact (lt_irrefl _ hh))
lemma Scale.bexp (h : Scale K) : base K = Real.exp (blockL K) := (Real.exp_log h.bpos).symm
lemma Scale.kexp (h : Scale K) : (K:ℝ) = Real.exp (blockL K/2) := by
  have hk : 0 < (K:ℝ) := by
    have h0 := h.bpos;unfold base at h0;rw [Nat.cast_pow] at h0
    exact lt_of_le_of_ne (Nat.cast_nonneg _) fun he => by rw [←he] at h0;norm_num at h0
  rw [blockL,base,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num),
    Real.exp_log hk]
lemma Scale.root_exp (h : Scale K) : Real.sqrt (K:ℝ) = Real.exp (blockL K/4) := by
  rw [h.kexp,Real.sqrt_eq_rpow,Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1;ring
lemma Scale.qex (h : Scale K) : quiet K = Real.exp (dust * blockL K) := by
  rw [quiet,Real.rpow_def_of_pos h.bpos,blockL,mul_comm]
lemma Scale.gex (h : Scale K) : gate K = Real.exp (rho*blockL K) := by
  rw [gate,Real.rpow_def_of_pos h.bpos,blockL,mul_comm]
lemma Scale.qpow (h : Scale K) (j : ℕ) : quiet K ^ j = Real.exp (dust * ledge K j) := by
  rw [h.qex,←Real.exp_nat_mul];unfold ledge;congr 1;ring
lemma Scale.bpow (h : Scale K) (j : ℕ) : base K ^ j = Real.exp (ledge K j) := by
  rw [h.bexp,←Real.exp_nat_mul,ledge]
lemma Scale.qabsorbs (h : Scale K) (hj : 1 ≤ j) {x : ℝ} (hh : x ≤ quiet K) :
    x ≤ Real.exp (dust * ledge K j) := by
  rw [←h.qpow]
  exact hh.trans (le_self_pow₀ h.qone (by omega))

def fund (K j : ℕ) := fixBound K (quiet K) (gate K) j
lemma Scale.fund_pos (h : Scale K) (j : ℕ) : 0 < fund K j := by
  rw [fund,fixBound,bigBase,sbase,h.root_exp,h.qex,h.gex];positivity

lemma Scale.fund_le (h : Scale K) (hj : 1 ≤ j) :
    fund K j * tax ≤ Real.exp ((1/4+fat/10)*(age K j:ℝ)) := by
  have h0 := h.fund_pos j
  have h1 : fund K j ≤ Real.exp ((1/4+2*dust+5*rho)*ledge K j) := by
    have hh : 40*bigBase K (quiet K) (gate K) ≤ quiet K*bigBase K (quiet K) (gate K) := by
      refine mul_le_mul_of_nonneg_right (by linarith [h.qhuge]) ?_
      rw [bigBase,sbase,h.root_exp,h.qex,h.gex];positivity
    apply (pow_le_pow_left₀ (by rw [bigBase,sbase,h.root_exp,h.qex,h.gex];positivity) hh j).trans_eq
    rw [bigBase,sbase,h.root_exp,h.qex,h.gex,←Real.exp_nat_mul _ 5,←Real.exp_add,←Real.exp_add,
      ←Real.exp_add,←Real.exp_nat_mul]
    unfold ledge;push_cast;congr 1;ring
  apply (mul_le_mul h1 (h.qabsorbs hj h.pay) tax_pos.le (Real.exp_pos _).le).trans
  rw [←Real.exp_add,Real.exp_le_exp]
  have ht := h.ledge_hi j
  unfold top dust at ht
  unfold dust rho fat
  linarith [Nat.cast_nonneg (α:=ℝ) (age K j)]

lemma Scale.count_slots (h : Scale K) (hj : 1 ≤ j) :
    ↑(16*j:ℕ)+1 ≤ Real.exp (dust * ledge K j) := by
  rw [←h.qpow]
  have hh : (j:ℝ) ≤ 2^j := by exact_mod_cast (Nat.lt_two_pow_self (n:=j)).le
  have hh' : 17 ≤ (17:ℝ)^j := le_self_pow₀ (by norm_num) (by omega)
  have hz : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hu : ((17:ℝ)*2)^j ≤ quiet K ^ j := pow_le_pow_left₀ (by norm_num) (by linarith [h.qhuge]) _
  rw [mul_pow] at hu
  push_cast
  nlinarith

lemma Scale.toll_le (h : Scale K) (hj : 1 ≤ j) :
    toll (ledge K j) (16*j) (fund K j) ≤ Real.exp (-(age K j:ℝ)/5) := by
  have hn := normal_pos
  have hf := fare_pos
  have ht := tax_pos
  have h0 := h.fund_pos j
  unfold toll
  apply (mul_le_mul (mul_le_mul
    (mul_le_mul (h.qabsorbs hj h.shape) (h.count_slots hj) (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_right (h.qabsorbs hj h.fee) (by positivity))
    (by positivity) (by positivity)) (h.fund_le hj) (by positivity) (by positivity)).trans
  simp only [←Real.exp_add,Real.exp_le_exp]
  have hh := (h.room j).1
  unfold dust fat
  linarith [h.age_huge hj,Nat.cast_nonneg (α:=ℝ) j]

lemma Scale.sq_le (h : Scale K) :
    70*Real.sqrt K*blockL K ≤ Real.exp (0.13*(age K 2:ℝ)) := by
  have hp := h.Lpos
  have hh : 70*Real.sqrt K*blockL K ≤ Real.sqrt K * quiet K :=
    by rw [mul_comm 70,mul_assoc];exact mul_le_mul_of_nonneg_left (by linarith [h.qbig]) (Real.sqrt_nonneg _)
  apply hh.trans
  rw [h.root_exp,h.qex,←Real.exp_add,Real.exp_le_exp,age,Nat.cast_mul,Nat.cast_ofNat,dust]
  linarith [h.huge,h.bounds.2]

end Shape
end
end PartCharges

section PartLot
noncomputable section
namespace Shape
open Quarter Finset
open scoped Classical

def direction (n : ℕ) : ℝ := if n.Prime then -1 else 1
def venue (n : ℕ) := n.Prime ∨ ∃ p : ℕ, p.Prime ∧ n = 2*p
def letter (n : ℕ) (r : ℝ) := val r * atom (Real.log n)

lemma letter_encl {l h : ℝ} {n : ℕ} (hl : l ≤ Real.log n) (hh : Real.log n ≤ h) (r : ℝ) :
    Encl l h |r| (letter n r) := by
  simpa only [mul_one,letter] using ((encl_atom (Real.log n)).mono hl hh le_rfl).smul r
lemma direction_abs (n : ℕ) : |direction n| = 1 := by unfold direction;split <;> simp

structure Lot (m : ℕ) where
  key : Type
  [fkey : Fintype key]
  num : key → ℕ
  q : key → ℝ
  inj : Function.Injective num
  size : 10^34 ≤ (m:ℝ)
  localize : ∀ i, (m:ℝ) ≤ Real.log (num i) ∧ Real.log (num i) ≤ top m
  allowed : ∀ i, venue (num i)
  prob : ∀ i, 0 ≤ q i ∧ q i ≤ Real.exp ((-0.75+fat/4)*m)

instance {m : ℕ} (a : Lot m) : Fintype a.key := a.fkey

variable {m n : ℕ}
lemma top_small (m : ℕ) : top m ≤ 1.001*m := by
  unfold top dust;linarith [Nat.cast_nonneg (α:=ℝ) m]

lemma start_num (hn : 10 ≤ Real.log n) : 10 ≤ n := by
  have hp : n ≠ 0 := by intro h;subst n;norm_num at hn
  have hh := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < n)
  exact_mod_cast (show (10:ℝ) ≤ n by linarith)

lemma log_num_cap {v : ℝ} (hn : Real.log n ≤ v) : (n:ℝ) ≤ Real.exp v := by
  rcases Nat.eq_zero_or_pos n with hn'|hn'
  · subst n;positivity
  exact (Real.log_le_iff_le_exp (by positivity)).mp hn

namespace Lot
variable (a : Lot m)

lemma start (i : a.key) : 10 ≤ a.num i :=
  start_num (by linarith [a.size,(a.localize i).1])
lemma prob01 (i : a.key) : 0 ≤ a.q i ∧ a.q i ≤ 1 :=
  ⟨(a.prob i).1,(a.prob i).2.trans (Real.exp_le_one_iff.mpr
    (by unfold fat;linarith [Nat.cast_nonneg (α:=ℝ) m]))⟩

lemma count : (Fintype.card a.key:ℝ) ≤ Real.exp (top m) := by
  let s := (univ : Finset a.key).image a.num
  have hs : s ⊆ Icc 1 ⌊Real.exp (top m)⌋₊ := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨by linarith [a.start i], Nat.le_floor (log_num_cap (a.localize i).2)⟩
  have hh := card_le_card hs
  rw [show s = univ.image a.num from rfl,card_image_of_injective _ a.inj,card_univ,
    Nat.card_Icc,Nat.add_sub_cancel] at hh
  exact le_trans (by exact_mod_cast hh) (Nat.floor_le (Real.exp_pos (top m)).le)

def w (i : a.key) := letter (a.num i) (direction (a.num i)*a.q i)
def signal : Wave := ∑ i, a.w i

lemma weight : ∑ i, a.q i ≤ Real.exp ((0.25+fat/2)*m) := by
  apply (sum_le_sum (s:=univ) fun i _ => (a.prob i).2).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right a.count (Real.exp_pos _).le).trans
  rw [←Real.exp_add,Real.exp_le_exp]
  unfold top dust fat
  linarith [Nat.cast_nonneg (α:=ℝ) m]

lemma w_bound (i : a.key) : Encl m (top m) (a.q i) (a.w i) := by
  have hh := letter_encl (a.localize i).1 (a.localize i).2 (direction (a.num i)*a.q i)
  rw [abs_mul,direction_abs,one_mul,abs_of_nonneg (a.prob i).1] at hh
  exact hh

lemma signal_encl : Encl m (top m) (∑ i, a.q i) a.signal :=
  Encl.sum univ _ _ fun i _ => a.w_bound i

end Lot
end Shape
end
end PartLot

section PartBarrel
noncomputable section
namespace Shape
open Quarter Finset
open scoped Classical
variable {K j p m : ℕ} {b : Bool}

lemma pwgt_bound (hm : 10^34 ≤ (m:ℝ)) (hp : p.Prime)
    (hx : (m:ℝ)-1 ≤ Real.log p) (hy : Real.log p ≤ top m) :
    pwgt p ≤ Real.exp ((-1+fat/10)*m) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [pwgt,div_le_iff₀ hp']
  conv_rhs => rhs;rw [←Real.exp_log hp']
  rw [←Real.exp_add]
  have hv : (0:ℝ) ≤ fat/20*m := by have := fat_pos;positivity
  refine hy.trans ((top_small m).trans (le_trans ?_
    ((Real.pow_div_factorial_le_exp _ hv 2).trans (Real.exp_le_exp.mpr ?_))))
  · norm_num [Nat.factorial,fat]
    nlinarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) m)]
  · unfold fat;linarith

def mount (b : Bool) (p : ℕ) := if b then 2*p else p
def offset (b : Bool) : ℝ := if b then Real.log 2 else 0
def polarity (b : Bool) : ℝ := if b then 1 else -1
lemma polarity_abs (b : Bool) : |polarity b| = 1 := by cases b <;> simp [polarity]
lemma offset_range (b : Bool) : 0 ≤ offset b ∧ offset b ≤ 1 := by
  cases b <;> simp [offset]
  exact ⟨Real.log_nonneg (by norm_num),by linarith [Real.log_two_lt_d9]⟩

lemma mount_log (hp : p.Prime) (b : Bool) : Real.log (mount b p) = offset b + Real.log p := by
  have hh : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  cases b <;> simp [mount,offset,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hh]

lemma mount_prime (hp : p.Prime) : ¬ (mount true p).Prime := by
  change ¬ (2*p).Prime
  intro h
  have hh := (h.eq_one_or_self_of_dvd 2 (dvd_mul_right ..)).resolve_left (by norm_num)
  have := hp.two_le;omega

lemma mount_sign (hp : p.Prime) (b : Bool) : direction (mount b p) = polarity b := by
  cases b
  · simp [mount,direction,polarity,hp]
  · rw [direction,ite_eq_right (mount_prime hp)];simp [polarity]
lemma mount_venue (hp : p.Prime) (b : Bool) : venue (mount b p) := by
  cases b
  · exact .inl hp
  · exact .inr ⟨p,hp,rfl⟩

def barrel (K j : ℕ) (b : Bool) :=
  (primes (wall K j)).filter (fun p => (age K j:ℝ) ≤ Real.log (mount b p))
abbrev Can (K j : ℕ) := (b : Bool) × ↥(barrel K j b)
def place (i : Can K j) := mount i.1 i.2.val
lemma barrel_prime (hp : p ∈ barrel K j b) : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2

lemma place_inj (K j : ℕ) : Function.Injective (@place K j) := by
  rintro ⟨b,p,hp⟩ ⟨c,q,hq⟩ he
  change mount b p = mount c q at he
  have h : polarity b = polarity c := by
    rw [←mount_sign (barrel_prime hp),he,mount_sign (barrel_prime hq)]
  have heq : b = c := by cases b <;> cases c <;> first | rfl | norm_num [polarity] at h
  subst c
  have h' : p = q := by cases b <;> simp [mount] at he <;> omega
  subst q
  rfl

lemma barrel_bounds (h : Scale K) (hj : 1 ≤ j) (hp : p ∈ barrel K j b) :
    (age K j:ℝ) ≤ Real.log (mount b p) ∧ Real.log (mount b p) ≤ top (age K j) := by
  refine ⟨(mem_filter.mp hp).2,?_⟩
  have hu := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  have he := (Nat.le_floor_iff (by positivity)).mp hu
  have hl := Real.log_le_log (show (0:ℝ) < p by exact_mod_cast (barrel_prime hp).pos) he
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hl
  rw [mount_log (barrel_prime hp)]
  linarith [Real.log_two_lt_d9,(offset_range b).2,(h.room j).2,
    show (1:ℝ) ≤ j by exact_mod_cast hj]

lemma barrel_cost (h : Scale K) (hj : 1 ≤ j) (hp : p ∈ barrel K j b) :
    pwgt p ≤ Real.exp ((-1+fat/10)*(age K j:ℝ)) := by
  have hu := barrel_bounds h hj hp
  have hx := barrel_prime hp
  rw [mount_log hx] at hu
  exact pwgt_bound (h.age_huge hj) hx (by linarith [hu.1,(offset_range b).2])
    (by linarith [hu.2,(offset_range b).1])

end Shape
end
end PartBarrel
