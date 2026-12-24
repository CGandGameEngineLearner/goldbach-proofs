import Conjectures.Goldbach.DswStepGammaProgression.Wedge

/- Comparison of the test count with the total number of columns. -/
noncomputable section
open Finset
open scoped Classical Nat
namespace GammaProg.Prices
open GammaProg.Small
variable {t u v l x h q d : ℕ}

def cost (x l t : ℕ) := 4*x^2 * (t+x).choose x * (t+l).choose l
def room (l t : ℕ) := (2*t-1+l).choose l

lemma cost_step (x l t : ℕ) :
    cost x l (t+1) * ((t+1)^2) = cost x l t * ((t+x+1)*(t+l+1)) := by
  have step (n : ℕ) : (t+1+n).choose n * (t+1) = (t+n).choose n * (t+n+1) := by
    rw [Nat.choose_mul_succ_eq,show t+n+1-n=t+1 by omega,show t+1+n=t+n+1 by omega]
  unfold cost
  rw [show ∀ a b c z : ℕ, a*b*c*z^2 = a*(b*z)*(c*z) from fun a b c z => by ring,
    step,step]
  ring

lemma room_step (ht : 1 ≤ t) (l : ℕ) :
    room l (t+1) * (2*t*(2*t+1)) = room l t * ((2*t+l)*(2*t+l+1)) := by
  have a := Nat.choose_mul_succ_eq (2*t-1+l) l
  have b := Nat.choose_mul_succ_eq (2*t+l) l
  rw [show 2*t-1+l+1=2*t+l by omega,show 2*t+l-l=2*t by omega] at a
  rw [show 2*t+l+1-l=2*t+1 by omega] at b
  rw [room,room,show 2*(t+1)-1+l=2*t+l+1 by omega,mul_comm (2*t),← mul_assoc,
    ← b,mul_right_comm,← a,mul_assoc]

def rising (x l t : ℕ) :=
  (t+x+1)*(t+l+1)*(2*t*(2*t+1)) ≤ (2*t+l)*(2*t+l+1)*(t+1)^2

lemma next_up (ht : 1 ≤ t) (hr : rising x l t) (h : cost x l t ≤ room l t) :
    cost x l (t+1) ≤ room l (t+1) := by
  apply le_of_mul_le_mul_right _ (show 0 < ((t+1)^2 * (2*t*(2*t+1))) by positivity)
  rw [← mul_assoc,cost_step,mul_assoc,mul_comm ((t+1)^2),← mul_assoc (room _ _),
    room_step ht,mul_assoc (room _ _)]
  exact Nat.mul_le_mul h hr

lemma next_down (ht : 1 ≤ t) (hr : ¬rising x l t)
    (h : cost x l (t+1) ≤ room l (t+1)) : cost x l t ≤ room l t := by
  apply le_of_mul_le_mul_right _ (show 0 < ((2*t+l)*(2*t+l+1)*(t+1)^2) by positivity)
  refine (Nat.mul_le_mul_left (cost x l t) (le_of_not_ge hr)).trans ?_
  rw [← mul_assoc,← cost_step,← mul_assoc (room _ _),← room_step ht,mul_assoc (cost _ _ _),mul_assoc (room _ _),
    mul_comm ((t+1)^2)]
  exact Nat.mul_le_mul_right _ h

def ridge (x a t : ℕ) :=
  (60*x^2+56*x+10 + a*(16*x+7+a))*t^2 +
  (180*x^2+114*x+16 + a*(38*x+12+2*a))*t + (10*x+2+a)^2+(10*x+2+a)

lemma rising_iff (x a t : ℕ) :
    rising x (10*x+2+a) t ↔ 4*x*t^3 ≤ ridge x a t := by
  let L := 10*x+2+a
  let A := (t+x+1)*(t+L+1)*(2*t*(2*t+1))
  let B := (2*t+L)*(2*t+L+1)*(t+1)^2
  have he : A + ridge x a t = B + 4*x*t^3 := by unfold A B L ridge; ring
  change A ≤ B ↔ _
  omega

lemma rising_le (hl : 10*x+2 ≤ l) (ht : 1 ≤ t) (hu : t ≤ u)
    (hr : rising x l u) : rising x l t := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [rising_iff] at hr ⊢
  apply le_of_mul_le_mul_right _ (show 0 < u^2 from pow_pos (lt_of_lt_of_le ht hu) _)
  calc
    _ = 4*x*t * u^2 * t^2 := by ring
    _ ≤ 4*x*u * u^2 * t^2 := by gcongr
    _ = 4*x*u^3 * t^2 := by ring
    _ ≤ ridge x a u * t^2 := Nat.mul_le_mul_right _ hr
    _ ≤ ridge x a t * u^2 := by
      unfold ridge
      simp only [add_mul,mul_assoc]
      rw [mul_comm (u^2),show u*t^2=t*(u*t) by ring,show t*u^2=t*(u*u) by ring]
      gcongr

lemma ends (hl : 10*x+2 ≤ l) (hu : 1 ≤ u) (hut : u ≤ t) (htv : t ≤ v)
    (hlo : cost x l u ≤ room l u) (hhi : cost x l v ≤ room l v) :
    cost x l t ≤ room l t := by
  by_cases hr : rising x l t
  · clear htv hhi
    induction t, hut using Nat.le_induction with
    | base => exact hlo
    | succ t hut ih =>
      have hrt := rising_le hl (hu.trans hut) (Nat.le_succ _) hr
      exact next_up (hu.trans hut) hrt (ih hrt)
  have hh (j : ℕ) (hj : t ≤ j) : ¬rising x l j :=
    fun he => hr (rising_le hl (hu.trans hut) hj he)
  induction v, htv using Nat.le_induction with
  | base => exact hhi
  | succ v hv ih =>
    exact ih (next_down (hu.trans (hut.trans hv)) (hh v hv) hhi)


lemma rise_low {c : ℕ} (ht : t ≤ u) (h : c * (t+l).choose l ≤ (u+l).choose l)
    (hv : l ≤ v) : c * (t+v).choose v ≤ (u+v).choose v := by
  induction v, hv using Nat.le_induction with
  | base => exact h
  | succ v hv ih =>
    apply le_of_mul_le_mul_right _ (Nat.succ_pos v)
    rw [← add_assoc,← add_assoc u,mul_assoc,← Nat.add_one_mul_choose_eq,
      ← Nat.add_one_mul_choose_eq,mul_left_comm]
    exact Nat.mul_le_mul (by omega) ih

lemma gain {a b : ℕ} (hab : b ≤ a) (h : a * (t+l) ≤ b * (u+l)) :
    a^l * (t+l).choose l ≤ b^l * (u+l).choose l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← add_assoc,← add_assoc u] at h
    have hi := ih (by rw [mul_add a _ 1,mul_add b _ 1] at h; omega)
    apply le_of_mul_le_mul_right _ (Nat.succ_pos l)
    rw [← add_assoc,← add_assoc u,mul_assoc,mul_assoc (b^_),← Nat.add_one_mul_choose_eq,
      ← Nat.add_one_mul_choose_eq,pow_succ,pow_succ]
    convert Nat.mul_le_mul h hi using 1 <;> ring

lemma lower_small (hx : 1 ≤ x) (ha : x ≤ 7) :
    cost x (10*x+2) (2*x+2) ≤ room (10*x+2) (2*x+2) := by
  unfold cost room
  interval_cases x <;> rw [Nat.choose_eq_factorial_div_factorial (by decide),
    Nat.choose_eq_factorial_div_factorial (by decide),
    Nat.choose_eq_factorial_div_factorial (by decide)] <;> decide

lemma low_step (hx : 8 ≤ x) :
    (x+1)^2 * (3*(x+1)+2).choose (x+1) * 16 ≤ x^2 * (3*x+2).choose x * 169 := by
  have h := choose_shift (3*x+2) x 1 2 (by omega)
  rw [show 3*x+2+(1+2)=3*(x+1)+2 by omega,show 3*x+2-x+1=2*x+3 by omega] at h
  have hb : (x+1)^2 * 16 * (3*x+2+1).ascFactorial 3 ≤
      x^2 * 169 * ((x+1).ascFactorial 1 * (2*x+3).ascFactorial 2) := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hx
    norm_num [Nat.ascFactorial]
    ring_nf
    gcongr <;> omega
  have hp : 0 < (x+1).ascFactorial 1 * (2*x+3).ascFactorial 2 := by
    norm_num [Nat.ascFactorial]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_right_comm _ 16,mul_assoc _ ((3*(x+1)+2).choose _),← h]
  convert Nat.mul_le_mul_right ((3*x+2).choose x) hb using 1 <;> ring

lemma low_geometric (hx : 8 ≤ x) :
    4*x^2 * (3*x+2).choose x * 4^(2*x+1) ≤ 13^(2*x+1) := by
  induction x, hx using Nat.le_induction with
  | base => rw [Nat.choose_eq_factorial_div_factorial (by decide)]; decide
  | succ x hx ih =>
    rw [show 2*(x+1)+1=2*x+1+2 by omega,pow_add 4 _ 2,pow_add 13 _ 2]
    refine le_trans ?_ (Nat.mul_le_mul_right (13^2) ih)
    convert Nat.mul_le_mul_left (4*4^(2*x+1)) (low_step hx) using 1 <;> ring

lemma lower (hx : 1 ≤ x) (hl : 10*x+2 ≤ l) :
    cost x l (2*x+2) ≤ room l (2*x+2) := by
  by_cases ha : x ≤ 7
  · exact rise_low (by omega) (lower_small hx ha) hl
  have h1 := low_geometric (show 8 ≤ x by omega)
  let r := 2*x+2
  have hg := gain (l:=2*x+1) (t:=r) (u:=r+l) (a:=13) (b:=4) (by omega)
    (by unfold r; omega)
  have hs := choose_shift (r+l) l 0 (2*x+1) (by omega)
  rw [zero_add,add_zero,Nat.ascFactorial_zero,one_mul,show r+l-l=r by omega] at hs
  have hid : (r+l).choose l * (r+l+(2*x+1)).choose (2*x+1) =
      (r+l+(2*x+1)).choose l * (r+(2*x+1)).choose (2*x+1) := by
    apply mul_left_cancel₀ (Nat.factorial_ne_zero (2*x+1))
    rw [mul_left_comm,← Nat.ascFactorial_eq_factorial_mul_choose,
      mul_left_comm _ ((r+l+(2*x+1)).choose l),← Nat.ascFactorial_eq_factorial_mul_choose,hs]
  have h3 := (Nat.mul_le_mul_right ((r+(2*x+1)).choose (2*x+1)) h1).trans hg
  have h4 := Nat.mul_le_mul_left ((r+l).choose l) h3
  rw [mul_left_comm _ (4^_),hid] at h4
  unfold cost room
  rw [show 2*x+2+x=3*x+2 by omega,show 2*(2*x+2)-1+l=r+l+(2*x+1) by unfold r; omega]
  apply le_of_mul_le_mul_right _
    (show 0 < 4^(2*x+1) * (r+(2*x+1)).choose (2*x+1) from
      Nat.mul_pos (by positivity) (Nat.choose_pos (by omega)))
  convert h4 using 1 <;> unfold r <;> ring


lemma exp_le (hx : 1 ≤ x) :
    ((x:ℝ)+1)^x ≤ 3 * (x:ℝ)^x := by
  have h : 0 < (x:ℝ) := by positivity
  have he : ((x:ℝ)+1)/x ≤ Real.exp (1/x) := by
    rw [add_div,div_self h.ne',add_comm]
    exact Real.add_one_le_exp _
  rw [← div_le_iff₀ (pow_pos h _),← div_pow]
  apply (pow_le_pow_left₀ (by positivity) he x).trans
  rw [← Real.exp_nat_mul,show (x:ℝ)*(1/x)=1 by field_simp]
  exact Real.exp_one_lt_three.le

lemma factorial_lower (hx : 1 ≤ x) :
    3 * ((x:ℝ)/3)^x ≤ (x ! : ℝ) := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    have he : (((x:ℝ)+1)/3)^x ≤ (x ! : ℝ) := by
      refine le_trans ?_ ih
      rw [div_pow,div_pow,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (exp_le hx) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (x:ℝ)+1 by positivity)]

lemma choose_bound (hx : 1 ≤ x) (t : ℕ) :
    3 * ((t+x).choose x:ℝ) ≤ (3*((t:ℝ)+x)/x)^x := by
  have hh := mul_le_mul_of_nonneg_left
    (Nat.choose_le_pow_div (α:=ℝ) x (t+x)) (show (0:ℝ) ≤ 3 by norm_num)
  rw [Nat.cast_add] at hh
  refine hh.trans ?_
  rw [show 3*((t:ℝ)+x)/x = ((t:ℝ)+x)/(x/3) by ring,div_pow,
    ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (factorial_lower hx)
    (show 0 ≤ ((t:ℝ)+x)^x by positivity)]

lemma incremental {y M : ℝ} (hy : 0 < y) (hm : 0 < M)
    (h : (x:ℝ)*M ≤ (y+1)*(M-1)) :
    ((y+1)/y)^x ≤ M := by
  have he := one_add_mul_sub_le_pow (a:=y/(y+1)) (by
    exact le_trans (by norm_num) (by positivity : 0 ≤ y/(y+1))) x
  have he' : 1 / M ≤ (y/(y+1))^x := by
    refine le_trans ?_ he
    field_simp
    linarith
  rw [div_pow,div_le_iff₀ (pow_pos hy _)]
  rw [div_pow,div_le_div_iff₀ hm (by positivity)] at he'
  linarith

lemma square_bound (x : ℕ) :
    4*(x:ℝ)^2 ≤ 5*2^x := by
  by_cases hx : x ≤ 3
  · interval_cases x <;> norm_num
  have hx' : 3 ≤ x := by omega
  clear hx
  induction x, hx' using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    have hh : (3:ℝ) ≤ x := by exact_mod_cast hx
    rw [pow_succ (2:ℝ) x,Nat.cast_succ]
    nlinarith [mul_nonneg (by linarith : 0 ≤ (x:ℝ)-3) (show 0 ≤ (x:ℝ)+1 by positivity)]

lemma rate_base (hx : 1 ≤ x) :
    4*(x:ℝ)^2 * (3*(102*x+51)/x)^x ≤ 3*(19/10:ℝ)^(10*x+2) := by
  have hp : 0 < (x:ℝ) := by positivity
  have he : ((2*(x:ℝ)+1)/(2*x))^x ≤ 2 :=
    incremental (by positivity) (by norm_num) (by linarith)
  rw [show 3*(102*(x:ℝ)+51)/x = 306*((2*x+1)/(2*x)) by field_simp; ring,mul_pow]
  have hb := mul_le_mul (square_bound x)
    (mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 306^x by positivity)) (by positivity) (by positivity)
  have h0 : (612:ℝ)^x ≤ ((19/10:ℝ)^10)^x := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [pow_add,pow_mul]
  refine hb.trans ?_
  rw [show (5:ℝ)*2^x*(306^x*2) = 10*(612:ℝ)^x by
    rw [show (612:ℝ)=2*306 by norm_num,mul_pow]; ring]
  linarith only [h0,show (0:ℝ) ≤ ((19/10)^10)^x by positivity]

lemma rate_extra (hl : 10*x+2 ≤ l) :
    ((((l:ℝ)+1)/(10*x+3))^3)^x * (19/10:ℝ)^(10*x+2) ≤ (19/10:ℝ)^l := by
  induction l,hl using Nat.le_induction with
  | base =>
    push_cast
    rw [show 10*(x:ℝ)+2+1=10*x+3 by ring,div_self (by positivity),one_pow,one_pow,one_mul]
  | succ l hl ih =>
    have h : 10*(x:ℝ)+2 ≤ l := by exact_mod_cast hl
    have he : ((((l:ℝ)+1)+1)/(l+1))^(3*x) ≤ 19/10 :=
      incremental (by positivity) (by norm_num) (by push_cast; linarith)
    rw [Nat.cast_succ,show ((l:ℝ)+1+1)/(10*x+3) =
      ((l+1+1)/(l+1))*((l+1)/(10*x+3)) by field_simp,
      mul_pow,mul_pow,← pow_mul,mul_assoc,pow_succ' _ l]
    exact mul_le_mul he ih (by positivity) (by norm_num)


lemma size_upper {Q X L V : ℝ} (hx : 0 ≤ X) (hl : 10*X+2 ≤ L)
    (hq : 0 ≤ Q) (he : Q*(2*X+1) ≤ 2*L+7) (hv : 10*V ≤ Q^2*(L+1)) :
    V + X ≤ (102*X+51)*((L+1)/(10*X+3))^3 := by
  have hy : 0 < L+1 := by linarith
  have hq' : Q*(2*X+1)*(10*X+3) ≤ (20*X+11)*(L+1) := by
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ 10*X+3 by positivity),hl]
  have h1 := pow_le_pow_left₀ (by positivity) hq' 2
  have h2 : (20*X+11)^2*(10*X+3) ≤ (1000*X+510)*(2*X+1)^2 := by
    nlinarith
  have h3 : V ≤ (100*X+51)*((L+1)/(10*X+3))^3 := by
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < (2*X+1)^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right h2 (pow_pos hy 3).le,
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ (L+1)*(10*X+3) by positivity),
      mul_le_mul_of_nonneg_right hv (show 0 ≤ (10*X+3)^3*(2*X+1)^2 by positivity)]
  have h4 := one_le_pow₀ (n:=3) ((one_le_div (by positivity : 0 < 10*X+3)).mpr
    (show 10*X+3 ≤ L+1 by linarith))
  linarith only [h3,hx,mul_le_mul_of_nonneg_left h4 hx]

lemma outer_cost (hx : 1 ≤ x) (hl : 10*x+2 ≤ l)
    (he : q*(2*x+1) ≤ 2*l+7) (hv : 10*v ≤ q^2*(l+1)) :
    4*(x:ℝ)^2*((v+x).choose x:ℝ) ≤ (19/10:ℝ)^l := by
  have hs : (v:ℝ)+x ≤ (102*x+51)*(((l:ℝ)+1)/(10*x+3))^3 :=
    size_upper (Q:=q) (by positivity) (by exact_mod_cast hl) (by positivity)
      (by exact_mod_cast he) (by exact_mod_cast hv)
  have hp : 0 < (x:ℝ) := by positivity
  have hm := (choose_bound hx v).trans
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 3 by norm_num)) hp.le) x)
  rw [← mul_assoc, mul_div_right_comm,mul_pow] at hm
  let D := ((((l:ℝ)+1)/(10*x+3))^3)^x
  have h1 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*(x:ℝ)^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right (rate_base hx) (show 0 ≤ D by unfold D; positivity)
  unfold D at h2
  linarith only [h1,h2,rate_extra hl]

lemma upper (hx : 1 ≤ x) (hl : 10*x+2 ≤ l)
    (he : q*(2*x+1) ≤ 2*l+7) (hv : 10*v ≤ q^2*(l+1)) (hw : 10*(l+1) ≤ v) :
    cost x l v ≤ room l v := by
  have hg := gain (l:=l) (t:=v) (u:=2*v-1) (a:=19) (b:=10) (by omega) (by omega)
  have ha := outer_cost hx hl he hv
  rw [div_pow,le_div_iff₀ (by positivity)] at ha
  have hh : 4*x^2*(v+x).choose x*10^l ≤ 19^l := by exact_mod_cast ha
  apply le_of_mul_le_mul_left _ (show 0 < 10^l by positivity)
  unfold room cost
  refine le_trans ?_ hg
  rw [← mul_assoc,mul_comm (10^l)]
  exact Nat.mul_le_mul_right _ hh


variable {s : ℕ}

/- Parameters with a half step of slack after rounding. -/
lemma cutoff (hq : 10 ≤ q) (hw : 2*q < l+5) :
    ∃ x : ℕ, 1 ≤ x ∧ q*(2*x+1) ≤ 2*l+7 ∧ 2*(l+4) ≤ q*(2*x+3) := by
  let x := (2*l+7-q)/(2*q)
  have ha : 2*q*x ≤ 2*l+7-q := Nat.mul_div_le _ _
  have hb : 2*l+7-q < (2*q)*(x+1) := Nat.lt_mul_div_succ _ (by omega)
  refine ⟨x,?_,?_,?_⟩
  · rw [show x = (2*l+7-q)/(2*q) from rfl,Nat.le_div_iff_mul_le (by omega)]
    omega
  · rw [mul_add,mul_one,← mul_assoc,mul_comm q 2]
    omega
  · rw [mul_add q,← mul_assoc,mul_comm q 2]
    rw [mul_add,mul_one] at hb
    omega

lemma early_aux {S T X L Q : ℝ} (hS : 3 ≤ S) (hQ : 10 ≤ Q) (he : S^2 = Q)
    (hx : 1 ≤ X) (h : Q*(2*X+1) ≤ 2*L+7)
    (hearly : 2*L+T+1 < S*(3*T-1)) : 2*X+1 < T := by
  by_contra! ht
  have h1 : 3*S ≤ Q := by nlinarith
  have h2 : 8*S+3 ≤ 3*Q := by linarith
  have h3 := mul_nonneg (by linarith : 0 ≤ 2*Q+2-6*S) (by linarith : 0 ≤ X-1)
  linarith only [h,hearly,h2,h3,
    mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 3*S-1)]

theorem price (hm : Middle (q:ℝ) t s d) (hw : 2*q < s+6)
    (hv : t ≤ q^2*(s+2)/10) :
    ∃ x : ℕ, 1 ≤ x ∧ 10*x+2 ≤ s+1 ∧ 2*(s+5) ≤ q*(2*x+3) ∧
      cost x (s+1) t ≤ B t s := by
  have hq : 10 ≤ q := by exact_mod_cast hm.big
  obtain ⟨x,hx,hh,hg⟩ := cutoff (l:=s+1) hq hw
  have hl : 10*x+2 ≤ s+1 := by
    have := Nat.mul_le_mul_right (2*x+1) hq
    omega
  have ha : (3:ℝ) ≤ Real.sqrt q := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by linarith [hm.big])
  have hu : 2*x+2 ≤ t := by
    have he := early_aux (T:=t) (X:=x) (L:=(s+1:ℕ)) ha hm.big
      (Real.sq_sqrt (by positivity)) (by exact_mod_cast hx) (by exact_mod_cast hh)
      (by push_cast; linarith [hm.early])
    exact Nat.succ_le_iff.mpr (by exact_mod_cast he)
  have hi : 10*(s+1+1) ≤ q^2*(s+2)/10 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    have hsq : 100 ≤ q^2 := by nlinarith
    rw [show 10*(s+1+1)*10=100*(s+2) by ring]
    exact Nat.mul_le_mul_right _ hsq
  have hupp := upper hx hl hh (v:=q^2*(s+2)/10)
    (by rw [mul_comm]; exact Nat.div_mul_le_self _ _) hi
  have hd := ends hl (by omega) hu hv (lower hx hl) hupp
  rw [room,show 2*t-1+(s+1)=2*t+s by omega] at hd
  exact ⟨x,hx,hl,hg,hd⟩

lemma choose_power {S : ℝ} (hs : 1 ≤ S)
    (h : S*((l:ℝ)+1) ≤ 2*(t:ℝ)+l+1) :
    S^l ≤ ((t+l).choose l:ℝ) := by
  have hc : S^l * ((0+1:ℕ).ascFactorial l:ℝ) ≤ ((t+1).ascFactorial l:ℝ) := by
    let f := fun i : ℕ => S*(1+i)
    let g := fun i : ℕ => ((t:ℝ)+1+i)
    have hf : S^l * ((0+1:ℕ).ascFactorial l:ℝ) = ∏ i ∈ range l, f i := by
      simp [f,Nat.ascFactorial_eq_prod_range,prod_mul_distrib]
    have hg : ((t+1).ascFactorial l:ℝ) = ∏ i ∈ range l, g i := by
      simp [g,Nat.ascFactorial_eq_prod_range]
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    rw [hf,hg,reflect_sq,reflect_sq]
    have : 0 ≤ S := by linarith
    apply Finset.prod_le_prod₀ (fun i _ => by unfold f; positivity)
    intro i hi
    have he : (i:ℝ)+((l-1-i:ℕ):ℝ)+1 = l := by exact_mod_cast
      (show i+(l-1-i)+1=l by have := mem_range.mp hi; omega)
    unfold f g
    apply paired (by norm_num) (by positivity) (by positivity) hs
    nlinarith
  rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.ascFactorial_eq_factorial_mul_choose,
    zero_add,Nat.choose_self,mul_one,Nat.cast_mul,mul_comm] at hc
  exact le_of_mul_le_mul_left hc (by exact_mod_cast Nat.factorial_pos _)


lemma near_top (hm : Middle (q:ℝ) t s d) :
    2*(((t-d:ℕ):ℝ)+1) ≤ Real.sqrt q * ((s:ℝ)+2) := by
  have hq := hm.big
  have hs : (1:ℝ) ≤ s := Nat.one_le_cast.mpr (by have := hm.two; omega)
  have hS : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by linarith)
  have hd := hm.deg
  by_contra! hh
  have hx := choose_power (l:=s+1) (t:=t-d) hS (by push_cast; linarith)
  rw [show t-d+(s+1)=t+1+s-d by omega] at hx
  have hu := mul_le_mul_of_nonneg_left hx
    (show (0:ℝ) ≤ 39/20 * Real.sqrt q by positivity)
  have ht := (hu.trans_lt hm.late)
  rw [pow_succ] at ht
  have h1 := Real.sq_sqrt (show 0 ≤ (q:ℝ) by positivity)
  have hp : 0 ≤ Real.sqrt q^s := by positivity
  nlinarith only [ht,hp,mul_le_mul_of_nonneg_left
    (show (1:ℝ) ≤ 39/20*(Real.sqrt q)^2 by linarith) hp]

lemma far_aux {S Q : ℝ} (hq : 10 ≤ Q) (hS : 0 ≤ S) (he : S^2 = Q) :
    5*(Q+1)*S ≤ 2*Q^2 := by
  have ha : 3 ≤ S := by nlinarith
  have hh : 5*(Q+1) ≤ 2*Q*S := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right hh hS,congrArg (fun x => 2*Q*x) he]

lemma far (hm : Middle (q:ℝ) t s d) (hv : q^2*(s+2)/10 < t) :
    (q:ℝ)^(t-d) ≤ t.choose d ∧ (q:ℝ)^(s+1) ≤ B t s := by
  have hq := hm.big
  have hd := hm.deg
  have ht := hm.pos
  rw [Nat.div_lt_iff_lt_mul (by decide),mul_comm t] at hv
  have hv' : (q:ℝ)^2*((s:ℝ)+2) < 10*t := by exact_mod_cast hv
  have hb := far_aux hq (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity))
  constructor
  · have hg : ((q:ℝ)+1)*(((t-d:ℕ):ℝ)+1) ≤ 2*t := by
      linarith only [hv',mul_le_mul_of_nonneg_right hb (show 0 ≤ (s:ℝ)+2 by positivity),
        mul_le_mul_of_nonneg_left (near_top hm) (show 0 ≤ (q:ℝ)+1 by positivity)]
    rw [← Nat.choose_symm hd]
    have he : (d:ℝ)+((t-d:ℕ):ℝ) = t := by exact_mod_cast Nat.add_sub_of_le hd
    have hw := choose_power (t:=d) (l:=t-d) (S:=(q:ℝ)) (by linarith) (by linarith)
    rw [Nat.add_sub_of_le hd] at hw
    exact hw
  have hu : (q:ℝ)*((s:ℝ)+2) ≤ t := by
    linarith only [hv',mul_le_mul_of_nonneg_right
      (show 10*(q:ℝ) ≤ (q:ℝ)^2 by nlinarith) (show 0 ≤ (s:ℝ)+2 by positivity)]
  have hf : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hh : ((2*t-1:ℕ):ℝ)+1=2*t := by exact_mod_cast (by omega : 2*t-1+1=2*t)
  have hw := choose_power (t:=2*t-1) (l:=s+1) (S:=(q:ℝ)) (by linarith)
    (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) s])
  rw [show 2*t-1+(s+1)=2*t+s by omega] at hw
  exact hw

open Polynomial GammaBezoutAux

theorem large {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
    (hm : Middle (Fintype.card K) t s d)
    (hv : (Fintype.card K)^2*(s+2)/10 < t)
    (hg : g.Monic) (he : g.natDegree = t+1) (ha : IsCoprime a g) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤ budget (Fintype.card K) (t+1+s) (t+1) d := by
  obtain ⟨h1,h2⟩ := far hm hv
  have hd := hm.deg
  have hq : (1:ℝ) ≤ Fintype.card K := by linarith [hm.big]
  have h := via_pairs hg ha (show d ≤ t+1+s by omega)
  rw [he,Nat.add_sub_cancel_left] at h
  rw [budget_split (by positivity) hm.pos]
  refine h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity)
    (le_trans (pow_le_pow_right₀ hq (show max s (min d (t+1+s-d)) ≤ t-d+(s+1) by omega))
      ?_)) (by norm_num))
  rw [pow_add]
  exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Real.one_le_sqrt.mpr hq)))

end GammaProg.Prices
end

