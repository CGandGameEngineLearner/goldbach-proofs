import Mathlib

/-!
# Uniform interval bounds for odd arcs

The lifting and weight identities below are adapted from our
ArcMinimumSupport proof (arcfoot bundle). For the classical parity law
compare Terras, Acta Arithmetica 30 (1976), Theorems 1.1 and 1.2, and
Everett, Advances in Mathematics 25 (1977), Theorems 1 and 2.

Here the starting points already exceed the length of the interval.
This permits a constant threshold for the weight, with no extra
factor depending on time. We use the same residue code for short arcs
and for the initial segments of all longer arcs.
-/

namespace BridgeFoot

open Finset

def jump (v : ℕ) := if v % 2=0 then v/2 else (3*v+1)/2

def wt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, v => wt n (jump v) + v % 2

theorem wt_add (m n v : ℕ) :
    wt (m+n) v = wt m v + wt n (jump^[m] v) := by
  induction m generalizing v with
  | zero => simp [wt]
  | succ m ih =>
    rw [Nat.succ_add, wt, wt, ih, Function.iterate_succ_apply]
    omega

theorem high (n v : ℕ) :
    2^n * jump^[n] v ≤ 3^(wt n v) * (v+2^n) := by
  induction n generalizing v with
  | zero => simp [wt]
  | succ n ih =>
    rw [Function.iterate_succ_apply, wt, pow_succ, pow_add]
    have p : 0 < 2^n := by positivity
    have h := ih (jump v)
    rcases (show v % 2=0 ∨ v % 2=1 by omega) with he|ho
    · rw [he, pow_zero, mul_one]
      have eq : 2*jump v = v := by unfold jump; split <;> omega
      nlinarith only [h, congrArg (fun t => 3^(wt n (jump v))*t) eq]
    · rw [ho, pow_one]
      have eq : 2*jump v = 3*v+1 := by unfold jump; split <;> omega
      nlinarith only [h, congrArg (fun t => 3^(wt n (jump v))*t) eq,
        Nat.mul_le_mul_left (3^(wt n (jump v))) (show 1 ≤ 4*2^n by omega)]

theorem jump_lift (n v q : ℕ) :
    wt n (v+2^n*q) = wt n v ∧
    jump^[n] (v+2^n*q) = jump^[n] v + 3^(wt n v)*q := by
  induction n generalizing v q with
  | zero => simp [wt]
  | succ n ih =>
    have par : (v+2^(n+1)*q) % 2 = v % 2 := by rw [pow_succ',mul_assoc]; omega
    have step : jump (v+2^(n+1)*q) = jump v + 2^n*(3^(v % 2)*q) := by
      unfold jump
      rw [par]
      split
      · rename_i he
        rw [he,pow_zero,one_mul,pow_succ',mul_assoc]
        omega
      · have ho : v % 2=1 := by omega
        rw [ho,pow_one,pow_succ',mul_assoc,← mul_assoc (2^n),mul_comm (2^n) 3,
          mul_assoc 3]
        omega
    rw [wt,wt,Function.iterate_succ_apply,Function.iterate_succ_apply,par,step,
      (ih _ _).1, (ih _ _).2,pow_add,mul_assoc]
    simp


/-- The two representatives over each initial segment have complementary next parities. -/
theorem weight_pair (z : ℝ) (n v : ℕ) :
    z^(wt (n+1) v) + z^(wt (n+1) (2^n+v)) = z^(wt n v)*(1+z) := by
  obtain ⟨w,j⟩ := jump_lift n v 1
  simp only [mul_one] at w j
  rw [add_comm (2^n), wt_add, wt_add,w,j]
  have odd : 3^(wt n v) % 2=1 := by rw [Nat.pow_mod]; simp
  simp only [wt,zero_add,pow_add]
  rcases (show (jump^[n] v) % 2=0 ∨ (jump^[n] v) % 2=1 by omega) with e|e
  · rw [e,show (jump^[n] v+3^(wt n v)) % 2=1 by omega]
    ring
  · rw [e,show (jump^[n] v+3^(wt n v)) % 2=0 by omega]
    ring

theorem moment (z : ℝ) (n : ℕ) :
    (∑ v ∈ range (2^n), z^(wt n v)) = (1+z)^n := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    rw [pow_succ 2, mul_two, sum_range_add, ← sum_add_distrib, pow_succ, ← ih, sum_mul]
    exact sum_congr rfl fun v _ => weight_pair z n v

open Real

noncomputable def rate := (1+√3)/√2

private noncomputable def base : ℝ := 1931872/1000000

private theorem smaller : base^20 ≤ (2:ℝ)^19 := by norm_num [base]

lemma rate_le : rate ≤ base := by
  have h : rate ≤ 1931852/1000000 := by
    have sp := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have h3 : √3 ≤ 1732051 / 1000000 := by
      rw [← sq_le_sq₀ (by positivity) (by positivity),sp]
      norm_num
    rw [rate, ← sq_le_sq₀ (by positivity) (by positivity),div_pow,
      Real.sq_sqrt (by norm_num),div_le_iff₀ (by norm_num)]
    nlinarith only [sp,h3]
  exact h.trans (by norm_num [base])

open scoped Classical

def X (t x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => jump y) t
abbrev Arc (h x n : ℕ) := h < x ∧ x < 2*h ∧ x % 2 = 1 ∧ 0 < n ∧
  X n x = h ∧ ∀ i < n, h < X i x
def O (x n : ℕ) := (range (n+1)).filter (fun i => X i x % 2 = 1)
noncomputable def F (h x n b : ℕ) :=
  let k := (O x n).card
  let q := ∑ i ∈ O x n, (8*k*h)/(3*b*X i x)
  (k : ℝ) * log 3 + (b : ℝ) * (q : ℝ) / (8 * (k : ℝ) * (h : ℝ))
noncomputable def S (h t : ℕ) :=
  ((Ioo h (2*h)).product (Icc 1 t)).filter (fun z => Arc h z.1 z.2)
noncomputable def W (h : ℕ) (a : ℕ → ℕ) (z : ℕ × ℕ) :=
  1/(1+16*((h:ℝ)*(F h z.1 z.2 1 - (a z.1 : ℝ)*log 2))^2)
def Hs (H L : ℕ) := (Ico H (H+L)).filter (fun h => 3 ≤ h ∧ h % 4 = 3)
def EqJ (h x : ℕ) (J : ℤ) := 3*(h:ℤ)+1 = 2*(x:ℤ)+4*J
def Hit (h : ℕ) (J : ℤ) := ∃ x n, Arc h x n ∧ EqJ h x J
noncomputable def hits (H L : ℕ) (J : ℤ) := (Hs H L).filter (fun h => Hit h J)

variable {h x n H L : ℕ} {J : ℤ}

lemma X_iter (n x : ℕ) : X n x = jump^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change jump (X n x) = _
    rw [ih,Function.iterate_succ_apply']

lemma Arc.low (a : Arc h x n) {i : ℕ} (hi : i ≤ n) : h ≤ X i x := by
  rcases hi.eq_or_lt with rfl|lt
  · exact a.2.2.2.2.1.ge
  · exact (a.2.2.2.2.2 _ lt).le

def words (k : ℕ) :=
  (range (2^k)).filter fun v => 2^k ≤ 4*3^(wt k v)

lemma Arc.word (a : Arc h x n) {k : ℕ} (kn : k ≤ n) (big : 2^k ≤ h) :
    x % 2^k ∈ words k := by
  have low := a.low kn
  rw [X_iter] at low
  have lift := (jump_lift k (x % 2^k) (x/2^k)).1
  rw [Nat.mod_add_div] at lift
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
  rw [← lift]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < x by have := a.1; omega)
  have ux := (a.2.1.trans_le (Nat.mul_le_mul_left 2 low)).le
  have bound := high k x
  nlinarith only [Nat.mul_le_mul_left (2^k) ux,bound,
    Nat.mul_le_mul_left (3^(wt k x)) (big.trans a.1.le)]

lemma word_bound (k : ℕ) : ((words k).card : ℝ) ≤ 2*base^k := by
  have lower (v : ℕ) (hv : v ∈ words k) : (√2)^k ≤ 2*(√3)^(wt k v) := by
    have e := (mem_filter.mp hv).2
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,pow_right_comm (√2),
      pow_right_comm (√3),Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num
    exact_mod_cast e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold rate; positivity) rate_le k) (by norm_num : (0:ℝ) ≤ 2))
  rw [rate,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _ ∈ words k, (√2)^k := by simp
    _ ≤ ∑ v ∈ words k, 2*(√3)^(wt k v) := sum_le_sum lower
    _ ≤ ∑ v ∈ range (2^k), 2*(√3)^(wt k v) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = _ := by rw [← mul_sum,moment]

lemma all_words (N : ℕ) :
    (((range (N+1)).sigma words).card : ℝ) ≤ 6*base^N := by
  rw [card_sigma,Nat.cast_sum]
  apply (sum_le_sum (s := range (N+1)) (fun i _ => word_bound i)).trans
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,pow_succ]
    have b : 3/2 ≤ base := by norm_num [base]
    nlinarith only [ih,mul_le_mul_of_nonneg_right b (show 0 ≤ base^N by unfold base; positivity)]

/-- At the truncation length the width of the height interval rules out
collisions. Below it the two affine slopes have opposite parity. -/
lemma different {h' x' n' k N : ℕ}
    (a : Arc h x n) (a' : Arc h' x' n')
    (e : EqJ h x J) (e' : EqJ h' x' J)
    (length : k = min N n) (length' : k = min N n')
    (cong : x % 2^k = x' % 2^k) (dist : h' < h+2^(N+1)) (lt : h < h') : False := by
  unfold EqJ at e e'
  have xl : x < x' := by omega
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' xl.le).mp cong
  have eq : x' = x + 2^k*b := by omega
  have bp : 0 < b := by by_contra! hh; rw [show b = 0 by omega,mul_zero] at eq; omega
  by_cases last : k = N
  · rw [last] at eq
    have dv : 2^(N+1) ∣ 3*(h'-h) := by
      refine ⟨b,?_⟩
      rw [pow_succ',mul_assoc]
      omega
    have co : Nat.Coprime (2^(N+1)) 3 :=
      (show Nat.Coprime 2 3 by decide).pow_left _
    have low := Nat.le_of_dvd (show 0 < h'-h by omega) (co.dvd_of_dvd_mul_left dv)
    omega
  have end1 : jump^[k] x = h := by rw [← X_iter,show k=n by omega]; exact a.2.2.2.2.1
  have end2 : jump^[k] x' = h' := by rw [← X_iter,show k=n' by omega]; exact a'.2.2.2.2.1
  rw [eq,(jump_lift k x b).2,end1] at end2
  have bad : 3*3^(wt k x) = 2*2^k := by
    apply Nat.eq_of_mul_eq_mul_right bp
    rw [mul_assoc,mul_assoc]
    omega
  have odd : 3^(wt k x) % 2 = 1 := by rw [Nat.pow_mod]; simp
  omega

lemma count (pos : 0 < L) (hl : L ≤ H) (J : ℤ) :
    ((hits H L J).card : ℝ) ≤ 6*(L:ℝ)^((19:ℝ)/20) := by
  let N := Nat.log 2 L
  have lo : 2^N ≤ L := Nat.pow_log_le_self 2 pos.ne'
  have hi : L < 2^(N+1) := Nat.lt_pow_succ_log_self (by decide) L
  let A := hits H L J
  let B := (range (N+1)).sigma words
  have bounds (i : ↥A) : H ≤ i.val ∧ i.val < H+L :=
    mem_Ico.mp (mem_filter.mp (mem_filter.mp i.property).1).1
  have data (i : ↥A) : ∃ x n, Arc i.val x n ∧ EqJ i.val x J :=
    (mem_filter.mp i.property).2
  choose x n path eff using data
  let k (i : ↥A) := min N (n i)
  let code (i : ↥A) : ↥B := ⟨⟨k i,x i % 2^(k i)⟩,
    mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)),
      (path i).word (min_le_right _ _) ((Nat.pow_le_pow_right (by decide)
        (min_le_left _ _)).trans (lo.trans (hl.trans (bounds i).1)))⟩⟩
  have inj : Function.Injective code := by
    intro i j eq
    have ek : k i = k j := congrArg (fun w : ↥B => w.val.1) eq
    have ex : x i % 2^(k i) = x j % 2^(k j) :=
      congrArg (fun w : ↥B => w.val.2) eq
    rw [← ek] at ex
    have bi := bounds i
    have bj := bounds j
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with lt|same|gt
    · exact (different (path i) (path j) (eff i) (eff j)
        (show k i = min N (n i) from rfl) ek ex (by omega) lt).elim
    · exact same
    · exact (different (path j) (path i) (eff j) (eff i)
        (show k i = min N (n j) from ek) rfl ex.symm (by omega) gt).elim
  have lim := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe,Fintype.card_coe] at lim
  apply ((Nat.cast_le (α := ℝ)).mpr lim).trans
  refine (all_words N).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),show (19:ℝ)/20*(↑(20:ℕ)) = ↑(19:ℕ) by norm_num,
    Real.rpow_natCast,pow_right_comm base]
  apply (pow_le_pow_left₀ (by unfold base; positivity) smaller N).trans
  rw [pow_right_comm (2:ℝ)]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast lo) _

/-- A finite tail bound used both for rounding error along one orbit
and for summing the envelope over all integer offsets. -/
lemma reciprocals (A : Finset ℕ) {b : ℕ} (bp : 0 < b) (low : ∀ i ∈ A, b ≤ i) :
    ∑ i ∈ A, 1/(i:ℝ)^2 ≤ 2/(b:ℝ) := by
  let m := b + A.sup id + 1
  have sub : A ⊆ Ico b m := by
    intro i hi
    have up : i ≤ A.sup id := le_sup (f := id) hi
    exact mem_Ico.mpr ⟨low i hi,by unfold m; omega⟩
  have bm : b ≤ m := by unfold m; omega
  let f (i : ℕ) := -2/(i:ℝ)
  calc
    _ ≤ ∑ i ∈ Ico b m, 1/(i:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ ∑ i ∈ Ico b m, (f (i+1) - f i) := by
      apply sum_le_sum
      intro i hi
      have ip := bp.trans_le (mem_Ico.mp hi).1
      have il : 1 ≤ (i:ℝ) := by exact_mod_cast ip
      simp only [f,Nat.cast_add,Nat.cast_one]
      field_simp
      linarith
    _ = f m - f b := sum_Ico_sub f bm
    _ ≤ _ := by
      unfold f
      have : 0 ≤ 2/(m:ℝ) := by positivity
      rw [neg_div,neg_div]
      linarith

lemma Arc.injective (a : Arc h x n) :
    Set.InjOn (fun i => X i x) ↑(range (n+1)) := by
  have sep (i j : ℕ) (ij : i < j) (jn : j ≤ n) (eq : X i x = X j x) : False := by
    have step : X (n-j+i) x = X n x := by
      rw [X_iter,Function.iterate_add_apply,← X_iter i x,eq,X_iter,
        ← Function.iterate_add_apply,Nat.sub_add_cancel jn,X_iter]
    have low := a.2.2.2.2.2 (n-j+i) (by omega)
    rw [step,a.2.2.2.2.1] at low
    exact (lt_irrefl _ low)
  intro i hi j hj eq
  have il := mem_range.mp hi
  have jl := mem_range.mp hj
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact (sep _ _ lt (by omega) eq).elim
  · rfl
  · exact (sep _ _ gt (by omega) eq.symm).elim

lemma Arc.unique (a : Arc h x n) {m : ℕ} (b : Arc h x m) : n = m := by
  rcases lt_trichotomy n m with lt|rfl|gt
  · exact (ne_of_lt (b.2.2.2.2.2 n lt) a.2.2.2.2.1.symm).elim
  · rfl
  · exact (ne_of_lt (a.2.2.2.2.2 m gt) b.2.2.2.2.1.symm).elim

lemma Arc.tail (a : Arc h x n) (hp : 0 < h) :
    ∑ i ∈ O x n, 1/(X i x:ℝ)^2 ≤ 2/(h:ℝ) := by
  let A := (O x n).image (fun i => X i x)
  have inj : Set.InjOn (fun i => X i x) ↑(O x n) :=
    a.injective.mono (by intro i hi; exact (mem_filter.mp hi).1)
  have low : ∀ y ∈ A, h ≤ y := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact a.low (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))
  simpa only [A,sum_image inj] using reciprocals A hp low

noncomputable def term (b y : ℕ) := log 3 + ((b/(3*y) : ℕ):ℝ)/(b:ℝ)
noncomputable def exactLog (y : ℕ) := log (3 + 1/(y:ℝ))

lemma rounding {b y : ℕ} (bp : 0 < b) (yp : 0 < y) :
    exactLog y ≤ term b y + 1/(b:ℝ) ∧ term b y ≤ exactLog y + 1/(y:ℝ)^2 := by
  let u := 1/(3*(y:ℝ))
  have up : 0 < u := by unfold u; positivity
  have iden : exactLog y = log 3 + log (1+u) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    unfold exactLog u
    congr 1
    ring_nf
  have inc : log (1+u) ≤ u := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1+u by positivity)]
  have dec : u ≤ log (1+u) + 1/(y:ℝ)^2 := by
    have e : u ≤ 1-(1+u)⁻¹ + u^2 := by
      field_simp
      nlinarith only [pow_pos up 3]
    have sq : u^2 ≤ 1/(y:ℝ)^2 := by
      unfold u
      field_simp
      norm_num
    exact e.trans (add_le_add (Real.one_sub_inv_le_log_of_pos (by positivity)) sq)
  have cast : ((b/(3*y) : ℕ):ℝ) ≤ (b:ℝ)/(3*y) := by
    simpa using (Nat.cast_div_le (α := ℝ) (m := b) (n := 3*y))
  have lower : ((b/(3*y) : ℕ):ℝ)/(b:ℝ) ≤ u := by
    rw [div_le_iff₀ (by positivity)]
    exact cast.trans_eq (by unfold u; ring)
  have upper : u ≤ ((b/(3*y) : ℕ):ℝ)/(b:ℝ) + 1/(b:ℝ) := by
    have e : (b:ℝ) < 3*y*(((b/(3*y) : ℕ):ℝ)+1) := by
      exact_mod_cast (Nat.lt_mul_div_succ b (by positivity : 0 < 3*y))
    unfold u
    rw [← add_div]
    field_simp
    nlinarith only [e]
  rw [iden]
  unfold term
  constructor <;> linarith only [inc,dec,upper,lower]

lemma step_log (y : ℕ) (yp : 0 < y) :
    (if y % 2 = 1 then exactLog y else 0) =
      log 2 + (log (jump y) - log y) := by
  have jp : 0 < jump y := by unfold jump; split <;> omega
  have iden : log 2 + (log (jump y) - log y) = log ((2:ℝ)*jump y / y) := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity)]
    ring
  rw [iden]
  split
  · rename_i odd
    have eq : (2:ℝ)*jump y = 3*(y:ℝ)+1 := by
      exact_mod_cast (show 2*jump y = 3*y+1 by unfold jump; split <;> omega)
    rw [eq,exactLog]
    congr 1
    field_simp
  · rename_i even
    have eq : (2:ℝ)*jump y = y := by
      exact_mod_cast (show 2*jump y = y by unfold jump; split <;> omega)
    rw [eq,div_self (by positivity),Real.log_one]

def center (h : ℕ) := (3*h+1)/2

lemma Arc.telescope (a : Arc h x n) (hp : 0 < h) (odd : h % 4 = 3) :
    ∑ i ∈ O x n, exactLog (X i x) =
      ((n:ℝ)+1)*log 2 + (log (center h) - log x) := by
  have last : X (n+1) x = center h := by
    change jump (X n x) = _
    rw [a.2.2.2.2.1]
    unfold jump center
    split <;> omega
  let f (i : ℕ) := log (X i x)
  rw [O,sum_filter]
  calc
    _ = ∑ i ∈ range (n+1), (log 2 + (f (i+1) - f i)) := by
      exact sum_congr rfl fun i hi =>
        step_log (X i x) (hp.trans_le (a.low (Nat.le_of_lt_succ (mem_range.mp hi))))
    _ = _ := by
      rw [sum_add_distrib,sum_range_sub,sum_const,card_range,nsmul_eq_mul]
      simp only [f,last,Nat.cast_add,Nat.cast_one]
      rfl

lemma Arc.approx (a : Arc h x n) (hp : 0 < h) (odd : h % 4 = 3) :
    |(h:ℝ)*(F h x n 1 - (((n:ℝ)+1)*log 2 + (log (center h) - log x)))| ≤ 2 := by
  let k := (O x n).card
  let b := 8*k*h
  have kp : 0 < k := by
    exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega),a.2.2.1⟩⟩
  have bp : 0 < b := by unfold b; positivity
  have total : F h x n 1 = ∑ i ∈ O x n, term b (X i x) := by
    simp only [F,term,b,k,Nat.cast_one,mul_one,one_mul,Nat.cast_sum,sum_add_distrib,
      sum_const,nsmul_eq_mul,← sum_div,Nat.cast_mul,Nat.cast_ofNat]
  have step (i : ℕ) (hi : i ∈ O x n) :=
    rounding bp (hp.trans_le (a.low (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))))
  have up := sum_le_sum (s := O x n) (fun i hi => (step i hi).1)
  have down := sum_le_sum (s := O x n) (fun i hi => (step i hi).2)
  rw [sum_add_distrib, sum_const,nsmul_eq_mul] at up
  rw [sum_add_distrib] at down
  have lost : ((O x n).card:ℝ)*(1/(b:ℝ)) ≤ 2/(h:ℝ) := by
    change (k:ℝ)*(1/((↑(8*k*h : ℕ)):ℝ)) ≤ _
    push_cast
    field_simp
    norm_num
  have p : 0 < (h:ℝ) := by positivity
  rw [total,← a.telescope hp odd,abs_mul,abs_of_pos p,mul_comm,← le_div_iff₀ p,abs_le]
  constructor
  · linarith only [up,lost]
  · linarith only [down,a.tail hp]

lemma log_gap {A B H d r : ℝ} (pa : 0 < A) (pb : 0 < B) (cap : A ≤ 4*H)
    (gap : d ≤ A-B) (dist : log A - log B ≤ |r|) : d ≤ 4*H*|r| := by
  have le := Real.one_sub_inv_le_log_of_pos (div_pos pa pb)
  rw [Real.log_div pa.ne' pb.ne',inv_div] at le
  calc
    _ ≤ A-B := gap
    _ = A*(1-B/A) := by field_simp
    _ ≤ A*|r| := mul_le_mul_of_nonneg_left (le.trans dist) pa.le
    _ ≤ _ := mul_le_mul_of_nonneg_right cap (abs_nonneg _)

/-- For the nearest three possible shifts the ordinary separation of
the endpoints already gives a uniform logarithmic separation. -/
lemma separation (a : Arc h x n) (j : ℕ) :
    |(center h:ℝ)-x| ≤ 4*(h:ℝ)*
      |((n:ℝ)+1)*log 2 + (log (center h) - log x) - j*log 2| := by
  have hl := a.1
  have hh := a.2.1
  have cp : 0 < center h := by unfold center; omega
  have xp : 0 < x := by omega
  have e1 : (center h:ℝ) ≤ 2*h := by exact_mod_cast (show center h ≤ 2*h by unfold center; omega)
  have e2 : (x:ℝ) ≤ 2*h := by exact_mod_cast hh.le
  have e3 : 2*(center h:ℝ) ≤ 3*x := by exact_mod_cast
    (show 2*center h ≤ 3*x by unfold center; omega)
  have e4 : 2*(x:ℝ) ≤ 3*center h := by exact_mod_cast
    (show 2*x ≤ 3*center h by unfold center; omega)
  have cpos : 0 < (center h:ℝ) := by positivity
  have xpos : 0 < (x:ℝ) := by positivity
  have lg : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  let r := ((n:ℝ)+1)*log 2 + (log (center h) - log x) - j*log 2
  have pos := le_abs_self r
  have neg := neg_le_abs r
  unfold r at *
  rcases lt_trichotomy (n+1) j with lt|eq|gt
  · have more : ((n:ℝ)+1)+1 ≤ j := by exact_mod_cast lt
    refine log_gap (A := 2*x) (B := center h) (by positivity) cpos
      (by linarith) (by rw [abs_le]; constructor <;> linarith) ?_
    rw [Real.log_mul (by norm_num) xpos.ne']
    linarith only [neg,mul_le_mul_of_nonneg_right more lg]
  · have same : (n:ℝ)+1 = j := by exact_mod_cast eq
    rcases le_total (x:ℝ) (center h) with hi|lo
    · refine log_gap cpos xpos (by linarith) (by rw [abs_of_nonneg (sub_nonneg.mpr hi)]) ?_
      rw [same] at pos ⊢
      linarith only [pos]
    · refine log_gap xpos cpos (by linarith) (by rw [abs_of_nonpos (sub_nonpos.mpr lo)]; linarith) ?_
      rw [same] at neg ⊢
      linarith only [neg]
  · have less : (j:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast gt
    refine log_gap (A := 2*center h) (B := x) (by positivity) xpos
      (by linarith) (by rw [abs_le]; constructor <;> linarith) ?_
    rw [Real.log_mul (by norm_num) cpos.ne']
    linarith only [pos,mul_le_mul_of_nonneg_right less lg]

def off (h x : ℕ) : ℤ := (3*(h:ℤ)+1-2*x)/4
noncomputable def roof (J : ℤ) : ℝ := 64 / ((J.natAbs : ℝ)+1)^2

lemma Arc.offset (a : Arc h x n) (odd : h % 4 = 3) : EqJ h x (off h x) := by
  have := a.2.2.1
  unfold EqJ off
  omega

lemma majorize (a : Arc h x n) (hp : 3 ≤ h) (odd : h % 4 = 3)
    (e : EqJ h x J) (j : ℕ) :
    1/(1+16*((h:ℝ)*(F h x n 1 - j*log 2))^2) ≤ roof J := by
  let z := (h:ℝ)*(F h x n 1 - j*log 2)
  let t := ((n:ℝ)+1)*log 2 + (log (center h) - log x)
  have approx : |(h:ℝ)*(F h x n 1 - t)| ≤ 2 := a.approx (by omega) odd
  have gap : |(center h:ℝ)-x| ≤ 4*(h:ℝ)*|t - j*log 2| := separation a j
  have cmp : (h:ℝ)*|t - j*log 2| ≤ |z|+2 := by
    rw [← abs_of_nonneg (Nat.cast_nonneg h : 0 ≤ (h:ℝ)), ← abs_mul]
    rw [show (h:ℝ)*(t-j*log 2) = z - h*(F h x n 1 - t) by unfold z; ring]
    exact (abs_sub _ _).trans (add_le_add_right approx _)
  have d : (center h:ℝ) - x = 2*J := by
    have d' : (center h:ℤ) - x = 2*J := by unfold center; unfold EqJ at e; omega
    exact_mod_cast d'
  have ab : (J.natAbs:ℝ) = |(J:ℝ)| := by
    rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs]
  rw [d,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),← ab,mul_assoc] at gap
  have bnd : (J.natAbs:ℝ)+1 ≤ 2*|z|+5 := by linarith only [gap,cmp]
  have sq := pow_le_pow_left₀ (by positivity) bnd 2
  change 1/(1+16*z^2) ≤ _
  rw [roof,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [sq,sq_nonneg (2*|z|-5),sq_abs z,sq_nonneg z]

lemma roof_half (A : Finset ℤ)
    (inj : Set.InjOn (fun j : ℤ => j.natAbs + 1) ↑A) : ∑ J ∈ A, roof J ≤ 128 := by
  let B := A.image (fun j => j.natAbs + 1)
  have low : ∀ i ∈ B, 1 ≤ i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    omega
  have bound := reciprocals B (by decide : 0 < 1) low
  unfold B at bound
  rw [sum_image inj] at bound
  simp only [Nat.cast_add,Nat.cast_one,div_one] at bound
  calc
    _ = 64*(∑ j ∈ A, 1/((j.natAbs:ℝ)+1)^2) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by unfold roof; ring
    _ ≤ _ := by linarith only [bound]

lemma roof_total (A : Finset ℤ) : ∑ J ∈ A, roof J ≤ 256 := by
  rw [← sum_filter_add_sum_filter_not A (fun j => 0 ≤ j)]
  rw [show (256:ℝ) = 128+128 by norm_num]
  apply add_le_add <;> apply roof_half <;> intro i hi j hj eq <;>
    have a := (mem_filter.mp hi).2 <;> have b := (mem_filter.mp hj).2 <;>
    change i.natAbs + 1 = j.natAbs + 1 at eq <;> omega

lemma mass (pos : 0 < L) (hl : L ≤ H) (t : ℕ → ℕ) (a : ℕ → ℕ → ℕ) :
    (∑ h ∈ Hs H L, ∑ z ∈ S h (t h), W h (a h) z) ≤ 4300*(L:ℝ)^((19:ℝ)/20) := by
  let offsets (h : ℕ) := (S h (t h)).image fun z => off h z.1
  let A := (Hs H L).biUnion offsets
  let g (h : ℕ) (J : ℤ) := if Hit h J then roof J else 0
  have row (h : ℕ) (hh : h ∈ Hs H L) :
      ∑ z ∈ S h (t h), W h (a h) z ≤ ∑ J ∈ A, g h J := by
    obtain ⟨hp,odd⟩ := (mem_filter.mp hh).2
    have path (z : ℕ × ℕ) (hz : z ∈ S h (t h)) : Arc h z.1 z.2 := (mem_filter.mp hz).2
    apply sum_le_sum_of_injOn (fun z => off h z.1)
    · intro u hu v hv eq
      have p := path _ hu
      have r := path _ hv
      have h1 := p.offset odd
      have h2 := r.offset odd
      change off h u.1 = off h v.1 at eq
      unfold EqJ at h1 h2
      have same : u.1 = v.1 := by omega
      rw [same] at p
      exact Prod.ext same (p.unique r)
    · exact subset_biUnion_of_mem offsets hh
    · intro z hz
      have ar := path z hz
      have je := ar.offset odd
      have hit : Hit h (off h z.1) := ⟨z.1,z.2,ar,je⟩
      simp only [g,ite_eq_left hit]
      exact majorize ar hp odd je _
    · intro J _ _
      unfold g roof
      split <;> positivity
  let R := (L:ℝ)^((19:ℝ)/20)
  have rp : 0 ≤ R := by unfold R; positivity
  have col (J : ℤ) : ∑ h ∈ Hs H L, g h J ≤ 6 * R * roof J := by
    simp only [g,← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (count pos hl J) (by unfold roof; positivity)
  calc
    _ ≤ ∑ h ∈ Hs H L, ∑ J ∈ A, g h J := sum_le_sum row
    _ = ∑ J ∈ A, ∑ h ∈ Hs H L, g h J := sum_comm
    _ ≤ ∑ J ∈ A, 6*R*roof J := sum_le_sum fun J _ => col J
    _ = 6*R*∑ J ∈ A, roof J := (mul_sum _ _ _).symm
    _ ≤ 6*R*256 := mul_le_mul_of_nonneg_left (roof_total A) (by positivity)
    _ ≤ 4300*R := by linarith

end BridgeFoot

theorem Conjectures.Collatz.BridgeIntervalMass : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ i < n, h < X i x; let O : ℕ → ℕ → Finset ℕ := fun x n => (Finset.range (n + 1)).filter (fun i => X i x % 2 = 1); let F : ℕ → ℕ → ℕ → ℕ → ℝ := fun h x n b => let k := (O x n).card; let q := ∑ i ∈ O x n, (8 * k * h) / (3 * b * X i x); (k : ℝ) * Real.log 3 + (b : ℝ) * (q : ℝ) / (8 * (k : ℝ) * (h : ℝ)); let S : ℕ → ℕ → Finset (ℕ × ℕ) := fun h t => ((Finset.Ioo h (2 * h)).product (Finset.Icc 1 t)).filter (fun z => Arc h z.1 z.2); let W : ℕ → (ℕ → ℕ) → ℕ × ℕ → ℝ := fun h a z => 1 / (1 + 16 * ((h : ℝ) * (F h z.1 z.2 1 - (a z.1 : ℝ) * Real.log 2)) ^ 2); 
    let Hs : ℕ → ℕ → Finset ℕ := fun H L => (Finset.Ico H (H+L)).filter (fun h => 3 ≤ h ∧ h % 4 = 3);
    let Hit : ℕ → ℤ → Prop := fun h J => ∃ x n : ℕ, Arc h x n ∧ 3 * (h : ℤ) + 1 = 2 * (x : ℤ) + 4 * J;
    ∀ H L : ℕ, 0 < L → L ≤ H →
      (∀ J : ℤ, (((Hs H L).filter (fun h => Hit h J)).card : ℝ) ≤ 3200 * (L : ℝ) ^ ((19 : ℝ) / 20)) ∧
      (∀ (t : ℕ → ℕ) (a : ℕ → ℕ → ℕ),
        (∑ h ∈ Hs H L, ∑ z ∈ S h (t h), W h (a h) z) ≤ 4300 * (L : ℝ) ^ ((19 : ℝ) / 20)))) := by
  dsimp only
  intro H L pos hl
  refine ⟨fun J => (BridgeFoot.count pos hl J).trans ?_, BridgeFoot.mass pos hl⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
