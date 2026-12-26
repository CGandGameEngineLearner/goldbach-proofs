import Conjectures.Collatz.InverseSublinearBias.Hits

noncomputable section
open Finset
namespace SubBias

/-- 对所有充分小的正参数成立。 -/
def Small (P : ℝ → Prop) : Prop := ∃ a : ℝ, 0 < a ∧ ∀ p, 0 < p → p < a → P p

variable {P Q : ℝ → Prop} {p c M : ℝ} {r B L q : ℕ}

lemma Small.mono (h : Small P) (f : ∀ p, 0 < p → P p → Q p) : Small Q := by
  obtain ⟨a,ha,g⟩ := h
  exact ⟨a,ha,fun p hp hu => f p hp (g p hp hu)⟩

lemma Small.and (h : Small P) (k : Small Q) : Small (fun p => P p ∧ Q p) := by
  obtain ⟨a,ha,f⟩ := h
  obtain ⟨b,hb,g⟩ := k
  exact ⟨min a b,lt_min ha hb,fun p hp hu =>
    ⟨f p hp (lt_min_iff.mp hu).1, g p hp (lt_min_iff.mp hu).2⟩⟩

lemma small_le {a : ℝ} (h : 0 < a) : Small (fun p => p ≤ a) :=
  ⟨a,h,fun _ _ hu => hu.le⟩

lemma small_mul (C : ℝ) {a : ℝ} (h : 0 < a) : Small (fun p => p*C ≤ a) := by
  have h1 : 0 < |C|+1 := by positivity
  refine (small_le (show 0 < a/(|C|+1) by positivity)).mono ?_
  intro p hp hu
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    hp.le).trans ((le_div_iff₀ h1).mp hu)

lemma small_sixth (C : ℝ) {a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) :
    Small (fun p => C*p^6 ≤ a*p) := by
  refine ((small_mul C ha).and (small_le zero_lt_one)).mono ?_
  rintro p hp ⟨ht,hu⟩
  calc
    _ ≤ C*p^2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hu (by decide)) hC
    _ = p*C*p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ht hp.le

/-- 组长、区间端点及一组后的损失。 -/
structure Regime (p c : ℝ) (r B L q : ℕ) : Prop where
  hr : 1024 ≤ r
  hp : 0 < p
  tiny : p ≤ 1/1000000
  hc : 0 < c
  hb : (B:ℝ)*p ≤ r
  start : 1 ≤ (L:ℝ)*p
  delay : L+2*r ≤ B
  half : q ≤ B
  qhi : (q:ℝ)*p ≤ (r:ℝ)/2
  qlo : (r:ℝ)/5 ≤ ((q:ℝ)/2-2*r)*p
  chance : 1/100 ≤ 1-rest p (B-L-2*r) r
  weak : ∀ n x t, Tick (residual x) t → t ≤ B → U p r n 1 x ≤ 1-c*p
  strong : ∀ n x t, Tick (residual x) t → L ≤ t → t ≤ B → U p r n 1 x ≤ 1-100000*p

lemma Regime.hq (g : Regime p c r B L q) : p ≤ 1 := by linarith [g.tiny]
lemma Regime.lt (g : Regime p c r B L q) : p < 1 := by linarith [g.tiny]
lemma Regime.rpos (g : Regime p c r B L q) : 0 < r := by have := g.hr; omega
lemma Regime.lpos (g : Regime p c r B L q) : 0 < L := by
  by_contra! h
  have e := g.start
  norm_num [show L = 0 by omega] at e

lemma times_exist (hr : 1024 ≤ r) (hM : 1 ≤ M) (hR : 1024*(M+2)^2 ≤ r)
    (hp : 0 < p) (ht : p ≤ 1/1000000) (hh : p*r ≤ 1/2) :
    ∃ B L q : ℕ, B*p ≤ r ∧ M ≤ L*p ∧ L+2*r ≤ B ∧ q ≤ B ∧
    q*p ≤ (r:ℝ)/2 ∧ (r:ℝ)/5 ≤ ((q:ℝ)/2-2*r)*p ∧
    1/100 ≤ 1-rest p (B-L-2*r) r := by
  let B := ⌊(r:ℝ)/p⌋₊
  let L := ⌈M/p⌉₊
  let q := ⌊((r:ℝ)/2)/p⌋₊
  have hr' : (1024:ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (B:ℝ)*p ≤ r := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have h2 : (r:ℝ) < ((B:ℝ)+1)*p := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have h3 : M ≤ (L:ℝ)*p := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h4 : (L:ℝ) < M/p+1 := Nat.ceil_lt_add_one (div_nonneg (zero_le_one.trans hM) hp.le)
  have h5 : ((L:ℝ)-1)*p < M := (lt_div_iff₀ hp).mp (by linarith)
  have h6 : (q:ℝ)*p ≤ (r:ℝ)/2 := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have h7 : (r:ℝ)/2 < ((q:ℝ)+1)*p := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have h8 : L+2*r ≤ B := by
    have e : (L:ℝ)+2*r ≤ B := by
      apply le_of_mul_le_mul_right _ hp
      nlinarith
    exact_mod_cast e
  have h9 : q ≤ B := by
    have e : (q:ℝ) ≤ B := le_of_mul_le_mul_right (by linarith) hp
    exact_mod_cast e
  refine ⟨B,L,q,h1,h3,h8,h9,h6,by linarith,?_⟩
  have hn : (r:ℝ) ≤ ↑(B-L-2*r:ℕ)*p + (M+2) := by
    rw [Nat.cast_sub (by omega : 2*r ≤ B-L),Nat.cast_sub (by omega : L ≤ B)]
    push_cast
    linarith
  refine rest_upper hp.le (by linarith) (by linarith : 1 ≤ M+2) ?_ hn
  have h10 : 128*(M+2)^2 ≤ ↑(B-L-2*r:ℕ)*p := by nlinarith only [hM,hR,hn,sq_nonneg M]
  unfold varB
  have h11 : 0 ≤ ↑(B-L-2*r:ℕ)*p := by positivity
  nlinarith only [ht,h10,h11]

theorem select_regime : ∃ r : ℕ, ∃ c : ℝ, 1024 ≤ r ∧ 0 < c ∧
    Small (fun p => ∃ B L q, Regime p c r B L q) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (40000000 / ((1/200)*(largeGap^2/2)))
  have hj := (div_lt_iff₀ (by have := largeGap_pos; positivity)).mp hJ
  obtain ⟨T,N,he,hT⟩ := shifts_many J
  let M : ℝ := 128*((N:ℝ)+2)^2+1
  have hM : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  obtain ⟨r,hR⟩ := exists_nat_gt (1024*(M+2)^2)
  have hr : 1024 ≤ r := by exact_mod_cast (show (1024:ℝ) ≤ r by nlinarith)
  obtain ⟨W,hw⟩ := wide_exists r T
  let c := smallWin r / 400
  have hc : 0 < c := div_pos (smallWin_pos r) (by norm_num)
  refine ⟨r,c,hr,hc,?_⟩
  have h1 := small_le (by norm_num : (0:ℝ) < 1/1000000)
  have h2 := small_mul (r:ℝ) (by norm_num : (0:ℝ) < 1/2)
  have h3 := small_mul (↑(2*W+1:ℕ):ℝ) (by norm_num : (0:ℝ) < 1/2)
  have h4 := small_sixth _ (mul_nonneg (windowToll_nonneg r 2) (price_nonneg r)) hc
  have h5 := small_sixth _ (mul_nonneg (windowToll_nonneg r (2*W+1)) (price_nonneg r))
    (by norm_num : (0:ℝ) < 100000)
  refine (h1.and (h2.and (h3.and (h4.and h5)))).mono ?_
  rintro p hp ⟨ht,hu,hv,hg,hf⟩
  obtain ⟨B,L,q,hb,hl,hD,hh,hq,hd,he'⟩ := times_exist hr hM hR.le hp ht hu
  refine ⟨B,L,q,hr,hp,ht,hc,hb,hM.trans hl,hD,hh,hq,hd,he',?_,?_⟩
  · intro n x t hx htb
    have hm := (mul_le_mul_of_nonneg_right
      (by exact_mod_cast htb : (t:ℝ) ≤ B) hp.le).trans hb
    have g := tick_pay hr hx hp (by linarith) hm n
    unfold c at *
    linarith only [hg,g]
  · intro n x t hx htl htb
    have hm := (mul_le_mul_of_nonneg_right
      (by exact_mod_cast htb : (t:ℝ) ≤ B) hp.le).trans hb
    have hh' := hl.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast htl : (L:ℝ) ≤ t) hp.le)
    have g := hits_pay (by omega : 29 ≤ r) hT hw hp (by linarith) hv hx hm hh' n
    rw [he] at g
    linarith only [mul_lt_mul_of_pos_left hj hp,hf,g]

end SubBias
