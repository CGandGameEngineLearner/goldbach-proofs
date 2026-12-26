import Conjectures.TriangleLogSaving.Fb11.Basic
import Conjectures.TriangleLogSaving.Fb13.Harmonic

noncomputable section
namespace FB11.ModelCalc
open scoped Classical
open Real (log)
open Finset Filter

def c (h u : ℝ) := h/(h-u)
def g (h u : ℝ) := log u - log (h-u)
def base (a i : ℕ) : ℝ := ∑ p ∈ (Icc a i).filter Nat.Prime, 1/(p:ℝ)
def weighted (h : ℝ) (a i : ℕ) : ℝ :=
  ∑ p ∈ (Icc a i).filter Nat.Prime, c h (log p) / p

lemma log_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x) / y ≤ log y - log x ∧ log y - log x ≤ (y-x) / x := by
  have hp := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hq := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at hp
  rw [Real.log_div hy.ne' hx.ne'] at hq
  constructor
  · rw [sub_div, div_self hy.ne']
    linarith only [hp]
  · rwa [sub_div, div_self hx.ne']

lemma c_step {h u : ℝ} (hu : u < h) : c h u = 1 + u/(h-u) := by
  unfold c
  have hx := sub_pos.mpr hu
  field_simp
  ring

lemma c_le {h u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v < h) :
    c h u ≤ c h v := by
  unfold c
  exact div_le_div_of_nonneg_left ((hu.trans_le huv).trans hv).le
    (sub_pos.mpr hv) (sub_le_sub_left huv h)

lemma step_gap {h u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v < h) :
    c h u * (log v - log u) ≤ g h v - g h u ∧
    g h v - g h u ≤ c h v * (log v - log u) := by
  have hu' := sub_pos.mpr (huv.trans_lt hv)
  have hv' := sub_pos.mpr hv
  have hv0 := hu.trans_le huv
  have h₁ := log_gap hu hv0
  have h₂ := log_gap hv' hu'
  rw [show h-u-(h-v) = v-u by ring] at h₂
  rw [c_step (huv.trans_lt hv), c_step hv]
  unfold g
  constructor
  · have hs : u/(h-u)*(log v-log u) ≤ (v-u)/(h-u) :=
      (mul_le_mul_of_nonneg_left h₁.2 (by positivity : 0 ≤ u/(h-u))).trans
        (le_of_eq (by field_simp))
    linarith only [hs,h₂.1]
  · have hs : (v-u)/(h-v) ≤ v/(h-v)*(log v-log u) :=
      (le_of_eq (show (v-u)/(h-v) = v/(h-v)*((v-u)/v) by field_simp)).trans
        (mul_le_mul_of_nonneg_left h₁.1 (by positivity))
    linarith only [hs,h₂.2]

lemma jump {a i : ℕ} (h : ℝ) (hi : a ≤ i) :
    weighted h a (i+1) - weighted h a i =
      c h (log (i+1:ℕ)) * (base a (i+1) - base a i) := by
  unfold weighted base
  simp only [sum_filter]
  rw [sum_Icc_succ_top (show a ≤ i + 1 by omega), sum_Icc_succ_top (show a ≤ i + 1 by omega)]
  by_cases hp : (i+1).Prime
  · simp [hp, div_eq_mul_inv]
  · simp [hp]

lemma first (h : ℝ) (a : ℕ) : weighted h a a = c h (log a) * base a a := by
  unfold weighted base
  by_cases hp : a.Prime <;> simp [hp,sum_filter,div_eq_mul_inv]

def harmError (a i : ℕ) : ℝ := base a i - (log (log i) - log (log a))
def weightedError (h : ℝ) (a i : ℕ) : ℝ := weighted h a i - (g h (log i) - g h (log a))
def residual (h : ℝ) (a i : ℕ) : ℝ :=
  weightedError h a i - c h (log i)*harmError a i

lemma change_residual {a i : ℕ} (h : ℝ) (hi : a ≤ i) :
    residual h a (i+1) - residual h a i =
      -(c h (log (i+1:ℕ)) - c h (log i))*harmError a i +
      (c h (log (i+1:ℕ))*(log (log (i+1:ℕ))-log (log i)) -
        (g h (log (i+1:ℕ))-g h (log i))) := by
  unfold residual weightedError harmError
  linarith only [jump h hi]


lemma gap_small {a i : ℕ} {l : ℝ} (hl : 0 < l)
    (ha : 0 < a) (hi : a ≤ i) (hla : l/3 ≤ log a) :
    log (log (i+1:ℕ)) - log (log i) ≤ 3/l := by
  have hi₁ : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
  have hi' := zero_lt_one.trans_le hi₁
  have hi₂ := Real.log_le_log (by exact_mod_cast ha : (0:ℝ)<a) (Nat.cast_le.mpr hi)
  have hlog : 0 < log i := (by positivity : 0 < l/3).trans_le (hla.trans hi₂)
  have hx : 0 < log (i+1:ℕ) := hlog.trans_le (Real.log_le_log hi' (by push_cast; linarith))
  have hgap : log (i+1:ℕ) - log i ≤ 1 := by
    have h0 := (log_gap hi' (show (0:ℝ)<(i+1:ℕ) by positivity)).2
    rw [Nat.cast_add_one,add_sub_cancel_left] at h0
    rw [Nat.cast_add_one]
    refine h0.trans ?_
    rw [div_le_iff₀ hi',one_mul]
    exact hi₁
  refine (log_gap hlog hx).2.trans ?_
  rw [div_le_div_iff₀ hlog hl]
  linarith only [hla,hi₂,mul_le_mul_of_nonneg_right hgap hl.le]

lemma step_ctrl {u v h l : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hv : v < h) (hgap : log v - log u ≤ 3/l) :
    |c h v*(log v - log u) - (g h v - g h u)| ≤ (c h v - c h u) * (3/l) := by
  obtain ⟨hs,ht⟩ := step_gap hu huv hv
  have hh := mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr (c_le hu huv hv))
  rw [abs_of_nonneg (sub_nonneg.mpr ht)]
  linarith only [hs,hh]

lemma residual_bd {a i : ℕ} {h l : ℝ} (hl : 0 < l)
    (ha : 0 < a) (hU : l/3 ≤ log a) (hi : a ≤ i) (hV : log i < h)
    (he : ∀ j : ℕ, a ≤ j → j ≤ i → |harmError a j| ≤ 9/l^2) :
    |residual h a i| ≤ (c h (log i) - c h (log a)) * (9/l^2+3/l) := by
  induction i, hi using Nat.le_induction with
  | base =>
    simp [residual,weightedError,harmError,first]
  | succ i hi ih =>
    have hi0 : (0:ℝ) < i := by exact_mod_cast (ha.trans_le hi)
    have hli : 0 < log i := (by positivity : (0:ℝ) < l/3).trans_le
      (hU.trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr hi)))
    have hli' : log i ≤ log (i+1:ℕ) := Real.log_le_log hi0 (by push_cast; linarith)
    have hstep := step_ctrl hli hli' hV (gap_small hl ha hi hU)
    have hprev := ih (hli'.trans_lt hV) (fun j hj hj' => he j hj (by omega))
    have hc := sub_nonneg.mpr (c_le hli hli' hV)
    have hres := (abs_add_le (-(c h (log (i+1:ℕ)) - c h (log i))*harmError a i)
      (c h (log (i+1:ℕ))*(log (log (i+1:ℕ))-log (log i)) -
        (g h (log (i+1:ℕ))-g h (log i))))
    rw [abs_mul,abs_neg,abs_of_nonneg hc] at hres
    have hsum := hres.trans (add_le_add (mul_le_mul_of_nonneg_left (he i hi (by omega)) hc) hstep)
    rw [← change_residual h hi] at hsum
    have htri := abs_add_le (residual h a (i+1)-residual h a i) (residual h a i)
    rw [sub_add_cancel] at htri
    linarith only [hprev,hsum,htri]

lemma c_size {h l u : ℝ} (hl : 24 ≤ l) (hh : l-3 ≤ h) (hu : u ≤ l/2) :
    0 ≤ c h u ∧ c h u ≤ 4 := by
  have h₁ : 0 < h-u := by linarith only [hl,hh,hu]
  have h₂ : 0 < h := by linarith only [hl,hh]
  unfold c
  exact ⟨by positivity, (div_le_iff₀ h₁).mpr (by linarith only [hl,hh,hu])⟩

lemma discrete_bd {a d : ℕ} {h l : ℝ}
    (hl : 24 ≤ l) (hh : l-3 ≤ h) (ha : 0 < a) (hu : l/3 ≤ log a)
    (had : a ≤ d) (hd : log d ≤ l/2)
    (he : ∀ j : ℕ, a ≤ j → j ≤ a^6 → |harmError a j| ≤ 1/(log a)^2) :
    |weightedError h a d| ≤ 16/l := by
  have l0 : 0 < l := by linarith only [hl]
  have hd' : (0:ℝ) < d := by exact_mod_cast ha.trans_le had
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hla : 0 < log a := (by positivity : 0 < l/3).trans_le hu
  have hv : log d < h := by linarith only [hd,hl,hh]
  have h₆ : d ≤ a^6 := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow,← Real.log_le_log_iff hd' (by positivity),Real.log_pow]
    norm_num
    linarith only [hd,hu,hl]
  have hsmall : 1/(log a)^2 ≤ 9/l^2 := by
    calc
      _ ≤ 1/(l/3)^2 := by gcongr
      _ = _ := by ring
  have he' : ∀ j : ℕ, a ≤ j → j ≤ d → |harmError a j| ≤ 9/l^2 :=
    fun j hj h => (he j hj (h.trans h₆)).trans hsmall
  have hr := residual_bd l0 ha hu had hv he'
  obtain ⟨cd0,cd4⟩ := c_size hl hh hd
  have ca0 := (c_size hl hh ((Real.log_le_log ha' (Nat.cast_le.mpr had)).trans hd)).1
  have hr' : |residual h a d| ≤ 4*(9/l^2+3/l) :=
    hr.trans (mul_le_mul_of_nonneg_right (by linarith only [cd4,ca0]) (by positivity))
  have hb : |c h (log d)*harmError a d| ≤ 4*(9/l^2) := by
    rw [abs_mul,abs_of_nonneg cd0]
    exact mul_le_mul cd4 (he' _ had le_rfl) (abs_nonneg _) (by norm_num)
  have ht := (abs_add_le (residual h a d) (c h (log d)*harmError a d)).trans (add_le_add hr' hb)
  unfold residual at ht
  rw [sub_add_cancel] at ht
  refine ht.trans ?_
  field_simp
  linarith only [hl]

lemma log_stable {x y l C : ℝ} (hl : 0 < l) (hx : l/3 ≤ x) (hy : l/3 ≤ y)
    (h : |x-y| ≤ C) : |log x - log y| ≤ 3*C/l := by
  have hx0 := (by positivity : (0:ℝ)<l/3).trans_le hx
  have hy0 := (by positivity : (0:ℝ)<l/3).trans_le hy
  have hC := (abs_nonneg _).trans h
  have h₁ : (x-y)/y ≤ 3*C/l := by
    rw [div_le_div_iff₀ hy0 hl]
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp h).2 hl.le,
      mul_le_mul_of_nonneg_left hy hC]
  have h₂ : (y-x)/x ≤ 3*C/l := by
    rw [div_le_div_iff₀ hx0 hl]
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp h).1 hl.le,
      mul_le_mul_of_nonneg_left hx hC]
  exact abs_le.mpr ⟨by linarith only [(log_gap hx0 hy0).2,h₂], (log_gap hy0 hx0).2.trans h₁⟩

lemma endpoints {u v l h b : ℝ} (hl : 24 ≤ l) (hh : l-3 ≤ h) (hh' : h ≤ l)
    (hu : l/3 ≤ u) (hu' : u ≤ l/3 + 1)
    (hv : b*l-1 ≤ v) (hv' : v ≤ b*l)
    (hb : 2/5 ≤ b) (hb' : b ≤ 1/2) :
    |g h v - g h u - (g l (b*l) - g l (l/3))| ≤ 30/l := by
  have l0 : 0 < l := by linarith only [hl]
  have h₁ : 2/5*l ≤ b*l := mul_le_mul_of_nonneg_right hb l0.le
  have h₂ : b*l ≤ 1/2*l := mul_le_mul_of_nonneg_right hb' l0.le
  have H₁ := log_stable (x:=u) (y:=l/3) (C:=1) l0 hu le_rfl
    (by rw [abs_le]; constructor <;> linarith only [hu,hu'])
  have H₂ := log_stable (x:=v) (y:=b*l) (C:=1) l0
    (by linarith only [h₁,hv,hl]) (by linarith only [h₁,hl])
    (by rw [abs_le]; constructor <;> linarith only [hv,hv'])
  have H₃ := log_stable (x:=h-u) (y:=l-l/3) (C:=4) l0
    (by linarith only [hh,hl,hu']) (by linarith only [hl])
    (by rw [abs_le]; constructor <;> linarith only [hh,hh',hu,hu'])
  have H₄ := log_stable (x:=h-v) (y:=l-b*l) (C:=4) l0
    (by linarith only [hh,hl,hv',h₂]) (by linarith only [hl,h₂])
    (by rw [abs_le]; constructor <;> linarith only [hh,hh',hv,hv'])
  unfold g
  rw [abs_le] at H₁ H₂ H₃ H₄ ⊢
  simp only [div_eq_mul_inv] at H₁ H₂ H₃ H₄ ⊢
  constructor <;> linarith only [H₁.1,H₁.2,H₂.1,H₂.2,H₃.1,H₃.2,H₄.1,H₄.2]

lemma main_log {l b : ℝ} (hl : 0 < l) (hb : exponent b) :
    g l (b*l) - g l (l/3) = if b = 1/2 then log 2 else log (4/3) := by
  have hlo : 0 < l-l/3 := by linarith only [hl]
  have hbase : g l (l/3) = log (1/2) := by
    unfold g
    rw [← Real.log_div (by positivity) hlo.ne']
    congr 1
    field_simp
    ring
  rw [hbase]
  rcases hb with rfl|rfl
  · have h₁ : 1/2*l = l-1/2*l := by ring
    unfold g
    rw [← h₁,sub_self,Real.log_div (by norm_num) (by norm_num),Real.log_one]
    simp
  · have hx : 0 < l - 2/5*l := by linarith only [hl]
    unfold g
    rw [← Real.log_div (by positivity) hx.ne']
    have h₁ : 2/5*l / (l - 2/5*l) = 2/3 := by field_simp; ring
    rw [h₁,← Real.log_div (by norm_num) (by norm_num)]
    norm_num

lemma total_est {a d : ℕ} {h l b : ℝ} (hl : 48 ≤ l) (hh : l-3 ≤ h) (hh' : h ≤ l)
    (ha : 0 < a) (hd : 0 < d)
    (hu : l/3 ≤ log a) (hu' : log a ≤ l/3 + 1)
    (hv : b*l-1 ≤ log d) (hv' : log d ≤ b*l)
    (hb : exponent b) (he : ∀ j : ℕ, a ≤ j → j ≤ a^6 →
      |harmError a j| ≤ 1/(log a)^2) :
    |weighted h a d - (if b = 1/2 then log 2 else log (4/3))| ≤ 50/l := by
  have blo : 2/5 ≤ b := by rcases hb with rfl|rfl <;> norm_num
  have bhi : b ≤ 1/2 := by rcases hb with rfl|rfl <;> norm_num
  have l0 : 0 < l := by linarith only [hl]
  have h24 : 24 ≤ l := by linarith only [hl]
  have had : a ≤ d := by
    have hlog : log a ≤ log d := by
      linarith only [hu',hv,hl,mul_le_mul_of_nonneg_right blo l0.le]
    exact Nat.cast_le.mp ((Real.log_le_log_iff (by positivity) (by positivity)).mp hlog)
  have hd' : log d ≤ l/2 := by linarith only [hv',mul_le_mul_of_nonneg_right bhi l0.le]
  have h₁ := discrete_bd h24 hh ha hu had hd' he
  have h₂ := endpoints h24 hh hh' hu hu' hv hv' blo bhi
  rw [main_log l0 hb] at h₂
  unfold weightedError at h₁
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) l0.le


def lo (Y : ℕ) := ⌊(Y:ℝ) ^ (1/3:ℝ)⌋₊ + 1
def hi (Y : ℕ) (b : ℝ) := ⌊(Y:ℝ) ^ b⌋₊

lemma lo_tend : Tendsto lo atTop atTop :=
  (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop))

lemma log_tend : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma ltwo : log 2 ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma lo_log {Y : ℕ} (hY : 1 ≤ Y) :
    L Y / 3 ≤ log (lo Y) ∧ log (lo Y) ≤ L Y / 3 + 1 := by
  have hY' : 1 ≤ (Y:ℝ) := by exact_mod_cast hY
  have hY0 := zero_lt_one.trans_le hY'
  let t : ℝ := (Y:ℝ)^(1/3:ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow hY' (by norm_num)
  have h0 := zero_lt_one.trans_le ht
  have hl : log t = L Y / 3 := by
    unfold t L
    rw [Real.log_rpow hY0]
    ring
  have h₁ : t ≤ (lo Y:ℝ) := by
    unfold lo
    rw [Nat.cast_add_one]
    exact (Nat.lt_floor_add_one t).le
  have h₂ : (lo Y:ℝ) ≤ 2*t := by
    change ((⌊t⌋₊+1:ℕ):ℝ) ≤ 2*t
    rw [Nat.cast_add_one]
    linarith only [Nat.floor_le h0.le, ht]
  have h₃ := Real.log_le_log (h0.trans_le h₁) h₂
  rw [Real.log_mul (by norm_num) h0.ne',hl] at h₃
  exact ⟨hl ▸ Real.log_le_log h0 h₁, by linarith only [h₃,ltwo]⟩

lemma hi_log {Y : ℕ} {b : ℝ} (hY : 1 ≤ Y) (hb : exponent b) :
    0 < hi Y b ∧ b * L Y - 1 ≤ log (hi Y b) ∧ log (hi Y b) ≤ b * L Y := by
  have hY' : 1 ≤ (Y:ℝ) := by exact_mod_cast hY
  have hY0 := zero_lt_one.trans_le hY'
  let t : ℝ := (Y:ℝ)^b
  have ht : 1 ≤ t := Real.one_le_rpow hY' (by rcases hb with rfl|rfl <;> norm_num)
  have h0 := zero_lt_one.trans_le ht
  have hl : log t = b * L Y := Real.log_rpow hY0 b
  have h₁ : 1 ≤ hi Y b := (Nat.one_le_floor_iff _).mpr ht
  have h₂ : 1 ≤ (hi Y b:ℝ) := by exact_mod_cast h₁
  have h₃ : t ≤ 2 * (hi Y b:ℝ) := by
    change 1 ≤ (⌊t⌋₊:ℝ) at h₂
    change t ≤ 2 * (⌊t⌋₊:ℝ)
    linarith only [Nat.lt_floor_add_one t,h₂]
  have h₄ := Real.log_le_log h0 h₃
  rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le h₂).ne',hl] at h₄
  refine ⟨h₁,by linarith only [h₄,ltwo],?_⟩
  rw [← hl]
  exact Real.log_le_log (zero_lt_one.trans_le h₂) (Nat.floor_le h0.le)

lemma log_box {Y x : ℕ} (hY : 1 ≤ Y) (hx : x ∈ box Y) :
    0 < x ∧ L Y - 3 ≤ log x ∧ log x ≤ L Y := by
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hx
  have h₁ : 0 < x := by omega
  have h₂ : 0 < (x:ℝ) := by exact_mod_cast h₁
  have h₃ : (Y:ℝ) ≤ 4 * x := by exact_mod_cast (show Y ≤ 4*x by omega)
  have h₄ := Real.log_le_log (by positivity) h₃
  rw [Real.log_mul (by norm_num) h₂.ne'] at h₄
  have h₅ : log 4 ≤ 3 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  exact ⟨h₁,by unfold L; linarith only [h₄,h₅],
    Real.log_le_log h₂ (Nat.cast_le.mpr (by omega))⟩

lemma amp_eq {Y x : ℕ} (b : ℝ) (hx : 0 < x) :
    amp Y b x = weighted (log x) (lo Y) (hi Y b) := by
  unfold amp weighted band lo hi
  rw [Icc_add_one_left_eq_Ioc]
  refine sum_congr rfl fun p hp => ?_
  have p0 : 0 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
  have x0 : 0 < (x:ℝ) := by exact_mod_cast hx
  unfold ratio c
  rw [Real.log_div x0.ne' p0.ne']

end FB11.ModelCalc

namespace FB11
open Filter
open scoped Classical
open ModelCalc

theorem amp_approx (b : ℝ) (hb : exponent b) :
    ∀ᶠ Y : ℕ in atTop, ∀ x ∈ box Y,
      |amp Y b x - (if b = 1/2 then Real.log 2 else Real.log (4/3))| ≤ 50 / L Y := by
  filter_upwards [eventually_ge_atTop 1,log_tend.eventually (eventually_ge_atTop 48),
    lo_tend.eventually FB.prime_harmonic] with Y hY hlY hH
  intro x hx
  obtain ⟨h₀,h₁,h₂⟩ := log_box hY hx
  obtain ⟨h₃,h₄⟩ := lo_log hY
  obtain ⟨h₅,h₆,h₇⟩ := hi_log hY hb
  rw [amp_eq b h₀]
  exact total_est hlY h₁ h₂ (Nat.succ_pos _) h₅ h₃ h₄ h₆ h₇ hb hH

theorem amp_bound (b : ℝ) (hb : exponent b) :
    ∀ᶠ Y : ℕ in atTop, ∀ x ∈ box Y, |amp Y b x| ≤ 2 := by
  filter_upwards [amp_approx b hb, log_tend.eventually (eventually_ge_atTop 50)]
    with Y hY hlY
  intro x hx
  have h₁ : 50 / L Y ≤ 1 := (div_le_one (by linarith only [hlY])).mpr hlY
  have h₂ : |if b = 1/2 then Real.log 2 else Real.log (4/3)| ≤ 1 := by
    split
    · rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]
      exact ltwo
    · rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]
      exact (Real.log_le_log (by norm_num) (by norm_num : (4:ℝ)/3 ≤ 2)).trans ltwo
  have h := abs_le.mp ((hY x hx).trans h₁)
  rw [abs_le] at h₂ ⊢
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2]

end FB11
end
