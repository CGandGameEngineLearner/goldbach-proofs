import Conjectures.Collatz.InverseSublinearBias.Shadow

noncomputable section
open Finset
namespace SubBias

/-- 将各类例外放入同一个有二阶矩的上界。 -/
def noise (r : ℕ) := smallToll r + rate r*6^6
def leakC (r : ℕ) := toll r + (3:ℝ)^r*noise r
def leak (p : ℝ) (r h : ℕ) :=
  leakC r*(dust p r h + p^6*prob p r h)*(tau p h)^2
def ledger (r : ℕ) := leakC r * ((price r + 1) * budget r)

variable {p c x D S : ℝ} {r B L q h t n m i N : ℕ}

lemma noise_nonneg (r : ℕ) : 0 ≤ noise r := by
  unfold noise
  have hs := smallToll_nonneg r
  have ht := rate_nonneg r
  positivity

lemma leakC_nonneg (r : ℕ) : 0 ≤ leakC r := by
  unfold leakC
  have ht := toll_nonneg r
  have hn := noise_nonneg r
  positivity

lemma ledger_nonneg (r : ℕ) : 0 ≤ ledger r :=
  mul_nonneg (leakC_nonneg _) (mul_nonneg (add_nonneg (price_nonneg _) zero_le_one)
    (budget_nonneg _))

lemma leak_sum (g : Regime p c r B L q) (n : ℕ) :
    ∑ h ∈ range (n+1), leak p r h ≤ ledger r*p^6 := by
  have hp := g.hp.le
  have hq := g.hq
  have v : (∑ h ∈ range (n+1), prob p r h*(tau p h)^2) ≤ budget r := by
    refine le_trans ?_ (prob_moment hp hq g.rpos n)
    apply sum_le_sum
    intro h _
    unfold tau
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (prob_nonneg hp hq ..)
  have u := dust_moment hp hq (by have := g.hr; omega : 7 ≤ r) n
  have ht := add_le_add u (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ p^6))
  refine le_trans ?_ (b:=leakC r * (price r*p^6*budget r + p^6*budget r)) ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (leakC_nonneg _))
    rw [mul_sum,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro h _
    unfold leak tau
    exact le_of_eq (by ring)
  · unfold ledger
    exact le_of_eq (by ring)

lemma pow_six (L : ℕ) : (L:ℝ)^6 ≤ 6^6*2^L := by
  have h : (L:ℝ) ≤ 6*(2:ℝ)^(L/6) := by
    have ht := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) (L/6)
    norm_num at ht
    linarith only [ht,show (L:ℝ) ≤ 6*(↑(L/6:ℕ)+1:ℝ) by exact_mod_cast (show L ≤ 6*(L/6+1) by omega)]
  refine (pow_le_pow_left₀ (by positivity) h 6).trans ?_
  rw [mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

lemma very_close (g : Regime p c r B L q) (ht : Tick (residual x) t) (hh : h+L ≤ t) :
    (2:ℝ)^h * |residual x| ≤ 6^6*p^6 := by
  have hp := g.hp
  have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) g.start 6
  rw [one_pow,mul_pow] at h1
  have h2 : 1 ≤ (2:ℝ)^L*(6^6*p^6) := by
    rw [← mul_assoc,mul_comm ((2:ℝ)^L)]
    exact h1.trans (mul_le_mul_of_nonneg_right (pow_six _) (by positivity))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^L)
  rw [← mul_assoc,← pow_add,add_comm L h]
  have v := ht.mono hh
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(h+L))] at v
  linarith

lemma off_loss (g : Regime p c r B L q) (ht : Tick (residual x) t)
    (hh : h+L ≤ t) (hi : ¬Primary r (round (2*x)) i) :
    wt p r h * cap r h (root r x i) ≤ noise r * (dust p r h + p^6*prob p r h) := by
  have hp := g.hp
  have hu := g.hq
  have a := dust_nonneg hp.le hu r h
  have b := prob_nonneg hp.le hu r h
  have u := (off_near (by have := g.hr; omega : 14 ≤ r) hi h).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (very_close g ht hh) (rate_nonneg _)) (ways_nonneg ..)))
  refine (mul_le_mul_of_nonneg_left u (wt_nonneg hp.le hu ..)).trans ?_
  unfold noise
  have h1 := mul_nonneg (smallToll_nonneg r) (mul_nonneg (by positivity : 0 ≤ p^6) b)
  have h2 := mul_nonneg (mul_nonneg (rate_nonneg r) (by positivity : (0:ℝ) ≤ 6^6)) a
  unfold prob at h1
  unfold dust at h2
  unfold dust prob
  linarith only [h1,h2]

lemma shade_large (g : Regime p c r B L q) (hD : (r:ℝ) ≤ D) (hS : 0 < S)
    (hv : t ≤ 2*h ∨ t ≤ 2*B) :
    1 ≤ (tau p h)^2 * shade p r D S t := by
  have hp := g.hp
  have hr : (1:ℝ) ≤ r := by exact_mod_cast g.rpos
  have hd := hr.trans hD
  have ht := tau_ge hp.le h
  have hu : tau p t ≤ 3*D*tau p h := by
    have hv' := mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 3*D)
    unfold tau at *
    rcases hv with hv|hv
    · nlinarith [show (t:ℝ) ≤ 2*h by exact_mod_cast hv]
    · nlinarith [show (t:ℝ) ≤ 2*B by exact_mod_cast hv,g.hb]
  have te := tau_pos hp.le t
  have he := pow_le_pow_left₀ te.le hu 2
  rw [shade,mul_add]
  refine le_add_of_nonneg_of_le (by have h0 := zero_le_one.trans hd; positivity) ?_
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  linarith only [he,mul_nonneg (sub_nonneg.mpr (shadeC_ge r)) (sq_nonneg (D*tau p h))]

def scaled (p : ℝ) (r n N : ℕ) (S x : ℝ) := V p r n N S x / S^2

lemma scaled_nonneg (hp : 0 ≤ p) (hq : p ≤ 1) (hS : 0 ≤ S) (r n N : ℕ) (x : ℝ) :
    0 ≤ scaled p r n N S x :=
  div_nonneg (V_nonneg hp hq hS ..) (sq_nonneg _)

lemma Safe.scaled_le (hs : Safe p D r n N) (hd : 0 < D) (hx : Level m x) :
    scaled p r n N (m+D) x ≤ 1 := (div_le_one (by positivity)).mpr (hs m x hx)

lemma off_shadow (g : Regime p c r B L q) (hD : (r:ℝ) ≤ D) (hs : Safe p D r n N)
    (hx : Level m x) (ht : Tick (residual x) t) (hi : ¬Primary r (round (2*x)) i) (h : ℕ) :
    scaled p r n N (↑(m+r:ℕ)+D) (branch r h x i) ≤
      (tau p h)^2 * shade p r D (↑(m+r:ℕ)+D) t := by
  have hd : 0 < D := lt_of_lt_of_le (by exact_mod_cast g.rpos : (0:ℝ)<r) hD
  by_cases he : t ≤ 2*h
  · exact (hs.scaled_le hd (hx.branch ..)).trans (shade_large g hD (by positivity) (.inl he))
  obtain ⟨y,hy,hc⟩ := off_point ht hi (by omega : h ≤ t)
  have hf := ht.time_bound hx
  have u := comparison g.hp g.lt g.rpos hD hs (hx.branch r h i) hy hc (by omega)
    (by omega : t ≤ 2*(t-h)) (by omega)
  refine le_trans ?_ (le_mul_of_one_le_left (shade_nonneg hd.le (by positivity) ..)
    (one_le_pow₀ (tau_ge g.hp.le h)))
  rw [scaled,div_le_iff₀ (by positivity),mul_comm]
  exact u

lemma charge_main {C : ℝ} (g : Regime p c r B L q) (hD : (r:ℝ) ≤ D)
    (hs : Safe p D r n N) (hx : Level m x) (ht : Tick (residual x) t)
    (hh : h+L ≤ t) (hc : 0 ≤ C)
    (hm : ∀ i, Primary r (round (2*x)) i →
      scaled p r n N (↑(m+r:ℕ)+D) (branch r h x i) ≤ C) :
    wt p r h * row r h (scaled p r n N (↑(m+r:ℕ)+D)) x ≤
      prob p r h*C + leak p r h * shade p r D (↑(m+r:ℕ)+D) t := by
  classical
  let S := (↑(m+r:ℕ):ℝ)+D
  let z := round (2*x)
  let R := dust p r h + p^6 * prob p r h
  let E := (tau p h)^2 * shade p r D S t
  let F := fun i => if Primary r z i then prob p r h*C else 0
  have h0 := g.hp.le
  have h1 := g.hq
  have hd : 0 < D := lt_of_lt_of_le (by exact_mod_cast g.rpos : (0:ℝ)<r) hD
  have hS : 0 ≤ S := by unfold S; positivity
  have hr := prob_nonneg h0 h1 r h
  have hR : 0 ≤ R := add_nonneg (dust_nonneg h0 h1 ..) (mul_nonneg (by positivity) hr)
  have hE : 0 ≤ E := mul_nonneg (sq_nonneg _) (shade_nonneg hd.le hS ..)
  have hF : ∑ i ∈ range (3^r), F i ≤ prob p r h*C := by
    by_cases he : ∃ i ∈ range (3^r), Primary r z i
    · obtain ⟨i,hi,he⟩ := he
      rw [sum_eq_single_of_mem i hi]
      · simp [F,he]
      · intro j hj hji
        exact ite_eq_right (fun e => hji (Primary.unique hj hi e he))
    · rw [sum_eq_zero (fun i hi => ite_eq_right (fun e => he ⟨i,hi,e⟩))]
      exact mul_nonneg hr hc
  rw [row,mul_sum]
  calc
    _ ≤ ∑ i ∈ range (3^r), (F i + noise r * R * E) := by
      apply sum_le_sum
      intro i _
      rw [← mul_assoc]
      by_cases he : Primary r z i
      · unfold F
        rw [ite_eq_left he]
        refine le_add_of_le_of_nonneg ?_ (mul_nonneg (mul_nonneg (noise_nonneg _) hR) hE)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (cap_le ..) (wt_nonneg h0 h1 ..))
          (hm _ he) (scaled_nonneg h0 h1 hS ..) hr
      · unfold F
        rw [ite_eq_right he,zero_add]
        exact mul_le_mul (off_loss g ht hh he) (off_shadow g hD hs hx ht he h)
          (scaled_nonneg h0 h1 hS ..) (mul_nonneg (noise_nonneg _) hR)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,Nat.cast_pow,Nat.cast_ofNat]
      refine add_le_add hF ?_
      change (3:ℝ)^r * (noise r*R*E) ≤ leakC r*R*(tau p h)^2*shade p r D S t
      rw [← mul_assoc ((3:ℝ)^r) _ E,← mul_assoc ((3:ℝ)^r) (noise r),mul_assoc (leakC r * R)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (toll_nonneg _)) hR) hE

lemma charge_all (g : Regime p c r B L q) (hD : (r:ℝ) ≤ D) (hs : Safe p D r n N)
    (hx : Level m x) (hv : t ≤ 2*h ∨ t ≤ 2*B) :
    wt p r h * row r h (scaled p r n N (↑(m+r:ℕ)+D)) x ≤
      prob p r h + leak p r h * shade p r D (↑(m+r:ℕ)+D) t := by
  have hd : 0 < D := lt_of_lt_of_le (by exact_mod_cast g.rpos : (0:ℝ)<r) hD
  have hp := g.hp.le
  have hq := g.hq
  have hh : row r h (scaled p r n N (↑(m+r:ℕ)+D)) x ≤ ways r h + toll r * minor r h := by
    refine le_trans ?_ (cap_sum (by have := g.hr; omega : 14 ≤ r) h x)
    apply sum_le_sum
    intro a _
    exact mul_le_of_le_one_right (cap_nonneg ..) (hs.scaled_le hd (hx.branch ..))
  refine (mul_le_mul_of_nonneg_left hh (wt_nonneg hp hq ..)).trans ?_
  rw [mul_add,mul_left_comm (wt p r h) (toll r)]
  apply add_le_add le_rfl
  rw [leak,mul_assoc (leakC r * _)]
  refine le_trans ?_ (le_mul_of_one_le_right
    (mul_nonneg (leakC_nonneg _) (add_nonneg (dust_nonneg hp hq ..)
      (mul_nonneg (by positivity) (prob_nonneg hp hq ..)))) (shade_large g hD (by positivity) hv))
  exact mul_le_mul (le_add_of_nonneg_right (mul_nonneg (by positivity) (noise_nonneg r)))
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (prob_nonneg hp hq ..)))
    (dust_nonneg hp hq ..) (leakC_nonneg _)

end SubBias
