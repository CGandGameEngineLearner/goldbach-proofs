import Conjectures.TriangleLogSaving.Dc07.Defs

open Finset Real
open scoped Classical
namespace Lanes
open Wdg
variable {K Z N D : ℕ} {X V d δ : ℝ}

private theorem ceilWeight (g : Site K Z N D X V d δ) {a b u v : ℝ}
    (ha : V/2 ≤ a) (hb : V/2 ≤ b) (hu : 0 < u)
    (hp : u*v ≤ 2*(Z:ℝ)/3) :
    ((pair Z N a b u v).card:ℝ)*(log Z)^3 ≤ 64 * wt N (pair Z N a b u v) := by
  have hz : (0:ℝ) < Z := by linarith [(cap g.toGeo).1,g.wide]
  have hl : 0 ≤ log Z := by linarith [g.large]
  have cmp {y : ℝ} (hy : V/2 ≤ y) : log Z ≤ 4*log y := by
    have h := log_le_log hz (g.big.trans (pow_le_pow_left₀ (by linarith [g.wide]) hy 4))
    rw [log_pow] at h
    norm_num at h
    exact h
  rw [wt,mul_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  rintro ⟨p,q⟩ h
  obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp h).1
  obtain ⟨-,pl,pu⟩ := (mem_filter.mp h1).2
  obtain ⟨-,ql,qu⟩ := (mem_filter.mp h2).2
  have hi := (mul_le_mul pu.le qu.le (by positivity) hu.le).trans hp
  have hn : (Z:ℝ) ≤ N := by exact_mod_cast g.nz
  have le : p*q ≤ N := by exact_mod_cast (show (p:ℝ)*q ≤ N by linarith)
  have hr : V/2 ≤ ((N-p*q : ℕ):ℝ) := by
    rw [Nat.cast_sub le,Nat.cast_mul]
    linarith [(cap g.toGeo).2.1,g.gap,g.wide]
  have l1 := cmp (ha.trans pl)
  have l2 := cmp (hb.trans ql)
  have l3 := cmp hr
  change (log Z)^3 ≤ 64 * (log p * (log q * log (N-p*q : ℕ)))
  linarith only [mul_le_mul l1 (mul_le_mul l2 l3 hl (hl.trans l2))
    (mul_nonneg hl hl) (hl.trans l1)]

private theorem ceilRatio (hk : 1000000 ≤ K) :
    ∃ r : ℝ, 2*(1-2/(K:ℝ)) ≤ r ∧ r ≤ 2 ∧ r^K = 2^(K-1) := by
  have hk' : (1000000:ℝ) ≤ K := by exact_mod_cast hk
  have kp : (0:ℝ) < K := by linarith
  have h : log 2 / (K:ℝ) ≤ 2 / K := by
    exact div_le_div_of_nonneg_right (by linarith [log_two_lt_d9]) kp.le
  refine ⟨2*exp (-(log 2 / K)), ?_, ?_, ?_⟩
  · linarith [Real.add_one_le_exp (-(log 2 / K))]
  · have h0 : 0 ≤ log 2 / (K:ℝ) := div_nonneg (log_nonneg (by norm_num)) kp.le
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr h0)]
  · rw [mul_pow,← Real.exp_nat_mul,mul_neg,mul_div_cancel₀ _ kp.ne',exp_neg,
        exp_log (by norm_num : (0:ℝ) < 2)]
    have hpow : (2:ℝ)^K = 2^(K-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    linarith

private theorem ceilNum {A B t s L w c P : ℝ}
    (hs : 1 ≤ s) (hK : (1000000:ℝ) ≤ K) (hl : (K:ℝ) ≤ L)
    (ht : t*(K:ℝ) = 2) (hc : c ≤ 64*w)
    (hp : 0 ≤ P) (h0 : A*B ≤ P) (h1 : ((1-t)*A)*((1-t)*B) ≤ P)
    (hw : |w - s * (((1+t)*A-(1-t)*A)*((1+t)*B-(1-t)*B))| * L^11 ≤
      2*s*(((1-t)*A)*((1-t)*B))) :
    c*(K:ℝ)^2 ≤ 10000*s*P := by
  have he : (K:ℝ)^2 ≤ L^11 :=
    (pow_le_pow_left₀ (by linarith) hl 2).trans
      (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 11))
  have hx := (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
    (hw.trans (mul_le_mul_of_nonneg_left h1 (by linarith)))
  have hy := (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg (K:ℝ))).trans hx
  have eq : s * (((1+t)*A-(1-t)*A)*((1+t)*B-(1-t)*B)) * (K:ℝ)^2 =
      16*s*(A*B) := by
    calc
      _ = 4*(t*(K:ℝ))^2*s*(A*B) := by ring
      _ = _ := by rw [ht]; ring
  rw [sub_mul,eq] at hy
  linarith only [hy,mul_le_mul_of_nonneg_right hc (sq_nonneg (K:ℝ)),
    mul_le_mul_of_nonneg_left h0 (show 0 ≤ s by linarith),
    mul_nonneg (show 0 ≤ s by linarith) hp]

private theorem ceilBox (g : Site K Z N D X V d δ) {A B r : ℝ}
    (ha : V ≤ A) (hb : V ≤ B) (had : A ≤ d) (hbd : B ≤ d)
    (hr : 2*(1-2/(K:ℝ)) ≤ r) (hr' : r ≤ 2) (hp : A*B*r = X) :
    ((tiles N A B).card:ℝ)*(K:ℝ)^2*(log Z)^3 ≤ 10000*sg N*X := by
  let t := 2/(K:ℝ)
  have hk : (1000000:ℝ) ≤ K := by exact_mod_cast g.k
  have kp : (0:ℝ) < K := by linarith
  have ht : t*(K:ℝ) = 2 := div_mul_cancel₀ _ kp.ne'
  have small : t ≤ 1/100 := (div_le_iff₀ kp).mpr (by linarith)
  have pt : 0 < t := by unfold t; positivity
  have hn : (Z:ℝ) ≤ N := by exact_mod_cast g.nz
  have hz : 8*(N:ℝ) ≤ 9*Z := by exact_mod_cast g.zn
  have hx := g.half
  have hV : 200 ≤ V := by
    have h0 : (100:ℝ)^8 ≤ (log Z)^8 := pow_le_pow_left₀ (by norm_num) g.large _
    linarith [g.room]
  have ap : 0 < A := by linarith
  have bp : 0 < B := by linarith
  have pp := mul_pos ap bp
  change 2*(1-t) ≤ r at hr
  have hlow := (mul_le_mul_of_nonneg_left hr pp.le).trans_eq hp
  have hhi := mul_le_mul_of_nonneg_left hr' pp.le
  have mid : A*B ≤ X := by linarith [mul_le_mul_of_nonneg_left small pp.le]
  have htop : ((1+t)*A)*((1+t)*B) ≤ 2*(Z:ℝ)/3 := by
    have e : (1+t)^2 ≤ 103/100 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right e pp.le, mul_le_mul_of_nonneg_left small pp.le]
  have hbot : (Z:ℝ)/8 ≤ ((1-t)*A)*((1-t)*B) := by
    have e : 1/2 ≤ (1-t)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right e pp.le]
  have side {a : ℝ} (h : V ≤ a) (hd : a ≤ d) :
      V/2 ≤ (1-t)*a ∧ a < (1+t)*a ∧ (1-t)*a ≤ (1+t)*a ∧
      (1+t)*a ≤ 2*((1-t)*a) ∧ (1+t)*a ≤ Z := by
    have h0 : 0 < a := by linarith
    have h1 := mul_pos pt h0
    have h2 := mul_le_mul_of_nonneg_right small h0.le
    obtain ⟨-,hd',-⟩ := cap g.toGeo
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  obtain ⟨la,ua,da,ea,za⟩ := side ha had
  obtain ⟨lb,ub,db,eb,zb⟩ := side hb hbd
  have sub : tiles N A B ⊆ pair Z N ((1-t)*A) ((1-t)*B) ((1+t)*A) ((1+t)*B) := by
    rintro ⟨p,q⟩ e
    obtain ⟨-,hp',hq',hn',hpr,hpA,hqB⟩ := mem_filter.mp e
    change (p:ℝ) ≤ A at hpA
    change (q:ℝ) ≤ B at hqB
    change N ≤ 4*(p*q) at hn'
    have h4 : (N:ℝ) ≤ 4*((p:ℝ)*q) := by exact_mod_cast hn'
    have hpz : p ≤ Z := by exact_mod_cast hpA.trans (ua.le.trans za)
    have hqz : q ≤ Z := by exact_mod_cast hqB.trans (ub.le.trans zb)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hp'.two_le,hpz⟩,hp',?_,hpA.trans_lt ua⟩,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hq'.two_le,hqz⟩,hq',?_,hqB.trans_lt ub⟩⟩,hpr⟩
    · apply le_of_mul_le_mul_right _ bp
      linarith only [h4,hx,hlow,mul_le_mul_of_nonneg_left hqB (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
    · apply le_of_mul_le_mul_left _ ap
      linarith only [h4,hx,hlow,mul_le_mul_of_nonneg_right hpA (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  have wm := mass g.good g.freq g.one g.large _ _ _ _ (by linarith : 100 ≤ (1-t)*A)
    (by linarith : 0 < (1-t)*B)
    (g.big.trans (pow_le_pow_left₀ (by linarith) la 4))
    (g.big.trans (pow_le_pow_left₀ (by linarith) lb 4)) da ea db eb hbot htop za
  have cw := ceilWeight g la lb (ap.trans ua) htop
  have hc := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub))
    (pow_nonneg (show 0 ≤ log Z by linarith [g.large]) 3)
  rw [mul_right_comm]
  apply ceilNum g.one hk g.l ht (hc.trans cw) (cap g.toGeo).2.2.le mid _ wm
  exact le_trans (mul_le_mul (by nlinarith : (1-t)*A ≤ A)
    (by nlinarith : (1-t)*B ≤ B) (by linarith) ap.le) mid

theorem ceiling (g : Site K Z N D X V d δ) :
    ∃ U : ℕ → ℝ, (∀ i ≤ K, 0 < U i ∧ U i ≤ D ∧ X ≤ U i * U (K-i)) ∧
      (∀ i < K, ((tiles N (U i) (U (K-1-i))).card:ℝ)*(K:ℝ)^2*(log Z)^3 ≤ 10000*sg N*X) := by
  obtain ⟨r,hr,hr',he⟩ := ceilRatio g.k
  have hk : (1000000:ℝ) ≤ K := by exact_mod_cast g.k
  have hs : 2/(K:ℝ) ≤ 1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h1 : 1 ≤ r := by linarith
  let U (i : ℕ) := V*r^i
  have hV := g.vp
  have hd : V*r^K = d := by rw [he,mul_comm,g.dy]
  have lo (i : ℕ) : V ≤ U i := le_mul_of_one_le_right hV.le (one_le_pow₀ h1)
  have hi (i : ℕ) (h : i ≤ K) : U i ≤ d :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 h) hV.le).trans_eq hd
  have eq (i j : ℕ) (h : i+j = K) : U i * U j = X := by
    unfold U
    rw [mul_mul_mul_comm,← pow_add,h,mul_assoc,hd,g.prod]
  refine ⟨U,fun i h => ⟨hV.trans_le (lo i),(hi i h).trans g.low,
    (eq i (K-i) (by omega)).ge⟩,fun i h => ?_⟩
  apply ceilBox g (lo i) (lo (K-1-i)) (hi i h.le) (hi _ (by omega)) hr hr'
  rw [mul_assoc,show U (K-1-i)*r = U (K-1-i+1) by unfold U; rw [pow_succ,mul_assoc]]
  exact eq _ _ (by omega)

end Lanes
