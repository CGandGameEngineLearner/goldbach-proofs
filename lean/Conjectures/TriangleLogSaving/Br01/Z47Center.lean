import Conjectures.TriangleLogSaving.Br01.Z46Rehold

section PartCenter
noncomputable section
namespace Osc
open Complex Finset
variable {K : ℕ} {t E L c : ℝ} {j : ℕ} {z : ℂ}
namespace Pane

lemma peak_inside (p : Pane K t E L) (hj : j < K) :
    peak t (E/K) j ∈ Set.Icc t (t+E) := by
  have hj' : (j:ℝ)+1 ≤ K := by exact_mod_cast hj
  have hh : (0:ℝ) ≤ j := by positivity
  unfold peak
  refine ⟨le_add_of_nonneg_right (mul_nonneg (by linarith) p.dxp.le),add_le_add_right ?_ _⟩
  exact (mul_le_mul_of_nonneg_right (by linarith : (j:ℝ)+1/2 ≤ K) p.dxp.le).trans_eq p.span_eq

lemma clear (p : Pane K t E L) (hj : 1 ≤ j) (hk : j+2 ≤ K) :
    Clear (E/K*Real.log K) (L/Real.log K) (slopeAt (Real.log K) E)
      (shiftAt t E (peak t (E/K) j)) := by
  intro z hz
  rw [p.view.open_iff,chart_re,peak]
  have hx := ((slab_mem p.view.large p.view.freq).mp hz).1
  have hy : |z.re/Real.log K| ≤ E/K := by
    rw [abs_div,abs_of_pos p.hp,div_le_iff₀ p.hp];exact hx
  obtain ⟨ha,hb⟩ := abs_le.mp hy
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hk' : (j:ℝ)+2 ≤ K := by exact_mod_cast hk
  have hp := p.dxp
  have hm := mul_le_mul_of_nonneg_right hj' hp.le
  have hn := mul_le_mul_of_nonneg_right hk' hp.le
  constructor <;> linarith [p.span_eq]

lemma mid (p : Pane K t E L) (hc : c ∈ Set.Icc t (t+E)) : Zone K (c:ℂ) := by
  exact ⟨p.large,by rw [ofReal_re];linarith [hc.1,p.lo],
    by rw [ofReal_re];linarith [hc.2,p.hi],by norm_num⟩

lemma site (p : Pane K t E L) (hc : c ∈ Set.Icc t (t+E))
    (hr : |z.re| ≤ 20*Real.log K) (hi : |z.im| ≤ 4) : Site K c z := by
  have hy : |z.re/Real.log K| ≤ 20 := by
    rw [abs_div,abs_of_pos p.hp,div_le_iff₀ p.hp];exact hr
  obtain ⟨ha,hb⟩ := abs_le.mp hy
  refine ⟨p.mid hc,⟨p.large,p.log,?_,?_,?_⟩,
    (norm_le_abs_re_add_abs_im z).trans (by linarith [p.log]),hi⟩
  · rw [chart_re];linarith [hc.1,p.lo]
  · rw [chart_re];linarith [hc.2,p.hi]
  rw [chart_im,abs_div,abs_of_pos p.hp,div_mul_cancel₀ _ p.hp.ne'];linarith
end Pane
end Osc
end
end PartCenter

section PartChamber
noncomputable section
namespace Osc
open Complex Finset
variable {K : ℕ} {t E L : ℝ} {S : Spec K} {b : Base} {j : ℕ} {z : ℂ}

structure Chamber (g : Grid K) (b : Base) : Prop extends Ready g b where
  fund : Fund b
  rem : ∀ z, Close K z → ∀ k, ‖small K (Real.log K) z k‖ ≤ b.w (-5000000000000)
  vast : b.w 1000000000000000 ≤ K

lemma Pane.hall (p : Pane K t E L) (ha : Chamber S.g b) (hc : S.c ∈ Set.Icc t (t+E))
    (hf : L/Real.log K ≤ b.w 3000000) :
    Hall S b (E/K*Real.log K) (L/Real.log K) := by
  have hr : Armed S b := ⟨ha.toReady,ha.rem⟩
  have ht := mul_le_mul_of_nonneg_right p.dy p.hp.le
  have hl : b.w 2300000 ≤ E/K*Real.log K :=
    (b.le (show 2300000 ≤ 2400000 by decide)).trans
      (ha.log.ge.trans (le_mul_of_one_le_left p.hp.le (by linarith [p.dx])))
  refine ⟨hr,ha.fund,hl,ht,p.view.freq,hf,?_⟩
  intro i hi u hu
  have hs (w : ℂ) (hw : w ∈ tile (i+u) 4) : Site K S.c w := by
    refine p.site hc ?_ hw.2
    have hw' := hw.1
    have hx : |w.re| ≤ |w.re-(i+u)|+|(i:ℝ)+u| := by
      simpa only [sub_add_cancel] using abs_add_le (w.re-(i+u)) (i+u)
    linarith [indices_bound hi,abs_add_le (i:ℝ) u,p.log]
  exact ⟨⟨p.large,p.log,fun w hw => (hs w hw).touch⟩,hs,hr,ha.fund⟩

def setup (g : Grid K) {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G) (t E u : ℝ) (j : ℕ) : Spec K :=
  ⟨g,G,hg,peak t (E/K) j,0,u⟩

lemma Pane.setup {g : Grid K} {G : ℂ → ℂ} (p : Pane K t E L) (ha : Chamber g b)
    (hg : Rsv.IsLogGamma G) (hf : L/Real.log K ≤ b.w 3000000) (hj : j < K) (u : ℝ) :
    Hall (Osc.setup g hg t E u j) b (E/K*Real.log K) (L/Real.log K) :=
  p.hall ha (p.peak_inside hj) hf
end Osc
end
end PartChamber

section PartWindowLaw
noncomputable section
namespace Osc
open MeasureTheory Finset
open PrimeRows (X)
variable {G : ℂ → ℂ} {K : ℕ} {t E L : ℝ} {b : Base} {g : Grid K} {j : ℕ}

def windowAt (G : ℂ → ℂ) (K : ℕ) (t E L u : ℝ) (j : ℕ) (x : X K) :=
  oneWindow t E (E/K) L (peak t (E/K) j) (rnd G K (tune u) x)

def obsAt (G : ℂ → ℂ) (K : ℕ) (t E L u : ℝ) (x : X K) :=
  ∑ j ∈ range K, windowAt G K t E L u j x

def deltaAt (G : ℂ → ℂ) (K : ℕ) (t E L u v : ℝ) (j : ℕ) :=
  (∫ x, windowAt G K t E L u j x ∂law K) - ∫ x, windowAt G K t E L v j x ∂law K

structure WindowLaw (G : ℂ → ℂ) (K : ℕ) (t E L : ℝ) (b : Base) : Prop where
  integ : ∀ j < K, ∀ u, Integrable (windowAt G K t E L u j) (law K)
  crude : ∀ j < K, ∀ u v, |deltaAt G K t E L u v j| ≤ b.w 4800021
  good : ∀ j, 1 ≤ j → j+2 ≤ K → ∀ u v, |deltaAt G K t E L u v j| ≤ b.w 2399600

lemma Pane.window_eq (p : Pane K t E L) (ha : Chamber g b)
    (hg : Rsv.IsLogGamma G) (hf : L/Real.log K ≤ b.w 3000000) (hj : j < K) (u : ℝ) :
    windowAt G K t E L u j = chargeAt (Osc.setup g hg t E u j).unheld
      (E/K*Real.log K) (L/Real.log K) (slopeAt (Real.log K) E)
      (shiftAt t E (peak t (E/K) j)) := by
  funext x
  have hw := (p.setup ha hg hf hj u).plain_venue.choose_spec
  exact p.view.one_charge (p.finite hg _) x rfl (hw.finite x)

lemma Pane.law (p : Pane K t E L) (ha : Chamber g b)
    (hg : Rsv.IsLogGamma G) (hf : L/Real.log K ≤ b.w 3000000) :
    WindowLaw G K t E L b := by
  constructor
  · intro j hj u
    rw [p.window_eq ha hg hf hj]
    exact (p.setup ha hg hf hj u).raw_int _ _
  · intro j hj u v
    rw [deltaAt,p.window_eq ha hg hf hj,p.window_eq ha hg hf hj]
    exact (p.setup ha hg hf hj u).raw_crude (p.setup ha hg hf hj v) _ _
  intro j hj hk u v
  have hj' : j < K := by omega
  rw [deltaAt,p.window_eq ha hg hf hj',p.window_eq ha hg hf hj']
  exact (p.setup ha hg hf hj' u).raw_diff (p.setup ha hg hf hj' v) (p.clear hj hk)
end Osc
end
end PartWindowLaw

section PartWhole
noncomputable section
namespace Osc
open MeasureTheory Finset
variable {G : ℂ → ℂ} {K : ℕ} {t E L : ℝ} {b : Base} {g : Grid K}

namespace WindowLaw
lemma obs_int (hw : WindowLaw G K t E L b) (u : ℝ) :
    Integrable (obsAt G K t E L u) (law K) :=
  integrable_finsetSum _ fun j hj => hw.integ j (mem_range.mp hj) u

lemma obs_avg (hw : WindowLaw G K t E L b) (u : ℝ) :
    (∫ x, obsAt G K t E L u x ∂law K) =
      ∑ j ∈ range K, ∫ x, windowAt G K t E L u j x ∂law K :=
  integral_finsetSum _ fun j hj => hw.integ j (mem_range.mp hj) u

lemma obs_diff (hw : WindowLaw G K t E L b) (hk : 1 ≤ K) (u v : ℝ) :
    |(∫ x, obsAt G K t E L u x ∂law K) - ∫ x, obsAt G K t E L v x ∂law K| ≤
      K*b.w 2399600 + b.w 4800022 := by
  let s : Finset ℕ := {0,K-1}
  have hs : s ⊆ range K := by
    intro i hi
    simp only [s,mem_insert,mem_singleton] at hi
    rw [mem_range];omega
  have hc : (s.card:ℝ) ≤ b.w 1 := by
    apply le_trans _ b.w2
    exact_mod_cast (show s.card ≤ 2 from card_le_two)
  rw [hw.obs_avg,hw.obs_avg,← sum_sub_distrib]
  change |∑ j ∈ range K, deltaAt G K t E L u v j| ≤ _
  rw [← sum_sdiff hs,← Real.norm_eq_abs]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le ..).trans
    apply (sum_le_card_nsmul _ _ (b.w 2399600) ?_).trans
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        ((card_le_card sdiff_subset).trans_eq (card_range K))) (b.nn _)
    intro j hj
    simp only [mem_sdiff,mem_range,s,mem_insert,mem_singleton] at hj
    rw [Real.norm_eq_abs]
    exact hw.good j (by omega) (by omega) u v
  exact b.sum_norm hc (j := 4800021)
    (fun j hj => (Real.norm_eq_abs _).trans_le (hw.crude j (mem_range.mp (hs hj)) u v)) le_rfl

lemma total (hw : WindowLaw G K t E L b) (ha : Chamber g b) (u v : ℝ) :
    |(∫ x, obsAt G K t E L u x ∂law K) - ∫ x, obsAt G K t E L v x ∂law K| ≤
      K*b.w 2399601 := by
  have hk : 1 ≤ (K:ℝ) := (b.ge (by decide)).trans ha.vast
  have hs : b.w 4800022 ≤ K*b.w 2399600 :=
    (b.le (by decide)).trans (ha.vast.trans
      (le_mul_of_one_le_right (by positivity) (b.ge (by decide))))
  apply (hw.obs_diff (by exact_mod_cast hk) u v).trans
  apply le_trans (add_le_add le_rfl hs)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (b.add le_rfl le_rfl) (by positivity)
end WindowLaw
end Osc
end
end PartWhole

section PartNormalize
noncomputable section
namespace Osc
open MeasureTheory
variable {G : ℂ → ℂ} {K : ℕ} {t E L h ε : ℝ} {b : Base} {g : Grid K}

lemma Pane.norm_low (p : Pane K t E L) (hh : Real.log K ≤ h) :
    K*Real.log K ≤ E*h/Real.pi := by
  rw [le_div_iff₀ Real.pi_pos,mul_right_comm]
  have ha : (K:ℝ)*Real.pi ≤ E := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right Real.pi_lt_four.le p.kp.le).trans p.len
  exact mul_le_mul ha hh p.hp.le p.ep.le

lemma Chamber.eps (ha : Chamber g b) (he : 0 < ε) (hc : ε⁻¹ ≤ b.w 1) :
    b.w 2399601 ≤ ε * Real.log K := by
  rw [ha.log,← div_le_iff₀' he,div_eq_inv_mul]
  exact b.mul_le hc le_rfl (b.nn _) (by decide)

lemma Pane.bound (p : Pane K t E L) (ha : Chamber g b) (hg : Rsv.IsLogGamma G)
    (hf : L/Real.log K ≤ b.w 3000000) (hh : Real.log K ≤ h)
    (he : 0 < ε) (hc : ε⁻¹ ≤ b.w 1) (u v : ℝ) :
    |(∫ x, obsAt G K t E L u x ∂Osc.law K) - ∫ x, obsAt G K t E L v x ∂Osc.law K| ≤
      ε * (E*h/Real.pi) := by
  apply ((p.law ha hg hf).total ha u v).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (p.norm_low hh) he.le)
  rw [mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (ha.eps he hc) p.kp.le
end Osc
end
end PartNormalize

section PartFreqCap
noncomputable section
namespace Osc

def allowed (h L : ℝ) :=
  ∀ m : ℕ, 2 ≤ m → L - 2*h ∉ Set.Icc
    (2*((m:ℝ)-1)*h - 2*(m:ℝ)*Real.log 16)
    (2*((m:ℝ)-1)*h + (m:ℝ)/2)

variable {h L y : ℝ} {b : Base}

lemma freq_lo (hu : Real.log (2*Real.pi) - 3/10 ≤ L-2*h) : 2*h ≤ L := by
  have hh := Real.log_le_log zero_lt_two (show 2 ≤ 2*Real.pi by linarith [Real.pi_gt_three])
  linarith [log2_lo]

lemma freq_hi (hh : 100 ≤ h) (hu : allowed h L) : L ≤ 100*h^2 := by
  by_contra! he
  have hp : 0 < 2*h := by linarith
  let m := ⌊L/(2*h)⌋₊
  have hk : 50*h ≤ L/(2*h) := (le_div_iff₀ hp).mpr (by linarith)
  have hm : 50*h < (m:ℝ)+1 := hk.trans_lt (Nat.lt_floor_add_one _)
  have hm' : 2 ≤ m := by exact_mod_cast (show (2:ℝ) ≤ m by linarith)
  have hl : (m:ℝ)*(2*h) ≤ L := (le_div_iff₀ hp).mp
    (Nat.floor_le (by linarith : 0 ≤ L/(2*h)))
  have hr : L < ((m:ℝ)+1)*(2*h) := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have h₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16))
  exact hu m hm' ⟨by linarith,by linarith⟩

lemma freq_cap (hr : Rich b) (hy : y = b.w 2400000)
    (hh : 100 ≤ y) (hl : y ≤ h) (hh' : h ≤ y+1) (hu : allowed h L) :
    L/y ≤ b.w 3000000 := by
  have hp : 0 < y := by linarith
  have he := pow_le_pow_left₀ (by linarith : 0 ≤ h) (by linarith : h ≤ 2*y) 2
  have ht : L ≤ 400*y*y := by linarith [freq_hi (hh.trans hl) hu]
  rw [div_le_iff₀ hp]
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
  exact b.mul_le (hr.num (by norm_num)) hy.le hp.le (by decide)
end Osc
end
end PartFreqCap

section PartSpanTime
noncomputable section
namespace Osc

def logAt (t : ℝ) := Real.log (t/(2*Real.pi))/2
structure SpanTime (K : ℕ) (t : ℝ) : Prop where
  large : 1000 ≤ K
  log : 100 ≤ Real.log K
  low : 2*Real.pi*K^2 ≤ t
  high : t+2*Real.sqrt t < 2*Real.pi*((K:ℝ)+1)^2

variable {K : ℕ} {t L : ℝ}
namespace SpanTime

lemma k (s : SpanTime K t) : (1000:ℝ) ≤ K := by exact_mod_cast s.large
lemma pos (s : SpanTime K t) : (0:ℝ) < K := by linarith [s.k]
lemma tp (s : SpanTime K t) : 0 < t := by
  have := s.pos
  exact lt_of_lt_of_le (by positivity) s.low

lemma th (s : SpanTime K t) : t/(2*Real.pi) ≤ (2*K:ℝ)^2 := by
  have hk := pow_le_pow_left₀ (by positivity : 0 ≤ (K:ℝ)+1) (by linarith [s.k] : (K:ℝ)+1 ≤ 2*K) 2
  rw [div_le_iff₀ (by positivity : 0 < 2*Real.pi),mul_comm]
  exact (le_trans (le_add_of_nonneg_right (by positivity)) s.high.le).trans
    (mul_le_mul_of_nonneg_left hk (by positivity))

lemma log_range (s : SpanTime K t) :
    Real.log K ≤ logAt t ∧ logAt t ≤ Real.log K + 1 := by
  have hp := s.pos
  have ht := s.tp
  have ha : (K:ℝ)^2 ≤ t/(2*Real.pi) := by
    rw [le_div_iff₀ (by positivity : 0 < 2*Real.pi),mul_comm];exact s.low
  have hx := Real.log_le_log (by positivity) ha
  have hy := Real.log_le_log (by positivity) s.th
  rw [Real.log_pow] at hx
  rw [Real.log_pow,Real.log_mul (by norm_num) hp.ne'] at hy
  norm_num at hx hy
  unfold logAt
  constructor <;> linarith [log2_hi]

lemma extent (s : SpanTime K t) : 4*K ≤ 2*Real.sqrt t ∧ 2*Real.sqrt t ≤ 16*K := by
  have h₁ := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg (K:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg (2*(K:ℝ)))
  have h₃ := (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mp s.th
  have hp := s.pos
  have h₄ : 2*K ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by linarith [s.low])
  have h₅ : Real.sqrt t ≤ 8*K := (Real.sqrt_le_iff.mpr ⟨by positivity,by
    linarith [sq_nonneg (K:ℝ)]⟩)
  constructor <;> linarith

lemma pane (s : SpanTime K t) (hu : Real.log (2*Real.pi) - 3/10 ≤ L-2*logAt t) :
    Pane K t (2*Real.sqrt t) L :=
  ⟨s.large,s.log,s.low,s.high.le,s.extent.1,s.extent.2,by linarith [s.log_range.1,freq_lo hu]⟩
end SpanTime
end Osc
end
end PartSpanTime

section PartVast
noncomputable section
namespace Osc
variable {K : ℕ} {b : Base}

lemma Base.w_log (b : Base) (i : ℤ) : Real.log (b.w i) = i*Real.log b.x :=
  Real.log_zpow b.x i

lemma Rich.lg_scale (h : Rich b) : 10^16 * Real.log b.x + 100 ≤ b.w 1 := by
  have hx := h.cash
  rw [b.w1] at hx ⊢
  have hh : 10^40 ≤ Real.sqrt b.x := Real.le_sqrt_of_sq_le (by norm_num at hx ⊢;exact hx)
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr b.pos)
  rw [Real.log_sqrt b.pos.le] at hl
  have ht := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg b.x)
  rw [Real.mul_self_sqrt b.pos.le] at ht
  linarith

lemma Rich.log_cap (h : Rich b) {i : ℤ} (hi : i ≤ 1000000000000000) :
    Real.log (b.w i) ≤ b.w 1 / 8 := by
  rw [b.w_log]
  have ha : (i:ℝ) ≤ 1000000000000000 := by exact_mod_cast hi
  have hh := mul_le_mul_of_nonneg_right ha (Real.log_nonneg b.one)
  linarith [h.lg_scale,Real.log_nonneg b.one]

lemma Rich.maximal (h : Rich b) (hk : (0:ℝ) < K) (hl : Real.log K = b.w 2400000) :
    b.w 1000000000000000 ≤ K := by
  rw [← Real.log_le_log_iff (b.p _) hk,hl]
  exact (h.log_cap le_rfl).trans
    ((div_le_self (b.nn _) (by norm_num : (1:ℝ) ≤ 8)).trans (b.le (by decide)))

lemma Rich.lg_le (h : Rich b) {R : ℝ} {i : ℤ} (hr : 0 ≤ R)
    (he : 1+R ≤ b.w i) (hi : i ≤ 1000000000000000) : lg R ≤ b.w 1 := by
  have hh := Real.log_le_log (show 0 < 1+R by linarith) he
  unfold lg
  linarith only [hh,h.log_cap hi,h.cash]

lemma Rich.lg_horizon (h : Rich b) : lg (horizon b) ≤ b.w 1 :=
  h.lg_le (horizon_nonneg b)
    (b.add_le b.w0.ge (show horizon b ≤ b.w 24000000000 from le_rfl)
      (k := 24000000001) (by decide) le_rfl) (by decide)
end Osc
end
end PartVast

section PartChooseGrid
noncomputable section
namespace Osc
open Finset
variable {K : ℕ} {b : Base} {M : ℝ}

structure Limits (g : Grid K) (M : ℝ) : Prop where
  lower : M ≤ oddAt g.m
  upper : (oddAt g.m:ℝ) ≤ 5*M
  endLo : K/M ≤ oddAt g.n
  endHi : (oddAt g.n:ℝ) ≤ 3*(K/M)

lemma ceil_odd (hm : 1 ≤ M) : 1 ≤ ⌈M⌉₊ ∧ M ≤ oddAt ⌈M⌉₊ ∧ (oddAt ⌈M⌉₊:ℝ) ≤ 5*M := by
  have hh := Nat.le_ceil M
  have hi := Nat.ceil_lt_add_one (zero_le_one.trans hm)
  refine ⟨by exact_mod_cast hm.trans hh,?_⟩
  unfold oddAt
  push_cast
  constructor <;> linarith

lemma floor_odd (hm : 1 ≤ M) : M ≤ oddAt ⌊M⌋₊ ∧ (oddAt ⌊M⌋₊:ℝ) ≤ 3*M := by
  have hh := Nat.floor_le (zero_le_one.trans hm)
  have hi := Nat.lt_floor_add_one M
  unfold oddAt
  push_cast
  constructor <;> linarith

lemma grid_exists (hh : 1 ≤ Real.log K) (hm : Real.log K ≤ M) (ht : 3 ≤ M)
    (hk : 5*M*M ≤ K) : ∃ g : Grid K, Limits g M := by
  have hp : 0 < M := by linarith
  obtain ⟨hi,hu,hv⟩ := ceil_odd (hh.trans hm)
  have hz : 5*M ≤ K/M := (le_div_iff₀ hp).mpr hk
  obtain ⟨hw,hx⟩ := floor_odd (show 1 ≤ K/M by linarith)
  have hx' : (oddAt ⌊(K:ℝ)/M⌋₊:ℝ) ≤ K := hx.trans (by
    rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm (K:ℝ)]
    exact mul_le_mul_of_nonneg_right ht (by positivity))
  have hy : ⌈M⌉₊ ≤ ⌊(K:ℝ)/M⌋₊ :=
    oddAt_strict.le_iff_le.mp (Nat.cast_le.mp (hv.trans (hz.trans hw)))
  exact ⟨⟨_,_,hi,hy,Nat.cast_le.mp hx',hm.trans hu,hh⟩,hu,hv,hw,hx⟩
end Osc
end
end PartChooseGrid
