import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.TreeMerge
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.RiemannLimits
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.DirichletLower

namespace Conjectures.EdgePublic.FerroSingleDeficitEntropy

open scoped Classical
open Filter Topology
noncomputable section

def Q (β : ℕ → ℝ) (l : ℕ) := (V (torus l) : ℝ) * (β l)^(-(3:ℝ)/2)

lemma Q_cube {β : ℕ → ℝ} (h : ∀ l, 0 < β l) (l : ℕ) :
    Q β l = (R l / Real.sqrt (β l))^3 := by
  rw [Q, V_eq_R_pow, div_pow, div_eq_mul_inv (R l ^ 3), Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast (h l).le, neg_div, Real.rpow_neg (h l).le]
  norm_num

lemma Q_pos {β : ℕ → ℝ} (h : ∀ l, 0 < β l) (l : ℕ) : 0 < Q β l := by
  rw [Q_cube h]
  exact pow_pos (div_pos (R_pos l) (Real.sqrt_pos.mpr (h l))) _

lemma thermal_length_tendsto {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hh : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0)) :
    Tendsto (fun l => R l / Real.sqrt (β l)) atTop atTop := by
  have h : Tendsto (fun l => Real.sqrt (β l / R l^2)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hh.sqrt, Eventually.of_forall fun l =>
      Real.sqrt_pos.mpr (div_pos (hp l) (pow_pos (R_pos l) _))⟩
  refine (tendsto_inv_nhdsGT_zero.comp h).congr (fun l => ?_)
  simp [Real.sqrt_div (hp l).le, Real.sqrt_sq (R_pos l).le]

lemma Q_tendsto {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hh : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0)) :
    Tendsto (Q β) atTop atTop := by
  refine ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp
    (thermal_length_tendsto hp hh)).congr ?_
  exact fun l => (Q_cube hp l).symm

private lemma transfer_lower {q u v : ℕ → ℝ} {a C : ℝ}
    (hC : 0 < C) (hq : Tendsto q atTop atTop) (hu : ∀ l, 0 < u l) (hv : ∀ l, 0 < v l)
    (h : ∀ l, u l ≤ C * v l)
    (hl : ∀ x < a, ∀ᶠ l in atTop, x < Real.log (u l) / q l) :
    ∀ x < a, ∀ᶠ l in atTop, x < Real.log (v l) / q l := by
  intro x hx
  obtain ⟨y,hxy,hya⟩ := exists_between hx
  have ht : Tendsto (fun l => Real.log C / q l) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hq
  filter_upwards [hl y hya, hq.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds (sub_pos.mpr hxy))] with l h₁ h₂ h₃
  have h₄ := Real.log_le_log (hu l) (h l)
  rw [Real.log_mul hC.ne' (hv l).ne'] at h₄
  have h₅ := div_le_div_of_nonneg_right h₄ h₂.le
  rw [add_div] at h₅
  change Real.log C / q l < y - x at h₃
  linarith

def UpperPressure (β : ℕ → ℝ) : Prop :=
  ∀ b : ℝ, 0 ≤ b → ∀ x > pressure b,
    ∀ᶠ l in atTop, Real.log (topZ (torus l) (β l) b) / Q β l < x

def LowerPressure (β : ℕ → ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ x < pressure b,
    ∀ᶠ l in atTop, x < Real.log (grand (torus l) (β l) b) / Q β l

/-- The lower bound only needs positive tilt. Its cost in the normalized trace
is bounded independently of the volume, even when the scale grows slowly. -/
theorem pressure_limits_of_bounds {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hh : Tendsto (fun l => β l / R l^2) atTop (𝓝 0))
    (hu : UpperPressure β) (hd : LowerPressure β) :
    (∀ b : ℝ, 0 ≤ b → Tendsto (fun l => Real.log (topZ (torus l) (β l) b) / Q β l)
      atTop (𝓝 (pressure b))) ∧
    Tendsto (fun l => Real.log (normalized (torus l) (β l)) / Q β l)
      atTop (𝓝 (pressure 0)) := by
  have hq := Q_tendsto hp hh
  have ht (b : ℝ) (hb : 0 < b) : ∀ x < pressure b,
      ∀ᶠ l in atTop, x < Real.log (topZ (torus l) (β l) b) / Q β l := by
    have hb' : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact transfer_lower (inv_pos.mpr (sub_pos.mpr hb')) hq
      (fun l => grand_pos (torus l) (β l) b) (fun l => topZ_pos _ _ _)
      (fun l => (grand_le_topZ (torus l) (β l) hb).trans_eq (mul_comm _ _)) (hd b hb)
  have hn : ∀ x < pressure 0,
      ∀ᶠ l in atTop, x < Real.log (normalized (torus l) (β l)) / Q β l := by
    intro x hx
    have hcont : Tendsto pressure (𝓝[>] 0) (𝓝 (pressure 0)) :=
      pressure_continuous.mono Set.Ioi_subset_Ici_self
    obtain ⟨b,hb,hxb⟩ := ((eventually_mem_nhdsWithin.and
      (hcont.eventually (lt_mem_nhds hx)))).exists
    change 0 < b at hb
    exact transfer_lower (show 0 < 1 + 2 / b by positivity) hq
      (fun l => topZ_pos (torus l) (β l) b) (fun l => normalized_pos _ _)
      (fun l => topZ_le_normalized _ _ hb) (ht b hb) x hxb
  have hle (l : ℕ) : Real.log (normalized (torus l) (β l)) / Q β l ≤
      Real.log (topZ (torus l) (β l) 0) / Q β l :=
    div_le_div_of_nonneg_right
      (Real.log_le_log (normalized_pos _ _) (normalized_le _ _)) (Q_pos hp l).le
  constructor
  · intro b hb
    apply tendsto_order.mpr
    refine ⟨?_, hu b hb⟩
    rcases hb.eq_or_lt with rfl|hb
    · intro x hx
      exact (hn x hx).mono fun l hl => hl.trans_le (hle l)
    · exact ht b hb
  · exact tendsto_order.mpr ⟨hn, fun x hx =>
      (hu 0 le_rfl x hx).mono fun l hl => (hle l).trans_lt hl⟩

section TreeEstimates
open BoxCut

def geomCost (a : ℝ) := -Real.log (1 - Real.exp (-a))

lemma log_grand_le (G : Board) (t : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Real.log (grand G t (b+a)) ≤ Real.log (topZ G t b) + geomCost a := by
  have h1 : topZ G t (b+a) ≤ topZ G t b := by
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mem_range] at hp
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (W_pos (by omega) t).le
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hp : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h2 : 1 - Real.exp (-a) ≤ 1 - Real.exp (-(b + a)) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _
  have h3 := (grand_le_topZ G t (add_pos_of_nonneg_of_pos hb ha)).trans
    (mul_le_mul h1 (inv_anti₀ hp h2) (inv_nonneg.mpr
      (hp.le.trans h2)) (topZ_pos _ _ _).le)
  have h4 := Real.log_le_log (grand_pos _ _ _) h3
  rwa [Real.log_mul (topZ_pos _ _ _).ne' (inv_pos.mpr hp).ne', Real.log_inv] at h4

lemma log_shift {G : Board} {K : ℝ} (hc : Comparison G K) (hK : 0 < K)
    {t s a : ℝ} (ha : 0 < a) (hst : s + K*a ≤ t) (b : ℝ) :
    Real.log (topZ G t b) ≤ Real.log (grand G s (b+a)) :=
  Real.log_le_log (topZ_pos _ _ _) ((hc.shift hK ha.le hst b).trans (topZ_le_grand _ _ _))

def boxTop (b : ℝ) (L : Shape) (t : ℝ) := Real.log (topZ (rectBox L) t b)
def boxFull (b : ℝ) (t : ℝ) (L : Shape) := Real.log (grand (rectBox L) t b)

lemma splits_full (b : ℝ) {t : ℝ} (ht : 0 ≤ t) : Splits (boxFull b t) := by
  intro L _ i x y _ _ h
  unfold boxFull
  rw [← Real.log_mul (grand_pos _ _ _).ne' (grand_pos _ _ _).ne']
  exact Real.log_le_log (grand_pos _ _ _) (grand_box_split h ht b)

def treeU (t a : ℕ → ℝ) (b : ℝ) (k : ℕ) (L : Shape) :=
  boxTop b L (t k) + geomCost (a k)

lemma tree_step {m : ℕ} {t a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (hstep : ∀ k, t k + 24 * (((m : ℝ)+1) * 2^(k+1))^2 * a k ≤ t (k+1))
    (b : ℝ) (k : ℕ) (L : Shape) (hL : ∀ i, 0 < L i ∧ L i ≤ (m+1)*2^(k+1)) :
    treeU t a b (k+1) L ≤ boxFull (b + a k) (t k) L + geomCost (a (k+1)) := by
  have hrs (i) : (L i : ℝ) ≤ ((m : ℝ) + 1)*2^(k+1) := by exact_mod_cast (hL i).2
  exact add_le_add_left (log_shift (rect_compare hrs) (by positivity) (ha k) (hstep k) b) _

lemma tree_cover {m : ℕ} (hm : 0 < m) {t a : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (ha : ∀ k, 0 < a k) {b : ℝ} (hb : 0 ≤ b)
    (hstep : ∀ k, t k + 24 * (((m : ℝ)+1) * 2^(k+1))^2 * a k ≤ t (k+1))
    {B : ℝ} (hB : ∀ L : Shape, (∀ i, m ≤ L i ∧ L i ≤ m+1) → boxTop b L (t 0) ≤ B)
    (k : ℕ) : Covers m (2^k) (B + geomCost (a 0))
      (cost (fun j => geomCost (a (j+1))) k) (treeU t a b k) :=
  dyadic_covers (w := fun j => boxFull (b + a j) (t j)) (u := treeU t a b)
    hm (fun j => bose_log_nonneg (ha (j+1))) (fun j => splits_full _ (ht j))
    (fun j L _ => log_grand_le (rectBox L) (t j) (ha j) hb)
    (tree_step ha hstep b) (fun L hL => add_le_add_left (hB L hL) _) k

def coarseT (c T : ℝ) (k : ℕ) := T - (1-c) * T * (2⁻¹:ℝ)^k
def coarseA (a : ℝ) (k : ℕ) := a * (8⁻¹:ℝ)^k

lemma coarse_step {c T F : ℝ} (hc : c < 1) (ht : 0 < T) (hf : 0 < F)
    {m : ℕ} (hm : (m : ℝ) + 1 ≤ 2 * F * Real.sqrt T) (k : ℕ) :
    coarseT c T k + 24 * (((m : ℝ)+1) * 2^(k+1))^2 * coarseA ((1-c)/10000/F^2) k ≤
      coarseT c T (k+1) := by
  have hd := sub_pos.mpr hc
  have hsq := pow_le_pow_left₀ (by positivity) hm 2
  have he : ((2:ℝ)^(k+1))^2 * (8⁻¹:ℝ)^k = 4 * (2⁻¹:ℝ)^k := by
    rw [pow_succ' (2:ℝ) k, mul_pow, mul_assoc, ← pow_mul, Nat.mul_comm k 2,
      pow_mul, ← mul_pow]
    norm_num
  unfold coarseT coarseA
  rw [mul_pow, show 24 * (((m:ℝ)+1)^2 * ((2:ℝ)^(k+1))^2) *
      ((1-c)/10000/F^2 * (8⁻¹:ℝ)^k) =
      24 * ((m:ℝ)+1)^2 * ((1-c)/10000/F^2) * (((2:ℝ)^(k+1))^2 * (8⁻¹:ℝ)^k) by ring,
      he, pow_succ (2⁻¹:ℝ)]
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ 24))
    (by positivity : 0 ≤ (1-c)/10000/F^2)) (by positivity : 0 ≤ 4 * (2⁻¹:ℝ)^k)) _)
  rw [mul_pow (2*F), Real.sq_sqrt ht.le]
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hd.le ht.le) (by positivity : 0 ≤ (2⁻¹:ℝ)^k)]

lemma coarse_cost {a : ℝ} (ha : 0 < a) (k : ℕ) :
    cost (fun j => geomCost (coarseA a (j+1))) k ≤ (8:ℝ)^k * (80 * (1 + |Real.log a|)) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 8^k)
  let g := fun j : ℕ => ((8:ℝ)⁻¹)^j * geomCost (coarseA a j)
  have he (j : ℕ) : geomCost (coarseA a (j+1)) * ((8:ℝ)⁻¹)^j = 8 * g (j+1) := by
    unfold g
    rw [pow_succ]
    ring
  simp_rw [he, ← Finset.mul_sum]
  have h : ∑ j ∈ Finset.range k, g (j+1) ≤ 10 * (1 + |Real.log a|) := by
    have h1 : 0 ≤ g 0 := mul_nonneg (by positivity) (bose_log_nonneg (by unfold coarseA; positivity))
    have h2 : ∑ j ∈ Finset.range (k+1), g j ≤ 10 * (1 + |Real.log a|) :=
      dyadic_log_sum_le ha _
    rw [Finset.sum_range_succ'] at h2
    linarith
  linarith

end TreeEstimates

section Coarse
open BoxCut

def side (l : ℕ) := l + 3

lemma side_ratio {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hh : Tendsto (fun l => β l / R l^2) atTop (𝓝 0)) :
    Tendsto (fun l => (side l : ℝ) / Real.sqrt (β l)) atTop atTop := by
  simpa [side, R] using thermal_length_tendsto hp hh

lemma coarse_time {T c : ℝ} (ht : 0 < T) (hc : 0 < c) (hc' : c < 1) (j : ℕ) :
    0 ≤ coarseT c T j ∧ coarseT c T j ≤ T := by
  have h := pow_le_one₀ (n := j) (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  have h1 := mul_pos (sub_pos.mpr hc') ht
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_right h1.le h).trans (by nlinarith)),
    sub_le_self _ (mul_nonneg h1.le (by positivity))⟩

lemma root_bound (l : ℕ) {m k : ℕ} {T c a b : ℝ} (ha : 0 < a) (ht : 0 < T)
    (hc : 0 < c) (hc' : c < 1) (hb : 0 ≤ b)
    (hsize : side l ≤ (m+1)*2^k)
    (hstep : coarseT c T k + 24 * (((m : ℝ)+1) * 2^(k+1))^2 * coarseA a k ≤ coarseT c T (k+1)) :
    Real.log (topZ (torus l) T b) ≤
      treeU (coarseT c T) (coarseA a) b k (rect (side l) (side l) (side l)) := by
  have hs : R l ≤ ((m:ℝ)+1) * 2^(k+1) := by
    have h0 : l+3 ≤ (m+1)*2^(k+1) :=
      hsize.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)))
    unfold R
    exact_mod_cast h0
  have hta : 0 < coarseA a k := by unfold coarseA; positivity
  have hr : 0 < 24 * R l^2 := by have := R_pos l; positivity
  have h1 := (coarse_time ht hc hc' k).1
  have h2 : coarseT c T k + 24 * R l^2 * coarseA a k ≤ T := by
    apply le_trans _ (hstep.trans (coarse_time ht hc hc' _).2)
    exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (R_pos l).le hs 2) (by norm_num)) hta.le) _
  have he : rect (side l) (side l) (side l) = fun _ => l+3 := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact (log_shift (torus_compare l) hr hta h2 b).trans
    ((Real.log_le_log (grand_pos _ _ _) (torus_grand_upper l h1 _)).trans
      (log_grand_le (cubeBoard l) _ hta hb))

lemma coarse_bound (l : ℕ) {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hl : q*m ≤ side l) (hu : side l ≤ q*(m+1))
    {T F c b B : ℝ} (ht : 0 < T) (hf : 0 < F) (hc : 0 < c) (hc' : c < 1) (hb : 0 ≤ b)
    (hw : (m:ℝ) + 1 ≤ 2 * F * Real.sqrt T)
    (hB : ∀ L : Shape, (∀ i, m ≤ L i ∧ L i ≤ m+1) → boxTop b L (c*T) ≤ B) :
    Real.log (topZ (torus l) T b) ≤
      (q:ℝ)^3 * (B + 1000 * (1 + |Real.log ((1-c)/10000/F^2)|)) := by
  let a := (1-c)/10000/F^2
  let k := Nat.clog 2 q
  have ha : 0 < a := by unfold a; have := sub_pos.mpr hc'; positivity
  have hk : q ≤ 2^k := Nat.le_pow_clog (by decide) q
  have hs : side l ≤ (m+1)*2^k := by
    rw [mul_comm]
    exact hu.trans (Nat.mul_le_mul_right _ hk)
  have he : Block m (2^k) q (side l) := ⟨hq,hk,hl,hu⟩
  have h0 : coarseT c T 0 = c*T := by simp [coarseT]; ring
  have hd : ∀ j, 0 < coarseA a j := fun _ => by unfold coarseA; positivity
  have ht0 : ∀ j, 0 ≤ coarseT c T j := fun j => (coarse_time ht hc hc' j).1
  have ht1 := tree_cover hm ht0 hd hb (coarse_step hc' ht hf hw)
    (B := B) (by rw [h0]; exact hB) k q q q (side l) (side l) (side l) he he he
  refine (root_bound l ha ht hc hc' hb hs (coarse_step hc' ht hf hw k)).trans (ht1.trans ?_)
  have hcost := (coarse_cost ha k).trans (mul_le_mul_of_nonneg_right
    (show (8:ℝ)^k ≤ 8*(q:ℝ)^3 by exact_mod_cast Sizing.eight_pow_clog_le hq) (by positivity))
  have hgeom : geomCost (coarseA a 0) ≤ 1 + |Real.log a| := by
    simpa [geomCost,coarseA] using bose_log_large ha
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right hgeom B)
    (by positivity : 0 ≤ (q:ℝ)*q*q)) hcost).trans
  change _ ≤ (q:ℝ)^3 * (B + 1000 * (1 + |Real.log a|))
  nlinarith only [show 0 ≤ (q:ℝ)^3 * (1 + |Real.log a|) by positivity]

lemma coarse_eventually {β : ℕ → ℝ} (hp : ∀ l, 0 < β l) (hβ : Tendsto β atTop atTop)
    (hR : Tendsto (fun l => (side l : ℝ) / Real.sqrt (β l)) atTop atTop)
    {b : ℝ} (hb : 0 ≤ b) (F : ℝ) (hF : 1 < F) (c : ℝ) (hc : 0 < c) (hc' : c < 1)
    (B : ℝ) (hB : ∀ᶠ l in atTop, ∀ L : Shape, (∀ i, Sizing.m side β F l ≤ L i ∧
      L i ≤ Sizing.m side β F l + 1) → boxTop b L (c * β l) ≤ B) :
    ∀ᶠ l in atTop, Real.log (topZ (torus l) (β l) b) ≤
      (Sizing.q side β F l : ℝ)^3 * (B + 1000 * (1 + |Real.log ((1-c)/10000/F^2)|)) := by
  have hf : 0 < F := by linarith
  filter_upwards [hB, (Sizing.m_tendsto hβ hR hf).eventually (eventually_gt_atTop 0),
    (Sizing.q_tendsto hR hf).eventually (eventually_gt_atTop 0),
    (Sizing.m_add_ratio hβ hR hf 1).eventually (gt_mem_nhds (show F < 2*F by linarith))]
    with l hbl hm hq hw
  exact coarse_bound l hm hq (Sizing.q_mul_m_le _ _ _ _) (Sizing.le_q_mul_m_succ hq)
    (hp l) hf hc hc' hb ((div_lt_iff₀ (Real.sqrt_pos.mpr (hp l))).mp hw).le hbl

end Coarse

section Fine
open BoxCut

lemma small_grand {a : ℝ} (ha : 0 < a) (G : Board) (hG : V G ≤ 8) :
    Real.log (grand G 0 a) ≤ 256 * Real.exp (-a) := by
  apply (Real.log_le_sub_one_of_pos (grand_pos _ _ _)).trans
  rw [sub_le_iff_le_add, ← penalized_zero, ← stateCost_trace]
  have hcard : (Fintype.card (Config G) : ℝ) ≤ 256 := by
    have hc : Fintype.card (Config G) = 2^V G := by simp [Config, card_X]
    rw [hc]
    exact_mod_cast (show 2^V G ≤ 256 from Nat.pow_le_pow_right (by decide : 0 < 2) hG)
  calc
    _ ≤ ∑ A : Config G, (Real.exp (-a) + if A = ∅ then 1 else 0) := by
      refine Finset.sum_le_sum fun A _ => ?_
      by_cases h : A = ∅
      · subst A
        simp [stateCost, (Real.exp_pos _).le]
      rw [ite_eq_right h, add_zero, Real.exp_le_exp]
      have hm : 1 ≤ (A.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
      simp only [stateCost, zero_mul, add_zero]
      nlinarith
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simpa using add_le_add_left (mul_le_mul_of_nonneg_right hcard (Real.exp_pos (-a)).le)
        (1:ℝ)

def fineT (A : ℝ) (j : ℕ) := 384 * A * 2^j
def fineA (A : ℝ) (j : ℕ) := A * (2⁻¹:ℝ)^j

lemma fine_step (A : ℝ) (j : ℕ) :
    fineT A j + 24 * (((1:ℕ) : ℝ)+1 : ℝ)^2 * ((2:ℝ)^(j+1))^2 * fineA A j =
      fineT A (j+1) := by
  unfold fineT fineA
  have h : (2:ℝ)^j * (2⁻¹:ℝ)^j = 1 := by rw [← mul_pow]; norm_num
  rw [pow_succ]
  push_cast
  linear_combination 384 * A * (2:ℝ)^j * h

lemma fine_base {A : ℝ} (hA : 0 < A) (L : Shape) (hL : ∀ i, 1 ≤ L i ∧ L i ≤ 1+1) :
    boxTop 0 L (fineT A 0) ≤ 256 * Real.exp (-fineA A 0) := by
  have hs (i) : (L i : ℝ) ≤ 2 := by exact_mod_cast (hL i).2
  have hv : V (rectBox L) ≤ 8 := by
    change (∏ i, L i) ≤ 8
    rw [Fin.prod_univ_three]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hL 0).2 (hL 1).2) (hL 2).2
  have h1 : (0:ℝ) + 24*2^2*A ≤ fineT A 0 := by unfold fineT; norm_num; linarith
  have ht := log_shift (rect_compare hs) (by norm_num) hA h1 0
  rw [zero_add] at ht
  simpa only [fineA, pow_zero, mul_one, boxTop] using ht.trans (small_grand hA _ hv)

lemma fine_box {a : ℝ} (ha : 0 < a) (k : ℕ) (L : Shape) (hL : ∀ i, 0 < L i ∧ L i ≤ 2^k) :
    boxTop 0 L (fineT (a * 2^k) k) ≤ (8:ℝ)^k *
      (256 * Real.exp (-fineA (a * 2^k) 0) + geomCost (fineA (a * 2^k) 0)) +
      cost (fun j => geomCost (fineA (a * 2^k) (j+1))) k := by
  let A := a * 2^k
  have hA : 0 < A := by unfold A; positivity
  have ht : ∀ j, 0 ≤ fineT A j := fun j => by unfold fineT; positivity
  have hh : ∀ j, 0 < fineA A j := fun j => by unfold fineA; positivity
  have hs (j : ℕ) : fineT A j + 24 * ((((1:ℕ):ℝ)+1) * 2^(j+1))^2 * fineA A j ≤
      fineT A (j+1) := by
    rw [mul_pow, ← mul_assoc (24:ℝ)]
    exact (fine_step A j).le
  have hl (i) : Block 1 (2^k) (L i) (L i) :=
    ⟨(hL i).1, (hL i).2, by simp, by omega⟩
  have hh' := tree_cover (m := 1) (by decide) ht hh (b := 0) le_rfl hs
    (fine_base hA) k _ _ _ _ _ _ (hl 0) (hl 1) (hl 2)
  rw [show rect (L 0) (L 1) (L 2) = L by funext i; fin_cases i <;> rfl] at hh'
  have hm : (L 0 : ℝ) * L 1 * L 2 ≤ (8:ℝ)^k := by
    have hi (i) : (L i : ℝ) ≤ 2^k := by exact_mod_cast (hL i).2
    calc
      _ ≤ (2:ℝ)^k * 2^k * 2^k := by gcongr <;> apply hi
      _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num
  exact (le_add_of_nonneg_right (bose_log_nonneg (hh k))).trans
    (hh'.trans (add_le_add_left (mul_le_mul_of_nonneg_right hm
      (add_nonneg (by positivity) (bose_log_nonneg (hh 0)))) _))

lemma half_time {m : ℕ → ℕ} {β : ℕ → ℝ} {F c : ℝ} (hm : Tendsto m atTop atTop)
    (hp : ∀ l, 0 < β l) (hβ : Tendsto β atTop atTop)
    (hr : Tendsto (fun l => (m l : ℝ) / Real.sqrt (β l)) atTop (𝓝 F))
    (hF : 0 < F) (hc : 0 < c) :
    ∃ C : ℝ, ∀ᶠ l in atTop, ∀ L : Fin 3 → ℕ, (∀ i, m l ≤ L i) → (∀ i, L i ≤ m l + 1) →
      Real.log (topZ (rectBox L) (c * β l / 2) 0) ≤ C := by
  let a := c / 20000 / F^2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨C,hC⟩ := fine_cost ha
  refine ⟨C, ?_⟩
  have he : Tendsto (fun l => ((m l : ℝ) + 1) / Real.sqrt (β l)) atTop (𝓝 F) := by
    have h0 : Tendsto (fun l => 1 / Real.sqrt (β l)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hβ)
    simpa only [add_div, add_zero] using hr.add h0
  filter_upwards [he.eventually (gt_mem_nhds (show F < 2 * F by linarith)),
    hm.eventually (eventually_gt_atTop 0)] with l hle hm'
  intro L h0 h1
  let k := Nat.clog 2 (m l + 1)
  have hsize : ∀ i, 0 < L i ∧ L i ≤ 2^k := fun i =>
    ⟨hm'.trans_le (h0 i), (h1 i).trans (Nat.le_pow_clog (by decide) _)⟩
  have hv : (2:ℝ)^k ≤ 2 * ((m l : ℝ) + 1) := by
    exact_mod_cast Sizing.two_pow_clog_le (Nat.succ_pos (m l))
  have hlt := (div_lt_iff₀ (Real.sqrt_pos.mpr (hp l))).mp hle
  have htt : fineT (a * 2^k) k ≤ c * β l / 2 := by
    have hw : (2:ℝ)^k ≤ 4 * F * Real.sqrt (β l) := by linarith
    calc
      _ = 384 * a * ((2:ℝ)^k)^2 := by unfold fineT; ring
      _ ≤ 384 * a * (4 * F * Real.sqrt (β l))^2 := by gcongr
      _ ≤ _ := by
        rw [mul_pow, Real.sq_sqrt (hp l).le]
        unfold a
        field_simp
        nlinarith [mul_pos hc (hp l)]
  have hr' (i) : (L i : ℝ) ≤ 2^k := by exact_mod_cast (hsize i).2
  have hshift := (rect_compare hr').shift (by positivity) (le_refl (0:ℝ))
    (by simpa using htt : fineT (a * 2^k) k + 24 * ((2:ℝ)^k)^2 * 0 ≤ c*β l/2) 0
  rw [add_zero] at hshift
  exact (Real.log_le_log (topZ_pos _ _ _) hshift).trans ((fine_box ha k L hsize).trans (hC k))

end Fine

section LowerBracketing
variable {G L B : Board}

lemma compare_local {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
    (e : A ≃ Config G) (U : Config G → ℝ) (t b : ℝ)
    (u : I → A → ℝ) (d : I → ℝ) (E' : (A → ℝ) → ℝ)
    (h1 : ∀ i, dotProduct (u i) (u i) = 1)
    (hp : ∀ f, ∑ i, dotProduct f (u i)^2 = dotProduct f f)
    (hd : ∀ f, ∑ i, d i * dotProduct f (u i)^2 = E' f)
    (ha : ∀ f, E' (fun x => |f x|) ≤ E' f)
    (he : ∀ f : Config G → ℝ, (∀ x, 0 ≤ f x) → form G U t b f ≤ E' (f ∘ e)) :
    (∑ i, Real.exp (-d i)) ≤ penalized G U t b := by
  let v := fun j => eigenState G U j ∘ e
  have hnorm (j) : dotProduct (v j) (v j) = 1 := by
    change (∑ x, eigenState G U j (e x) * eigenState G U j (e x)) = 1
    rw [Equiv.sum_comp e (fun x => eigenState G U j x * eigenState G U j x)]
    exact eigenState_norm _ _ _
  have hij (f : A → ℝ) (j) : dotProduct f (v j) = dotProduct (f ∘ e.symm) (eigenState G U j) := by
    refine Fintype.sum_equiv e (fun x => f x * v j x) (fun y => f (e.symm y) * eigenState G U j y) ?_
    intro x
    simp [v]
  have hv (f : A → ℝ) : ∑ j, dotProduct f (v j)^2 = dotProduct f f := by
    simp_rw [hij, eigenState_parseval]
    exact Equiv.sum_comp e.symm (fun x => f x * f x)
  rw [← stateCost_trace]
  apply heat_trace_nonneg_compare u d v (stateCost G U t b)
    (orth_of_norm_parseval u h1 hp) (orth_of_norm_parseval v hnorm hv) hp hv
  · simp_rw [hd]
    exact ha
  · intro f hf
    simp_rw [hij, form_expand, hd]
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using
      he (f ∘ e.symm) (fun x => hf _)

theorem cut_penalty (e : X L ⊕ X B ≃ X G)
    (hl : Retains L G (fun x => e (.inl x))) (hr : Retains B G (fun x => e (.inr x)))
    {t : ℝ} (ht : 0 ≤ t) (b : ℝ) :
    penalized L (deficitWall L) t b * penalized B (deficitWall B) t b ≤
      penalized G (deficitWall G) t b := by
  rw [← joint_sum]
  refine compare_local (joinCfg e) _ t b (pairState L B (deficitWall L) (deficitWall B)) _
    (splitForm L B (deficitWall L) (deficitWall B) t b)
    (pairState_norm _ _) (pairState_parseval _ _) (splitForm_expand _ _ _ _) ?_ ?_
  · intro f
    exact add_le_add (Finset.sum_le_sum fun y _ => form_abs L _ ht b (fun x => f (x,y)))
      (Finset.sum_le_sum fun x _ => form_abs B _ ht b (fun y => f (x,y)))
  · intro f hf
    simpa only [signB, boundary, ↓reduceIte, neg_mul, one_mul, neg_le_neg_iff] using
      split_local_ineq true e hl hr t b ht f (fun _ => hf)

lemma torus_penalty (l : ℕ) {t : ℝ} (ht : 0 ≤ t) (b : ℝ) :
    penalized (cubeBoard l) (deficitWall (cubeBoard l)) t b ≤ grand (torus l) t b := by
  rw [← penalized_zero, ← stateCost_trace (cubeBoard l)]
  refine compare_local (periodicMap l).finsetCongr _ t b
    (eigenState (cubeBoard l) (deficitWall (cubeBoard l))) _
    (form (cubeBoard l) (deficitWall (cubeBoard l)) t b)
    (eigenState_norm _ _) (eigenState_parseval _ _) (form_expand _ _ _ _) (form_abs _ _ ht _) ?_
  intro f hf
  simpa only [signB, boundary, ↓reduceIte, neg_mul, one_mul, neg_le_neg_iff] using
    periodic_form l true ht b f (fun _ => hf)

lemma rect_boundary_eq (L : Fin 3 → ℕ) :
    rectPenalty true L = deficitWall (rectBox L) := by
  funext A
  exact eq_sub_of_add_eq (rectPenalty_total L A)

theorem lower_pressure {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hβ : Tendsto β atTop atTop) (hh : Tendsto (fun l => β l / R l^2) atTop (𝓝 0)) :
    LowerPressure β := by
  apply grand_lower_of_splits hp hβ (thermal_length_tendsto hp hh)
  · intro t ht b _ L _ i x y _ _ hxy
    dsimp only
    rw [← neg_add, neg_le_neg_iff, ← Real.log_mul (penalized_rect_pos _ _ _).ne'
      (penalized_rect_pos _ _ _).ne']
    simp_rw [rect_boundary_eq]
    exact Real.log_le_log (mul_pos (penalized_pos _ _ _ _) (penalized_pos _ _ _ _))
      (cut_penalty (rectSum hxy) (piece_retains (show 0 + x ≤ L i by omega))
        (piece_retains hxy.le) ht.le b)
  · intro l t b ht _
    rw [rect_boundary_eq]
    exact torus_penalty l ht.le b

end LowerBracketing

end
end Conjectures.EdgePublic.FerroSingleDeficitEntropy

-- Local upper assembly
namespace Conjectures.EdgePublic.FerroSingleDeficitEntropy

open scoped Classical
open Filter Topology Finset Real
noncomputable section

section UpperFrequencies
variable {L : Fin 3 → ℕ} {M p : ℕ} {c F b η t : ℝ}

def unsignedIndex (k : Rect L) : Freq3 := ((k 0).val, (k 1).val, (k 2).val)

lemma unsigned_inj (L : Fin 3 → ℕ) : Function.Injective (unsignedIndex (L := L)) := by
  intro k j h
  simp only [unsignedIndex, Prod.mk.injEq] at h
  funext i
  apply Fin.ext
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

def neumannModes (L : Fin 3 → ℕ) : Finset Freq3 :=
  (univ.image (unsignedIndex (L := L))).erase (0,0,0)

lemma unsigned_mem {k : Fin p → Rect L} (hk : k ∈ lowWords L M p) (r : Fin p) :
    unsignedIndex (k r) ∈ neumannModes L := by
  refine mem_erase.mpr ⟨?_, mem_image_of_mem _ (mem_univ _)⟩
  intro h
  simp only [unsignedIndex, Prod.mk.injEq] at h
  obtain ⟨i, hi⟩ := ((mem_filter.mp hk).2 r).1
  apply hi
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

def UpperCost (L : Fin 3 → ℕ) (M : ℕ) (t c F : ℝ) : Prop :=
  ∀ k : Rect L, (∀ i, (k i).val < M) →
    spacing c F * waveSq false (unsignedIndex k) ≤ t * nBoxEig L k

lemma low_sector_cost (hc : UpperCost L M t c F) (b : ℝ) (p : ℕ) :
    exp (-b * p) *
        (∑ k ∈ lowWords L M p, exp (-t * (∑ r, nBoxEig L (k r))) * symWeight k) ≤
      ∑ k : Fin p → neumannModes L, wordWeight k *
        exp (∑ r, modeExponent false b c F (k r).val) := by
  refine le_trans ?_ (word_subset_upper (lowWords L M p) (unsigned_inj L)
    (neumannModes L) (fun _ hk => unsigned_mem hk) (modeExponent false b c F))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [← mul_assoc, ← exp_add, mul_comm]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (symWeight_nonneg k)
  have h := sum_le_sum (s := univ) (fun r _ => hc (k r) (((mem_filter.mp hk).2 r).2))
  simp only [modeExponent, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum _ _ t] at h
  linarith

lemma low_partition_upper (P : ℕ) (hcost : UpperCost L M t c F) (hb : 0 ≤ b)
    (hc : 0 < c) (hF : 0 < F) :
    (∑ p ∈ range (P+1), exp (-b * p) *
      (∑ k ∈ lowWords L M p, exp (-t * (∑ r, nBoxEig L (k r))) * symWeight k)) ≤
      exp (neumannLog b c F) := by
  have hm : (0,0,0) ∉ neumannModes L := notMem_erase _ _
  have hu := neumann_upper_occupancy hb hc hF hm P
  exact (sum_le_sum (fun p _ => low_sector_cost hcost b p)).trans
    ((word_sum_le_occupancy P (fun n : neumannModes L => modeExponent false b c F n.val)).trans
      ((log_le_iff_le_exp (occupancyZ_pos _ _ _)).mp hu))

lemma upper_cost_eventual {m : ℕ → ℕ} {β : ℕ → ℝ}
    (hm : Tendsto m atTop atTop) (hβ : ∀ l, 0 < β l) (hbet : Tendsto β atTop atTop)
    (hr : Tendsto (fun l => (m l : ℝ) / √(β l)) atTop (𝓝 F))
    (hF : 0 < F) (hc : 0 < c) (hη : 0 < η) (M : ℕ) :
    ∀ᶠ l in atTop, ∀ L : Fin 3 → ℕ, (∀ i, L i ≤ m l + 1) →
      UpperCost L M (c * β l) (c * (1 - η)) F := by
  have h₁ : Tendsto (fun l => (m l : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hm)
  have h₂ : Tendsto (fun l => ((m l : ℝ) + 1) / √(β l)) atTop (𝓝 F) := by
    have hh : Tendsto (fun l => 1 / √(β l)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hbet)
    simpa only [add_div, add_zero] using hr.add hh
  have hk (k : Fin M) : ∀ᶠ l in atTop,
      spacing (c * (1 - η)) F * (k.val : ℝ)^2 ≤
        c * β l * (1 - cos (((k.val : ℝ) * π) / ((m l : ℝ) + 1))) := by
    by_cases h : k.val = 0
    · exact Eventually.of_forall fun _ => by simp [h]
    have lim := (tendsto_scaled_eigenvalue β _ ((k.val : ℝ) * π) F hF hβ h₁ h₂).const_mul c
    have hpos : 0 < (k.val : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h)
    have hlt : spacing (c * (1 - η)) F * (k.val : ℝ)^2 <
        c * (((k.val : ℝ) * π)^2 / (2 * F^2)) := by
      rw [show spacing (c * (1 - η)) F * (k.val : ℝ)^2 =
        (1 - η) * (c * (((k.val : ℝ) * π)^2 / (2 * F^2))) by unfold spacing; ring]
      exact mul_lt_of_lt_one_left (by positivity) (by linarith)
    filter_upwards [lim.eventually (lt_mem_nhds hlt)] with l hl
    rw [mul_assoc]
    exact le_of_lt hl
  filter_upwards [eventually_all.mpr hk] with l hl L hL k hk'
  have hw : waveSq false (unsignedIndex k) = ∑ i, ((k i).val : ℝ)^2 := by
    simp [waveSq, unsignedIndex, Fin.sum_univ_succ, add_assoc]
  rw [hw, nBoxEig, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => (hl ⟨(k i).val, hk' i⟩).trans ?_
  have hβl := hβ l
  have hli : (0 : ℝ) < L i := by exact_mod_cast Nat.zero_lt_of_lt (k i).isLt
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (by positivity)
  apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (nAngle_lt _ _).le
  exact div_le_div_of_nonneg_left (by positivity) hli (by exact_mod_cast hL i)

end UpperFrequencies

section UpperSums

variable {G : Board} {P M : ℕ} {t a b ξ : ℝ}

/-- Separate the tail before applying the fixed-sector estimate. -/
lemma sector_cutoff (hP : 2 * P ≤ V G) (hb : 0 ≤ b)
    (hξ : 0 ≤ ξ) (hK : 0 < a)
    (hcmp : Comparison G a) {ρ : ℝ} (hr : 0 ≤ ρ) (hρ : t / 2 + a * ρ ≤ t)
    (htail : exp (-ρ * P) ≤ ξ) (g : ℕ → ℝ)
    (h : ∀ p ≤ P, W G t p ≤ g p + ξ * W G (t / 2) p) :
    topZ G t b ≤ (∑ p ∈ range (P+1), exp (-b * p) * g p) +
      (ξ + ξ) * topZ G (t / 2) 0 := by
  have h₁ : (∑ p ∈ range (P + 1), exp (-b * p) * W G t p) ≤
      (∑ p ∈ range (P+1), exp (-b * p) * g p) + ξ * topZ G (t / 2) 0 := by
    have hm : (∑ p ∈ range (P+1), W G (t / 2) p) ≤ topZ G (t / 2) 0 := by
      simp only [topZ, neg_zero, zero_mul, exp_zero, one_mul]
      refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) ?_
      intro p hp _
      rw [mem_range] at hp
      exact (W_pos (by omega) _).le
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hξ))
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    rw [mem_range] at hp
    refine (mul_le_mul_of_nonneg_left (h p (by omega)) (exp_pos _).le).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left
      (mul_nonneg hξ (W_pos (by omega) _).le)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (by positivity))))
  have h₂ := (hcmp.tail hK hr hb hρ P).trans
    (mul_le_mul_of_nonneg_right htail (topZ_pos _ _ _).le)
  have hs : (range (V G / 2 + 1)).filter (fun i => ¬P < i) = range (P + 1) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  conv_lhs => unfold topZ
  rw [← sum_filter_add_sum_filter_not _ (P < ·), hs]
  refine (add_le_add h₂ h₁).trans (le_of_eq ?_)
  rw [add_mul]
  ring

lemma box_upper_cutoff {L : Fin 3 → ℕ} {n : ℕ} {F c κ : ℝ}
    (hn : 0 < n) (hP : 2 * P ≤ n) (hL : ∀ i, n ≤ L i) (hL' : ∀ i, L i ≤ 3 * n)
    (hb : 0 ≤ b) (hc : 0 < c) (hF : 0 < F)
    (hκ : 0 < κ) (ht : κ * (n : ℝ) ^ 2 ≤ t)
    (hξ : 0 ≤ ξ) (htail : exp (-(κ / 432) * P) ≤ ξ)
    (hcost : UpperCost L M t c F)
    (hparam : ∀ p ≤ P, ∃ (s : ℕ) (R δ : ℝ), 0 < s ∧ (∀ i, s ≤ L i) ∧
        (∀ i, 2 * L i ≤ M * s) ∧ 0 ≤ R ∧ (∀ i, (M : ℝ) * π / L i ≤ δ) ∧
        t ^ 2 * (p : ℝ) ^ 4 * 3 * δ ^ 2 * 8 ^ p ≤ (Fintype.card (Lattice L) : ℝ) * R ^ 2 ∧
        lossFactor p s M t R ≤ ξ) :
    topZ (rectBox L) t b ≤ exp (neumannLog b c F) +
      (ξ + ξ) * topZ (rectBox L) (t / 2) 0 := by
  have hm : n ≤ Fintype.card (Lattice L) := (Nat.le_self_pow (by decide : 3 ≠ 0) n).trans
      (lattice_volume_ge hL)
  have hp : 2 * P ≤ V (rectBox L) := hP.trans (hm.trans_eq (card_X (rectBox L)))
  have hcmp := rect_compare (L := L) (r := 3 * (n : ℝ)) (fun i => by exact_mod_cast hL' i)
  have ht' : 0 < t := (by positivity : 0 < κ * (n : ℝ)^2).trans_le ht
  refine le_trans ?_ (add_le_add (low_partition_upper P hcost hb hc hF) le_rfl)
  refine sector_cutoff hp hb hξ (by positivity) hcmp (by positivity) ?_ htail _ ?_
  · linarith
  intro p h
  obtain ⟨s, R, δ, hs, hsL, hsM, hr, hδ, hsize, hloss⟩ := hparam p h
  have hpp : 2 * p ≤ V (rectBox L) := by omega
  have hm' : (0 : ℝ) < Fintype.card (Rect L) := by exact_mod_cast hn.trans_le hm
  exact (nBox_fixed_upper hs hsL hsM hpp t R δ ht' hr hm' hδ hsize).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hloss (W_pos hpp _).le))

lemma small_tail {a ξ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) :
    ∃ P : ℕ, exp (-a * P) ≤ ξ := by
  obtain ⟨P,hP⟩ := exists_nat_gt ((1 / ξ) / a)
  rw [div_lt_iff₀ ha, div_lt_iff₀ hξ] at hP
  refine ⟨P, ?_⟩
  rw [neg_mul, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (a * P)) hξ.le
  nlinarith

lemma log_upper_finish {X Y K C ε : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (hk : 0 ≤ K) (hε : 0 < ε) (hh : log Y ≤ C)
    (h : X ≤ exp K + (ε / (2 * exp C) + ε / (2 * exp C)) * Y) :
    log X ≤ K + ε := by
  rw [log_le_iff_le_exp hx, exp_add]
  have hh' := (log_le_iff_le_exp hy).mp hh
  refine h.trans ?_
  calc
    _ ≤ exp K + (ε / (2 * exp C) + ε / (2 * exp C)) * exp C := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh' (by positivity))
    _ = exp K + ε := by field_simp; ring
    _ ≤ exp K * (ε + 1) := by nlinarith [one_le_exp_iff.mpr hk]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp ε) (exp_pos _).le

end UpperSums

lemma upper_ratio_window {m : ℕ → ℕ} {β : ℕ → ℝ} {F c : ℝ}
    (hm : Tendsto m atTop atTop) (hβ : ∀ l, 0 < β l)
    (hr : Tendsto (fun l => (m l : ℝ) / √(β l)) atTop (𝓝 F))
    (hF : 0 < F) (hc : 0 < c) :
    ∀ᶠ l in atTop, (c / F ^ 2 / 2) * (m l : ℝ) ^ 2 ≤ c * β l ∧
      c * β l ≤ (2 * (c / F ^ 2)) * (m l : ℝ) ^ 2 := by
  have h₁ := (tendsto_const_nhds (x := c)).div (hr.pow 2) (by positivity)
  have hp : 0 < c / F^2 := by positivity
  filter_upwards [hm.eventually (eventually_gt_atTop 0),
    h₁.eventually (lt_mem_nhds (show c / F^2 / 2 < c / F^2 by linarith)),
    h₁.eventually (gt_mem_nhds (show c / F^2 < 2 * (c / F^2) by linarith))]
    with l hl ha hb
  have he : c / ((m l : ℝ) / √(β l))^2 = c * β l / (m l : ℝ)^2 := by
    rw [div_pow, sq_sqrt (hβ _).le, div_div_eq_mul_div]
  simp only [Pi.div_apply, he] at ha hb
  exact ⟨(le_div_iff₀ (by positivity)).mp ha.le, (div_le_iff₀ (by positivity)).mp hb.le⟩

theorem local_upper {m : ℕ → ℕ} {β : ℕ → ℝ} {F c b η ε : ℝ}
    (hm : Tendsto m atTop atTop) (hβ : ∀ l, 0 < β l) (hbet : Tendsto β atTop atTop)
    (hr : Tendsto (fun l => (m l : ℝ) / √(β l)) atTop (𝓝 F))
    (hF : 0 < F) (hc : 0 < c) (hb : 0 ≤ b) (hη : 0 < η) (hη' : η < 1)
    (hε : 0 < ε) (hhalf : ∃ C : ℝ, ∀ᶠ l in atTop, ∀ L : Fin 3 → ℕ,
      (∀ i, m l ≤ L i) → (∀ i, L i ≤ m l + 1) →
        log (topZ (rectBox L) (c * β l / 2) 0) ≤ C) :
    ∀ᶠ l in atTop, ∀ L : Fin 3 → ℕ, (∀ i, m l ≤ L i) → (∀ i, L i ≤ m l + 1) →
      log (topZ (rectBox L) (c * β l) b) ≤ neumannLog b (c * (1 - η)) F + ε := by
  obtain ⟨C, hC⟩ := hhalf
  have hξ : 0 < ε / (2 * exp C) := by positivity
  have hκ : 0 < c / F ^ 2 / 2 := by positivity
  obtain ⟨P, hP⟩ := small_tail (show 0 < (c / F ^ 2 / 2) / 432 by positivity) hξ
  obtain ⟨M, hM⟩ := upper_parameters (C := 2 * (c / F ^ 2)) hξ hκ P
  have hc' := mul_pos hc (sub_pos.mpr hη')
  have hn : 0 ≤ neumannLog b (c * (1 - η)) F :=
    tsum_nonneg (fun _ => modeLog_nonneg false hb hc' hF _)
  filter_upwards [hm.eventually (eventually_ge_atTop (2 * P + 1)), hm.eventually hM,
    upper_cost_eventual hm hβ hbet hr hF hc hη M, upper_ratio_window hm hβ hr hF hc, hC]
    with l hl hm' hcost ht hhalf' L hL hL'
  have h₃ (i : Fin 3) : L i ≤ 3 * m l := by have := hL' i; omega
  exact log_upper_finish (topZ_pos _ _ _) (topZ_pos _ _ _) hn hε (hhalf' L hL hL')
    (box_upper_cutoff (by omega : 0 < m l) (by omega : 2 * P ≤ m l) hL h₃ hb hc' hF
      hκ ht.1 hξ.le hP (hcost L hL') (hm' L hL h₃ _ ht.1 ht.2))

end
end Conjectures.EdgePublic.FerroSingleDeficitEntropy


namespace Conjectures.EdgePublic.FerroSingleDeficitEntropy

open Filter Topology

theorem upper_pressure {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hβ : Tendsto β atTop atTop) (hh : Tendsto (fun l => β l / R l^2) atTop (𝓝 0)) :
    UpperPressure β := by
  intro b hb
  have hR := side_ratio hp hh
  have hl : ∀ F : ℝ, 1 < F → ∀ c : ℝ, 0 < c → c < 1 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ l in atTop, ∀ L : Fin 3 → ℕ,
        (∀ i, Sizing.m side β F l ≤ L i ∧ L i ≤ Sizing.m side β F l + 1) →
          boxTop b L (c * β l) ≤ neumannLog b (c*c) F + ε := by
    intro F hF c hc hc' ε hε
    have hf : 0 < F := by linarith
    have hm := Sizing.m_tendsto hβ hR hf
    have hr := Sizing.m_ratio hβ hR hf
    have hu := local_upper hm hp hβ hr hf hc hb (sub_pos.mpr hc')
      (by linarith : 1 - c < 1) hε (half_time hm hp hβ hr hf hc)
    rw [sub_sub_cancel] at hu
    exact hu.mono fun l h L hL => h L (fun i => (hL i).1) (fun i => (hL i).2)
  have hx := Sizing.upper_limit (U := fun l => Real.log (topZ (torus l) (β l) b))
    (V := boxTop b) hR hl (coarse_eventually hp hβ hR hb) hb
  intro x hx'
  filter_upwards [hx x hx'] with l h
  rw [Q_cube hp, show R l = (side l : ℝ) by simp [side,R]]
  exact h

end Conjectures.EdgePublic.FerroSingleDeficitEntropy
