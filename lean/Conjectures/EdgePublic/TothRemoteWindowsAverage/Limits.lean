import Mathlib
import Conjectures.EdgePublic.TothConditionalHistoryPath
import Conjectures.EdgePublic.TothHistoryDecorrelation.Combine
import Conjectures.EdgePublic.TothHistoryDecorrelation.Variance
import Conjectures.EdgePublic.TothTimedInterchangeJoneWindow

/-! ## Late times, mass convergence and history multipliers -/

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel
open scoped Classical
noncomputable section
namespace Remote

abbrev SeqR := ℕ → ℝ
abbrev Test := (ℝ → SeqR) → ℝ
abbrev PermR (d l : ℕ) := Equiv.Perm (X d l)
abbrev D (d l : ℕ) : ℝ := (d:ℝ)*V d l
def JL (T : ℝ) (F : Test) : Prop :=
  (∀ p, |F p| ≤ 1) ∧
  (∀ p q (φ : ℝ ≃o ℝ) (u : ℝ), 0 ≤ u → φ 0 = 0 → φ T = T →
    (∀ s ∈ Set.Icc (0:ℝ) T, |φ s-s| ≤ u ∧ ∀ i, |p s i-q (φ s) i| ≤ u) →
    |F p-F q| ≤ u)
def late (b M : ℝ) (s : ℕ → ℝ) : Prop :=
  ∃ β : ℝ, b < β ∧ β < M ∧ Tendsto s atTop (𝓝 β)

structure Data (d l : ℕ) (W : Type) where
  N : W → ℕ
  e : W → ℕ → E d l
  t : W → ℕ → ℝ

namespace Data
variable {d l : ℕ} {W : Type} (A : Data d l W)
def num (w : W) (u : E d l) (B : Set ℝ) :=
  ((Finset.range (A.N w)).filter (fun k => A.e w k = u ∧ A.t w k ∈ B)).card
def perm (s : ℝ) (w : W) : PermR d l :=
  (((List.range (A.N w)).filter (fun j => decide (A.t w j ≤ s))).map
    (fun j => step d l (A.e w j))).reverse.prod
def now (s : ℝ) (w : W) : SeqR := ranks d l (A.perm s w)
abbrev hist (a : ℝ) : MeasurableSpace W := MeasurableSpace.comap
  (fun w => fun (u : E d l) (q : ℚ) => A.num w u (Set.Ioc 0 (min a (q:ℝ)))) inferInstance
def obs (s : ℝ) (F : Test) (w : W) := F (fun r => A.now (s+r/D d l) w)
def ordered (M : ℝ) : Prop := ∀ w k, k < A.N w → 0 < A.t w k ∧ A.t w k ≤ M ∧
  (∀ j, j < k → A.t w j < A.t w k)
structure Good [MeasurableSpace W] (ρ : Measure W) (M : ℝ) : Prop where
  ord : A.ordered M
  meas : ∀ u B, MeasurableSet B → Measurable (fun w => A.num w u B)
  law : ∀ (n : ℕ) (u : Fin n → E d l) (B : Fin n → Set ℝ) (k : Fin n → ℕ),
    (∀ i, MeasurableSet (B i) ∧ B i ⊆ Set.Ioc 0 M) →
    (∀ i j, i ≠ j → u i = u j → Disjoint (B i) (B j)) →
    (ρ {w | ∀ i, A.num w (u i) (B i) = k i}).toReal =
    ∏ i, let v := (volume (B i)).toReal; Real.exp (-v)*v^(k i)/((k i).factorial:ℝ)

def slot {K : ℕ} (s T : ℝ) (i : Fin K) : Set ℝ :=
  Set.Ioc (s+((i.val:ℝ)*T/K)/D d l) (s+(((i.val+1:ℕ):ℝ)*T/K)/D d l)
def grid (s T : ℝ) (K : ℕ) (w : W) (u : E d l) (i : Fin K) : ℕ :=
  A.num w u (slot (d:=d) (l:=l) s T i)
def marks {K : ℕ} (T : ℝ) (v : Finset (Fin K)) (i : Fin v.card) : ℝ :=
  (((v.orderEmbOfFin rfl i).val+1:ℕ):ℝ)*T/K
def code {K : ℕ} (v : Finset (Fin K)) (f : Fin v.card → E d l) (u : E d l) (j : Fin K) : ℕ :=
  (univ.filter (fun i => v.orderEmbOfFin rfl i = j ∧ f i = u)).card
def readWord {n : ℕ} (f : Fin n → E d l) (σ : PermR d l) : List SeqR :=
  List.ofFn (fun j : Fin (n+1) => ranks d l
    ((((List.finRange n).take j.val).map (fun i => step d l (f i))).reverse.prod*σ))
def see {n : ℕ} (F : Test) (t : Fin n → ℝ) (z : List SeqR) :=
  F (fun r => (z[(univ.filter (fun i => t i ≤ r)).card]?).getD 0)
end Data
end Remote
end
end

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5
open scoped Classical
noncomputable section
namespace Remote

open History726 Path765

variable {d l : ℕ} {b M : ℝ} {s a : ℕ → ℝ}

theorem rate_pos (hd : 3 ≤ d) (l : ℕ) : 0 < D d l := by
  have h : 0 < d := by omega
  have hv := V_pos d l
  unfold D
  positivity

theorem rate_inf (hd : 3 ≤ d) : Tendsto (D d) atTop atTop := by
  have hv : Tendsto (fun l => (V d l : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun l => show l ≤ V d l from
      (show l ≤ l+3 by omega).trans (Nat.le_self_pow (by omega : d ≠ 0) _)) tendsto_id
  exact hv.const_mul_atTop (by exact_mod_cast (show 0 < d by omega))

def Mixes (d : ℕ) (b M : ℝ) : Prop :=
  ∀ {s a : ℕ → ℝ}, late b M s → (∀ l, 0 ≤ a l ∧ a l < s l) →
    Tendsto (fun l => D d l * (s l - a l)) atTop atTop →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ l in atTop, ∀ g, bl g →
      err d l (a l) (s l) g (avg d l (s l) (fun σ => g (ranks d l σ))) ≤ δ^2

/-- Move the cut forward to a fixed number of expected rings before the endpoint.
    The conditional variance only increases, and the allowed horizon tends to infinity. -/
theorem mixing_base (hd : 3 ≤ d) : ∃ b : ℝ, 1 < b ∧ ∀ M, b < M → Mixes d b M := by
  obtain ⟨b,hb,h⟩ := earlyVar hd (var_approx hd)
  refine ⟨b,hb,?_⟩
  intro M hM s a hs ha hgap δ hδ
  obtain ⟨β,hbβ,hβM,hβ⟩ := hs
  obtain ⟨K,c,N,hK,hc,_,H⟩ := h M hM
  let R := Real.sqrt K / δ
  have hr : 0 < R := by unfold R; positivity
  have hcost : K / (1+R)^2 ≤ δ^2 := by
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    have eq : δ * R = Real.sqrt K := mul_div_cancel₀ _ hδ.ne'
    rw [← Real.sq_sqrt hK.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  have hz : Tendsto (fun l => Z_fn (V d l : ℝ)) atTop atTop :=
    tendsto_atTop.2 fun z => eventually_atTop.2 (exists_N_Z_fn_ge d hd z)
  have hcap : Tendsto (fun l => c * Z_fn (V d l : ℝ) ^ (chi_exp d / 3)) atTop atTop :=
    ((tendsto_rpow_atTop (div_pos (chi_exp_pos hd) (by norm_num))).comp hz).const_mul_atTop hc
  have hstart := hβ.sub ((rate_inf hd).const_div_atTop R)
  rw [sub_zero] at hstart
  filter_upwards [hstart.eventually (lt_mem_nhds hbβ), hβ.eventually (gt_mem_nhds hβM),
    hcap.eventually (eventually_ge_atTop R),hgap.eventually (eventually_ge_atTop R),
    eventually_ge_atTop N] with l hl hm hv hr0 hn g hg
  let t := s l - R / D d l
  have hD := rate_pos hd l
  have hta : a l ≤ t := by
    have h1 : R / D d l ≤ s l - a l := (div_le_iff₀ hD).mpr (hr0.trans_eq (mul_comm _ _))
    unfold t; linarith
  have hts : t ≤ s l := sub_le_self _ (by positivity)
  have eqv : D d l * (s l - t) = R := by
    rw [show s l - t = R / D d l from sub_sub_cancel .., mul_div_cancel₀ _ hD.ne']
  have h0 := err_mono (l:=l) hd (ha l).1 hta hts g (avg d l (s l) (fun σ => g (ranks d l σ)))
  rw [err_eq hd ((ha l).1.trans hta) hts, sub_self, zero_pow (by decide : 2 ≠ 0),add_zero] at h0
  have hv' := H l t (s l) hn hl.le hts hm.le
  change ∀ _ : D d l * (s l - t) ≤ _, ∀ g, bl g → _ ≤ K / (1+D d l * (s l - t))^2 at hv'
  rw [eqv] at hv'
  exact h0.trans ((hv' hv g hg).trans hcost)

structure Params (d : ℕ) (hd : 3 ≤ d) (M : ℝ) (s : ℕ → ℝ) : Prop where
  nonneg : ∀ᶠ l in atTop, 0 ≤ s l
  upper : ∀ᶠ l in atTop, s l ≤ M
  spec : ∃ P c, 0 < P ∧ 0 < c ∧ ∀ᶠ l in atTop, WindowParamsSpec d l hd (s l) M P c

theorem actual_short {hd : 3 ≤ d} (h : Params d hd M s) (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ l in atTop, ∃ u p, 1/8 ≤ u ∧ u ≤ 1 ∧ 0 ≤ p ∧ p ≤ 1 ∧ u = eta_L d l (s l) ∧
      ∀ G, observable G → avg d l (s l) (fun σ => |actual d l G n σ -
        ip u p G n [] (ranks d l σ)|) ≤ δ := by
  obtain ⟨P,c,hP,hc,hsp⟩ := h.spec
  have hz : Tendsto (fun l => pathCost P 1 * Z_fn (V d l : ℝ)^(-chi_exp d) *
      (1+(n:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((Win490.zZero d hd).const_mul (pathCost P 1)).mul_const (1+(n:ℝ))
  filter_upwards [h.nonneg, hsp, hz.eventually (gt_mem_nhds (pow_pos hδ 2))] with l ha sp hsmall
  let u := eta_L d l (s l)
  let p := lambda_ball d l (by omega) (R_ball_param l) (a_loc l) (s l)
  have he : 1/8 ≤ u := le_trans (by norm_num : (1:ℝ)/8 ≤ 1/4) sp.heta_lo
  have he0 : 0 ≤ u := le_trans (by norm_num) he
  have hp : 0 ≤ p := hc.le.trans sp.hlam_lo
  refine ⟨u,p,he,sp.heta_hi,hp,sp.hlam_hi,rfl,?_⟩
  intro G hG
  have h4 : avg d l (s l) (fun σ => Path765.diff d l u p G n σ ^ 2) ≤ 4 := by
    apply avg_le_const _ _ _ _ ha
    intro σ
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _)
      (Path765.diff_bound hd he0 sp.heta_hi hp sp.hlam_hi hG n σ) 2).trans (by norm_num)
  have heq := compare_step (@actual_compare) (@ideal_compare) (@initialBound)
    hd ha sp hP hc (show (0:ℝ)<1 by norm_num) he0 sp.heta_hi hp sp.hlam_hi hG n
    (by simp only [u,p,sub_self,abs_zero,add_zero]; exact
      (mul_nonneg zero_le_one (Real.rpow_nonneg (Z_fn_pos (Nat.cast_nonneg _)).le _))) h4
  have cs := avg_cs_sq d l ha (fun σ => |Path765.diff d l u p G n σ|) (fun _ => 1)
  simp only [mul_one, one_pow, sq_abs, avg_const] at cs
  exact le_of_sq_le_sq (cs.trans (heq.trans hsmall.le)) hδ.le

end Remote
end
end

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5
open scoped Classical
noncomputable section
namespace Remote

open TothCapstone TimedClock

structure LimitMass (d : ℕ) (b M : ℝ) (η : ℝ → ℝ) : Prop where
  bound : ∀ t, 0 ≤ η t ∧ η t ≤ 1
  approx : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ t, b ≤ t → t ≤ M → |eta_L d l t - η t| ≤ ε

variable {d : ℕ} {b M : ℝ} {η : ℝ → ℝ}

theorem LimitMass.track (hd : 3 ≤ d) (hb : 1 < b) (hb0 : β₀_Q5 d ≤ b)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hr : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ M)
    (hm : ∀ e s t, Measurable (clockCount bells e s t))
    (hp : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a t : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < t i ∧ t i ≤ M) →
      (∀ i j, i ≠ j → edge i = edge j → t i ≤ a j ∨ t j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (t i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(t i-a i)) * (t i-a i)^k i / (k i).factorial))
    (π : ℝ → Ω → Equiv.Perm (Lat d)) (hπ : ∀ t x, Measurable (fun ω => π t ω x))
    (hend : ∀ t, 0 ≤ t → t ≤ M → μ {ω | ¬ (∀ x y, π t ω x = y ↔
      byTime bells ω t x y)} = 0) :
    LimitMass d b M (fun t => (μ {ω | ∀ n : ℕ, 0 < n → (π t ω : Lat d → Lat d)^[n] 0 ≠ 0}).toReal) := by
  refine ⟨fun _ => ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩,?_⟩
  intro ε hε
  obtain ⟨L,_,N₁,H₁⟩ := Usha411.lambdaRate hd M
  obtain ⟨R,_,N₂,H₂⟩ := Usha411.etaWindow hd M
  have hsmall := (Win490.zZero d hd).const_mul (R+L)
  rw [mul_zero] at hsmall
  filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop N₂,
    hsmall.eventually (gt_mem_nhds hε)] with l h1 h2 h3 t ht hM
  have hcut (u : ℝ) (hu : u ≤ t) (ω : Ω) (x y : Lat d) :
      byTime (cut bells t) ω u x y ↔ byTime bells ω u x y := by
    constructor
    · rintro ⟨v,hv,h,hq⟩
      exact ⟨v,hv,(pathCut bells t ω x (v,y) (hv.trans hu)).mp h,
        fun e he r hr' hru => hq e he r (mem_filter.mpr ⟨hr',hru.trans hu⟩) hru⟩
    · rintro ⟨v,hv,h,hq⟩
      exact ⟨v,hv,(pathCut bells t ω x (v,y) (hv.trans hu)).mpr h,
        fun e he r hr' => hq e he r (mem_filter.mp hr').1⟩
  have hc (u : ℝ) (h0 : 0 ≤ u) (hu : u ≤ t) :
      μ {ω | ¬ (∀ x y, π u ω x = y ↔ byTime (cut bells t) ω u x y)} = 0 := by
    simp only [hcut u hu]
    exact hend u h0 (hu.trans hM)
  have ht1 := hb.trans_le ht
  have ht0 := hb0.trans ht
  have hv := H₁ l t h1 ht1 ht0 hM Ω μ (cut bells t)
    (fun e w v hv => ⟨(hr e w v (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩)
    (fun e x y => by change Measurable (clockCount (cut bells t) e x y); rw [cutCount]; apply hm)
    (by
      intro n e a z k hz he
      change (μ {ω | ∀ i, clockCount (cut bells t) (e i) (a i) (z i) ω = k i}).toReal = _
      simp only [cutCount, fun i => min_eq_right (hz i).2.2]
      exact hp n e a z k (fun i => ⟨(hz i).1,(hz i).2.1,(hz i).2.2.trans hM⟩) he)
    π hπ hc (⟨0,by omega⟩ : Fin d)
  refine (abs_sub_le _ (pLong d l (a_loc l) t) _).trans
    ((add_le_add (H₂ l t h2 ht1 ht0 hM) hv.2).trans ?_)
  rw [← add_mul]
  exact h3.le

theorem LimitMass.meas (h : LimitMass d b M η) {W : Type} [MeasurableSpace W]
    {u : W → ℝ} (hu : Measurable u) (hr : ∀ z, b ≤ u z ∧ u z ≤ M) :
    Measurable (fun z => η (u z)) := by
  have hc (l : ℕ) : Continuous (eta_L d l) := by
    apply continuous_iff_seqContinuous.mpr
    intro s t hs
    change Tendsto (fun n => eta_L d l (s n)) atTop (𝓝 (eta_L d l t))
    unfold eta_L pLong
    simp only [avg_eq_seqAvg]
    apply Win490.paramsSeqAvg _ _ _ _ hs
    intro n e
    split_ifs <;> norm_num
  refine measurable_of_tendsto_metrizable (fun l => (hc l).measurable.comp hu) ?_
  refine tendsto_pi_nhds.mpr fun z => Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.approx _ (half_pos hε)] with l hl
  rw [Real.dist_eq]
  exact (hl _ (hr z).1 (hr z).2).trans_lt (half_lt_self hε)

end Remote
end
end

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5
open scoped Classical
noncomputable section
namespace Remote

open RefreshPath

variable {d l : ℕ} {hd : 3 ≤ d} {b M : ℝ} {s : ℕ → ℝ} {η : ℝ → ℝ}
  {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {P : Θ → SeqR}

structure Stick (ν : Measure Θ) (P : Θ → SeqR) : Prop where
  meas : Measurable P
  reprU : ∃ U : Θ → SeqR, Measurable U ∧ (∀ θ i, 0 < U θ i ∧ U θ i < 1) ∧
    (∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) ∧
    (∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))

def pm (ν : Measure Θ) (P : Θ → SeqR) (u : ℝ) (g : SeqR → ℝ) :=
  ∫ θ, g (fun i => u * P θ i) ∂ν

theorem Stick.states (st : Stick ν P) : ∀ᵐ θ ∂ν, State (P θ) := by
  obtain ⟨_,_,ha,hb,hc⟩ := st.reprU
  exact initial_states ha hb hc

omit [IsProbabilityMeasure ν] in
theorem Stick.args (st : Stick ν P) (u : ℝ) : Measurable (fun θ i => u * P θ i) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).comp st.meas).const_mul _

theorem Stick.means {Y : Type} [MeasurableSpace Y] (st : Stick ν P) {u : Y → ℝ}
    (hu : Measurable u) {g : SeqR → ℝ} (hg : Measurable g) :
    Measurable (fun z => pm ν P (u z) g) := by
  have hm : Measurable (fun p : Y × Θ => g (fun i => u p.1 * P p.2 i)) :=
    hg.comp (Measurable.of_eval fun i => (hu.comp measurable_fst).mul
      (((measurable_pi_apply i).comp st.meas).comp measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable

theorem Stick.point (st : Stick ν P) {t B c : ℝ} (ht : 0 ≤ t)
    (sp : WindowParamsSpec d l hd t M B c) (g : SeqR → ℝ) (hg : bl g) :
    |avg d l t (fun σ => g (ranks d l σ)) - pm ν P (eta_L d l t) g| ≤
      (3 + 3 * B + 8) * (1 / Real.sqrt (k_param d l : ℝ)) := by
  obtain ⟨U,hU,hu,hA,hP⟩ := st.reprU
  let v := eta_L d l t
  have hv : 0 ≤ v := le_trans (by norm_num : (0:ℝ) ≤ 1/4) sp.heta_lo
  let f := fun x : SeqR => g (fun i => v * x i)
  have hk := sp.hk_ge16
  have ha := avg_at_a_sub_unifK_le hd ht sp g hg
  have hL : ∀ x y, State x → State y → |f x - f y| ≤ 1 * TothMixing.d1 x y := by
    intro x y hx hy
    rw [one_mul]
    apply hg.2
    intro i
    rw [← mul_sub, abs_mul, abs_of_nonneg hv]
    exact (mul_le_of_le_one_left (abs_nonneg _) sp.heta_hi).trans (Path765.coord_d hx hy i)
  have hz := Usha411.stickPath (k:=k_param d l) (by omega) hU st.meas hu hA hP f 1 zero_le_one
    (fun _ _ => hg.1 _) hL
  dsimp only at ha
  simp only [Usha411.stickSorted (show 0 < k_param d l by omega)] at ha
  refine (abs_sub_le _ (unifK (k_param d l) (f ∘ TothMixing.PN (k_param d l))) _).trans
    ((add_le_add ha hz).trans ?_)
  exact le_of_eq (by ring)

theorem Stick.point_all (st : Stick ν P) (h : Params d hd M s) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ g, bl g → |avg d l (s l) (fun σ => g (ranks d l σ)) -
      pm ν P (eta_L d l (s l)) g| ≤ ε := by
  obtain ⟨B,c,hB,_,hs⟩ := h.spec
  have hw := ((Win490.zZero d hd).const_mul B).const_mul (3 + 3*B + 8)
  rw [mul_zero,mul_zero] at hw
  filter_upwards [h.nonneg,hs,hw.eventually (gt_mem_nhds he)] with l hl sp e g hg
  exact (st.point hl sp g hg).trans ((mul_le_mul_of_nonneg_left sp.hinv_sqrt_k
    (by positivity : 0 ≤ 3+3*B+8)).trans e.le)

theorem Stick.pm_move (st : Stick ν P) (v u : ℝ) {g : SeqR → ℝ} (hg : bl g) (hm : Measurable g) :
    |pm ν P v g - pm ν P u g| ≤ |v-u| := by
  have hi (w : ℝ) : Integrable (fun θ => g (fun i => w * P θ i)) ν :=
    Integrable.of_bound (hm.comp (st.args w)).aestronglyMeasurable 1
      (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (hg.1 _))
  unfold pm
  rw [← integral_sub (hi v) (hi u), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=|v-u|) ?_).trans_eq (by simp)
  filter_upwards [st.states] with θ ht
  rw [Real.norm_eq_abs]
  refine hg.2 _ _ _ fun i => ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg (ht.2.1 i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (unit (state_mem ht) i)

theorem Stick.target (st : Stick ν P) (h : Params d hd M s) (hm : LimitMass d b M η)
    (hs : late b M s) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ g, bl g → Measurable g → |avg d l (s l) (fun σ => g (ranks d l σ)) -
      pm ν P (η (s l)) g| ≤ ε := by
  obtain ⟨_,h₀,_,hl⟩ := hs
  filter_upwards [st.point_all h _ (half_pos he), hm.approx _ (half_pos he),
    hl.eventually (lt_mem_nhds h₀),h.upper] with l ha hb hc ht g hg mg
  exact (abs_sub_le _ (pm ν P (eta_L d l (s l)) g) _).trans
    ((add_le_add (ha g hg) ((st.pm_move _ _ hg mg).trans (hb _ hc.le ht))).trans_eq (add_halves _))

end Remote
end
end

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5
open scoped Classical
noncomputable section
namespace Remote


variable {d : ℕ} {hd : 3 ≤ d} {M : ℝ} {s : ℕ → ℝ}
  {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {P : Θ → SeqR}

def deficit (m : ℕ) (u : ℝ) (x : SeqR) := |u - ∑ i ∈ range m, x i|

lemma deficit_le (m : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) {x : SeqR}
    (hx : RefreshPath.State x) : deficit m u x ≤ 1 := by
  have h0 : 0 ≤ ∑ i ∈ range m, x i := sum_nonneg fun i _ => hx.2.1 i
  have h1 := RefreshPath.sum_bound hx.2.1 hx.2.2 (range m)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def deficitTest (m : ℕ) (u : ℝ) (x : SeqR) := (1 / ((m:ℝ)+1)) * min (deficit m u x) 1

lemma deficit_bl (m : ℕ) (u : ℝ) : bl (deficitTest m u) := by
  constructor
  · intro x
    unfold deficitTest deficit
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 1/((m:ℝ)+1)) (min_le_right ..)).trans
      ((one_div_le_one_div_of_le zero_lt_one (show 1 ≤ (m:ℝ)+1 by simp)).trans_eq (by norm_num))
  intro x y r hr
  have hr0 := (abs_nonneg _).trans (hr 0)
  have he : |deficit m u x-deficit m u y| ≤ ((m:ℝ)+1)*r := by
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [sub_sub_sub_cancel_left, ← sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range m, r := sum_le_sum (fun i _ => (abs_sub_comm _ _).le.trans (hr i))
      _ ≤ _ := by simp only [sum_const,card_range,nsmul_eq_mul]; nlinarith
  have hh := (LipschitzWith.id.min_const (1:ℝ)).dist_le_mul (deficit m u x) (deficit m u y)
  have hi : |min (deficit m u x) 1 - min (deficit m u y) 1| ≤ |deficit m u x-deficit m u y| := by
    simpa [Real.dist_eq] using hh
  unfold deficitTest
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 1/((m:ℝ)+1))]
  refine (mul_le_mul_of_nonneg_left (hi.trans he) (by positivity : 0 ≤ 1/((m:ℝ)+1))).trans_eq ?_
  field_simp

lemma Stick.tail (st : Stick ν P) :
    Tendsto (fun m => ∫ θ, deficit m 1 (P θ) ∂ν) atTop (𝓝 0) := by
  rw [← integral_zero Θ ℝ (μ:=ν)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ ?_ ?_ ?_
  · intro m
    have h : Measurable (fun θ => deficit m 1 (P θ)) := by
      unfold deficit
      exact (measurable_const.sub (Finset.measurable_fun_sum _
        fun i _ => (measurable_pi_apply i).comp st.meas)).abs
    exact h.aestronglyMeasurable
  · exact integrable_const _
  · intro m
    filter_upwards [st.states] with θ hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ deficit m 1 (P θ) from abs_nonneg _)]
    exact deficit_le _ zero_le_one le_rfl hx
  · filter_upwards [st.states] with θ hx
    simpa only [deficit,sub_self,abs_zero] using (hx.2.2.tendsto_sum_nat.const_sub 1).abs

lemma Stick.scaled_tail (st : Stick ν P) (m : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    pm ν P u (deficitTest m u) = (1/((m:ℝ)+1)) * u * (∫ θ, deficit m 1 (P θ) ∂ν) := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [st.states] with θ hx
  have small : u * deficit m 1 (P θ) ≤ 1 :=
    (mul_le_of_le_one_left (abs_nonneg _) hu').trans (deficit_le _ zero_le_one le_rfl hx)
  have hscale : deficit m u (fun i => u * P θ i) = u * deficit m 1 (P θ) := by
    unfold deficit
    rw [← mul_sum, show u - u * ∑ i ∈ range m, P θ i = u * (1 - ∑ i ∈ range m, P θ i) by ring,
      abs_mul,abs_of_nonneg hu]
  change 1/((m:ℝ)+1) * min (deficit m u (fun i => u * P θ i)) 1 = _
  rw [hscale,min_eq_left small,mul_assoc]

lemma Stick.top (st : Stick ν P) (h : Params d hd M s) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ l in atTop,
      avg d l (s l) (fun σ => deficit m (eta_L d l (s l)) (ranks d l σ)) ≤ ε := by
  obtain ⟨_,_,_,_,hsp⟩ := h.spec
  filter_upwards [st.tail.eventually (gt_mem_nhds (half_pos he))] with m hm
  let a : ℝ := 1/((m:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [st.point_all h (a*(ε/2)) (by positivity), hsp] with l hl h₀
  let u := eta_L d l (s l)
  have hu : 0 ≤ u := le_trans (by norm_num : (0:ℝ) ≤ 1/4) h₀.heta_lo
  have hi := (abs_le.mp (hl _ (deficit_bl m u))).2
  have hj : (fun σ => deficitTest m u (ranks d l σ)) =
      (fun σ => a * deficit m u (ranks d l σ)) := by
    funext σ
    exact congrArg (a * ·) (min_eq_left (deficit_le m hu h₀.heta_hi (Path765.rank_state σ)))
  change avg d l (s l) (fun σ => deficitTest m u (ranks d l σ)) - pm ν P u (deficitTest m u) ≤ _ at hi
  rw [hj,avg_mul_const,st.scaled_tail m hu h₀.heta_hi] at hi
  have hupper := mul_le_mul_of_nonneg_left hm.le (mul_nonneg ha.le hu)
  have hupper' := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha.le h₀.heta_hi) (half_pos he).le
  apply le_of_mul_le_mul_left _ ha
  change a * avg d l (s l) (fun σ => deficit m u (ranks d l σ)) ≤ a * ε
  change a * _ - a * u * _ ≤ _ at hi
  linarith only [hi,hupper,hupper']

end Remote
end
end

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel SymRankBasics
open scoped Classical
noncomputable section
namespace Remote


variable {W : Type} {m : MeasurableSpace W} {H f : W → ℝ}

def Weight (m : MeasurableSpace W) (H : W → ℝ) : Prop :=
  @Measurable W ℝ m _ H ∧ ∀ w, |H w| ≤ 1

variable [mW : MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]

def ZeroTest (ρ : Measure W) (m : MeasurableSpace W) (H : W → ℝ) : Prop :=
  Weight m H ∧ (∫ w, H w ∂ρ) = 0

lemma int_bd {c : ℝ} (hf : Measurable f) (hb : ∀ w, |f w| ≤ c) : Integrable f ρ :=
  Integrable.of_bound hf.aestronglyMeasurable c (ae_of_all _ fun w =>
    (Real.norm_eq_abs _).trans_le (hb w))

lemma bd_int {c : ℝ} (hb : ∀ᵐ w ∂ρ, |f w| ≤ c) : |∫ w, f w ∂ρ| ≤ c := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=c) ?_).trans_eq (by simp)
  exact hb.mono fun w hw => (Real.norm_eq_abs _).trans_le hw

omit [IsProbabilityMeasure ρ] in
lemma Weight.times (h : Weight m H) (hm : m ≤ mW) (hi : Integrable f ρ) :
    Integrable (fun w => H w * f w) ρ :=
  hi.bdd_mul (h.1.mono hm le_rfl).aestronglyMeasurable
    (ae_of_all _ fun w => (Real.norm_eq_abs _).trans_le (h.2 w))

lemma Weight.int (h : Weight m H) (hm : m ≤ mW) : Integrable H ρ :=
  int_bd (h.1.mono hm le_rfl) h.2

omit [IsProbabilityMeasure ρ] in
lemma Weight.bound (h : Weight m H) (hi : Integrable f ρ) :
    |∫ w, H w * f w ∂ρ| ≤ ∫ w, |f w| ∂ρ := by
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) hi.abs (ae_of_all _ fun w => ?_))
  change |H w * f w| ≤ |f w|
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h.2 _)

lemma Weight.const_sub (h : Weight m H) (hm : m ≤ mW) (hi : Integrable f ρ) (c : ℝ) :
    (∫ w, H w * (f w - c) ∂ρ) = (∫ w, H w * f w ∂ρ) - (∫ w, H w ∂ρ)*c := by
  simp_rw [mul_sub]
  rw [integral_sub (h.times hm hi) ((h.int hm).mul_const _), integral_mul_const]

lemma dual_ce (hm : m ≤ mW) (hi : Integrable f ρ) {ε : ℝ}
    (h : ∀ H, Weight m H → |∫ w, H w*f w ∂ρ| ≤ ε) :
    (∫ w, |condExp m ρ f w| ∂ρ) ≤ ε := by
  let H := fun w => if 0 ≤ condExp m ρ f w then (1:ℝ) else -1
  have hw : Weight m H := by
    refine ⟨Measurable.ite (measurableSet_le measurable_const
      (stronglyMeasurable_condExp (m:=m) (μ:=ρ) (f:=f)).measurable) measurable_const measurable_const,?_⟩
    intro w; unfold H; split <;> norm_num
  have he := condExp_mul_of_stronglyMeasurable_left (m:=m) (f:=H) (g:=f)
    hw.1.stronglyMeasurable (hw.times hm hi) hi
  have eq (w) : |condExp m ρ f w| = (H * condExp m ρ f) w := by
    rw [Pi.mul_apply]
    unfold H
    split <;> rename_i ht
    · rw [abs_of_nonneg ht,one_mul]
    · rw [abs_of_neg (not_le.mp ht),neg_one_mul]
  simp_rw [eq]
  rw [← integral_congr_ae he,integral_condExp hm]
  exact (le_abs_self _).trans (h H hw)

lemma centered_ce (hm : m ≤ mW) (hi : Integrable f ρ) {ε : ℝ}
    (h : ∀ H, ZeroTest ρ m H → |∫ w, H w*f w ∂ρ| ≤ ε) :
    (∫ w, |condExp m ρ (fun v => f v - ∫ z, f z ∂ρ) w| ∂ρ) ≤ 2*ε := by
  apply dual_ce hm (hi.sub (integrable_const _))
  intro H hH
  let r := ∫ w, H w ∂ρ
  let G := fun w => (H w-r)/2
  have hr : |r| ≤ 1 := bd_int (ae_of_all _ hH.2)
  have hg : ZeroTest ρ m G := by
    refine ⟨⟨(hH.1.sub_const r).div_const _,?_⟩,?_⟩
    · intro w
      unfold G
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
      linarith only [hr,hH.2 w, abs_sub (H w) r]
    · unfold G
      rw [integral_div,integral_sub (hH.int hm) (integrable_const _)]
      simp [r]
  have heq : (∫ w, H w*(f w - ∫ z, f z ∂ρ) ∂ρ) = 2 * (∫ w, G w*f w ∂ρ) := by
    rw [hH.const_sub hm hi]
    have hrw : (fun w => H w * f w - r * f w) = (fun w => 2 * (G w * f w)) := by
      funext w; unfold G; ring
    change (∫ w, H w * f w ∂ρ) - r * (∫ z, f z ∂ρ) = _
    rw [← integral_const_mul r f, ← integral_sub (hH.times hm hi) (hi.const_mul r),
      hrw, integral_const_mul]
  simp only [Pi.sub_apply]
  rw [heq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (h _ hg) (by norm_num)

end Remote
end
end

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel SymRankBasics
open scoped Classical
noncomputable section
namespace Remote

open Path765
def unitBox : Set SeqR := Set.Icc 0 1

lemma box_compact : IsCompact unitBox := isCompact_Icc
lemma state_box {x : SeqR} (hx : RefreshPath.State x) : x ∈ unitBox :=
  ⟨hx.2.1,fun i => RefreshPath.unit (RefreshPath.state_mem hx) i⟩
lemma scaled_box {x : SeqR} (hx : RefreshPath.State x) {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) :
    (fun i => u * x i) ∈ unitBox :=
  ⟨fun i => mul_nonneg hu.1 (hx.2.1 i), fun i =>
    (mul_le_of_le_one_left (hx.2.1 i) hu.2).trans ((state_box hx).2 i)⟩

lemma prefix_modulus {g : SeqR → ℝ} (h : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ x ∈ unitBox, ∀ y ∈ unitBox, preD m x y ≤ 1 / ((m:ℝ)+1) → |g x-g y| ≤ ε := by
  by_contra! h0
  choose x hx y hy hb hg using h0
  obtain ⟨p,_,φ,hφ,ht⟩ := (box_compact.prod box_compact).tendsto_subseq
    (x:=fun m => (x m,y m)) (fun m => ⟨hx m,hy m⟩)
  have h1 : Tendsto (x ∘ φ) atTop (𝓝 p.1) := ht.fst_nhds
  have h2 : Tendsto (y ∘ φ) atTop (𝓝 p.2) := ht.snd_nhds
  have eq : p.1 = p.2 := by
    funext i
    have e : |p.1 i - p.2 i| ≤ 0 := by
      refine le_of_tendsto_of_tendsto
        (((tendsto_pi_nhds.mp h1) i).sub ((tendsto_pi_nhds.mp h2) i)).abs
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) ?_
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i)] with n hn
      exact (single_le_sum (f:=fun j => |x (φ n) j-y (φ n) j|) (fun _ _ => abs_nonneg _)
        (mem_range.mpr hn)).trans (hb _)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp e)
  have e := ge_of_tendsto (((h.continuousAt.tendsto.comp h1).sub
      (h.continuousAt.tendsto.comp h2)).abs) (Eventually.of_forall (fun n => (hg (φ n)).le))
  rw [eq,sub_self,abs_zero] at e
  exact hε.not_ge e

lemma pre_swap (m : ℕ) (z x y : SeqR) : preD m z x - preD m z y ≤ preD m x y := by
  unfold preD
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [abs_sub_comm (x i) (y i)]
  exact sub_le_iff_le_add'.mpr (abs_sub_le ..)

lemma cont_pre (m : ℕ) (x : SeqR) : Continuous (fun y => preD m y x) := by
  unfold preD
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).abs

/-- A finite-coordinate infimum of cones suffices on the whole product cube. -/
lemma bl_dense {g : SeqR → ℝ} (hc : Continuous g) (hb : ∀ x, |g x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ (L : ℝ) (f : SeqR → ℝ), 0 < L ∧ bl f ∧ Measurable f ∧
    ∀ x ∈ unitBox, |g x - L * f x| ≤ ε := by
  obtain ⟨m,hmod⟩ := prefix_modulus hc hε
  let A := 2 * ((m:ℝ)+1)
  let L := A * ((m:ℝ)+1)
  have ha : 0 < A := by unfold A; positivity
  have hl : 0 < L := by unfold L; positivity
  have hl1 : 1 ≤ L := by unfold L A; nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have hmin (x : SeqR) := box_compact.exists_isMinOn
    (show unitBox.Nonempty from ⟨0, le_rfl, fun _ => zero_le_one⟩)
    (hc.add ((cont_pre m x).const_mul A)).continuousOn
  choose z hz hm using hmin
  let u := fun x => g (z x) + A * preD m (z x) x
  have one (x y : SeqR) : u x - u y ≤ A * preD m x y := by
    have hmid : u x ≤ g (z y) + A * preD m (z y) x := hm x (hz y)
    exact (sub_le_sub hmid (le_refl (u y))).trans (by
      unfold u
      rw [add_sub_add_left_eq_sub, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (pre_swap m _ _ _) ha.le)
  have two (x y : SeqR) : |u x-u y| ≤ A * preD m x y := by
    have eq : preD m y x = preD m x y := sum_congr rfl fun _ _ => abs_sub_comm _ _
    exact abs_sub_le_iff.mpr ⟨one x y,(one y x).trans_eq (congrArg (A * ·) eq)⟩
  have cont : Continuous u := by
    refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff'.mpr fun δ hδ => ?_
    have hlim := ((cont_pre m x).const_mul A).continuousAt (x:=x)
    have heq : A * preD m x x = 0 := by simp [preD]
    have hh : Tendsto (fun y => A * preD m y x) (𝓝 x) (𝓝 0) := heq ▸ hlim.tendsto
    filter_upwards [hh.eventually (gt_mem_nhds hδ)] with y hy
    rw [Real.dist_eq]
    exact (two y x).trans_lt hy
  let f := fun x => min (u x) 1 / L
  have he (x) : -1 ≤ u x := (abs_le.mp (hb _)).1.trans (le_add_of_nonneg_right
    (mul_nonneg ha.le (preD_nonneg _ _ _)))
  refine ⟨L,f,hl,⟨?_,?_⟩,((cont.min continuous_const).div_const L).measurable,?_⟩
  · intro x
    unfold f
    rw [abs_div,abs_of_pos hl, div_le_iff₀ hl,one_mul]
    exact (abs_le.mpr ⟨le_min (he x) (by norm_num),min_le_right _ _⟩).trans hl1
  · intro x y r hr
    have hr0 := (abs_nonneg _).trans (hr 0)
    have hsum : preD m x y ≤ ((m:ℝ)+1)*r := by
      calc
        _ ≤ ∑ _i ∈ range m, r := sum_le_sum (fun i _ => hr i)
        _ ≤ _ := by simp only [sum_const, card_range, nsmul_eq_mul]; nlinarith
    have ht : |min (u x) 1 - min (u y) 1| ≤ |u x - u y| := by
      have hh := (LipschitzWith.id.min_const (1:ℝ)).dist_le_mul (u x) (u y)
      simpa [Real.dist_eq] using hh
    unfold f
    rw [← sub_div,abs_div,abs_of_pos hl,div_le_iff₀ hl]
    exact (ht.trans (two x y)).trans ((mul_le_mul_of_nonneg_left hsum ha.le).trans_eq (by
      unfold L; ring))
  · intro x hx
    have hu : u x ≤ g x := by
      have h : u x ≤ g x + A*preD m x x := hm x hx
      simpa [preD] using h
    unfold f
    rw [mul_div_cancel₀ _ hl.ne',min_eq_left (hu.trans (abs_le.mp (hb x)).2),
      abs_of_nonneg (sub_nonneg.mpr hu)]
    by_cases hs : preD m (z x) x ≤ 1 / ((m:ℝ)+1)
    · have h := hmod _ (hz x) _ hx hs
      have ha0 := mul_nonneg ha.le (preD_nonneg m (z x) x)
      unfold u
      linarith [(abs_le.mp h).1]
    · have hbig : 2 ≤ A * preD m (z x) x := by
        unfold A
        nlinarith only [(div_lt_iff₀ (by positivity : 0 < (m:ℝ)+1)).mp (not_le.mp hs)]
      unfold u
      linarith [(abs_le.mp (hb x)).2,(abs_le.mp (hb (z x))).1]

end Remote
end
end

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5
open scoped Classical
noncomputable section
namespace Remote

open History726

variable {d l : ℕ} {b M : ℝ} {s a : ℕ → ℝ} {η : ℝ → ℝ}
  {W : Type} [mW : MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
  {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν] {P : Θ → SeqR}

structure Bridge (ρ : Measure W) (A : Data d l W) (M : ℝ) : Prop where
  sub : ∀ t, A.hist t ≤ mW
  meas : ∀ t, ∀ g : PermR d l → ℝ, @Measurable W ℝ (A.hist t) _ (fun w => g (A.perm t w))
  marginal : ∀ t, 0 ≤ t → t ≤ M → ∀ g : PermR d l → ℝ, (∫ w, g (A.perm t w) ∂ρ) = avg d l t g
  next : ∀ a s, 0 ≤ a → a < s → s ≤ M → ∀ H, Weight (A.hist a) H → ∀ g : PermR d l → ℝ,
    (∫ w, H w * g (A.perm s w) ∂ρ) = ∫ w, H w * avg d l (s-a) (fun τ => g (τ * A.perm a w)) ∂ρ

variable {A : Data d l W} {H : W → ℝ}

lemma Bridge.int (h : Bridge ρ A M) (t : ℝ) (g : PermR d l → ℝ) :
    Integrable (fun w => g (A.perm t w)) ρ := by
  obtain ⟨σ,_,hi⟩ := exists_max_image (univ : Finset (PermR d l)) (fun σ => |g σ|) univ_nonempty
  exact int_bd ((h.meas t g).mono (h.sub t) le_rfl) (fun w => hi _ (mem_univ _))

lemma Bridge.error (h : Bridge ρ A M) {a t : ℝ} (ha : 0 ≤ a) (ht : a < t) (htM : t ≤ M)
    (hH : Weight (A.hist a) H) (g : SeqR → ℝ) (c : ℝ) :
    |∫ w, H w * (g (A.now t w)-c) ∂ρ| ^ 2 ≤ err d l a t g c := by
  let f := fun σ => g (ranks d l σ)
  let F := fun σ => avg d l (t-a) (fun τ => f (τ*σ)) - c
  have eq : (∫ w, H w * (g (A.now t w)-c) ∂ρ) = ∫ w, H w * F (A.perm a w) ∂ρ := by
    change (∫ w, H w * (f (A.perm t w) - c) ∂ρ) = _
    rw [h.next a t ha ht htM H hH (fun σ => f σ-c)]
    simp_rw [avg_sub,avg_const]
    rfl
  rw [eq]
  have habs := hH.bound (h.int a F)
  rw [h.marginal a ha (ht.le.trans htM) (fun σ => |F σ|)] at habs
  have cs := avg_cs_sq d l ha (fun σ => |F σ|) (fun _ => 1)
  simp only [mul_one,one_pow,avg_const,sq_abs] at cs
  exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans cs

lemma Bridge.zero_error (h : Bridge ρ A M) {a t : ℝ} (ha : 0 ≤ a) (ht : a < t) (htM : t ≤ M)
    (hH : ZeroTest ρ (A.hist a) H) (g : SeqR → ℝ) (c : ℝ) :
    |∫ w, H w * g (A.now t w) ∂ρ| ^ 2 ≤ err d l a t g c := by
  have h₁ := h.error ha ht htM hH.1 g c
  have h₂ : Integrable (fun w => g (A.now t w)) ρ := h.int t (fun σ => g (ranks d l σ))
  rwa [hH.1.const_sub (h.sub _) h₂ c,hH.2,zero_mul,sub_zero] at h₁

lemma Bridge.shift (h : Bridge ρ A M) {a t : ℝ} (ht : 0 ≤ t) (htM : t ≤ M)
    (hH : Weight (A.hist a) H) (g f : PermR d l → ℝ) (L : ℝ) :
    |(∫ w, H w * g (A.perm t w) ∂ρ) - L * (∫ w, H w * f (A.perm t w) ∂ρ)| ≤
      avg d l t (fun σ => |g σ - L*f σ|) := by
  have hi := hH.times (h.sub _) (h.int t g)
  have hj := hH.times (h.sub _) (h.int t f)
  rw [← integral_const_mul L, ← integral_sub hi (hj.const_mul _)]
  simp_rw [show ∀ w, H w*g (A.perm t w)-L*(H w*f (A.perm t w)) =
    H w*(g (A.perm t w)-L*f (A.perm t w)) by intro; ring]
  exact (hH.bound (h.int t (fun σ => g σ - L*f σ))).trans_eq
    (h.marginal t ht htM (fun σ => |g σ - L*f σ|))

lemma Bridge.cont_err (h : Bridge ρ A M) (st : Stick ν P) {a t u L δ : ℝ}
    (hu : 0 ≤ u ∧ u ≤ 1) (hH : Weight (A.hist a) H) {g f : SeqR → ℝ}
    (hc : Continuous g) (hb : ∀ x, |g x| ≤ 1) (hf : bl f) (mf : Measurable f)
    (hclose : ∀ x ∈ unitBox, |g x - L * f x| ≤ δ) :
    |(∫ w, H w * (g (A.now t w) - pm ν P u g) ∂ρ) -
      L * (∫ w, H w * (f (A.now t w) - pm ν P u f) ∂ρ)| ≤ δ + δ := by
  have hi (q : SeqR → ℝ) : Integrable (fun w => H w * (q (A.now t w)-pm ν P u q)) ρ :=
    hH.times (h.sub _) (h.int t (fun σ => q (ranks d l σ)-pm ν P u q))
  have hmean : |pm ν P u g - L * pm ν P u f| ≤ δ := by
    have h₁ : Integrable (fun θ => g (fun i => u * P θ i)) ν :=
      int_bd (hc.measurable.comp (st.args u)) (fun _ => hb _)
    have h₂ : Integrable (fun θ => f (fun i => u * P θ i)) ν :=
      int_bd (mf.comp (st.args u)) (fun _ => hf.1 _)
    unfold pm
    rw [← integral_const_mul L,← integral_sub h₁ (h₂.const_mul _)]
    apply bd_int
    filter_upwards [st.states] with θ hx
    exact hclose _ (scaled_box hx hu)
  rw [← integral_const_mul L,← integral_sub (hi g) ((hi f).const_mul _)]
  refine bd_int (ae_of_all _ fun w => ?_)
  rw [show H w * (g (A.now t w)-pm ν P u g) - L*(H w*(f (A.now t w)-pm ν P u f)) =
    H w*((g (A.now t w)-L*f (A.now t w))-(pm ν P u g-L*pm ν P u f)) by ring,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hH.2 _)).trans ((abs_sub _ _).trans
    (add_le_add (hclose _ (state_box (Path765.rank_state _))) hmean))

theorem continuous_limit {hd : 3 ≤ d} {A : ∀ l, Data d l W} (br : ∀ l, Bridge ρ (A l) M)
    (hmix : Mixes d b M) (hm : LimitMass d b M η) (st : Stick ν P)
    (par : Params d hd M s) (hs : late b M s) (ha : ∀ l, 0 ≤ a l ∧ a l < s l)
    (hgap : Tendsto (fun l => D d l*(s l-a l)) atTop atTop)
    (g : SeqR → ℝ) (hc : Continuous g) (hb : ∀ x, |g x| ≤ 1) :
    Tendsto (fun l => ∫ w, |condExp ((A l).hist (a l)) ρ
      (fun z => g ((A l).now (s l) z) - pm ν P (η (s l)) g) w| ∂ρ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨L,f,hL,hf,mf,hclose⟩ := bl_dense hc hb (show 0 < ε/8 by positivity)
  let δ := ε / 8 / L
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hmix hs ha hgap δ hδ,st.target par hm hs δ hδ,par.upper] with l he ht hM
  have hi : Integrable (fun z => g ((A l).now (s l) z) - pm ν P (η (s l)) g) ρ :=
    (br l).int _ (fun σ => g (ranks d l σ) - pm ν P (η (s l)) g)
  rw [Real.dist_eq, sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  refine lt_of_le_of_lt (dual_ce ((br l).sub (a l)) hi (ε:=ε/2) ?_) (half_lt_self hε)
  intro H hH
  have he' := (br l).error (ha l).1 (ha l).2 hM hH f (pm ν P (η (s l)) f)
  have hvar := he f hf
  rw [err_eq hd (ha l).1 (ha l).2.le,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at hvar
  rw [err_eq hd (ha l).1 (ha l).2.le] at he'
  have hbound := pow_le_pow_left₀ (abs_nonneg _) (ht f hf mf) 2
  rw [sq_abs] at hbound
  have he'' := le_of_sq_le_sq (he'.trans ((add_le_add hvar hbound).trans
    (show δ^2 + δ^2 ≤ (2*δ)^2 by nlinarith [sq_nonneg δ]))) (show 0 ≤ 2*δ by positivity)
  have hdif := (br l).cont_err (t:=s l) st (hm.bound (s l)) hH hc hb hf mf hclose
  refine (show ∀ x y : ℝ, |x| ≤ |x-y| + |y| by intro x y; simpa using abs_sub_le x y 0) _ (L * (∫ w, H w * (f ((A l).now (s l) w) - pm ν P (η (s l)) f) ∂ρ)) |>.trans ?_
  have hmulp : L * (2 * δ) = ε / 4 := by unfold δ; field_simp; ring
  rw [abs_mul, abs_of_pos hL]
  linarith only [hdif,mul_le_mul_of_nonneg_left he'' hL.le, hmulp]

end Remote
end
end
