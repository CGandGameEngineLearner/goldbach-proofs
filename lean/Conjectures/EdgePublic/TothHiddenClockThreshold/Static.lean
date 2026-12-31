import Conjectures.EdgePublic.TothHiddenClockThreshold.MarkLimits
namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783
theorem static_law : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal

let _ := hit
0 < η ∧ η ≤ 1 ∧ ∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

∀ f : (ℕ → ℝ) → ℝ, SymRankBasics.bl f → Measurable f →
  Tendsto (fun l => avg d l β (fun σ => f (ranks d l σ)))
    atTop (𝓝 (∫ θ, f (fun i => η * P θ i) ∂ν)))) := by
  classical
  intro d hd
  obtain ⟨b₀,hb₀,cut⟩ := Conjectures.EdgePublic.TothTorusCutoffError d hd
  obtain ⟨b₁,_,params⟩ := exists_window_params_spec hd
  refine ⟨max b₀ b₁,hb₀.trans_le (le_max_left _ _),?_⟩
  intro β hb X E tip touches Ω _ μ _ bells count hR hmeasure hpois quiet step π hπ hpath
    orbit hit free η _
  obtain ⟨hbβ,hpβ⟩ := max_le_iff.mp hb
  have hβ : 0 ≤ β := zero_le_one.trans (hb₀.le.trans hbβ)
  obtain ⟨B,hB,hcut⟩ := cut (β+1) (by linarith only [hbβ])
  obtain ⟨C,c,N,hC,_,_,hspec⟩ := params (M:=β+1) (by linarith only [hpβ])
  have hs : ∀ᶠ l in atTop, WindowParamsSpec d l hd β (β+1) C c :=
    (eventually_ge_atTop N).mono fun l hl => hspec l β hl hpβ (by linarith)
  have hη (l n : ℕ) (hn : 1 ≤ n) (hnV : n ≤ V d l) :
      |pLong d l n β - η| ≤ B * (Φ_fn d n + (n:ℝ) / V d l) :=
    (hcut β hbβ (by linarith) Ω μ bells hR hmeasure hpois π hπ hpath
      l n 1 0 hn hnV le_rfl (by omega)).1
  have hz := zInf.comp (volInf hd)
  have hz1 := hz.eventually (eventually_ge_atTop (1:ℝ))
  have hdec : Tendsto (fun l => (Z_fn (V d l : ℝ))^(-chi_exp d)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (chi_exp_pos hd)).comp hz
  have he : 0 < η := by
    have hbnd := ((hdec.const_mul (3^(d-2))).add (hdec.const_mul C)).const_mul B
    rw [mul_zero,mul_zero,add_zero,mul_zero] at hbnd
    obtain ⟨l, hsp, hZ, hu⟩ :=
      (hs.and (hz1.and (hbnd.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))))).exists
    have ht := (Usha409.clockEta hd hsp hZ hB (hη l)).trans_lt hu
    linarith only [hsp.heta_lo, (abs_lt.mp ht).2]
  have he' : η ≤ 1 := MeasureTheory.measureReal_le_one (μ:=μ) (s:={ω | free ω 0})
  refine ⟨he,he',?_⟩
  intro Θ _ ν _ U P hU hP hu hlaw hp f hf hmf
  have hr := hdec.const_mul ((12+3*C)*C + B*(3^(d-2)+C))
  rw [mul_zero] at hr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hs,hz1,hr.eventually (gt_mem_nhds hε)] with l hsp hZ ht
  have ha := Usha409.clockLarge hd hβ hC hsp hZ hB (hη l) f hf
  have hi := Usha409.stickAvg (k_param d l) hsp.hk_ge16 η he.le he'
    Θ ν U P hU hP hu hlaw hp f hf hmf
  rw [Real.dist_eq]
  refine (abs_sub_le _ (unifK (k_param d l)
    (fun π => f (fun i => η * ranksK (k_param d l) π i))) _).trans_lt ?_
  exact (add_le_add le_rfl hi).trans_lt
    ((le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 1 / Real.sqrt (V d l:ℝ))).trans_lt
      (ha.trans_lt ht))

end
end Hide801
