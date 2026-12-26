import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

/-!
# Squared sampling with a moving evaluation point

Each cell is centered at its unperturbed shift. We average squared norms over
this interval and control any displacement in it by the total variation there.
The logarithmic prime mass of all cells covering a given point is bounded
using the first Mertens estimate from BinaryShiftShortMixedEnergy.
-/
noncomputable section
open Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace SASH
namespace SquareSample

private def leftEnd (L z h : ℝ) (p : ℕ) := z - Real.log p/L - h
private def rightEnd (L z h : ℝ) (p : ℕ) := z - Real.log p/L + h
private def cell (L z h : ℝ) (p : ℕ) :=
  Set.Ioc (leftEnd L z h p) (rightEnd L z h p)

set_option maxHeartbeats 2500000 in
private lemma overlap : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ L h : ℝ,
    0 < L → 1/L ≤ h → ∀ z t : ℝ,
    (∑ p ∈ (Nat.primesLE N).filter (fun p => t ∈ cell L z h p),
      Real.log p / (p:ℝ)) ≤ C * (h*L) := by
  obtain ⟨K,hK,hM⟩ := WeightedTorusJets.Mertens.prime_log_div_bounded_error
  refine ⟨2+2*K,by positivity,?_⟩
  intro N L h hl hh z t
  have h1 : 1 ≤ h*L := (div_le_iff₀ hl).mp hh
  have h0 : 0 ≤ h := (by positivity : 0 ≤ 1/L).trans hh
  let A := max 0 ((z-t-h)*L)
  let B := A + 2*(h*L)
  have ha : 0 ≤ A := le_max_left ..
  have hab : A ≤ B := by unfold B; linarith
  have hb : 0 ≤ B := ha.trans hab
  let P := fun u : ℝ => Nat.primesLE ⌊Real.exp u⌋₊
  have hP (u : ℝ) (p : ℕ) : p ∈ P u ↔ (p:ℝ) ≤ Real.exp u ∧ p.Prime := by
    rw [show p ∈ P u ↔ _ from Nat.mem_primesLE,Nat.le_floor_iff (Real.exp_pos _).le]
  have hsub : P A ⊆ P B := by
    intro p hp
    obtain ⟨hpA,hp⟩ := (hP _ _).mp hp
    exact (hP _ _).mpr ⟨hpA.trans (Real.exp_le_exp.mpr hab),hp⟩
  have hs : (Nat.primesLE N).filter (fun p => t ∈ cell L z h p) ⊆ P B \ P A := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
    have hp1 : (1:ℝ) < p := by exact_mod_cast hpr.one_lt
    rcases h with ⟨h1',h2⟩
    unfold leftEnd at h1'
    unfold rightEnd at h2
    have hpa : A < Real.log p := max_lt (Real.log_pos hp1) ((lt_div_iff₀ hl).mp (by linarith))
    have hpb : Real.log p ≤ B := by
      have hlp := (div_le_iff₀ hl).mp (show Real.log p/L ≤ z-t+h by linarith)
      have hb' : (z-t-h)*L ≤ A := le_max_right _ _
      unfold B
      linarith
    refine Finset.mem_sdiff.mpr ⟨(hP _ _).mpr ⟨(Real.log_le_iff_le_exp hp0).mp hpb,hpr⟩,?_⟩
    intro hpa'
    exact hpa.not_ge ((Real.log_le_iff_le_exp hp0).mpr ((hP _ _).mp hpa').1)
  have hsum (u : ℝ) (hu : 0 ≤ u) :
      |(∑ p ∈ P u, Real.log p / p) - u| ≤ K := by
    have hv := hM (Real.exp u) (Real.one_le_exp_iff.mpr hu)
    rw [Real.log_exp] at hv
    exact hv
  refine (sum_le_sum_of_subset_of_nonneg hs (fun p hp _ =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast
      ((hP _ _).mp (Finset.mem_sdiff.mp hp).1).2.pos)) (by positivity))).trans ?_
  rw [sum_sdiff_eq_sub hsub]
  have hKa := (abs_le.mp (hsum A ha)).1
  have hKb := (abs_le.mp (hsum B hb)).2
  have hEq : B = A + 2*(h*L) := rfl
  linarith only [hKa, hKb, hEq, mul_le_mul_of_nonneg_left h1 hK.le]

set_option maxHeartbeats 2500000 in
private lemma variation {F : ℝ → ℂ} (hf : Differentiable ℝ F) (hd : Continuous (deriv F))
    {a b x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    ‖F x‖^2 ≤ ‖F y‖^2 + 2 * (∫ t in a..b, ‖F t‖ * ‖deriv F t‖) := by
  let G := fun t => 2 * ⟪F t,deriv F t⟫
  let g := fun t => ‖F t‖ * ‖deriv F t‖
  have hG : Continuous G := continuous_const.mul (hf.continuous.inner hd)
  have hg : Continuous g := hf.continuous.norm.mul hd.norm
  have dG (t : ℝ) : HasDerivAt (fun u => ‖F u‖^2) (G t) t := (hf t).hasDerivAt.norm_sq
  have bound (s t : ℝ) (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
      |‖F t‖^2 - ‖F s‖^2| ≤ 2 * (∫ u in a..b, g u) := by
    have h1 : (∫ u in s..t, G u) = ‖F t‖^2 - ‖F s‖^2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => dG u)
        (hG.intervalIntegrable s t)
    rw [← h1,← Real.norm_eq_abs]
    have h2 := intervalIntegral.norm_integral_le_integral_norm (f := G) (μ := volume) hst
    refine h2.trans ?_
    rw [← intervalIntegral.integral_const_mul]
    have h3 : Continuous (fun u => 2 * g u) := continuous_const.mul hg
    refine (intervalIntegral.integral_mono_on hst (hG.norm.intervalIntegrable _ _)
      (h3.intervalIntegrable _ _) ?_).trans ?_
    · intro u _
      unfold G g
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
    · exact intervalIntegral.integral_mono_interval hs.1 hst ht.2
        (Filter.Eventually.of_forall (fun u => by change 0 ≤ 2*g u; unfold g; positivity))
        (h3.intervalIntegrable _ _)
  change ‖F x‖^2 ≤ ‖F y‖^2 + 2 * (∫ u in a..b, g u)
  rcases le_total x y with h|h
  · linarith only [(abs_le.mp (bound x y hx hy h)).1]
  · linarith only [(abs_le.mp (bound y x hy hx h)).2]

set_option maxHeartbeats 2500000 in
private lemma average {F : ℝ → ℂ} (hf : Differentiable ℝ F) (hd : Continuous (deriv F))
    {a b x h : ℝ} (hx : x ∈ Set.Icc a b) (hw : b-a = 2*h) :
    2*h * ‖F x‖^2 ≤ ∫ t in a..b, (‖F t‖^2 + 4*h * (‖F t‖ * ‖deriv F t‖)) := by
  let g := fun t => ‖F t‖ * ‖deriv F t‖
  let D := ∫ t in a..b, g t
  have hc : Continuous (fun t => ‖F t‖^2) := hf.continuous.norm.pow 2
  have hg : Continuous g := hf.continuous.norm.mul hd.norm
  have hh : Continuous (fun t => 4*h*g t) := continuous_const.mul hg
  have hR : Continuous (fun t => ‖F t‖^2 + 2*D) := hc.add continuous_const
  have hi := intervalIntegral.integral_mono_on (μ := volume) (hx.1.trans hx.2)
    (intervalIntegrable_const (c := ‖F x‖^2)) (hR.intervalIntegrable _ _)
    (fun _ ht => variation hf hd hx ht)
  rw [intervalIntegral.integral_const,smul_eq_mul,hw,
    intervalIntegral.integral_add (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,hw] at hi
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hh.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  exact hi.trans_eq (by unfold D; ring)

set_option maxHeartbeats 2500000 in
private theorem cell_subset {N p : ℕ} (hl : 1 ≤ Real.log N) (hp : p ∈ Nat.primesLE N)
    {h : ℝ} (hh : h ≤ 1/2) (z : ℝ) :
    cell (Real.log N) z h p ⊆ Set.Ioc (z-2) (z+1) := by
  obtain ⟨hpN,hp⟩ := Nat.mem_primesLE.mp hp
  have hl0 : 0 < Real.log N := by linarith
  have hp0 : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  have h0 := div_nonneg (Real.log_nonneg hp0) hl0.le
  have h1 : Real.log p / Real.log N ≤ 1 := (div_le_one hl0).mpr
    (Real.log_le_log (by linarith) (Nat.cast_le.mpr hpN))
  unfold cell leftEnd rightEnd
  exact Set.Ioc_subset_Ioc (by linarith) (by linarith)

set_option maxHeartbeats 2500000 in
private lemma cell_integrals (N : ℕ) (hl : 1 ≤ Real.log N) (z : ℝ)
    {h : ℝ} (hh : h ≤ 1/2) (h0 : 0 < h) {M : ℝ}
    (hM : ∀ t : ℝ, (∑ p ∈ (Nat.primesLE N).filter
      (fun p => t ∈ cell (Real.log N) z h p), Real.log p / (p:ℝ)) ≤ M)
    {g : ℝ → ℝ} (hc : Continuous g) (hg : ∀ t, 0 ≤ g t) :
    (∑ p ∈ Nat.primesLE N, Real.log p / p *
      (∫ t in leftEnd (Real.log N) z h p..rightEnd (Real.log N) z h p, g t)) ≤
      M * (∫ t in (z-2)..(z+1), g t) := by
  let J := Set.Ioc (z-2) (z+1)
  let f := fun (p : ℕ) =>
    (cell (Real.log N) z h p).indicator (fun t : ℝ => Real.log p / p * g t)
  have hInt : Integrable g (volume.restrict J) := hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi (p : ℕ) (_ : p ∈ Nat.primesLE N) : Integrable (f p) (volume.restrict J) :=
    (hInt.const_mul _).indicator measurableSet_Ioc
  have hf (t : ℝ) : (∑ p ∈ Nat.primesLE N, f p t) ≤ M * g t := by
    have ho := mul_le_mul_of_nonneg_right (hM t) (hg t)
    rw [sum_mul,sum_filter] at ho
    simpa only [f,Set.indicator_apply] using ho
  calc
    _ = ∑ p ∈ Nat.primesLE N, ∫ t in J, f p t := by
      apply sum_congr rfl
      intro p hp
      have hp' : leftEnd (Real.log N) z h p ≤ rightEnd (Real.log N) z h p := by
        unfold leftEnd rightEnd
        linarith
      unfold f
      rw [setIntegral_indicator (show MeasurableSet (cell (Real.log N) z h p) from measurableSet_Ioc),
        Set.inter_eq_right.mpr (cell_subset hl hp hh z),integral_const_mul,
        intervalIntegral.integral_of_le hp']
      rfl
    _ = ∫ t in J, ∑ p ∈ Nat.primesLE N, f p t := (integral_finsetSum _ hi).symm
    _ ≤ ∫ t in J, M * g t := integral_mono
      (integrable_finsetSum _ hi) (hInt.const_mul _) hf
    _ = _ := by
      rw [integral_const_mul,intervalIntegral.integral_of_le (by linarith : z-2 ≤ z+1)]

end SquareSample
open SquareSample

set_option maxHeartbeats 2500000 in
theorem sample_square :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ Real.log N → ∀ h : ℝ,
      1/Real.log N ≤ h → h ≤ 1/2 → ∀ (z : ℝ) (a : ℕ → ℝ),
      (∀ p ∈ Nat.primesLE N, |a p - z| ≤ h) →
      ∀ F : ℝ → ℂ, Differentiable ℝ F → Continuous (deriv F) →
      (∑ p ∈ Nat.primesLE N, Real.log p / p / Real.log N *
        ‖F (a p - Real.log p / Real.log N)‖^2) ≤
      C * ((∫ t in (z-2)..(z+1), ‖F t‖^2) +
        h * (∫ t in (z-2)..(z+1), ‖F t‖ * ‖deriv F t‖)) := by
  obtain ⟨K,hK,hM⟩ := overlap
  refine ⟨2*K,by positivity,?_⟩
  intro N hl h hh hh' z a ha F hf hd
  have hl0 : 0 < Real.log N := by linarith
  have h0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  let f := fun t => ‖F t‖^2
  let g := fun t => ‖F t‖ * ‖deriv F t‖
  have hc : Continuous f := hf.continuous.norm.pow 2
  have hg : Continuous g := hf.continuous.norm.mul hd.norm
  have hc' : Continuous (fun t => 4*h*g t) := continuous_const.mul hg
  have hsum := cell_integrals N hl z hh' h0 (hM N (Real.log N) h hl0 hh z)
    (show Continuous (fun t => f t + 4*h*g t) from hc.add hc') (by
      intro t
      unfold f g
      positivity)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable (z-2) (z+1))
      (hc'.intervalIntegrable _ _),intervalIntegral.integral_const_mul] at hsum
  apply le_of_mul_le_mul_left _ (show 0 < 2*h*Real.log N by positivity)
  rw [mul_sum]
  refine le_trans (b := ∑ p ∈ Nat.primesLE N, Real.log p / p *
    (∫ t in leftEnd (Real.log N) z h p..rightEnd (Real.log N) z h p, (f t + 4*h*g t))) ?_
    (hsum.trans ?_)
  · apply sum_le_sum
    intro p hp
    have hpos : 0 ≤ Real.log p / (p:ℝ) := div_nonneg
      (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos)) (by positivity)
    have hmem : a p - Real.log p / Real.log N ∈
        Set.Icc (leftEnd (Real.log N) z h p) (rightEnd (Real.log N) z h p) := by
      obtain ⟨ha1,ha2⟩ := abs_le.mp (ha p hp)
      unfold leftEnd rightEnd
      constructor <;> linarith
    have hw : rightEnd (Real.log N) z h p - leftEnd (Real.log N) z h p = 2*h := by
      unfold leftEnd rightEnd
      ring
    refine le_trans (b := Real.log p / p *
      (2*h*‖F (a p - Real.log p / Real.log N)‖^2)) ?_
      (mul_le_mul_of_nonneg_left (average hf hd hmem hw) hpos)
    exact le_of_eq (by field_simp)
  · have hi : 0 ≤ ∫ t in (z-2)..(z+1), f t :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => sq_nonneg _)
    change _ ≤ 2*h*Real.log N * (2*K * ((∫ t in (z-2)..(z+1), f t) +
      h * ∫ t in (z-2)..(z+1), g t))
    linarith only [mul_nonneg (show 0 ≤ K*h*Real.log N by positivity) hi]

end SASH
