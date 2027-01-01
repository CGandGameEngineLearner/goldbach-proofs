import Conjectures.EdgePublic.FerroTrueOrbitDensity.Basic
import Conjectures.EdgePublic.FerroTrueOrbitDensity.Stationary
import Conjectures.EdgePublic.FerroTrueOrbitDensity.GlobalTilt
import Conjectures.EdgePublic.FerroTrueOrbitDensity.Comparison

noncomputable section

namespace FTOD

open Filter
open scoped Classical Topology

/-- On the central part of the field, trade one power of the spin for the
long-site fraction and one for the magnetization cutoff. -/
private theorem moment_point {m δ : ℝ} (hm : 0 ≤ m) (hd : 0 < δ)
    (q : ℕ) {z P U : ℝ} (hz : |z| ≤ 1/2) (hp : 0 ≤ P) (hu : |z| ≤ P/2 + |U|) :
    z^(2*q+2) ≤ (m+δ)/2 * (P * z^(2*q)) + δ + U^2/δ +
      (if m+δ < |z| then 1 else 0) := by
  have hz1 : |z| ≤ 1 := hz.trans (by norm_num)
  have hqn := (even_two_mul q).pow_nonneg z
  have hql : z^(2*q) ≤ 1 := by
    rw [← abs_of_nonneg hqn, abs_pow]
    exact pow_le_one₀ (abs_nonneg z) hz1
  have hu' : |U| ≤ δ + U^2/δ := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hd]
    nlinarith only [sq_nonneg (|U| - δ), sq_abs U, mul_nonneg (abs_nonneg U) hd.le]
  rw [pow_add, ← sq_abs]
  split
  · have htop : z^(2*q) * |z|^2 ≤ 1 :=
      (mul_le_of_le_one_right hqn (pow_le_one₀ (abs_nonneg z) hz1)).trans hql
    exact htop.trans (le_add_of_nonneg_left (by positivity))
  · rename_i h
    have hmid : |z|^2 ≤ (m+δ)/2 * P + |U| := by
      calc
        _ = |z| * |z| := sq _
        _ ≤ |z| * (P/2 + |U|) := mul_le_mul_of_nonneg_left hu (abs_nonneg _)
        _ = |z| * (P/2) + |z| * |U| := mul_add _ _ _
        _ ≤ (m+δ) * (P/2) + |U| :=
          (add_le_add (mul_le_mul_of_nonneg_right (le_of_not_gt h) (by positivity))
            (mul_le_of_le_one_left (abs_nonneg _) hz1))
        _ = _ := by ring
    calc
      _ ≤ z^(2*q) * ((m+δ)/2 * P + |U|) := mul_le_mul_of_nonneg_left hmid hqn
      _ = (m+δ)/2 * (P * z^(2*q)) + z^(2*q) * |U| := by ring
      _ ≤ (m+δ)/2 * (P * z^(2*q)) + (δ + U^2/δ) :=
        (add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) hql).trans hu'))
      _ = _ := by ring

theorem moment_finite {A : Type} [Fintype A] {m δ : ℝ} (hm : 0 ≤ m) (hd : 0 < δ)
    (q : ℕ) (W z P U : A → ℝ)
    (hw : ∀ x, 0 ≤ W x) (hs : ∑ x, W x = 1)
    (hz : ∀ x, |z x| ≤ 1/2) (hp : ∀ x, 0 ≤ P x)
    (hu : ∀ x, |z x| ≤ P x / 2 + |U x|) :
    (∑ x, W x * z x ^ (2*q+2)) ≤
      (m+δ)/2 * (∑ x, W x * (P x * z x ^ (2*q))) + δ +
      (∑ x, W x * U x ^ 2) / δ + (∑ x, W x * (if m+δ < |z x| then 1 else 0)) := by
  calc
    _ ≤ ∑ x, W x * ((m+δ)/2 * (P x * z x ^ (2*q)) + δ + U x ^ 2 / δ +
          (if m+δ < |z x| then 1 else 0)) :=
      Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (moment_point hm hd q (hz x) (hp x) (hu x)) (hw x)
    _ = (m+δ)/2 * (∑ x, W x * (P x * z x ^ (2*q))) + (∑ x, W x) * δ +
        (∑ x, W x * U x ^ 2) / δ + (∑ x, W x * (if m+δ < |z x| then 1 else 0)) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [hs, one_mul]

/-- A sequence of finite probability spaces for just one moment order.
No coupling of spaces across indices or across orders is required. -/
structure MomentData (m p : ℝ) (q : ℕ) {A : ℕ → Type} [∀ n, Fintype (A n)]
    (W z P U : ∀ n, A n → ℝ) : Prop where
  weight_nonneg : ∀ n x, 0 ≤ W n x
  weight_sum : ∀ n, ∑ x, W n x = 1
  spin_bound : ∀ n x, |z n x| ≤ 1/2
  long_nonneg : ∀ n x, 0 ≤ P n x
  split_bound : ∀ n x, |z n x| ≤ P n x / 2 + |U n x|
  short : Tendsto (fun n => ∑ x, W n x * U n x ^ 2) atTop (𝓝 0)
  tail : ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
    ∑ x, W n x * (if m+δ < |z n x| then 1 else 0)) atTop (𝓝 0)
  spin : Tendsto (fun n => ∑ x, W n x * z n x ^ (2*q+2)) atTop
    (𝓝 (m^(2*q+2)/(2*(q:ℝ)+3)))
  mixed : Tendsto (fun n => ∑ x, W n x * (P n x * z n x ^ (2*q))) atTop
    (𝓝 (p * m^(2*q)/(2*(q:ℝ)+1)))

def MomentApprox (m p : ℝ) (q : ℕ) : Prop :=
  ∃ (A : ℕ → Type) (I : ∀ n, Fintype (A n)) (W z P U : ∀ n, A n → ℝ),
    @MomentData m p q A I W z P U

theorem MomentApprox.bound {m p : ℝ} {q : ℕ} (h : MomentApprox m p q) (hm : 0 ≤ m) :
    m^(2*q+2)/(2*(q:ℝ)+3) ≤ m/2 * (p * m^(2*q)/(2*(q:ℝ)+1)) := by
  obtain ⟨A, I, W, z, P, U, hd⟩ := h
  let L := p * m^(2*q)/(2*(q:ℝ)+1)
  have aux (δ : ℝ) (hδ : 0 < δ) :
      m^(2*q+2)/(2*(q:ℝ)+3) ≤ (m+δ)/2 * L + δ := by
    have ht := (((hd.mixed.const_mul ((m+δ)/2)).add_const δ).add
      (hd.short.div_const δ)).add (hd.tail δ hδ)
    have he := le_of_tendsto_of_tendsto' hd.spin ht fun n =>
      moment_finite hm hδ q (W n) (z n) (P n) (U n)
        (hd.weight_nonneg n) (hd.weight_sum n) (hd.spin_bound n)
        (hd.long_nonneg n) (hd.split_bound n)
    simpa only [zero_div, add_zero, L] using he
  have ht : Tendsto (fun δ : ℝ => (m+δ)/2 * L + δ)
      (𝓝[>] 0) (𝓝 (m/2 * L)) := by
    have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero] using
      (((hid.const_add m).div_const 2).mul_const L).add hid
  exact ge_of_tendsto ht (show ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    m^(2*q+2)/(2*(q:ℝ)+3) ≤ (m+δ)/2 * L + δ from
    mem_of_superset self_mem_nhdsWithin (fun δ hδ => aux δ hδ))

theorem MomentApprox.zero_nonneg {m p : ℝ} (h : MomentApprox m p 0) : 0 ≤ p := by
  obtain ⟨A, I, W, z, P, U, hd⟩ := h
  have he : 0 ≤ p * m^(2*(0:ℕ))/(2*((0:ℕ):ℝ)+1) :=
    ge_of_tendsto' hd.mixed fun n => Finset.sum_nonneg fun x _ =>
      mul_nonneg (hd.weight_nonneg n x)
        (mul_nonneg (hd.long_nonneg n x) ((even_two_mul (0:ℕ)).pow_nonneg _))
  simpa using he

theorem moment_lower_scalar {m p : ℝ} (hp : 0 ≤ p)
    (h : 0 < m → ∀ q : ℕ,
      m^(2*q+2)/(2*(q:ℝ)+3) ≤ m/2 * (p * m^(2*q)/(2*(q:ℝ)+1))) :
    2*m ≤ p := by
  by_cases hm : 0 < m
  · have hr (q : ℕ) : 2*m * (2*(q:ℝ)+1) ≤ p * (2*(q:ℝ)+3) := by
      have he := h hm q
      rw [pow_add, ← mul_div_assoc] at he
      have hf := (div_le_div_iff₀ (by positivity) (by positivity)).mp he
      refine le_of_mul_le_mul_left ?_
        (show 0 < m^(2*q) * m / 2 by positivity)
      convert hf using 1 <;> ring
    by_contra! hlt
    have hpos : 0 < 2*(2*m-p) := by linarith
    obtain ⟨q, hq⟩ := exists_nat_gt ((3*p-2*m)/(2*(2*m-p)))
    linarith only [(div_lt_iff₀ hpos).mp hq, hr q]
  · linarith

/-- Each order uses its own finite approximations. -/
theorem moment_lower {m p : ℝ} (h : ∀ q : ℕ, MomentApprox m p q) : 2*m ≤ p :=
  moment_lower_scalar (h 0).zero_nonneg fun hm q => (h q).bound hm.le

end FTOD

end

noncomputable section

namespace FTOD
open Filter MeasureTheory
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {β m : ℝ}

theorem exp_tail (l R k : ℕ) (hb : 0 < β) (t a b : ℝ) (ha : 0 < a)
    (hmg : localMGF l β a R k ≤ Real.exp ((a*t-b) * side R ^ 3)) :
    av l β (fun σ => if t < localCount l R k σ / side R ^ 3 then 1 else 0) ≤
      Real.exp (-b * side R ^ 3) := by
  have hp : 0 < side R ^ 3 := pow_pos (side_pos R) _
  let test (σ : Equiv.Perm (X l)) : ℝ :=
    if t < localCount l R k σ / side R ^ 3 then 1 else 0
  have hpt (σ) : Real.exp (a*t*side R^3) * test σ ≤ Real.exp (a * localCount l R k σ) := by
    unfold test
    split
    · rename_i ht
      rw [mul_one, Real.exp_le_exp, mul_assoc]
      exact (mul_lt_mul_of_pos_left ((lt_div_iff₀ hp).mp ht) ha).le
    · rw [mul_zero]
      exact (Real.exp_pos _).le
  have hi := av_mono hb hpt
  rw [av_mul] at hi
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (a*t*side R^3))).mp
  rw [← Real.exp_add, show a*t*side R^3 + -b*side R^3 = (a*t-b)*side R^3 by ring]
  exact hi.trans hmg

theorem tail_of_cut (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    (hb : 0 < β) (hg : Mag β m) (hm : ∀ x y, MeasurableSet {ω | π ω x = y})
    (hc : Cyl μ π β) (cut : CutComparison β) : WindowTail μ π m := by
  intro ε he
  obtain ⟨k,a,b,ha,hb',h⟩ := local_growth hb hg cut he
  refine ⟨k,b,hb',?_⟩
  filter_upwards [h] with R hR
  let P (g : (Fin 3 → Fin (R+1)) → Prop) :=
    2*m+ε < (∑ i, if g i then (1:ℝ) else 0) / side R ^ 3
  have ht := tendsto_alive_window μ π hb hm hc (Cub R) k P
  simp only [avg, zero_add]
  exact le_of_tendsto ht (hR.mono fun l hl => exp_tail l R k hb _ a b ha hl)

def MomentFamily (μ : Measure Ω) (π : Ω → Equiv.Perm Z) (m : ℝ) : Prop :=
  ∀ k q : ℕ, MomentApprox m (μ {ω | Alive (π ω) 0 k}).toReal q

theorem from_moments (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    (hb : 0 < β) (hg : Mag β m) (hm : ∀ x y, MeasurableSet {ω | π ω x = y})
    (hc : Cyl μ π β) (cut : CutComparison β) (hmo : MomentFamily μ π m) :
    Density μ π m := by
  refine density_of_tail μ π hb hg hm hc ?_ (tail_of_cut μ π hb hg hm hc cut)
  exact ge_of_tendsto' (tendsto_esc_window μ π hm (fun _ : Unit => 0) (fun t => t ()))
    fun k => moment_lower (hmo k)

end FTOD

end

noncomputable section

namespace FTOD
open MeasureTheory Filter
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {β m : ℝ}

theorem head_period (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) :
    ((List.range (V l + 1)).filter
      (fun j => decide (0 < j ∧ (σ^j) x = x))).headD 0 = Function.minimalPeriod σ x := by
  rw [← volume_card l]
  exact FSM.period σ x

theorem raw_weight (l : ℕ) (h : ℝ) (σ : Equiv.Perm (X l)) :
    (let len := fun x => ((List.range (V l + 1)).filter
      (fun j => decide (0 < j ∧ (σ^j) x = x))).headD 0
     ∏ x, (2 * Real.cosh (h * (len x : ℝ) / 2)) ^ ((1 : ℝ) / len x)) = weight h σ := by
  simp only [head_period, weight]

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    (hb : 0 < β) (hg : Mag β m)
    (hm : ∀ x y, MeasurableSet {ω | π ω x = y}) (hc : Cyl μ π β)

include hb hg hm hc in
theorem local_tail : WindowTail μ π m :=
  tail_of_cut μ π hb hg hm hc (cut_comparison hb)

include hb hg hm hc in
theorem orbit_upper_ae :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, avg (occ π ω) R 0 ≤ 2 * m + ε :=
  esc_ae_upper μ π hm (local_tail μ π hb hg hm hc)

include hb hg hm hc in
theorem density_iff :
    Density μ π m ↔ 2*m ≤ (μ {ω | Esc (π ω) 0}).toReal :=
  ⟨fun d => d.1.ge, fun lower =>
    density_of_tail μ π hb hg hm hc lower (local_tail μ π hb hg hm hc)⟩

include hb hg hm hc in
theorem density_of_nonpos (hm0 : m ≤ 0) : Density μ π m :=
  (density_iff μ π hb hg hm hc).mpr
    ((mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2) hm0).trans
      ENNReal.toReal_nonneg)

include hb hg hm hc in
theorem density_of_moments (build : 0 < m → MomentFamily μ π m) : Density μ π m := by
  rcases le_or_gt m 0 with h | h
  · exact density_of_nonpos μ π hb hg hm hc h
  · exact from_moments μ π hb hg hm hc (cut_comparison hb) (build h)

end FTOD

end
