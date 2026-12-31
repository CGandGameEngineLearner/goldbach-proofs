import Conjectures.EdgePublic.TothGreenKernelDurationMixture

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach Proofs TothBrownianWindowIntensity at 3ce03507647e.
   Use the shared heat line from TothGreenKernelDurationMixture.
   Keep increment tiling, phase estimates and rational path cylinders.
   Omit the specialization to zero displacement. -/
namespace TothFarBridge

open MeasureTheory ProbabilityTheory Filter TothHeatLine
open scoped Topology NNReal Real
noncomputable section

variable {M d n : ℕ}

abbrev Counts (M : ℕ) := Fin M → ℕ × ℕ

def jump (p : ℕ × ℕ) : ℤ := (p.1:ℤ) - p.2

def total (w : Counts M) : ℤ := ∑ r, jump (w r)

def phase (θ : Fin M → ℝ) (w : Counts M) : ℝ := ∑ r, (jump (w r):ℝ) * θ r

def angle (θ : Fin M → ℝ) := ∑ r, wave (θ r)

def cells (a : ℝ≥0) (M : ℕ) : Measure (Counts M) :=
  Measure.pi fun _ => (poissonMeasure a).prod (poissonMeasure a)

instance (a : ℝ≥0) (M : ℕ) : IsProbabilityMeasure (cells a M) := by
  unfold cells
  infer_instance

lemma wave_sum {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    wave (∑ i, u i) = ∏ i, wave (u i) := by
  simp only [wave, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

lemma pair_char (a : ℝ≥0) (x : ℝ) :
    (∫ p, wave ((jump p:ℝ)*x) ∂(poissonMeasure a).prod (poissonMeasure a)) =
      (Real.exp (-(a:ℝ)*energy x):ℂ) := by
  have h (p : ℕ × ℕ) :
      wave ((jump p:ℝ)*x) = wave ((p.1:ℝ)*x) * wave ((p.2:ℝ)*(-x)) := by
    rw [← wave_add]
    unfold jump
    push_cast
    ring_nf
  simp_rw [h]
  rw [integral_prod_mul (fun k : ℕ => wave ((k:ℝ)*x)) (fun k : ℕ => wave ((k:ℝ)*(-x))),
    poisson_wave, poisson_wave, ← Complex.exp_add, ← mul_add, sub_add_sub_comm, wave_pair]
  unfold energy
  push_cast
  ring_nf

lemma cells_char (a : ℝ≥0) (θ : Fin M → ℝ) (x : ℝ) :
    (∫ w, wave ((total w:ℝ)*x) * wave (phase θ w) ∂cells a M) =
      (Real.exp (-(a:ℝ)*∑ r, energy (x + θ r)):ℂ) := by
  have h (w : Counts M) : wave ((total w:ℝ)*x) * wave (phase θ w) =
      ∏ r, wave ((jump (w r):ℝ)*(x + θ r)) := by
    rw [← wave_add, ← wave_sum]
    unfold total phase
    push_cast
    simp only [Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  simp_rw [h]
  rw [cells, integral_fintype_prod_eq_prod (fun r (p : ℕ × ℕ) => wave ((jump p:ℝ)*(x + θ r))),
    Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun _ _ => pair_char _ _

lemma rotation (θ : Fin M → ℝ) (x : ℝ) :
    ∑ r, Real.cos (x - (angle θ).arg + θ r) = Real.cos x * ‖angle θ‖ := by
  have h : (∑ r, wave (x - (angle θ).arg + θ r)) = wave x * (‖angle θ‖:ℂ) := by
    simp_rw [wave_add]
    rw [← Finset.mul_sum]
    change wave (x - (angle θ).arg) * angle θ = _
    calc
      _ = wave (x - (angle θ).arg) * ((‖angle θ‖:ℂ) * wave (angle θ).arg) := by
        rw [show (‖angle θ‖:ℂ) * wave (angle θ).arg = angle θ from
          Complex.norm_mul_exp_arg_mul_I _]
      _ = _ := by rw [mul_left_comm, ← wave_add, sub_add_cancel, mul_comm]
  simpa only [Complex.re_sum, wave_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] using congrArg Complex.re h

lemma rotated_char (a : ℝ≥0) (θ : Fin M → ℝ) (x : ℝ) :
    (∫ w, wave ((total w:ℝ)*x) *
      (wave ((total w:ℝ)*(-(angle θ).arg)) * wave (phase θ w)) ∂cells a M) =
    (Real.exp (-2*(a:ℝ)*(M-‖angle θ‖)):ℂ) *
      symbol ⟨a * ‖angle θ‖, by positivity⟩ ⟨a * ‖angle θ‖, by positivity⟩ 0 x := by
  simp_rw [← mul_assoc, ← wave_add, ← mul_add, ← sub_eq_add_neg, wave_add]
  erw [cells_char, self_symbol]
  have h : ∑ r, energy (x - (angle θ).arg + θ r) =
      2*((M:ℝ)-Real.cos x * ‖angle θ‖) := by
    unfold energy
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, rotation]
    simp
  rw [h]
  simp only [Nat.cast_zero, neg_zero, zero_mul, show wave 0 = 1 by simp [wave], one_mul,
    ← Complex.ofReal_mul, ← Real.exp_add]
  unfold energy
  congr 2
  ring

lemma angle_sq (θ : Fin M → ℝ) :
    ∑ r, ∑ s, energy (θ r - θ s) = 2*((M:ℝ)^2 - ‖angle θ‖^2) := by
  have him (x : ℝ) : (wave x).im = Real.sin x := by
    simp [wave, Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  have h : ∑ r, ∑ s, Real.cos (θ r - θ s) = ‖angle θ‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, angle, Complex.re_sum, Complex.im_sum]
    simp only [wave_re, him, Real.cos_sub, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
  unfold energy
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [h]
  simp [sq]

lemma energy_limit (x : ℝ) :
    Tendsto (fun b : ℝ => b * energy (x/Real.sqrt b)) atTop (𝓝 (x^2)) := by
  have h : Tendsto (fun b : ℝ => x^2-b*energy (x/Real.sqrt b)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x:= x^4/12)).div_atTop tendsto_id) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
      have e := mul_nonneg hb.le (energy_error (x/Real.sqrt b)).1
      rw [mul_sub, div_pow, Real.sq_sqrt hb.le, mul_div_cancel₀ _ hb.ne'] at e
      exact e
    filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    have e := mul_le_mul_of_nonneg_left (energy_error (x/Real.sqrt b)).2 hb.le
    rw [mul_sub, div_pow, Real.sq_sqrt hb.le, mul_div_cancel₀ _ hb.ne'] at e
    refine e.trans_eq ?_
    change b * ((x/Real.sqrt b)^4 / 12) = x^4/12/b
    rw [div_pow, show (Real.sqrt b)^4 = b^2 by
      rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hb.le]]
    field_simp
  have h' := (tendsto_const_nhds (x := x^2)).sub h
  rw [sub_zero] at h'
  refine h'.congr' (Eventually.of_forall fun b => ?_)
  ring

def shifted (b : ℝ) (u : Fin M → ℝ) := fun r => u r / Real.sqrt b

def radius (b : ℝ) (u : Fin M → ℝ) := ‖angle (shifted b u)‖

lemma radius_limit (u : Fin M → ℝ) :
    Tendsto (fun b => radius b u) atTop (𝓝 (M:ℝ)) := by
  have hw : Continuous wave := by unfold wave; fun_prop
  have h : Tendsto (fun b => angle (shifted b u)) atTop (𝓝 (∑ _ : Fin M, wave 0)) := by
    exact tendsto_finsetSum _ fun r _ =>
      (hw.tendsto 0).comp ((tendsto_const_nhds (x := u r)).div_atTop Real.tendsto_sqrt_atTop)
  simpa [radius, show wave 0 = 1 by simp [wave]] using h.norm

def spread (u : Fin M → ℝ) := ∑ r, ∑ s, (u r-u s)^2

lemma radius_gap (hM : 0 < M) (u : Fin M → ℝ) :
    Tendsto (fun b => 2*b*((M:ℝ)-radius b u)) atTop (𝓝 (spread u / (2*M))) := by
  have h : Tendsto (fun b => ∑ r, ∑ s, b*energy ((u r-u s)/Real.sqrt b))
      atTop (𝓝 (spread u)) :=
    tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun s _ => energy_limit _
  have hm : 0 < (M:ℝ) := by positivity
  have h' := h.div ((tendsto_const_nhds (x:=(M:ℝ))).add (radius_limit u)) (by positivity)
  rw [← two_mul (M:ℝ)] at h'
  refine h'.congr' (Eventually.of_forall fun b => ?_)
  simp_rw [sub_div, ← Finset.mul_sum]
  change b * (∑ r, ∑ s, energy (shifted b u r - shifted b u s)) / ((M:ℝ)+radius b u) = _
  rw [angle_sq, radius]
  have hp : 0 < (M:ℝ)+‖angle (shifted b u)‖ := by positivity
  rw [div_eq_iff hp.ne']
  ring

abbrev Dir (d : ℕ) := Fin d × Bool

variable {Ξ : Type} [MeasurableSpace Ξ]

/-- The increment hypothesis uses exactly the finite tests in the window problem. -/
def JointLaw (ν : Measure Ξ) (N : Dir d → ℝ → Ξ → ℕ) :=
  ∀ (n : ℕ) (e : Fin n → Dir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
    (∀ i, 0 ≤ a i ∧ a i < b i) →
    (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
    (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
      ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)

lemma JointLaw.finite {ν : Measure Ξ} {N : Dir d → ℝ → Ξ → ℕ} (h : JointLaw ν N)
    {ι : Type} [Fintype ι] (e : ι → Dir d) (a b : ι → ℝ) (k : ι → ℕ)
    (ha : ∀ i, 0 ≤ a i ∧ a i < b i)
    (he : ∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) :
    (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
      ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ) := by
  let g := (Fintype.equivFin ι).symm
  have h' := h _ (e ∘ g) (a ∘ g) (b ∘ g) (k ∘ g) (fun i => ha (g i))
    (fun i j hij => he _ _ (g.injective.ne hij))
  rw [← g.prod_comp (fun i => Real.exp (-(b i-a i)) * (b i-a i) ^ k i / (k i).factorial)]
  refine Eq.trans ?_ h'
  congr 2
  ext ξ
  exact g.surjective.forall (p := fun i => N (e i) (b i) ξ - N (e i) (a i) ξ = k i)

def increments (N : Dir d → ℝ → Ξ → ℕ) (a : ℝ) (M : ℕ) (ξ : Ξ) (i : Fin d) (r : Fin M) :=
  (N (i,true) (((r.val:ℝ)+1)*a) ξ - N (i,true) ((r.val:ℝ)*a) ξ,
   N (i,false) (((r.val:ℝ)+1)*a) ξ - N (i,false) ((r.val:ℝ)*a) ξ)

lemma increments_measurable {N : Dir d → ℝ → Ξ → ℕ}
    (hN : ∀ i t, Measurable (N i t)) (a : ℝ) (M : ℕ) :
    Measurable (increments N a M) := by
  unfold increments
  fun_prop

lemma prod_atom (a : ℝ≥0) (p : ℕ × ℕ) :
    (((poissonMeasure a).prod (poissonMeasure a)) {p}).toReal =
      weight a p.1 * weight a p.2 := by
  rw [← show ({p.1} : Set ℕ) ×ˢ {p.2} = {p} by simp,
    Measure.prod_prod, ENNReal.toReal_mul]
  exact congrArg₂ (· * ·) (poissonMeasure_real_singleton _ _) (poissonMeasure_real_singleton _ _)

lemma map_increments {ν : Measure Ξ} [IsProbabilityMeasure ν] {N : Dir d → ℝ → Ξ → ℕ}
    (hN : ∀ i t, Measurable (N i t)) (h : JointLaw ν N)
    (a : ℝ≥0) (ha : 0 < (a:ℝ)) (M : ℕ) :
    ν.map (increments N a M) = Measure.pi (fun _ : Fin d => cells a M) := by
  apply Measure.ext_of_singleton
  intro w
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.map_apply (increments_measurable hN _ _) (measurableSet_singleton w)]
  let I := Fin d × Fin M × Bool
  let e := fun j : I => (j.1,j.2.2)
  let l := fun j : I => (j.2.1.val:ℝ)*a
  let r := fun j : I => ((j.2.1.val:ℝ)+1)*a
  let k := fun j : I => if j.2.2 then (w j.1 j.2.1).1 else (w j.1 j.2.1).2
  have hl (j : I) : 0 ≤ l j ∧ l j < r j := by
    unfold l r
    exact ⟨by positivity, mul_lt_mul_of_pos_right (by linarith) ha⟩
  have hr (i j : I) (hij : i ≠ j) (he : e i = e j) : r i ≤ l j ∨ r j ≤ l i := by
    have hne : i.2.1 ≠ j.2.1 := by
      intro h'
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      exact hij (Prod.ext h₁ (Prod.ext h' h₂))
    unfold r l
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inl (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) ha.le)
    exact Or.inr (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) ha.le)
  have heq : increments N a M ⁻¹' {w} =
      {ξ | ∀ j : I, N (e j) (r j) ξ - N (e j) (l j) ξ = k j} := by
    ext ξ
    change increments N a M ξ = w ↔ _
    constructor
    · intro hw
      simp only [Set.mem_ofPred_eq, k]
      rw [← hw]
      rintro ⟨i,r,b⟩
      cases b <;> rfl
    intro hw
    funext i r
    exact Prod.ext (hw (i,r,true)) (hw (i,r,false))
  have hw (j : I) : r j - l j = (a:ℝ) := by unfold r l; ring
  rw [heq, h.finite e l r k hl hr, Measure.pi_singleton, ENNReal.toReal_prod]
  simp_rw [hw]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_prod_type, cells, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [prod_atom, Fintype.prod_bool]
  simp [k, weight, mul_comm]


/-- A common rational grid, allowing repeated observations and both endpoints. -/
structure Mesh (k : ℕ) (t : Fin n → ℚ) where
  count : ℕ
  width : ℝ
  index : Fin n → ℕ
  hc : 0 < count
  hw : 0 < width
  last : (k:ℝ) = width*count
  time : ∀ j, (t j:ℝ) = width*(index j)
  bound : ∀ j, index j ≤ count

lemma mesh_exists {k : ℕ} (hk : 0 < k) {t : Fin n → ℚ}
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ k) : Nonempty (Mesh k t) := by
  let L := ∏ j, (t j).den
  have hL : 0 < L := Finset.prod_pos fun j _ => Rat.den_pos (t j)
  have hℝ : 0 < (L:ℝ) := by positivity
  have h (j : Fin n) : ∃ m : ℕ, (t j:ℝ) = (L:ℝ)⁻¹*m := by
    have hd : (t j).den ∣ L :=
      Finset.dvd_prod_of_mem (fun j => (t j).den) (Finset.mem_univ j)
    obtain ⟨r, hr⟩ := hd
    have hn : 0 ≤ (t j).num := Rat.num_nonneg.mpr (ht j).1
    have hn' : ((t j).num.toNat:ℤ) = (t j).num := Int.toNat_of_nonneg hn
    have he : ((t j).num.toNat:ℝ) / (t j).den = (t j:ℝ) := by
      have hq := Rat.num_div_den (t j)
      rw [← hn'] at hq
      have he := congrArg (fun x : ℚ => (x:ℝ)) hq
      push_cast at he
      exact he
    refine ⟨(t j).num.toNat*r, ?_⟩
    have hr' : 0 < r := Nat.pos_of_ne_zero fun e => by simp [hr,e] at hL
    have hd' := Rat.den_pos (t j)
    rw [← he, hr]
    push_cast
    field_simp
  choose m hm using h
  refine ⟨⟨k*L, (L:ℝ)⁻¹, m, by positivity, by positivity, ?_, hm, ?_⟩⟩
  · push_cast
    field_simp
  intro j
  have hh : (t j:ℝ) ≤ k := by exact_mod_cast (ht j).2
  rw [hm, inv_mul_le_iff₀ hℝ, mul_comm] at hh
  exact_mod_cast hh

lemma sum_prefix {A : Type*} [AddCommMonoid A] {m : ℕ} (h : m ≤ M) (f : ℕ → A) :
    ∑ i : Fin M, (if i.val < m then f i.val else 0) = ∑ i ∈ Finset.range m, f i := by
  have hs : (Finset.range M).filter (fun i => i < m) = Finset.range m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then f i else 0),
    ← Finset.sum_filter, hs]

def coeff (M : ℕ) (m : Fin n → ℕ) (u : Fin n → ℝ) (r : Fin M) :=
  ∑ j, if r.val < m j then u j else 0

lemma coeff_sum {m : Fin n → ℕ} (hm : ∀ j, m j ≤ M) (u : Fin n → ℝ) :
    ∑ r, coeff M m u r = ∑ j, u j * m j := by
  unfold coeff
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_prefix (hm j) (fun _ => u j)]
  simp [mul_comm]

lemma coeff_square {m : Fin n → ℕ} (hm : ∀ j, m j ≤ M) (u : Fin n → ℝ) :
    ∑ r, (coeff M m u r)^2 = ∑ j, ∑ l, u j*u l*min (m j:ℝ) (m l:ℝ) := by
  simp only [coeff, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h (r : Fin M) : (if r.val < m l then u l else 0)*(if r.val < m j then u j else 0) =
      if r.val < min (m j) (m l) then u j*u l else 0 := by
    by_cases h₁ : r.val < m l <;> by_cases h₂ : r.val < m j <;>
      simp [lt_min_iff, h₁, h₂, mul_comm]
  simp_rw [h]
  rw [sum_prefix ((min_le_left _ _).trans (hm j)) (fun _ => u j*u l)]
  simp [mul_comm]

lemma spread_eq (v : Fin M → ℝ) :
    spread v = 2*M * (∑ r, (v r)^2) - 2*(∑ r, v r)^2 := by
  unfold spread
  simp only [sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

def covariance (k : ℕ) (t : Fin n → ℚ) (u : Fin n → ℝ) :=
  ∑ j, ∑ l, u j*u l*(min (t j:ℝ) (t l:ℝ) - (t j:ℝ)*(t l:ℝ)/k)

lemma mesh_covariance {k : ℕ} {t : Fin n → ℚ} (g : Mesh k t) (u : Fin n → ℝ) :
    g.width*(spread (coeff g.count g.index u) / (2*g.count)) = covariance k t u := by
  rw [spread_eq, coeff_square g.bound, coeff_sum g.bound, sq]
  have hw := g.hw
  have hc := g.hc
  simp only [covariance, g.time, g.last, ← mul_min_of_nonneg _ _ hw.le,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  field_simp


def disp (N : Dir d → ℝ → Ξ → ℕ) (ξ : Ξ) (t : ℝ) (i : Fin d) : ℤ :=
  (N (i,true) t ξ:ℤ) - N (i,false) t ξ

def path (N : Dir d → ℝ → Ξ → ℕ) (b : ℝ) (ξ : Ξ) (t : ℚ) (i : Fin d) : ℝ :=
  (disp N ξ ((t:ℝ)*b) i:ℝ) / Real.sqrt b

section
omit [MeasurableSpace Ξ]

lemma increments_jump {N : Dir d → ℝ → Ξ → ℕ}
    (hmono : ∀ i ξ, Monotone (fun t => N i t ξ)) {a : ℝ} (ha : 0 ≤ a)
    (ξ : Ξ) (i : Fin d) (r : Fin M) :
    jump (increments N a M ξ i r) =
      disp N ξ (((r.val:ℝ)+1)*a) i - disp N ξ ((r.val:ℝ)*a) i := by
  have h : (r.val:ℝ)*a ≤ ((r.val:ℝ)+1)*a :=
    mul_le_mul_of_nonneg_right (by linarith) ha
  simp only [jump, increments, disp]
  rw [Int.ofNat_sub (hmono (i,true) ξ h), Int.ofNat_sub (hmono (i,false) ξ h)]
  ring

lemma prefix_disp {N : Dir d → ℝ → Ξ → ℕ} (h0 : ∀ i ξ, N i 0 ξ = 0)
    (hmono : ∀ i ξ, Monotone (fun t => N i t ξ)) {a : ℝ} (ha : 0 ≤ a)
    (ξ : Ξ) (i : Fin d) {m : ℕ} (hm : m ≤ M) :
    ∑ r : Fin M, (if r.val < m then jump (increments N a M ξ i r) else 0) =
      disp N ξ (m*a) i := by
  let f (r : ℕ) := disp N ξ (r*a) i
  have h (r : Fin M) : jump (increments N a M ξ i r) = f (r.val+1) - f r.val := by
    rw [increments_jump hmono ha]
    simp [f]
  simp_rw [h]
  rw [sum_prefix hm (fun r => f (r+1) - f r), Finset.sum_range_sub]
  simp [f, disp, h0]

lemma endpoint {k : ℕ} {t : Fin n → ℚ} (g : Mesh k t) {N : Dir d → ℝ → Ξ → ℕ}
    (h0 : ∀ i ξ, N i 0 ξ = 0) (hmono : ∀ i ξ, Monotone (fun t => N i t ξ))
    {b : ℝ} (hb : 0 < b) (ξ : Ξ) (i : Fin d) :
    total (increments N (b*g.width) g.count ξ i) = disp N ξ (k*b) i := by
  have h := prefix_disp h0 hmono (mul_nonneg hb.le g.hw.le) ξ i (le_refl g.count)
  rw [g.last, show g.width*g.count*b = g.count*(b*g.width) by ring]
  simpa [total] using h

lemma phase_coeff (w : Counts M) (m : Fin n → ℕ) (u : Fin n → ℝ) (b : ℝ) :
    phase (shifted b (coeff M m u)) w =
      ∑ j, u j * (((∑ r : Fin M, if r.val < m j then jump (w r) else 0 : ℤ):ℝ) /
        Real.sqrt b) := by
  simp only [phase, shifted, coeff, Finset.sum_div, Finset.mul_sum, Int.cast_sum, apply_ite,
    Int.cast_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
  split <;> ring

lemma marked_phase {k : ℕ} {t : Fin n → ℚ} (g : Mesh k t) {N : Dir d → ℝ → Ξ → ℕ}
    (h0 : ∀ i ξ, N i 0 ξ = 0) (hmono : ∀ i ξ, Monotone (fun t => N i t ξ))
    {b : ℝ} (hb : 0 < b) (u : Fin n → ℝ) (ξ : Ξ) (i : Fin d) :
    phase (shifted b (coeff g.count g.index u)) (increments N (b*g.width) g.count ξ i) =
      ∑ j, u j * path N b ξ (t j) i := by
  rw [phase_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [prefix_disp h0 hmono (mul_nonneg hb.le g.hw.le) ξ i (g.bound j),
    path, g.time, show g.width*g.index j*b = g.index j*(b*g.width) by ring]

end


def test (t : Fin n → ℚ) (u : Fin n → Fin d → ℝ) (p : ℚ → Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((∑ j, ∑ i, u j i * p (t j) i : ℝ):ℂ))

/-- The exponent used by the Gaussian bridge in the window problem. -/
def gaussian (k : ℕ) (t : Fin n → ℚ) (u : Fin n → Fin d → ℝ) :=
  Real.exp (-(∑ j, ∑ l, ∑ i, u j i*u l i*
    (min (t j:ℝ) (t l:ℝ) - (t j:ℝ)*(t l:ℝ)/k)))

lemma covariance_sum (k : ℕ) (t : Fin n → ℚ) (u : Fin n → Fin d → ℝ) :
    ∑ i, covariance k t (fun j => u j i) = ∑ j, ∑ l, ∑ i, u j i*u l i*
      (min (t j:ℝ) (t l:ℝ) - (t j:ℝ)*(t l:ℝ)/k) := by
  unfold covariance
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma meas_disp {N : Dir d → ℝ → Ξ → ℕ} (hN : ∀ i t, Measurable (N i t)) (s : ℝ) :
    Measurable (fun ξ => disp N ξ s) := by
  unfold disp
  fun_prop

end
end TothFarBridge

/-! Weak convergence on the rational path space. We condition only on the
endpoint. Every finite family of evaluation maps has a Euclidean target, so
Lévy's theorem applies without any norm on the space of full paths.
An open set is exhausted by its open cylinders on finite coordinate sets. -/

namespace TothFarBridge

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

variable {d n k : ℕ}

abbrev Paths (d : ℕ) := ℚ → Fin d → ℝ

def clip (k : ℕ) (q : ℚ) := min (k:ℚ) (max 0 q)

def clamped (k : ℕ) (p : Paths d) : Paths d := fun q => p (clip k q)

lemma clip_bounds (k : ℕ) (q : ℚ) : 0 ≤ clip k q ∧ clip k q ≤ k :=
  ⟨le_min (by positivity) (le_max_left _ _), min_le_left _ _⟩

lemma continuous_clamped (k : ℕ) : Continuous (clamped (d:=d) k) :=
  continuous_pi fun _ => continuous_apply _

section Conditioning

variable {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {N : Dir d → ℝ → Ξ → ℕ} {b : ℝ}

/-- The original probability is used on null events to make this construction
total. Positive scales in the walk problem always give positive return mass. -/
def conditioned (ν : Measure Ξ) [IsProbabilityMeasure ν] (E : Set Ξ) :
    ProbabilityMeasure Ξ :=
  ⟨if ν E = 0 then ν else ProbabilityTheory.cond ν E, by
    split
    · infer_instance
    next h => exact cond_isProbabilityMeasure h⟩

lemma meas_path (hN : ∀ i t, Measurable (N i t)) (b : ℝ) : Measurable (path N b) := by
  refine Measurable.of_eval fun q => Measurable.of_eval fun i => ?_
  unfold path disp
  fun_prop

lemma meas_clamped_path (hN : ∀ i t, Measurable (N i t)) (b : ℝ) (k : ℕ) :
    Measurable (fun ξ => clamped k (path N b ξ)) :=
  (continuous_clamped k).measurable.comp (meas_path hN b)

end Conditioning

section LimitLaw

variable {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
  {B : W → Paths d}

def limitLaw (κ : Measure W) [IsProbabilityMeasure κ] (B : W → Paths d) (k : ℕ) :
    ProbabilityMeasure (Paths d) :=
  ProbabilityMeasure.map (⟨κ, inferInstance⟩ : ProbabilityMeasure W) fun w => clamped k (B w)

lemma limitLaw_integral (hB : ∀ q, Measurable (fun w => B w q))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {g : Paths d → E} (hg : Measurable g) :
    (∫ p, g p ∂(limitLaw κ B k : Measure (Paths d))) =
      ∫ w, g (clamped k (B w)) ∂κ := by
  have hm : Measurable (fun w => clamped k (B w)) :=
    Measurable.of_eval fun q => hB (clip k q)
  exact integral_map hm.aemeasurable hg.aestronglyMeasurable

end LimitLaw


abbrev Flat (n d : ℕ) := EuclideanSpace ℝ (Fin n × Fin d)

def project (t : Fin n → ℚ) (p : Paths d) : Flat n d :=
  WithLp.toLp 2 fun a => p (t a.1) a.2

lemma continuous_project (t : Fin n → ℚ) : Continuous (project (d:=d) t) := by
  unfold project
  fun_prop

lemma meas_test (t : Fin n → ℚ) (u : Fin n → Fin d → ℝ) : Measurable (test t u) := by
  unfold test
  fun_prop

lemma char_project (μ : ProbabilityMeasure (Paths d)) (t : Fin n → ℚ) (u : Flat n d) :
    charFun (μ.map (project t) : Measure (Flat n d)) u =
      ∫ p, test t (fun j i => u (j,i)) p ∂(μ : Measure (Paths d)) := by
  rw [charFun_apply, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_project _).measurable.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change Complex.exp ((inner ℝ (project t p) u:ℂ) * Complex.I) = _
  rw [test, mul_comm Complex.I, PiLp.inner_apply, Fintype.sum_prod_type]
  simp [project, mul_comm]

/-- The union of all open boxes in G supported on a given finite set. -/
def cylinder (s : Finset ℚ) (G : Set (Paths d)) : Set (Paths d) :=
  {p | ∃ U : ℚ → Set (Fin d → ℝ), (∀ q ∈ s, IsOpen (U q)) ∧
    (s : Set ℚ).pi U ⊆ G ∧ p ∈ (s : Set ℚ).pi U}

lemma cylinder_subset (s : Finset ℚ) (G : Set (Paths d)) : cylinder s G ⊆ G := by
  rintro p ⟨_, _, h, hp⟩
  exact h hp

lemma cylinder_mono (G : Set (Paths d)) {s t : Finset ℚ} (hst : s ⊆ t) :
    cylinder s G ⊆ cylinder t G := by
  rintro p ⟨U, ho, hu, hp⟩
  refine ⟨fun q => if q ∈ s then U q else Set.univ, fun q _ => ?_, ?_, ?_⟩
  · dsimp only
    split
    next h => exact ho _ h
    exact isOpen_univ
  · intro x hx
    apply hu
    intro q hq
    simpa [show q ∈ s from hq] using hx q (hst hq)
  intro q _
  dsimp only
  split
  next h => exact hp q h
  exact Set.mem_univ _

lemma cylinder_union {G : Set (Paths d)} (hG : IsOpen G) :
    (⋃ s : Finset ℚ, cylinder s G) = G := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun s => cylinder_subset s G) ?_
  intro p hp
  obtain ⟨s, U, hU, hs⟩ := isOpen_pi_iff.mp hG p hp
  exact Set.mem_iUnion.mpr ⟨s, U, fun q hq => (hU q hq).1, hs, fun q hq => (hU q hq).2⟩

def enum (s : Finset ℚ) (j : Fin s.card) : ℚ := (s.equivFin.symm j).val

def projected (s : Finset ℚ) (G : Set (Paths d)) : Set (Flat s.card d) :=
  {y | ∃ U : ℚ → Set (Fin d → ℝ), (∀ q ∈ s, IsOpen (U q)) ∧
    (s : Set ℚ).pi U ⊆ G ∧ ∀ j, (fun i => y (j,i)) ∈ U (enum s j)}

lemma projected_open (s : Finset ℚ) (G : Set (Paths d)) : IsOpen (projected s G) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨U, ho, hu, hy⟩
  let A := fun j : Fin s.card => {z : Flat s.card d | (fun i => z (j,i)) ∈ U (enum s j)}
  have hA (j) : IsOpen (A j) := by
    have h : Continuous (fun z : Flat s.card d => (fun i => z (j,i))) := by fun_prop
    exact (ho (enum s j) (s.equivFin.symm j).property).preimage h
  have h' : y ∈ ⋂ j, A j := Set.mem_iInter.mpr hy
  refine Filter.mem_of_superset ((isOpen_iInter_of_finite hA).mem_nhds h') ?_
  exact fun _ hz => ⟨U, ho, hu, Set.mem_iInter.mp hz⟩

lemma cylinder_preimage (s : Finset ℚ) (G : Set (Paths d)) :
    project (enum s) ⁻¹' projected s G = cylinder s G := by
  ext p
  constructor
  · rintro ⟨U, ho, hu, hp⟩
    refine ⟨U, ho, hu, fun q hq => ?_⟩
    have h := hp (s.equivFin ⟨q,hq⟩)
    simpa [project, enum] using h
  rintro ⟨U, ho, hu, hp⟩
  exact ⟨U, ho, hu, fun j => hp _ (s.equivFin.symm j).property⟩

lemma weak_of_projections {μ : ℕ → ProbabilityMeasure (Paths d)}
    {μ₀ : ProbabilityMeasure (Paths d)}
    (h : ∀ (n : ℕ) (t : Fin n → ℚ),
      Tendsto (fun i => (μ i).map (project t)) atTop (𝓝 (μ₀.map (project t)))) :
    Tendsto μ atTop (𝓝 μ₀) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  have hd : Directed (· ⊆ ·) (fun s => cylinder s G) :=
    fun s t => ⟨s ∪ t, cylinder_mono G Finset.subset_union_left,
      cylinder_mono G Finset.subset_union_right⟩
  have hu : (μ₀ : Measure (Paths d)) G = ⨆ s, (μ₀ : Measure (Paths d)) (cylinder s G) := by
    exact (congrArg (μ₀ : Measure (Paths d)) (cylinder_union hG).symm).trans hd.measure_iUnion
  rw [hu]
  refine iSup_le fun s => ?_
  have hc := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (h _ (enum s)) (projected_open s G)
  have he (ρ : ProbabilityMeasure (Paths d)) :
      (ρ.map (project (enum s)) : Measure (Flat s.card d)) (projected s G) =
        (ρ : Measure (Paths d)) (cylinder s G) := by
    rw [ProbabilityMeasure.map_apply' _ (continuous_project _).measurable.aemeasurable
      (projected_open s G).measurableSet, cylinder_preimage]
  simp_rw [he] at hc
  exact hc.trans (liminf_le_liminf (Eventually.of_forall fun _ => measure_mono (cylinder_subset s G)))

end
end TothFarBridge
