import Mathlib

/-!
We use averages of unit complex numbers. Correlation estimates give the differencing step
needed to handle polynomial phases on the circle.
-/

namespace SDR
noncomputable section
open Filter Topology Finset

open ComplexConjugate
abbrev Seq := ℕ → ℂ
def avg (f : Seq) (n : ℕ) : ℂ := (∑ i ∈ range n, f i) / n
def Vanish (f : Seq) := Tendsto (avg f) atTop (𝓝 0)
def UnitSeq (f : Seq) := ∀ n, ‖f n‖ = 1

variable {f g : Seq}
lemma Vanish.mul (h : Vanish f) (c : ℂ) : Vanish fun i => c * f i := by
  have hh : Tendsto (avg f) atTop (𝓝 0) := h
  unfold Vanish
  rw [show avg (fun i => c * f i) = fun n => c * avg f n by ext; simp [avg,← Finset.mul_sum,mul_div_assoc]]
  simpa using hh.const_mul c

lemma Vanish.conj (h : Vanish f) : Vanish fun i => conj (f i) := by
  have hh := (continuous_star.tendsto _).comp (show Tendsto (avg f) atTop (𝓝 0) from h)
  unfold Vanish
  rw [show avg (fun i => conj (f i)) = star ∘ avg f by funext n; simp [avg]]
  simpa only [star_zero] using hh

lemma norm_avg (f : Seq) (n : ℕ) : ‖avg f n‖ = ‖∑ i ∈ range n, f i‖ / n := by simp [avg]

lemma unit_sum (hu : UnitSeq f) (k : ℕ) : ‖∑ i ∈ range k, f i‖ ≤ (k:ℝ) :=
  (norm_sum_le _ _).trans (by simp [hu _])

lemma shift (hu : UnitSeq f) (k : ℕ) :
    Vanish (fun n => f (n+k)-f n) := by
  rw [Vanish,tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun n => norm_nonneg _)
    (g:=fun n : ℕ => ((k:ℝ)+k)/n)
  · intro n
    rw [norm_avg,Finset.sum_sub_distrib]
    have he : (∑ i ∈ range n, f (i+k)) - ∑ i ∈ range n, f i =
        (∑ i ∈ range k, f (n+i)) - ∑ i ∈ range k, f i := by
      have h := sum_range_add f k n
      rw [Nat.add_comm k n,sum_range_add] at h
      simp_rw [Nat.add_comm k] at h
      linear_combination -h
    rw [he]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add (unit_sum (f:=fun i => f (n+i)) (fun _ => hu _) _) (unit_sum hu _))) (by positivity)
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

def energy (f : ℕ → Seq) (k n : ℕ) := (∑ i ∈ range n, ‖∑ j ∈ range k, f j i‖^2) / (n:ℝ)
lemma energy_lim (f : ℕ → Seq) (hu : ∀ j, UnitSeq (f j))
    (ho : ∀ i j, i ≠ j → Vanish (fun n => f i n * conj (f j n))) (k : ℕ) :
    Tendsto (energy f k) atTop (𝓝 (k:ℝ)) := by
  let p (i j n : ℕ) := avg (fun s => f i s * conj (f j s)) n
  have h (i j : ℕ) : Tendsto (p i j) atTop (𝓝 (if i=j then (1:ℂ) else 0)) := by
    split_ifs with he
    · subst j
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      simp [p,avg,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu i _,hne]
    exact ho _ _ he
  have ht := tendsto_finsetSum (range k) fun i _ =>
    tendsto_finsetSum (range k) fun j _ => h i j
  have ht' : Tendsto (fun n => ∑ i ∈ range k, ∑ j ∈ range k, p i j n) atTop (𝓝 (k:ℂ)) := by
    have he : {x ∈ range k | x < k} = range k := by ext; simp
    simpa [he] using ht
  have he (n : ℕ) : (energy f k n : ℂ) = ∑ i ∈ range k, ∑ j ∈ range k, p i j n := by
    unfold energy p avg
    simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
    simp_rw [Complex.sq_norm,← Complex.mul_conj,map_sum,Finset.sum_mul,Finset.mul_sum]
    simp only [← Finset.sum_div]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  simpa only [Function.comp_def,← he,Complex.ofReal_re,Complex.natCast_re] using
    (Complex.continuous_re.tendsto _).comp ht'

lemma cs (f : Seq) {n : ℕ} (hn : 0 < n) :
    ‖avg f n‖^2 ≤ (∑ i ∈ range n, ‖f i‖^2)/(n:ℝ) := by
  rw [norm_avg,div_pow]
  have h : (∑ i ∈ range n, ‖f i‖)^2 ≤ (n:ℝ) * ∑ i ∈ range n, ‖f i‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) (fun i => ‖f i‖)
  have hn' : (0:ℝ) < n := by positivity
  rw [div_le_div_iff₀ (by positivity) hn']
  nlinarith only [mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (range n) f) 2).trans h) hn'.le]

lemma corr (hu : UnitSeq f) (ho : ∀ i j, i ≠ j →
    Vanish (fun n => f (n+i) * conj (f (n+j)))) : Vanish f := by
  rw [Vanish,tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun _ => hx.trans_le (norm_nonneg _),?_⟩
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (8/ε^2)
  have hk0 : (0:ℝ) < k := lt_trans (by positivity) hk
  have hh : (k:ℝ)+k < ((k:ℝ)*ε/2)^2 := by
    rw [div_lt_iff₀ (by positivity)] at hk
    nlinarith only [mul_lt_mul_of_pos_left hk hk0]
  let u (i n : ℕ) := f (n+i)
  let G (n : ℕ) := ∑ i ∈ range k, u i n
  have hl := energy_lim u (fun _ _ => hu _) ho k
  have hs : Tendsto (fun n => avg G n - (k:ℂ)*avg f n) atTop (𝓝 0) := by
    have ht := tendsto_finsetSum (range k) fun i _ =>
      show Tendsto (avg (fun n => f (n+i)-f n)) atTop (𝓝 0) from shift hu i
    simp only [sum_const_zero] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    simp only [avg,Finset.sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,G,u,← Finset.sum_div]
    rw [sum_comm]
    ring
  filter_upwards [hl.eventually (gt_mem_nhds (lt_add_of_pos_right _ hk0)),
      hs.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < (k:ℝ)*ε/2 by rw [norm_zero]; positivity)),
      eventually_gt_atTop 0] with n he hn hn'
  have hd : ‖avg G n‖^2 < ((k:ℝ)*ε/2)^2 := (cs G hn').trans_lt (he.trans hh)
  have hlt : ‖avg G n‖ < (k:ℝ)*ε/2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) hd
  have hl' := norm_le_norm_sub_add ((k:ℂ)*avg f n) (avg G n)
  rw [norm_sub_rev,norm_mul,Complex.norm_natCast] at hl'
  apply lt_of_mul_lt_mul_left _ hk0.le
  change ‖avg G n - (k:ℂ)*avg f n‖ < (k:ℝ)*ε/2 at hn
  linarith

lemma near_one (hu : UnitSeq f) (ho : ∀ i j, i ≠ j →
    Vanish (fun n => f n ^ i * conj (f n ^ j))) {δ : ℝ} (hd : 0 < δ) :
    ∃ i, ‖f i - 1‖ < δ := by
  by_contra! h
  obtain ⟨k,hk⟩ := exists_nat_gt ((2/δ)^2)
  let u (i n : ℕ) := f n ^ i
  have hh := energy_lim u (fun i n => by simp [u, norm_pow,hu n]) ho k
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and (hh.eventually (lt_mem_nhds hk))).exists
  refine he.not_ge ?_
  unfold energy
  rw [div_le_iff₀ (by positivity)]
  have ht (i : ℕ) (_ : i ∈ range n) : ‖∑ j ∈ range k, u j i‖^2 ≤ (2/δ)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [le_div_iff₀ hd]
    apply le_trans (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _))
    unfold u
    rw [← norm_mul,geom_sum_mul]
    apply (norm_sub_le _ _).trans
    simp [norm_pow,hu i]
    norm_num
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_comm] using Finset.sum_le_sum ht

end
end SDR
