import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.Analysis.SumOverResidueClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.PSeries

section
open Filter
namespace HarmonicDilations
variable {d : ℕ}
theorem quotient_top (hd : 0 < d) : Tendsto (fun x : ℕ => x / d) atTop atTop := by
  apply tendsto_atTop.2
  intro i
  filter_upwards [eventually_ge_atTop (i*d)] with x hx
  exact (Nat.le_div_iff_mul_le hd).mpr hx

end HarmonicDilations
end

section
open Finset Filter Topology
noncomputable section
namespace HarmonicFilters

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {s e : ℕ → ℝ} {c : ℝ} {d : ℕ}

theorem bounded (_hc : 0 ≤ c) (hc' : c < 1) (he : Tendsto e atTop (𝓝 0))
    (hs : ∀ n, 0 ≤ s n)
    (step : ∀ n M, 0 ≤ M → (∀ j ≤ n, s j ≤ M) → s n ≤ e n + c*M) :
    ∃ B, 0 ≤ B ∧ ∀ n, s n ≤ B := by
  obtain ⟨a, ha⟩ := he.bddAbove_range
  refine ⟨|a|/(1-c), div_nonneg (abs_nonneg _) (sub_nonneg.mpr hc'.le), ?_⟩
  intro n
  obtain ⟨j, hj, top⟩ := (range (n+1)).exists_max_image s ⟨n, mem_range.mpr (by omega)⟩
  have jn : j < n+1 := mem_range.mp hj
  have v := step j (s j) (hs j) (fun i hi => top i (mem_range.mpr (by omega)))
  have x : e j ≤ |a| := (ha (Set.mem_range_self j)).trans (le_abs_self _)
  apply (top n (mem_range.mpr (by omega))).trans
  rw [le_div_iff₀ (by linarith : 0 < 1-c)]
  linarith

theorem improve (hs : ∀ n, 0 ≤ s n) (hc : 0 ≤ c) (hc' : c < 1)
    (hb : ∃ B, 0 ≤ B ∧ ∀ n, s n ≤ B)
    (step : ∀ M, 0 ≤ M → (∀ᶠ n in atTop, s n ≤ M) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, s n ≤ ε+c*M) :
    Tendsto s atTop (𝓝 0) := by
  obtain ⟨B, hB, hb⟩ := hb
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun n => h.trans_le (hs n), ?_⟩
  intro ε hε
  have run (i : ℕ) : ∀ᶠ n in atTop, s n ≤ ε/2+c^i*B := by
    induction i with
    | zero =>
      filter_upwards with n
      rw [pow_zero, one_mul]
      linarith [hb n]
    | succ i ih =>
      have u := step _ (by positivity) ih ((1-c)*(ε/2)) (by
        exact mul_pos (sub_pos.mpr hc') (by positivity))
      filter_upwards [u] with n hn
      rw [pow_succ]
      linarith
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').mul_const B
  rw [zero_mul] at lim
  obtain ⟨i, hi⟩ := ((tendsto_order.mp lim).2 (ε/2) (by positivity)).exists
  filter_upwards [run i] with n hn
  change c^i*B < ε/2 at hi
  linarith

theorem shrink (hs : ∀ n, 0 ≤ s n) (hc : 0 ≤ c) (hc' : c < 1)
    (he : Tendsto e atTop (𝓝 0))
    (step : ∀ n M, 0 ≤ M → (∀ j ≤ n, n ≤ d*(j+1) → s j ≤ M) →
       s n ≤ e n+c*M) : Tendsto s atTop (𝓝 0) := by
  have hb := bounded hc hc' he hs (fun n M h u => step n M h fun j l _ => u j l)
  apply improve hs hc hc' hb
  intro M hM h ε hε
  obtain ⟨L, hL⟩ := eventually_atTop.mp h
  filter_upwards [(tendsto_order.mp he).2 _ hε, eventually_gt_atTop (d*L)] with n hn hn'
  have aux : ∀ j ≤ n, n ≤ d*(j+1) → s j ≤ M := by
    intro j _ hj
    apply hL
    by_contra! hh
    exact (not_le_of_gt hn') (hj.trans (Nat.mul_le_mul_left d hh))
  exact (step n M hM aux).trans (by linarith)

def peak (z : ι) (b : ι → ι → ℕ → ℂ) (n : ℕ) : ℝ :=
  (univ : Finset (ι × ι)).sup' ⟨(z,z), mem_univ _⟩ fun x => ‖b x.1 x.2 n‖

theorem below (z : ι) (b : ι → ι → ℕ → ℂ) (i j : ι) (n : ℕ) : ‖b i j n‖ ≤ peak z b n :=
  le_sup' (fun x : ι × ι => ‖b x.1 x.2 n‖) (mem_univ (i,j))

def covers (b : ι → ι → ℕ → ℂ) (d n : ℕ) (M : ℝ) : Prop :=
  ∀ (i r : ι) (t : ℕ), 0 < t → t ≤ d → ‖b i r (n/t)‖ ≤ M

theorem recover (z : ι) (f : ι → ℕ → ℂ) (b : ι → ι → ℕ → ℂ)
    (test : ι → ℕ → ℝ) (d : ℕ) (_hd : 0 < d) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 2*u+v < 1)
    (lim : ∀ i, Tendsto (test i) atTop (𝓝 0))
    (start : ∀ n, ‖f z n‖ ≤ test z n)
    (diag : ∀ n M, 0 ≤ M → covers b d n M →
      ∀ i, i ≠ z → ‖b i i n‖ ≤ test i n+v*M)
    (diff : ∀ n M, 0 ≤ M → covers b d n M →
      ∀ i r, ‖f r n-b i r n‖ ≤ u*M) :
    (∀ i r, Tendsto (b i r) atTop (𝓝 0)) ∧ ∀ r, Tendsto (f r) atTop (𝓝 0) := by
  let t := fun n => ∑ i, |test i n|
  have lt : Tendsto t atTop (𝓝 0) := by
    have a := tendsto_finsetSum univ (fun i _ => (lim i).abs)
    simpa [t] using a
  have top (i : ι) (n : ℕ) : test i n ≤ t n := (le_abs_self _).trans
    (single_le_sum (f := fun i => |test i n|) (fun _ _ => abs_nonneg _) (mem_univ i))
  have nonneg (n : ℕ) : 0 ≤ peak z b n := (norm_nonneg _).trans (below z b z z n)
  have cap (n : ℕ) (M : ℝ) (hM : 0 ≤ M) (cov : covers b d n M) (r : ι) :
      ‖f r n‖ ≤ t n+(u+v)*M := by
    by_cases e : r = z
    · subst r
      exact ((start n).trans (top z n)).trans (le_add_of_nonneg_right (by positivity))
    apply (norm_le_insert' _ (b r r n)).trans
    linarith [diag n M hM cov r e, diff n M hM cov r r, top r n]
  have hp : Tendsto (peak z b) atTop (𝓝 0) := by
    apply shrink (d := d) nonneg (by positivity) hc lt
    intro n M hM hw
    have cov : covers b d n M := by
      intro i r j hj hle
      exact (below z b i r _).trans (hw _ (Nat.div_le_self _ _)
        ((Nat.lt_mul_div_succ n hj).le.trans (Nat.mul_le_mul_right _ hle)))
    apply sup'_le
    rintro ⟨i,r⟩ _
    apply (norm_le_norm_add_norm_sub (f r n) (b i r n)).trans
    linarith [cap n M hM cov r, diff n M hM cov i r]
  have lb (i r : ι) : Tendsto (b i r) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
        (fun _ => norm_nonneg _) (below z b i r))
  refine ⟨lb, fun r => ?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have maxlim : Tendsto (fun n => ∑ j ∈ Icc 1 d, peak z b (n/j)) atTop (𝓝 0) := by
    have lims := tendsto_finsetSum (Icc 1 d)
      (fun j hj => hp.comp (HarmonicDilations.quotient_top (mem_Icc.mp hj).1))
    simpa [Function.comp_def] using lims
  have hlim := lt.add (maxlim.const_mul (u+v))
  rw [mul_zero, add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => norm_nonneg _)
  intro n
  apply cap n _ (sum_nonneg fun _ _ => nonneg _) _ r
  intro i r j hj hj'
  exact (below z b i r _).trans (single_le_sum (f := fun j => peak z b (n/j))
    (fun _ _ => nonneg _) (mem_Icc.mpr ⟨hj,hj'⟩))

theorem exclusions [DecidableEq ι] (z : ι) (f : ι → ℕ → ℂ)
    (b : ι → ι → ℕ → ℂ) (p : ι → ℕ) (m : ι → κ → ℕ)
    (a : ι → ℂ) (w : ι → κ → ℂ)
    (act : ι → ι → ι) (jump : ι → κ → ι → ι)
    (d : ℕ) (hp : ∀ i, 0 < p i) (hpd : ∀ i, p i ≤ d) (hm : ∀ i j, 0 < m i j)
    (hmd : ∀ i j, p i*m i j ≤ d)
    (ha : ∀ i, a i ≠ 0) (hz : ∀ i, act i z = i)
    (coef : ∀ i, ‖a i‖ + ∑ j, ‖w i j‖ ≤ 5/16)
    (ratio : ∀ i, (∑ j, ‖w i j‖) ≤ ‖a i‖/4)
    (identity : ∀ i r n, f r n = b i r n +
      (a i * b i (act i r) (n/p i) + ∑ j, w i j * b i (jump i j r) (n/(p i*m i j))))
    (base : Tendsto (f z) atTop (𝓝 0))
    (tests : ∀ i, i ≠ z → Tendsto (b i z) atTop (𝓝 0)) :
    (∀ i r, Tendsto (b i r) atTop (𝓝 0)) ∧ ∀ r, Tendsto (f r) atTop (𝓝 0) := by
  let test (i : ι) (n : ℕ) :=
    if i = z then ‖f z n‖ else ‖(f z (p i*n)-b i z (p i*n))/a i‖
  apply recover z f b test d ((hp z).trans_le (hpd z))
    (u := 5/16) (v := 1/4) (by norm_num) (by norm_num) (by norm_num)
  · intro i
    by_cases hi : i = z
    · simpa [test, hi] using base.norm
    have shift : Tendsto (fun n => p i*n) atTop atTop := tendsto_atTop_mono
      (fun n => Nat.le_mul_of_pos_left n (hp i)) tendsto_id
    have lim := ((((base.sub (tests i hi)).comp shift)).div_const (a i)).norm
    simpa [test, hi, Function.comp_def] using lim
  · intro n
    simp [test]
  · intro n M hM cov i hi
    have pos := norm_pos_iff.mpr (ha i)
    let rem := ∑ j, w i j * b i (jump i j z) (n/m i j)
    have hr : ‖rem‖ ≤ (∑ j, ‖w i j‖)*M := by
      apply (norm_sum_le _ _).trans
      rw [sum_mul]
      apply sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (cov _ _ _ (hm i j) ((Nat.le_mul_of_pos_left _ (hp i)).trans (hmd i j))) (norm_nonneg _)
    have eq : f z (p i*n)-b i z (p i*n) = a i*b i i n + rem := by
      rw [identity i, add_sub_cancel_left, hz, Nat.mul_div_cancel_left n (hp i)]
      simp only [Nat.mul_div_mul_left _ _ (hp i), rem]
    have lim : ‖a i*b i i n‖ ≤ ‖f z (p i*n)-b i z (p i*n)‖ + ‖rem‖ := by
      rw [eq]
      simpa using norm_sub_le (a i*b i i n+rem) rem
    rw [norm_mul] at lim
    dsimp [test]
    rw [ite_eq_right hi, norm_div]
    apply le_of_mul_le_mul_left _ pos
    rw [mul_add, mul_div_cancel₀ _ pos.ne']
    linarith [mul_le_mul_of_nonneg_right (ratio i) hM]
  · intro n M hM cov i r
    rw [identity i r, add_sub_cancel_left]
    apply (norm_add_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (coef i) hM)
    rw [add_mul, sum_mul, norm_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (cov _ _ _ (hp i) (hpd i))
      (norm_nonneg _)) ((norm_sum_le _ _).trans ?_)
    apply sum_le_sum
    intro j _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (cov _ _ _ (Nat.mul_pos (hp i) (hm i j)) (hmd i j))
      (norm_nonneg _)

theorem vanish {w g : ℕ → ℝ} (hw : Summable w) (hp : ∀ i, 0 ≤ w i)
    (hg : Tendsto g atTop (𝓝 0)) (hn : ∀ i, 0 ≤ g i) :
    Tendsto (fun n => ∑ j ∈ range n, w j*g (n/(j+2))) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hg.bddAbove_range
  let a (n j : ℕ) := if j ∈ range n then w j*g (n/(j+2)) else 0
  have dom (n j : ℕ) : ‖a n j‖ ≤ w j*B := by
    have hh : g (n/(j+2)) ≤ B := hB (Set.mem_range_self _)
    have hb := (hn _).trans hh
    unfold a
    split
    · rw [Real.norm_of_nonneg (mul_nonneg (hp j) (hn _))]
      exact mul_le_mul_of_nonneg_left hh (hp j)
    · rw [norm_zero]
      exact mul_nonneg (hp j) hb
  have lim (j : ℕ) : Tendsto (fun n => a n j) atTop (𝓝 (0:ℝ)) := by
    have l := (hg.comp (HarmonicDilations.quotient_top (by omega : 0 < j+2))).const_mul (w j)
    rw [mul_zero] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop j] with n hn'
    simp [a, hn']
  have lims := tendsto_tsum_of_dominated_convergence (hw.mul_right B) lim
    (Eventually.of_forall dom)
  rw [tsum_zero] at lims
  apply lims.congr'
  filter_upwards with n
  rw [tsum_eq_sum (s := range n) (fun j hj => by simp only [a, ite_eq_right hj])]
  exact sum_congr rfl (fun i hi => ite_eq_left hi)

theorem recover_scalar (hs : ∀ n, 0 ≤ s n) (he : Tendsto e atTop (𝓝 0))
    {w : ℕ → ℝ} (hw : Summable w) (hp : ∀ i, 0 ≤ w i) (hc : ∑' i, w i < 1)
    (h : ∀ n, s n ≤ e n + ∑ j ∈ range n, w j*s (n/(j+2))) :
    Tendsto s atTop (𝓝 0) := by
  have nonneg : 0 ≤ ∑' i, w i := tsum_nonneg hp
  have hb : ∃ B, 0 ≤ B ∧ ∀ n, s n ≤ B := by
    apply bounded nonneg hc he hs
    intro n M hM pref
    refine (h n).trans (add_le_add le_rfl ?_)
    apply le_trans _ (mul_le_mul_of_nonneg_right (hw.sum_le_tsum (range n) (fun i _ => hp i)) hM)
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pref _ (Nat.div_le_self _ _)) (hp i)
  apply improve hs nonneg hc hb
  intro M hM hsmall ε hε
  let g := fun i => max 0 (s i - M)
  have lim : Tendsto g atTop (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [hsmall] with i hi
    exact (max_eq_left (sub_nonpos.mpr hi)).symm)
  have zero := vanish hw hp lim (fun _ => le_max_left _ _)
  have tot := he.add zero
  rw [add_zero] at tot
  filter_upwards [(tendsto_order.mp tot).2 _ hε] with n hn
  apply (h n).trans
  apply le_trans _ (add_le_add hn.le (mul_le_mul_of_nonneg_right
    (hw.sum_le_tsum (range n) (fun i _ => hp i)) hM))
  rw [add_assoc, sum_mul, ← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum ?_)
  intro j _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp j)
  exact sub_le_iff_le_add.mp (le_max_right _ _)

variable [Nonempty ι]

def maxNorm (b : ι → ℕ → ℂ) (n : ℕ) :=
  (univ : Finset ι).sup' univ_nonempty (fun i => ‖b i n‖)

theorem max_bound (b : ι → ℕ → ℂ) (n : ℕ) (i : ι) : ‖b i n‖ ≤ maxNorm b n :=
  le_sup' (fun r => ‖b r n‖) (mem_univ i)

theorem max_nonneg (b : ι → ℕ → ℂ) (n : ℕ) : 0 ≤ maxNorm b n := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (norm_nonneg _).trans (max_bound b n i)

theorem max_limit (b : ι → ℕ → ℂ) :
    Tendsto (maxNorm b) atTop (𝓝 0) ↔ ∀ i, Tendsto (b i) atTop (𝓝 0) := by
  constructor
  · intro h i
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun _ => norm_nonneg _) (fun n => max_bound b n i))
  intro h
  have lim : Tendsto (fun n => ∑ i, ‖b i n‖) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ (fun i _ => (h i).norm)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (max_nonneg b)
  intro n
  exact sup'_le _ _ (fun i hi => single_le_sum (fun _ _ => norm_nonneg _) hi)

theorem convolution (f b : ι → ℕ → ℂ) (a : ℕ → ℂ) (nextState : ℕ → ι → ι)
    (hs : Summable fun i => ‖a i‖) (hc : ∑' i, ‖a i‖ < 1)
    (eq : ∀ i n, f i n = b i n+∑ j ∈ range n, a j*b (nextState j i) (n/(j+2))) :
    (∀ i, Tendsto (f i) atTop (𝓝 0)) ↔ ∀ i, Tendsto (b i) atTop (𝓝 0) := by
  have bound (n : ℕ) (i : ι) : ‖f i n - b i n‖ ≤
      ∑ j ∈ range n, ‖a j‖ * maxNorm b (n/(j+2)) := by
    rw [eq, add_sub_cancel_left]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro j _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (max_bound b _ _) (norm_nonneg _)
  rw [← max_limit, ← max_limit]
  constructor
  · intro h
    apply recover_scalar (max_nonneg b) h hs (fun _ => norm_nonneg _) hc
    intro n
    apply sup'_le
    intro i _
    exact (norm_le_norm_add_norm_sub (f i n) (b i n)).trans
      (add_le_add (max_bound f n i) (bound n i))
  intro h
  have lim := h.add (vanish hs (fun _ => norm_nonneg _) h (max_nonneg b))
  rw [add_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (max_nonneg f)
  intro n
  apply sup'_le
  intro i _
  exact (norm_le_insert' (f i n) (b i n)).trans (add_le_add (max_bound b n i) (bound n i))

end HarmonicFilters
end
end

theorem Conjectures.ArxivProblems.FiniteExclusionTestsForDilations :
  (by
  classical
  exact ∀ (I K : Type) [Fintype I] [Fintype K] [DecidableEq I] (z : I)
    (f : I → ℕ → ℂ) (b : I → I → ℕ → ℂ) (p : I → ℕ) (m : I → K → ℕ)
    (a : I → ℂ) (w : I → K → ℂ) (A : I → I → I) (J : I → K → I → I) (d : ℕ),
    (∀ i, 0 < p i) → (∀ i, p i ≤ d) → (∀ i j, 0 < m i j) → (∀ i j, p i*m i j ≤ d) →
    (∀ i, a i ≠ 0) → (∀ i, A i z = i) →
    (∀ i, ‖a i‖ + ∑ j, ‖w i j‖ ≤ 5/16) →
    (∀ i, (∑ j, ‖w i j‖) ≤ ‖a i‖/4) →
    (∀ i r n, f r n = b i r n +
      (a i * b i (A i r) (n/p i) + ∑ j, w i j * b i (J i j r) (n/(p i*m i j)))) →
    Filter.Tendsto (f z) Filter.atTop (nhds 0) →
    (∀ i, i ≠ z → Filter.Tendsto (b i z) Filter.atTop (nhds 0)) →
    (∀ i r, Filter.Tendsto (b i r) Filter.atTop (nhds 0)) ∧ ∀ r, Filter.Tendsto (f r) Filter.atTop (nhds 0)) := by
  intro I K _ _ _ z f b p m a w A J d
  exact HarmonicFilters.exclusions z f b p m a w A J d
