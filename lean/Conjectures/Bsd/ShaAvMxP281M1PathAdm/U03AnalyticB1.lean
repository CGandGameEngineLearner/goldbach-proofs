import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U03AnalyticA

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.W

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Analytic/Convergence.lean -/
private lemma stdExistsBetween {α : Type*} [LinearOrder α] [DenselyOrdered α] {a b : α} (h : a < b) : ∃ c, a < c ∧ c < b := exists_between h
/-!
# Convergence from coefficient bounds
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.World

open MvPowerSeries
variable {ι : Type*} (w : World) {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}

open Filter Topology

lemma dense_values {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ z, a < w.v z ∧ w.v z < b := by
  obtain ⟨c, hc, hcb⟩ := stdExistsBetween hab
  obtain ⟨z, h, h'⟩ := w.exists_between (ha.trans_lt hc) hcb
  exact ⟨z, hc.trans h, h'⟩

/-! ### Truncations -/

/-- Finite set truncation of a power series. -/
def truncPoly (t : Finset (ι →₀ ℕ)) (F : MvPowerSeries ι ℂ) : MvPolynomial ι ℂ :=
  ∑ d ∈ t, MvPolynomial.monomial d (coeff d F)

lemma coeff_truncPoly [DecidableEq ι] (t : Finset (ι →₀ ℕ)) (F : MvPowerSeries ι ℂ)
    (d : ι →₀ ℕ) : (truncPoly t F).coeff d = if d ∈ t then coeff d F else 0 := by
  simp [truncPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]

lemma coeff_truncPoly_of_mem {t : Finset (ι →₀ ℕ)} (F : MvPowerSeries ι ℂ)
    {d : ι →₀ ℕ} (hd : d ∈ t) : (truncPoly t F).coeff d = coeff d F := by
  classical
  simp [coeff_truncPoly, hd]

lemma eval_truncPoly (t : Finset (ι →₀ ℕ)) (F : MvPowerSeries ι ℂ) (x : ι → ℂ) :
    (truncPoly t F).eval x = ∑ d ∈ t, coeff d F * monomialValue d x := by
  simp only [truncPoly, map_sum, MvPolynomial.eval_monomial, monomialValue]

/-- Coefficient bound at the given radii. -/
def CoeffBound (r : ι → ℝ) (F : MvPowerSeries ι ℂ) (B : ℝ) : Prop :=
  ∀ d, w.v (coeff d F) * monomialValue d r ≤ B

variable {w}

lemma Sums.limit {a : ℂ} (ha : w.Sums F x a) :
    w.Limit atTop (fun t => (truncPoly t F).eval x) a := by
  simpa only [eval_truncPoly] using (sums_iff.mp ha).limit

lemma CoeffBound.mono (h : w.CoeffBound r F B) {B' : ℝ} (h' : B ≤ B') :
    w.CoeffBound r F B' := fun d => (h d).trans h'

lemma CoeffBound.restrict (h : w.CoeffBound r F B) (hs : ∀ i, 0 ≤ s i) (hsr : s ≤ r) :
    w.CoeffBound s F B :=
  fun d => (mul_le_mul_of_nonneg_left (monomialValue_mono d hs hsr) (w.v.nonneg _)).trans (h d)

lemma CoeffBound.nonneg (h : w.CoeffBound r F B) : 0 ≤ B := by
  exact (w.v.nonneg (constantCoeff F)).trans (by simpa [monomialValue] using h 0)

lemma Sums.coeffBound {a : ℂ} (ha : w.Sums F x a) :
    ∃ B, w.CoeffBound (fun i => w.v (x i)) F B := by
  simpa only [CoeffBound, map_mul, v_monomialValue] using (sums_iff.mp ha).term_bound

lemma Converges.coeffBound (h : w.Converges r F) (hs : ∀ i, 0 ≤ s i)
    (hsr : ∀ i, s i < r i) : ∃ B, w.CoeffBound s F B := by
  choose x hx hx' using fun i => w.dense_values (hs i) (hsr i)
  obtain ⟨B, hB⟩ := (h.hasSeries x hx').coeffBound
  exact ⟨B, hB.restrict hs fun i => (hx i).le⟩

/-! ### Geometric decay -/

lemma CoeffBound.term_le (h : w.CoeffBound r F B) (hx : x ∈ w.cdisc r) (d : ι →₀ ℕ) :
    w.v (coeff d F * monomialValue d x) ≤ B := by
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left (v_monomialValue_le d hx) (w.v.nonneg _)).trans (h d)

lemma CoeffBound.term_le_mul (h : w.CoeffBound r F B)
    {a : ℝ} (ha : 0 ≤ a) (hx : x ∈ w.cdisc (fun i => a * r i)) (d : ι →₀ ℕ) :
    w.v (coeff d F * monomialValue d x) ≤ B * a ^ d.degree := by
  rw [map_mul]
  apply (mul_le_mul_of_nonneg_left (v_monomialValue_le d hx) (w.v.nonneg _)).trans
  rw [monomialValue_mul, monomialValue_const, mul_comm (a ^ _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h d) (pow_nonneg ha _)

variable [Finite ι]

lemma sum_pow_degree_le {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (s : Finset (ι →₀ ℕ)) :
    ∑ d ∈ s, a ^ d.degree ≤ (1 - a)⁻¹ ^ Nat.card ι := by
  classical
  letI := Fintype.ofFinite ι
  let t (i : ι) := s.image (fun d => d i)
  let u := s.image (fun d : ι →₀ ℕ => ⇑d)
  have hsub : u ⊆ Fintype.piFinset t := by
    intro f hf
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hf
    exact Fintype.mem_piFinset.mpr fun _ => Finset.mem_image_of_mem _ hd
  calc
    _ = ∑ f ∈ u, ∏ i, a ^ f i := by
      rw [Finset.sum_image DFunLike.coe_injective.injOn]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← monomialValue_const, monomialValue, Finsupp.prod_pow]
    _ ≤ ∑ f ∈ Fintype.piFinset t, ∏ i, a ^ f i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∏ i, ∑ n ∈ t i, a ^ n := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ _i : ι, (1 - a)⁻¹ := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      have hs := hasSum_geometric_of_lt_one ha ha'
      rw [← hs.tsum_eq]
      exact hs.summable.sum_le_tsum _ (fun _ _ => pow_nonneg ha _)
    _ = _ := by simp [Nat.card_eq_fintype_card]

lemma summable_pow_degree {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    Summable (fun d : ι →₀ ℕ => a ^ d.degree) :=
  summable_of_sum_le (fun _ => pow_nonneg ha _) (sum_pow_degree_le ha ha')

lemma CoeffBound.converges (h : w.CoeffBound r F B) : w.Converges r F := by
  intro x hx
  obtain ⟨a, ha, ha', hx⟩ := w.exists_disc_mul hx
  exact exists_hasSum ((summable_pow_degree ha.le ha').mul_left B)
    (h.term_le_mul ha.le (w.disc_subset_cdisc hx))

lemma converges_iff_coeffBound :
    w.Converges r F ↔
      ∀ s : ι → ℝ, (∀ i, 0 < s i) → (∀ i, s i < r i) → ∃ B, w.CoeffBound s F B := by
  constructor
  · exact fun h _ hs => h.coeffBound fun i => (hs i).le
  · intro h x hx
    obtain ⟨s, hs, hx'⟩ := w.exists_disc hx
    obtain ⟨_, hB⟩ := h s (w.disc_pos hx') hs
    exact hB.converges x hx'

/-- Uniform approximation by part sums, uniformly in the series
subject only to a coefficient bound on a larger disc. -/
lemma eventually_trunc (w : World) (hsr : ∀ i, s i < r i) (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ F : MvPowerSeries ι ℂ, w.CoeffBound r F B →
      ∀ x ∈ w.cdisc s, w.v ((truncPoly t F).eval x - w.sum F x) ≤ ε := by
  classical
  obtain ⟨a, ha, ha', has⟩ := exists_mul hsr
  obtain ⟨t₀, ht₀⟩ := summable_iff_vanishing.mp
    ((summable_pow_degree (ι := ι) ha.le ha').mul_left B) _ (gt_mem_nhds he)
  filter_upwards [eventually_ge_atTop t₀] with t ht F hF x hx
  have hl := (hF.converges.hasSeries x (w.cdisc_subset_disc hsr hx)).limit
  rw [w.v.map_sub]
  apply le_of_tendsto (hl.sub (limit_const (a := (truncPoly t F).eval x))).norm
  filter_upwards [eventually_ge_atTop t] with u hu
  rw [eval_truncPoly, eval_truncPoly, ← Finset.sum_sdiff_eq_sub hu]
  apply (w.triangle_sum _ _).trans
  have hx' := w.disc_subset_cdisc (w.cdisc_subset_disc has hx)
  apply (Finset.sum_le_sum (fun d _ => hF.term_le_mul ha.le hx' d)).trans
  exact le_of_lt (ht₀ _ (Finset.disjoint_left.mpr fun _ hd hd' =>
    (Finset.mem_sdiff.mp hd).2 (ht hd')))

lemma HasSeries.eventually_trunc (hf : w.HasSeries r f F) (hs : ∀ i, s i < r i)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x ∈ w.cdisc s, w.v ((truncPoly t F).eval x - f x) ≤ ε := by
  by_cases h : ∀ i, 0 ≤ s i
  · choose r' h₁ h₂ using fun i => stdExistsBetween (hs i)
    obtain ⟨B, hB⟩ := hf.converges.coeffBound (fun i => (h i).trans (h₁ i).le) h₂
    filter_upwards [w.eventually_trunc h₁ B he] with t ht x hx
    rw [← hf.sum_eq (w.cdisc_subset_disc hs hx)]
    exact ht F hB x hx
  · exact Eventually.of_forall fun _ _ hx => (h (w.cdisc_nonneg hx)).elim

lemma HasSeries.analytic (hf : w.HasSeries r f F) : w.Analytic r f := by
  intro s hs ε he
  obtain ⟨_, ht⟩ := (hf.eventually_trunc hs he).exists
  exact ⟨_, ht⟩

lemma Converges.analytic (h : w.Converges r F) : w.Analytic r (w.sum F) :=
  h.hasSeries.analytic

/-! ### Coefficientwise limits -/

variable {α : Type*} {l : Filter α} [l.NeBot] {P : α → MvPowerSeries ι ℂ}

omit [Finite ι] in
lemma coeffBound_of_limit (h : ∀ᶠ a in l, w.CoeffBound r (P a) B)
    (hc : ∀ d, w.Limit l (fun a => coeff d (P a)) (coeff d F)) : w.CoeffBound r F B := by
  intro d
  exact le_of_tendsto ((hc d).norm.mul_const _) (h.mono fun _ ha => ha d)

lemma limit_sum_of_coeffBound (h : ∀ᶠ a in l, w.CoeffBound r (P a) B)
    (hc : ∀ d, w.Limit l (fun a => coeff d (P a)) (coeff d F)) (hx : x ∈ w.disc r) :
    w.Limit l (fun a => w.sum (P a) x) (w.sum F x) := by
  have hF := coeffBound_of_limit h hc
  refine limit_iff.mpr fun ε he => ?_
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨t, ht⟩ := (w.eventually_trunc hx B he').exists
  let y (A : MvPowerSeries ι ℂ) := (truncPoly t A).eval x
  have hl : w.Limit l (fun a => y (P a)) (y F) := by
    simp only [y, eval_truncPoly]
    exact limit_sum t fun d _ => (hc d).mul limit_const
  filter_upwards [h, limit_iff.mp hl _ he'] with a ha hy
  apply (w.v.sub_le _ (y (P a)) _).trans
  rw [w.v.map_sub]
  have hx' : x ∈ w.cdisc (fun i => w.v (x i)) := fun _ => le_rfl
  calc
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := add_le_add (ht _ ha _ hx')
      ((w.v.sub_le _ (y F) _).trans (add_le_add hy (ht _ hF _ hx')))
    _ = ε := by ring

end Conjectures.Bsd.ShaAvCoarseV1.World
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Analytic/Cauchy.lean -/
/-!
# Cauchy coefficient estimates and uniqueness
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.World

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

private lemma separating [Fintype ι] (t : Finset (ι →₀ ℕ)) :
    ∃ k : ι → ℕ, Set.InjOn (fun d : ι →₀ ℕ => ∑ i, k i * d i) t := by
  classical
  have aux (s : Finset ι) : ∃ k : ι → ℕ, ∀ d ∈ t, ∀ e ∈ t,
      (∑ i ∈ s, k i * d i) = ∑ i ∈ s, k i * e i → ∀ i ∈ s, d i = e i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨k, hk⟩ := ih
      let N := (t.sup fun d => d i) + 1
      have hm d (hd : d ∈ t) : d i < N :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun d => d i) hd)
      let k' j := if j = i then 1 else N * k j
      have eq (d : ι →₀ ℕ) :
          (∑ j ∈ insert i s, k' j * d j) = d i + N * (∑ j ∈ s, k j * d j) := by
        rw [Finset.sum_insert hi, show k' i = 1 by simp [k'], one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have : j ≠ i := by rintro rfl; contradiction
        simp [k', this, mul_assoc]
      refine ⟨k', fun d hd e he h => ?_⟩
      rw [eq, eq] at h
      have hi' : d i = e i := by
        simpa [Nat.mod_eq_of_lt (hm _ hd), Nat.mod_eq_of_lt (hm _ he)] using
          congrArg (· % N) h
      rw [hi', add_right_inj, mul_right_inj' (Nat.succ_ne_zero _)] at h
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hi'
      · exact hk d hd e he h j hj
  obtain ⟨k, hk⟩ := aux Finset.univ
  exact ⟨k, fun _ hd _ he h =>
    DFunLike.ext _ _ fun i => hk _ hd _ he h i (Finset.mem_univ _)⟩

variable [Finite ι]

lemma cauchy_poly_torus (w : World) (p : MvPolynomial ι ℂ) (x : ι → ℂ)
    (h : ∀ y, (∀ i, w.v (y i) = w.v (x i)) → w.v (p.eval y) ≤ B) (d : ι →₀ ℕ) :
    w.v (p.coeff d * monomialValue d x) ≤ B := by
  by_cases hd : d ∈ p.support
  · letI := Fintype.ofFinite ι
    obtain ⟨k, hk⟩ := separating p.support
    let m (e : ι →₀ ℕ) := ∑ i, k i * e i
    let c (e : ι →₀ ℕ) := p.coeff e * monomialValue e x
    have bound (z : ℂ) (hz : w.v z = w.v 1) :
        w.v (∑ e ∈ p.support, c e * z ^ m e) ≤ B := by
      have eq : (∑ e ∈ p.support, c e * z ^ m e) = p.eval (fun i => x i * z ^ k i) := by
        rw [MvPolynomial.eval_eq']
        simp only [c, monomialValue, Finsupp.prod_pow, mul_pow, Finset.prod_mul_distrib,
          ← pow_mul, Finset.prod_pow_eq_pow_sum, m, mul_assoc]
      rw [eq]
      exact h _ fun i => by simp [hz]
    simpa only [one_pow, mul_one] using w.cauchy p.support m c hk 1 bound hd
  · have hz : p.coeff d = 0 := by simpa using hd
    rw [hz, zero_mul, map_zero]
    exact (w.v.nonneg _).trans (h x fun _ => rfl)

/-- Cauchy's estimate, assuming a bound on just a single polytorus. -/
lemma HasSeries.cauchy_torus (hf : w.HasSeries r f F) (hx : x ∈ w.disc r)
    (h : ∀ y, (∀ i, w.v (y i) = w.v (x i)) → w.v (f y) ≤ B) (d : ι →₀ ℕ) :
    w.v (coeff d F * monomialValue d x) ≤ B := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨t, hd, ht⟩ := ((eventually_finset_mem_atTop d).and
    (hf.eventually_trunc hx he)).exists
  rw [← coeff_truncPoly_of_mem F hd]
  refine w.cauchy_poly_torus _ _ (fun y hy => ?_) d
  rw [add_comm]
  exact (show w.v _ ≤ _ by simpa using w.v.sub_le ((truncPoly t F).eval y) (f y) 0).trans
    (add_le_add (ht y fun i => (hy i).le) (h y hy))

lemma Gauss.coeffBound (hF : w.Gauss r F B) (hr : ∀ i, 0 < r i) :
    w.CoeffBound r F B := by
  intro d
  let φ (a : ℝ) := w.v (coeff d F) * (a ^ d.degree * monomialValue d r)
  have hφ : Continuous φ := by unfold φ; fun_prop
  suffices φ 1 ≤ B from by simpa [φ] using this
  apply le_of_tendsto (hφ.continuousWithinAt (s := Set.Iio 1))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with a ha ha'
  change 0 < a at ha
  change a < 1 at ha'
  choose x hx hx' using fun i => w.dense_values (mul_pos ha (hr i)).le
    (show a * r i < r i from mul_lt_of_lt_one_left (hr i) ha')
  have h := hF.converges.hasSeries.cauchy_torus hx'
    (fun y hy => hF.bound y fun i => (hy i).trans_lt (hx' i)) d
  rw [map_mul, v_monomialValue] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (w.v.nonneg _)) h
  rw [← monomialValue_const, ← monomialValue_mul]
  exact monomialValue_mono d (fun i => (mul_pos ha (hr i)).le) fun i => (hx i).le

lemma Gauss.coeff (hF : w.Gauss r F B) (hr : ∀ i, 0 < r i) (d : ι →₀ ℕ) :
    w.v (coeff d F) * d.prod (fun i n => r i ^ n) ≤ B :=
  hF.coeffBound hr d

lemma Gauss.coeff_uniform {r : ℝ} (hF : w.Gauss (fun _ => r) F B) (hr : 0 < r)
    (d : ι →₀ ℕ) : w.v (MvPowerSeries.coeff d F) * r ^ d.degree ≤ B := by
  rw [← monomialValue_const]
  exact hF.coeffBound (fun _ => hr) d

lemma Gauss.eq_zero {F : MvPowerSeries ι ℂ} (hF : w.Gauss r F 0)
    (hr : ∀ i, 0 < r i) : F = 0 := by
  ext d
  have hv : w.v (MvPowerSeries.coeff d F) ≤ 0 := le_of_mul_le_mul_right
    (by rw [zero_mul]; exact hF.coeffBound hr d) (monomialValue_pos d hr)
  simpa using le_antisymm hv (w.v.nonneg _)

omit [Finite ι] in
lemma HasSeries.sub (hf : w.HasSeries r f F) (hg : w.HasSeries r g G) :
    w.HasSeries r (fun x => f x - g x) (F - G) := by
  intro x hx
  rw [sums_iff, hasSum_iff]
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
  exact (sums_iff.mp (hf x hx)).limit.sub (sums_iff.mp (hg x hx)).limit

lemma HasSeries.unique (hf : w.HasSeries r f F) (hg : w.HasSeries r f G)
    (hr : ∀ i, 0 < r i) : F = G :=
  sub_eq_zero.mp (((hf.sub hg).gauss (B := 0) (fun _ _ => by simp)).eq_zero hr)

lemma HasSeries.unique_of_disc (hf : w.HasSeries r f F) (hg : w.HasSeries s f G)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) : F = G :=
  (hf.restrict (s := r ⊓ s) inf_le_left).unique (hg.restrict inf_le_right)
    fun i => lt_min (hr i) (hs i)

lemma HasSeries.series_eq (hf : w.HasSeries r f F) (hr : ∀ i, 0 < r i) :
    w.series f = F := by
  have : ∃ s, (∀ i, 0 < s i) ∧ w.HasSeries s f (w.series f) :=
    Classical.epsilon_spec (show ∃ G s, (∀ i, 0 < s i) ∧ w.HasSeries s f G from ⟨F, r, hr, hf⟩)
  obtain ⟨_, hs, hg⟩ := this
  exact hg.unique_of_disc hf hs hr

lemma Converges.ext (hF : w.Converges r F) (hG : w.Converges r G)
    (hr : ∀ i, 0 < r i) (h : ∀ x ∈ w.disc r, w.sum F x = w.sum G x) : F = G :=
  (hF.hasSeries.congr (fun x => h x)).unique hG.hasSeries hr

lemma Converges.series_sum (hF : w.Converges r F) (hr : ∀ i, 0 < r i) :
    w.series (w.sum F) = F :=
  hF.hasSeries.series_eq hr

/-! ### Stability of Gauss bounds under limits -/

omit [Finite ι] in
lemma Gauss.of_pos (h : (∀ i, 0 < r i) → w.Gauss r F B) : w.Gauss r F B :=
  ⟨fun _ hx => (h (w.disc_pos hx)).converges _ hx,
    fun _ hx => (h (w.disc_pos hx)).bound _ hx⟩

variable {α : Type*} {l : Filter α} [l.NeBot] {P : α → MvPowerSeries ι ℂ}

lemma limit_sum_of_gauss (h : ∀ᶠ a in l, w.Gauss r (P a) B)
    (hc : ∀ d, w.Limit l (fun a => coeff d (P a)) (coeff d F)) (hx : x ∈ w.disc r) :
    w.Limit l (fun a => w.sum (P a) x) (w.sum F x) :=
  limit_sum_of_coeffBound (h.mono fun _ ha => ha.coeffBound (w.disc_pos hx)) hc hx

lemma gauss_of_limit (h : ∀ᶠ a in l, w.Gauss r (P a) B)
    (hc : ∀ d, w.Limit l (fun a => coeff d (P a)) (coeff d F)) : w.Gauss r F B := by
  refine Gauss.of_pos fun hr => ⟨?_, fun x hx => ?_⟩
  · exact (coeffBound_of_limit (h.mono fun _ ha => ha.coeffBound hr) hc).converges
  · exact le_of_tendsto (limit_sum_of_gauss h hc hx).norm
      (h.mono fun _ ha => ha.bound x hx)

lemma gauss_limit (w : World) (h : ∀ᶠ a in l, w.Gauss r (P a) B)
    (hc : ∀ d, ∀ᶠ a in l, coeff d (P a) = coeff d F) : w.Gauss r F B :=
  gauss_of_limit h (fun d => limit_const.congr (EventuallyEq.symm (hc d)))

lemma hasSeries_of_limit (h : ∀ᶠ a in l, w.Gauss r (P a) B)
    (hc : ∀ d, w.Limit l (fun a => coeff d (P a)) (coeff d F))
    (hv : ∀ x ∈ w.disc r, w.Limit l (fun a => w.sum (P a) x) (f x)) :
    w.HasSeries r f F :=
  (gauss_of_limit h hc).converges.hasSeries.congr fun _ hx =>
    (limit_sum_of_gauss h hc hx).unique (hv _ hx)

omit [Finite ι] in
lemma hasSeries_of_smaller
    (h : ∀ s : ι → ℝ, (∀ i, 0 < s i) → (∀ i, s i < r i) → w.HasSeries s f F) :
    w.HasSeries r f F := by
  intro x hx
  obtain ⟨s, hs, hx⟩ := w.exists_disc hx
  exact h s (w.disc_pos hx) hs x hx

end Conjectures.Bsd.ShaAvCoarseV1.World
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Analytic/Representation.lean -/
/-!
# Analytic functions and power series
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.World

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

lemma v_le_of_approx {x y : ℂ} {ε : ℝ} (h : w.v (x - y) ≤ ε) (hy : w.v y ≤ B) :
    w.v x ≤ B + ε := by
  simpa [add_comm] using (w.v.add_le (x - y) y).trans (add_le_add h hy)

lemma PolyApprox.bounded_on {S : Set (ι → ℂ)} (hf : w.PolyApprox S f)
    (hS : S ⊆ w.cdisc r) :
    ∃ B, ∀ x ∈ S, w.v (f x) ≤ B := by
  obtain ⟨p, hp⟩ := hf 1 zero_lt_one
  refine ⟨(∑ d ∈ p.support, w.v (p.coeff d) * monomialValue d r) + 1, fun x hx => ?_⟩
  apply v_le_of_approx (y := p.eval x) (by rw [w.v.map_sub]; exact hp x hx)
  rw [MvPolynomial.eval_eq]
  refine (w.triangle_sum _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left (v_monomialValue_le d (hS hx)) (w.v.nonneg _)

lemma PolyApprox.bounded (hf : w.PolyApprox (w.cdisc r) f) :
    ∃ B, ∀ x ∈ w.cdisc r, w.v (f x) ≤ B :=
  hf.bounded_on Set.Subset.rfl

lemma Analytic.bounded (hf : w.Analytic r f) (hs : ∀ i, s i < r i) :
    ∃ B, ∀ x ∈ w.cdisc s, w.v (f x) ≤ B :=
  (hf s hs).bounded

variable [Finite ι]

lemma Converges.exists_gauss (hF : w.Converges r F) (hs : ∀ i, s i < r i) :
    ∃ B, w.Gauss s F B := by
  obtain ⟨B, h⟩ := hF.analytic.bounded hs
  exact ⟨B, hF.restrict (fun i => (hs i).le), fun _ hx => h _ (w.disc_subset_cdisc hx)⟩

private lemma hasSeries_of_uniform_approx {α : Type*} {l : Filter α} [l.NeBot]
    {P : α → MvPowerSeries ι ℂ} (hr : ∀ i, 0 < r i)
    (h : ∀ a, w.Converges r (P a)) (hb : ∀ x ∈ w.disc r, w.v (f x) ≤ B)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ x ∈ w.disc r, w.v (w.sum (P a) x - f x) ≤ ε) :
    ∃ F, w.HasSeries r f F := by
  have hlim (d : ι →₀ ℕ) : ∃ c, w.Limit l (fun a => coeff d (P a)) c := by
    refine exists_limit fun ε he => ?_
    have he' := half_pos (mul_pos he (monomialValue_pos d hr))
    refine ⟨_, hu _ he', fun a ha b hb' => ?_⟩
    have hg : w.Gauss r (P a - P b) (ε * monomialValue d r) := by
      refine ((h a).hasSeries.sub (h b).hasSeries).gauss fun x hx => ?_
      apply (w.v.sub_le _ (f x) _).trans
      rw [w.v.map_sub (f x)]
      exact (add_le_add (ha x hx) (hb' x hx)).trans_eq (add_halves _)
    apply le_of_mul_le_mul_right _ (monomialValue_pos d hr)
    rw [← map_sub]
    exact hg.coeffBound hr d
  choose c hc using hlim
  have hg : ∀ᶠ a in l, w.Gauss r (P a) (B + 1) :=
    (hu 1 zero_lt_one).mono fun a ha =>
      ⟨h a, fun _ hx => v_le_of_approx (ha _ hx) (hb _ hx)⟩
  exact ⟨c, hasSeries_of_limit hg hc fun _ hx =>
    limit_iff.mpr fun ε he => (hu ε he).mono fun _ ha => ha _ hx⟩

lemma PolyApprox.hasSeries_disc (hf : w.PolyApprox (w.disc r) f) :
    w.HasSeries r f (w.series f) := by
  refine HasSeries.of_pos fun hr => ?_
  obtain ⟨u, _, hu, hu'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose p hp using fun n => hf _ (hu n)
  obtain ⟨B, hb⟩ := hf.bounded_on w.disc_subset_cdisc
  obtain ⟨F, hF⟩ := hasSeries_of_uniform_approx (l := atTop)
    hr (fun n => w.converges_poly r (p n)) hb (by
      intro ε he
      filter_upwards [hu'.eventually (gt_mem_nhds he)] with n hn x hx
      rw [sum_poly]
      exact (hp n x hx).trans (le_of_lt hn))
  rwa [hF.series_eq hr]

lemma PolyApprox.hasSeries (hf : w.PolyApprox (w.cdisc r) f) :
    w.HasSeries r f (w.series f) :=
  (hf.restrict w.disc_subset_cdisc).hasSeries_disc

/-- Each analytic function is given by a single power series on the
whole polydisc. -/
lemma Analytic.hasSeries (hf : w.Analytic r f) : w.HasSeries r f (w.series f) :=
  hasSeries_of_smaller fun _ _ hs => (hf _ hs).hasSeries

lemma analytic_iff_hasSeries : w.Analytic r f ↔ w.HasSeries r f (w.series f) :=
  ⟨Analytic.hasSeries, HasSeries.analytic⟩

lemma analytic_iff_exists : w.Analytic r f ↔ ∃ F, w.HasSeries r f F :=
  ⟨fun hf => ⟨_, hf.hasSeries⟩, fun ⟨_, h⟩ => h.analytic⟩

lemma Analytic.converges (hf : w.Analytic r f) : w.Converges r (w.series f) :=
  hf.hasSeries.converges

lemma Analytic.sum_series (hf : w.Analytic r f) (hx : x ∈ w.disc r) :
    w.sum (w.series f) x = f x :=
  hf.hasSeries.sum_eq hx

lemma Analytic.constantCoeff_series (hf : w.Analytic r f) (hr : ∀ i, 0 < r i) :
    constantCoeff (w.series f) = f 0 :=
  hf.hasSeries.constantCoeff hr

lemma Analytic.gauss (hf : w.Analytic r f) (hb : ∀ x ∈ w.disc r, w.v (f x) ≤ B) :
    w.Gauss r (w.series f) B :=
  hf.hasSeries.gauss hb

omit [Finite ι] in
lemma polyApprox_of_approx {S : Set (ι → ℂ)}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, w.PolyApprox S g ∧ ∀ x ∈ S, w.v (g x - f x) ≤ ε) :
    w.PolyApprox S f := by
  intro ε he
  obtain ⟨g, hg, hg'⟩ := h _ (half_pos he)
  obtain ⟨p, hp⟩ := hg _ (half_pos he)
  exact ⟨p, fun x hx => (w.v.sub_le _ (g x) _).trans <|
    (add_le_add (hp x hx) (hg' x hx)).trans_eq (add_halves ε)⟩

omit [Finite ι] in
lemma analytic_of_approx
    (h : ∀ s : ι → ℝ, (∀ i, 0 < s i) → (∀ i, s i < r i) → ∀ ε : ℝ, 0 < ε →
      ∃ g, w.Analytic s g ∧ ∀ x ∈ w.disc s, w.v (g x - f x) ≤ ε) :
    w.Analytic r f := by
  refine Analytic.of_pos fun hr t ht => ?_
  choose s hs hs' using fun i => stdExistsBetween (max_lt (hr i) (ht i))
  have hts i := (max_lt_iff.mp (hs i)).2
  refine polyApprox_of_approx fun ε he => ?_
  obtain ⟨g, hg, hg'⟩ := h s (fun i => (max_lt_iff.mp (hs i)).1) hs' ε he
  exact ⟨g, hg t hts, fun _ hx => hg' _ (w.cdisc_subset_disc hts hx)⟩

end Conjectures.Bsd.ShaAvCoarseV1.World
end
end
