import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U03AnalyticB1

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.W

namespace Conjectures.Bsd.ShaAvCoarseV1.World
lemma loss_cases (w : World) (r : ℝ) :
    (w.loss r = r ∧ ¬ Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v) ∨
    (w.loss r = 1 ∧ Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v) := by
  cases w with
  | inf g =>
    refine .inl ⟨rfl, fun h => ?_⟩
    have := h.na 1 1
    simp [v_inf] at this
    norm_num at this
  | fin _ => exact .inr ⟨rfl, inferInstance⟩
end Conjectures.Bsd.ShaAvCoarseV1.World

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Analytic/Algebra.lean -/
/-!
# Ring operations on analytic functions and series
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.World

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

lemma HasSeries.neg (hf : w.HasSeries r f F) :
    w.HasSeries r (fun x => -f x) (-F) := by
  simpa using (w.hasSeries_zero r).sub hf

lemma HasSeries.add (hf : w.HasSeries r f F) (hg : w.HasSeries r g G) :
    w.HasSeries r (fun x => f x + g x) (F + G) := by
  simpa using hf.sub hg.neg

lemma limit_coeff_truncPoly (w : World) (F : MvPowerSeries ι ℂ) (d : ι →₀ ℕ) :
    w.Limit atTop (fun t => coeff d (truncPoly t F : MvPowerSeries ι ℂ)) (coeff d F) :=
  limit_const.congr ((eventually_finset_mem_atTop d).mono fun _ hd =>
    (coeff_truncPoly_of_mem F hd).symm)

lemma Converges.bound_trunc [Finite ι] (hF : w.Converges r F) (hs : ∀ i, s i < r i) :
    ∃ B, ∀ᶠ t in atTop, ∀ x ∈ w.cdisc s, w.v ((truncPoly t F).eval x) ≤ B := by
  obtain ⟨B, hB⟩ := hF.analytic.bounded hs
  exact ⟨B + 1, (hF.hasSeries.eventually_trunc hs zero_lt_one).mono fun _ ht x hx =>
    v_le_of_approx (ht x hx) (hB x hx)⟩

/-- Multiplicativity of series expansions. -/
lemma HasSeries.mul [Finite ι] (hf : w.HasSeries r f F) (hg : w.HasSeries r g G) :
    w.HasSeries r (fun x => f x * g x) (F * G) := by
  classical
  refine hasSeries_of_smaller fun s _ hs => ?_
  obtain ⟨A, hA⟩ := hf.converges.bound_trunc hs
  obtain ⟨B, hB⟩ := hg.converges.bound_trunc hs
  refine hasSeries_of_limit (l := atTop) (B := A * B)
    (P := fun t => ↑(truncPoly t F * truncPoly t G)) ?_ ?_ ?_
  · filter_upwards [hA, hB] with t ha hb
    refine (w.hasSeries_poly s _).gauss fun x hx => ?_
    rw [map_mul, map_mul]
    have hx' := w.disc_subset_cdisc hx
    exact mul_le_mul (ha x hx') (hb x hx') (w.v.nonneg _)
      ((w.v.nonneg _).trans (ha x hx'))
  · intro d
    simp only [MvPolynomial.coe_mul, coeff_mul]
    exact limit_sum _ fun _ _ =>
      (w.limit_coeff_truncPoly F _).mul (w.limit_coeff_truncPoly G _)
  · intro x hx
    simp only [sum_poly, map_mul]
    have hx' := w.disc_mono (fun i => (hs i).le) hx
    exact (hf _ hx').limit.mul (hg _ hx').limit

lemma HasSeries.pow [Finite ι] (hf : w.HasSeries r f F) (n : ℕ) :
    w.HasSeries r (fun x => f x ^ n) (F ^ n) := by
  induction n with
  | zero => simpa using w.hasSeries_one r
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma Converges.neg (hf : w.Converges r F) :
    w.Converges r (-F) :=
  (hf.hasSeries.neg).converges

lemma Converges.sum_neg (hf : w.Converges r F)
    (hx : x ∈ w.disc r) :
    w.sum (-F) x = -w.sum F x :=
  (hf.hasSeries.neg).sum_eq hx

lemma Analytic.neg [Finite ι] (hf : w.Analytic r f) :
    w.Analytic r (fun x => -f x) :=
  (hf.hasSeries.neg).analytic

lemma Converges.add (hf : w.Converges r F) (hg : w.Converges r G) :
    w.Converges r (F + G) :=
  (hf.hasSeries.add hg.hasSeries).converges

lemma Converges.sum_add (hf : w.Converges r F) (hg : w.Converges r G)
    (hx : x ∈ w.disc r) :
    w.sum (F + G) x = w.sum F x + w.sum G x :=
  (hf.hasSeries.add hg.hasSeries).sum_eq hx

lemma Analytic.add [Finite ι] (hf : w.Analytic r f) (hg : w.Analytic r g) :
    w.Analytic r (fun x => f x + g x) :=
  (hf.hasSeries.add hg.hasSeries).analytic

lemma Converges.sub (hf : w.Converges r F) (hg : w.Converges r G) :
    w.Converges r (F - G) :=
  (hf.hasSeries.sub hg.hasSeries).converges

lemma Converges.sum_sub (hf : w.Converges r F) (hg : w.Converges r G)
    (hx : x ∈ w.disc r) :
    w.sum (F - G) x = w.sum F x - w.sum G x :=
  (hf.hasSeries.sub hg.hasSeries).sum_eq hx

lemma Analytic.sub [Finite ι] (hf : w.Analytic r f) (hg : w.Analytic r g) :
    w.Analytic r (fun x => f x - g x) :=
  (hf.hasSeries.sub hg.hasSeries).analytic

lemma Converges.mul [Finite ι] (hf : w.Converges r F) (hg : w.Converges r G) :
    w.Converges r (F * G) :=
  (hf.hasSeries.mul hg.hasSeries).converges

lemma Converges.sum_mul [Finite ι] (hf : w.Converges r F) (hg : w.Converges r G)
    (hx : x ∈ w.disc r) :
    w.sum (F * G) x = w.sum F x * w.sum G x :=
  (hf.hasSeries.mul hg.hasSeries).sum_eq hx

lemma Analytic.mul [Finite ι] (hf : w.Analytic r f) (hg : w.Analytic r g) :
    w.Analytic r (fun x => f x * g x) :=
  (hf.hasSeries.mul hg.hasSeries).analytic

lemma Converges.pow [Finite ι] (hf : w.Converges r F) (n : ℕ) :
    w.Converges r (F ^ n) :=
  (hf.hasSeries.pow n).converges

lemma Converges.sum_pow [Finite ι] (hf : w.Converges r F) (n : ℕ)
    (hx : x ∈ w.disc r) :
    w.sum (F ^ n) x = w.sum F x ^ n :=
  (hf.hasSeries.pow n).sum_eq hx

lemma Analytic.pow [Finite ι] (hf : w.Analytic r f) (n : ℕ) :
    w.Analytic r (fun x => f x ^ n) :=
  (hf.hasSeries.pow n).analytic

section
variable {A : ℝ}

lemma Gauss.neg (hf : w.Gauss r F A) : w.Gauss r (-F) A :=
  hf.converges.hasSeries.neg.gauss fun x hx => by rw [w.v.map_neg]; exact hf.bound x hx

lemma Gauss.add (hf : w.Gauss r F A) (hg : w.Gauss r G B) :
    w.Gauss r (F + G) (w.loss 2 * max A B) :=
  (hf.converges.hasSeries.add hg.converges.hasSeries).gauss fun x hx =>
    (W.v_add w _ _).trans (mul_le_mul_of_nonneg_left
      (max_le_max (hf.bound x hx) (hg.bound x hx)) (by cases w <;> simp [Conjectures.Bsd.ShaAvCoarseV1.World.loss]))

lemma Gauss.add' (hf : w.Gauss r F A) (hg : w.Gauss r G B) :
    w.Gauss r (F + G) (A + B) :=
  (hf.converges.hasSeries.add hg.converges.hasSeries).gauss fun x hx =>
    (w.v.add_le _ _).trans (add_le_add (hf.bound x hx) (hg.bound x hx))

lemma Gauss.sub (hf : w.Gauss r F A) (hg : w.Gauss r G B) :
    w.Gauss r (F - G) (w.loss 2 * max A B) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Gauss.sub' (hf : w.Gauss r F A) (hg : w.Gauss r G B) :
    w.Gauss r (F - G) (A + B) := by
  rw [sub_eq_add_neg]
  exact hf.add' hg.neg

lemma Gauss.mul [Finite ι] (hf : w.Gauss r F A) (hg : w.Gauss r G B) :
    w.Gauss r (F * G) (A * B) :=
  (hf.converges.hasSeries.mul hg.converges.hasSeries).gauss fun x hx => by
    rw [map_mul]
    exact mul_le_mul (hf.bound x hx) (hg.bound x hx) (w.v.nonneg _)
      (hf.nonneg (w.disc_pos hx))

lemma Gauss.pow [Finite ι] (hf : w.Gauss r F A) (n : ℕ) :
    w.Gauss r (F ^ n) (A ^ n) :=
  (hf.converges.hasSeries.pow n).gauss fun x hx => by
    rw [map_pow]
    exact pow_le_pow_left₀ (w.v.nonneg _) (hf.bound x hx) _

end

/-! ### Finite sums and products -/

variable {α : Type*} (w) {u : α → (ι → ℂ) → ℂ} {U : α → MvPowerSeries ι ℂ}

lemma hasSeries_sum (s : Finset α)
    (h : ∀ i ∈ s, w.HasSeries r (u i) (U i)) :
    w.HasSeries r (fun x => ∑ i ∈ s, u i x) (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w.hasSeries_zero r
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma converges_sum (s : Finset α) (h : ∀ i ∈ s, w.Converges r (U i)) :
    w.Converges r (∑ i ∈ s, U i) :=
  (w.hasSeries_sum s fun i hi => (h i hi).hasSeries).converges

lemma sum_sum (s : Finset α) (h : ∀ i ∈ s, w.Converges r (U i))
    (hx : x ∈ w.disc r) :
    w.sum (∑ i ∈ s, U i) x = ∑ i ∈ s, w.sum (U i) x :=
  (w.hasSeries_sum s fun i hi => (h i hi).hasSeries).sum_eq hx

lemma analytic_sum [Finite ι] (s : Finset α) (h : ∀ i ∈ s, w.Analytic r (u i)) :
    w.Analytic r (fun x => ∑ i ∈ s, u i x) :=
  (w.hasSeries_sum s fun i hi => (h i hi).hasSeries).analytic

lemma hasSeries_prod [Finite ι] (s : Finset α)
    (h : ∀ i ∈ s, w.HasSeries r (u i) (U i)) :
    w.HasSeries r (fun x => ∏ i ∈ s, u i x) (∏ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w.hasSeries_one r
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

lemma converges_prod [Finite ι] (s : Finset α) (h : ∀ i ∈ s, w.Converges r (U i)) :
    w.Converges r (∏ i ∈ s, U i) :=
  (w.hasSeries_prod s fun i hi => (h i hi).hasSeries).converges

lemma sum_prod [Finite ι] (s : Finset α) (h : ∀ i ∈ s, w.Converges r (U i))
    (hx : x ∈ w.disc r) :
    w.sum (∏ i ∈ s, U i) x = ∏ i ∈ s, w.sum (U i) x :=
  (w.hasSeries_prod s fun i hi => (h i hi).hasSeries).sum_eq hx

lemma analytic_prod [Finite ι] (s : Finset α) (h : ∀ i ∈ s, w.Analytic r (u i)) :
    w.Analytic r (fun x => ∏ i ∈ s, u i x) :=
  (w.hasSeries_prod s fun i hi => (h i hi).hasSeries).analytic

lemma gauss_sum (s : Finset α) (hB : 0 ≤ B) (h : ∀ i ∈ s, w.Gauss r (U i) B) :
    w.Gauss r (∑ i ∈ s, U i) (w.loss s.card * B) :=
  (w.hasSeries_sum s fun i hi => (h i hi).converges.hasSeries).gauss fun x hx =>
    W.v_sum w s _ hB fun i hi => (h i hi).bound x hx

lemma gauss_sum' {b : α → ℝ} (s : Finset α) (h : ∀ i ∈ s, w.Gauss r (U i) (b i)) :
    w.Gauss r (∑ i ∈ s, U i) (∑ i ∈ s, b i) :=
  (w.hasSeries_sum s fun i hi => (h i hi).converges.hasSeries).gauss fun x hx =>
    (w.triangle_sum s _).trans (Finset.sum_le_sum fun i hi => (h i hi).bound x hx)

lemma gauss_prod [Finite ι] {b : α → ℝ} (s : Finset α)
    (h : ∀ i ∈ s, w.Gauss r (U i) (b i)) :
    w.Gauss r (∏ i ∈ s, U i) (∏ i ∈ s, b i) :=
  (w.hasSeries_prod s fun i hi => (h i hi).converges.hasSeries).gauss fun x hx => by
    rw [map_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => w.v.nonneg _) fun i hi => (h i hi).bound x hx

end Conjectures.Bsd.ShaAvCoarseV1.World
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Analytic/Schwarz.lean -/
/-!
# Schwarz bounds on polydiscs

We obtain sharp estimates by bounding coefficients of all powers.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.World

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

variable [Finite ι]

lemma CoeffBound.gauss [Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v] (h : w.CoeffBound r F B) :
    w.Gauss r F B := by
  refine ⟨h.converges, fun x hx => ?_⟩
  have hl := (h.converges.hasSeries x hx).limit
  apply le_of_tendsto hl.norm
  refine Eventually.of_forall fun t => ?_
  rw [eval_truncPoly]
  simpa [W.loss_ultra w] using W.v_sum w t _ h.nonneg
    (fun d _ => h.term_le (w.disc_subset_cdisc hx) d)

lemma gauss_iff_coeffBound [Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v] (hr : ∀ i, 0 < r i) :
    w.Gauss r F B ↔ w.CoeffBound r F B :=
  ⟨fun h => h.coeffBound hr, CoeffBound.gauss⟩

lemma gauss_one_iff [Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v] :
    w.Gauss (fun _ => 1) F B ↔ ∀ d, w.v (coeff d F) ≤ B := by
  rw [gauss_iff_coeffBound (fun _ => zero_lt_one)]
  simp [CoeffBound, monomialValue_const]

lemma CoeffBound.gauss_shrink (h : w.CoeffBound r F B) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) :
    w.Gauss (fun i => a * r i) F (B * w.loss ((1 - a)⁻¹ ^ Nat.card ι)) := by
  refine Gauss.of_pos fun hpos => ?_
  have hle (i) : a * r i ≤ r i :=
    mul_le_of_le_one_left (pos_of_mul_pos_right (hpos i) ha.le).le ha'.le
  rcases W.loss_cases w ((1 - a)⁻¹ ^ Nat.card ι) with ⟨hloss, _⟩|⟨hloss, hu⟩
  · rw [hloss]
    have hc := h.converges.restrict hle
    refine ⟨hc, fun x hx => ?_⟩
    apply le_of_tendsto (hc.hasSeries x hx).limit.norm
    refine Eventually.of_forall fun t => ?_
    rw [eval_truncPoly]
    apply (w.triangle_sum t _).trans
    apply (Finset.sum_le_sum (fun d _ =>
      h.term_le_mul ha.le (w.disc_subset_cdisc hx) d)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_pow_degree_le ha.le ha' t) h.nonneg
  · rw [hloss, mul_one]
    exact h.gauss.restrict hle

private lemma pow_trick {x y c : ℝ} (hy : 0 ≤ y)
    (h : ∀ n : ℕ, x ^ n ≤ y ^ n * c) : x ≤ y := by
  rcases hy.eq_or_lt with rfl|hy
  · simpa using h 1
  by_contra! hxy
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c ((one_lt_div hy).mpr hxy)
  rw [div_pow, lt_div_iff₀ (pow_pos hy _), mul_comm] at hn
  exact hn.not_ge (h n)

/-- A sufficient (and for positive radii necessary) condition for a
supremum bound, in terms of all powers. -/
lemma gauss_of_coeffBound_pow
    (h : ∀ n : ℕ, w.CoeffBound r (F ^ n) (B ^ n)) : w.Gauss r F B := by
  have h₁ : w.CoeffBound r F B := by simpa using h 1
  refine ⟨h₁.converges, fun x hx => ?_⟩
  obtain ⟨a, ha, ha', hx'⟩ := w.exists_disc_mul hx
  refine pow_trick (c := w.loss ((1 - a)⁻¹ ^ Nat.card ι)) h₁.nonneg fun n => ?_
  rw [← map_pow, ← h₁.converges.sum_pow n hx]
  exact ((h n).gauss_shrink ha ha').bound x hx'

omit [Finite ι] in
lemma monomialValue_add {R : Type*} [CommMonoid R] (d e : ι →₀ ℕ) (x : ι → R) :
    monomialValue (d + e) x = monomialValue d x * monomialValue e x :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

/-- Sharp transfer of a sup norm bound through an arbitrary change
of radii, assuming bounds on the ratio of monomial weights on the
support. -/
lemma Gauss.transfer (hF : w.Gauss r F B) (hr : ∀ i, 0 < r i) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ d, MvPowerSeries.coeff d F ≠ 0 →
      monomialValue d s ≤ c * monomialValue d r) :
    w.Gauss s F (c * B) := by
  classical
  refine Gauss.of_pos fun hs => ?_
  have hp (n : ℕ) (d : ι →₀ ℕ) (hd : MvPowerSeries.coeff d (F ^ n) ≠ 0) :
      monomialValue d s ≤ c ^ n * monomialValue d r := by
    induction n generalizing d with
    | zero =>
      have : d = 0 := by simpa [coeff_one] using hd
      simp [this, monomialValue]
    | succ n ih =>
      rw [pow_succ, coeff_mul] at hd
      obtain ⟨⟨a, b⟩, hab, hab'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      have ha : MvPowerSeries.coeff a (F ^ n) ≠ 0 := left_ne_zero_of_mul hab'
      have hb : MvPowerSeries.coeff b F ≠ 0 := right_ne_zero_of_mul hab'
      have hab : a + b = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [← hab, monomialValue_add, monomialValue_add, pow_succ, mul_mul_mul_comm]
      exact mul_le_mul (ih a ha) (h b hb) (monomialValue_pos b hs).le
        (mul_nonneg (pow_nonneg hc _) (monomialValue_pos a hr).le)
  refine gauss_of_coeffBound_pow fun n d => ?_
  by_cases hd : MvPowerSeries.coeff d (F ^ n) = 0
  · rw [hd, map_zero, zero_mul]
    exact pow_nonneg (mul_nonneg hc (hF.nonneg hr)) _
  apply (mul_le_mul_of_nonneg_left (hp n d hd) (w.v.nonneg _)).trans
  rw [mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((hF.pow n).coeffBound hr d) (pow_nonneg hc _)

variable {a : ℝ}

/-- Schwarz bound with vanishing of low-degree coefficients. -/
lemma Gauss.shrink_pow (hF : w.Gauss r F B) (n : ℕ)
    (h₀ : ∀ d : ι →₀ ℕ, d.degree < n → MvPowerSeries.coeff d F = 0)
    (ha : 0 < a) (ha' : a ≤ 1) :
    w.Gauss (fun i => a * r i) F (a ^ n * B) := by
  refine Gauss.of_pos fun hpos => ?_
  have hr i := pos_of_mul_pos_right (hpos i) ha.le
  refine hF.transfer hr (pow_nonneg ha.le _) fun d hd => ?_
  rw [monomialValue_mul, monomialValue_const]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one ha.le ha' (le_of_not_gt fun lt => hd (h₀ d lt)))
    (monomialValue_pos d hr).le

omit [Finite ι] in
private lemma coeff_low_one (h₀ : constantCoeff F = 0)
    (d : ι →₀ ℕ) (hd : d.degree < 1) : coeff d F = 0 := by
  have : d = 0 := by simpa [Finsupp.degree_eq_zero_iff] using hd
  simpa [this]

lemma Gauss.shrink (hF : w.Gauss r F B) (h₀ : constantCoeff F = 0)
    (ha : 0 < a) (ha' : a ≤ 1) :
    w.Gauss (fun i => a * r i) F (a * B) := by
  simpa using hF.shrink_pow 1 (coeff_low_one h₀) ha ha'

lemma Gauss.lt (hF : w.Gauss r F B) (h₀ : constantCoeff F = 0)
    (hB : 0 < B) (hx : x ∈ w.disc r) :
    w.v (w.sum F x) < B := by
  obtain ⟨a, ha, ha', hx'⟩ := w.exists_disc_mul hx
  exact ((hF.shrink h₀ ha ha'.le).bound x hx').trans_lt
    (mul_lt_of_lt_one_left hB ha')

lemma Gauss.schwarz_pow (hF : w.Gauss r F B) (n : ℕ)
    (h₀ : ∀ d : ι →₀ ℕ, d.degree < n → MvPowerSeries.coeff d F = 0)
    (hx : x ∈ w.disc r) (ha : 0 ≤ a) (hxa : ∀ i, w.v (x i) ≤ a * r i) :
    w.v (w.sum F x) ≤ a ^ n * B := by
  have hr := w.disc_pos hx
  rcases lt_or_ge a 1 with ha'|ha'
  · apply ge_of_tendsto (((continuous_id'.pow n).mul continuous_const).continuousWithinAt
      (s := Set.Ioi a))
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ha')] with b hb hb'
    exact (hF.shrink_pow n h₀ (ha.trans_lt hb) (le_of_lt hb')).bound x
      (fun i => (hxa i).trans_lt (mul_lt_mul_of_pos_right hb (hr i)))
  · exact (hF.bound x hx).trans (le_mul_of_one_le_left (hF.nonneg hr) (one_le_pow₀ ha'))

lemma Gauss.schwarz (hF : w.Gauss r F B) (h₀ : constantCoeff F = 0)
    (hx : x ∈ w.disc r) (ha : 0 ≤ a) (hxa : ∀ i, w.v (x i) ≤ a * r i) :
    w.v (w.sum F x) ≤ a * B := by
  simpa using hF.schwarz_pow 1 (coeff_low_one h₀) hx ha hxa

lemma Analytic.schwarz (hf : w.Analytic r f) (h₀ : f 0 = 0)
    (hb : ∀ x ∈ w.disc r, w.v (f x) ≤ B)
    (hx : x ∈ w.disc r) (ha : 0 ≤ a) (hxa : ∀ i, w.v (x i) ≤ a * r i) :
    w.v (f x) ≤ a * B := by
  rw [← hf.sum_series hx]
  exact (hf.gauss hb).schwarz ((hf.constantCoeff_series (w.disc_pos hx)).trans h₀) hx ha hxa

end Conjectures.Bsd.ShaAvCoarseV1.World
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Analytic/Composition.lean -/
/-!
# Composition and formal substitution
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.World

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f : (ι → ℂ) → ℂ} {F : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

section

variable [Finite ι]

/-- Uniformly strict bound on smaller discs if the constant term
satisfies a strict bound. -/
lemma Analytic.strict_bound (hf : w.Analytic r f)
    (hb : ∀ x ∈ w.disc r, w.v (f x) ≤ B) (h₀ : w.v (f 0) < B)
    (hs : ∀ i, s i < r i) :
    ∃ A, A < B ∧ ∀ x ∈ w.cdisc s, w.v (f x) ≤ A := by
  obtain ⟨a, ha, ha', has⟩ := exists_mul hs
  let D := w.v (f 0)
  have hD : 0 ≤ D := w.v.nonneg _
  have hB : 0 < B := hD.trans_lt h₀
  have hlim : Tendsto (fun n : ℕ => (D / B) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hD hB.le) ((div_lt_one hB).mpr h₀)
  have hgap : 0 < (1 - a) / (1 + a) := by
    exact div_pos (sub_pos.mpr ha') (by positivity)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hgap)).exists
  change (D / B) ^ n < _ at hn
  rw [div_pow, div_lt_div_iff₀ (pow_pos hB _) (by positivity)] at hn
  have hlt : D ^ n + a * (B ^ n + D ^ n) < B ^ n := by linarith
  obtain ⟨A, hA, hA', hA''⟩ :
      ∃ A : ℝ, 0 < A ∧ A < B ∧ D ^ n + a * (B ^ n + D ^ n) < A ^ n := by
    apply Eventually.exists (f := 𝓝[<] B)
    exact (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hB)).and
      (Eventually.and self_mem_nhdsWithin
        ((continuous_id'.pow n).continuousWithinAt.eventually (lt_mem_nhds hlt)))
  refine ⟨A, hA', fun x hx => ?_⟩
  have hg := (hf.pow n).sub (w.analytic_const r (f 0 ^ n))
  have hb' (y) (hy : y ∈ w.disc r) :
      w.v (f y ^ n - f 0 ^ n) ≤ B ^ n + D ^ n := by
    rw [sub_eq_add_neg]
    apply (w.v.add_le _ _).trans
    rw [w.v.map_neg, map_pow, map_pow]
    exact add_le_add (pow_le_pow_left₀ (w.v.nonneg _) (hb y hy) n) le_rfl
  have h := hg.schwarz (sub_self _) hb' (w.cdisc_subset_disc hs hx) ha.le
    (fun i => (hx i).trans (has i).le)
  have h' : w.v (f x ^ n) ≤ D ^ n + a * (B ^ n + D ^ n) :=
    v_le_of_approx h (by rw [map_pow])
  rw [map_pow] at h'
  exact le_of_not_ge fun hge =>
    hA''.not_ge ((pow_le_pow_left₀ hA.le hge n).trans h')

lemma Analytic.strict_bound_of_lt (hf : w.Analytic r f)
    (hb : ∀ x ∈ w.disc r, w.v (f x) < B) (hs : ∀ i, s i < r i) :
    ∃ A, A < B ∧ ∀ x ∈ w.cdisc s, w.v (f x) ≤ A := by
  by_cases hr : ∀ i, 0 < r i
  · exact hf.strict_bound (fun x hx => (hb x hx).le) (hb _ (w.zero_mem_disc hr)) hs
  · obtain ⟨A, hA⟩ := exists_lt B
    exact ⟨A, hA, fun _ hx => (hr (w.disc_pos (w.cdisc_subset_disc hs hx))).elim⟩

end

variable {κ : Type*} {t u : κ → ℝ} {y : κ → ℂ}
  {g : ι → (κ → ℂ) → ℂ} {G : ι → MvPowerSeries κ ℂ}

section
variable [Finite κ]

lemma hasSeries_aeval (w : World) (p : MvPolynomial ι ℂ)
    (hg : ∀ i, w.HasSeries t (g i) (G i)) :
    w.HasSeries t (fun x => p.eval (fun i => g i x)) (p.aeval G) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact w.hasSeries_C t c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X]
    exact hp.mul (hg i)

lemma converges_aeval (w : World) (p : MvPolynomial ι ℂ)
    (hg : ∀ i, w.Converges t (G i)) : w.Converges t (p.aeval G) :=
  (w.hasSeries_aeval p fun i => (hg i).hasSeries).converges

lemma sum_aeval (w : World) (p : MvPolynomial ι ℂ)
    (hg : ∀ i, w.Converges t (G i)) (hy : y ∈ w.disc t) :
    w.sum (p.aeval G) y = p.eval (fun i => w.sum (G i) y) :=
  (w.hasSeries_aeval p fun i => (hg i).hasSeries).sum_eq hy

lemma analytic_eval (w : World) (p : MvPolynomial ι ℂ)
    (hg : ∀ i, w.Analytic t (g i)) :
    w.Analytic t (fun x => p.eval (fun i => g i x)) :=
  (w.hasSeries_aeval p fun i => (hg i).hasSeries).analytic

lemma exists_cdisc_maps (hg : ∀ i, w.Analytic t (g i))
    (hmap : ∀ x ∈ w.disc t, (fun i => g i x) ∈ w.disc r) (hu : ∀ i, u i < t i) :
    ∃ s, (∀ i, s i < r i) ∧ ∀ x ∈ w.cdisc u, (fun i => g i x) ∈ w.cdisc s := by
  choose s hs hs' using fun i =>
    (hg i).strict_bound_of_lt (fun x hx => hmap x hx i) hu
  exact ⟨s, hs, fun x hx i => hs' i x hx⟩

/-- Composition of analytic functions. -/
lemma Analytic.comp (hf : w.Analytic r f) (hg : ∀ i, w.Analytic t (g i))
    (hmap : ∀ x ∈ w.disc t, (fun i => g i x) ∈ w.disc r) :
    w.Analytic t (fun x => f (fun i => g i x)) := by
  intro u hu
  obtain ⟨s, hs, hs'⟩ := exists_cdisc_maps hg hmap hu
  refine polyApprox_of_approx fun ε he => ?_
  obtain ⟨p, hp⟩ := hf s hs ε he
  exact ⟨_, w.analytic_eval p hg u hu, fun x hx => hp _ (hs' x hx)⟩

end

lemma eventually_coeff_subst_truncPoly (F : MvPowerSeries ι ℂ)
    (hG : HasSubst G) (d : κ →₀ ℕ) :
    ∀ᶠ t in atTop, coeff d ((truncPoly t F).aeval G) = coeff d (subst G F) := by
  classical
  let c e := coeff d (monomialValue e G)
  have hfin : (Function.support (fun e => coeff e F • c e)).Finite :=
    coeff_subst_finite hG F d
  filter_upwards [eventually_ge_atTop hfin.toFinset] with t ht
  rw [← subst_coe, coeff_subst hG, coeff_subst hG]
  congr 1
  ext e
  rw [MvPolynomial.coeff_coe, coeff_truncPoly]
  split
  · rfl
  · rename_i he
    rw [zero_smul]
    exact (not_ne_iff.mp fun h => he (ht (hfin.mem_toFinset.mpr h))).symm

variable [Finite ι] [Finite κ]

/-- Composition of analytic functions agrees with formal substitution
when the inner functions vanish at zero. -/
lemma HasSeries.subst (hf : w.HasSeries r f F) (hg : ∀ i, w.HasSeries t (g i) (G i))
    (h₀ : ∀ i, MvPowerSeries.constantCoeff (G i) = 0)
    (hmap : ∀ x ∈ w.disc t, (fun i => g i x) ∈ w.disc r) :
    w.HasSeries t (fun x => f (fun i => g i x)) (subst G F) := by
  refine hasSeries_of_smaller fun u _ hu => ?_
  have hut : u ≤ t := fun i => (hu i).le
  obtain ⟨s, hs, hs'⟩ := exists_cdisc_maps (fun i => (hg i).analytic) hmap hu
  obtain ⟨M, hM⟩ := hf.converges.bound_trunc hs
  refine hasSeries_of_limit (l := atTop) (B := M)
    (P := fun T => (truncPoly T F).aeval G) ?_ ?_ ?_
  · filter_upwards [hM] with T hT
    exact ((w.hasSeries_aeval _ hg).restrict hut).gauss fun x hx =>
      hT _ (hs' x (w.disc_subset_cdisc hx))
  · intro d
    exact limit_const.congr (EventuallyEq.symm
      (eventually_coeff_subst_truncPoly F (hasSubst_of_constantCoeff_zero h₀) d))
  · intro x hx
    have hx' := w.disc_mono hut hx
    exact (hf _ (hmap x hx')).limit.congr
      (Eventually.of_forall fun _ => ((w.hasSeries_aeval _ hg).sum_eq hx').symm)

lemma Converges.subst (hf : w.Converges r F) (hg : ∀ i, w.Converges t (G i))
    (h₀ : ∀ i, constantCoeff (G i) = 0)
    (hmap : ∀ x ∈ w.disc t, (fun i => w.sum (G i) x) ∈ w.disc r) :
    w.Converges t (subst G F) :=
  (hf.hasSeries.subst (fun i => (hg i).hasSeries) h₀ hmap).converges

lemma Converges.sum_subst (hf : w.Converges r F) (hg : ∀ i, w.Converges t (G i))
    (h₀ : ∀ i, constantCoeff (G i) = 0)
    (hmap : ∀ x ∈ w.disc t, (fun i => w.sum (G i) x) ∈ w.disc r)
    (hy : y ∈ w.disc t) :
    w.sum (MvPowerSeries.subst G F) y = w.sum F (fun i => w.sum (G i) y) :=
  (hf.hasSeries.subst (fun i => (hg i).hasSeries) h₀ hmap).sum_eq hy

lemma Gauss.sum_subst (hf : w.Gauss r F B) (hg : ∀ i, w.Gauss t (G i) (r i))
    (hr : ∀ i, 0 < r i) (h₀ : ∀ i, constantCoeff (G i) = 0)
    (hy : y ∈ w.disc t) :
    w.sum (subst G F) y = w.sum F (fun i => w.sum (G i) y) :=
  hf.converges.sum_subst (fun i => (hg i).converges) h₀
    (fun _ hx i => (hg i).lt (h₀ i) (hr i) hx) hy

/-- Gauss estimates compose under formal substitution. -/
lemma Gauss.subst (hf : w.Gauss r F B) (hg : ∀ i, w.Gauss t (G i) (r i))
    (hr : ∀ i, 0 < r i) (h₀ : ∀ i, constantCoeff (G i) = 0) :
    w.Gauss t (subst G F) B := by
  have hmap : ∀ x ∈ w.disc t, (fun i => w.sum (G i) x) ∈ w.disc r :=
    fun _ hx i => (hg i).lt (h₀ i) (hr i) hx
  exact (hf.converges.hasSeries.subst (fun i => (hg i).converges.hasSeries) h₀ hmap).gauss
    fun _ hx => hf.bound _ (hmap _ hx)

end Conjectures.Bsd.ShaAvCoarseV1.World
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Analytic/Gauss.lean -/
/-!
# Gauss estimates for inverses
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.World

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology
variable [Finite ι]

lemma Analytic.inv_one_sub (hf : w.Analytic r f)
    (h : ∀ x ∈ w.disc r, w.v (f x) < 1) :
    w.Analytic r (fun x => (1 - f x)⁻¹) := by
  refine analytic_of_approx fun s _ hsr ε he => ?_
  obtain ⟨a, ha, ha'⟩ := hf.strict_bound_of_lt h hsr
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos he (sub_pos.mpr ha)) ha
  refine ⟨_, w.analytic_sum (Finset.range n)
    (fun k _ => (hf.restrict (fun i => (hsr i).le)).pow k), fun x hx => ?_⟩
  have hb := ha' x (w.disc_subset_cdisc hx)
  have hlo : 1 - a ≤ w.v (1 - f x) := by
    apply sub_le_iff_le_add.mpr
    simpa using (w.v.add_le (1 - f x) (f x)).trans (add_le_add le_rfl hb)
  have hne : 1 - f x ≠ 0 := by
    intro h0
    simpa [h0] using (sub_pos.mpr ha).trans_le hlo
  apply le_of_mul_le_mul_right _ ((sub_pos.mpr ha).trans_le hlo)
  rw [← map_mul, sub_mul, geom_sum_mul_neg, inv_mul_cancel₀ hne,
    sub_right_comm, sub_self, zero_sub, w.v.map_neg, map_pow]
  exact (pow_le_pow_left₀ (w.v.nonneg _) hb n).trans
    (hn.le.trans (mul_le_mul_of_nonneg_left hlo he.le))

lemma ne_zero_of_v_sub_lt {a c : ℂ} (h : w.v (a - c) < w.v c) : a ≠ 0 := by
  rintro rfl
  simp at h

lemma Analytic.inv_near (hf : w.Analytic r f) {c : ℂ}
    (h : ∀ x ∈ w.disc r, w.v (f x - c) < w.v c) :
    w.Analytic r (fun x => (f x)⁻¹) := by
  refine Analytic.of_pos fun hr => ?_
  have hc : 0 < w.v c := (w.v.nonneg _).trans_lt (h _ (w.zero_mem_disc hr))
  have hc' : c ≠ 0 := by rintro rfl; simp at hc
  let g x := (c - f x) * c⁻¹
  have hg : w.Analytic r g :=
    ((w.analytic_const r c).sub hf).mul (w.analytic_const r c⁻¹)
  have hg' (x) (hx : x ∈ w.disc r) : w.v (g x) < 1 := by
    rw [show g x = (c - f x) / c from (div_eq_mul_inv ..).symm, map_div₀, div_lt_one hc,
      w.v.map_sub]
    exact h x hx
  refine ((hg.inv_one_sub hg').mul (w.analytic_const r c⁻¹)).congr fun x _ => ?_
  change (1 - (c - f x) * c⁻¹)⁻¹ * c⁻¹ = (f x)⁻¹
  rw [← mul_inv, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hc', mul_one,
    sub_sub_cancel]

lemma Analytic.inv (hf : w.Analytic r f)
    (h : ∀ x ∈ w.disc r, w.v (f x - f 0) < w.v (f 0)) :
    w.Analytic r (fun x => (f x)⁻¹) :=
  hf.inv_near h

lemma HasSeries.inv_of_analytic (hf : w.HasSeries r f F)
    (hg : w.Analytic r (fun x => (f x)⁻¹))
    (hn : ∀ x ∈ w.disc r, f x ≠ 0) :
    w.HasSeries r (fun x => (f x)⁻¹) F⁻¹ := by
  refine HasSeries.of_pos fun hr => ?_
  let G := w.series (fun x => (f x)⁻¹)
  have h : w.HasSeries r (fun _ => 1) (F * G) :=
    (hf.mul hg.hasSeries).congr fun x hx => mul_inv_cancel₀ (hn x hx)
  have hc : MvPowerSeries.constantCoeff F ≠ 0 := by
    rw [hf.constantCoeff hr]
    exact hn _ (w.zero_mem_disc hr)
  have he : F⁻¹ = G := by
    calc
      _ = (F * G) * F⁻¹ := by rw [h.unique (w.hasSeries_one r) hr, one_mul]
      _ = G := by rw [mul_right_comm, MvPowerSeries.mul_inv_cancel F hc, one_mul]
  rw [he]
  exact hg.hasSeries

lemma HasSeries.inv_near (hf : w.HasSeries r f F) {c : ℂ}
    (h : ∀ x ∈ w.disc r, w.v (f x - c) < w.v c) :
    w.HasSeries r (fun x => (f x)⁻¹) F⁻¹ :=
  hf.inv_of_analytic (hf.analytic.inv_near h)
    fun x hx => ne_zero_of_v_sub_lt (h x hx)

lemma HasSeries.inv (hf : w.HasSeries r f F)
    (h : ∀ x ∈ w.disc r, w.v (f x - f 0) < w.v (f 0)) :
    w.HasSeries r (fun x => (f x)⁻¹) F⁻¹ :=
  hf.inv_near h

lemma Converges.inv (hf : w.Converges r F)
    (hn : ∀ x ∈ w.disc r, w.v (w.sum F x - constantCoeff F) < w.v (constantCoeff F)) :
    w.Converges r F⁻¹ :=
  (hf.hasSeries.inv_near hn).converges

lemma Converges.sum_inv (hf : w.Converges r F)
    (hn : ∀ x ∈ w.disc r, w.v (w.sum F x - constantCoeff F) < w.v (constantCoeff F))
    (hx : x ∈ w.disc r) :
    w.sum F⁻¹ x = (w.sum F x)⁻¹ :=
  (hf.hasSeries.inv_near hn).sum_eq hx

lemma Converges.sum_inv_of_converges (hf : w.Converges r F)
    (hi : w.Converges r F⁻¹) (hc : constantCoeff F ≠ 0) (hx : x ∈ w.disc r) :
    w.sum F⁻¹ x = (w.sum F x)⁻¹ := by
  have h : w.sum F x * w.sum F⁻¹ x = 1 := by
    rw [← hf.sum_mul hi hx, MvPowerSeries.mul_inv_cancel F hc, sum_one]
  exact (inv_eq_of_mul_eq_one_right h).symm

variable {c : ℂ}

omit [Finite ι] in
lemma converges_of_sub_C (h : w.Converges r (F - C c)) : w.Converges r F := by
  simpa using h.add (w.converges_C r c)

omit [Finite ι] in
lemma sum_sub_C (h : w.Converges r (F - C c)) (hx : x ∈ w.disc r) :
    w.sum (F - C c) x = w.sum F x - c := by
  rw [(converges_of_sub_C h).sum_sub (w.converges_C _ _) hx, sum_C]

omit [Finite ι] in
lemma Gauss.near_C (h : w.Gauss r (F - C c) B) (x) (hx : x ∈ w.disc r) :
    w.v (w.sum F x - c) ≤ B := by
  rw [← sum_sub_C h.converges hx]
  exact h.bound x hx

omit [Finite ι] in
lemma Gauss.isUnit_near (h : w.Gauss r (F - C c) B) (hB : B < w.v c)
    (hr : ∀ i, 0 < r i) : IsUnit F := by
  have hne := ne_zero_of_v_sub_lt ((h.near_C _ (w.zero_mem_disc hr)).trans_lt hB)
  simpa [isUnit_iff_constantCoeff] using hne

lemma Gauss.hasSeries_inv_near (h : w.Gauss r (F - C c) B) (hB : B < w.v c) :
    w.HasSeries r (fun x => (w.sum F x)⁻¹) F⁻¹ :=
  (converges_of_sub_C h.converges).hasSeries.inv_near
    (fun x hx => (h.near_C x hx).trans_lt hB)

/-- Inverse estimate for a series close to a nonzero constant. -/
lemma Gauss.inv_near (h : w.Gauss r (F - C c) B) (hB : B < w.v c) :
    w.Gauss r F⁻¹ (w.v c - B)⁻¹ := by
  refine (h.hasSeries_inv_near hB).gauss fun x hx => ?_
  rw [map_inv₀]
  apply inv_anti₀ (sub_pos.mpr hB)
  apply sub_le_iff_le_add.mpr
  have hv : w.v (c - w.sum F x) ≤ B := by rw [w.v.map_sub]; exact h.near_C x hx
  simpa using (w.v.add_le (w.sum F x) (c - w.sum F x)).trans (add_le_add le_rfl hv)

lemma Gauss.inv_one (h : w.Gauss r (F - 1) B) (hB : B < 1) :
    w.Gauss r F⁻¹ (1 - B)⁻¹ := by
  have h' : w.Gauss r (F - C 1) B := by simpa
  simpa using h'.inv_near (by simpa)

omit [Finite ι] in
lemma Gauss.isUnit_one (h : w.Gauss r (F - 1) B) (hB : B < 1)
    (hr : ∀ i, 0 < r i) : IsUnit F := by
  have h' : w.Gauss r (F - C 1) B := by simpa
  exact h'.isUnit_near (by simpa) hr

lemma Gauss.sum_inv_one (h : w.Gauss r (F - 1) B) (hB : B < 1) (hx : x ∈ w.disc r) :
    w.sum F⁻¹ x = (w.sum F x)⁻¹ := by
  have h' : w.Gauss r (F - C 1) B := by simpa
  exact (h'.hasSeries_inv_near (by simpa)).sum_eq hx

lemma Gauss.near_constant_lt
    (h : w.Gauss r (F - C (constantCoeff F)) B) (hB : 0 < B)
    (x) (hx : x ∈ w.disc r) :
    w.v (w.sum F x - constantCoeff F) < B := by
  rw [← sum_sub_C h.converges hx]
  exact h.lt (by simp) hB hx

omit [Finite ι] in
private lemma lower_near {x : ℂ} (hx : w.v (x - c) < B)
    (hB : w.loss 2 * B ≤ w.v c) : B ≤ w.v x := by
  have hpos : 0 < w.loss 2 := by cases w <;> simp [Conjectures.Bsd.ShaAvCoarseV1.World.loss]
  have h := W.v_sub w x (x - c)
  rw [sub_sub_cancel] at h
  exact (le_max_iff.mp (le_of_mul_le_mul_left (hB.trans h) hpos)).resolve_right hx.not_ge

lemma Gauss.hasSeries_inv_loss
    (h : w.Gauss r (F - C (constantCoeff F)) B) (hB : 0 < B)
    (hc : w.loss 2 * B ≤ w.v (constantCoeff F)) :
    w.HasSeries r (fun x => (w.sum F x)⁻¹) F⁻¹ := by
  have hone : 1 ≤ w.loss 2 := by cases w <;> simp [Conjectures.Bsd.ShaAvCoarseV1.World.loss]
  exact (converges_of_sub_C h.converges).hasSeries.inv_near
    (fun x hx => (h.near_constant_lt hB x hx).trans_le
      ((le_mul_of_one_le_left hB.le hone).trans hc))

/-- Inverse estimate, with an archimedean-only loss. -/
lemma Gauss.inv_loss
    (h : w.Gauss r (F - C (constantCoeff F)) B) (hB : 0 < B)
    (hc : w.loss 2 * B ≤ w.v (constantCoeff F)) :
    w.Gauss r F⁻¹ B⁻¹ := by
  refine (h.hasSeries_inv_loss hB hc).gauss fun x hx => ?_
  rw [map_inv₀]
  exact inv_anti₀ hB (lower_near (h.near_constant_lt hB x hx) hc)

lemma Gauss.inv_ultra [Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v]
    (h : w.Gauss r F B) (hc : w.v (constantCoeff F) = B) (hB : 0 < B) :
    w.Gauss r F⁻¹ B⁻¹ := by
  have h' : w.Gauss r (F - C (constantCoeff F)) B := by
    simpa [W.loss_ultra w, hc] using h.sub (w.gauss_C r (constantCoeff F))
  exact h'.inv_loss hB (by simp [W.loss_ultra w, hc])

lemma Gauss.sum_inv_ultra [Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v]
    (h : w.Gauss r F B) (hc : w.v (constantCoeff F) = B) (hB : 0 < B)
    (hx : x ∈ w.disc r) :
    w.sum F⁻¹ x = (w.sum F x)⁻¹ :=
  h.converges.sum_inv_of_converges (h.inv_ultra hc hB).converges
    (by intro he; rw [he, map_zero] at hc; exact hB.ne hc) hx

end Conjectures.Bsd.ShaAvCoarseV1.World
end
end
