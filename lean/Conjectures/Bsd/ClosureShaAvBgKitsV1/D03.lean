import Conjectures.Bsd.ClosureShaAvBgKitsV1.D02

/-!
Schwarz lemma, composition, Gauss norm, Lipschitz, AnalyticAt (part 3/4).
-/
noncomputable section
namespace Conjectures.Bsd.ShaAvDiscV1

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvSmoothV1

/-! ### OAI.NumberTheory.ShaAV.Analytic.Schwarz -/

/-!
# Schwarz bounds on polydiscs

We obtain sharp estimates by bounding coefficients of all powers.
-/

section

namespace AW

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

variable [Finite ι]

lemma CoeffBound.gauss [Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v] (h : AW.CoeffBound w r F B) :
    AW.Gauss w r F B := by
  refine ⟨h.converges, fun x hx => ?_⟩
  have hl := (h.converges.hasSeries x hx).limit
  apply le_of_tendsto hl.norm
  refine Eventually.of_forall fun t => ?_
  rw [eval_truncPoly]
  simpa [W.loss_ultra w] using W.v_sum w t _ h.nonneg
    (fun d _ => h.term_le (AW.disc_subset_cdisc w hx) d)

lemma gauss_iff_coeffBound [Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v] (hr : ∀ i, 0 < r i) :
    AW.Gauss w r F B ↔ AW.CoeffBound w r F B :=
  ⟨fun h => h.coeffBound hr, CoeffBound.gauss⟩

lemma gauss_one_iff [Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v] :
    AW.Gauss w (fun _ => 1) F B ↔ ∀ d, w.v (coeff d F) ≤ B := by
  rw [gauss_iff_coeffBound (fun _ => zero_lt_one)]
  simp [CoeffBound, monomialValue_const]

lemma CoeffBound.gauss_shrink (h : AW.CoeffBound w r F B) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) :
    AW.Gauss w (fun i => a * r i) F (B * w.loss ((1 - a)⁻¹ ^ Nat.card ι)) := by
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
    apply (AW.triangle_sum w t _).trans
    apply (Finset.sum_le_sum (fun d _ =>
      h.term_le_mul ha.le (AW.disc_subset_cdisc w hx) d)).trans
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
    (h : ∀ n : ℕ, AW.CoeffBound w r (F ^ n) (B ^ n)) : AW.Gauss w r F B := by
  have h₁ : AW.CoeffBound w r F B := by simpa using h 1
  refine ⟨h₁.converges, fun x hx => ?_⟩
  obtain ⟨a, ha, ha', hx'⟩ := AW.exists_disc_mul w hx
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
lemma Gauss.transfer (hF : AW.Gauss w r F B) (hr : ∀ i, 0 < r i) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ d, MvPowerSeries.coeff d F ≠ 0 →
      monomialValue d s ≤ c * monomialValue d r) :
    AW.Gauss w s F (c * B) := by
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
lemma Gauss.shrink_pow (hF : AW.Gauss w r F B) (n : ℕ)
    (h₀ : ∀ d : ι →₀ ℕ, d.degree < n → MvPowerSeries.coeff d F = 0)
    (ha : 0 < a) (ha' : a ≤ 1) :
    AW.Gauss w (fun i => a * r i) F (a ^ n * B) := by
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

lemma Gauss.shrink (hF : AW.Gauss w r F B) (h₀ : constantCoeff F = 0)
    (ha : 0 < a) (ha' : a ≤ 1) :
    AW.Gauss w (fun i => a * r i) F (a * B) := by
  simpa using hF.shrink_pow 1 (coeff_low_one h₀) ha ha'

lemma Gauss.lt (hF : AW.Gauss w r F B) (h₀ : constantCoeff F = 0)
    (hB : 0 < B) (hx : x ∈ AW.disc w r) :
    w.v (AW.sum w F x) < B := by
  obtain ⟨a, ha, ha', hx'⟩ := AW.exists_disc_mul w hx
  exact ((hF.shrink h₀ ha ha'.le).bound x hx').trans_lt
    (mul_lt_of_lt_one_left hB ha')

lemma Gauss.schwarz_pow (hF : AW.Gauss w r F B) (n : ℕ)
    (h₀ : ∀ d : ι →₀ ℕ, d.degree < n → MvPowerSeries.coeff d F = 0)
    (hx : x ∈ AW.disc w r) (ha : 0 ≤ a) (hxa : ∀ i, w.v (x i) ≤ a * r i) :
    w.v (AW.sum w F x) ≤ a ^ n * B := by
  have hr := AW.disc_pos w hx
  rcases lt_or_ge a 1 with ha'|ha'
  · apply ge_of_tendsto (((continuous_id'.pow n).mul continuous_const).continuousWithinAt
      (s := Set.Ioi a))
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ha')] with b hb hb'
    exact (hF.shrink_pow n h₀ (ha.trans_lt hb) (le_of_lt hb')).bound x
      (fun i => (hxa i).trans_lt (mul_lt_mul_of_pos_right hb (hr i)))
  · exact (hF.bound x hx).trans (le_mul_of_one_le_left (hF.nonneg hr) (one_le_pow₀ ha'))

lemma Gauss.schwarz (hF : AW.Gauss w r F B) (h₀ : constantCoeff F = 0)
    (hx : x ∈ AW.disc w r) (ha : 0 ≤ a) (hxa : ∀ i, w.v (x i) ≤ a * r i) :
    w.v (AW.sum w F x) ≤ a * B := by
  simpa using hF.schwarz_pow 1 (coeff_low_one h₀) hx ha hxa

lemma Analytic.schwarz (hf : AW.Analytic w r f) (h₀ : f 0 = 0)
    (hb : ∀ x ∈ AW.disc w r, w.v (f x) ≤ B)
    (hx : x ∈ AW.disc w r) (ha : 0 ≤ a) (hxa : ∀ i, w.v (x i) ≤ a * r i) :
    w.v (f x) ≤ a * B := by
  rw [← hf.sum_series hx]
  exact (hf.gauss hb).schwarz ((hf.constantCoeff_series (AW.disc_pos w hx)).trans h₀) hx ha hxa

end AW
end

/-! ### OAI.NumberTheory.ShaAV.Analytic.Composition -/

/-!
# Composition and formal substitution
-/

section

namespace AW

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f : (ι → ℂ) → ℂ} {F : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

section

variable [Finite ι]

/-- Uniformly strict bound on smaller discs if the constant term
satisfies a strict bound. -/
lemma Analytic.strict_bound (hf : AW.Analytic w r f)
    (hb : ∀ x ∈ AW.disc w r, w.v (f x) ≤ B) (h₀ : w.v (f 0) < B)
    (hs : ∀ i, s i < r i) :
    ∃ A, A < B ∧ ∀ x ∈ AW.cdisc w s, w.v (f x) ≤ A := by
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
  have hg := (hf.pow n).sub (AW.analytic_const w r (f 0 ^ n))
  have hb' (y) (hy : y ∈ AW.disc w r) :
      w.v (f y ^ n - f 0 ^ n) ≤ B ^ n + D ^ n := by
    rw [sub_eq_add_neg]
    apply (w.v.add_le _ _).trans
    rw [w.v.map_neg, map_pow, map_pow]
    exact add_le_add (pow_le_pow_left₀ (w.v.nonneg _) (hb y hy) n) le_rfl
  have h := hg.schwarz (sub_self _) hb' (AW.cdisc_subset_disc w hs hx) ha.le
    (fun i => (hx i).trans (has i).le)
  have h' : w.v (f x ^ n) ≤ D ^ n + a * (B ^ n + D ^ n) :=
    v_le_of_approx h (by rw [map_pow])
  rw [map_pow] at h'
  exact le_of_not_ge fun hge =>
    hA''.not_ge ((pow_le_pow_left₀ hA.le hge n).trans h')

lemma Analytic.strict_bound_of_lt (hf : AW.Analytic w r f)
    (hb : ∀ x ∈ AW.disc w r, w.v (f x) < B) (hs : ∀ i, s i < r i) :
    ∃ A, A < B ∧ ∀ x ∈ AW.cdisc w s, w.v (f x) ≤ A := by
  by_cases hr : ∀ i, 0 < r i
  · exact hf.strict_bound (fun x hx => (hb x hx).le) (hb _ (AW.zero_mem_disc w hr)) hs
  · obtain ⟨A, hA⟩ := exists_lt B
    exact ⟨A, hA, fun _ hx => (hr (AW.disc_pos w (AW.cdisc_subset_disc w hs hx))).elim⟩

end

variable {κ : Type*} {t u : κ → ℝ} {y : κ → ℂ}
  {g : ι → (κ → ℂ) → ℂ} {G : ι → MvPowerSeries κ ℂ}

section
variable [Finite κ]

lemma hasSeries_aeval (w : World) (p : MvPolynomial ι ℂ)
    (hg : ∀ i, AW.HasSeries w t (g i) (G i)) :
    AW.HasSeries w t (fun x => p.eval (fun i => g i x)) (p.aeval G) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact AW.hasSeries_C w t c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X]
    exact hp.mul (hg i)

lemma converges_aeval (w : World) (p : MvPolynomial ι ℂ)
    (hg : ∀ i, AW.Converges w t (G i)) : AW.Converges w t (p.aeval G) :=
  (AW.hasSeries_aeval w p fun i => (hg i).hasSeries).converges

lemma sum_aeval (w : World) (p : MvPolynomial ι ℂ)
    (hg : ∀ i, AW.Converges w t (G i)) (hy : y ∈ AW.disc w t) :
    AW.sum w (p.aeval G) y = p.eval (fun i => AW.sum w (G i) y) :=
  (AW.hasSeries_aeval w p fun i => (hg i).hasSeries).sum_eq hy

lemma analytic_eval (w : World) (p : MvPolynomial ι ℂ)
    (hg : ∀ i, AW.Analytic w t (g i)) :
    AW.Analytic w t (fun x => p.eval (fun i => g i x)) :=
  (AW.hasSeries_aeval w p fun i => (hg i).hasSeries).analytic

lemma exists_cdisc_maps (hg : ∀ i, AW.Analytic w t (g i))
    (hmap : ∀ x ∈ AW.disc w t, (fun i => g i x) ∈ AW.disc w r) (hu : ∀ i, u i < t i) :
    ∃ s, (∀ i, s i < r i) ∧ ∀ x ∈ AW.cdisc w u, (fun i => g i x) ∈ AW.cdisc w s := by
  choose s hs hs' using fun i =>
    (hg i).strict_bound_of_lt (fun x hx => hmap x hx i) hu
  exact ⟨s, hs, fun x hx i => hs' i x hx⟩

/-- Composition of analytic functions. -/
lemma Analytic.comp (hf : AW.Analytic w r f) (hg : ∀ i, AW.Analytic w t (g i))
    (hmap : ∀ x ∈ AW.disc w t, (fun i => g i x) ∈ AW.disc w r) :
    AW.Analytic w t (fun x => f (fun i => g i x)) := by
  intro u hu
  obtain ⟨s, hs, hs'⟩ := exists_cdisc_maps hg hmap hu
  refine polyApprox_of_approx fun ε he => ?_
  obtain ⟨p, hp⟩ := hf s hs ε he
  exact ⟨_, AW.analytic_eval w p hg u hu, fun x hx => hp _ (hs' x hx)⟩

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
lemma HasSeries.subst (hf : AW.HasSeries w r f F) (hg : ∀ i, AW.HasSeries w t (g i) (G i))
    (h₀ : ∀ i, MvPowerSeries.constantCoeff (G i) = 0)
    (hmap : ∀ x ∈ AW.disc w t, (fun i => g i x) ∈ AW.disc w r) :
    AW.HasSeries w t (fun x => f (fun i => g i x)) (subst G F) := by
  refine hasSeries_of_smaller fun u _ hu => ?_
  have hut : u ≤ t := fun i => (hu i).le
  obtain ⟨s, hs, hs'⟩ := exists_cdisc_maps (fun i => (hg i).analytic) hmap hu
  obtain ⟨M, hM⟩ := hf.converges.bound_trunc hs
  refine hasSeries_of_limit (l := atTop) (B := M)
    (P := fun T => (truncPoly T F).aeval G) ?_ ?_ ?_
  · filter_upwards [hM] with T hT
    exact ((AW.hasSeries_aeval w _ hg).restrict hut).gauss fun x hx =>
      hT _ (hs' x (AW.disc_subset_cdisc w hx))
  · intro d
    exact limit_const.congr (EventuallyEq.symm
      (eventually_coeff_subst_truncPoly F (hasSubst_of_constantCoeff_zero h₀) d))
  · intro x hx
    have hx' := AW.disc_mono w hut hx
    exact (hf _ (hmap x hx')).limit.congr
      (Eventually.of_forall fun _ => ((AW.hasSeries_aeval w _ hg).sum_eq hx').symm)

lemma Converges.subst (hf : AW.Converges w r F) (hg : ∀ i, AW.Converges w t (G i))
    (h₀ : ∀ i, constantCoeff (G i) = 0)
    (hmap : ∀ x ∈ AW.disc w t, (fun i => AW.sum w (G i) x) ∈ AW.disc w r) :
    AW.Converges w t (subst G F) :=
  (hf.hasSeries.subst (fun i => (hg i).hasSeries) h₀ hmap).converges

lemma Converges.sum_subst (hf : AW.Converges w r F) (hg : ∀ i, AW.Converges w t (G i))
    (h₀ : ∀ i, constantCoeff (G i) = 0)
    (hmap : ∀ x ∈ AW.disc w t, (fun i => AW.sum w (G i) x) ∈ AW.disc w r)
    (hy : y ∈ AW.disc w t) :
    AW.sum w (MvPowerSeries.subst G F) y = AW.sum w F (fun i => AW.sum w (G i) y) :=
  (hf.hasSeries.subst (fun i => (hg i).hasSeries) h₀ hmap).sum_eq hy

lemma Gauss.sum_subst (hf : AW.Gauss w r F B) (hg : ∀ i, AW.Gauss w t (G i) (r i))
    (hr : ∀ i, 0 < r i) (h₀ : ∀ i, constantCoeff (G i) = 0)
    (hy : y ∈ AW.disc w t) :
    AW.sum w (subst G F) y = AW.sum w F (fun i => AW.sum w (G i) y) :=
  hf.converges.sum_subst (fun i => (hg i).converges) h₀
    (fun _ hx i => (hg i).lt (h₀ i) (hr i) hx) hy

/-- Gauss estimates compose under formal substitution. -/
lemma Gauss.subst (hf : AW.Gauss w r F B) (hg : ∀ i, AW.Gauss w t (G i) (r i))
    (hr : ∀ i, 0 < r i) (h₀ : ∀ i, constantCoeff (G i) = 0) :
    AW.Gauss w t (subst G F) B := by
  have hmap : ∀ x ∈ AW.disc w t, (fun i => AW.sum w (G i) x) ∈ AW.disc w r :=
    fun _ hx i => (hg i).lt (h₀ i) (hr i) hx
  exact (hf.converges.hasSeries.subst (fun i => (hg i).converges.hasSeries) h₀ hmap).gauss
    fun _ hx => hf.bound _ (hmap _ hx)

end AW
end

/-! ### OAI.NumberTheory.ShaAV.Analytic.Gauss -/

/-!
# Gauss estimates for inverses
-/

section

namespace AW

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology
variable [Finite ι]

lemma Analytic.inv_one_sub (hf : AW.Analytic w r f)
    (h : ∀ x ∈ AW.disc w r, w.v (f x) < 1) :
    AW.Analytic w r (fun x => (1 - f x)⁻¹) := by
  refine analytic_of_approx fun s _ hsr ε he => ?_
  obtain ⟨a, ha, ha'⟩ := hf.strict_bound_of_lt h hsr
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos he (sub_pos.mpr ha)) ha
  refine ⟨_, AW.analytic_sum w (Finset.range n)
    (fun k _ => (hf.restrict (fun i => (hsr i).le)).pow k), fun x hx => ?_⟩
  have hb := ha' x (AW.disc_subset_cdisc w hx)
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

lemma Analytic.inv_near (hf : AW.Analytic w r f) {c : ℂ}
    (h : ∀ x ∈ AW.disc w r, w.v (f x - c) < w.v c) :
    AW.Analytic w r (fun x => (f x)⁻¹) := by
  refine Analytic.of_pos fun hr => ?_
  have hc : 0 < w.v c := (w.v.nonneg _).trans_lt (h _ (AW.zero_mem_disc w hr))
  have hc' : c ≠ 0 := by rintro rfl; simp at hc
  let g x := (c - f x) * c⁻¹
  have hg : AW.Analytic w r g :=
    ((AW.analytic_const w r c).sub hf).mul (AW.analytic_const w r c⁻¹)
  have hg' (x) (hx : x ∈ AW.disc w r) : w.v (g x) < 1 := by
    rw [show g x = (c - f x) / c from (div_eq_mul_inv ..).symm, map_div₀, div_lt_one hc,
      w.v.map_sub]
    exact h x hx
  refine ((hg.inv_one_sub hg').mul (AW.analytic_const w r c⁻¹)).congr fun x _ => ?_
  change (1 - (c - f x) * c⁻¹)⁻¹ * c⁻¹ = (f x)⁻¹
  rw [← mul_inv, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hc', mul_one,
    sub_sub_cancel]

lemma Analytic.inv (hf : AW.Analytic w r f)
    (h : ∀ x ∈ AW.disc w r, w.v (f x - f 0) < w.v (f 0)) :
    AW.Analytic w r (fun x => (f x)⁻¹) :=
  hf.inv_near h

lemma HasSeries.inv_of_analytic (hf : AW.HasSeries w r f F)
    (hg : AW.Analytic w r (fun x => (f x)⁻¹))
    (hn : ∀ x ∈ AW.disc w r, f x ≠ 0) :
    AW.HasSeries w r (fun x => (f x)⁻¹) F⁻¹ := by
  refine HasSeries.of_pos fun hr => ?_
  let G := AW.series w (fun x => (f x)⁻¹)
  have h : AW.HasSeries w r (fun _ => 1) (F * G) :=
    (hf.mul hg.hasSeries).congr fun x hx => mul_inv_cancel₀ (hn x hx)
  have hc : MvPowerSeries.constantCoeff F ≠ 0 := by
    rw [hf.constantCoeff hr]
    exact hn _ (AW.zero_mem_disc w hr)
  have he : F⁻¹ = G := by
    calc
      _ = (F * G) * F⁻¹ := by rw [h.unique (AW.hasSeries_one w r) hr, one_mul]
      _ = G := by rw [mul_right_comm, MvPowerSeries.mul_inv_cancel F hc, one_mul]
  rw [he]
  exact hg.hasSeries

lemma HasSeries.inv_near (hf : AW.HasSeries w r f F) {c : ℂ}
    (h : ∀ x ∈ AW.disc w r, w.v (f x - c) < w.v c) :
    AW.HasSeries w r (fun x => (f x)⁻¹) F⁻¹ :=
  hf.inv_of_analytic (hf.analytic.inv_near h)
    fun x hx => ne_zero_of_v_sub_lt (h x hx)

lemma HasSeries.inv (hf : AW.HasSeries w r f F)
    (h : ∀ x ∈ AW.disc w r, w.v (f x - f 0) < w.v (f 0)) :
    AW.HasSeries w r (fun x => (f x)⁻¹) F⁻¹ :=
  hf.inv_near h

lemma Converges.inv (hf : AW.Converges w r F)
    (hn : ∀ x ∈ AW.disc w r, w.v (AW.sum w F x - constantCoeff F) < w.v (constantCoeff F)) :
    AW.Converges w r F⁻¹ :=
  (hf.hasSeries.inv_near hn).converges

lemma Converges.sum_inv (hf : AW.Converges w r F)
    (hn : ∀ x ∈ AW.disc w r, w.v (AW.sum w F x - constantCoeff F) < w.v (constantCoeff F))
    (hx : x ∈ AW.disc w r) :
    AW.sum w F⁻¹ x = (AW.sum w F x)⁻¹ :=
  (hf.hasSeries.inv_near hn).sum_eq hx

lemma Converges.sum_inv_of_converges (hf : AW.Converges w r F)
    (hi : AW.Converges w r F⁻¹) (hc : constantCoeff F ≠ 0) (hx : x ∈ AW.disc w r) :
    AW.sum w F⁻¹ x = (AW.sum w F x)⁻¹ := by
  have h : AW.sum w F x * AW.sum w F⁻¹ x = 1 := by
    rw [← hf.sum_mul hi hx, MvPowerSeries.mul_inv_cancel F hc, sum_one]
  exact (inv_eq_of_mul_eq_one_right h).symm

variable {c : ℂ}

omit [Finite ι] in
lemma converges_of_sub_C (h : AW.Converges w r (F - C c)) : AW.Converges w r F := by
  simpa using h.add (AW.converges_C w r c)

omit [Finite ι] in
lemma sum_sub_C (h : AW.Converges w r (F - C c)) (hx : x ∈ AW.disc w r) :
    AW.sum w (F - C c) x = AW.sum w F x - c := by
  rw [(converges_of_sub_C h).sum_sub (AW.converges_C w _ _) hx, sum_C]

omit [Finite ι] in
lemma Gauss.near_C (h : AW.Gauss w r (F - C c) B) (x) (hx : x ∈ AW.disc w r) :
    w.v (AW.sum w F x - c) ≤ B := by
  rw [← sum_sub_C h.converges hx]
  exact h.bound x hx

omit [Finite ι] in
lemma Gauss.isUnit_near (h : AW.Gauss w r (F - C c) B) (hB : B < w.v c)
    (hr : ∀ i, 0 < r i) : IsUnit F := by
  have hne := ne_zero_of_v_sub_lt ((h.near_C _ (AW.zero_mem_disc w hr)).trans_lt hB)
  have h0 : AW.sum w F 0 = constantCoeff F := (AW.sums_zero_arg w F).eq
  rw [isUnit_iff_constantCoeff, ← h0]; exact isUnit_iff_ne_zero.mpr hne

lemma Gauss.hasSeries_inv_near (h : AW.Gauss w r (F - C c) B) (hB : B < w.v c) :
    AW.HasSeries w r (fun x => (AW.sum w F x)⁻¹) F⁻¹ :=
  (converges_of_sub_C h.converges).hasSeries.inv_near
    (fun x hx => (h.near_C x hx).trans_lt hB)

/-- Inverse estimate for a series close to a nonzero constant. -/
lemma Gauss.inv_near (h : AW.Gauss w r (F - C c) B) (hB : B < w.v c) :
    AW.Gauss w r F⁻¹ (w.v c - B)⁻¹ := by
  refine (h.hasSeries_inv_near hB).gauss fun x hx => ?_
  rw [map_inv₀]
  apply inv_anti₀ (sub_pos.mpr hB)
  apply sub_le_iff_le_add.mpr
  have hv : w.v (c - AW.sum w F x) ≤ B := by rw [w.v.map_sub]; exact h.near_C x hx
  simpa using (w.v.add_le (AW.sum w F x) (c - AW.sum w F x)).trans (add_le_add le_rfl hv)

lemma Gauss.inv_one (h : AW.Gauss w r (F - 1) B) (hB : B < 1) :
    AW.Gauss w r F⁻¹ (1 - B)⁻¹ := by
  have h' : AW.Gauss w r (F - C 1) B := by simpa
  simpa using h'.inv_near (by simpa)

omit [Finite ι] in
lemma Gauss.isUnit_one (h : AW.Gauss w r (F - 1) B) (hB : B < 1)
    (hr : ∀ i, 0 < r i) : IsUnit F := by
  have h' : AW.Gauss w r (F - C 1) B := by simpa
  exact h'.isUnit_near (by simpa) hr

lemma Gauss.sum_inv_one (h : AW.Gauss w r (F - 1) B) (hB : B < 1) (hx : x ∈ AW.disc w r) :
    AW.sum w F⁻¹ x = (AW.sum w F x)⁻¹ := by
  have h' : AW.Gauss w r (F - C 1) B := by simpa
  exact (h'.hasSeries_inv_near (by simpa)).sum_eq hx

lemma Gauss.near_constant_lt
    (h : AW.Gauss w r (F - C (constantCoeff F)) B) (hB : 0 < B)
    (x) (hx : x ∈ AW.disc w r) :
    w.v (AW.sum w F x - constantCoeff F) < B := by
  rw [← sum_sub_C h.converges hx]
  exact h.lt (by simp) hB hx

omit [Finite ι] in
private lemma lower_near {x : ℂ} (hx : w.v (x - c) < B)
    (hB : w.loss 2 * B ≤ w.v c) : B ≤ w.v x := by
  have hpos : 0 < w.loss 2 := by cases w <;> simp [W.loss_inf, W.loss_fin] <;> norm_num
  have h := W.v_sub w x (x - c)
  rw [sub_sub_cancel] at h
  exact (le_max_iff.mp (le_of_mul_le_mul_left (hB.trans h) hpos)).resolve_right hx.not_ge

lemma Gauss.hasSeries_inv_loss
    (h : AW.Gauss w r (F - C (constantCoeff F)) B) (hB : 0 < B)
    (hc : w.loss 2 * B ≤ w.v (constantCoeff F)) :
    AW.HasSeries w r (fun x => (AW.sum w F x)⁻¹) F⁻¹ := by
  have hone : 1 ≤ w.loss 2 := by cases w <;> simp [W.loss_inf, W.loss_fin] <;> norm_num
  exact (converges_of_sub_C h.converges).hasSeries.inv_near
    (fun x hx => (h.near_constant_lt hB x hx).trans_le
      ((le_mul_of_one_le_left hB.le hone).trans hc))

/-- Inverse estimate, with an archimedean-only loss. -/
lemma Gauss.inv_loss
    (h : AW.Gauss w r (F - C (constantCoeff F)) B) (hB : 0 < B)
    (hc : w.loss 2 * B ≤ w.v (constantCoeff F)) :
    AW.Gauss w r F⁻¹ B⁻¹ := by
  refine (h.hasSeries_inv_loss hB hc).gauss fun x hx => ?_
  rw [map_inv₀]
  exact inv_anti₀ hB (lower_near (h.near_constant_lt hB x hx) hc)

lemma Gauss.inv_ultra [Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v]
    (h : AW.Gauss w r F B) (hc : w.v (constantCoeff F) = B) (hB : 0 < B) :
    AW.Gauss w r F⁻¹ B⁻¹ := by
  have h' : AW.Gauss w r (F - C (constantCoeff F)) B := by
    simpa [W.loss_ultra w, hc] using h.sub (AW.gauss_C w r (constantCoeff F))
  exact h'.inv_loss hB (by simp [W.loss_ultra w, hc])

lemma Gauss.sum_inv_ultra [Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v]
    (h : AW.Gauss w r F B) (hc : w.v (constantCoeff F) = B) (hB : 0 < B)
    (hx : x ∈ AW.disc w r) :
    AW.sum w F⁻¹ x = (AW.sum w F x)⁻¹ :=
  h.converges.sum_inv_of_converges (h.inv_ultra hc hB).converges
    (by intro he; rw [he, map_zero] at hc; exact hB.ne hc) hx

end AW
end

/-! ### OAI.NumberTheory.ShaAV.Analytic.Lipschitz -/

/-!
# Lipschitz estimates and translations
-/

section

namespace AW

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x y : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

private lemma loss_two_ge_one (w : World) : 1 ≤ w.loss 2 := by cases w <;> simp [W.loss_inf, W.loss_fin] <;> norm_num

private lemma loss_two_pos (w : World) : 0 < w.loss 2 :=
  zero_lt_one.trans_le (loss_two_ge_one w)

lemma add_disc_half (w : World) (hx : x ∈ AW.disc w (fun i => r i / w.loss 2))
    (hy : y ∈ AW.disc w (fun i => r i / w.loss 2)) : x + y ∈ AW.disc w r :=
  fun i => (W.v_add w _ _).trans_lt ((lt_div_iff₀' (loss_two_pos w)).mp (max_lt (hx i) (hy i)))

lemma sub_disc_half (w : World) (hx : x ∈ AW.disc w (fun i => r i / w.loss 2))
    (hy : y ∈ AW.disc w (fun i => r i / w.loss 2)) : x - y ∈ AW.disc w r :=
  fun i => (W.v_sub w _ _).trans_lt ((lt_div_iff₀' (loss_two_pos w)).mp (max_lt (hx i) (hy i)))

lemma add_disc_ultra (w : World) [Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v]
    (hx : x ∈ AW.disc w r) (hy : y ∈ AW.disc w r) : x + y ∈ AW.disc w r :=
  AW.add_disc_half w (by simpa [W.loss_ultra w]) (by simpa [W.loss_ultra w])

lemma sub_disc_ultra (w : World) [Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v]
    (hx : x ∈ AW.disc w r) (hy : y ∈ AW.disc w r) : x - y ∈ AW.disc w r :=
  AW.sub_disc_half w (by simpa [W.loss_ultra w]) (by simpa [W.loss_ultra w])

lemma exists_add_disc (w : World) (hs : ∀ i, s i < r i) :
    ∃ t : ι → ℝ, (∀ i, 0 < t i) ∧
      ∀ y ∈ AW.cdisc w s, ∀ z ∈ AW.disc w t, y + z ∈ AW.disc w r :=
  ⟨fun i => r i - s i, fun i => sub_pos.mpr (hs i),
    fun _ hy _ hz i => (w.v.add_le _ _).trans_lt <|
      (add_lt_add_of_le_of_lt (hy i) (hz i)).trans_eq (add_sub_cancel _ _)⟩

variable [Finite ι]

lemma exists_unif_add_disc (w : World) (hs : ∀ i, s i < r i) :
    ∃ a : ℝ, 0 < a ∧ ∀ y ∈ AW.cdisc w s, ∀ z ∈ AW.disc w (fun _ => a), y + z ∈ AW.disc w r := by
  obtain ⟨t, ht, hadd⟩ := AW.exists_add_disc w hs
  obtain ⟨a, ha, ha'⟩ := exists_pos_lt ht
  exact ⟨a, ha, fun y hy z hz => hadd y hy z fun i => (hz i).trans (ha' i)⟩

lemma disc_open (w : World) (hx : x ∈ AW.disc w r) :
    ∃ a : ℝ, 0 < a ∧ ∀ y ∈ AW.disc w (fun _ => a), x + y ∈ AW.disc w r := by
  obtain ⟨a, ha, hadd⟩ := AW.exists_unif_add_disc w hx
  exact ⟨a, ha, hadd x (fun _ => le_rfl)⟩

lemma Analytic.translate (hf : AW.Analytic w r f)
    (h : ∀ z ∈ AW.disc w s, y + z ∈ AW.disc w r) :
    AW.Analytic w s (fun z => f (y + z)) :=
  hf.comp (fun i => (AW.analytic_const w s (y i)).add (AW.analytic_apply w s i)) h

lemma Analytic.analyticAt (hf : AW.Analytic w r f) (hx : x ∈ AW.disc w r) :
    AW.AnalyticAt w f x := by
  obtain ⟨a, ha, h⟩ := AW.disc_open w hx
  exact ⟨a, ha, hf.translate h⟩

lemma Analytic.hasSeriesAt (hf : AW.Analytic w r f)
    (h : ∀ z ∈ AW.disc w s, y + z ∈ AW.disc w r) :
    AW.HasSeries w s (fun z => f (y + z)) (AW.seriesAt w f y) :=
  (hf.translate h).hasSeries

lemma Analytic.gaussAt (hf : AW.Analytic w r f) (hb : ∀ x ∈ AW.disc w r, w.v (f x) ≤ B)
    (h : ∀ z ∈ AW.disc w s, y + z ∈ AW.disc w r) :
    AW.Gauss w s (AW.seriesAt w f y) B :=
  (hf.hasSeriesAt h).gauss fun z hz => hb _ (h z hz)

lemma Gauss.seriesAt (hF : AW.Gauss w r F B)
    (h : ∀ z ∈ AW.disc w s, y + z ∈ AW.disc w r) :
    AW.Gauss w s (AW.seriesAt w (AW.sum w F) y) B :=
  hF.converges.analytic.gaussAt hF.bound h

variable {a : ℝ}

lemma Analytic.lipschitz_of_translate (hf : AW.Analytic w r f)
    (hb : ∀ x ∈ AW.disc w r, w.v (f x) ≤ B) (hx : x ∈ AW.disc w r) (hs : ∀ i, 0 < s i)
    (h : ∀ z ∈ AW.disc w s, y + z ∈ AW.disc w r)
    (ha : 0 ≤ a) (hxy : ∀ i, w.v (x i - y i) ≤ a * s i) :
    w.v (f x - f y) ≤ w.loss 2 * B * a := by
  have hy : y ∈ AW.disc w r := by simpa using h _ (AW.zero_mem_disc w hs)
  have hsub z (hz : z ∈ AW.disc w r) : w.v (f z - f y) ≤ w.loss 2 * B :=
    (W.v_sub w _ _).trans
      (mul_le_mul_of_nonneg_left (max_le (hb z hz) (hb y hy)) (loss_two_pos w).le)
  rcases lt_or_ge a 1 with ha'|ha'
  · have hg := (hf.translate h).sub (AW.analytic_const w s (f y))
    have hz : x - y ∈ AW.disc w s :=
      fun i => (hxy i).trans_lt (mul_lt_of_lt_one_left (hs i) ha')
    rw [mul_comm _ a]
    simpa using hg.schwarz (by simp) (fun z hz => hsub _ (h z hz)) hz ha hxy
  · exact (hsub x hx).trans (le_mul_of_one_le_right
      ((w.v.nonneg _).trans (hsub x hx)) ha')

lemma Analytic.lipschitz (hf : AW.Analytic w r f) (hb : ∀ x ∈ AW.disc w r, w.v (f x) ≤ B)
    (hx : x ∈ AW.disc w r) (hy : y ∈ AW.disc w (fun i => r i / w.loss 2))
    (ha : 0 ≤ a) (hxy : ∀ i, w.v (x i - y i) ≤ a * r i) :
    w.v (f x - f y) ≤ w.loss 4 * B * a := by
  have h4 : w.loss 4 = w.loss 2 * w.loss 2 := by cases w <;> simp [W.loss_inf, W.loss_fin] <;> norm_num
  rw [show w.loss 4 * B * a = w.loss 2 * B * (w.loss 2 * a) by rw [h4]; ring]
  refine hf.lipschitz_of_translate hb hx (AW.disc_pos w hy)
    (fun _ hz => AW.add_disc_half w hy hz)
    (mul_nonneg (loss_two_pos w).le ha) fun i => ?_
  rw [mul_comm _ a, mul_assoc, mul_div_cancel₀ _ (loss_two_pos w).ne']
  exact hxy i

/-- Lipschitz estimate on an inner disc (on the whole disc in the
ultrametric case). -/
lemma Gauss.lipschitz (hF : AW.Gauss w r F B)
    (hx : x ∈ AW.disc w r) (hy : y ∈ AW.disc w (fun i => r i / w.loss 2))
    (ha : 0 ≤ a) (hxy : ∀ i, w.v (x i - y i) ≤ a * r i) :
    w.v (AW.sum w F x - AW.sum w F y) ≤ w.loss 4 * B * a :=
  hF.converges.analytic.lipschitz hF.bound hx hy ha hxy

lemma Analytic.exists_lipschitz (hf : AW.Analytic w r f) (hs : ∀ i, s i < r i) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ AW.cdisc w s, ∀ y ∈ AW.cdisc w s, ∀ a : ℝ, 0 ≤ a →
      (∀ i, w.v (x i - y i) ≤ a) → w.v (f x - f y) ≤ C * a := by
  choose t hst htr using fun i => exists_between (hs i)
  obtain ⟨B, hb⟩ := hf.bounded htr
  obtain ⟨d, hd, hadd⟩ := AW.exists_unif_add_disc w hst
  let C := w.loss 2 * B / d
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx y hy a ha hxy =>
    le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left C _) ha)⟩
  rw [show C * a = w.loss 2 * B * (a / d) by unfold C; ring]
  refine (hf.restrict (fun i => (htr i).le)).lipschitz_of_translate
    (fun z hz => hb z (AW.disc_subset_cdisc w hz)) (AW.cdisc_subset_disc w hst hx)
    (fun _ => hd) (hadd y hy) (div_nonneg ha hd.le) fun i => ?_
  rw [div_mul_cancel₀ _ hd.ne']
  exact hxy i

lemma AnalyticAt.continuous (hf : AW.AnalyticAt w f x) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, (∀ i, w.v (y i - x i) ≤ δ) → w.v (f y - f x) < ε := by
  obtain ⟨b, hb, hf⟩ := hf
  obtain ⟨C, hC, hl⟩ := hf.exists_lipschitz fun _ => half_lt_self hb
  obtain ⟨δ, hd, hd'⟩ := exists_between (lt_min (half_pos hb) (div_pos he hC))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hd'
  refine ⟨δ, hd, fun y hy => ?_⟩
  apply lt_of_le_of_lt _ ((lt_div_iff₀' hC).mp h₂)
  simpa using hl (y - x) (fun i => (hy i).trans h₁.le) 0
    (AW.zero_mem_cdisc w fun _ => (half_pos hb).le) δ hd.le (by simpa)

lemma AnalyticAt.continuous_add (hf : AW.AnalyticAt w f x) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ AW.disc w (fun _ => δ), w.v (f (x + y) - f x) < ε := by
  obtain ⟨δ, hd, hd'⟩ := hf.continuous he
  exact ⟨δ, hd, fun y hy => hd' _ fun i => by simpa using (hy i).le⟩

lemma AnalyticAt.limit (hf : AW.AnalyticAt w f x)
    {α : Type*} {l : Filter α} {u : α → ι → ℂ}
    (hu : ∀ i, AW.Limit w l (fun a => u a i) (x i)) :
    AW.Limit w l (fun a => f (u a)) (f x) := by
  rw [limit_iff_lt]
  intro ε he
  obtain ⟨δ, hd, hd'⟩ := hf.continuous he
  exact (eventually_all.mpr (fun i => limit_iff.mp (hu i) δ hd)).mono fun _ => hd' _

end AW
end

/-! ### OAI.NumberTheory.ShaAV.Analytic.At -/

/-!
# Taylor series at a point
-/

section

namespace AW

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

/-- A convergent series expansion on a neighborhood of a point. -/
def HasSeriesAt (w : World) (f : (ι → ℂ) → ℂ) (x : ι → ℂ) (F : MvPowerSeries ι ℂ) :=
  ∃ a : ℝ, 0 < a ∧ AW.HasSeries w (fun _ => a) (fun y => f (x + y)) F

lemma seriesAt_zero_arg (w : World) (f : (ι → ℂ) → ℂ) :
    AW.seriesAt w f 0 = AW.series w f := by simp [seriesAt]

lemma HasSeriesAt.constantCoeff (hf : AW.HasSeriesAt w f x F) :
    constantCoeff F = f x := by
  obtain ⟨_, ha, h⟩ := hf
  simpa using h.constantCoeff (fun _ => ha)

lemma HasSeriesAt.congr (hf : AW.HasSeriesAt w f x F) {a : ℝ} (ha : 0 < a)
    (h : ∀ y ∈ AW.disc w (fun _ => a), f (x + y) = g (x + y)) :
    AW.HasSeriesAt w g x F := by
  obtain ⟨b, hb, hf⟩ := hf
  exact ⟨min a b, lt_min ha hb, (hf.restrict (fun _ => min_le_right _ _)).congr
    fun _ hy => h _ (AW.disc_mono w (fun _ => min_le_left _ _) hy)⟩

lemma HasSeriesAt.unique [Finite ι]
    (hf : AW.HasSeriesAt w f x F) (hg : AW.HasSeriesAt w f x G) : F = G := by
  obtain ⟨_, ha, hf⟩ := hf
  obtain ⟨_, hb, hg⟩ := hg
  exact hf.unique_of_disc hg (fun _ => ha) (fun _ => hb)

section
variable [Finite ι]

lemma HasSeriesAt.analyticAt (hf : AW.HasSeriesAt w f x F) : AW.AnalyticAt w f x := by
  obtain ⟨a, ha, hf⟩ := hf
  exact ⟨a, ha, hf.analytic⟩

lemma AnalyticAt.hasSeriesAt (hf : AW.AnalyticAt w f x) :
    AW.HasSeriesAt w f x (AW.seriesAt w f x) := by
  obtain ⟨a, ha, hf⟩ := hf
  exact ⟨a, ha, hf.hasSeries⟩

lemma HasSeriesAt.seriesAt_eq (hf : AW.HasSeriesAt w f x F) :
    AW.seriesAt w f x = F :=
  hf.analyticAt.hasSeriesAt.unique hf

lemma hasSeriesAt_iff :
    AW.HasSeriesAt w f x F ↔ AW.AnalyticAt w f x ∧ AW.seriesAt w f x = F :=
  ⟨fun hf => ⟨hf.analyticAt, hf.seriesAt_eq⟩, by rintro ⟨hf, rfl⟩; exact hf.hasSeriesAt⟩

lemma HasSeries.hasSeriesAt_zero (hf : AW.HasSeries w r f F) (hr : ∀ i, 0 < r i) :
    AW.HasSeriesAt w f 0 F :=
  hasSeriesAt_iff.mpr ⟨hf.analytic.analyticAt (AW.zero_mem_disc w hr),
    by simpa [AW.seriesAt] using hf.series_eq hr⟩

lemma AnalyticAt.constantCoeff_seriesAt (hf : AW.AnalyticAt w f x) :
    constantCoeff (AW.seriesAt w f x) = f x :=
  hf.hasSeriesAt.constantCoeff

lemma AnalyticAt.congr (hf : AW.AnalyticAt w f x) {a : ℝ} (ha : 0 < a)
    (h : ∀ y ∈ AW.disc w (fun _ => a), f (x + y) = g (x + y)) :
    AW.AnalyticAt w g x :=
  (hf.hasSeriesAt.congr ha h).analyticAt

lemma AnalyticAt.seriesAt_congr (hf : AW.AnalyticAt w f x) {a : ℝ} (ha : 0 < a)
    (h : ∀ y ∈ AW.disc w (fun _ => a), f (x + y) = g (x + y)) :
    AW.seriesAt w f x = AW.seriesAt w g x :=
  (hf.hasSeriesAt.congr ha h).seriesAt_eq.symm

lemma seriesAt_eq_iff (hf : AW.AnalyticAt w f x) (hg : AW.AnalyticAt w g x) :
    AW.seriesAt w f x = AW.seriesAt w g x ↔
      ∃ a : ℝ, 0 < a ∧ ∀ y ∈ AW.disc w (fun _ => a), f (x + y) = g (x + y) := by
  constructor
  · intro h
    obtain ⟨a, ha, ha'⟩ := hf.hasSeriesAt
    obtain ⟨b, hb, hb'⟩ := hg.hasSeriesAt
    refine ⟨min a b, lt_min ha hb, fun y hy => ?_⟩
    rw [← ha'.sum_eq (AW.disc_mono w (fun _ => min_le_left _ _) hy),
      ← hb'.sum_eq (AW.disc_mono w (fun _ => min_le_right _ _) hy), h]
  · rintro ⟨_, ha, h⟩
    exact hf.seriesAt_congr ha h

end

/-! ### Elementary expansions -/

section
variable (w x)

lemma hasSeriesAt_C (c : ℂ) : AW.HasSeriesAt w (fun _ => c) x (C c) :=
  ⟨1, zero_lt_one, AW.hasSeries_C w _ _⟩

lemma hasSeriesAt_apply (i : ι) :
    AW.HasSeriesAt w (fun y => y i) x (C (x i) + X i) :=
  ⟨1, zero_lt_one, (AW.hasSeries_C w _ _).add (AW.hasSeries_X w _ _)⟩

lemma hasSeriesAt_zero : AW.HasSeriesAt w (fun _ => 0) x 0 :=
  ⟨1, zero_lt_one, AW.hasSeries_zero w _⟩

lemma hasSeriesAt_one : AW.HasSeriesAt w (fun _ => 1) x 1 :=
  ⟨1, zero_lt_one, AW.hasSeries_one w _⟩

variable [Finite ι]

lemma analyticAt_const (c : ℂ) : AW.AnalyticAt w (fun _ => c) x :=
  (AW.hasSeriesAt_C w x c).analyticAt

lemma analyticAt_apply (i : ι) : AW.AnalyticAt w (fun y => y i) x :=
  (AW.hasSeriesAt_apply w x i).analyticAt

lemma seriesAt_const (c : ℂ) : AW.seriesAt w (fun _ => c) x = C c :=
  (AW.hasSeriesAt_C w x c).seriesAt_eq

lemma seriesAt_apply (i : ι) : AW.seriesAt w (fun y => y i) x = C (x i) + X i :=
  (AW.hasSeriesAt_apply w x i).seriesAt_eq

lemma series_const (c : ℂ) : AW.series w (fun _ : ι → ℂ => c) = C c := by
  simpa [AW.seriesAt] using AW.seriesAt_const w 0 c

lemma series_apply (i : ι) : AW.series w (fun y => y i) = X i := by
  simpa [AW.seriesAt] using AW.seriesAt_apply w 0 i

end

/-! ### Algebra -/

lemma HasSeriesAt.neg (hf : AW.HasSeriesAt w f x F) :
    AW.HasSeriesAt w (fun y => -f y) x (-F) := by
  obtain ⟨a, ha, hf⟩ := hf
  exact ⟨a, ha, hf.neg⟩

lemma AnalyticAt.neg [Finite ι] (hf : AW.AnalyticAt w f x) :
    AW.AnalyticAt w (fun y => -f y) x :=
  (hf.hasSeriesAt.neg).analyticAt

lemma AnalyticAt.seriesAt_neg [Finite ι] (hf : AW.AnalyticAt w f x) :
    AW.seriesAt w (fun y => -f y) x = -AW.seriesAt w f x :=
  (hf.hasSeriesAt.neg).seriesAt_eq

lemma HasSeriesAt.add (hf : AW.HasSeriesAt w f x F) (hg : AW.HasSeriesAt w g x G) :
    AW.HasSeriesAt w (fun y => f y + g y) x (F + G) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  exact ⟨min a b, lt_min ha hb, (hf.restrict (fun _ => min_le_left _ _)).add
    (hg.restrict (fun _ => min_le_right _ _))⟩

lemma AnalyticAt.add [Finite ι] (hf : AW.AnalyticAt w f x) (hg : AW.AnalyticAt w g x) :
    AW.AnalyticAt w (fun y => f y + g y) x :=
  (hf.hasSeriesAt.add hg.hasSeriesAt).analyticAt

lemma AnalyticAt.seriesAt_add [Finite ι] (hf : AW.AnalyticAt w f x) (hg : AW.AnalyticAt w g x) :
    AW.seriesAt w (fun y => f y + g y) x = AW.seriesAt w f x + AW.seriesAt w g x :=
  (hf.hasSeriesAt.add hg.hasSeriesAt).seriesAt_eq

lemma HasSeriesAt.sub (hf : AW.HasSeriesAt w f x F) (hg : AW.HasSeriesAt w g x G) :
    AW.HasSeriesAt w (fun y => f y - g y) x (F - G) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  exact ⟨min a b, lt_min ha hb, (hf.restrict (fun _ => min_le_left _ _)).sub
    (hg.restrict (fun _ => min_le_right _ _))⟩

lemma AnalyticAt.sub [Finite ι] (hf : AW.AnalyticAt w f x) (hg : AW.AnalyticAt w g x) :
    AW.AnalyticAt w (fun y => f y - g y) x :=
  (hf.hasSeriesAt.sub hg.hasSeriesAt).analyticAt

lemma AnalyticAt.seriesAt_sub [Finite ι] (hf : AW.AnalyticAt w f x) (hg : AW.AnalyticAt w g x) :
    AW.seriesAt w (fun y => f y - g y) x = AW.seriesAt w f x - AW.seriesAt w g x :=
  (hf.hasSeriesAt.sub hg.hasSeriesAt).seriesAt_eq

lemma HasSeriesAt.mul [Finite ι] (hf : AW.HasSeriesAt w f x F) (hg : AW.HasSeriesAt w g x G) :
    AW.HasSeriesAt w (fun y => f y * g y) x (F * G) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  exact ⟨min a b, lt_min ha hb, (hf.restrict (fun _ => min_le_left _ _)).mul
    (hg.restrict (fun _ => min_le_right _ _))⟩

lemma AnalyticAt.mul [Finite ι] (hf : AW.AnalyticAt w f x) (hg : AW.AnalyticAt w g x) :
    AW.AnalyticAt w (fun y => f y * g y) x :=
  (hf.hasSeriesAt.mul hg.hasSeriesAt).analyticAt

lemma AnalyticAt.seriesAt_mul [Finite ι] (hf : AW.AnalyticAt w f x) (hg : AW.AnalyticAt w g x) :
    AW.seriesAt w (fun y => f y * g y) x = AW.seriesAt w f x * AW.seriesAt w g x :=
  (hf.hasSeriesAt.mul hg.hasSeriesAt).seriesAt_eq

lemma HasSeriesAt.pow [Finite ι] (hf : AW.HasSeriesAt w f x F) (n : ℕ) :
    AW.HasSeriesAt w (fun y => f y ^ n) x (F ^ n) := by
  obtain ⟨a, ha, hf⟩ := hf
  exact ⟨a, ha, hf.pow n⟩

lemma AnalyticAt.pow [Finite ι] (hf : AW.AnalyticAt w f x) (n : ℕ) :
    AW.AnalyticAt w (fun y => f y ^ n) x :=
  (hf.hasSeriesAt.pow n).analyticAt

lemma AnalyticAt.seriesAt_pow [Finite ι] (hf : AW.AnalyticAt w f x) (n : ℕ) :
    AW.seriesAt w (fun y => f y ^ n) x = AW.seriesAt w f x ^ n :=
  (hf.hasSeriesAt.pow n).seriesAt_eq

variable [Finite ι]

lemma HasSeriesAt.inv (hf : AW.HasSeriesAt w f x F) (hn : f x ≠ 0) :
    AW.HasSeriesAt w (fun y => (f y)⁻¹) x F⁻¹ := by
  have hpos : 0 < w.v (f x) := by simpa using hn
  obtain ⟨a, ha, ha'⟩ := hf.analyticAt.continuous_add hpos
  obtain ⟨b, hb, hf⟩ := hf
  exact ⟨min a b, lt_min ha hb,
    (hf.restrict (fun _ => min_le_right _ _)).inv_near
      (fun _ hy => ha' _ (AW.disc_mono w (fun _ => min_le_left _ _) hy))⟩

lemma AnalyticAt.inv (hf : AW.AnalyticAt w f x) (hn : f x ≠ 0) :
    AW.AnalyticAt w (fun y => (f y)⁻¹) x :=
  (hf.hasSeriesAt.inv hn).analyticAt

lemma AnalyticAt.seriesAt_inv (hf : AW.AnalyticAt w f x) (hn : f x ≠ 0) :
    AW.seriesAt w (fun y => (f y)⁻¹) x = (AW.seriesAt w f x)⁻¹ :=
  (hf.hasSeriesAt.inv hn).seriesAt_eq

lemma HasSeriesAt.div (hf : AW.HasSeriesAt w f x F) (hg : AW.HasSeriesAt w g x G)
    (hn : g x ≠ 0) :
    AW.HasSeriesAt w (fun y => f y / g y) x (F * G⁻¹) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hn)

lemma AnalyticAt.div (hf : AW.AnalyticAt w f x) (hg : AW.AnalyticAt w g x)
    (hn : g x ≠ 0) :
    AW.AnalyticAt w (fun y => f y / g y) x :=
  (hf.hasSeriesAt.div hg.hasSeriesAt hn).analyticAt

variable {κ : Type*}
  {u : κ → (ι → ℂ) → ℂ} {U : κ → MvPowerSeries ι ℂ}

omit [Finite ι] in
lemma hasSeriesAt_sum (w : World) (s : Finset κ)
    (h : ∀ i ∈ s, AW.HasSeriesAt w (u i) x (U i)) :
    AW.HasSeriesAt w (fun y => ∑ i ∈ s, u i y) x (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AW.hasSeriesAt_zero w x
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma analyticAt_sum (w : World) (s : Finset κ)
    (h : ∀ i ∈ s, AW.AnalyticAt w (u i) x) :
    AW.AnalyticAt w (fun y => ∑ i ∈ s, u i y) x :=
  (AW.hasSeriesAt_sum w s fun i hi => (h i hi).hasSeriesAt).analyticAt

lemma seriesAt_sum (w : World) (s : Finset κ)
    (h : ∀ i ∈ s, AW.AnalyticAt w (u i) x) :
    AW.seriesAt w (fun y => ∑ i ∈ s, u i y) x = ∑ i ∈ s, AW.seriesAt w (u i) x :=
  (AW.hasSeriesAt_sum w s fun i hi => (h i hi).hasSeriesAt).seriesAt_eq

lemma hasSeriesAt_prod (w : World) (s : Finset κ)
    (h : ∀ i ∈ s, AW.HasSeriesAt w (u i) x (U i)) :
    AW.HasSeriesAt w (fun y => ∏ i ∈ s, u i y) x (∏ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AW.hasSeriesAt_one w x
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

lemma analyticAt_prod (w : World) (s : Finset κ)
    (h : ∀ i ∈ s, AW.AnalyticAt w (u i) x) :
    AW.AnalyticAt w (fun y => ∏ i ∈ s, u i y) x :=
  (AW.hasSeriesAt_prod w s fun i hi => (h i hi).hasSeriesAt).analyticAt

lemma seriesAt_prod (w : World) (s : Finset κ)
    (h : ∀ i ∈ s, AW.AnalyticAt w (u i) x) :
    AW.seriesAt w (fun y => ∏ i ∈ s, u i y) x = ∏ i ∈ s, AW.seriesAt w (u i) x :=
  (AW.hasSeriesAt_prod w s fun i hi => (h i hi).hasSeriesAt).seriesAt_eq

lemma hasSeriesAt_aeval (w : World) (p : MvPolynomial κ ℂ)
    (h : ∀ i, AW.HasSeriesAt w (u i) x (U i)) :
    AW.HasSeriesAt w (fun y => p.eval (fun i => u i y)) x (p.aeval U) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact AW.hasSeriesAt_C w x c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X]
    exact hp.mul (h i)

lemma analyticAt_eval (w : World) (p : MvPolynomial κ ℂ)
    (h : ∀ i, AW.AnalyticAt w (u i) x) :
    AW.AnalyticAt w (fun y => p.eval (fun i => u i y)) x :=
  (AW.hasSeriesAt_aeval w p fun i => (h i).hasSeriesAt).analyticAt

lemma seriesAt_eval (w : World) (p : MvPolynomial κ ℂ)
    (h : ∀ i, AW.AnalyticAt w (u i) x) :
    AW.seriesAt w (fun y => p.eval (fun i => u i y)) x =
      p.aeval (fun i => AW.seriesAt w (u i) x) :=
  (AW.hasSeriesAt_aeval w p fun i => (h i).hasSeriesAt).seriesAt_eq

lemma analyticAt_poly (w : World) (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    AW.AnalyticAt w (fun y => p.eval y) x :=
  AW.analyticAt_eval w p (fun i => AW.analyticAt_apply w x i)

omit [Finite ι] in
lemma AnalyticAt.translate (hf : AW.AnalyticAt w f x) (a : ι → ℂ) :
    AW.AnalyticAt w (fun y => f (a + y)) (x - a) := by
  simpa [AnalyticAt, ← add_assoc] using hf

lemma AnalyticAt.eventually (hf : AW.AnalyticAt w f x) :
    ∃ a : ℝ, 0 < a ∧ ∀ y ∈ AW.disc w (fun _ => a), AW.AnalyticAt w f (x + y) := by
  obtain ⟨a, ha, hf⟩ := hf
  refine ⟨a, ha, fun y hy => ?_⟩
  simpa [AnalyticAt, add_assoc] using hf.analyticAt hy

/-! ### Local composition -/

variable [Finite κ] {v : (κ → ℂ) → ℂ} {V : MvPowerSeries κ ℂ}

lemma local_series_small (h : ∀ i, AW.HasSeriesAt w (u i) x (U i))
    {b : κ → ℝ} (hb : ∀ i, 0 < b i) :
    ∃ a : ℝ, 0 < a ∧
      (∀ i, AW.HasSeries w (fun _ => a) (fun y => u i (x + y)) (U i)) ∧
      ∀ y ∈ AW.disc w (fun _ => a), (fun i => u i (x + y) - u i x) ∈ AW.disc w b := by
  choose r hr hr' using fun i => h i
  choose s hs hs' using fun i => (h i).analyticAt.continuous_add (hb i)
  obtain ⟨a, ha, ha'⟩ := exists_pos_lt fun i => lt_min (hr i) (hs i)
  exact ⟨a, ha, fun i => (hr' i).restrict (fun _ => (lt_min_iff.mp (ha' i)).1.le),
    fun y hy i => hs' i y (fun j => (hy j).trans (lt_min_iff.mp (ha' i)).2)⟩

lemma HasSeriesAt.comp (hv : AW.HasSeriesAt w v (fun i => u i x) V)
    (hu : ∀ i, AW.HasSeriesAt w (u i) x (U i)) :
    AW.HasSeriesAt w (fun y => v (fun i => u i y)) x
      (subst (fun i => U i - C (u i x)) V) := by
  obtain ⟨b, hb, hv⟩ := hv
  obtain ⟨a, ha, h, hmap⟩ := local_series_small hu (fun _ => hb)
  have hc (i) : MvPowerSeries.constantCoeff (U i - C (u i x)) = 0 := by
    simp [(hu i).constantCoeff]
  refine ⟨a, ha, (hv.subst (fun i => (h i).sub (AW.hasSeries_C w _ _)) hc hmap).congr fun y _ => ?_⟩
  change v _ = v _
  congr 1
  ext i
  simp

lemma AnalyticAt.comp (hv : AW.AnalyticAt w v (fun i => u i x))
    (hu : ∀ i, AW.AnalyticAt w (u i) x) :
    AW.AnalyticAt w (fun y => v (fun i => u i y)) x :=
  (hv.hasSeriesAt.comp (fun i => (hu i).hasSeriesAt)).analyticAt

lemma AnalyticAt.seriesAt_comp (hv : AW.AnalyticAt w v (fun i => u i x))
    (hu : ∀ i, AW.AnalyticAt w (u i) x) :
    AW.seriesAt w (fun y => v (fun i => u i y)) x =
      subst (fun i => AW.seriesAt w (u i) x - C (u i x)) (AW.seriesAt w v (fun i => u i x)) :=
  (hv.hasSeriesAt.comp (fun i => (hu i).hasSeriesAt)).seriesAt_eq

end AW
end


end Conjectures.Bsd.ShaAvDiscV1
