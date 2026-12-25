import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M17aAnalytic

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Analytic.hasSeries, UltraLip, and Tail nonarchimedean estimates.

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open Filter Topology MvPowerSeries

namespace PatchA

/-! ### `Analytic.hasSeries` via uniform polynomial approximation -/

private lemma limit_sum_of_coeffBound {w : World} {ι α : Type*} [Finite ι]
    {l : Filter α} [l.NeBot] {r : ι → ℝ} {P : α → MvPowerSeries ι ℂ}
    {F : MvPowerSeries ι ℂ} {B : ℝ}
    (h : ∀ᶠ a in l, CoeffBound w r (P a) B)
    (hc : ∀ d, Limit w l (fun a => coeff d (P a)) (coeff d F))
    {x : ι → ℂ} (hx : x ∈ WorldA.disc w r) :
    CoeffBound w r F B ∧ Limit w l (fun a => WorldA.sum w (P a) x) (WorldA.sum w F x) := by
  classical
  letI := Fintype.ofFinite ι
  have hFB : CoeffBound w r F B := fun d => by
    have ht : Tendsto (fun a => w.v (coeff d (P a)) * monVal d r) l
        (𝓝 (w.v (coeff d F) * monVal d r)) := (hc d).norm.mul_const _
    exact le_of_tendsto ht (h.mono fun _ ha => ha d)
  refine ⟨hFB, ?_⟩
  obtain ⟨ρ, hρ_nn, hρ_lt, hxd⟩ := sup_ratio_bounds hx
  have hBnn : 0 ≤ B := hFB.nonneg
  have hsum_rho : Summable (fun d : ι →₀ ℕ => B * ρ ^ d.degree) :=
    (summable_pow_degree (ι := ι) hρ_nn hρ_lt).mul_left B
  have tail_le {G : MvPowerSeries ι ℂ} (hG : CoeffBound w r G B) (t : Finset (ι →₀ ℕ)) :
      w.v (WorldA.sum w G x - ∑ d ∈ t, coeff d G * d.prod fun i n => x i ^ n) ≤
        ∑' d : ι →₀ ℕ, if d ∈ t then 0 else B * ρ ^ d.degree := by
    obtain ⟨y, hy⟩ := hG.converges x hx
    rw [sums_eq hy]
    refine le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨s, hs⟩ := hy ε he
    let u := (t ∪ s) \ t
    have hdu : Disjoint t u := Finset.disjoint_sdiff
    have heq : y - ∑ d ∈ t, coeff d G * d.prod (fun i n => x i ^ n) =
        (y - ∑ d ∈ t ∪ u, coeff d G * d.prod fun i n => x i ^ n) +
        ∑ d ∈ u, coeff d G * d.prod fun i n => x i ^ n := by
      rw [Finset.sum_union hdu]; ring
    have h1 : w.v (y - ∑ d ∈ t ∪ u, coeff d G * d.prod fun i n => x i ^ n) ≤ ε := by
      rw [w.v.map_sub]
      have hunion : t ∪ u = t ∪ s := Finset.union_sdiff_of_subset Finset.subset_union_left
      exact hs _ (hunion ▸ Finset.subset_union_right)
    have h2 : w.v (∑ d ∈ u, coeff d G * d.prod fun i n => x i ^ n) ≤
        ∑' d : ι →₀ ℕ, if d ∈ t then 0 else B * ρ ^ d.degree := by
      refine (v_sum_le_sum w u _).trans ?_
      have hs_ind : Summable (fun d : ι →₀ ℕ => if d ∈ t then 0 else B * ρ ^ d.degree) :=
        hsum_rho.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
          (fun d => by split_ifs with hd; positivity; exact le_rfl)
      calc ∑ d ∈ u, w.v (coeff d G * d.prod fun i n => x i ^ n)
          ≤ ∑ d ∈ u, (if d ∈ t then 0 else B * ρ ^ d.degree) :=
              Finset.sum_le_sum fun d hd => by
                rw [ite_eq_right_iff.mpr fun hmem => (Finset.mem_sdiff.mp hd).2 hmem |>.elim]
                exact hG.term_le_mul hρ_nn hxd d
        _ ≤ ∑' d : ι →₀ ℕ, if d ∈ t then 0 else B * ρ ^ d.degree :=
              hs_ind.sum_le_tsum u (fun d _ => by split_ifs <;> positivity)
    rw [heq]; linarith [w.v.add_le (y - ∑ d ∈ t ∪ u, coeff d G * d.prod fun i n => x i ^ n)
      (∑ d ∈ u, coeff d G * d.prod fun i n => x i ^ n)]
  rw [limit_iff]
  intro ε he
  let S := ∑' d : ι →₀ ℕ, B * ρ ^ d.degree
  have hmem : Set.Ioo (S - ε / 3) (S + ε / 3) ∈ 𝓝 S := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨t, ht⟩ := eventually_atTop.mp (Tendsto.eventually hsum_rho.hasSum hmem)
  have htail : (∑' d : ι →₀ ℕ, if d ∈ t then 0 else B * ρ ^ d.degree) ≤ ε / 3 := by
    have hs1 : Summable (fun d : ι →₀ ℕ => if d ∈ t then B * ρ ^ d.degree else 0) :=
      hsum_rho.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
        (fun d => by split_ifs with hd; exact le_rfl; positivity)
    have hs2 : Summable (fun d : ι →₀ ℕ => if d ∈ t then 0 else B * ρ ^ d.degree) :=
      hsum_rho.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
        (fun d => by split_ifs with hd; positivity; exact le_rfl)
    have hsum_eq : (∑ d ∈ t, B * ρ ^ d.degree) +
        (∑' d : ι →₀ ℕ, if d ∈ t then 0 else B * ρ ^ d.degree) = S := by
      have h1 : (∑' d : ι →₀ ℕ, if d ∈ t then B * ρ ^ d.degree else 0) = ∑ d ∈ t, B * ρ ^ d.degree := by
        rw [tsum_eq_sum (s := t) (fun d hd => by simp [hd])]
        exact Finset.sum_congr rfl fun d hd => by simp [hd]
      rw [← h1, ← hs1.tsum_add hs2]
      congr 1; funext d; split_ifs <;> simp
    linarith [(ht t Finset.Subset.rfl).1]
  have hfin : ∀ᶠ a in l, w.v ((∑ d ∈ t, coeff d (P a) * d.prod fun i n => x i ^ n) -
      (∑ d ∈ t, coeff d F * d.prod fun i n => x i ^ n)) ≤ ε / 3 := by
    have hall : ∀ d ∈ t, ∀ᶠ a in l,
        w.v (coeff d (P a) - coeff d F) * w.v (d.prod fun i n => x i ^ n) ≤ ε / (3 * (t.card + 1)) := by
      intro d _
      have hpos : 0 < w.v (d.prod fun i n => x i ^ n) + 1 := by linarith [w.v.nonneg (d.prod fun i n => x i ^ n)]
      have hpos' : 0 < (ε / (3 * (t.card + 1))) / (w.v (d.prod fun i n => x i ^ n) + 1) := by positivity
      filter_upwards [(limit_iff.mp (hc d)) _ hpos'] with a ha
      calc w.v (coeff d (P a) - coeff d F) * w.v (d.prod fun i n => x i ^ n)
          ≤ ((ε / (3 * (t.card + 1))) / (w.v (d.prod fun i n => x i ^ n) + 1)) * (w.v (d.prod fun i n => x i ^ n) + 1) :=
              mul_le_mul ha (by linarith) (w.v.nonneg _) hpos'.le
        _ = ε / (3 * (t.card + 1)) := div_mul_cancel₀ _ hpos.ne'
    filter_upwards [(eventually_all_finset t).mpr hall] with a ha
    rw [← Finset.sum_sub_distrib]
    calc w.v (∑ d ∈ t, (coeff d (P a) * d.prod (fun i n => x i ^ n) - coeff d F * d.prod fun i n => x i ^ n))
        ≤ ∑ d ∈ t, w.v ((coeff d (P a) - coeff d F) * d.prod fun i n => x i ^ n) := by
            simp_rw [← sub_mul]; exact v_sum_le_sum w t _
      _ ≤ ∑ _d ∈ t, ε / (3 * (t.card + 1)) := Finset.sum_le_sum fun d hd => by rw [map_mul]; exact ha d hd
      _ = (ε / 3) * ((t.card : ℝ) / ((t.card : ℝ) + 1)) := by simp; field_simp
      _ ≤ (ε / 3) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) (by linarith)
      _ = ε / 3 := mul_one _
  filter_upwards [h, hfin] with a hPa hfa
  have ht1 := (tail_le hPa t).trans htail
  have ht2 := (tail_le hFB t).trans htail
  have heq : WorldA.sum w (P a) x - WorldA.sum w F x =
      (WorldA.sum w (P a) x - ∑ d ∈ t, coeff d (P a) * d.prod fun i n => x i ^ n) +
      ((∑ d ∈ t, coeff d (P a) * d.prod fun i n => x i ^ n) - ∑ d ∈ t, coeff d F * d.prod fun i n => x i ^ n) -
      (WorldA.sum w F x - ∑ d ∈ t, coeff d F * d.prod fun i n => x i ^ n) := by ring
  rw [heq]
  have hs := w.v.sub_le ((WorldA.sum w (P a) x - ∑ d ∈ t, coeff d (P a) * d.prod fun i n => x i ^ n) +
    ((∑ d ∈ t, coeff d (P a) * d.prod fun i n => x i ^ n) - ∑ d ∈ t, coeff d F * d.prod fun i n => x i ^ n))
    0 (WorldA.sum w F x - ∑ d ∈ t, coeff d F * d.prod fun i n => x i ^ n)
  rw [sub_zero, zero_sub, w.v.map_neg] at hs
  have ha' := w.v.add_le (WorldA.sum w (P a) x - ∑ d ∈ t, coeff d (P a) * d.prod fun i n => x i ^ n)
    ((∑ d ∈ t, coeff d (P a) * d.prod fun i n => x i ^ n) - ∑ d ∈ t, coeff d F * d.prod fun i n => x i ^ n)
  linarith

lemma analytic_hasSeries {w : World} {ι : Type*} [Finite ι] {r : ι → ℝ} {f : (ι → ℂ) → ℂ}
    (hf : WorldA.Analytic w r f) : WorldA.HasSeries w r f (WorldA.series w f) := by
  have poly_has {s : ι → ℝ} (hpa : WorldA.PolyApprox w (WorldA.disc w s) f) :
      WorldA.HasSeries w s f (WorldA.series w f) := by
    intro x hx
    have hs : ∀ i, 0 < s i := disc_pos hx
    obtain ⟨u, _, hu, hu'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    choose p hp using fun n => hpa _ (hu n)
    obtain ⟨q, hq⟩ := hpa 1 zero_lt_one
    let B := (∑ d ∈ q.support, w.v (q.coeff d) * monVal d s) + 1
    have hbd (y : ι → ℂ) (hy : y ∈ WorldA.disc w s) : w.v (f y) ≤ B := by
      refine v_le_of_approx (y := q.eval y) (by rw [w.v.map_sub]; exact hq y hy) ?_
      rw [MvPolynomial.eval_eq]
      refine (v_sum_le_sum w _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      rw [map_mul]
      exact mul_le_mul_of_nonneg_left (v_monVal_le d (disc_subset_cdisc hy)) (w.v.nonneg _)
    have hlim_d (d : ι →₀ ℕ) : ∃ c, Limit w atTop (fun n => coeff d (p n : MvPowerSeries ι ℂ)) c := by
      refine exists_limit fun ε he => ?_
      have he' : 0 < (ε / 2) * monVal d s := mul_pos (half_pos he) (monVal_pos d hs)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hu'.eventually (gt_mem_nhds he'))
      refine ⟨Set.Ici N, mem_atTop N, fun a ha b hb => ?_⟩
      have hg : WorldA.Gauss w s ((p a : MvPowerSeries ι ℂ) - p b) (ε * monVal d s) :=
        hasSeries_gauss (hasSeries_sub (hasSeries_poly s (p a)) (hasSeries_poly s (p b))) fun y hy => by
          have hstep := w.v.sub_le ((p a).eval y) (f y) ((p b).eval y)
          rw [w.v.map_sub (f y)] at hstep
          linarith [hp a y hy, hp b y hy, hN a ha, hN b hb]
      apply le_of_mul_le_mul_right _ (monVal_pos d hs)
      rw [← map_sub]
      exact gauss_coeffBound hg hs d
    choose c hc using hlim_d
    have hcb : ∀ᶠ n in atTop, CoeffBound w s (p n : MvPowerSeries ι ℂ) (B + 1) := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hu'.eventually (gt_mem_nhds zero_lt_one))
      exact eventually_atTop.mpr ⟨N, fun n hn =>
        gauss_coeffBound (hasSeries_gauss (hasSeries_poly s (p n)) fun y hy =>
          v_le_of_approx (y := f y) ((hp n y hy).trans (hN n hn).le) (hbd y hy)) hs⟩
    have hsF : WorldA.HasSeries w s f c := fun y hy => by
      obtain ⟨hFc, hlimy⟩ := limit_sum_of_coeffBound (F := c) hcb hc hy
      have hsum_eq : ∀ᶠ n in atTop, WorldA.sum w (p n : MvPowerSeries ι ℂ) y = (p n).eval y :=
        Eventually.of_forall fun n => hasSeries_sum_eq (hasSeries_poly s (p n)) hy
      have hlim_ev : Limit w atTop (fun n => WorldA.sum w (p n : MvPowerSeries ι ℂ) y) (f y) :=
        limit_iff.mpr fun ε he => by
          filter_upwards [hu'.eventually (gt_mem_nhds he), hsum_eq] with n hn hse
          rw [hse]; exact (hp n y hy).trans hn.le
      rw [← hlimy.unique hlim_ev]
      exact Classical.epsilon_spec (hFc.converges y hy)
    rw [hasSeries_series_eq hsF hs]
    exact hsF x hx
  intro x hx
  choose s hs hs' using fun i => exists_between (hx i)
  exact poly_has (fun ε he => by
    obtain ⟨p, hp⟩ := hf s hs' ε he
    exact ⟨p, fun y hy => hp y (disc_subset_cdisc hy)⟩) x hs

/-! ### `UltraLip` and `Tail` -/

lemma ultra_monomial_lip {w : World} [Ultra w.v] {ι : Type*} {r : ι → ℝ} {x y : ι → ℂ}
    (hx : x ∈ WorldA.cdisc w r) (hy : y ∈ WorldA.cdisc w r)
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, w.v (x i - y i) ≤ r i * d) (α : ι →₀ ℕ) :
    w.v (monVal α x - monVal α y) ≤ monVal α r * d := by
  let P (a b : ℂ) (s : ℝ) := w.v a ≤ s ∧ w.v b ≤ s ∧ w.v (a - b) ≤ s * d
  have one : P 1 1 1 := ⟨by simp, by simp, by simp [hd]⟩
  have hmul {a b c e : ℂ} {s t : ℝ} (h₁ : P a b s) (h₂ : P c e t) : P (a * c) (b * e) (s * t) := by
    have hs : 0 ≤ s := (w.v.nonneg a).trans h₁.1
    refine ⟨by rw [map_mul]; exact mul_le_mul h₁.1 h₂.1 (w.v.nonneg _) hs,
            by rw [map_mul]; exact mul_le_mul h₁.2.1 h₂.2.1 (w.v.nonneg _) hs, ?_⟩
    rw [show a * c - b * e = a * (c - e) + (a - b) * e by ring]
    refine (PktWorld.ultra_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, mul_assoc]; exact mul_le_mul h₁.1 h₂.2.2 (w.v.nonneg _) hs
    · rw [map_mul, show s * t * d = s * d * t by ring]
      exact mul_le_mul h₁.2.2 h₂.2.1 (w.v.nonneg _) (mul_nonneg hs hd)
  have hpow (i : ι) (n : ℕ) : P (x i ^ n) (y i ^ n) (r i ^ n) := by
    induction n with
    | zero => simpa using one
    | succ _ ih => rw [pow_succ, pow_succ, pow_succ]; exact hmul ih ⟨hx i, hy i, h i⟩
  have hprod (s : Finset ι) : P (∏ i ∈ s, x i ^ α i) (∏ i ∈ s, y i ^ α i) (∏ i ∈ s, r i ^ α i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using one
    | insert a s ha ih => simp only [Finset.prod_insert ha]; exact hmul (hpow a _) ih
  exact (hprod α.support).2.2

lemma CoeffBound.ultra_value {w : World} [Ultra w.v] {ι : Type*} {r : ι → ℝ}
    {F : MvPowerSeries ι ℂ} {B : ℝ} (hc : CoeffBound w r F B)
    {x : ι → ℂ} (hx : x ∈ WorldA.cdisc w r) {a : ℂ} (ha : WorldA.Sums w F x a) :
    w.v a ≤ B := by
  refine le_of_tendsto' (hasSum_iff_limit.mp ha).norm fun s => ?_
  change w.v (∑ α ∈ s, coeff α F * monVal α x) ≤ B
  simpa only [PktWorld.loss_ultra, one_mul] using
    PktWorld.v_sum w s _ hc.nonneg fun α _ => hc.term_le hx α

lemma CoeffBound.ultra_lip {w : World} [Ultra w.v] {ι : Type*} {r : ι → ℝ}
    {F : MvPowerSeries ι ℂ} {B : ℝ} (hc : CoeffBound w r F B)
    {x y : ι → ℂ} (hx : x ∈ WorldA.cdisc w r) (hy : y ∈ WorldA.cdisc w r)
    {a b : ℂ} (ha : WorldA.Sums w F x a) (hb : WorldA.Sums w F y b)
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, w.v (x i - y i) ≤ r i * d) :
    w.v (a - b) ≤ B * d := by
  refine le_of_tendsto' ((hasSum_iff_limit.mp ha).sub (hasSum_iff_limit.mp hb)).norm fun s => ?_
  rw [← Finset.sum_sub_distrib]
  refine (PktWorld.v_sum w s _ (mul_nonneg hc.nonneg hd) fun α _ => ?_).trans
    (by rw [PktWorld.loss_ultra, one_mul])
  change w.v (coeff α F * monVal α x - coeff α F * monVal α y) ≤ B * d
  rw [← mul_sub, map_mul]
  calc w.v (coeff α F) * w.v (monVal α x - monVal α y)
      ≤ w.v (coeff α F) * (monVal α r * d) :=
          mul_le_mul_of_nonneg_left (ultra_monomial_lip hx hy hd h α) (w.v.nonneg _)
    _ = (w.v (coeff α F) * monVal α r) * d := by ring
    _ ≤ B * d := mul_le_mul_of_nonneg_right (hc α) hd

lemma hasSum_ultra_tail {w : World} [Ultra w.v] {α : Type*} {f : α → ℂ} {y : ℂ}
    (h : WorldA.HasSum w f y) {t : Finset α} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∉ t, w.v (f i) ≤ B) : w.v (y - ∑ i ∈ t, f i) ≤ B := by
  classical
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨s, hs⟩ := h ε (hB.trans_lt hε)
  specialize hs ((s \ t) ∪ t) (by intro i hi; simp [hi])
  rw [Finset.sum_union Finset.sdiff_disjoint, add_sub_assoc] at hs
  have h1 : w.v (∑ i ∈ s \ t, f i) ≤ B := by
    simpa only [PktWorld.loss_ultra, one_mul] using
      PktWorld.v_sum w (s \ t) f hB fun i hi => hf i (Finset.mem_sdiff.mp hi).2
  have h2 : w.v (y - ∑ i ∈ t, f i) =
      w.v ((∑ i ∈ s \ t, f i) - ((∑ i ∈ s \ t, f i) + (∑ i ∈ t, f i - y))) := by
    congr 1; ring
  rw [h2]
  exact (PktWorld.ultra_sub _ _).trans (max_le (h1.trans hε.le) hs)

lemma sums_ultra_tail {w : World} [Ultra w.v] {ι : Type*} {F : MvPowerSeries ι ℂ}
    {x : ι → ℂ} {y : ℂ} (h : WorldA.Sums w F x y) {r : ι → ℝ} {B : ℝ}
    (hF : CoeffBound w r F B) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : x ∈ WorldA.cdisc w (fun i => a * r i)) {n : ℕ} {t : Finset (ι →₀ ℕ)}
    (ht : ∀ d : ι →₀ ℕ, d.degree < n → d ∈ t) :
    w.v (y - ∑ d ∈ t, coeff d F * monVal d x) ≤ B * a ^ n := by
  apply hasSum_ultra_tail h (mul_nonneg hF.nonneg (pow_nonneg ha _))
  intro d hd
  exact (hF.term_le_mul ha hx d).trans <| mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ha ha' (not_lt.mp fun hlt => hd (ht d hlt))) hF.nonneg

lemma sums_ultra_small {w : World} [Ultra w.v] {ι : Type*} {F : MvPowerSeries ι ℂ}
    {x : ι → ℂ} {y : ℂ} (h : WorldA.Sums w F x y) (hF : ∀ d, w.v (coeff d F) ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : ∀ i, w.v (x i) ≤ r)
    {n : ℕ} (hsmall : ∀ d : ι →₀ ℕ, d.degree < n → w.v (coeff d F) ≤ r ^ n) :
    w.v y ≤ r ^ n := by
  suffices w.v (y - ∑ d ∈ (∅ : Finset (ι →₀ ℕ)), coeff d F * monVal d x) ≤ r ^ n by simpa
  apply hasSum_ultra_tail h (pow_nonneg hr _)
  intro d _
  change w.v (coeff d F * monVal d x) ≤ r ^ n
  rw [map_mul]
  have hb : w.v (monVal d x) ≤ r ^ d.degree := by rw [← monVal_const]; exact v_monVal_le d hx
  rcases lt_or_ge d.degree n with hd | hd
  · exact (mul_le_of_le_one_right (w.v.nonneg _) (hb.trans (pow_le_one₀ hr hr'))).trans (hsmall d hd)
  · exact (mul_le_of_le_one_left (w.v.nonneg _) (hF d)).trans (hb.trans (pow_le_pow_of_le_one hr hr' hd))

lemma sums_ultra_linear {w : World} [Ultra w.v] {ι : Type*} [Fintype ι]
    {F : MvPowerSeries ι ℂ} {x : ι → ℂ} {y : ℂ} (h : WorldA.Sums w F x y)
    (hF : ∀ d, w.v (coeff d F) ≤ 1) (hx : w.sup x ≤ 1) :
    w.v (y - (constantCoeff F + ∑ i, coeff (Finsupp.single i 1) F * x i)) ≤ w.sup x ^ 2 := by
  classical
  have hbound : CoeffBound w (fun _ => 1) F 1 := fun d => by simpa [monVal_const] using hF d
  let t := Finset.univ.image (fun i : ι => Finsupp.single i (1 : ℕ))
  have ht : ∀ d : ι →₀ ℕ, d.degree < 2 → d ∈ insert 0 t := by
    intro d hd
    rw [Finset.mem_insert]
    rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with e | e
    · exact .inl ((Finsupp.degree_eq_zero_iff d).mp e)
    · right
      have : d ∈ Set.range (fun i => Finsupp.single i 1) := by
        rw [Finsupp.range_single_one]; exact e
      simpa [t, Set.mem_range] using this
  have hh := sums_ultra_tail h hbound (PktWorld.sup_nonneg w x) hx
    (fun i => by simpa using PktWorld.le_sup w x i) ht
  rw [Finset.sum_insert (by simp [t]),
      Finset.sum_image (Finsupp.single_left_injective one_ne_zero).injOn] at hh
  simpa [monVal] using hh

end PatchA
end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
