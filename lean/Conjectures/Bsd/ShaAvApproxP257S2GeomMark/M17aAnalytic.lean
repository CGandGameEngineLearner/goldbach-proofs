import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M10PktWorld
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M11PktCauchy

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Analytic power-series basics, complete limits, and non-uniform Cauchy bounds.

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open Filter Topology MvPowerSeries

namespace PatchA

/-! ### Monomial values and coefficient bounds -/

def monVal {ι R : Type*} [CommMonoid R] (d : ι →₀ ℕ) (x : ι → R) : R :=
  d.prod fun i n => x i ^ n

lemma monVal_mul {ι R : Type*} [CommMonoid R] (d : ι →₀ ℕ) (x y : ι → R) :
    monVal d (fun i => x i * y i) = monVal d x * monVal d y := by
  simp only [monVal, mul_pow, Finsupp.prod_mul]

lemma monVal_const {ι R : Type*} [CommMonoid R] (d : ι →₀ ℕ) (a : R) :
    monVal d (fun _ => a) = a ^ d.degree := by
  simp [monVal, Finsupp.prod, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]

lemma monVal_pos {ι : Type*} (d : ι →₀ ℕ) {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    0 < monVal d r :=
  Finset.prod_pos fun _ _ => pow_pos (hr _) _

lemma monVal_nonneg {ι : Type*} (d : ι →₀ ℕ) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) :
    0 ≤ monVal d r :=
  Finset.prod_nonneg fun _ _ => pow_nonneg (hr _) _

lemma monVal_mono {ι : Type*} (d : ι →₀ ℕ) {r s : ι → ℝ}
    (hr : ∀ i, 0 ≤ r i) (h : r ≤ s) : monVal d r ≤ monVal d s :=
  Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (hr _) _) fun _ _ => pow_le_pow_left₀ (hr _) (h _) _

lemma v_monVal (w : World) {ι : Type*} (d : ι →₀ ℕ) (x : ι → ℂ) :
    w.v (monVal d x) = monVal d (fun i => w.v (x i)) := by
  simp [monVal, Finsupp.prod]

lemma v_monVal_le {w : World} {ι : Type*} (d : ι →₀ ℕ) {r : ι → ℝ} {x : ι → ℂ}
    (hx : x ∈ WorldA.cdisc w r) : w.v (monVal d x) ≤ monVal d r := by
  rw [v_monVal]
  exact monVal_mono d (fun _ => w.v.nonneg _) hx

def CoeffBound (w : World) {ι : Type*} (r : ι → ℝ) (F : MvPowerSeries ι ℂ) (B : ℝ) : Prop :=
  ∀ d : ι →₀ ℕ, w.v (coeff d F) * monVal d r ≤ B

lemma CoeffBound.nonneg {w : World} {ι : Type*} {r : ι → ℝ} {F : MvPowerSeries ι ℂ} {B : ℝ}
    (h : CoeffBound w r F B) : 0 ≤ B := by
  have h0 := h 0
  simp only [monVal, Finsupp.prod_zero_index, mul_one] at h0
  exact (w.v.nonneg _).trans h0

lemma CoeffBound.term_le {w : World} {ι : Type*} {r : ι → ℝ} {F : MvPowerSeries ι ℂ} {B : ℝ}
    (h : CoeffBound w r F B) {x : ι → ℂ} (hx : x ∈ WorldA.cdisc w r) (d : ι →₀ ℕ) :
    w.v (coeff d F * monVal d x) ≤ B := by
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left (v_monVal_le d hx) (w.v.nonneg _)).trans (h d)

lemma CoeffBound.term_le_mul {w : World} {ι : Type*} {r : ι → ℝ} {F : MvPowerSeries ι ℂ} {B : ℝ}
    (h : CoeffBound w r F B) {a : ℝ} (ha : 0 ≤ a) {x : ι → ℂ}
    (hx : x ∈ WorldA.cdisc w (fun i => a * r i)) (d : ι →₀ ℕ) :
    w.v (coeff d F * monVal d x) ≤ B * a ^ d.degree := by
  rw [map_mul]
  calc w.v (coeff d F) * w.v (monVal d x)
      ≤ w.v (coeff d F) * monVal d (fun i => a * r i) :=
          mul_le_mul_of_nonneg_left (v_monVal_le d hx) (w.v.nonneg _)
    _ = (w.v (coeff d F) * monVal d r) * a ^ d.degree := by rw [monVal_mul, monVal_const]; ring
    _ ≤ B * a ^ d.degree := mul_le_mul_of_nonneg_right (h d) (pow_nonneg ha _)

lemma v_sum_le_sum (w : World) {α : Type*} (s : Finset α) (f : α → ℂ) :
    w.v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w.v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [w.v.add_le (f a) (∑ i ∈ s, f i)]

/-! ### Complete limits in `World.v` (factored to avoid `PadicComplex` hangs) -/

private lemma exists_limit_ring {α K : Type*} [NormedField K] [CompleteSpace K]
    {l : Filter α} [l.NeBot] (e : ℂ ≃+* K) {v : AbsoluteValue ℂ ℝ}
    (hv : ∀ z, v z = ‖e z‖) {f : α → ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ s ∈ l, ∀ i ∈ s, ∀ j ∈ s, v (f i - f j) ≤ ε) :
    ∃ a, Tendsto (fun i => v (f i - a)) l (𝓝 0) := by
  have hc : Cauchy (l.map fun i => e (f i)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε he => ?_⟩
    obtain ⟨s, hs, h'⟩ := h _ (half_pos he)
    refine ⟨_, image_mem_map hs, ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    rw [dist_eq_norm, ← map_sub, ← hv]
    exact (h' i hi j hj).trans_lt (half_lt_self he)
  obtain ⟨b, hb⟩ := CompleteSpace.complete hc
  obtain ⟨a, rfl⟩ := e.surjective b
  have hbt : Tendsto (fun i => e (f i)) l (𝓝 (e a)) := hb
  refine ⟨a, ?_⟩
  rw [Metric.tendsto_nhds] at hbt ⊢
  intro ε he
  filter_upwards [hbt ε he] with i hi
  rw [dist_eq_norm, ← map_sub, ← hv] at hi
  simpa [Real.dist_eq, abs_of_nonneg (v.nonneg _)] using hi

private lemma exists_limit_padic {α : Type*} {l : Filter α} [l.NeBot]
    (q : ℕ) [Fact q.Prime] (e : ℂ ≃+* PadicComplex q) {v : AbsoluteValue ℂ ℝ}
    (hv : ∀ z, v z = ‖e z‖) {f : α → ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ s ∈ l, ∀ i ∈ s, ∀ j ∈ s, v (f i - f j) ≤ ε) :
    ∃ a, Tendsto (fun i => v (f i - a)) l (𝓝 0) :=
  exists_limit_ring e hv h

def Limit (w : World) {α : Type*} (l : Filter α) (f : α → ℂ) (a : ℂ) : Prop :=
  Tendsto (fun i => w.v (f i - a)) l (𝓝 0)

lemma limit_iff {w : World} {α : Type*} {l : Filter α} {f : α → ℂ} {a : ℂ} :
    Limit w l f a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, w.v (f i - a) ≤ ε := by
  rw [Limit, Metric.tendsto_nhds]
  constructor
  · intro h ε he
    filter_upwards [h ε he] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (w.v.nonneg _)] at hi
    exact hi.le
  · intro h ε he
    filter_upwards [h (ε / 2) (half_pos he)] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (w.v.nonneg _)]
    exact hi.trans_lt (half_lt_self he)

lemma exists_limit {w : World} {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ s ∈ l, ∀ i ∈ s, ∀ j ∈ s, w.v (f i - f j) ≤ ε) :
    ∃ a, Limit w l f a := by
  cases w with
  | inf e => exact exists_limit_ring e (fun _ => rfl) h
  | @fin p e =>
    letI : Fact p.val.Prime := ⟨p.property⟩
    exact exists_limit_padic p.val e (fun _ => rfl) h

lemma Limit.unique {w : World} {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℂ} {a b : ℂ}
    (ha : Limit w l f a) (hb : Limit w l f b) : a = b := by
  have h0 : w.v (a - b) ≤ 0 := le_of_forall_pos_le_add fun ε he => by
    obtain ⟨i, hi1, hi2⟩ := ((limit_iff.mp ha (ε / 2) (half_pos he)).and
      (limit_iff.mp hb (ε / 2) (half_pos he))).exists
    have hs := w.v.sub_le a (f i) b
    rw [w.v.map_sub a (f i)] at hs
    linarith
  exact sub_eq_zero.mp (w.v.eq_zero.mp (le_antisymm h0 (w.v.nonneg _)))

lemma Limit.norm {w : World} {α : Type*} {l : Filter α} {f : α → ℂ} {a : ℂ}
    (h : Limit w l f a) : Tendsto (fun i => w.v (f i)) l (𝓝 (w.v a)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [limit_iff.mp h (ε / 2) (half_pos he)] with i hi
  rw [Real.dist_eq]
  have h1 : w.v (f i) - w.v a ≤ w.v (f i - a) := by
    have := w.v.add_le (f i - a) a; rw [sub_add_cancel] at this; linarith
  have h2 : w.v a - w.v (f i) ≤ w.v (f i - a) := by
    have := w.v.add_le (a - f i) (f i); rw [sub_add_cancel, w.v.map_sub] at this; linarith
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt (half_lt_self he)

lemma Limit.sub {w : World} {α : Type*} {l : Filter α} {f g : α → ℂ} {a b : ℂ}
    (hf : Limit w l f a) (hg : Limit w l g b) :
    Limit w l (fun i => f i - g i) (a - b) := by
  rw [limit_iff]
  intro ε he
  filter_upwards [(limit_iff.mp hf) (ε / 2) (half_pos he),
                  (limit_iff.mp hg) (ε / 2) (half_pos he)] with i hi hj
  have heq : (f i - g i) - (a - b) = (f i - a) - (g i - b) := by ring
  rw [heq]
  have hs := w.v.sub_le (f i - a) 0 (g i - b)
  rw [sub_zero, zero_sub, w.v.map_neg] at hs
  linarith

lemma hasSum_iff_limit {w : World} {α : Type*} {u : α → ℂ} {a : ℂ} :
    WorldA.HasSum w u a ↔ Limit w atTop (fun s : Finset α => ∑ i ∈ s, u i) a := by
  simp only [WorldA.HasSum, limit_iff, eventually_atTop]

lemma exists_hasSum {w : World} {α : Type*} {u : α → ℂ} {M : α → ℝ}
    (hM : Summable M) (h : ∀ i, w.v (u i) ≤ M i) :
    ∃ a, WorldA.HasSum w u a := by
  have hnn (i : α) : 0 ≤ M i := (w.v.nonneg _).trans (h i)
  obtain ⟨a, ha⟩ := exists_limit (w := w) (l := atTop) (f := fun s : Finset α => ∑ i ∈ s, u i)
    (fun ε he => by
      classical
      let S := ∑' i : α, M i
      have hmem : Set.Ioo (S - ε / 2) (S + ε / 2) ∈ 𝓝 S := Ioo_mem_nhds (by linarith) (by linarith)
      obtain ⟨s, hs⟩ := eventually_atTop.mp (Tendsto.eventually hM.hasSum hmem)
      refine ⟨Set.Ici s, mem_atTop s, fun t ht t' ht' => ?_⟩
      have hsum_diff (r : Finset α) (hr : s ⊆ r) : w.v ((∑ i ∈ r, u i) - ∑ i ∈ s, u i) ≤ ε / 2 := by
        have heq : (∑ i ∈ r, u i) - ∑ i ∈ s, u i = ∑ i ∈ r \ s, u i :=
          sub_eq_of_eq_add (Finset.sum_sdiff hr (f := u)).symm
        rw [heq]
        refine (v_sum_le_sum w (r \ s) u).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
        have h1 : S - ε / 2 < ∑ i ∈ s, M i := (hs s Finset.Subset.rfl).1
        have h2 : ∑ i ∈ r, M i ≤ S := hM.sum_le_tsum r (fun i _ => hnn i)
        have h3 := Finset.sum_sdiff hr (f := M)
        linarith
      have htri := w.v.sub_le (∑ i ∈ t, u i) (∑ i ∈ s, u i) (∑ i ∈ t', u i)
      rw [w.v.map_sub (∑ i ∈ s, u i)] at htri
      linarith [hsum_diff t ht, hsum_diff t' ht'])
  exact ⟨a, hasSum_iff_limit.mpr ha⟩

lemma v_le_of_approx {w : World} {x y : ℂ} {B ε : ℝ} (h : w.v (x - y) ≤ ε) (hy : w.v y ≤ B) :
    w.v x ≤ B + ε := by
  have := w.v.add_le (x - y) y; rw [sub_add_cancel] at this; linarith

lemma hasSum_unique {w : World} {α : Type*} {u : α → ℂ} {a b : ℂ}
    (ha : WorldA.HasSum w u a) (hb : WorldA.HasSum w u b) : a = b :=
  (hasSum_iff_limit.mp ha).unique (hasSum_iff_limit.mp hb)

lemma sums_eq {w : World} {ι : Type*} {F : MvPowerSeries ι ℂ} {x : ι → ℂ} {a : ℂ}
    (ha : WorldA.Sums w F x a) : WorldA.sum w F x = a :=
  hasSum_unique (Classical.epsilon_spec ⟨a, ha⟩) ha

lemma hasSeries_sum_eq {w : World} {ι : Type*} {r : ι → ℝ} {f : (ι → ℂ) → ℂ}
    {F : MvPowerSeries ι ℂ} (hf : WorldA.HasSeries w r f F) {x : ι → ℂ} (hx : x ∈ WorldA.disc w r) :
    WorldA.sum w F x = f x :=
  sums_eq (hf x hx)

lemma hasSeries_sub {w : World} {ι : Type*} {r : ι → ℝ} {f g : (ι → ℂ) → ℂ}
    {F G : MvPowerSeries ι ℂ} (hf : WorldA.HasSeries w r f F) (hg : WorldA.HasSeries w r g G) :
    WorldA.HasSeries w r (fun x => f x - g x) (F - G) := by
  intro x hx
  rw [show WorldA.Sums w (F - G) x (f x - g x) ↔
      Limit w atTop (fun s : Finset (ι →₀ ℕ) => ∑ d ∈ s, coeff d (F - G) * d.prod fun i n => x i ^ n)
        (f x - g x) from hasSum_iff_limit]
  have heq : (fun s : Finset (ι →₀ ℕ) => ∑ d ∈ s, coeff d (F - G) * d.prod fun i n => x i ^ n) =
      fun s => (∑ d ∈ s, coeff d F * d.prod fun i n => x i ^ n) -
               (∑ d ∈ s, coeff d G * d.prod fun i n => x i ^ n) := by
    funext s; simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
  rw [heq]
  exact (hasSum_iff_limit.mp (hf x hx)).sub (hasSum_iff_limit.mp (hg x hx))

lemma hasSeries_restrict {w : World} {ι : Type*} {r s : ι → ℝ} {f : (ι → ℂ) → ℂ}
    {F : MvPowerSeries ι ℂ} (hf : WorldA.HasSeries w r f F) (h : s ≤ r) :
    WorldA.HasSeries w s f F :=
  fun x hx => hf x fun i => (hx i).trans_le (h i)

lemma hasSeries_poly {w : World} {ι : Type*} (r : ι → ℝ) (p : MvPolynomial ι ℂ) :
    WorldA.HasSeries w r (fun x => p.eval x) (p : MvPowerSeries ι ℂ) := by
  intro x _ ε he
  classical
  refine ⟨p.support, fun t ht => ?_⟩
  have hsum : ∑ d ∈ t, coeff d (p : MvPowerSeries ι ℂ) * d.prod (fun i n => x i ^ n) = p.eval x := by
    rw [MvPolynomial.eval_eq]
    symm
    refine Finset.sum_subset ht fun d _ hd => ?_
    have : p.coeff d = 0 := by simpa using hd
    change coeff d (p : MvPowerSeries ι ℂ) * _ = 0
    rw [MvPolynomial.coeff_coe, this, zero_mul]
  have heq : (∑ d ∈ t, coeff d (p : MvPowerSeries ι ℂ) * d.prod fun i n => x i ^ n) - p.eval x = 0 :=
    sub_eq_zero.mpr hsum
  simp only [heq, map_zero]; exact he.le

lemma hasSeries_C {w : World} {ι : Type*} (r : ι → ℝ) (c : ℂ) :
    WorldA.HasSeries w r (fun _ => c) (C c) := by
  simpa using hasSeries_poly (w := w) r (MvPolynomial.C c)

lemma hasSeries_gauss {w : World} {ι : Type*} {r : ι → ℝ} {f : (ι → ℂ) → ℂ}
    {F : MvPowerSeries ι ℂ} {B : ℝ} (hf : WorldA.HasSeries w r f F)
    (h : ∀ x ∈ WorldA.disc w r, w.v (f x) ≤ B) : WorldA.Gauss w r F B :=
  ⟨fun x hx => ⟨f x, hf x hx⟩, fun x hx => by rw [hasSeries_sum_eq hf hx]; exact h x hx⟩

lemma disc_subset_cdisc {w : World} {ι : Type*} {r : ι → ℝ} :
    WorldA.disc w r ⊆ WorldA.cdisc w r := fun _ hx i => (hx i).le

lemma cdisc_subset_disc {w : World} {ι : Type*} {r s : ι → ℝ} (h : ∀ i, r i < s i) :
    WorldA.cdisc w r ⊆ WorldA.disc w s := fun _ hx i => (hx i).trans_lt (h i)

lemma disc_pos {w : World} {ι : Type*} {r : ι → ℝ} {x : ι → ℂ}
    (hx : x ∈ WorldA.disc w r) (i : ι) : 0 < r i := (w.v.nonneg _).trans_lt (hx i)

/-! ### Truncation, separating exponents, and summability -/

lemma separating {ι : Type*} [Fintype ι] (s : Finset (ι →₀ ℕ)) :
    ∃ k : ι → ℕ, Set.InjOn (fun d : ι →₀ ℕ => ∑ i, k i * d i) s := by
  let B := (s.sup fun d => d.support.sup d) + 1
  have hB : 0 < B := Nat.succ_pos _
  let e := Fintype.equivFin ι
  have aux : ∀ (n : ℕ) (f g : Fin n → ℕ), (∀ j, f j < B) → (∀ j, g j < B) →
      ∑ j, B ^ j.val * f j = ∑ j, B ^ j.val * g j → f = g := by
    intro n; induction n with
    | zero => intro f g _ _ _; funext j; exact j.elim0
    | succ n ih =>
      intro f g hf hg hsum
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc,
        ← Finset.mul_sum] at hsum
      have h0 : f 0 = g 0 := by
        have := congrArg (· % B) hsum
        simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at this
        exact this
      have hrest : ∑ j : Fin n, B ^ j.val * f j.succ = ∑ j : Fin n, B ^ j.val * g j.succ :=
        Nat.eq_of_mul_eq_mul_left hB (by omega)
      have htail := ih (fun j => f j.succ) (fun j => g j.succ) (fun j => hf _) (fun j => hg _) hrest
      funext j; cases j using Fin.cases with | zero => exact h0 | succ j => exact congrFun htail j
  refine ⟨fun i => B ^ (e i).val, fun d hd d' hd' he => DFunLike.ext _ _ fun i => ?_⟩
  have hsum' : ∑ j : Fin (Fintype.card ι), B ^ j.val * d (e.symm j) =
      ∑ j : Fin (Fintype.card ι), B ^ j.val * d' (e.symm j) := by
    rw [← e.sum_comp (fun j => B ^ j.val * d (e.symm j)),
        ← e.sum_comp (fun j => B ^ j.val * d' (e.symm j))]
    simpa using he
  have hbnd (a : ι →₀ ℕ) (ha : a ∈ s) (j : Fin (Fintype.card ι)) : a (e.symm j) < B := by
    by_cases h0 : a (e.symm j) = 0
    · rw [h0]; exact hB
    · exact Nat.lt_succ_of_le (le_trans
        (Finset.le_sup (f := fun i => a i) (Finsupp.mem_support_iff.mpr h0))
        (Finset.le_sup (f := fun d : ι →₀ ℕ => d.support.sup d) ha))
  simpa using congrFun (aux _ (fun j => d (e.symm j)) (fun j => d' (e.symm j))
    (hbnd d hd) (hbnd d' hd') hsum') (e i)

lemma cauchy_poly_torus {ι : Type*} [Finite ι] (w : World) (p : MvPolynomial ι ℂ) (x : ι → ℂ)
    {B : ℝ} (h : ∀ y, (∀ i, w.v (y i) = w.v (x i)) → w.v (p.eval y) ≤ B) (d : ι →₀ ℕ) :
    w.v (p.coeff d * monVal d x) ≤ B := by
  by_cases hd : d ∈ p.support
  · letI := Fintype.ofFinite ι
    obtain ⟨k, hk⟩ := separating p.support
    let m (e : ι →₀ ℕ) := ∑ i, k i * e i
    let c (e : ι →₀ ℕ) := p.coeff e * monVal e x
    have bound (z : ℂ) (hz : w.v z = w.v 1) : w.v (∑ e ∈ p.support, c e * z ^ m e) ≤ B := by
      have eq : (∑ e ∈ p.support, c e * z ^ m e) = p.eval (fun i => x i * z ^ k i) := by
        rw [MvPolynomial.eval_eq']
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [c, monVal, Finsupp.prod]
        have hprod_e : ∏ i ∈ e.support, x i ^ e i = ∏ i : ι, x i ^ e i :=
          Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
        have hprod_k : ∏ i : ι, (x i * z ^ k i) ^ e i = (∏ i : ι, x i ^ e i) * z ^ m e := by
          simp_rw [mul_pow, ← pow_mul]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rw [hprod_e, hprod_k, mul_assoc]
      rw [eq]; exact h _ fun i => by simp [hz]
    simpa only [one_pow, mul_one] using PktWorld.cauchy w p.support m c hk 1 bound hd
  · have hz : p.coeff d = 0 := by simpa using hd
    rw [hz, zero_mul, map_zero]
    exact (w.v.nonneg _).trans (h x fun _ => rfl)

def truncPoly {ι : Type*} (t : Finset (ι →₀ ℕ)) (F : MvPowerSeries ι ℂ) : MvPolynomial ι ℂ :=
  ∑ d ∈ t, MvPolynomial.monomial d (coeff d F)

lemma coeff_truncPoly_of_mem {ι : Type*} [DecidableEq ι] (t : Finset (ι →₀ ℕ))
    (F : MvPowerSeries ι ℂ) {d : ι →₀ ℕ} (hd : d ∈ t) : (truncPoly t F).coeff d = coeff d F := by
  classical
  unfold truncPoly; rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', if_pos hd]

lemma eval_truncPoly {ι : Type*} (t : Finset (ι →₀ ℕ)) (F : MvPowerSeries ι ℂ) (x : ι → ℂ) :
    (truncPoly t F).eval x = ∑ d ∈ t, coeff d F * monVal d x := by
  unfold truncPoly monVal; rw [map_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [MvPolynomial.eval_monomial]

lemma summable_pow_degree {ι : Type*} [Finite ι] {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    Summable (fun d : ι →₀ ℕ => a ^ d.degree) := by
  classical
  refine summable_of_sum_le (c := (1 - a)⁻¹ ^ Nat.card ι) (fun _ => pow_nonneg ha _) fun s => ?_
  letI := Fintype.ofFinite ι
  let t (i : ι) := s.image (fun d => d i)
  let u := s.image (fun d : ι →₀ ℕ => ⇑d)
  have hsub : u ⊆ Fintype.piFinset t := fun f hf => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hf
    exact Fintype.mem_piFinset.mpr fun _ => Finset.mem_image_of_mem _ hd
  calc ∑ d ∈ s, a ^ d.degree
      = ∑ f ∈ u, ∏ i : ι, a ^ f i := by
        rw [Finset.sum_image DFunLike.coe_injective.injOn]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
    _ ≤ ∑ f ∈ Fintype.piFinset t, ∏ i : ι, a ^ f i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg ha _
    _ = ∏ i : ι, ∑ n ∈ t i, a ^ n := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ _i : ι, (1 - a)⁻¹ := by
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg ha _) fun i _ => ?_
        have hs := hasSum_geometric_of_lt_one ha ha'
        rw [← hs.tsum_eq]; exact hs.summable.sum_le_tsum _ (fun _ _ => pow_nonneg ha _)
    _ = (1 - a)⁻¹ ^ Nat.card ι := by simp [Nat.card_eq_fintype_card]

lemma sup_ratio_bounds {w : World} {ι : Type*} [Fintype ι] {r : ι → ℝ} {x : ι → ℂ}
    (hx : x ∈ WorldA.disc w r) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ x ∈ WorldA.cdisc w (fun i => ρ * r i) := by
  classical
  have hr : ∀ i, 0 < r i := disc_pos hx
  let ρ : ℝ := Finset.univ.fold max 0 (fun i : ι => w.v (x i) / r i)
  have hρ_le (i : ι) : w.v (x i) / r i ≤ ρ := by
    have aux (s : Finset ι) (hi : i ∈ s) : w.v (x i) / r i ≤ s.fold max 0 (fun j => w.v (x j) / r j) := by
      induction s using Finset.induction_on with
      | empty => exact (Finset.notMem_empty _ hi).elim
      | insert b s _ ih =>
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hi with rfl | hs
        · exact le_max_left _ _
        · exact (ih hs).trans (le_max_right _ _)
    exact aux Finset.univ (Finset.mem_univ i)
  have hρ_nn : 0 ≤ ρ := by
    have aux (s : Finset ι) : 0 ≤ s.fold max 0 (fun j => w.v (x j) / r j) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert b s _ ih => rw [Finset.fold_insert_idem]; exact ih.trans (le_max_right _ _)
    exact aux Finset.univ
  have hρ_lt : ρ < 1 := by
    have aux (s : Finset ι) : s.fold max 0 (fun j => w.v (x j) / r j) < 1 := by
      induction s using Finset.induction_on with
      | empty => norm_num
      | insert b s _ ih => rw [Finset.fold_insert_idem]; exact max_lt ((div_lt_one (hr b)).mpr (hx b)) ih
    exact aux Finset.univ
  exact ⟨ρ, hρ_nn, hρ_lt, fun i => (div_le_iff₀ (hr i)).mp (hρ_le i)⟩

/-! ### Non-uniform Cauchy estimate & convergence from coeff bound -/

lemma CoeffBound.converges {w : World} {ι : Type*} [Finite ι] {r : ι → ℝ}
    {F : MvPowerSeries ι ℂ} {B : ℝ} (hF : CoeffBound w r F B) :
    WorldA.Converges w r F := by
  intro x hx
  letI := Fintype.ofFinite ι
  obtain ⟨ρ, hρ_nn, hρ_lt, hxd⟩ := sup_ratio_bounds hx
  exact exists_hasSum ((summable_pow_degree (ι := ι) hρ_nn hρ_lt).mul_left B) fun d =>
    hF.term_le_mul hρ_nn hxd d

lemma gauss_coeffBound {w : World} {ι : Type*} [Finite ι] {r : ι → ℝ}
    {F : MvPowerSeries ι ℂ} {B : ℝ} (hF : WorldA.Gauss w r F B) (hr : ∀ i, 0 < r i) :
    CoeffBound w r F B := by
  classical
  intro d
  letI := Fintype.ofFinite ι
  have hbound_a (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
      w.v (coeff d F) * (a ^ d.degree * monVal d r) ≤ B := by
    have hs_pos (i : ι) : 0 < a * r i := mul_pos ha (hr i)
    have hs_lt (i : ι) : a * r i < r i := mul_lt_of_lt_one_left (hr i) ha1
    choose x hx hx' using fun i => PktWorld.exists_between w (hs_pos i) (hs_lt i)
    choose z hz hz' using fun i => PktWorld.exists_between w ((hs_pos i).trans (hx i)) (hx' i)
    obtain ⟨yz, hyz⟩ := hF.converges z hz'
    obtain ⟨sz, hsz⟩ := hyz 1 zero_lt_one
    let M : ℝ := max (w.loss 2) (sz.fold max 0 fun e => w.v (coeff e F * e.prod fun i n => z i ^ n))
    have hM_pos : 0 < M :=
      lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (PktWorld.one_le_loss w (by norm_num))) (le_max_left _ _)
    have hterm_z (e : ι →₀ ℕ) : w.v (coeff e F) * monVal e (fun i => w.v (z i)) ≤ M := by
      rw [← v_monVal, ← map_mul]
      by_cases he : e ∈ sz
      · have aux (s : Finset (ι →₀ ℕ)) (hs : e ∈ s) :
            w.v (coeff e F * e.prod fun i n => z i ^ n) ≤
              s.fold max 0 (fun f => w.v (coeff f F * f.prod fun i n => z i ^ n)) := by
          induction s using Finset.induction_on with
          | empty => exact (Finset.notMem_empty _ hs).elim
          | insert b s _ ih =>
            rw [Finset.fold_insert_idem]
            rcases Finset.mem_insert.mp hs with rfl | hs'
            · exact le_max_left _ _
            · exact (ih hs').trans (le_max_right _ _)
        exact (aux sz he).trans (le_max_right _ _)
      · have h1 := hsz (insert e sz) (Finset.subset_insert e sz)
        have h2 := hsz sz Finset.Subset.rfl
        have hdiff : coeff e F * e.prod (fun i n => z i ^ n) =
            ((∑ f ∈ insert e sz, coeff f F * f.prod fun i n => z i ^ n) - yz) -
            ((∑ f ∈ sz, coeff f F * f.prod fun i n => z i ^ n) - yz) := by
          rw [Finset.sum_insert he]; ring
        change w.v (coeff e F * e.prod fun i n => z i ^ n) ≤ M
        rw [hdiff]
        exact ((PktWorld.v_sub w _ _).trans (by
          rw [mul_comm]
          exact mul_le_of_le_one_left (PktWorld.loss_nonneg w (by norm_num)) (max_le h1 h2))).trans (le_max_left _ _)
    have hx_in_z : x ∈ WorldA.disc w (fun i => w.v (z i)) := fun i => hz i
    obtain ⟨ρ, hρ_nn, hρ_lt, hxz⟩ := sup_ratio_bounds hx_in_z
    have hterm_y (y : ι → ℂ) (hy : ∀ i, w.v (y i) = w.v (x i)) (e : ι →₀ ℕ) :
        w.v (coeff e F * e.prod fun i n => y i ^ n) ≤ M * ρ ^ e.degree := by
      change w.v (coeff e F * monVal e y) ≤ M * ρ ^ e.degree
      rw [map_mul, v_monVal]
      have hfac : monVal e (fun i => w.v (y i)) ≤ ρ ^ e.degree * monVal e (fun i => w.v (z i)) := by
        rw [← monVal_const, ← monVal_mul]
        refine monVal_mono e (fun _ => w.v.nonneg _) fun i => by rw [hy i]; exact hxz i
      calc w.v (coeff e F) * monVal e (fun i => w.v (y i))
          ≤ w.v (coeff e F) * (ρ ^ e.degree * monVal e (fun i => w.v (z i))) :=
              mul_le_mul_of_nonneg_left hfac (w.v.nonneg _)
        _ = (w.v (coeff e F) * monVal e (fun i => w.v (z i))) * ρ ^ e.degree := by ring
        _ ≤ M * ρ ^ e.degree := mul_le_mul_of_nonneg_right (hterm_z e) (pow_nonneg hρ_nn _)
    have hsum_rho : Summable (fun e : ι →₀ ℕ => M * ρ ^ e.degree) :=
      (summable_pow_degree (ι := ι) hρ_nn hρ_lt).mul_left M
    have hle_B : w.v (coeff d F * d.prod fun i n => x i ^ n) ≤ B := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hε2 : 0 < ε / 2 := half_pos hε
      let S := ∑' e : ι →₀ ℕ, M * ρ ^ e.degree
      have hmem : Set.Ioo (S - ε / 2) (S + ε / 2) ∈ 𝓝 S := Ioo_mem_nhds (by linarith) (by linarith)
      obtain ⟨t0, ht0⟩ := eventually_atTop.mp (Tendsto.eventually hsum_rho.hasSum hmem)
      have ht_disj (u : Finset (ι →₀ ℕ)) (hdu : Disjoint (insert d t0) u) :
          ∑ e ∈ u, M * ρ ^ e.degree ≤ ε / 2 := by
        have h1 : S - ε / 2 < ∑ e ∈ insert d t0, M * ρ ^ e.degree := (ht0 (insert d t0) (Finset.subset_insert d t0)).1
        have h2 : ∑ e ∈ insert d t0 ∪ u, M * ρ ^ e.degree ≤ S :=
          hsum_rho.sum_le_tsum (insert d t0 ∪ u) (fun _ _ => mul_nonneg hM_pos.le (pow_nonneg hρ_nn _))
        rw [Finset.sum_union hdu] at h2; linarith
      let P := truncPoly (insert d t0) F
      have hP : w.v (P.coeff d * monVal d x) ≤ B + ε := by
        refine cauchy_poly_torus w P x (fun y hy => ?_) d
        have hyc : y ∈ WorldA.disc w r := fun i => (hy i).trans_lt (hx' i)
        obtain ⟨yy, hyy⟩ := hF.converges y hyc
        have hvy : w.v yy ≤ B := (sums_eq hyy) ▸ hF.bound y hyc
        obtain ⟨sy, hsy⟩ := hyy (ε / 2) hε2
        let u := (insert d t0 ∪ sy) \ insert d t0
        have hdu : Disjoint (insert d t0) u := Finset.disjoint_sdiff
        have hunion : insert d t0 ∪ u = insert d t0 ∪ sy := Finset.union_sdiff_of_subset Finset.subset_union_left
        have hdiff_eq : P.eval y - yy =
            ((∑ e ∈ insert d t0 ∪ u, coeff e F * e.prod fun i n => y i ^ n) - yy) -
            ∑ e ∈ u, coeff e F * e.prod fun i n => y i ^ n := by
          change (truncPoly (insert d t0) F).eval y - yy = _
          rw [eval_truncPoly, Finset.sum_union hdu]; unfold monVal; ring
        have h1 : w.v ((∑ e ∈ insert d t0 ∪ u, coeff e F * e.prod fun i n => y i ^ n) - yy) ≤ ε / 2 :=
          hsy _ (hunion ▸ Finset.subset_union_right)
        have h2 : w.v (∑ e ∈ u, coeff e F * e.prod fun i n => y i ^ n) ≤ ε / 2 :=
          (v_sum_le_sum w u _).trans ((Finset.sum_le_sum fun e _ => hterm_y y hy e).trans (ht_disj u hdu))
        have hstep := w.v.sub_le ((∑ e ∈ insert d t0 ∪ u, coeff e F * e.prod fun i n => y i ^ n) - yy) 0
          (∑ e ∈ u, coeff e F * e.prod fun i n => y i ^ n)
        rw [sub_zero, zero_sub, w.v.map_neg] at hstep
        have hadd := w.v.add_le (P.eval y - yy) yy
        rw [sub_add_cancel, hdiff_eq] at hadd; linarith
      rwa [coeff_truncPoly_of_mem (insert d t0) F (Finset.mem_insert_self d t0)] at hP
    change w.v (coeff d F * monVal d x) ≤ B at hle_B
    rw [map_mul, v_monVal] at hle_B
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (w.v.nonneg _)) hle_B
    rw [← monVal_const, ← monVal_mul]
    exact monVal_mono d (fun i => (hs_pos i).le) fun i => (hx i).le
  let φ (a : ℝ) := w.v (coeff d F) * (a ^ d.degree * monVal d r)
  have hφ : Continuous φ := ((continuous_id.pow d.degree).mul continuous_const).const_mul _
  suffices φ 1 ≤ B by simpa [φ] using this
  have hseq : Tendsto (fun n : ℕ => φ (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (φ 1)) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n => by
        dsimp [Function.comp]; push_cast; ring
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    exact hφ.continuousAt.tendsto.comp h1
  refine le_of_tendsto hseq (Eventually.of_forall fun n => ?_)
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  exact hbound_a (1 - 1 / ((n : ℝ) + 2))
    (by have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one hn).mpr (by linarith); linarith)
    (by have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos one_pos hn; linarith)

lemma gauss_coeff_uniform {w : World} {ι : Type*} [Finite ι] {r : ℝ}
    {F : MvPowerSeries ι ℂ} {B : ℝ} (hF : WorldA.Gauss w (fun _ => r) F B) (hr : 0 < r)
    (d : ι →₀ ℕ) : w.v (coeff d F) * r ^ d.degree ≤ B := by
  rw [← monVal_const]
  exact gauss_coeffBound hF (fun _ => hr) d

lemma gauss_eq_zero {w : World} {ι : Type*} [Finite ι] {r : ι → ℝ}
    {F : MvPowerSeries ι ℂ} (hF : WorldA.Gauss w r F 0) (hr : ∀ i, 0 < r i) : F = 0 := by
  ext d
  have hv : w.v (coeff d F) ≤ 0 :=
    le_of_mul_le_mul_right (by rw [zero_mul]; exact gauss_coeffBound hF hr d) (monVal_pos d hr)
  simpa using le_antisymm hv (w.v.nonneg _)

lemma hasSeries_unique {w : World} {ι : Type*} [Finite ι] {r : ι → ℝ} {f : (ι → ℂ) → ℂ}
    {F G : MvPowerSeries ι ℂ} (hf : WorldA.HasSeries w r f F) (hg : WorldA.HasSeries w r f G)
    (hr : ∀ i, 0 < r i) : F = G :=
  sub_eq_zero.mp (gauss_eq_zero (hasSeries_gauss (hasSeries_sub hf hg) (B := 0) (fun _ _ => by simp)) hr)

lemma hasSeries_series_eq {w : World} {ι : Type*} [Finite ι] {r : ι → ℝ} {f : (ι → ℂ) → ℂ}
    {F : MvPowerSeries ι ℂ} (hf : WorldA.HasSeries w r f F) (hr : ∀ i, 0 < r i) :
    WorldA.series w f = F := by
  obtain ⟨s, hs, hg⟩ := Classical.epsilon_spec (show ∃ G s, (∀ i, 0 < s i) ∧ WorldA.HasSeries w s f G from ⟨F, r, hr, hf⟩)
  exact hasSeries_unique (hasSeries_restrict hg (fun i => min_le_left (s i) (r i)))
    (hasSeries_restrict hf (fun i => min_le_right (s i) (r i))) (fun i => lt_min (hs i) (hr i))

end PatchA
end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
