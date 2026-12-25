import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U02Base
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.MvPowerSeries.Substitution

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.W

/-! ### Pure-Mathlib World.{v_of_pow, exists_between, exists_count, cauchy} (from EC/World, EC/DiskMax, EC/Coefficient; zero EC curve deps, zero mist tactics) -/
section
noncomputable section
namespace Conjectures.Bsd.ShaAvCoarseV1.World

lemma v_of_pow (w : World) {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) : w.v z = 1 := by
  apply (pow_left_inj₀ (w.v.nonneg z) zero_le_one hn.ne').mp
  rw [← map_pow, h, map_one, one_pow]

lemma v_nat_unit {p : Nat.Primes} (e : ℂ ≃+* Cp p) (n : ℕ) : (fin e).v (n : ℂ) = 1 ↔ ¬ p.val ∣ n := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  rw [v_nat_fin]
  have h1 : ‖(n : ℚ_[p.val])‖ ≤ 1 := by exact_mod_cast Padic.norm_int_le_one n
  have h2 : ‖(n : ℚ_[p.val])‖ < 1 ↔ (p.val : ℤ) ∣ (n : ℤ) := by
    simpa using (Padic.norm_intCast_lt_one_iff (p := p.val) : ‖((n : ℤ) : ℚ_[p.val])‖ < 1 ↔ _)
  constructor
  · intro he hd
    have hd' : (p.val : ℤ) ∣ (n : ℤ) := by exact_mod_cast hd
    linarith [h2.mpr hd']
  · intro hd
    have hd' : ¬ (p.val : ℤ) ∣ (n : ℤ) := fun h => hd (by exact_mod_cast h)
    exact le_antisymm h1 (not_lt.mp fun hlt => hd' (h2.mp hlt))

lemma exists_between (w : World) {a b : ℝ} (ha : 0 < a) (h : a < b) :
    ∃ z, a < w.v z ∧ w.v z < b := by
  obtain ⟨c, u⟩ : ∃ c, 1 < w.v c := by
    cases w with
    | inf g => exact ⟨2, by rw [v_inf, map_ofNat]; norm_num⟩
    | @fin p e =>
      refine ⟨(p.val : ℂ)⁻¹, ?_⟩
      letI : Fact p.val.Prime := ⟨p.property⟩
      rw [map_inv₀, v_nat_fin, Padic.norm_p, inv_inv]
      exact_mod_cast p.prop.one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (w.v c) ((one_lt_div ha).mpr h)
  have n0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; rw [pow_zero] at hn; exact u.not_gt hn)
  rw [div_pow, lt_div_iff₀ (pow_pos ha _)] at hn
  obtain ⟨m, l, r⟩ := exists_mem_Ico_zpow (pow_pos ha n) u
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ (m + 1)) n0
  refine ⟨z, ?_⟩
  rw [← pow_lt_pow_iff_left₀ ha.le (w.v.nonneg _) n0.ne',
    ← pow_lt_pow_iff_left₀ (w.v.nonneg _) (ha.trans h).le n0.ne', ← map_pow, hz, map_zpow₀]
  refine ⟨r, ?_⟩
  rw [zpow_add_one₀ (zero_lt_one.trans u).ne']
  exact (mul_le_mul_of_nonneg_right l (w.v.nonneg _)).trans_lt (by rwa [mul_comm])

lemma exists_count (w : World) (m : ℕ) : ∃ n : ℕ, m < n ∧ w.v (n : ℂ) = w.loss n := by
  cases w with
  | inf g => exact ⟨m + 1, m.lt_succ_self, by rw [v_inf, map_natCast, Complex.norm_natCast, loss_inf]⟩
  | @fin p e =>
    obtain ⟨q, l, qpr⟩ := Nat.exists_infinite_primes (max (m + 1) (p.val + 1))
    refine ⟨q, by omega, ?_⟩
    exact (v_nat_unit e q).mpr (mt (Nat.prime_dvd_prime_iff_eq p.prop qpr).mp (by omega))

lemma cauchy (w : World) {ι : Type*} (s : Finset ι) (p : ι → ℕ) (c : ι → ℂ)
    (inj : Set.InjOn p s) (x : ℂ) {A : ℝ}
    (h : ∀ z, w.v z = w.v x → w.v (∑ i ∈ s, c i * z ^ p i) ≤ A)
    {i} (hi : i ∈ s) :
    w.v (c i * x ^ p i) ≤ A := by
  obtain ⟨n, l, r⟩ := w.exists_count (s.sup p)
  have pos : 0 < n := by omega
  have sm {j} (hj : j ∈ s) : p j < n := lt_of_le_of_lt (Finset.le_sup (f := p) hj) l
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp _ pos.ne'⟩
  have vζ := w.v_of_pow pos hζ.pow_eq_one
  let F (k : ℕ) := ∑ j ∈ s, c j * x ^ p j * (ζ ^ p j / ζ ^ p i) ^ k
  have sum : ∑ k ∈ Finset.range n, F k = c i * x ^ p i * n := by
    have hζ0 : ζ ≠ 0 := fun hz => by rw [hz, map_zero] at vζ; norm_num at vζ
    have nz : ζ ^ p i ≠ 0 := pow_ne_zero _ hζ0
    unfold F
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [div_self nz]
    · intro j hj ne
      have u : ζ ^ p j / ζ ^ p i ≠ 1 := mt (div_eq_one_iff_eq nz).mp
        (mt (hζ.pow_inj (sm hj) (sm hi)) (mt (inj hj hi) ne))
      rw [geom_sum_eq u, div_pow, pow_right_comm ζ _ n, pow_right_comm ζ (p i) n,
        hζ.pow_eq_one]
      simp
  have b (k : ℕ) : w.v (F k) ≤ A := by
    have a : F k = (∑ j ∈ s, c j * (x * ζ ^ k) ^ p j) / (ζ ^ p i) ^ k := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by rw [div_pow, mul_pow, pow_right_comm ζ k]; ring
    rw [a, map_div₀, map_pow, map_pow, vζ, one_pow, one_pow, div_one]
    exact h _ (by simp [vζ])
  have ub := W.v_sum w (Finset.range n) F ((w.v.nonneg _).trans (b 0)) fun k _ => b k
  rw [sum, map_mul, r, Finset.card_range, mul_comm] at ub
  exact le_of_mul_le_mul_left ub (W.loss_pos w (by exact_mod_cast pos))

end Conjectures.Bsd.ShaAvCoarseV1.World
end
end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Analytic/Defs.lean -/
private lemma stdExistsBetweenA {α : Type*} [LinearOrder α] [DenselyOrdered α] {a b : α} (h : a < b) : ∃ c, a < c ∧ c < b := exists_between h
/-!
# Local analytic estimates: basic definitions

We work with the absolute values of `RankCircuits.EC.World`, i.e.,
archimedean and nonarchimedean absolute values on ℂ obtained by
identifying ℂ with ℂ or ℂₚ by a field isomorphism.
The analytic toolkit here will let us control Taylor expansions in all
of them.

We call a function analytic on an open polydisc if it is uniformly
approximable by polynomials on each strictly smaller closed polydisc.
We'll give equivalent descriptions via power series.

These definitions are intended for a finite (possibly empty) set ι of
variables. No ambient topology needs to be installed; everything is
expressed using absolute values, to ease working with multiple absolute
values on the same field.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.World

variable (w : World) {ι : Type*}

/-- Open polydisc at zero. -/
def disc (r : ι → ℝ) : Set (ι → ℂ) := {x | ∀ i, w.v (x i) < r i}

/-- Closed polydisc at zero. -/
def cdisc (r : ι → ℝ) : Set (ι → ℂ) := {x | ∀ i, w.v (x i) ≤ r i}

/-- Uniformly approximable by polynomials on a set. -/
def PolyApprox (s : Set (ι → ℂ)) (f : (ι → ℂ) → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : MvPolynomial ι ℂ, ∀ x ∈ s, w.v (p.eval x - f x) ≤ ε

/-- Analytic on an open polydisc at zero. -/
def Analytic (r : ι → ℝ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∀ s : ι → ℝ, (∀ i, s i < r i) → w.PolyApprox (w.cdisc s) f

/-- Analytic locally at a point. -/
def AnalyticAt (f : (ι → ℂ) → ℂ) (x : ι → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ w.Analytic (fun _ => r) (fun y => f (x + y))

/-- A sum with respect to this absolute value. -/
def HasSum {α : Type*} (f : α → ℂ) (a : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Finset α, ∀ t : Finset α, s ⊆ t →
    w.v ((∑ i ∈ t, f i) - a) ≤ ε

/-- Evaluation as a convergent series. -/
def Sums (F : MvPowerSeries ι ℂ) (x : ι → ℂ) (y : ℂ) : Prop :=
  w.HasSum (fun d => MvPowerSeries.coeff d F * d.prod (fun i n => x i ^ n)) y

/-- Sum of a convergent power series. -/
def sum (F : MvPowerSeries ι ℂ) (x : ι → ℂ) : ℂ :=
  Classical.epsilon (w.Sums F x)

/-- Converges on the open polydisc at zero. -/
def Converges (r : ι → ℝ) (F : MvPowerSeries ι ℂ) : Prop :=
  ∀ x ∈ w.disc r, ∃ y, w.Sums F x y

/-- Convergence and a sup norm bound on the open polydisc at zero. -/
structure Gauss (r : ι → ℝ) (F : MvPowerSeries ι ℂ) (B : ℝ) : Prop where
  converges : w.Converges r F
  bound : ∀ x ∈ w.disc r, w.v (w.sum F x) ≤ B

/-- Represents the function by series summation on the open polydisc
at zero. -/
def HasSeries (r : ι → ℝ) (f : (ι → ℂ) → ℂ) (F : MvPowerSeries ι ℂ) : Prop :=
  ∀ x ∈ w.disc r, w.Sums F x (f x)

/-- Power series at zero of a function analytic at zero. -/
def series (f : (ι → ℂ) → ℂ) : MvPowerSeries ι ℂ :=
  Classical.epsilon (fun F => ∃ r, (∀ i, 0 < r i) ∧ w.HasSeries r f F)

/-- Power series at a point, of a function analytic there. -/
def seriesAt (f : (ι → ℂ) → ℂ) (x : ι → ℂ) : MvPowerSeries ι ℂ :=
  w.series (fun y => f (x + y))

end Conjectures.Bsd.ShaAvCoarseV1.World
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Analytic/Basic.lean -/
/-!
# Elementary properties
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.World

open MvPowerSeries
variable {ι : Type*} (w : World) {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}

lemma mem_disc : x ∈ w.disc r ↔ ∀ i, w.v (x i) < r i := Iff.rfl

lemma mem_cdisc : x ∈ w.cdisc r ↔ ∀ i, w.v (x i) ≤ r i := Iff.rfl

lemma zero_mem_disc (hr : ∀ i, 0 < r i) : (0 : ι → ℂ) ∈ w.disc r :=
  fun i => by simpa using hr i

lemma zero_mem_cdisc (hr : ∀ i, 0 ≤ r i) : (0 : ι → ℂ) ∈ w.cdisc r :=
  fun i => by simpa using hr i

lemma disc_pos (hx : x ∈ w.disc r) (i : ι) : 0 < r i :=
  (w.v.nonneg _).trans_lt (hx i)

lemma cdisc_nonneg (hx : x ∈ w.cdisc r) (i : ι) : 0 ≤ r i :=
  (w.v.nonneg _).trans (hx i)

lemma disc_mono (h : r ≤ s) : w.disc r ⊆ w.disc s := fun _ hx i => (hx i).trans_le (h i)

lemma cdisc_mono (h : r ≤ s) : w.cdisc r ⊆ w.cdisc s := fun _ hx i => (hx i).trans (h i)

lemma disc_subset_cdisc : w.disc r ⊆ w.cdisc r := fun _ hx i => (hx i).le

lemma cdisc_subset_disc (h : ∀ i, r i < s i) : w.cdisc r ⊆ w.disc s :=
  fun _ hx i => (hx i).trans_lt (h i)

lemma exists_disc (hx : x ∈ w.disc r) :
    ∃ s : ι → ℝ, (∀ i, s i < r i) ∧ x ∈ w.disc s := by
  choose s h hs using fun i => stdExistsBetweenA (hx i)
  exact ⟨s, hs, h⟩

open Filter Topology in
lemma exists_mul [Finite ι] (hs : ∀ i, s i < r i) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ i, s i < a * r i := by
  have : ∀ᶠ a in 𝓝[<] (1 : ℝ), 0 < a ∧ a < 1 ∧ ∀ i, s i < a * r i := by
    refine (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
      (Eventually.and self_mem_nhdsWithin (eventually_all.2 fun i => ?_))
    exact eventually_nhdsWithin_of_eventually_nhds <|
      (continuous_id'.mul continuous_const).continuousAt.eventually <|
        lt_mem_nhds (by simpa using hs i)
  exact this.exists

lemma exists_disc_mul [Finite ι] (hx : x ∈ w.disc r) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ x ∈ w.disc (fun i => a * r i) :=
  exists_mul hx

lemma exists_pos_lt [Finite ι] (hr : ∀ i, 0 < r i) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, a < r i := by
  open Filter Topology in
  have : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ ∀ i, a < r i :=
    Eventually.and self_mem_nhdsWithin <|
      eventually_all.2 fun i => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hr i))
  exact this.exists

variable {w}

lemma PolyApprox.restrict {S T : Set (ι → ℂ)} (hf : w.PolyApprox S f) (h : T ⊆ S) :
    w.PolyApprox T f := by
  intro ε hε
  obtain ⟨p, hp⟩ := hf ε hε
  exact ⟨p, fun _ hx => hp _ (h hx)⟩

lemma PolyApprox.congr {S : Set (ι → ℂ)} (hf : w.PolyApprox S f) (h : S.EqOn f g) :
    w.PolyApprox S g := by
  intro ε hε
  obtain ⟨p, hp⟩ := hf ε hε
  exact ⟨p, fun _ hx => h hx ▸ hp _ hx⟩

lemma Analytic.restrict (hf : w.Analytic r f) (h : s ≤ r) :
    w.Analytic s f := fun t ht => hf t fun i => (ht i).trans_le (h i)

lemma Analytic.congr (hf : w.Analytic r f) (h : (w.disc r).EqOn f g) :
    w.Analytic r g := fun _ ht => (hf _ ht).congr (h.mono (w.cdisc_subset_disc ht))

lemma Analytic.of_pos (hf : (∀ i, 0 < r i) → w.Analytic r f) :
    w.Analytic r f := by
  by_cases hr : ∀ i, 0 < r i
  · exact hf hr
  · exact fun _ ht _ _ => ⟨0, fun _ hx =>
      (hr (w.disc_pos (w.cdisc_subset_disc ht hx))).elim⟩

lemma eq_of_v_eps {a b : ℂ} (h : ∀ ε : ℝ, 0 < ε → w.v (a - b) ≤ ε) : a = b := by
  have : w.v (a - b) ≤ 0 := le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε
  simpa using le_antisymm this (w.v.nonneg _)

lemma HasSum.unique {α : Type*} {u : α → ℂ} {a b : ℂ}
    (ha : w.HasSum u a) (hb : w.HasSum u b) : a = b := by
  classical
  refine eq_of_v_eps (w := w) fun ε hε => ?_
  obtain ⟨s, hs⟩ := ha _ (half_pos hε)
  obtain ⟨t, ht⟩ := hb _ (half_pos hε)
  apply (w.v.sub_le _ (∑ i ∈ s ∪ t, u i) _).trans
  rw [w.v.map_sub]
  exact (add_le_add (hs _ Finset.subset_union_left)
    (ht _ Finset.subset_union_right)).trans_eq (add_halves ε)

lemma Sums.unique {a b : ℂ} (ha : w.Sums F x a) (hb : w.Sums F x b) : a = b :=
  HasSum.unique ha hb

lemma Sums.eq {a : ℂ} (ha : w.Sums F x a) : w.sum F x = a :=
  Sums.unique (Classical.epsilon_spec ⟨_, ha⟩) ha

lemma Converges.restrict (hF : w.Converges r F) (h : s ≤ r) :
    w.Converges s F := fun _ hx => hF _ (w.disc_mono h hx)

lemma Converges.hasSeries (hF : w.Converges r F) :
    w.HasSeries r (w.sum F) F :=
  fun _ hx => Classical.epsilon_spec (hF _ hx)

lemma HasSeries.converges (hf : w.HasSeries r f F) : w.Converges r F :=
  fun _ hx => ⟨_, hf _ hx⟩

lemma HasSeries.restrict (hf : w.HasSeries r f F) (h : s ≤ r) :
    w.HasSeries s f F := fun _ hx => hf _ (w.disc_mono h hx)

lemma HasSeries.sum_eq (hf : w.HasSeries r f F) (hx : x ∈ w.disc r) :
    w.sum F x = f x := (hf _ hx).eq

lemma HasSeries.congr (hf : w.HasSeries r f F) (h : (w.disc r).EqOn f g) :
    w.HasSeries r g F := fun _ hx => h hx ▸ hf _ hx

lemma HasSeries.of_pos (hf : (∀ i, 0 < r i) → w.HasSeries r f F) :
    w.HasSeries r f F := fun _ hx => hf (w.disc_pos hx) _ hx

lemma Gauss.mono (hF : w.Gauss r F B) {B' : ℝ} (h : B ≤ B') :
    w.Gauss r F B' := ⟨hF.converges, fun _ hx => (hF.bound _ hx).trans h⟩

lemma Gauss.restrict (hF : w.Gauss r F B) (h : s ≤ r) :
    w.Gauss s F B :=
  ⟨hF.converges.restrict h, fun _ hx => hF.bound _ (w.disc_mono h hx)⟩

lemma Gauss.nonneg (hF : w.Gauss r F B) (hr : ∀ i, 0 < r i) : 0 ≤ B :=
  (w.v.nonneg _).trans (hF.bound _ (w.zero_mem_disc hr))

lemma HasSeries.gauss (hf : w.HasSeries r f F)
    (h : ∀ x ∈ w.disc r, w.v (f x) ≤ B) : w.Gauss r F B :=
  ⟨hf.converges, fun _ hx => by rw [hf.sum_eq hx]; exact h _ hx⟩

/-! ### Monomials -/

section
variable {R : Type*} [CommMonoid R]

/-- Evaluation of a monomial. -/
def monomialValue (d : ι →₀ ℕ) (x : ι → R) : R :=
  d.prod fun i n => x i ^ n

variable (d : ι →₀ ℕ)

lemma monomialValue_mul (x y : ι → R) :
    monomialValue d (fun i => x i * y i) = monomialValue d x * monomialValue d y := by
  simp only [monomialValue, mul_pow, Finsupp.prod_mul]

lemma monomialValue_const (a : R) :
    monomialValue d (fun _ => a) = a ^ d.degree := by
  simp [monomialValue, Finsupp.prod, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]

lemma monomialValue_pos (hr : ∀ i, 0 < r i) : 0 < monomialValue d r :=
  Finset.prod_pos fun _ _ => pow_pos (hr _) _

lemma monomialValue_nonneg (hr : ∀ i, 0 ≤ r i) : 0 ≤ monomialValue d r :=
  Finset.prod_nonneg fun _ _ => pow_nonneg (hr _) _

lemma monomialValue_mono (hr : ∀ i, 0 ≤ r i) (h : r ≤ s) :
    monomialValue d r ≤ monomialValue d s :=
  Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (hr _) _)
    fun _ _ => pow_le_pow_left₀ (hr _) (h _) _

lemma v_monomialValue (w : World) (x : ι → ℂ) :
    w.v (monomialValue d x) = monomialValue d (fun i => w.v (x i)) := by
  simp [monomialValue, Finsupp.prod]

lemma v_monomialValue_le (hx : x ∈ w.cdisc r) :
    w.v (monomialValue d x) ≤ monomialValue d r := by
  rw [v_monomialValue]
  exact monomialValue_mono d (fun _ => w.v.nonneg _) hx

end

lemma sums_iff {a : ℂ} :
    w.Sums F x a ↔ w.HasSum (fun d => coeff d F * monomialValue d x) a :=
  Iff.rfl

variable (w)

/-- Finite support sums. -/
lemma hasSum_finite {α : Type*} (u : α → ℂ) (s : Finset α)
    (h : ∀ i ∉ s, u i = 0) : w.HasSum u (∑ i ∈ s, u i) := by
  refine fun _ he => ⟨s, fun _ ht => ?_⟩
  rw [← Finset.sum_subset ht (fun i _ => h i)]
  simpa using he.le

lemma sums_zero_arg (F : MvPowerSeries ι ℂ) :
    w.Sums F 0 (constantCoeff F) := by
  classical
  rw [sums_iff]
  let u (d : ι →₀ ℕ) := coeff d F * monomialValue d (0 : ι → ℂ)
  have : constantCoeff F = ∑ d ∈ ({0} : Finset _), u d := by simp [u, monomialValue]
  rw [this]
  refine w.hasSum_finite u _ fun d hd => ?_
  have hd' : d.degree ≠ 0 := by simpa [Finsupp.degree_eq_zero_iff] using hd
  dsimp only [u]
  rw [show (0 : ι → ℂ) = fun _ => 0 from rfl, monomialValue_const, zero_pow hd', mul_zero]

@[simp] lemma sum_apply_zero (F : MvPowerSeries ι ℂ) :
    w.sum F 0 = constantCoeff F :=
  (w.sums_zero_arg F).eq

lemma HasSeries.constantCoeff {w : World} (hf : w.HasSeries r f F) (hr : ∀ i, 0 < r i) :
    constantCoeff F = f 0 := by
  simpa using hf.sum_eq (w.zero_mem_disc hr)

/-! ### Polynomials -/

lemma sums_poly (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    w.Sums p x (p.eval x) := by
  rw [sums_iff, MvPolynomial.eval_eq]
  refine w.hasSum_finite _ _ fun d hd => ?_
  have : p.coeff d = 0 := by simpa using hd
  simp [this]

lemma sum_poly (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    w.sum p x = p.eval x :=
  (w.sums_poly p x).eq

variable (r)

lemma hasSeries_poly (p : MvPolynomial ι ℂ) :
    w.HasSeries r (fun x => p.eval x) p :=
  fun _ _ => w.sums_poly _ _

lemma converges_poly (p : MvPolynomial ι ℂ) : w.Converges r p :=
  (w.hasSeries_poly r p).converges

lemma polyApprox_poly (S : Set (ι → ℂ)) (p : MvPolynomial ι ℂ) :
    w.PolyApprox S (fun x => p.eval x) :=
  fun _ he => ⟨p, fun _ _ => by simpa using he.le⟩

lemma analytic_poly (p : MvPolynomial ι ℂ) :
    w.Analytic r (fun x => p.eval x) :=
  fun _ _ => w.polyApprox_poly _ _

@[simp] lemma sum_zero (x : ι → ℂ) :
    w.sum 0 x = 0 := by
  simpa using w.sum_poly 0 x

lemma hasSeries_zero : w.HasSeries r (fun _ => 0) 0 := by
  simpa using w.hasSeries_poly r 0

lemma converges_zero : w.Converges r 0 :=
  (w.hasSeries_zero r).converges

lemma gauss_zero : w.Gauss r 0 0 :=
  (w.hasSeries_zero r).gauss fun _ _ => by simp

lemma analytic_zero : w.Analytic r (fun _ => 0) := by
  simpa using w.analytic_poly r 0

@[simp] lemma sum_one (x : ι → ℂ) :
    w.sum 1 x = 1 := by
  simpa using w.sum_poly 1 x

lemma hasSeries_one : w.HasSeries r (fun _ => 1) 1 := by
  simpa using w.hasSeries_poly r 1

lemma converges_one : w.Converges r 1 :=
  (w.hasSeries_one r).converges

lemma gauss_one : w.Gauss r 1 1 :=
  (w.hasSeries_one r).gauss fun _ _ => by simp

lemma analytic_one : w.Analytic r (fun _ => 1) := by
  simpa using w.analytic_poly r 1

@[simp] lemma sum_C (c : ℂ) (x : ι → ℂ) :
    w.sum (C c) x = c := by
  simpa using w.sum_poly (MvPolynomial.C c) x

lemma hasSeries_C (c : ℂ) : w.HasSeries r (fun _ => c) (C c) := by
  simpa using w.hasSeries_poly r (MvPolynomial.C c)

lemma converges_C (c : ℂ) : w.Converges r (C c) :=
  (w.hasSeries_C r c).converges

lemma gauss_C (c : ℂ) : w.Gauss r (C c) (w.v c) :=
  (w.hasSeries_C r c).gauss fun _ _ => le_rfl

lemma analytic_const (c : ℂ) : w.Analytic r (fun _ => c) := by
  simpa using w.analytic_poly r (MvPolynomial.C c)

@[simp] lemma sum_X (i : ι) (x : ι → ℂ) :
    w.sum (X i) x = x i := by
  simpa using w.sum_poly (MvPolynomial.X i) x

lemma hasSeries_X (i : ι) : w.HasSeries r (fun x => x i) (X i) := by
  simpa using w.hasSeries_poly r (MvPolynomial.X i)

lemma converges_X (i : ι) : w.Converges r (X i) :=
  (w.hasSeries_X r i).converges

lemma gauss_X (i : ι) : w.Gauss r (X i) (r i) :=
  (w.hasSeries_X r i).gauss fun _ hx => (hx i).le

lemma analytic_apply (i : ι) : w.Analytic r (fun x => x i) := by
  simpa using w.analytic_poly r (MvPolynomial.X i)

end Conjectures.Bsd.ShaAvCoarseV1.World
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Analytic/Limit.lean -/
private abbrev stdHasSum {α β : Type*} [AddCommMonoid β] [TopologicalSpace β] (f : α → β) (a : β) : Prop := HasSum f a
/-!
# Limits in a fixed absolute value
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.World

open Filter Topology
variable {α β : Type*} (w : World)

/-- The normed-field model of the world. -/
def NormedModel : World → Type
  | .inf _ => ℂ
  | @fin p _ => Cp p

instance : NormedField w.NormedModel := match w with
  | .inf _ => inferInstanceAs (NormedField ℂ)
  | @fin p _ => inferInstanceAs (NormedField (Cp p))

instance : CompleteSpace w.NormedModel := match w with
  | .inf _ => inferInstanceAs (CompleteSpace ℂ)
  | @fin p _ => inferInstanceAs (CompleteSpace (Cp p))

/-- Transfer to the normed-field model. -/
def loc : ℂ ≃+* w.NormedModel := match w with
  | .inf g => g
  | .fin e => e

@[simp] lemma norm_loc (a : ℂ) : ‖w.loc a‖ = w.v a := by cases w <;> rfl

@[simp] lemma dist_loc (a b : ℂ) : dist (w.loc a) (w.loc b) = w.v (a - b) := by
  rw [dist_eq_norm, ← map_sub, norm_loc]

/-- Convergence of a filter of complex numbers in the chosen absolute value. -/
def Limit (l : Filter α) (f : α → ℂ) (a : ℂ) : Prop :=
  Tendsto (fun i => w.loc (f i)) l (𝓝 (w.loc a))

variable {w} {l : Filter α} {f g : α → ℂ} {a b : ℂ}

lemma limit_iff_lt :
    w.Limit l f a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, w.v (f i - a) < ε := by
  simp only [Limit, Metric.tendsto_nhds, dist_loc]

lemma limit_iff :
    w.Limit l f a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, w.v (f i - a) ≤ ε := by
  rw [limit_iff_lt]
  constructor
  · exact fun h ε he => (h ε he).mono fun _ hi => hi.le
  · exact fun h _ he => (h _ (half_pos he)).mono fun _ hi => hi.trans_lt (half_lt_self he)

lemma Limit.tendsto (hf : w.Limit l f a) :
    Tendsto (fun i => w.loc (f i)) l (𝓝 (w.loc a)) := hf

lemma Limit.unique [l.NeBot] (ha : w.Limit l f a) (hb : w.Limit l f b) :
    a = b :=
  w.loc.injective (tendsto_nhds_unique ha hb)

lemma Limit.norm (hf : w.Limit l f a) :
    Tendsto (fun i => w.v (f i)) l (𝓝 (w.v a)) := by
  simpa using hf.tendsto.norm

lemma limit_const : w.Limit l (fun _ => a) a :=
  tendsto_const_nhds

lemma Limit.congr (hf : w.Limit l f a) (h : f =ᶠ[l] g) : w.Limit l g a :=
  hf.tendsto.congr' (h.mono fun _ => congrArg _)

lemma Limit.comp (hf : w.Limit l f a) {l' : Filter β} {u : β → α}
    (h : Tendsto u l' l) : w.Limit l' (fun i => f (u i)) a :=
  hf.tendsto.comp h

lemma Limit.add (hf : w.Limit l f a) (hg : w.Limit l g b) :
    w.Limit l (fun i => f i + g i) (a + b) := by
  simpa only [Limit, map_add] using hf.tendsto.add hg.tendsto

lemma Limit.sub (hf : w.Limit l f a) (hg : w.Limit l g b) :
    w.Limit l (fun i => f i - g i) (a - b) := by
  simpa only [Limit, map_sub] using hf.tendsto.sub hg.tendsto

lemma Limit.mul (hf : w.Limit l f a) (hg : w.Limit l g b) :
    w.Limit l (fun i => f i * g i) (a * b) := by
  simpa only [Limit, map_mul] using hf.tendsto.mul hg.tendsto

lemma Limit.pow (hf : w.Limit l f a) (n : ℕ) :
    w.Limit l (fun i => f i ^ n) (a ^ n) := by
  simpa only [Limit, map_pow] using hf.tendsto.pow n

lemma Limit.inv (hf : w.Limit l f a) (ha : a ≠ 0) :
    w.Limit l (fun i => (f i)⁻¹) a⁻¹ := by
  simpa only [Limit, map_inv₀] using hf.tendsto.inv₀ (by simpa using ha)

lemma limit_sum {u : β → α → ℂ} {v : β → ℂ}
    (s : Finset β) (h : ∀ j ∈ s, w.Limit l (u j) (v j)) :
    w.Limit l (fun i => ∑ j ∈ s, u j i) (∑ j ∈ s, v j) := by
  simp only [Limit, map_sum]
  exact tendsto_finsetSum s h

lemma limit_prod {u : β → α → ℂ} {v : β → ℂ}
    (s : Finset β) (h : ∀ j ∈ s, w.Limit l (u j) (v j)) :
    w.Limit l (fun i => ∏ j ∈ s, u j i) (∏ j ∈ s, v j) := by
  simp only [Limit, map_prod]
  exact tendsto_finsetProd s h

lemma exists_limit [l.NeBot]
    (h : ∀ ε : ℝ, 0 < ε → ∃ s ∈ l, ∀ i ∈ s, ∀ j ∈ s, w.v (f i - f j) ≤ ε) :
    ∃ a, w.Limit l f a := by
  have : Cauchy (l.map fun i => w.loc (f i)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε he => ?_⟩
    obtain ⟨s, hs, h⟩ := h _ (half_pos he)
    refine ⟨_, image_mem_map hs, ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    rw [dist_loc]
    exact (h i hi j hj).trans_lt (half_lt_self he)
  obtain ⟨b, hb⟩ := CompleteSpace.complete this
  obtain ⟨a, rfl⟩ := w.loc.surjective b
  exact ⟨a, hb⟩

lemma hasSum_iff :
    w.HasSum f a ↔ w.Limit atTop (fun s : Finset α => ∑ i ∈ s, f i) a := by
  simp only [HasSum, limit_iff, eventually_atTop]

lemma hasSum_iff_loc :
    w.HasSum f a ↔ stdHasSum (fun i => w.loc (f i)) (w.loc a) := by
  simp only [hasSum_iff, Limit, map_sum]
  rfl

lemma HasSum.limit (h : w.HasSum f a) :
    w.Limit atTop (fun s : Finset α => ∑ i ∈ s, f i) a :=
  hasSum_iff.mp h

lemma HasSum.term_bound (h : w.HasSum f a) : ∃ B, ∀ i, w.v (f i) ≤ B := by
  obtain ⟨B, hB⟩ :=
    (hasSum_iff_loc.mp h).summable.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
  exact ⟨B, fun i => by simpa using hB (Set.mem_range_self i)⟩

lemma exists_hasSum {M : α → ℝ} (hM : Summable M) (h : ∀ i, w.v (f i) ≤ M i) :
    ∃ a, w.HasSum f a := by
  obtain ⟨b, hb⟩ : Summable (fun i => w.loc (f i)) :=
    hM.of_norm_bounded fun i => by simpa using h i
  obtain ⟨a, rfl⟩ := w.loc.surjective b
  exact ⟨a, hasSum_iff_loc.mpr hb⟩

lemma triangle_sum (w : World) (s : Finset α) (u : α → ℂ) :
    w.v (∑ i ∈ s, u i) ≤ ∑ i ∈ s, w.v (u i) := by
  simpa only [← map_sum, norm_loc] using norm_sum_le s (fun i => w.loc (u i))

end Conjectures.Bsd.ShaAvCoarseV1.World
end
end
