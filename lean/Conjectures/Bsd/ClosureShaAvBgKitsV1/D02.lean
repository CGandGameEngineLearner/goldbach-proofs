import Conjectures.Bsd.ClosureShaAvBgKitsV1.D01

/-!
Analytic definitions, convergence, Cauchy bounds, algebra (part 2/4).
-/
noncomputable section
namespace Conjectures.Bsd.ShaAvDiscV1

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvSmoothV1

private abbrev mHasSum {α β : Type*} [AddCommMonoid β] [TopologicalSpace β] (f : α → β) (a : β) : Prop := HasSum f a

/-! ### OAI.NumberTheory.ShaAV.Analytic.Defs -/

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

namespace AW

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
  ∀ s : ι → ℝ, (∀ i, s i < r i) → AW.PolyApprox w (AW.cdisc w s) f

/-- Analytic locally at a point. -/
def AnalyticAt (f : (ι → ℂ) → ℂ) (x : ι → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ AW.Analytic w (fun _ => r) (fun y => f (x + y))

/-- A sum with respect to this absolute value. -/
def HasSum {α : Type*} (f : α → ℂ) (a : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Finset α, ∀ t : Finset α, s ⊆ t →
    w.v ((∑ i ∈ t, f i) - a) ≤ ε

/-- Evaluation as a convergent series. -/
def Sums (F : MvPowerSeries ι ℂ) (x : ι → ℂ) (y : ℂ) : Prop :=
  AW.HasSum w (fun d => MvPowerSeries.coeff d F * d.prod (fun i n => x i ^ n)) y

/-- Sum of a convergent power series. -/
def sum (F : MvPowerSeries ι ℂ) (x : ι → ℂ) : ℂ :=
  Classical.epsilon (AW.Sums w F x)

/-- Converges on the open polydisc at zero. -/
def Converges (r : ι → ℝ) (F : MvPowerSeries ι ℂ) : Prop :=
  ∀ x ∈ AW.disc w r, ∃ y, AW.Sums w F x y

/-- Convergence and a sup norm bound on the open polydisc at zero. -/
structure Gauss (r : ι → ℝ) (F : MvPowerSeries ι ℂ) (B : ℝ) : Prop where
  converges : AW.Converges w r F
  bound : ∀ x ∈ AW.disc w r, w.v (AW.sum w F x) ≤ B

/-- Represents the function by series summation on the open polydisc
at zero. -/
def HasSeries (r : ι → ℝ) (f : (ι → ℂ) → ℂ) (F : MvPowerSeries ι ℂ) : Prop :=
  ∀ x ∈ AW.disc w r, AW.Sums w F x (f x)

/-- Power series at zero of a function analytic at zero. -/
def series (f : (ι → ℂ) → ℂ) : MvPowerSeries ι ℂ :=
  Classical.epsilon (fun F => ∃ r, (∀ i, 0 < r i) ∧ AW.HasSeries w r f F)

/-- Power series at a point, of a function analytic there. -/
def seriesAt (f : (ι → ℂ) → ℂ) (x : ι → ℂ) : MvPowerSeries ι ℂ :=
  AW.series w (fun y => f (x + y))

end AW
end

/-! ### OAI.NumberTheory.ShaAV.Analytic.Basic -/

/-!
# Elementary properties
-/

section

namespace AW

open MvPowerSeries
variable {ι : Type*} (w : World) {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}

lemma mem_disc : x ∈ AW.disc w r ↔ ∀ i, w.v (x i) < r i := Iff.rfl

lemma mem_cdisc : x ∈ AW.cdisc w r ↔ ∀ i, w.v (x i) ≤ r i := Iff.rfl

lemma zero_mem_disc (hr : ∀ i, 0 < r i) : (0 : ι → ℂ) ∈ AW.disc w r :=
  fun i => by simpa using hr i

lemma zero_mem_cdisc (hr : ∀ i, 0 ≤ r i) : (0 : ι → ℂ) ∈ AW.cdisc w r :=
  fun i => by simpa using hr i

lemma disc_pos (hx : x ∈ AW.disc w r) (i : ι) : 0 < r i :=
  (w.v.nonneg _).trans_lt (hx i)

lemma cdisc_nonneg (hx : x ∈ AW.cdisc w r) (i : ι) : 0 ≤ r i :=
  (w.v.nonneg _).trans (hx i)

lemma disc_mono (h : r ≤ s) : AW.disc w r ⊆ AW.disc w s := fun _ hx i => (hx i).trans_le (h i)

lemma cdisc_mono (h : r ≤ s) : AW.cdisc w r ⊆ AW.cdisc w s := fun _ hx i => (hx i).trans (h i)

lemma disc_subset_cdisc : AW.disc w r ⊆ AW.cdisc w r := fun _ hx i => (hx i).le

lemma cdisc_subset_disc (h : ∀ i, r i < s i) : AW.cdisc w r ⊆ AW.disc w s :=
  fun _ hx i => (hx i).trans_lt (h i)

lemma exists_disc (hx : x ∈ AW.disc w r) :
    ∃ s : ι → ℝ, (∀ i, s i < r i) ∧ x ∈ AW.disc w s := by
  choose s h hs using fun i => exists_between (hx i)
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

lemma exists_disc_mul [Finite ι] (hx : x ∈ AW.disc w r) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ x ∈ AW.disc w (fun i => a * r i) :=
  exists_mul hx

lemma exists_pos_lt [Finite ι] (hr : ∀ i, 0 < r i) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, a < r i := by
  open Filter Topology in
  have : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ ∀ i, a < r i :=
    Eventually.and self_mem_nhdsWithin <|
      eventually_all.2 fun i => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hr i))
  exact this.exists

variable {w}

lemma PolyApprox.restrict {S T : Set (ι → ℂ)} (hf : AW.PolyApprox w S f) (h : T ⊆ S) :
    AW.PolyApprox w T f := by
  intro ε hε
  obtain ⟨p, hp⟩ := hf ε hε
  exact ⟨p, fun _ hx => hp _ (h hx)⟩

lemma PolyApprox.congr {S : Set (ι → ℂ)} (hf : AW.PolyApprox w S f) (h : S.EqOn f g) :
    AW.PolyApprox w S g := by
  intro ε hε
  obtain ⟨p, hp⟩ := hf ε hε
  exact ⟨p, fun _ hx => h hx ▸ hp _ hx⟩

lemma Analytic.restrict (hf : AW.Analytic w r f) (h : s ≤ r) :
    AW.Analytic w s f := fun t ht => hf t fun i => (ht i).trans_le (h i)

lemma Analytic.congr (hf : AW.Analytic w r f) (h : (AW.disc w r).EqOn f g) :
    AW.Analytic w r g := fun _ ht => (hf _ ht).congr (h.mono (AW.cdisc_subset_disc w ht))

lemma Analytic.of_pos (hf : (∀ i, 0 < r i) → AW.Analytic w r f) :
    AW.Analytic w r f := by
  by_cases hr : ∀ i, 0 < r i
  · exact hf hr
  · exact fun _ ht _ _ => ⟨0, fun _ hx =>
      (hr (AW.disc_pos w (AW.cdisc_subset_disc w ht hx))).elim⟩

lemma eq_of_v_eps {a b : ℂ} (h : ∀ ε : ℝ, 0 < ε → w.v (a - b) ≤ ε) : a = b := by
  have : w.v (a - b) ≤ 0 := le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε
  simpa using le_antisymm this (w.v.nonneg _)

lemma HasSum.unique {α : Type*} {u : α → ℂ} {a b : ℂ}
    (ha : AW.HasSum w u a) (hb : AW.HasSum w u b) : a = b := by
  classical
  refine eq_of_v_eps (w := w) fun ε hε => ?_
  obtain ⟨s, hs⟩ := ha _ (half_pos hε)
  obtain ⟨t, ht⟩ := hb _ (half_pos hε)
  apply (w.v.sub_le _ (∑ i ∈ s ∪ t, u i) _).trans
  rw [w.v.map_sub]
  exact (add_le_add (hs _ Finset.subset_union_left)
    (ht _ Finset.subset_union_right)).trans_eq (add_halves ε)

lemma Sums.unique {a b : ℂ} (ha : AW.Sums w F x a) (hb : AW.Sums w F x b) : a = b :=
  HasSum.unique ha hb

lemma Sums.eq {a : ℂ} (ha : AW.Sums w F x a) : AW.sum w F x = a :=
  Sums.unique (Classical.epsilon_spec ⟨_, ha⟩) ha

lemma Converges.restrict (hF : AW.Converges w r F) (h : s ≤ r) :
    AW.Converges w s F := fun _ hx => hF _ (AW.disc_mono w h hx)

lemma Converges.hasSeries (hF : AW.Converges w r F) :
    AW.HasSeries w r (AW.sum w F) F :=
  fun _ hx => Classical.epsilon_spec (hF _ hx)

lemma HasSeries.converges (hf : AW.HasSeries w r f F) : AW.Converges w r F :=
  fun _ hx => ⟨_, hf _ hx⟩

lemma HasSeries.restrict (hf : AW.HasSeries w r f F) (h : s ≤ r) :
    AW.HasSeries w s f F := fun _ hx => hf _ (AW.disc_mono w h hx)

lemma HasSeries.sum_eq (hf : AW.HasSeries w r f F) (hx : x ∈ AW.disc w r) :
    AW.sum w F x = f x := (hf _ hx).eq

lemma HasSeries.congr (hf : AW.HasSeries w r f F) (h : (AW.disc w r).EqOn f g) :
    AW.HasSeries w r g F := fun _ hx => h hx ▸ hf _ hx

lemma HasSeries.of_pos (hf : (∀ i, 0 < r i) → AW.HasSeries w r f F) :
    AW.HasSeries w r f F := fun _ hx => hf (AW.disc_pos w hx) _ hx

lemma Gauss.mono (hF : AW.Gauss w r F B) {B' : ℝ} (h : B ≤ B') :
    AW.Gauss w r F B' := ⟨hF.converges, fun _ hx => (hF.bound _ hx).trans h⟩

lemma Gauss.restrict (hF : AW.Gauss w r F B) (h : s ≤ r) :
    AW.Gauss w s F B :=
  ⟨hF.converges.restrict h, fun _ hx => hF.bound _ (AW.disc_mono w h hx)⟩

lemma Gauss.nonneg (hF : AW.Gauss w r F B) (hr : ∀ i, 0 < r i) : 0 ≤ B :=
  (w.v.nonneg _).trans (hF.bound _ (AW.zero_mem_disc w hr))

lemma HasSeries.gauss (hf : AW.HasSeries w r f F)
    (h : ∀ x ∈ AW.disc w r, w.v (f x) ≤ B) : AW.Gauss w r F B :=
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

lemma v_monomialValue_le (hx : x ∈ AW.cdisc w r) :
    w.v (monomialValue d x) ≤ monomialValue d r := by
  rw [v_monomialValue]
  exact monomialValue_mono d (fun _ => w.v.nonneg _) hx

end

lemma sums_iff {a : ℂ} :
    AW.Sums w F x a ↔ AW.HasSum w (fun d => coeff d F * monomialValue d x) a :=
  Iff.rfl

variable (w)

/-- Finite support sums. -/
lemma hasSum_finite {α : Type*} (u : α → ℂ) (s : Finset α)
    (h : ∀ i ∉ s, u i = 0) : AW.HasSum w u (∑ i ∈ s, u i) := by
  refine fun _ he => ⟨s, fun _ ht => ?_⟩
  rw [← Finset.sum_subset ht (fun i _ => h i)]
  simpa using he.le

lemma sums_zero_arg (F : MvPowerSeries ι ℂ) :
    AW.Sums w F 0 (constantCoeff F) := by
  classical
  rw [sums_iff]
  let u (d : ι →₀ ℕ) := coeff d F * monomialValue d (0 : ι → ℂ)
  have : constantCoeff F = ∑ d ∈ ({0} : Finset _), u d := by simp [u, monomialValue]
  rw [this]
  refine AW.hasSum_finite w u _ fun d hd => ?_
  have hd' : d.degree ≠ 0 := by simpa [Finsupp.degree_eq_zero_iff] using hd
  dsimp only [u]
  rw [show (0 : ι → ℂ) = fun _ => 0 from rfl, monomialValue_const, zero_pow hd', mul_zero]

lemma sum_apply_zero (F : MvPowerSeries ι ℂ) :
    AW.sum w F 0 = constantCoeff F :=
  (AW.sums_zero_arg w F).eq

lemma HasSeries.constantCoeff {w : World} (hf : AW.HasSeries w r f F) (hr : ∀ i, 0 < r i) :
    constantCoeff F = f 0 := by
  exact ((hf 0 (AW.zero_mem_disc w hr)).unique (AW.sums_zero_arg w F)).symm

/-! ### Polynomials -/

lemma sums_poly (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    AW.Sums w p x (p.eval x) := by
  rw [sums_iff, MvPolynomial.eval_eq]
  refine AW.hasSum_finite w _ _ fun d hd => ?_
  have : p.coeff d = 0 := by simpa using hd
  simp [this]

lemma sum_poly (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    AW.sum w p x = p.eval x :=
  (AW.sums_poly w p x).eq

variable (r)

lemma hasSeries_poly (p : MvPolynomial ι ℂ) :
    AW.HasSeries w r (fun x => p.eval x) p :=
  fun _ _ => AW.sums_poly w _ _

lemma converges_poly (p : MvPolynomial ι ℂ) : AW.Converges w r p :=
  (AW.hasSeries_poly w r p).converges

lemma polyApprox_poly (S : Set (ι → ℂ)) (p : MvPolynomial ι ℂ) :
    AW.PolyApprox w S (fun x => p.eval x) :=
  fun _ he => ⟨p, fun _ _ => by simpa using he.le⟩

lemma analytic_poly (p : MvPolynomial ι ℂ) :
    AW.Analytic w r (fun x => p.eval x) :=
  fun _ _ => AW.polyApprox_poly w _ _

lemma sum_zero (x : ι → ℂ) :
    AW.sum w 0 x = 0 := by
  simpa using AW.sum_poly w 0 x

lemma hasSeries_zero : AW.HasSeries w r (fun _ => 0) 0 := by
  simpa using AW.hasSeries_poly w r 0

lemma converges_zero : AW.Converges w r 0 :=
  (AW.hasSeries_zero w r).converges

lemma gauss_zero : AW.Gauss w r 0 0 :=
  (AW.hasSeries_zero w r).gauss fun _ _ => by simp

lemma analytic_zero : AW.Analytic w r (fun _ => 0) := by
  simpa using AW.analytic_poly w r 0

lemma sum_one (x : ι → ℂ) :
    AW.sum w 1 x = 1 := by
  simpa using AW.sum_poly w 1 x

lemma hasSeries_one : AW.HasSeries w r (fun _ => 1) 1 := by
  simpa using AW.hasSeries_poly w r 1

lemma converges_one : AW.Converges w r 1 :=
  (AW.hasSeries_one w r).converges

lemma gauss_one : AW.Gauss w r 1 1 :=
  (AW.hasSeries_one w r).gauss fun _ _ => by simp

lemma analytic_one : AW.Analytic w r (fun _ => 1) := by
  simpa using AW.analytic_poly w r 1

lemma sum_C (c : ℂ) (x : ι → ℂ) :
    AW.sum w (C c) x = c := by
  simpa using AW.sum_poly w (MvPolynomial.C c) x

lemma hasSeries_C (c : ℂ) : AW.HasSeries w r (fun _ => c) (C c) := by
  simpa using AW.hasSeries_poly w r (MvPolynomial.C c)

lemma converges_C (c : ℂ) : AW.Converges w r (C c) :=
  (AW.hasSeries_C w r c).converges

lemma gauss_C (c : ℂ) : AW.Gauss w r (C c) (w.v c) :=
  (AW.hasSeries_C w r c).gauss fun _ _ => le_rfl

lemma analytic_const (c : ℂ) : AW.Analytic w r (fun _ => c) := by
  simpa using AW.analytic_poly w r (MvPolynomial.C c)

lemma sum_X (i : ι) (x : ι → ℂ) :
    AW.sum w (X i) x = x i := by
  simpa using AW.sum_poly w (MvPolynomial.X i) x

lemma hasSeries_X (i : ι) : AW.HasSeries w r (fun x => x i) (X i) := by
  simpa using AW.hasSeries_poly w r (MvPolynomial.X i)

lemma converges_X (i : ι) : AW.Converges w r (X i) :=
  (AW.hasSeries_X w r i).converges

lemma gauss_X (i : ι) : AW.Gauss w r (X i) (r i) :=
  (AW.hasSeries_X w r i).gauss fun _ hx => (hx i).le

lemma analytic_apply (i : ι) : AW.Analytic w r (fun x => x i) := by
  simpa using AW.analytic_poly w r (MvPolynomial.X i)

end AW
end

/-! ### OAI.NumberTheory.ShaAV.Analytic.Limit -/

/-!
# Limits in a fixed absolute value
-/

section

namespace AW

open Filter Topology
variable {α β : Type*} (w : World)

/-- The normed-field model of the world. -/
def NormedModel : World → Type
  | .inf _ => ℂ
  | .fin (p := p) _ => Cp p

instance : NormedField (AW.NormedModel w) := match w with
  | .inf _ => inferInstanceAs (NormedField ℂ)
  | .fin (p := p) _ => inferInstanceAs (NormedField (Cp p))

instance : CompleteSpace (AW.NormedModel w) := match w with
  | .inf _ => inferInstanceAs (CompleteSpace ℂ)
  | .fin (p := p) _ => inferInstanceAs (CompleteSpace (Cp p))

/-- Transfer to the normed-field model. -/
def loc : ℂ ≃+* (AW.NormedModel w) := match w with
  | .inf g => g
  | .fin e => e

lemma norm_loc (a : ℂ) : ‖AW.loc w a‖ = w.v a := by cases w <;> rfl

lemma dist_loc (a b : ℂ) : dist (AW.loc w a) (AW.loc w b) = w.v (a - b) := by
  rw [dist_eq_norm, ← map_sub, AW.norm_loc]

/-- Convergence of a filter of complex numbers in the chosen absolute value. -/
def Limit (l : Filter α) (f : α → ℂ) (a : ℂ) : Prop :=
  Tendsto (fun i => AW.loc w (f i)) l (𝓝 (AW.loc w a))

variable {w} {l : Filter α} {f g : α → ℂ} {a b : ℂ}

lemma limit_iff_lt :
    AW.Limit w l f a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, w.v (f i - a) < ε := by
  simp only [Limit, Metric.tendsto_nhds, dist_loc]

lemma limit_iff :
    AW.Limit w l f a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, w.v (f i - a) ≤ ε := by
  rw [limit_iff_lt]
  constructor
  · exact fun h ε he => (h ε he).mono fun _ hi => hi.le
  · exact fun h _ he => (h _ (half_pos he)).mono fun _ hi => hi.trans_lt (half_lt_self he)

lemma Limit.tendsto (hf : AW.Limit w l f a) :
    Tendsto (fun i => AW.loc w (f i)) l (𝓝 (AW.loc w a)) := hf

lemma Limit.unique [l.NeBot] (ha : AW.Limit w l f a) (hb : AW.Limit w l f b) :
    a = b :=
  (AW.loc w).injective (tendsto_nhds_unique ha hb)

lemma Limit.norm (hf : AW.Limit w l f a) :
    Tendsto (fun i => w.v (f i)) l (𝓝 (w.v a)) := by
  simpa [AW.norm_loc] using hf.tendsto.norm

lemma limit_const : AW.Limit w l (fun _ => a) a :=
  tendsto_const_nhds

lemma Limit.congr (hf : AW.Limit w l f a) (h : f =ᶠ[l] g) : AW.Limit w l g a :=
  hf.tendsto.congr' (h.mono fun _ => congrArg _)

lemma Limit.comp (hf : AW.Limit w l f a) {l' : Filter β} {u : β → α}
    (h : Tendsto u l' l) : AW.Limit w l' (fun i => f (u i)) a :=
  hf.tendsto.comp h

lemma Limit.add (hf : AW.Limit w l f a) (hg : AW.Limit w l g b) :
    AW.Limit w l (fun i => f i + g i) (a + b) := by
  simpa only [Limit, map_add] using hf.tendsto.add hg.tendsto

lemma Limit.sub (hf : AW.Limit w l f a) (hg : AW.Limit w l g b) :
    AW.Limit w l (fun i => f i - g i) (a - b) := by
  simpa only [Limit, map_sub] using hf.tendsto.sub hg.tendsto

lemma Limit.mul (hf : AW.Limit w l f a) (hg : AW.Limit w l g b) :
    AW.Limit w l (fun i => f i * g i) (a * b) := by
  simpa only [Limit, map_mul] using hf.tendsto.mul hg.tendsto

lemma Limit.pow (hf : AW.Limit w l f a) (n : ℕ) :
    AW.Limit w l (fun i => f i ^ n) (a ^ n) := by
  simpa only [Limit, map_pow] using hf.tendsto.pow n

lemma Limit.inv (hf : AW.Limit w l f a) (ha : a ≠ 0) :
    AW.Limit w l (fun i => (f i)⁻¹) a⁻¹ := by
  simpa only [Limit, map_inv₀] using hf.tendsto.inv₀ (by simpa using ha)

lemma limit_sum {u : β → α → ℂ} {v : β → ℂ}
    (s : Finset β) (h : ∀ j ∈ s, AW.Limit w l (u j) (v j)) :
    AW.Limit w l (fun i => ∑ j ∈ s, u j i) (∑ j ∈ s, v j) := by
  simp only [Limit, map_sum]
  exact tendsto_finsetSum s h

lemma limit_prod {u : β → α → ℂ} {v : β → ℂ}
    (s : Finset β) (h : ∀ j ∈ s, AW.Limit w l (u j) (v j)) :
    AW.Limit w l (fun i => ∏ j ∈ s, u j i) (∏ j ∈ s, v j) := by
  simp only [Limit, map_prod]
  exact tendsto_finsetProd s h

lemma exists_limit [l.NeBot]
    (h : ∀ ε : ℝ, 0 < ε → ∃ s ∈ l, ∀ i ∈ s, ∀ j ∈ s, w.v (f i - f j) ≤ ε) :
    ∃ a, AW.Limit w l f a := by
  have : Cauchy (l.map fun i => AW.loc w (f i)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε he => ?_⟩
    obtain ⟨s, hs, h⟩ := h _ (half_pos he)
    refine ⟨_, image_mem_map hs, ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    rw [dist_loc]
    exact (h i hi j hj).trans_lt (half_lt_self he)
  obtain ⟨b, hb⟩ := CompleteSpace.complete this
  obtain ⟨a, rfl⟩ := (AW.loc w).surjective b
  exact ⟨a, hb⟩

lemma hasSum_iff :
    AW.HasSum w f a ↔ AW.Limit w atTop (fun s : Finset α => ∑ i ∈ s, f i) a := by
  simp only [HasSum, limit_iff, eventually_atTop]

lemma hasSum_iff_loc :
    AW.HasSum w f a ↔ mHasSum (fun i => AW.loc w (f i)) (AW.loc w a) := by
  simp only [AW.hasSum_iff, Limit, map_sum]
  rfl

lemma HasSum.limit (h : AW.HasSum w f a) :
    AW.Limit w atTop (fun s : Finset α => ∑ i ∈ s, f i) a :=
  AW.hasSum_iff.mp h

lemma HasSum.term_bound (h : AW.HasSum w f a) : ∃ B, ∀ i, w.v (f i) ≤ B := by
  obtain ⟨B, hB⟩ :=
    (hasSum_iff_loc.mp h).summable.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
  exact ⟨B, fun i => by simpa [AW.norm_loc] using hB (Set.mem_range_self i)⟩

lemma exists_hasSum {M : α → ℝ} (hM : Summable M) (h : ∀ i, w.v (f i) ≤ M i) :
    ∃ a, AW.HasSum w f a := by
  obtain ⟨b, hb⟩ : Summable (fun i => AW.loc w (f i)) :=
    hM.of_norm_bounded fun i => by simpa [AW.norm_loc] using h i
  obtain ⟨a, rfl⟩ := (AW.loc w).surjective b
  exact ⟨a, hasSum_iff_loc.mpr hb⟩

lemma triangle_sum (w : World) (s : Finset α) (u : α → ℂ) :
    w.v (∑ i ∈ s, u i) ≤ ∑ i ∈ s, w.v (u i) := by
  simpa only [← map_sum, AW.norm_loc] using norm_sum_le s (fun i => AW.loc w (u i))

end AW
end

/-! ### OAI.NumberTheory.ShaAV.Analytic.Convergence -/

/-!
# Convergence from coefficient bounds
-/

section

namespace AW

open MvPowerSeries
variable {ι : Type*} (w : World) {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}

open Filter Topology

lemma dense_values {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ z, a < w.v z ∧ w.v z < b := by
  obtain ⟨c, hc, hcb⟩ := exists_between hab
  obtain ⟨z, h, h'⟩ := WExt.world_exists_between w (ha.trans_lt hc) hcb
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

lemma Sums.limit {a : ℂ} (ha : AW.Sums w F x a) :
    AW.Limit w atTop (fun t => (truncPoly t F).eval x) a := by
  simpa only [eval_truncPoly] using (sums_iff.mp ha).limit

lemma CoeffBound.mono (h : AW.CoeffBound w r F B) {B' : ℝ} (h' : B ≤ B') :
    AW.CoeffBound w r F B' := fun d => (h d).trans h'

lemma CoeffBound.restrict (h : AW.CoeffBound w r F B) (hs : ∀ i, 0 ≤ s i) (hsr : s ≤ r) :
    AW.CoeffBound w s F B :=
  fun d => (mul_le_mul_of_nonneg_left (monomialValue_mono d hs hsr) (w.v.nonneg _)).trans (h d)

lemma CoeffBound.nonneg (h : AW.CoeffBound w r F B) : 0 ≤ B := by
  exact (w.v.nonneg (constantCoeff F)).trans (by simpa [monomialValue] using h 0)

lemma Sums.coeffBound {a : ℂ} (ha : AW.Sums w F x a) :
    ∃ B, AW.CoeffBound w (fun i => w.v (x i)) F B := by
  simpa only [CoeffBound, map_mul, v_monomialValue] using (sums_iff.mp ha).term_bound

lemma Converges.coeffBound (h : AW.Converges w r F) (hs : ∀ i, 0 ≤ s i)
    (hsr : ∀ i, s i < r i) : ∃ B, AW.CoeffBound w s F B := by
  choose x hx hx' using fun i => AW.dense_values w (hs i) (hsr i)
  obtain ⟨B, hB⟩ := (h.hasSeries x hx').coeffBound
  exact ⟨B, hB.restrict hs fun i => (hx i).le⟩

/-! ### Geometric decay -/

lemma CoeffBound.term_le (h : AW.CoeffBound w r F B) (hx : x ∈ AW.cdisc w r) (d : ι →₀ ℕ) :
    w.v (coeff d F * monomialValue d x) ≤ B := by
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left (v_monomialValue_le d hx) (w.v.nonneg _)).trans (h d)

lemma CoeffBound.term_le_mul (h : AW.CoeffBound w r F B)
    {a : ℝ} (ha : 0 ≤ a) (hx : x ∈ AW.cdisc w (fun i => a * r i)) (d : ι →₀ ℕ) :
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

lemma CoeffBound.converges (h : AW.CoeffBound w r F B) : AW.Converges w r F := by
  intro x hx
  obtain ⟨a, ha, ha', hx⟩ := AW.exists_disc_mul w hx
  exact exists_hasSum ((summable_pow_degree ha.le ha').mul_left B)
    (h.term_le_mul ha.le (AW.disc_subset_cdisc w hx))

lemma converges_iff_coeffBound :
    AW.Converges w r F ↔
      ∀ s : ι → ℝ, (∀ i, 0 < s i) → (∀ i, s i < r i) → ∃ B, AW.CoeffBound w s F B := by
  constructor
  · exact fun h _ hs => h.coeffBound fun i => (hs i).le
  · intro h x hx
    obtain ⟨s, hs, hx'⟩ := AW.exists_disc w hx
    obtain ⟨_, hB⟩ := h s (AW.disc_pos w hx') hs
    exact hB.converges x hx'

/-- Uniform approximation by finite sums, uniformly in the series
subject only to a coefficient bound on a larger disc. -/
lemma eventually_trunc (w : World) (hsr : ∀ i, s i < r i) (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ F : MvPowerSeries ι ℂ, AW.CoeffBound w r F B →
      ∀ x ∈ AW.cdisc w s, w.v ((truncPoly t F).eval x - AW.sum w F x) ≤ ε := by
  classical
  obtain ⟨a, ha, ha', has⟩ := exists_mul hsr
  obtain ⟨t₀, ht₀⟩ := summable_iff_vanishing.mp
    ((summable_pow_degree (ι := ι) ha.le ha').mul_left B) _ (gt_mem_nhds he)
  filter_upwards [eventually_ge_atTop t₀] with t ht F hF x hx
  have hl := (hF.converges.hasSeries x (AW.cdisc_subset_disc w hsr hx)).limit
  rw [w.v.map_sub]
  apply le_of_tendsto (hl.sub (limit_const (a := (truncPoly t F).eval x))).norm
  filter_upwards [eventually_ge_atTop t] with u hu
  rw [eval_truncPoly, eval_truncPoly, ← Finset.sum_sdiff_eq_sub hu]
  apply (AW.triangle_sum w _ _).trans
  have hx' := AW.disc_subset_cdisc w (AW.cdisc_subset_disc w has hx)
  apply (Finset.sum_le_sum (fun d _ => hF.term_le_mul ha.le hx' d)).trans
  exact le_of_lt (ht₀ _ (Finset.disjoint_left.mpr fun _ hd hd' =>
    (Finset.mem_sdiff.mp hd).2 (ht hd')))

lemma HasSeries.eventually_trunc (hf : AW.HasSeries w r f F) (hs : ∀ i, s i < r i)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x ∈ AW.cdisc w s, w.v ((truncPoly t F).eval x - f x) ≤ ε := by
  by_cases h : ∀ i, 0 ≤ s i
  · choose r' h₁ h₂ using fun i => exists_between (hs i)
    obtain ⟨B, hB⟩ := hf.converges.coeffBound (fun i => (h i).trans (h₁ i).le) h₂
    filter_upwards [AW.eventually_trunc w h₁ B he] with t ht x hx
    rw [← hf.sum_eq (AW.cdisc_subset_disc w hs hx)]
    exact ht F hB x hx
  · exact Eventually.of_forall fun _ _ hx => (h (AW.cdisc_nonneg w hx)).elim

lemma HasSeries.analytic (hf : AW.HasSeries w r f F) : AW.Analytic w r f := by
  intro s hs ε he
  obtain ⟨_, ht⟩ := (hf.eventually_trunc hs he).exists
  exact ⟨_, ht⟩

lemma Converges.analytic (h : AW.Converges w r F) : AW.Analytic w r (AW.sum w F) :=
  h.hasSeries.analytic

/-! ### Coefficientwise limits -/

variable {α : Type*} {l : Filter α} [l.NeBot] {P : α → MvPowerSeries ι ℂ}

omit [Finite ι] in
lemma coeffBound_of_limit (h : ∀ᶠ a in l, AW.CoeffBound w r (P a) B)
    (hc : ∀ d, AW.Limit w l (fun a => coeff d (P a)) (coeff d F)) : AW.CoeffBound w r F B := by
  intro d
  exact le_of_tendsto ((hc d).norm.mul_const _) (h.mono fun _ ha => ha d)

lemma limit_sum_of_coeffBound (h : ∀ᶠ a in l, AW.CoeffBound w r (P a) B)
    (hc : ∀ d, AW.Limit w l (fun a => coeff d (P a)) (coeff d F)) (hx : x ∈ AW.disc w r) :
    AW.Limit w l (fun a => AW.sum w (P a) x) (AW.sum w F x) := by
  have hF := coeffBound_of_limit h hc
  refine limit_iff.mpr fun ε he => ?_
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨t, ht⟩ := (AW.eventually_trunc w hx B he').exists
  let y (A : MvPowerSeries ι ℂ) := (truncPoly t A).eval x
  have hl : AW.Limit w l (fun a => y (P a)) (y F) := by
    simp only [y, eval_truncPoly]
    exact limit_sum t fun d _ => (hc d).mul limit_const
  filter_upwards [h, limit_iff.mp hl _ he'] with a ha hy
  apply (w.v.sub_le _ (y (P a)) _).trans
  rw [w.v.map_sub]
  have hx' : x ∈ AW.cdisc w (fun i => w.v (x i)) := fun _ => le_rfl
  calc
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := add_le_add (ht _ ha _ hx')
      ((w.v.sub_le _ (y F) _).trans (add_le_add hy (ht _ hF _ hx')))
    _ = ε := by ring

end AW
end

/-! ### OAI.NumberTheory.ShaAV.Analytic.Cauchy -/

/-!
# Cauchy coefficient estimates and uniqueness
-/

section

namespace AW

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
    simpa only [one_pow, mul_one] using WExt.cauchy w p.support m c hk 1 bound hd
  · have hz : p.coeff d = 0 := by simpa using hd
    rw [hz, zero_mul, map_zero]
    exact (w.v.nonneg _).trans (h x fun _ => rfl)

/-- Cauchy's estimate, assuming a bound on just a single polytorus. -/
lemma HasSeries.cauchy_torus (hf : AW.HasSeries w r f F) (hx : x ∈ AW.disc w r)
    (h : ∀ y, (∀ i, w.v (y i) = w.v (x i)) → w.v (f y) ≤ B) (d : ι →₀ ℕ) :
    w.v (coeff d F * monomialValue d x) ≤ B := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨t, hd, ht⟩ := ((eventually_finset_mem_atTop d).and
    (hf.eventually_trunc hx he)).exists
  rw [← coeff_truncPoly_of_mem F hd]
  refine AW.cauchy_poly_torus w _ _ (fun y hy => ?_) d
  rw [add_comm]
  exact (show w.v _ ≤ _ by simpa using w.v.sub_le ((truncPoly t F).eval y) (f y) 0).trans
    (add_le_add (ht y fun i => (hy i).le) (h y hy))

lemma Gauss.coeffBound (hF : AW.Gauss w r F B) (hr : ∀ i, 0 < r i) :
    AW.CoeffBound w r F B := by
  intro d
  let φ (a : ℝ) := w.v (coeff d F) * (a ^ d.degree * monomialValue d r)
  have hφ : Continuous φ := by unfold φ; fun_prop
  suffices φ 1 ≤ B from by simpa [φ] using this
  apply le_of_tendsto (hφ.continuousWithinAt (s := Set.Iio 1))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with a ha ha'
  change 0 < a at ha
  change a < 1 at ha'
  choose x hx hx' using fun i => AW.dense_values w (mul_pos ha (hr i)).le
    (show a * r i < r i from mul_lt_of_lt_one_left (hr i) ha')
  have h := hF.converges.hasSeries.cauchy_torus hx'
    (fun y hy => hF.bound y fun i => (hy i).trans_lt (hx' i)) d
  rw [map_mul, v_monomialValue] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (w.v.nonneg _)) h
  rw [← monomialValue_const, ← monomialValue_mul]
  exact monomialValue_mono d (fun i => (mul_pos ha (hr i)).le) fun i => (hx i).le

lemma Gauss.coeff (hF : AW.Gauss w r F B) (hr : ∀ i, 0 < r i) (d : ι →₀ ℕ) :
    w.v (coeff d F) * d.prod (fun i n => r i ^ n) ≤ B :=
  hF.coeffBound hr d

lemma Gauss.coeff_uniform {r : ℝ} (hF : AW.Gauss w (fun _ => r) F B) (hr : 0 < r)
    (d : ι →₀ ℕ) : w.v (MvPowerSeries.coeff d F) * r ^ d.degree ≤ B := by
  rw [← monomialValue_const]
  exact hF.coeffBound (fun _ => hr) d

lemma Gauss.eq_zero {F : MvPowerSeries ι ℂ} (hF : AW.Gauss w r F 0)
    (hr : ∀ i, 0 < r i) : F = 0 := by
  ext d
  have hv : w.v (MvPowerSeries.coeff d F) ≤ 0 := le_of_mul_le_mul_right
    (by rw [zero_mul]; exact hF.coeffBound hr d) (monomialValue_pos d hr)
  simpa using le_antisymm hv (w.v.nonneg _)

omit [Finite ι] in
lemma HasSeries.sub (hf : AW.HasSeries w r f F) (hg : AW.HasSeries w r g G) :
    AW.HasSeries w r (fun x => f x - g x) (F - G) := by
  intro x hx
  rw [sums_iff, hasSum_iff]
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
  exact (sums_iff.mp (hf x hx)).limit.sub (sums_iff.mp (hg x hx)).limit

lemma HasSeries.unique (hf : AW.HasSeries w r f F) (hg : AW.HasSeries w r f G)
    (hr : ∀ i, 0 < r i) : F = G :=
  sub_eq_zero.mp (((hf.sub hg).gauss (B := 0) (fun _ _ => by simp)).eq_zero hr)

lemma HasSeries.unique_of_disc (hf : AW.HasSeries w r f F) (hg : AW.HasSeries w s f G)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) : F = G :=
  (hf.restrict (s := r ⊓ s) inf_le_left).unique (hg.restrict inf_le_right)
    fun i => lt_min (hr i) (hs i)

lemma HasSeries.series_eq (hf : AW.HasSeries w r f F) (hr : ∀ i, 0 < r i) :
    AW.series w f = F := by
  have : ∃ s, (∀ i, 0 < s i) ∧ AW.HasSeries w s f (AW.series w f) :=
    Classical.epsilon_spec (show ∃ G s, (∀ i, 0 < s i) ∧ AW.HasSeries w s f G from ⟨F, r, hr, hf⟩)
  obtain ⟨_, hs, hg⟩ := this
  exact hg.unique_of_disc hf hs hr

lemma Converges.ext (hF : AW.Converges w r F) (hG : AW.Converges w r G)
    (hr : ∀ i, 0 < r i) (h : ∀ x ∈ AW.disc w r, AW.sum w F x = AW.sum w G x) : F = G :=
  (hF.hasSeries.congr (fun x => h x)).unique hG.hasSeries hr

lemma Converges.series_sum (hF : AW.Converges w r F) (hr : ∀ i, 0 < r i) :
    AW.series w (AW.sum w F) = F :=
  hF.hasSeries.series_eq hr

/-! ### Stability of Gauss bounds under limits -/

omit [Finite ι] in
lemma Gauss.of_pos (h : (∀ i, 0 < r i) → AW.Gauss w r F B) : AW.Gauss w r F B :=
  ⟨fun _ hx => (h (AW.disc_pos w hx)).converges _ hx,
    fun _ hx => (h (AW.disc_pos w hx)).bound _ hx⟩

variable {α : Type*} {l : Filter α} [l.NeBot] {P : α → MvPowerSeries ι ℂ}

lemma limit_sum_of_gauss (h : ∀ᶠ a in l, AW.Gauss w r (P a) B)
    (hc : ∀ d, AW.Limit w l (fun a => coeff d (P a)) (coeff d F)) (hx : x ∈ AW.disc w r) :
    AW.Limit w l (fun a => AW.sum w (P a) x) (AW.sum w F x) :=
  limit_sum_of_coeffBound (h.mono fun _ ha => ha.coeffBound (AW.disc_pos w hx)) hc hx

lemma gauss_of_limit (h : ∀ᶠ a in l, AW.Gauss w r (P a) B)
    (hc : ∀ d, AW.Limit w l (fun a => coeff d (P a)) (coeff d F)) : AW.Gauss w r F B := by
  refine Gauss.of_pos fun hr => ⟨?_, fun x hx => ?_⟩
  · exact (coeffBound_of_limit (h.mono fun _ ha => ha.coeffBound hr) hc).converges
  · exact le_of_tendsto (limit_sum_of_gauss h hc hx).norm
      (h.mono fun _ ha => ha.bound x hx)

lemma gauss_limit (w : World) (h : ∀ᶠ a in l, AW.Gauss w r (P a) B)
    (hc : ∀ d, ∀ᶠ a in l, coeff d (P a) = coeff d F) : AW.Gauss w r F B :=
  AW.gauss_of_limit h (fun d => limit_const.congr (EventuallyEq.symm (hc d)))

lemma hasSeries_of_limit (h : ∀ᶠ a in l, AW.Gauss w r (P a) B)
    (hc : ∀ d, AW.Limit w l (fun a => coeff d (P a)) (coeff d F))
    (hv : ∀ x ∈ AW.disc w r, AW.Limit w l (fun a => AW.sum w (P a) x) (f x)) :
    AW.HasSeries w r f F :=
  (AW.gauss_of_limit h hc).converges.hasSeries.congr fun _ hx =>
    (limit_sum_of_gauss h hc hx).unique (hv _ hx)

omit [Finite ι] in
lemma hasSeries_of_smaller
    (h : ∀ s : ι → ℝ, (∀ i, 0 < s i) → (∀ i, s i < r i) → AW.HasSeries w s f F) :
    AW.HasSeries w r f F := by
  intro x hx
  obtain ⟨s, hs, hx⟩ := AW.exists_disc w hx
  exact h s (AW.disc_pos w hx) hs x hx

end AW
end

/-! ### OAI.NumberTheory.ShaAV.Analytic.Representation -/

/-!
# Analytic functions and power series
-/

section

namespace AW

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

lemma v_le_of_approx {x y : ℂ} {ε : ℝ} (h : w.v (x - y) ≤ ε) (hy : w.v y ≤ B) :
    w.v x ≤ B + ε := by
  simpa [add_comm] using (w.v.add_le (x - y) y).trans (add_le_add h hy)

lemma PolyApprox.bounded_on {S : Set (ι → ℂ)} (hf : AW.PolyApprox w S f)
    (hS : S ⊆ AW.cdisc w r) :
    ∃ B, ∀ x ∈ S, w.v (f x) ≤ B := by
  obtain ⟨p, hp⟩ := hf 1 zero_lt_one
  refine ⟨(∑ d ∈ p.support, w.v (p.coeff d) * monomialValue d r) + 1, fun x hx => ?_⟩
  apply v_le_of_approx (y := p.eval x) (by rw [w.v.map_sub]; exact hp x hx)
  rw [MvPolynomial.eval_eq]
  refine (AW.triangle_sum w _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left (v_monomialValue_le d (hS hx)) (w.v.nonneg _)

lemma PolyApprox.bounded (hf : AW.PolyApprox w (AW.cdisc w r) f) :
    ∃ B, ∀ x ∈ AW.cdisc w r, w.v (f x) ≤ B :=
  hf.bounded_on Set.Subset.rfl

lemma Analytic.bounded (hf : AW.Analytic w r f) (hs : ∀ i, s i < r i) :
    ∃ B, ∀ x ∈ AW.cdisc w s, w.v (f x) ≤ B :=
  (hf s hs).bounded

variable [Finite ι]

lemma Converges.exists_gauss (hF : AW.Converges w r F) (hs : ∀ i, s i < r i) :
    ∃ B, AW.Gauss w s F B := by
  obtain ⟨B, h⟩ := hF.analytic.bounded hs
  exact ⟨B, hF.restrict (fun i => (hs i).le), fun _ hx => h _ (AW.disc_subset_cdisc w hx)⟩

private lemma hasSeries_of_uniform_approx {α : Type*} {l : Filter α} [l.NeBot]
    {P : α → MvPowerSeries ι ℂ} (hr : ∀ i, 0 < r i)
    (h : ∀ a, AW.Converges w r (P a)) (hb : ∀ x ∈ AW.disc w r, w.v (f x) ≤ B)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ x ∈ AW.disc w r, w.v (AW.sum w (P a) x - f x) ≤ ε) :
    ∃ F, AW.HasSeries w r f F := by
  have hlim (d : ι →₀ ℕ) : ∃ c, AW.Limit w l (fun a => coeff d (P a)) c := by
    refine exists_limit fun ε he => ?_
    have he' := half_pos (mul_pos he (monomialValue_pos d hr))
    refine ⟨_, hu _ he', fun a ha b hb' => ?_⟩
    have hg : AW.Gauss w r (P a - P b) (ε * monomialValue d r) := by
      refine ((h a).hasSeries.sub (h b).hasSeries).gauss fun x hx => ?_
      apply (w.v.sub_le _ (f x) _).trans
      rw [w.v.map_sub (f x)]
      exact (add_le_add (ha x hx) (hb' x hx)).trans_eq (add_halves _)
    apply le_of_mul_le_mul_right _ (monomialValue_pos d hr)
    rw [← map_sub]
    exact hg.coeffBound hr d
  choose c hc using hlim
  have hg : ∀ᶠ a in l, AW.Gauss w r (P a) (B + 1) :=
    (hu 1 zero_lt_one).mono fun a ha =>
      ⟨h a, fun _ hx => v_le_of_approx (ha _ hx) (hb _ hx)⟩
  exact ⟨c, AW.hasSeries_of_limit hg hc fun _ hx =>
    limit_iff.mpr fun ε he => (hu ε he).mono fun _ ha => ha _ hx⟩

lemma PolyApprox.hasSeries_disc (hf : AW.PolyApprox w (AW.disc w r) f) :
    AW.HasSeries w r f (AW.series w f) := by
  refine HasSeries.of_pos fun hr => ?_
  obtain ⟨u, _, hu, hu'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose p hp using fun n => hf _ (hu n)
  obtain ⟨B, hb⟩ := hf.bounded_on (AW.disc_subset_cdisc w)
  obtain ⟨F, hF⟩ := hasSeries_of_uniform_approx (l := atTop)
    hr (fun n => AW.converges_poly w r (p n)) hb (by
      intro ε he
      filter_upwards [hu'.eventually (gt_mem_nhds he)] with n hn x hx
      rw [sum_poly]
      exact (hp n x hx).trans (le_of_lt hn))
  rwa [hF.series_eq hr]

lemma PolyApprox.hasSeries (hf : AW.PolyApprox w (AW.cdisc w r) f) :
    AW.HasSeries w r f (AW.series w f) :=
  (hf.restrict (AW.disc_subset_cdisc w)).hasSeries_disc

/-- Each analytic function is given by a single power series on the
whole polydisc. -/
lemma Analytic.hasSeries (hf : AW.Analytic w r f) : AW.HasSeries w r f (AW.series w f) :=
  hasSeries_of_smaller fun _ _ hs => (hf _ hs).hasSeries

lemma analytic_iff_hasSeries : AW.Analytic w r f ↔ AW.HasSeries w r f (AW.series w f) :=
  ⟨Analytic.hasSeries, HasSeries.analytic⟩

lemma analytic_iff_exists : AW.Analytic w r f ↔ ∃ F, AW.HasSeries w r f F :=
  ⟨fun hf => ⟨_, hf.hasSeries⟩, fun ⟨_, h⟩ => h.analytic⟩

lemma Analytic.converges (hf : AW.Analytic w r f) : AW.Converges w r (AW.series w f) :=
  hf.hasSeries.converges

lemma Analytic.sum_series (hf : AW.Analytic w r f) (hx : x ∈ AW.disc w r) :
    AW.sum w (AW.series w f) x = f x :=
  hf.hasSeries.sum_eq hx

lemma Analytic.constantCoeff_series (hf : AW.Analytic w r f) (hr : ∀ i, 0 < r i) :
    constantCoeff (AW.series w f) = f 0 :=
  hf.hasSeries.constantCoeff hr

lemma Analytic.gauss (hf : AW.Analytic w r f) (hb : ∀ x ∈ AW.disc w r, w.v (f x) ≤ B) :
    AW.Gauss w r (AW.series w f) B :=
  hf.hasSeries.gauss hb

omit [Finite ι] in
lemma polyApprox_of_approx {S : Set (ι → ℂ)}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, AW.PolyApprox w S g ∧ ∀ x ∈ S, w.v (g x - f x) ≤ ε) :
    AW.PolyApprox w S f := by
  intro ε he
  obtain ⟨g, hg, hg'⟩ := h _ (half_pos he)
  obtain ⟨p, hp⟩ := hg _ (half_pos he)
  exact ⟨p, fun x hx => (w.v.sub_le _ (g x) _).trans <|
    (add_le_add (hp x hx) (hg' x hx)).trans_eq (add_halves ε)⟩

omit [Finite ι] in
lemma analytic_of_approx
    (h : ∀ s : ι → ℝ, (∀ i, 0 < s i) → (∀ i, s i < r i) → ∀ ε : ℝ, 0 < ε →
      ∃ g, AW.Analytic w s g ∧ ∀ x ∈ AW.disc w s, w.v (g x - f x) ≤ ε) :
    AW.Analytic w r f := by
  refine Analytic.of_pos fun hr t ht => ?_
  choose s hs hs' using fun i => exists_between (max_lt (hr i) (ht i))
  have hts i := (max_lt_iff.mp (hs i)).2
  refine polyApprox_of_approx fun ε he => ?_
  obtain ⟨g, hg, hg'⟩ := h s (fun i => (max_lt_iff.mp (hs i)).1) hs' ε he
  exact ⟨g, hg t hts, fun _ hx => hg' _ (AW.cdisc_subset_disc w hts hx)⟩

end AW
end

/-! ### OAI.NumberTheory.ShaAV.Analytic.Algebra -/

/-!
# Ring operations on analytic functions and series
-/

section

namespace AW

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

lemma HasSeries.neg (hf : AW.HasSeries w r f F) :
    AW.HasSeries w r (fun x => -f x) (-F) := by
  simpa using (AW.hasSeries_zero w r).sub hf

lemma HasSeries.add (hf : AW.HasSeries w r f F) (hg : AW.HasSeries w r g G) :
    AW.HasSeries w r (fun x => f x + g x) (F + G) := by
  simpa using hf.sub hg.neg

lemma limit_coeff_truncPoly (w : World) (F : MvPowerSeries ι ℂ) (d : ι →₀ ℕ) :
    AW.Limit w atTop (fun t => coeff d (truncPoly t F : MvPowerSeries ι ℂ)) (coeff d F) :=
  limit_const.congr ((eventually_finset_mem_atTop d).mono fun _ hd =>
    (coeff_truncPoly_of_mem F hd).symm)

lemma Converges.bound_trunc [Finite ι] (hF : AW.Converges w r F) (hs : ∀ i, s i < r i) :
    ∃ B, ∀ᶠ t in atTop, ∀ x ∈ AW.cdisc w s, w.v ((truncPoly t F).eval x) ≤ B := by
  obtain ⟨B, hB⟩ := hF.analytic.bounded hs
  exact ⟨B + 1, (hF.hasSeries.eventually_trunc hs zero_lt_one).mono fun _ ht x hx =>
    v_le_of_approx (ht x hx) (hB x hx)⟩

/-- Multiplicativity of series expansions. -/
lemma HasSeries.mul [Finite ι] (hf : AW.HasSeries w r f F) (hg : AW.HasSeries w r g G) :
    AW.HasSeries w r (fun x => f x * g x) (F * G) := by
  classical
  refine hasSeries_of_smaller fun s _ hs => ?_
  obtain ⟨A, hA⟩ := hf.converges.bound_trunc hs
  obtain ⟨B, hB⟩ := hg.converges.bound_trunc hs
  refine AW.hasSeries_of_limit (l := atTop) (B := A * B)
    (P := fun t => ↑(truncPoly t F * truncPoly t G)) ?_ ?_ ?_
  · filter_upwards [hA, hB] with t ha hb
    refine (AW.hasSeries_poly w s _).gauss fun x hx => ?_
    rw [map_mul, map_mul]
    have hx' := AW.disc_subset_cdisc w hx
    exact mul_le_mul (ha x hx') (hb x hx') (w.v.nonneg _)
      ((w.v.nonneg _).trans (ha x hx'))
  · intro d
    simp only [MvPolynomial.coe_mul, coeff_mul]
    exact limit_sum _ fun _ _ =>
      (AW.limit_coeff_truncPoly w F _).mul (AW.limit_coeff_truncPoly w G _)
  · intro x hx
    simp only [sum_poly, map_mul]
    have hx' := AW.disc_mono w (fun i => (hs i).le) hx
    exact (hf _ hx').limit.mul (hg _ hx').limit

lemma HasSeries.pow [Finite ι] (hf : AW.HasSeries w r f F) (n : ℕ) :
    AW.HasSeries w r (fun x => f x ^ n) (F ^ n) := by
  induction n with
  | zero => simpa using AW.hasSeries_one w r
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma Converges.neg (hf : AW.Converges w r F) :
    AW.Converges w r (-F) :=
  (hf.hasSeries.neg).converges

lemma Converges.sum_neg (hf : AW.Converges w r F)
    (hx : x ∈ AW.disc w r) :
    AW.sum w (-F) x = -AW.sum w F x :=
  (hf.hasSeries.neg).sum_eq hx

lemma Analytic.neg [Finite ι] (hf : AW.Analytic w r f) :
    AW.Analytic w r (fun x => -f x) :=
  (hf.hasSeries.neg).analytic

lemma Converges.add (hf : AW.Converges w r F) (hg : AW.Converges w r G) :
    AW.Converges w r (F + G) :=
  (hf.hasSeries.add hg.hasSeries).converges

lemma Converges.sum_add (hf : AW.Converges w r F) (hg : AW.Converges w r G)
    (hx : x ∈ AW.disc w r) :
    AW.sum w (F + G) x = AW.sum w F x + AW.sum w G x :=
  (hf.hasSeries.add hg.hasSeries).sum_eq hx

lemma Analytic.add [Finite ι] (hf : AW.Analytic w r f) (hg : AW.Analytic w r g) :
    AW.Analytic w r (fun x => f x + g x) :=
  (hf.hasSeries.add hg.hasSeries).analytic

lemma Converges.sub (hf : AW.Converges w r F) (hg : AW.Converges w r G) :
    AW.Converges w r (F - G) :=
  (hf.hasSeries.sub hg.hasSeries).converges

lemma Converges.sum_sub (hf : AW.Converges w r F) (hg : AW.Converges w r G)
    (hx : x ∈ AW.disc w r) :
    AW.sum w (F - G) x = AW.sum w F x - AW.sum w G x :=
  (hf.hasSeries.sub hg.hasSeries).sum_eq hx

lemma Analytic.sub [Finite ι] (hf : AW.Analytic w r f) (hg : AW.Analytic w r g) :
    AW.Analytic w r (fun x => f x - g x) :=
  (hf.hasSeries.sub hg.hasSeries).analytic

lemma Converges.mul [Finite ι] (hf : AW.Converges w r F) (hg : AW.Converges w r G) :
    AW.Converges w r (F * G) :=
  (hf.hasSeries.mul hg.hasSeries).converges

lemma Converges.sum_mul [Finite ι] (hf : AW.Converges w r F) (hg : AW.Converges w r G)
    (hx : x ∈ AW.disc w r) :
    AW.sum w (F * G) x = AW.sum w F x * AW.sum w G x :=
  (hf.hasSeries.mul hg.hasSeries).sum_eq hx

lemma Analytic.mul [Finite ι] (hf : AW.Analytic w r f) (hg : AW.Analytic w r g) :
    AW.Analytic w r (fun x => f x * g x) :=
  (hf.hasSeries.mul hg.hasSeries).analytic

lemma Converges.pow [Finite ι] (hf : AW.Converges w r F) (n : ℕ) :
    AW.Converges w r (F ^ n) :=
  (hf.hasSeries.pow n).converges

lemma Converges.sum_pow [Finite ι] (hf : AW.Converges w r F) (n : ℕ)
    (hx : x ∈ AW.disc w r) :
    AW.sum w (F ^ n) x = AW.sum w F x ^ n :=
  (hf.hasSeries.pow n).sum_eq hx

lemma Analytic.pow [Finite ι] (hf : AW.Analytic w r f) (n : ℕ) :
    AW.Analytic w r (fun x => f x ^ n) :=
  (hf.hasSeries.pow n).analytic

section
variable {A : ℝ}

lemma Gauss.neg (hf : AW.Gauss w r F A) : AW.Gauss w r (-F) A :=
  hf.converges.hasSeries.neg.gauss fun x hx => by rw [w.v.map_neg]; exact hf.bound x hx

lemma Gauss.add (hf : AW.Gauss w r F A) (hg : AW.Gauss w r G B) :
    AW.Gauss w r (F + G) (w.loss 2 * max A B) :=
  (hf.converges.hasSeries.add hg.converges.hasSeries).gauss fun x hx =>
    (W.v_add w _ _).trans (mul_le_mul_of_nonneg_left
      (max_le_max (hf.bound x hx) (hg.bound x hx)) (W.loss_pos w (by norm_num)).le)

lemma Gauss.add' (hf : AW.Gauss w r F A) (hg : AW.Gauss w r G B) :
    AW.Gauss w r (F + G) (A + B) :=
  (hf.converges.hasSeries.add hg.converges.hasSeries).gauss fun x hx =>
    (w.v.add_le _ _).trans (add_le_add (hf.bound x hx) (hg.bound x hx))

lemma Gauss.sub (hf : AW.Gauss w r F A) (hg : AW.Gauss w r G B) :
    AW.Gauss w r (F - G) (w.loss 2 * max A B) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Gauss.sub' (hf : AW.Gauss w r F A) (hg : AW.Gauss w r G B) :
    AW.Gauss w r (F - G) (A + B) := by
  rw [sub_eq_add_neg]
  exact hf.add' hg.neg

lemma Gauss.mul [Finite ι] (hf : AW.Gauss w r F A) (hg : AW.Gauss w r G B) :
    AW.Gauss w r (F * G) (A * B) :=
  (hf.converges.hasSeries.mul hg.converges.hasSeries).gauss fun x hx => by
    rw [map_mul]
    exact mul_le_mul (hf.bound x hx) (hg.bound x hx) (w.v.nonneg _)
      (hf.nonneg (AW.disc_pos w hx))

lemma Gauss.pow [Finite ι] (hf : AW.Gauss w r F A) (n : ℕ) :
    AW.Gauss w r (F ^ n) (A ^ n) :=
  (hf.converges.hasSeries.pow n).gauss fun x hx => by
    rw [map_pow]
    exact pow_le_pow_left₀ (w.v.nonneg _) (hf.bound x hx) _

end

/-! ### Finite sums and products -/

variable {α : Type*} (w) {u : α → (ι → ℂ) → ℂ} {U : α → MvPowerSeries ι ℂ}

lemma hasSeries_sum (s : Finset α)
    (h : ∀ i ∈ s, AW.HasSeries w r (u i) (U i)) :
    AW.HasSeries w r (fun x => ∑ i ∈ s, u i x) (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AW.hasSeries_zero w r
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma converges_sum (s : Finset α) (h : ∀ i ∈ s, AW.Converges w r (U i)) :
    AW.Converges w r (∑ i ∈ s, U i) :=
  (AW.hasSeries_sum w s fun i hi => (h i hi).hasSeries).converges

lemma sum_sum (s : Finset α) (h : ∀ i ∈ s, AW.Converges w r (U i))
    (hx : x ∈ AW.disc w r) :
    AW.sum w (∑ i ∈ s, U i) x = ∑ i ∈ s, AW.sum w (U i) x :=
  (AW.hasSeries_sum w s fun i hi => (h i hi).hasSeries).sum_eq hx

lemma analytic_sum [Finite ι] (s : Finset α) (h : ∀ i ∈ s, AW.Analytic w r (u i)) :
    AW.Analytic w r (fun x => ∑ i ∈ s, u i x) :=
  (AW.hasSeries_sum w s fun i hi => (h i hi).hasSeries).analytic

lemma hasSeries_prod [Finite ι] (s : Finset α)
    (h : ∀ i ∈ s, AW.HasSeries w r (u i) (U i)) :
    AW.HasSeries w r (fun x => ∏ i ∈ s, u i x) (∏ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AW.hasSeries_one w r
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

lemma converges_prod [Finite ι] (s : Finset α) (h : ∀ i ∈ s, AW.Converges w r (U i)) :
    AW.Converges w r (∏ i ∈ s, U i) :=
  (AW.hasSeries_prod w s fun i hi => (h i hi).hasSeries).converges

lemma sum_prod [Finite ι] (s : Finset α) (h : ∀ i ∈ s, AW.Converges w r (U i))
    (hx : x ∈ AW.disc w r) :
    AW.sum w (∏ i ∈ s, U i) x = ∏ i ∈ s, AW.sum w (U i) x :=
  (AW.hasSeries_prod w s fun i hi => (h i hi).hasSeries).sum_eq hx

lemma analytic_prod [Finite ι] (s : Finset α) (h : ∀ i ∈ s, AW.Analytic w r (u i)) :
    AW.Analytic w r (fun x => ∏ i ∈ s, u i x) :=
  (AW.hasSeries_prod w s fun i hi => (h i hi).hasSeries).analytic

lemma gauss_sum (s : Finset α) (hB : 0 ≤ B) (h : ∀ i ∈ s, AW.Gauss w r (U i) B) :
    AW.Gauss w r (∑ i ∈ s, U i) (w.loss s.card * B) :=
  (AW.hasSeries_sum w s fun i hi => (h i hi).converges.hasSeries).gauss fun x hx =>
    W.v_sum w s _ hB fun i hi => (h i hi).bound x hx

lemma gauss_sum' {b : α → ℝ} (s : Finset α) (h : ∀ i ∈ s, AW.Gauss w r (U i) (b i)) :
    AW.Gauss w r (∑ i ∈ s, U i) (∑ i ∈ s, b i) :=
  (AW.hasSeries_sum w s fun i hi => (h i hi).converges.hasSeries).gauss fun x hx =>
    (AW.triangle_sum w s _).trans (Finset.sum_le_sum fun i hi => (h i hi).bound x hx)

lemma gauss_prod [Finite ι] {b : α → ℝ} (s : Finset α)
    (h : ∀ i ∈ s, AW.Gauss w r (U i) (b i)) :
    AW.Gauss w r (∏ i ∈ s, U i) (∏ i ∈ s, b i) :=
  (AW.hasSeries_prod w s fun i hi => (h i hi).converges.hasSeries).gauss fun x hx => by
    rw [map_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => w.v.nonneg _) fun i hi => (h i hi).bound x hx

end AW
end


end Conjectures.Bsd.ShaAvDiscV1
