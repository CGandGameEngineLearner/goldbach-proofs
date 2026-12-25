import Conjectures.Bsd.ClosureShaAvApproxBaseV1.M01PadAndBase
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
Pure signature-only reserve base (M02/M03) for `SAV.Approximation` (`p257`):
- Augmented local algebras (`Aug`), infinitesimal points (`Inf`), formal arcs (`Arc`),
  genuine Segre pairing (`infPair`), functorial pushforward (`infPush`), and
  genuine abelian-variety addition on infinitesimal points (`infAdd`, using
  `ClosureShaAvCoarseV1.SAV.AV.reg_add` directly — zero proxy).
- Linear parameters (`Params`), formal inverse arcs (`Params.arc`), and coordinate
  discs (`Params.disc`, `Params.Disc`, `Params.discSlack`).

Zero duplicate `PV`, `AV`, `AbVar`, `World`, or `Slack` structures.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

private abbrev topNhds {α : Type} (t : TopologicalSpace α) (x : α) : Filter α := @nhds α t x

namespace Conjectures.Bsd.ShaAvApproxBaseV1

open Conjectures.Bsd.ShaAvCoarseV1
open MvPolynomial hiding X eval
open Filter

/-! ## Minimal helpers on `CoarseV1.SAV.PV` -/

namespace PVH

lemma coord_lead (X : SAV.PV) (x : X.pts) : X.coord x (X.lead x) = 1 :=
  (X.normalized x).choose_spec.1

lemma coord_before (X : SAV.PV) (x : X.pts) {i : X.ι}
    (h : letI := X.ord; i < X.lead x) : X.coord x i = 0 :=
  (X.normalized x).choose_spec.2 i h

def aff (X : SAV.PV) (x : X.pts) (i j : X.ι) : ℂ :=
  X.coord x j / X.coord x i

def nhds (X : SAV.PV) (x : X.pts) : Filter X.pts :=
  topNhds X.top x

lemma ev_apply (X : SAV.PV) (p : MvPolynomial X.ι ℂ) (x : X.pts) :
    X.ev p x = p.eval (X.coord x) := by
  change (AlgHom.pi fun x => MvPolynomial.aeval (X.coord x)) p x = p.eval (X.coord x)
  rw [AlgHom.pi_apply, aeval_eq_eval]

lemma ev_X (X : SAV.PV) (i : X.ι) : X.ev (MvPolynomial.X i) = X.var i :=
  funext fun x => by rw [ev_apply, eval_X]

lemma var_mem (X : SAV.PV) (i : X.ι) : X.var i ∈ X.forms 1 :=
  ⟨MvPolynomial.X i, isHomogeneous_X ℂ i, ev_X X i⟩

lemma forms_zero (X : SAV.PV) : X.forms 0 = 1 := by
  change (MvPolynomial.homogeneousSubmodule X.ι ℂ 0).map X.ev.toLinearMap = 1
  rw [homogeneousSubmodule_zero]; exact Submodule.map_one X.ev

lemma const_mem (X : SAV.PV) (c : ℂ) : (fun _ => c) ∈ X.forms 0 := by
  rw [forms_zero]; exact Submodule.mem_one.mpr ⟨c, rfl⟩

lemma one_mem (X : SAV.PV) : (1 : X.pts → ℂ) ∈ X.forms 0 := const_mem X 1

lemma forms_pow (X : SAV.PV) (n : ℕ) : X.forms 1 ^ n = X.forms n := by
  change ((MvPolynomial.homogeneousSubmodule X.ι ℂ 1).map X.ev.toLinearMap) ^ n =
    (MvPolynomial.homogeneousSubmodule X.ι ℂ n).map X.ev.toLinearMap
  rw [← Submodule.map_pow, homogeneousSubmodule_one_pow]

lemma forms_mul (X : SAV.PV) (d e : ℕ) : X.forms d * X.forms e = X.forms (d + e) := by
  rw [← forms_pow X d, ← forms_pow X e, ← pow_add, forms_pow X]

lemma mul_mem (X : SAV.PV) {d e : ℕ} {f g : X.pts → ℂ}
    (hf : f ∈ X.forms d) (hg : g ∈ X.forms e) : f * g ∈ X.forms (d + e) := by
  rw [← forms_mul X]; exact Submodule.mul_mem_mul hf hg

lemma eval_smul_hom {ι : Type*} [Fintype ι] {P : MvPolynomial ι ℂ} {d : ℕ}
    (h : P.IsHomogeneous d) (c : ℂ) (u : ι → ℂ) :
    P.eval (c • u) = c ^ d * P.eval u := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvd : Finsupp.degree v = d := by
    rw [Finsupp.degree_eq_weight_one]; exact h (MvPolynomial.mem_support_iff.mp hv)
  change (∑ i ∈ v.support, v i) = d at hvd
  simp_rw [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hvd, mul_left_comm]

lemma aeval_hom_smul {ι R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {P : MvPolynomial ι R} {d : ℕ} (h : P.IsHomogeneous d) (c : S) (u : ι → S) :
    aeval (c • u) P = c ^ d * aeval u P := by
  letI : DecidableEq ι := Classical.decEq ι
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvd : Finsupp.degree v = d := by
    rw [Finsupp.degree_eq_weight_one]; exact h (MvPolynomial.mem_support_iff.mp hv)
  change (∑ i ∈ v.support, v i) = d at hvd
  simp_rw [MvPolynomial.aeval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hvd, mul_left_comm]

lemma basic_opens (X : SAV.PV) :
    @TopologicalSpace.IsTopologicalBasis X.pts X.top
      {s : Set X.pts | ∃ d f, f ∈ X.forms d ∧ s = Function.support f} := by
  letI : TopologicalSpace X.pts := X.top
  apply TopologicalSpace.isTopologicalBasis_of_subbasis_of_finiteInter rfl
  constructor
  · exact ⟨0, 1, one_mem X, Set.ext (by simp)⟩
  · rintro - ⟨d, f, hf, rfl⟩ - ⟨e, g, hg, rfl⟩
    exact ⟨_, _, mul_mem X hf hg, Set.ext (by simp)⟩

lemma mem_nhds (X : SAV.PV) {x : X.pts} {s : Set X.pts} :
    s ∈ nhds X x ↔ ∃ d f, f ∈ X.forms d ∧ f x ≠ 0 ∧ Function.support f ⊆ s := by
  letI : TopologicalSpace X.pts := X.top
  change s ∈ topNhds X.top x ↔ _
  constructor
  · intro h
    obtain ⟨_, ⟨d, f, hf, rfl⟩, hx, hsub⟩ := (basic_opens X).mem_nhds_iff.mp h
    exact ⟨d, f, hf, hx, hsub⟩
  · rintro ⟨d, f, hf, hx, hsub⟩
    exact (basic_opens X).mem_nhds_iff.mpr ⟨_, ⟨d, f, hf, rfl⟩, hx, hsub⟩

lemma eventually_ne_zero (X : SAV.PV) {x : X.pts} {d : ℕ} {f : X.pts → ℂ}
    (hf : f ∈ X.forms d) (hx : f x ≠ 0) : ∀ᶠ y in nhds X x, f y ≠ 0 := by
  letI : TopologicalSpace X.pts := X.top
  change Function.support f ∈ topNhds X.top x
  exact ((basic_opens X).isOpen ⟨_, _, hf, rfl⟩).mem_nhds hx

lemma regAt_of_fraction (X : SAV.PV) {x : X.pts} {d : ℕ} {f a b : X.pts → ℂ}
    (ha : a ∈ X.forms d) (hb : b ∈ X.forms d) (hx : b x ≠ 0)
    (h : ∀ᶠ y in nhds X x, b y * f y = a y) : X.RegAt x f := by
  obtain ⟨e, c, hc, hcx, hsub⟩ := (mem_nhds X).mp h
  refine ⟨_, _, mul_mem X hc hb, mul_ne_zero hcx hx, ?_⟩
  have eq : c * b * f = c * a := funext fun y => by
    simp only [Pi.mul_apply, mul_assoc]
    by_cases hy : c y = 0
    · rw [hy, zero_mul, zero_mul]
    exact congrArg _ (hsub hy)
  rw [eq]; exact mul_mem X hc ha

lemma regAt_div (X : SAV.PV) {x : X.pts} {d : ℕ} {f g : X.pts → ℂ}
    (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) (hx : g x ≠ 0) :
    X.RegAt x (f / g) :=
  regAt_of_fraction X hf hg hx ((eventually_ne_zero X hg hx).mono fun _ hy =>
    mul_div_cancel₀ _ hy)

lemma regAt_aff (X : SAV.PV) {x : X.pts} {i : X.ι} (hx : X.coord x i ≠ 0) (j : X.ι) :
    X.RegAt x (fun y => aff X y i j) :=
  regAt_div X (var_mem X j) (var_mem X i) hx

lemma regAt_const (X : SAV.PV) {x : X.pts} (c : ℂ) : X.RegAt x (fun _ => c) :=
  ⟨0, 1, one_mem X, one_ne_zero, by rw [one_mul]; exact const_mem X c⟩

lemma regAt_add (X : SAV.PV) {x : X.pts} {f g : X.pts → ℂ}
    (h : X.RegAt x f) (k : X.RegAt x g) : X.RegAt x (f + g) := by
  obtain ⟨d, a, ha, hax, haf⟩ := h
  obtain ⟨e, b, hb, hbx, hbg⟩ := k
  refine ⟨_, _, mul_mem X ha hb, mul_ne_zero hax hbx, ?_⟩
  rw [mul_add, mul_right_comm a b f, mul_assoc a b g]
  exact Submodule.add_mem _ (mul_mem X haf hb) (mul_mem X ha hbg)

lemma regAt_mul (X : SAV.PV) {x : X.pts} {f g : X.pts → ℂ}
    (h : X.RegAt x f) (k : X.RegAt x g) : X.RegAt x (f * g) := by
  obtain ⟨d, a, ha, hax, haf⟩ := h
  obtain ⟨e, b, hb, hbx, hbg⟩ := k
  refine ⟨_, _, mul_mem X ha hb, mul_ne_zero hax hbx, ?_⟩
  rw [mul_mul_mul_comm]; exact mul_mem X haf hbg

lemma regAt_eval_poly (X : SAV.PV) {ι : Type*} {x : X.pts} {f : X.pts → ι → ℂ}
    (hf : ∀ i, X.RegAt x (fun y => f y i)) (P : MvPolynomial ι ℂ) :
    X.RegAt x (fun y => P.eval (f y)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact regAt_const X c
  | add P Q hp hq => simp only [map_add]; exact regAt_add X hp hq
  | mul_X P i hp => simp only [map_mul, eval_X]; exact regAt_mul X hp (hf _)

lemma form_ind (X : SAV.PV) {P : ℕ → (X.pts → ℂ) → Prop}
    (const : ∀ c : ℂ, P 0 (fun _ => c))
    (var_h : ∀ i, P 1 (X.var i))
    (zero : ∀ d, P d 0)
    (add : ∀ {d f g}, P d f → P d g → P d (f + g))
    (mul : ∀ {d e f g}, P d f → P e g → P (d + e) (f * g))
    {d : ℕ} {f : X.pts → ℂ} (hf : f ∈ X.forms d) : P d f := by
  induction d generalizing f with
  | zero =>
    rw [forms_zero X, Submodule.mem_one] at hf
    obtain ⟨c, rfl⟩ := hf; exact const c
  | succ d ih =>
    rw [← forms_mul X d 1] at hf
    refine Submodule.mul_induction_on hf (fun f hf g hg => mul (ih hf) ?_) (fun _ _ => add)
    have h1 : X.forms 1 = Submodule.span ℂ (Set.range X.var) := by
      change (MvPolynomial.homogeneousSubmodule X.ι ℂ 1).map X.ev.toLinearMap =
        Submodule.span ℂ (Set.range X.var)
      rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
      exact congrArg (fun v : X.ι → X.pts → ℂ => Submodule.span ℂ (Set.range v)) (funext (ev_X X))
    rw [h1] at hg
    induction hg using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact var_h i
    | zero => exact zero _
    | add _ _ _ _ a b => exact add a b
    | smul c _ _ a => exact mul (const c) a

lemma presents_pull {X Y : SAV.PV} {φ : X.pts → Y.pts} {d : ℕ} {g : X.pts → ℂ}
    (h : ∀ i, g * (Y.var i ∘ φ) ∈ X.forms d) {n : ℕ} {f : Y.pts → ℂ} (hf : f ∈ Y.forms n) :
    g ^ n * (f ∘ φ) ∈ X.forms (d * n) := by
  refine form_ind Y (P := fun n f => g ^ n * (f ∘ φ) ∈ X.forms (d * n)) ?_ ?_ ?_ ?_ ?_ hf
  · intro c; rw [pow_zero, one_mul, mul_zero]; exact const_mem X c
  · intro i; rw [pow_one, mul_one]; exact h i
  · intro n; change g ^ n * 0 ∈ _; rw [mul_zero]; exact Submodule.zero_mem _
  · intro n f f' h1 h2; change g ^ n * ((f ∘ φ) + (f' ∘ φ)) ∈ _; rw [mul_add]
    exact Submodule.add_mem _ h1 h2
  · intro n m f f' h1 h2; change g ^ (n + m) * ((f ∘ φ) * (f' ∘ φ)) ∈ _
    rw [pow_add, mul_mul_mul_comm, Nat.mul_add]; exact mul_mem X h1 h2

lemma reg_tendsto {X Y : SAV.PV} {φ : X.pts → Y.pts} (h : X.Reg Y φ) (x : X.pts) :
    Tendsto φ (nhds X x) (nhds Y (φ x)) := by
  obtain ⟨d, g, hx, hg⟩ := h x
  refine tendsto_def.mpr fun s hs => (mem_nhds X).mpr ?_
  obtain ⟨n, f, hf, hfx, hsub⟩ := (mem_nhds Y).mp hs
  exact ⟨_, _, presents_pull hg hf, mul_ne_zero (pow_ne_zero _ hx) hfx,
    fun _ hz => hsub (mul_ne_zero_iff.mp hz).2⟩

lemma regAt_comp {X Y : SAV.PV} {φ : X.pts → Y.pts} {x : X.pts} {f : Y.pts → ℂ}
    (k : Y.RegAt (φ x) f) (h : X.Reg Y φ) : X.RegAt x (f ∘ φ) := by
  obtain ⟨d, g, hx, hg⟩ := h x
  obtain ⟨n, b, hb, hbx, hbf⟩ := k
  refine ⟨_, _, presents_pull hg hb, mul_ne_zero (pow_ne_zero _ hx) hbx, ?_⟩
  rw [mul_assoc]; exact presents_pull hg hbf

lemma prod_lead (X Y : SAV.PV) (z : X.pts × Y.pts) :
    letI := X.ord; letI := Y.ord
    (X.prod Y).lead z = toLex (X.lead z.1, Y.lead z.2) := by
  letI := X.ord; letI := Y.ord
  have norm_uniq : ∀ {ι : Type} [LinearOrder ι] {u : ι → ℂ} {i j : ι},
      (u i = 1 ∧ ∀ k < i, u k = 0) → (u j = 1 ∧ ∀ k < j, u k = 0) → i = j := by
    intro ι _ u i j h k
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (one_ne_zero (h.1.symm.trans (k.2 _ h'))).elim
    · exact h'
    · exact (one_ne_zero (k.1.symm.trans (h.2 _ h'))).elim
  refine @norm_uniq (Lex (X.ι × Y.ι)) (X.prod Y).ord _ _ _ ((X.prod Y).normalized z).choose_spec ?_
  refine ⟨by
    change X.coord z.1 (X.lead z.1) * Y.coord z.2 (Y.lead z.2) = 1
    rw [show X.coord z.1 (X.lead z.1) = 1 from (X.normalized z.1).choose_spec.1,
        show Y.coord z.2 (Y.lead z.2) = 1 from (Y.normalized z.2).choose_spec.1, mul_one],
    fun j h => ?_⟩
  rcases (Prod.Lex.toLex_lt_toLex (x := ofLex j)).mp h with h | h
  · exact mul_eq_zero_of_left (coord_before X z.1 h) _
  · exact mul_eq_zero_of_right _ (coord_before Y z.2 h.2)

end PVH

/-! ## Augmented local algebras (ShaAV.Inf.Aug) -/

/-- A local ℂ-algebra with residue field ℂ. -/
class Aug (R : Type*) [CommRing R] [Algebra ℂ R] where
  res : R →ₐ[ℂ] ℂ
  unit : ∀ {x : R}, res x ≠ 0 → IsUnit x

namespace Aug

variable {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S]

instance instAugComplex : Aug ℂ where
  res := .id ℂ ℂ
  unit := isUnit_iff_ne_zero.mpr

instance instAugMvPowerSeries {σ : Type*} : Aug (MvPowerSeries σ ℂ) where
  res := { MvPowerSeries.constantCoeff with commutes' := by simp [MvPowerSeries.algebraMap_apply] }
  unit := fun h => MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

lemma isUnit_iff (x : R) : IsUnit x ↔ res x ≠ 0 :=
  ⟨fun h => (h.map res).ne_zero, fun h => unit h⟩

lemma apply_eq_res (f : R →ₐ[ℂ] ℂ) (x : R) : f x = res x := by
  by_contra h
  have h' : IsUnit (algebraMap ℂ R (f x) - x) :=
    unit (by simpa [sub_eq_zero] using h)
  exact (h'.map f).ne_zero (by simp)

lemma res_map (f : R →ₐ[ℂ] S) (x : R) : res (f x) = res x :=
  apply_eq_res (res.comp f) x

lemma map_inverse (f : R →ₐ[ℂ] S) (x : R) :
    f (Ring.inverse x) = Ring.inverse (f x) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [Ring.inverse_unit]
    exact (Ring.inverse_unit (u.map f.toRingHom.toMonoidHom)).symm
  · have hfx : ¬ IsUnit (f x) := mt (fun h => (isUnit_iff x).mpr (by rw [← res_map f]; exact (isUnit_iff _).mp h)) hx
    rw [Ring.inverse_non_unit _ hx, map_zero, Ring.inverse_non_unit _ hfx]

end Aug

/-! ## Infinitesimal points, pairing, pushforward, and group addition (ShaAV.Inf.*) -/

/-- Points valued in a local algebra: lifts of complex points satisfying all
homogeneous relations of `X`. -/
structure Inf (X : SAV.PV) (R : Type*) [CommRing R] [Algebra ℂ R] [Aug R] where
  base : X.pts
  coord : X.ι → R
  reduce (i : X.ι) : Aug.res (coord i) = X.coord base i
  norm : coord (X.lead base) = 1
  vanish : ∀ {d : ℕ} {p : MvPolynomial X.ι ℂ}, p.IsHomogeneous d →
    (∀ x, p.eval (X.coord x) = 0) → aeval coord p = 0

/-- By an arc with parameters `σ` we mean a formal point over `ℂ⟦σ⟧`. -/
abbrev Arc (X : SAV.PV) (σ : Type*) := Inf X (MvPowerSeries σ ℂ)

namespace Inf

variable {X : SAV.PV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S]

/-- Affine coordinates on `X.coord _ i ≠ 0`. -/
def aff (p : Inf X R) (i j : X.ι) : R := p.coord j * Ring.inverse (p.coord i)

def IsFraction (X : SAV.PV) (x : X.pts) (f : X.pts → ℂ)
    (pq : MvPolynomial X.ι ℂ × MvPolynomial X.ι ℂ) : Prop :=
  (∃ d, pq.1.IsHomogeneous d ∧ pq.2.IsHomogeneous d) ∧
    X.ev pq.2 x ≠ 0 ∧ X.ev pq.2 * f = X.ev pq.1

/-- Evaluate a regular function via homogeneous fractions at the base point. -/
def eval (p : Inf X R) (f : X.pts → ℂ) : R :=
  open Classical in
  if h : ∃ pq, IsFraction X p.base f pq then
    aeval p.coord h.choose.1 * Ring.inverse (aeval p.coord h.choose.2)
  else algebraMap ℂ R (f p.base)

/-- Evaluate a homogeneous form at the normalized coordinates. -/
def form (p : Inf X R) (d : ℕ) (f : X.pts → ℂ) : R :=
  p.eval (fun x => f x / X.coord x (X.lead p.base) ^ d)

def map (p : Inf X R) (f : R →ₐ[ℂ] S) : Inf X S where
  base := p.base
  coord := fun i => f (p.coord i)
  reduce i := by rw [Aug.res_map, p.reduce]
  norm := by rw [p.norm, map_one]
  vanish h h' := by rw [← comp_aeval_apply, p.vanish h h', map_zero]

private lemma aeval_coord_eq (p : Inf X R) {d : ℕ} {P Q : MvPolynomial X.ι ℂ}
    (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d) (h : X.ev P = X.ev Q) :
    aeval p.coord P = aeval p.coord Q := by
  rw [← sub_eq_zero, ← map_sub]
  exact p.vanish (hp.sub hq) fun x => by
    rw [map_sub, sub_eq_zero]
    have h' : aeval (X.coord x) P = aeval (X.coord x) Q := congrFun h x
    simpa [aeval_eq_eval] using h'

private lemma res_aeval_coord (p : Inf X R) (Q : MvPolynomial X.ι ℂ) :
    Aug.res (aeval p.coord Q) = X.ev Q p.base := by
  rw [comp_aeval_apply]
  change aeval (fun i => Aug.res (p.coord i)) Q = _
  rw [show (fun i => Aug.res (p.coord i)) = X.coord p.base from funext p.reduce, PVH.ev_apply]
  exact congrFun (aeval_eq_eval (X.coord p.base)) Q

private lemma unit_aeval_coord (p : Inf X R) {Q : MvPolynomial X.ι ℂ}
    (h : X.ev Q p.base ≠ 0) : IsUnit (aeval p.coord Q) :=
  Aug.unit (by rwa [res_aeval_coord])

private lemma regAt_iff_frac {x : X.pts} {f : X.pts → ℂ} :
    X.RegAt x f ↔ ∃ pq, IsFraction X x f pq := by
  constructor
  · rintro ⟨d, _, ⟨Q, hq, rfl⟩, hx, P, hp, he⟩
    exact ⟨(P, Q), ⟨d, hp, hq⟩, hx, he.symm⟩
  · rintro ⟨⟨P, Q⟩, ⟨d, hp, hq⟩, hx, he⟩
    exact ⟨d, _, ⟨Q, hq, rfl⟩, hx, P, hp, he.symm⟩

private lemma mul_eval_eq (p : Inf X R) {d : ℕ} {P Q : MvPolynomial X.ι ℂ} {f : X.pts → ℂ}
    (hf : X.RegAt p.base f) (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (h : X.ev Q * f = X.ev P) :
    aeval p.coord Q * p.eval f = aeval p.coord P := by
  classical
  rw [eval, dif_pos (regAt_iff_frac.mp hf)]
  generalize he : (regAt_iff_frac.mp hf).choose = r
  rcases r with ⟨A, B⟩
  have h' := (regAt_iff_frac.mp hf).choose_spec
  rw [he] at h'
  rcases h' with ⟨⟨e, ha, hb⟩, hx, h'⟩
  have hab := p.aeval_coord_eq (hq.mul ha) (hp.mul hb) (by
    rw [map_mul, map_mul, ← h, ← h']; ac_rfl)
  rw [map_mul, map_mul] at hab
  rw [← mul_assoc, hab, Ring.mul_inverse_cancel_right _ _ (p.unit_aeval_coord hx)]

private lemma eval_eq (p : Inf X R) {d : ℕ} {P Q : MvPolynomial X.ι ℂ} {f : X.pts → ℂ}
    (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (hx : X.ev Q p.base ≠ 0) (h : X.ev Q * f = X.ev P) :
    p.eval f = aeval p.coord P * Ring.inverse (aeval p.coord Q) := by
  rw [← p.mul_eval_eq (regAt_iff_frac.mpr ⟨(P, Q), ⟨d, hp, hq⟩, hx, h⟩) hp hq h,
    mul_comm _ (p.eval f), Ring.mul_inverse_cancel_right _ _ (p.unit_aeval_coord hx)]

private lemma eval_of_not_regAt (p : Inf X R) {f : X.pts → ℂ} (hf : ¬ X.RegAt p.base f) :
    p.eval f = algebraMap ℂ R (f p.base) := by
  classical
  rw [eval, dif_neg (mt regAt_iff_frac.mpr hf)]

private lemma res_eval (p : Inf X R) (f : X.pts → ℂ) : Aug.res (p.eval f) = f p.base := by
  by_cases hf : X.RegAt p.base f
  · obtain ⟨⟨P, Q⟩, ⟨d, hp, hq⟩, hx, h⟩ := regAt_iff_frac.mp hf
    apply mul_left_cancel₀ hx
    calc X.ev Q p.base * Aug.res (p.eval f)
        = Aug.res (aeval p.coord Q * p.eval f) := by rw [map_mul, res_aeval_coord]
      _ = X.ev P p.base := by rw [p.mul_eval_eq hf hp hq h, res_aeval_coord]
      _ = X.ev Q p.base * f p.base := congrFun h.symm p.base
  · rw [p.eval_of_not_regAt hf, AlgHom.commutes]; rfl

private lemma eval_ratio_poly (p : Inf X R) {d : ℕ} {P Q : MvPolynomial X.ι ℂ}
    (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d) (hx : X.ev Q p.base ≠ 0) :
    p.eval (X.ev P / X.ev Q) = aeval p.coord P * Ring.inverse (aeval p.coord Q) := by
  apply ((p.unit_aeval_coord hx).mul (p.unit_aeval_coord hx)).mul_left_cancel
  rw [← map_mul]
  have hu : X.ev (Q * Q) p.base ≠ 0 := by rw [map_mul]; exact mul_ne_zero hx hx
  have hrel : X.ev (Q * Q) * (X.ev P / X.ev Q) = X.ev (Q * P) := by
    rw [map_mul, map_mul]
    funext x
    simp only [Pi.mul_apply, Pi.div_apply]
    by_cases h : X.ev Q x = 0
    · simp [h]
    · rw [mul_assoc, mul_div_cancel₀ _ h]
  rw [p.mul_eval_eq (regAt_iff_frac.mpr ⟨(Q * P, Q * Q), ⟨d + d, hq.mul hp, hq.mul hq⟩, hu, hrel⟩)
      (hq.mul hp) (hq.mul hq) hrel, map_mul, map_mul]
  calc aeval p.coord Q * aeval p.coord P
      = aeval p.coord Q * (aeval p.coord P * (aeval p.coord Q * Ring.inverse (aeval p.coord Q))) := by
        rw [Ring.mul_inverse_cancel _ (p.unit_aeval_coord hx), mul_one]
    _ = aeval p.coord Q * aeval p.coord Q * (aeval p.coord P * Ring.inverse (aeval p.coord Q)) := by
        ring

private lemma eval_const (p : Inf X R) (c : ℂ) : p.eval (fun _ => c) = algebraMap ℂ R c := by
  have he := p.eval_eq (f := fun _ => c) (isHomogeneous_C _ c) (isHomogeneous_one _ _)
    (by simp) (by
      rw [map_one, one_mul]
      funext x; rw [PVH.ev_apply]; simp)
  simpa using he

private lemma eval_zero (p : Inf X R) : p.eval 0 = 0 := (p.eval_const 0).trans (map_zero _)
private lemma eval_one (p : Inf X R) : p.eval 1 = 1 := (p.eval_const 1).trans (map_one _)

private lemma eval_add (p : Inf X R) {f g : X.pts → ℂ}
    (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (f + g) = p.eval f + p.eval g := by
  obtain ⟨⟨P, Q⟩, ⟨d, hp, hq⟩, hq', h⟩ := regAt_iff_frac.mp hf
  obtain ⟨⟨A, B⟩, ⟨e, ha, hb⟩, hb', h'⟩ := regAt_iff_frac.mp hg
  have hu : X.ev (Q * B) p.base ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq' hb'
  apply (p.unit_aeval_coord hu).mul_left_cancel
  rw [p.mul_eval_eq (PVH.regAt_add X hf hg) ((hp.mul hb).add (hq.mul ha)) (hq.mul hb) (by
    rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring)]
  rw [map_add, map_mul, map_mul, map_mul, ← p.mul_eval_eq hf hp hq h,
    ← p.mul_eval_eq hg ha hb h']; ring

private lemma eval_mul (p : Inf X R) {f g : X.pts → ℂ}
    (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (f * g) = p.eval f * p.eval g := by
  obtain ⟨⟨P, Q⟩, ⟨d, hp, hq⟩, hq', h⟩ := regAt_iff_frac.mp hf
  obtain ⟨⟨A, B⟩, ⟨e, ha, hb⟩, hb', h'⟩ := regAt_iff_frac.mp hg
  have hu : X.ev (Q * B) p.base ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq' hb'
  apply (p.unit_aeval_coord hu).mul_left_cancel
  rw [p.mul_eval_eq (PVH.regAt_mul X hf hg) (hp.mul ha) (hq.mul hb) (by
    rw [map_mul, map_mul, ← h, ← h']; ring)]
  rw [map_mul, map_mul, ← p.mul_eval_eq hf hp hq h, ← p.mul_eval_eq hg ha hb h']; ring

private lemma eval_eq_zero (p : Inf X R) {f : X.pts → ℂ}
    (he : ∀ᶠ x in PVH.nhds X p.base, f x = 0) : p.eval f = 0 := by
  obtain ⟨d, g, hg, hx, hy⟩ := (PVH.mem_nhds X).mp he
  obtain ⟨Q, hq, rfl⟩ := hg
  rw [p.eval_eq (isHomogeneous_zero ..) hq hx, map_zero, zero_mul]
  rw [map_zero]
  funext x
  by_cases h : X.ev Q x = 0
  · simp [h]
  · have hy' : f x = 0 := hy h; simp [hy']

private lemma eval_congr (p : Inf X R) {f g : X.pts → ℂ}
    (he : f =ᶠ[PVH.nhds X p.base] g) : p.eval f = p.eval g := by
  by_cases hf : X.RegAt p.base f
  · have hg : X.RegAt p.base g := by
      obtain ⟨d, a, ha, hax, haf⟩ := hf
      exact PVH.regAt_of_fraction X haf ha hax (he.mono fun y hy => by rw [← hy]; rfl)
    have hneg : X.RegAt p.base (-g) := by
      obtain ⟨d, a, ha, hax, hag⟩ := hg
      exact ⟨d, a, ha, hax, by rw [mul_neg]; exact Submodule.neg_mem _ hag⟩
    have hsub : p.eval (f - g) = p.eval f - p.eval g := by
      have h0 : p.eval (-g) = -p.eval g :=
        eq_neg_of_add_eq_zero_left (by rw [← p.eval_add hneg hg, neg_add_cancel, p.eval_zero])
      rw [sub_eq_add_neg, p.eval_add hf hneg, h0, sub_eq_add_neg]
    exact sub_eq_zero.mp (hsub.symm.trans (p.eval_eq_zero (he.mono fun _ hx => sub_eq_zero.mpr hx)))
  · have hg : ¬ X.RegAt p.base g := fun hg => hf (by
      obtain ⟨d, a, ha, hax, hag⟩ := hg
      exact PVH.regAt_of_fraction X hag ha hax (he.symm.mono fun y hy => by rw [← hy]; rfl))
    letI : TopologicalSpace X.pts := X.top
    rw [p.eval_of_not_regAt hf, p.eval_of_not_regAt hg,
      @EventuallyEq.eq_of_nhds X.pts X.top ℂ p.base f g he]

private lemma eval_poly (p : Inf X R) {ι : Type*} {f : X.pts → ι → ℂ}
    (hf : ∀ i, X.RegAt p.base (fun x => f x i)) (P : MvPolynomial ι ℂ) :
    p.eval (fun x => P.eval (f x)) = aeval (fun i => p.eval (fun x => f x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [p.eval_const]
  | add P Q hp hq =>
    simp only [map_add]
    exact (p.eval_add (PVH.regAt_eval_poly X hf P) (PVH.regAt_eval_poly X hf Q)).trans (congrArg₂ (· + ·) hp hq)
  | mul_X P i hp =>
    simp only [map_mul, eval_X, aeval_X]
    exact (p.eval_mul (PVH.regAt_eval_poly X hf P) (hf i)).trans (congrArg₂ (· * ·) hp rfl)

private lemma form_ev (p : Inf X R) {d : ℕ} {P : MvPolynomial X.ι ℂ}
    (hp : P.IsHomogeneous d) : p.form d (X.ev P) = aeval p.coord P := by
  let Q : MvPolynomial X.ι ℂ := MvPolynomial.X (X.lead p.base) ^ d
  have hq : Q.IsHomogeneous d := by
    simpa using (isHomogeneous_X (R := ℂ) (X.lead p.base)).pow d
  have he (x : X.pts) : X.ev Q x = X.coord x (X.lead p.base) ^ d := by
    rw [PVH.ev_apply]; simp [Q]
  have hu : X.ev Q p.base ≠ 0 := by rw [he, PVH.coord_lead X, one_pow]; exact one_ne_zero
  have hn : aeval p.coord Q = 1 := by simp [Q, p.norm]
  rw [form, show (fun x => X.ev P x / X.coord x (X.lead p.base) ^ d) = X.ev P / X.ev Q from
    funext fun x => by rw [Pi.div_apply, he], p.eval_ratio_poly hp hq hu, hn, Ring.inverse_one, mul_one]

private lemma form_smul (p : Inf X R) {d : ℕ} {f : X.pts → ℂ} (c : ℂ) (hf : f ∈ X.forms d) :
    p.form d (c • f) = c • p.form d f := by
  obtain ⟨P, hp, rfl⟩ := hf
  change p.form d (c • X.ev P) = c • p.form d (X.ev P)
  rw [← map_smul, p.form_ev ((homogeneousSubmodule X.ι ℂ d).smul_mem c hp), p.form_ev hp, map_smul]

private lemma form_add (p : Inf X R) {d : ℕ} {f g : X.pts → ℂ}
    (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) :
    p.form d (f + g) = p.form d f + p.form d g := by
  obtain ⟨P, hp, rfl⟩ := hf
  obtain ⟨Q, hq, rfl⟩ := hg
  change p.form d (X.ev P + X.ev Q) = p.form d (X.ev P) + p.form d (X.ev Q)
  rw [← map_add, p.form_ev (hp.add hq), p.form_ev hp, p.form_ev hq, map_add]

private lemma form_zero (p : Inf X R) (d : ℕ) : p.form d 0 = 0 := by
  rw [← map_zero X.ev, p.form_ev (isHomogeneous_zero ..), map_zero]

private lemma form_sum (p : Inf X R) {ι : Type*} {d : ℕ} (s : Finset ι) {f : ι → X.pts → ℂ}
    (hf : ∀ i ∈ s, f i ∈ X.forms d) :
    p.form d (∑ i ∈ s, f i) = ∑ i ∈ s, p.form d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p.form_zero]
  | @insert i s hi ih =>
    have hf1 := hf i (Finset.mem_insert_self ..)
    have hf2 : ∀ j ∈ s, f j ∈ X.forms d := fun j hj => hf _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      p.form_add hf1 (Submodule.sum_mem _ hf2), ih hf2]

/-- Lift a complex point as a constant infinitesimal point. -/
def lift (X : SAV.PV) (x : X.pts) : Inf X R where
  base := x
  coord i := algebraMap ℂ R (X.coord x i)
  reduce i := AlgHom.commutes Aug.res (X.coord x i)
  norm := by rw [PVH.coord_lead X, map_one]
  vanish hp h := by
    change aeval (fun i => Algebra.ofId ℂ R (X.coord x i)) _ = 0
    rw [← comp_aeval_apply, aeval_eq_eval, h x, map_zero]

private lemma lift_form (x : X.pts) (d : ℕ) (f : X.pts → ℂ) :
    (lift (R := R) X x).form d f = algebraMap ℂ R (f x) := by
  have h0 : (lift (R := ℂ) X x).eval (fun y => f y / X.coord y (X.lead x) ^ d) =
      f x / X.coord x (X.lead x) ^ d := (lift (R := ℂ) X x).res_eval _
  have hm : lift (R := R) X x = (lift (R := ℂ) X x).map (Algebra.ofId ℂ R) := rfl
  have hev : ∀ g : X.pts → ℂ, ((lift (R := ℂ) X x).map (Algebra.ofId ℂ R)).eval g =
      Algebra.ofId ℂ R ((lift (R := ℂ) X x).eval g) := by
    intro g
    by_cases hg : X.RegAt x g
    · obtain ⟨⟨P, Q⟩, ⟨e, hp, hq⟩, hx, he⟩ := regAt_iff_frac.mp hg
      rw [((lift (R := ℂ) X x).map (Algebra.ofId ℂ R)).eval_eq hp hq hx he,
        (lift (R := ℂ) X x).eval_eq hp hq hx he, map_mul, Aug.map_inverse,
        comp_aeval_apply, comp_aeval_apply]; rfl
    · rw [((lift (R := ℂ) X x).map (Algebra.ofId ℂ R)).eval_of_not_regAt hg,
        (lift (R := ℂ) X x).eval_of_not_regAt hg, AlgHom.commutes]; rfl
  change (lift (R := R) X x).eval (fun y => f y / X.coord y (X.lead x) ^ d) = algebraMap ℂ R (f x)
  rw [hm, hev, h0, PVH.coord_lead X, one_pow, div_one]; rfl

private lemma vanish_sum (p : Inf X R) {σ : Type*} (s : Finset σ) (r : σ → R) {d : ℕ}
    (f : σ → X.pts → ℂ) (hf : ∀ j ∈ s, f j ∈ X.forms d)
    (h : ∀ x, ∑ j ∈ s, f j x • r j = 0) :
    ∑ j ∈ s, p.form d (f j) * r j = 0 := by
  classical
  let b := Module.Free.chooseBasis ℂ R
  let t := s.biUnion fun j => (b.repr (r j)).support
  have hr j (hj : j ∈ s) : ∑ i ∈ t, b.coord i (r j) • b i = r j := by
    have ht : (b.repr (r j)).support ⊆ t := fun _ hi => Finset.mem_biUnion.mpr ⟨j, hj, hi⟩
    exact (Finsupp.sum_of_support_subset _ ht (fun i c => c • b i) (by simp)).symm.trans
      (b.linearCombination_repr _)
  calc
    _ = ∑ j ∈ s, ∑ i ∈ t, p.form d (b.coord i (r j) • f j) * b i :=
      Finset.sum_congr rfl fun j hj => calc
        _ = ∑ i ∈ t, p.form d (f j) * (b.coord i (r j) • b i) := by
              rw [← Finset.mul_sum, hr _ hj]
        _ = _ := Finset.sum_congr rfl fun i _ => by
          rw [p.form_smul _ (hf j hj), mul_smul_comm, smul_mul_assoc]
    _ = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : ∑ j ∈ s, b.coord i (r j) • f j = 0 := by
        funext x
        have h' := congrArg (b.coord i) (h x)
        simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
          map_sum, map_smul, map_zero, smul_eq_mul, mul_comm] using h'
      rw [← Finset.sum_mul, ← p.form_sum s (fun j hj =>
        (X.forms d).smul_mem (b.coord i (r j)) (hf j hj)), hi, p.form_zero, zero_mul]

private lemma transfer (p : Inf X R) {σ : Type*} (i : σ → X.ι) (u : σ → R) {d : ℕ}
    {P : MvPolynomial σ ℂ} (hp : P.IsHomogeneous d)
    (h : ∀ x, aeval (fun j => algebraMap ℂ R (X.coord x (i j)) * u j) P = 0) :
    aeval (fun j => p.coord (i j) * u j) P = 0 := by
  let Q (m : σ →₀ ℕ) := rename i (monomial m (P.coeff m))
  have hq m (hm : m ∈ P.support) : (Q m).IsHomogeneous d :=
    (isHomogeneous_monomial _ (by
      rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hm))).rename_isHomogeneous
  let r (m : σ →₀ ℕ) := m.prod fun j n => u j ^ n
  have he (q : Inf X R) :
      aeval (fun j => q.coord (i j) * u j) P =
        ∑ m ∈ P.support, q.form d (X.ev (Q m)) * r m := by
    nth_rw 1 [P.as_sum]; rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [q.form_ev (hq m hm)]
    simp [Q, aeval_rename, aeval_monomial, r, mul_pow, Finsupp.prod,
      Finset.prod_mul_distrib, mul_assoc]
  rw [he]
  refine p.vanish_sum _ _ _ (fun m hm => ⟨Q m, hq m hm, rfl⟩) fun x => ?_
  simpa only [lift_form, Algebra.smul_def] using (he (lift X x)).symm.trans (h x)

/-- Segre pair of two infinitesimal points. -/
def pair {Y : SAV.PV} (p : Inf X R) (q : Inf Y R) : Inf (X.prod Y) R where
  base := (p.base, q.base)
  coord i :=
    letI := X.ord; letI := Y.ord
    p.coord (ofLex (α := X.ι × Y.ι) i).1 * q.coord (ofLex (α := X.ι × Y.ι) i).2
  reduce i := by
    letI := X.ord; letI := Y.ord
    rw [map_mul, p.reduce, q.reduce]; rfl
  norm := by
    letI := X.ord; letI := Y.ord
    rw [PVH.prod_lead X Y]
    change p.coord (X.lead p.base) * q.coord (Y.lead q.base) = 1
    rw [p.norm, q.norm, mul_one]
  vanish := by
    intro d P hp h
    letI := X.ord; letI := Y.ord
    refine p.transfer _ _ hp fun x => ?_
    simp_rw [mul_comm (algebraMap ℂ R _)]
    refine q.transfer _ _ hp fun y => ?_
    simp_rw [mul_comm _ (algebraMap ℂ R (X.coord _ _)), ← map_mul]
    change aeval (fun i => Algebra.ofId ℂ R ((X.prod Y).coord (x, y) i)) P = 0
    rw [← comp_aeval_apply]
    have hh : aeval ((X.prod Y).coord (x, y)) P = 0 := by simpa [aeval_eq_eval] using h (x, y)
    rw [hh, map_zero]

/-- Pushforward of an infinitesimal point along a regular map. -/
def push {Y : SAV.PV} (p : Inf X R) {φ : X.pts → Y.pts} (h : X.Reg Y φ) : Inf Y R where
  base := φ p.base
  coord j := p.eval (fun x => PVH.aff Y (φ x) (Y.lead (φ p.base)) j)
  reduce j := by
    rw [p.res_eval, PVH.aff, PVH.coord_lead Y, div_one]
  norm := by
    rw [← p.eval_one]
    apply p.eval_congr
    have he := PVH.eventually_ne_zero Y (PVH.var_mem Y (Y.lead (φ p.base)))
      (show Y.var (Y.lead (φ p.base)) (φ p.base) ≠ 0 by
        change Y.coord (φ p.base) (Y.lead (φ p.base)) ≠ 0
        rw [PVH.coord_lead Y]; exact one_ne_zero)
    exact ((PVH.reg_tendsto h p.base).eventually he).mono fun x hx => div_self hx
  vanish := by
    intro d P hp hp0
    have hl : Y.coord (φ p.base) (Y.lead (φ p.base)) ≠ 0 := by
      rw [PVH.coord_lead Y]; exact one_ne_zero
    rw [← p.eval_poly (f := fun x => PVH.aff Y (φ x) (Y.lead (φ p.base)))
      (fun j => PVH.regAt_comp (PVH.regAt_aff Y hl j) h)]
    refine p.eval_eq_zero (Filter.Eventually.of_forall fun x => ?_)
    letI : Fintype Y.ι := Y.fin
    have hsm : PVH.aff Y (φ x) (Y.lead (φ p.base)) =
        (Y.coord (φ x) (Y.lead (φ p.base)))⁻¹ • Y.coord (φ x) :=
      funext fun _ => by rw [PVH.aff, div_eq_mul_inv, mul_comm]; rfl
    rw [hsm, PVH.eval_smul_hom hp, hp0, mul_zero]

/-- Addition of infinitesimal points on an abelian variety, using
`ClosureShaAvCoarseV1.SAV.AV.reg_add` directly (zero proxy). -/
def add (X : SAV.AV) (p q : Inf X.toPV R) : Inf X.toPV R :=
  push (pair p q) X.reg_add

end Inf

/-! ## Linear parameters, formal inverse arcs, and coordinate discs (Smooth.Basic/Arc, Disc.Defs) -/

/-- Linear parameters at the identity of an abelian variety. -/
structure Params (X : SAV.AV) where
  mat : Fin (SAV.AV.g X) → X.ι → ℂ
  center : letI := X.fin; ∀ a, ∑ j, mat a j * X.coord (letI := X.add; 0) j = 0
  sep : letI := X.add
    ∀ v ∈ SAV.AV.tangent X.toPV 0 (SAV.AV.den X), (∀ a, letI := X.fin; ∑ j, mat a j * v j = 0) → v = 0

namespace Params

variable {X : SAV.AV} (p : Params X)

/-- Parameter values in the identity affine chart. -/
def eval (x : X.pts) (a : Fin (SAV.AV.g X)) : ℂ :=
  letI := X.fin
  ∑ j, p.mat a j * (X.coord x j / X.coord x (SAV.AV.den X))

/-- Parameters regular at a center. -/
def Reg (x : X.pts) : Prop :=
  letI := X.fin
  X.coord x (SAV.AV.den X) ≠ 0 ∧
    ∀ v ∈ SAV.AV.tangent X.toPV x (SAV.AV.den X), (∀ a, ∑ j, p.mat a j * v j = 0) → v = 0

/-- Coefficients defined over a subfield. -/
def Defined (F : IntermediateField ℚ ℂ) : Prop :=
  ∀ a j, p.mat a j ∈ F

/-- Parameter values on infinitesimal points (in the identity chart). -/
def evalInf {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
    (ξ : Inf X.toPV R) (a : Fin (SAV.AV.g X)) : R :=
  letI := X.fin
  ∑ j, algebraMap ℂ R (p.mat a j) * ξ.aff (SAV.AV.den X) j

/-- An arc centered at `x` parametrized by the coordinates `p`. -/
def IsArc (x : X.pts) (ξ : Arc X.toPV (Fin (SAV.AV.g X))) : Prop :=
  ξ.base = x ∧ ∀ a, p.evalInf ξ a = MvPowerSeries.X a + MvPowerSeries.C (p.eval x a)

/-- Formal inverse arc at `x`. -/
def arc (x : X.pts) : Arc X.toPV (Fin (SAV.AV.g X)) :=
  open Classical in
  if h : ∃ ξ, p.IsArc x ξ then h.choose else Inf.lift X.toPV x

/-- Evaluation of the formal chart where it converges to a point. -/
def disc (w : World) (t : Fin (SAV.AV.g X) → ℂ) : X.pts :=
  letI := X.add
  Classical.epsilon fun x =>
    X.coord x (SAV.AV.den X) ≠ 0 ∧
    ∀ j, PVH.aff X.toPV x (SAV.AV.den X) j = WorldA.sum w ((p.arc 0).coord j) t

/-- Validity radius of the formal coordinate disc at `w`. -/
structure Disc (w : World) (r : ℝ) : Prop where
  pos : 0 < r
  le : r ≤ 1
  mat (a : Fin (SAV.AV.g X)) (j : X.ι) : w.v (p.mat a j) ≤ r⁻¹
  zero : letI := X.add; p.disc w 0 = 0
  reg {t : Fin (SAV.AV.g X) → ℂ} (ht : w.sup t < r) : p.Reg (p.disc w t)
  eval {t : Fin (SAV.AV.g X) → ℂ} (ht : w.sup t < r) : p.eval (p.disc w t) = t
  lip {s t : Fin (SAV.AV.g X) → ℂ} (hs : w.sup s < r) (ht : w.sup t < r) :
    X.toPV.chord w (p.disc w s) (p.disc w t) ≤ w.sup (s - t) / r
  antilip {s t : Fin (SAV.AV.g X) → ℂ} (hs : w.sup s < r) (ht : w.sup t < r) :
    w.sup (s - t) ≤ X.toPV.chord w (p.disc w s) (p.disc w t) / r
  surj {x : X.pts} (hx : letI := X.add; X.toPV.chord w x 0 < r ^ 2) :
    ∃ t, w.sup t < r ∧ p.disc w t = x
  analytic (j : X.ι) :
    WorldA.Analytic w (fun _ => r) (fun t => PVH.aff X.toPV (p.disc w t) (SAV.AV.den X) j)
  aff_bound {t : Fin (SAV.AV.g X) → ℂ} (ht : w.sup t < r) (j : X.ι) :
    w.v (PVH.aff X.toPV (p.disc w t) (SAV.AV.den X) j) ≤ r⁻¹
  seriesAt {t : Fin (SAV.AV.g X) → ℂ} (ht : w.sup t < r) (j : X.ι) :
    WorldA.seriesAt w (fun t' => PVH.aff X.toPV (p.disc w t') (SAV.AV.den X) j) t =
      (p.arc (p.disc w t)).aff (SAV.AV.den X) j
  gauss (j : X.ι) :
    letI := X.add
    WorldA.Gauss w (fun _ => r) ((p.arc 0).coord j) r⁻¹
  act {w' : World} {g : AutC} (hg : X.Stable g)
      (hp : ∀ a j, g (p.mat a j) = p.mat a j)
      (hw : ∀ z, w'.v (g z) = w.v z) {t : Fin (SAV.AV.g X) → ℂ} (ht : w.sup t < r) :
    X.toPV.act g (p.disc w t) = p.disc w' (g ∘ t)
  addLip [X.Standard] [X.Algebraic] (x : X.pts) {s t : Fin (SAV.AV.g X) → ℂ}
      (hs : w.sup s < r) (ht : w.sup t < r) :
    letI := X.add
    X.toPV.chord w (x + p.disc w s) (x + p.disc w t) ≤ w.sup (s - t) / r
  addAntilip [X.Standard] [X.Algebraic] (x : X.pts) {s t : Fin (SAV.AV.g X) → ℂ}
      (hs : w.sup s < r) (ht : w.sup t < r) :
    letI := X.add
    w.sup (s - t) ≤ X.toPV.chord w (x + p.disc w s) (x + p.disc w t) / r
  addSurj [X.Standard] [X.Algebraic] {x y : X.pts} (hy : X.toPV.chord w y x < r ^ 2) :
    letI := X.add
    ∃ t, w.sup t < r ∧ x + p.disc w t = y
  addNe [X.Standard] [X.Algebraic] {x : X.pts} {i : X.ι} (hi : X.toPV.Peak w x i)
      {t : Fin (SAV.AV.g X) → ℂ} (ht : w.sup t < r) :
    letI := X.add
    X.coord (x + p.disc w t) i ≠ 0
  addPeak [X.Standard] [X.Algebraic] [Ultra w.v]
      {x : X.pts} {i : X.ι} (hi : X.toPV.Peak w x i) {t : Fin (SAV.AV.g X) → ℂ} (ht : w.sup t < r) :
    letI := X.add
    X.toPV.Peak w (x + p.disc w t) i
  addAnalytic [X.Standard] [X.Algebraic] {x : X.pts} {i : X.ι} (hi : X.toPV.Peak w x i) (j : X.ι) :
    letI := X.add
    WorldA.Analytic w (fun _ => r) (fun t => PVH.aff X.toPV (x + p.disc w t) i j)
  addSeriesAtEval [X.Standard] [X.Algebraic] {x : X.pts} {i : X.ι} (hi : X.toPV.Peak w x i)
      {t : Fin (SAV.AV.g X) → ℂ} (ht : w.sup t < r) (j : X.ι) :
    letI := X.add
    WorldA.seriesAt w (fun t' => PVH.aff X.toPV (x + p.disc w t') i j) t =
      (p.arc (p.disc w t)).eval (fun y => PVH.aff X.toPV (x + y) i j)
  addGaussEval [X.Standard] [X.Algebraic] {x : X.pts} {i : X.ι} (hi : X.toPV.Peak w x i) (j : X.ι) :
    letI := X.add
    WorldA.Gauss w (fun _ => r) ((p.arc 0).eval (fun y => PVH.aff X.toPV (x + y) i j)) (w.loss 2)
  addFormAnalytic [X.Standard] [X.Algebraic] {x : X.pts} {i : X.ι} (hi : X.toPV.Peak w x i)
      {d : ℕ} {f : X.pts → ℂ} (hf : f ∈ X.toPV.forms d) :
    letI := X.add
    WorldA.Analytic w (fun _ => r)
      (fun t => f (x + p.disc w t) / X.coord (x + p.disc w t) i ^ d)
  addFormSeriesAtEval [X.Standard] [X.Algebraic] {x : X.pts} {i : X.ι} (hi : X.toPV.Peak w x i)
      {d : ℕ} {f : X.pts → ℂ} (hf : f ∈ X.toPV.forms d) {t : Fin (SAV.AV.g X) → ℂ} (ht : w.sup t < r) :
    letI := X.add
    WorldA.seriesAt w (fun t' => f (x + p.disc w t') / X.coord (x + p.disc w t') i ^ d) t =
      (p.arc (p.disc w t)).eval (fun y => f (x + y) / X.coord (x + y) i ^ d)

/-- An inverse radius slack when the data are algebraic. -/
def discSlack : Slack :=
  have : Nonempty Slack :=
    ⟨⟨fun _ => 1, fun _ => le_rfl, fun _ _ => rfl, Filter.Eventually.of_forall fun _ _ => rfl⟩⟩
  Classical.epsilon fun C => ∀ w, p.Disc w (C.toFun w)⁻¹

end Params

end Conjectures.Bsd.ShaAvApproxBaseV1
