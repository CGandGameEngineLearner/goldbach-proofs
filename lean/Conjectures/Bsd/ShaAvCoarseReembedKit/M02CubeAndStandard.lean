import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ShaAvCoarseReembedKit.M01ReembedBase

/-!
ShaAV ReembedKit port part 2/3 (22 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseReembedKit

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Detection ===
/-!
# Regular detection by linear tests

Unknowns live in a fixed finite-dimensional vector space. A system of regular linear tests,
separating at one point, continues to separate near that point; also, regular test readings
force regularity of the unknown. We package the linear algebra in `detect` below.
-/

section

open Filter Matrix Module

namespace SAV.PV

variable {X : PV} {b : X} {ι : Type*} {V : Type} [AddCommGroup V] [Module ℂ V]

section matrix
variable [Fintype ι] [DecidableEq ι] {A : X → Matrix ι ι ℂ}

lemma RegAt.det (h : ∀ i j, X.RegAt b (fun x => A x i j)) :
    X.RegAt b (fun x => (A x).det) := by
  simp_rw [Matrix.det_apply']
  rw [← Finset.sum_fn]
  apply RegAt.sum
  intro σ _
  have hp (s : Finset ι) : X.RegAt b (fun x => ∏ i ∈ s, A x (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact RegAt.one
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (h _ _).mul ih
  exact (RegAt.const _).mul (hp _)

lemma eventually_unit_matrix (h : ∀ i j, X.RegAt b (fun x => A x i j)) (hu : IsUnit (A b)) :
    ∀ᶠ x in X.nhds b, IsUnit (A x) := by
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu ⊢
  exact (RegAt.det h).eventually_ne hu

private lemma solve_regular (h : ∀ i j, X.RegAt b (fun x => A x i j)) (hu : IsUnit (A b))
    (w : X → ι → ℂ) (hw : ∀ i, X.RegAt b (fun x => (A x *ᵥ w x) i)) (j : ι) :
    X.RegAt b (fun x => w x j) := by
  have hid (x) : (A x).cramer (A x *ᵥ w x) j = w x j * (A x).det := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
      one_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hnum : X.RegAt b (fun x => (A x).cramer (A x *ᵥ w x) j) := by
    simp_rw [cramer_apply]
    refine RegAt.det fun i k => ?_
    simp_rw [updateCol_apply]
    by_cases hx : k = j
    · simpa [hx] using hw i
    · simpa [hx] using h i k
  have hd : (A b).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  refine (hnum.div (RegAt.det h) hd).congr ?_
  filter_upwards [(RegAt.det h).eventually_ne hd] with x hx
  exact (div_eq_iff hx).mpr (hid x)

end matrix

/--
Suppose there are separating regularly varying linear tests `r x : Dual ℂ V`. More precisely,
consider as 'good' those tests whose coefficients and readings on `u` are regular near `b`,
and which annihilate the sets `P x`. If the good tests separate at `b`, then:

* `P x` consists at most of zero for nearby `x`;
* `u` has regular coordinates.

We phrase separation without choosing an index set of tests.
-/
theorem detect [FiniteDimensional ℂ V] (b : X) (P : X → V → Prop) (u : X → V)
    (hsep : ∀ v : V,
      (∀ r : X → Dual ℂ V,
        (∀ c : V, X.RegAt b (fun x => r x c)) →
        (∀ x c, P x c → r x c = 0) →
        X.RegAt b (fun x => r x (u x)) →
        r b v = 0) → v = 0) :
    (∀ᶠ x in X.nhds b, ∀ v, P x v → v = 0) ∧
    ∃ (ι : Type) (B : Basis ι ℂ V), ∀ i, X.RegAt b (fun x => B.repr (u x) i) := by
  classical
  let R := {r : X → Dual ℂ V //
    (∀ c : V, X.RegAt b (fun x => r x c)) ∧
    (∀ x c, P x c → r x c = 0) ∧
    X.RegAt b (fun x => r x (u x))}
  have h₀ (v : V) (hv : ∀ r : R, r.val b v = 0) : v = 0 :=
    hsep v fun r h₁ h₂ h₃ => hv ⟨r, h₁, h₂, h₃⟩
  obtain ⟨s, hs, -, B, hB⟩ := coordinates_of_separating (fun r : R => r.val b)
    h₀ (linearIndepOn_empty ..)
  letI := hs.fintype
  let A (x : X) : Matrix s s ℂ := of fun i j => i.val.val x (B j)
  have hA (i j) : X.RegAt b (fun x => A x i j) := i.val.prop.1 _
  have hid : A b = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change i.val.val b (B j) = _
    rw [← hB, Basis.repr_self_apply]
    simp only [eq_comm]
  have hunit : IsUnit (A b) := hid.symm ▸ isUnit_one
  have mul (x) (v) (i) : (A x *ᵥ B.equivFun v) i = i.val.val x v := by
    calc
      _ = i.val.val x (∑ j, B.repr v j • B j) := by
        simp only [map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      _ = _ := by rw [Basis.sum_repr]
  constructor
  · filter_upwards [eventually_unit_matrix hA hunit] with x hx
    intro v hv
    apply B.equivFun.injective
    apply mulVec_injective_iff_isUnit.mpr hx
    ext i
    rw [mul, mul, map_zero]
    exact i.val.prop.2.1 x v hv
  · refine ⟨s, B, solve_regular hA hunit (fun x => B.equivFun (u x)) ?_⟩
    intro i
    simp_rw [mul]
    exact i.val.prop.2.2

/-- Interpolation persists near a point if the interpolants allow local lifts,
varying regularly at test points after row scaling. -/
lemma interpolation_persists {T : Type*} {a : Set T} (ha : a.Finite)
    (F : X → Submodule ℂ (T → ℂ)) (h : Interpolates a (F b))
    (u : a → X → ℂ) (hu : ∀ i x, u i x ≠ 0)
    (lift : ∀ g ∈ F b, ∃ s : X → T → ℂ,
      (∀ x, s x ∈ F x) ∧ s b = g ∧ ∀ i : a, X.RegAt b (fun x => s x i / u i x)) :
    ∀ᶠ x in X.nhds b, Interpolates a (F x) := by
  classical
  letI := ha.fintype
  have aux (j : a) : ∃ s : X → T → ℂ,
      (∀ x, s x ∈ F x) ∧
      (∀ i : a, s b i = if i = j then u i b else 0) ∧
      ∀ i : a, X.RegAt b (fun x => s x i / u i x) := by
    obtain ⟨g, hg, he⟩ := h (fun i => if i = j then u i b else 0)
    obtain ⟨s, h₁, rfl, h₂⟩ := lift g hg
    exact ⟨s, h₁, he, h₂⟩
  choose s hs he hr using aux
  let A (x : X) : Matrix a a ℂ := of fun i j => s j x i / u i x
  have hid : A b = 1 := by
    ext i j
    simp [A, he, Matrix.one_apply, ite_div, hu]
  have hreg (i j) : X.RegAt b (fun x => A x i j) := hr j i
  filter_upwards [eventually_unit_matrix hreg (hid.symm ▸ isUnit_one)] with x hx
  intro v
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.mpr hx (fun i => v i / u i x)
  refine ⟨∑ j, c j • s j x,
    Submodule.sum_mem _ (fun j _ => (F x).smul_mem _ (hs j x)), ?_⟩
  intro i
  apply (div_left_inj' (hu i x)).mp
  rw [← show (A x *ᵥ c) i = v i / u i x from congrFun hc i, Finset.sum_apply,
      div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    change c j * s j x i * (u i x)⁻¹ = s j x i / u i x * c j
    rw [mul_assoc, div_eq_mul_inv, mul_comm]

end SAV.PV
end

-- === END OAI.NumberTheory.ShaAV.Line.Detection ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Const ===
/-!
# Global regular functions

On an irreducible PV every global regular function is constant.
Multiply on a sufficiently high degree space of forms: a function
nonzero somewhere acts injectively, hence surjectively, so it has to
be nonzero everywhere. Now subtract a constant.
-/

section

namespace SAV.PV

open Filter

local instance (priority := low) _const_top (X : PV) : TopologicalSpace X.pts := X.top

variable (X : PV)

/-- In a saturated degree elements of the space of forms can be multiplied
by regular functions. -/
theorem Saturated.mul_mem {X : PV} {d : ℕ} (h : X.Saturated d) {f : X → ℂ}
    (hf : ∀ x, X.RegAt x f) {g : X → ℂ} (hg : g ∈ X.forms d) :
    f * g ∈ X.forms d := by
  apply h
  intro x
  obtain ⟨n, a, ha, hax, haf⟩ := hf x
  refine ⟨n, a, ha, hax, ?_⟩
  simpa only [mul_comm, mul_assoc, mul_left_comm] using X.mul_mem hg haf


theorem regAt_const (hirr : X.Irred) {f : X → ℂ} (hf : ∀ x, X.RegAt x f)
    (x y : X) : f x = f y := by
  by_contra hxy
  let p := f - fun _ ↦ f y
  have hp (z : X) : X.RegAt z p := (hf z).sub (RegAt.const _)
  have hpOpen : X.IsOpen (Function.support p) :=
    isOpen_iff_mem_nhds.mpr fun z hz ↦ (hp z).eventually_ne hz
  obtain ⟨d, hd⟩ := X.eventually_saturated.exists
  let T : X.forms d →ₗ[ℂ] X.forms d :=
    (LinearMap.mulLeft ℂ p).restrict (fun _ hg ↦ hd.mul_mem hp hg)
  have inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    apply Subtype.ext
    funext z
    change g.val z = 0
    by_contra hz
    obtain ⟨w, hw, hw'⟩ := nonempty_preirreducible_inter hpOpen
      (X.isOpen_support g.property) ⟨x, sub_ne_zero.mpr hxy⟩ ⟨z, hz⟩
    exact mul_ne_zero hw hw' (congrArg (·.val w) hg)
  let b : X.forms d := ⟨X.var (X.lead y) ^ d,
    by simpa only [one_mul] using X.pow_mem (X.var_mem (X.lead y)) d⟩
  obtain ⟨g, hg⟩ := LinearMap.surjective_of_injective inj b
  have he : (f y - f y) * g.val y = (X.var (X.lead y) ^ d) y :=
    congrArg (·.val y) hg
  simp [var] at he

theorem saturated_zero (hirr : X.Irred) : X.Saturated 0 := by
  intro f hf
  have hr (x : X) : X.RegAt x f := by
    obtain ⟨n, g, hg, hgx, hfg⟩ := hf x
    exact ⟨n, g, hg, hgx, by rwa [mul_comm, ← zero_add n]⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  rw [show f = fun _ ↦ f x from funext fun y ↦ X.regAt_const hirr hr y x]
  exact X.const_mem _

end SAV.PV
end

-- === END OAI.NumberTheory.ShaAV.PV.Const ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Morphisms ===
/-! # Projective morphisms -/

section
noncomputable section

namespace SAV.PV

open Filter

/-- Induction on a form by adding and multiplying. -/
theorem form_induction (X : PV) {P : ℕ → (X → ℂ) → Prop}
    (const : ∀ c : ℂ, P 0 (fun _ => c))
    (var : ∀ i, P 1 (X.var i))
    (zero : ∀ d, P d 0)
    (add : ∀ {d f g}, P d f → P d g → P d (f + g))
    (mul : ∀ {d e f g}, P d f → P e g → P (d + e) (f * g))
    {d : ℕ} {f : X → ℂ} (hf : f ∈ X.forms d) : P d f := by
  induction d generalizing f with
  | zero =>
    rw [forms_zero, Submodule.mem_one] at hf
    obtain ⟨c,rfl⟩ := hf
    exact const c
  | succ d ih =>
    rw [← X.forms_mul d 1] at hf
    refine Submodule.mul_induction_on hf (fun f hf g hg => mul (ih hf) ?_) (fun _ _ => add)
    rw [X.forms_one] at hg
    induction hg using Submodule.span_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h; exact var i
    | zero => exact zero _
    | add _ _ _ _ a b => exact add a b
    | smul c _ _ a => exact mul (const c) a

/-- The degree-d forms presenting φ run as a tuple with common scalar factor g. -/
def Presents (X Y : PV) (φ : X → Y) (d : ℕ) (g : X → ℂ) : Prop :=
  ∀ i, g * (Y.var i ∘ φ) ∈ X.forms d


variable {X Y Z : PV} {φ : X → Y} {ψ : Y → Z}

theorem Presents.pull {d : ℕ} {g : X → ℂ} (h : X.Presents Y φ d g)
    {n : ℕ} {f : Y → ℂ} (hf : f ∈ Y.forms n) :
    g ^ n * (f ∘ φ) ∈ X.forms (d * n) := by
  refine Y.form_induction (P := fun n f => g ^ n * (f ∘ φ) ∈ X.forms (d*n))
    ?_ ?_ ?_ ?_ ?_ hf
  · intro c; rw [pow_zero, one_mul, mul_zero]; exact X.const_mem c
  · intro i; rw [pow_one, mul_one]; exact h i
  · intro n
    change g ^ n * 0 ∈ _
    rw [mul_zero]
    exact Submodule.zero_mem _
  · intro n f f' h1 h2
    change g ^ n * ((f ∘ φ) + (f' ∘ φ)) ∈ _
    rw [mul_add]
    exact Submodule.add_mem _ h1 h2
  · intro n m f f' h1 h2
    change g ^ (n+m) * ((f ∘ φ) * (f' ∘ φ)) ∈ _
    rw [pow_add, mul_mul_mul_comm, Nat.mul_add]
    exact X.mul_mem h1 h2

theorem Reg.presents (h : X.Reg Y φ) (x : X) :
    ∃ d g, g x ≠ 0 ∧ X.Presents Y φ d g := h x

theorem Reg.id (X : PV) : X.Reg X id := by
  intro x
  refine ⟨1,1,one_ne_zero, fun i => ?_⟩
  rw [one_mul]; exact X.var_mem _


theorem Reg.const (X Y : PV) (y : Y) : X.Reg Y (fun _ => y) := by
  intro x
  refine ⟨0,1,one_ne_zero, fun i => ?_⟩
  rw [one_mul]; exact X.const_mem _

theorem Reg.comp (k : Y.Reg Z ψ) (h : X.Reg Y φ) : X.Reg Z (ψ ∘ φ) := by
  intro x
  obtain ⟨d,g,hx,hg⟩ := h.presents x
  obtain ⟨e,t,hy,ht⟩ := k (φ x)
  refine ⟨d * e, g ^ e * (t ∘ φ), mul_ne_zero (pow_ne_zero _ hx) hy, fun i => ?_⟩
  rw [mul_assoc]
  exact hg.pull (ht i)

theorem Reg.tendsto (h : X.Reg Y φ) (x : X) : Tendsto φ (X.nhds x) (Y.nhds (φ x)) := by
  obtain ⟨d,g,hx,hg⟩ := h.presents x
  refine tendsto_def.mpr (fun s hs => X.mem_nhds.mpr ?_)
  obtain ⟨n,f,hf,hfx,hsub⟩ := Y.mem_nhds.mp hs
  exact ⟨_,_,hg.pull hf,mul_ne_zero (pow_ne_zero _ hx) hfx,
    fun _ hz => hsub (mul_ne_zero_iff.mp hz).2⟩

local instance (priority := low) _morphisms_top (X : PV) : TopologicalSpace X.pts := X.top
theorem Reg.continuous (h : X.Reg Y φ) : @Continuous X Y X.top Y.top φ :=
  continuous_iff_continuousAt.mpr h.tendsto


theorem RegAt.comp {x : X} {f : Y → ℂ} (k : Y.RegAt (φ x) f) (h : X.Reg Y φ) :
    X.RegAt x (f ∘ φ) := by
  obtain ⟨d,g,hx,hg⟩ := h.presents x
  obtain ⟨n,b,hb,hbx,hbf⟩ := k
  refine ⟨_,_, hg.pull hb,mul_ne_zero (pow_ne_zero _ hx) hbx,?_⟩
  rw [mul_assoc]
  exact hg.pull hbf

theorem Reg.isClosed_eq {φ' : X → Y} (h : X.Reg Y φ) (k : X.Reg Y φ') :
    X.IsClosed {x | φ x = φ' x} := by
  rw [X.isClosed_iff]
  intro x van
  change φ x = φ' x
  obtain ⟨d,g,hx,hg⟩ := h x
  obtain ⟨e,t,kx,ht⟩ := k x
  refine Y.ext fun i j => ?_
  apply mul_left_cancel₀ (mul_ne_zero hx kx)
  have hvan := van _ _ ((X.forms (d+e)).sub_mem
    (X.mul_mem (hg i) (ht j)) (X.mul_mem (hg j) (ht i))) (by
      intro z hz
      change φ z = φ' z at hz
      simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, hz]
      exact sub_eq_zero.mpr (by ac_rfl))

  rw [mul_mul_mul_comm (g x) (t x), mul_mul_mul_comm (g x) (t x)]
  exact sub_eq_zero.mp hvan
end SAV.PV
end
end

-- === END OAI.NumberTheory.ShaAV.PV.Morphisms ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Rank ===
/-! # Openness of rank conditions -/

section
noncomputable section

namespace SAV.PV

open Filter

variable (X : PV) {σ : Type*} {d : ℕ} {x : X}

theorem eventually_linearIndependent {ι : Type*} [Finite ι]
    (p : X → ι → σ → ℂ) (hp : ∀ i t, (fun x => p x i t) ∈ X.forms d)
    (h : LinearIndependent ℂ (p x)) :
    ∀ᶠ y in X.nhds x, LinearIndependent ℂ (p y) := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨t, hx⟩ := (Polar.eval_minor_test _).mp h
  have hdet := X.forms_det_mem (d := fun _ => d)
    (fun y => Matrix.of fun i j => p y j (t i)) (fun _ _ => hp _ _)
  exact (X.eventually_ne_zero hdet hx).mono fun _ hy => (Polar.eval_minor_test _).mpr ⟨t, hy⟩

/-- A polynomially moving subspace of a fixed finite-dimensional function space,
full at `x` with specialization lifts, stays full near `x`. -/
theorem eventually_submodule_eq
    (V : Submodule ℂ (σ → ℂ)) [Module.Finite ℂ V]
    (R : X → Submodule ℂ (σ → ℂ)) (le : ∀ y, R y ≤ V)
    (lift : ∀ f ∈ V, ∃ p : X → σ → ℂ,
      (∀ y, p y ∈ R y) ∧ (∀ t, (fun y => p y t) ∈ X.forms d) ∧ p x = f) :
    ∀ᶠ y in X.nhds x, R y = V := by
  let b := Module.finBasis ℂ V
  choose p hp form eval using fun i => lift (b i) (b i).property
  have li : LinearIndependent ℂ (fun i => p i x) := by
    rw [funext eval]
    exact b.linearIndependent.map' V.subtype V.ker_subtype
  refine (X.eventually_linearIndependent (fun y i => p i y) form li).mono ?_
  intro y hy
  have span : Submodule.span ℂ (Set.range (fun i => p i y)) ≤ R y :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hp i y)
  have eq := Submodule.eq_of_le_of_finrank_le (span.trans (le y))
    (by rw [finrank_span_eq_card hy, Fintype.card_fin])
  rw [eq] at span
  exact le_antisymm (le y) span

end SAV.PV
end
end

-- === END OAI.NumberTheory.ShaAV.PV.Rank ===

-- === BEGIN OAI.NumberTheory.ShaAV.AV.Act ===
/-!
# Galois action on coordinates and sections
-/

section
noncomputable section

namespace SAV
namespace PV
open OAI.NumberTheory.ShaFiniteness
open MvPolynomial hiding X

variable {X Y : PV} {g h : AutC} {F : Amb}

theorem Normalized.act {ι : Type} [LinearOrder ι] {u : ι → ℂ} (hu : Normalized u)
    (g : AutC) : Normalized (g ∘ u) := by
  obtain ⟨i,hi,hj⟩ := hu
  exact ⟨i, by simp [hi], fun j h => by simp [hj _ h]⟩

theorem Stable.lead_act (hg : X.Stable g) (x : X) :
    X.lead (X.act g x) = X.lead x := by
  apply Normalized.unique (u := X.coord (X.act g x))
  · exact ⟨X.coord_lead _, fun _ => X.coord_before _⟩
  · exact ⟨by simp [hg.coord_act], fun j h => by simp [hg.coord_act, X.coord_before _ h]⟩

private theorem prod_coord_act (hx : X.Stable g) (hy : Y.Stable g) (z : X × Y) :
    (X.prod Y).coord (X.act g z.1, Y.act g z.2) = g ∘ (X.prod Y).coord z := by
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := toLex.surjective k
  change X.coord (X.act g z.1) i * Y.coord (Y.act g z.2) j =
    g (X.coord z.1 i * Y.coord z.2 j)
  rw [map_mul]
  exact congrArg₂ (· * ·) (hx.coord_act _ i) (hy.coord_act _ j)

theorem Stable.prod (hx : X.Stable g) (hy : Y.Stable g) :
    (X.prod Y).Stable g :=
  stable_of_exists (fun z => ⟨_, prod_coord_act hx hy z⟩)
    (fun z => ⟨_, prod_coord_act hx.inv hy.inv z⟩)

theorem Stable.act_prod (hx : X.Stable g) (hy : Y.Stable g) (z : X × Y) :
    (X.prod Y).act g z = (X.act g z.1, Y.act g z.2) :=
  act_eq (prod_coord_act hx hy z)

theorem Defined.prod (hx : X.Defined F) (hy : Y.Defined F) :
    (X.prod Y).Defined F :=
  fun _ hg => (hx hg).prod (hy hg)

theorem rat_prod (X Y : PV) (F : Amb) (z : X × Y) :
    (X.prod Y).Rat F z ↔ X.Rat F z.1 ∧ Y.Rat F z.2 := by
  constructor
  · intro hz
    constructor
    · intro i
      have : X.coord z.1 i * Y.coord z.2 (Y.lead z.2) ∈ F := hz (toLex (i,Y.lead z.2))
      simpa using this
    · intro j
      have : X.coord z.1 (X.lead z.1) * Y.coord z.2 j ∈ F := hz (toLex (X.lead z.1,j))
      simpa using this
  · rintro ⟨hx,hy⟩ k
    exact F.mul_mem (hx _) (hy _)

/-- Conjugation of functions. -/
def gal (X : PV) (g : AutC) : (X → ℂ) →+* (X → ℂ) where
  toFun f x := g (f (X.act g⁻¹ x))
  map_one' := funext fun _ => map_one g
  map_mul' _ _ := funext fun _ => map_mul g _ _
  map_zero' := funext fun _ => map_zero g
  map_add' _ _ := funext fun _ => map_add g _ _

theorem gal_apply (X : PV) (g : AutC) (f : X → ℂ) (x : X) :
    X.gal g f x = g (f (X.act g⁻¹ x)) := rfl

theorem Stable.gal_act (hg : X.Stable g) (f : X → ℂ) (x : X) :
    X.gal g f (X.act g x) = g (f x) := by
  rw [gal_apply, hg.act_inv_act]

theorem Stable.gal_eq_iff (hg : X.Stable g) {f f' : X → ℂ} :
    X.gal g f = f' ↔ ∀ x, f' (X.act g x) = g (f x) := by
  constructor
  · rintro rfl
    exact hg.gal_act _
  · intro e
    funext y
    obtain ⟨x,rfl⟩ := hg.surjective y
    rw [hg.gal_act, e]

theorem gal_smul (X : PV) (g : AutC) (c : ℂ) (f : X → ℂ) :
    X.gal g (c • f) = g c • X.gal g f :=
  funext fun x => map_mul g c (f (X.act g⁻¹ x))

theorem Stable.gal_var (hg : X.Stable g) (i : X.ι) :
    X.gal g (X.var i) = X.var i :=
  hg.gal_eq_iff.mpr (fun x => hg.coord_act x i)

theorem Stable.gal_ev (hg : X.Stable g) (P : MvPolynomial X.ι ℂ) :
    X.gal g (X.ev P) = X.ev (P.map g.toRingHom) := by
  refine hg.gal_eq_iff.mpr fun x => ?_
  change aeval _ _ = g.toRingHom (aeval _ _)
  rw [aeval_eq_eval, aeval_eq_eval, map_eval]
  exact congrArg (fun v => eval v (P.map g.toRingHom)) (funext fun i => hg.coord_act x i)

theorem Stable.gal_mem (hg : X.Stable g) {d : ℕ} {f : X → ℂ} (hf : f ∈ X.forms d) :
    X.gal g f ∈ X.forms d := by
  obtain ⟨P,hP,rfl⟩ := hf
  change X.gal g (X.ev P) ∈ _
  rw [hg.gal_ev]
  exact ⟨_, IsHomogeneous.map hP _, rfl⟩

theorem Stable.gal_mul (hg : X.Stable g) (hh : X.Stable h) (f : X → ℂ) :
    X.gal (g*h) f = X.gal g (X.gal h f) := by
  refine (hg.mul hh).gal_eq_iff.mpr fun x => ?_
  rw [hg.act_mul hh, hg.gal_act, hh.gal_act]
  rfl

@[simp] theorem gal_one (X : PV) (f : X → ℂ) : X.gal 1 f = f := by
  funext x
  rw [gal_apply, inv_one, act_one]
  rfl

theorem Stable.gal_inv_gal (hg : X.Stable g) (f : X → ℂ) :
    X.gal g⁻¹ (X.gal g f) = f := by
  rw [← hg.inv.gal_mul hg, inv_mul_cancel, gal_one]

theorem Stable.gal_gal_inv (hg : X.Stable g) (f : X → ℂ) :
    X.gal g (X.gal g⁻¹ f) = f := by
  rw [← hg.gal_mul hg.inv, mul_inv_cancel, gal_one]

theorem Stable.continuous (hg : X.Stable g) :
    @Continuous X X X.top X.top (X.act g) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨d,f,hf,rfl⟩
  exact TopologicalSpace.GenerateOpen.basic _ ⟨d, _, hg.inv.gal_mem hf, by
    ext x
    change f (X.act g x) ≠ 0 ↔ X.gal g⁻¹ f x ≠ 0
    rw [gal_apply, inv_inv, map_ne_zero_iff _ (g⁻¹ : AutC).injective]⟩

def Stable.homeo (hg : X.Stable g) : @Homeomorph X X X.top X.top :=
  letI := X.top
  { toFun := X.act g
    invFun := X.act g⁻¹
    left_inv := hg.act_inv_act
    right_inv := hg.act_act_inv
    continuous_toFun := hg.continuous
    continuous_invFun := hg.inv.continuous }

theorem Stable.gal_regAt (hg : X.Stable g) {x : X} {f : X → ℂ} (hf : X.RegAt x f) :
    X.RegAt (X.act g x) (X.gal g f) := by
  obtain ⟨d,a,ha,hax,haf⟩ := hf
  refine ⟨d, _, hg.gal_mem ha, ?_, ?_⟩
  · rw [hg.gal_act]
    exact (map_ne_zero _).mpr hax
  · rw [← map_mul]
    exact hg.gal_mem haf

end PV
end SAV
end
end

-- === END OAI.NumberTheory.ShaAV.AV.Act ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Standard ===
/-!
# Standard projective embeddings of abelian varieties

This lightweight interface records the addition and multiplication polynomials
we use, including their descent and the scalar identities expressing compatibility
of the underlying rigidified line bundle isomorphisms.

The construction (`ShaAV.Line.StandardProof`) proves `AV.Standard` whenever the
embedding is full with symmetric O(1), using the theorem of the cube.
-/

section
noncomputable section

namespace SAV.AV
open OAI.NumberTheory.ShaFiniteness

variable (X : AV)

/-- Witness data; see `Standard`. -/
structure LawData where
  normer : ℤ → X → ℂ
  para : X → X → ℂ
  mulPoly : ℤ → X.ι → MvPolynomial X.ι ℂ
  addPoly : X.ι → X.ι → MvPolynomial (X.prod X).ι ℂ

/-- Properties of the chosen multiplication and addition laws. -/
structure LawData.Valid (D : LawData X) : Prop where
  normer_ne_zero (n x) : D.normer n x ≠ 0
  normer_zero (n) : D.normer n 0 = 1
  para_ne_zero (x y) : D.para x y ≠ 0
  para_zero_right (x) : D.para x 0 = 1
  para_zero_left (y) : D.para 0 y = D.normer (-1) y
  para_self (x) : D.para x x = D.normer 2 x
  normer_mul (m n : ℤ) (x) :
    D.normer (m * n) x = D.normer m (n • x) * D.normer n x ^ (m.natAbs ^ 2)
  para_zsmul (n : ℤ) (x y) :
    D.para (n • x) (n • y) * D.normer n x ^ 2 * D.normer n y ^ 2 =
      D.para x y ^ (n.natAbs ^ 2) * D.normer n (x + y) * D.normer n (x - y)
  mulPoly_homogeneous (n i) : (D.mulPoly n i).IsHomogeneous (n.natAbs ^ 2)
  mulPoly_eval (n x i) :
    (D.mulPoly n i).eval (X.coord x) = D.normer n x * X.coord (n • x) i
  addPoly_homogeneous (i j) : (D.addPoly i j).IsHomogeneous 2
  addPoly_eval (x y i j) :
    (D.addPoly i j).eval ((X.prod X).coord (x, y)) =
      D.para x y * X.coord (x + y) i * X.coord (x - y) j
  normer_act (g : AutC) (hg : X.Stable g) (n x) :
    D.normer n (X.act g x) = g (D.normer n x)
  para_act (g : AutC) (hg : X.Stable g) (x y) :
    D.para (X.act g x) (X.act g y) = g (D.para x y)
  mulPoly_map (g : AutC) (hg : X.Stable g) (n i) :
    (D.mulPoly n i).map g.toRingHom = D.mulPoly n i
  addPoly_map (g : AutC) (hg : X.Stable g) (i j) :
    (D.addPoly i j).map g.toRingHom = D.addPoly i j

/-- The projective section ring is saturated in all nonnegative degrees, and
we have rigidified multiplication and addition laws over fields of definition.
In particular O(1) is symmetric. -/
class Standard : Prop where
  full : X.Full
  exists_laws : ∃ D : LawData X, D.Valid X

private def laws : LawData X :=
  have : Nonempty (LawData X) := ⟨⟨0, 0, 0, 0⟩⟩
  Classical.epsilon (LawData.Valid X)

/-- Scalar in O_x(n²) / O_{nx}(1), normalized to 1 at 0.
Multiplying coordinates of nx by this gives forms in x. -/
def normer : ℤ → X → ℂ := (laws X).normer

/-- Scalar in O_x(2) O_y(2) / (O_{x+y}(1) O_{x-y}(1)), normalized to 1 at (0,0).
Multiplying products of coordinates of x+y, x-y by this gives forms in (x,y). -/
def para : X → X → ℂ := (laws X).para

/-- Multiplication polynomials, degree n². -/
def mulPoly : ℤ → X.ι → MvPolynomial X.ι ℂ := (laws X).mulPoly

/-- Duplication polynomials. -/
def dup : X.ι → MvPolynomial X.ι ℂ := X.mulPoly 2

/-- Addition polynomials for (x+y,x-y), degree 2 on Segre coordinates.
First index for output x+y, second for x-y. -/
def addPoly : X.ι → X.ι → MvPolynomial (X.prod X).ι ℂ := (laws X).addPoly

variable [X.Standard]

theorem full : X.Full := Standard.full

private theorem spec : (laws X).Valid X :=
  Classical.epsilon_spec (Standard.exists_laws (X := X))

@[simp]
theorem normer_ne_zero (n : ℤ) (x : X) : X.normer n x ≠ 0 :=
  (spec X).normer_ne_zero n x

@[simp]
theorem normer_zero (n : ℤ) : X.normer n 0 = 1 :=
  (spec X).normer_zero n

@[simp]
theorem para_ne_zero (x y : X) : X.para x y ≠ 0 :=
  (spec X).para_ne_zero x y

@[simp]
theorem para_zero_right (x : X) : X.para x 0 = 1 :=
  (spec X).para_zero_right x

theorem para_zero_zero : X.para 0 0 = 1 :=
  X.para_zero_right _

theorem para_zero_left (y : X) : X.para 0 y = X.normer (-1) y :=
  (spec X).para_zero_left y

theorem para_self (x : X) : X.para x x = X.normer 2 x :=
  (spec X).para_self x

theorem normer_mul (m n : ℤ) (x : X) :
    X.normer (m * n) x = X.normer m (n • x) * X.normer n x ^ (m.natAbs ^ 2) :=
  (spec X).normer_mul m n x

theorem para_zsmul (n : ℤ) (x y : X) :
    X.para (n • x) (n • y) * X.normer n x ^ 2 * X.normer n y ^ 2 =
      X.para x y ^ (n.natAbs ^ 2) * X.normer n (x + y) * X.normer n (x - y) :=
  (spec X).para_zsmul n x y

theorem mulPoly_homogeneous (n : ℤ) (i : X.ι) :
    (X.mulPoly n i).IsHomogeneous (n.natAbs ^ 2) :=
  (spec X).mulPoly_homogeneous n i

theorem mulPoly_eval (n : ℤ) (x : X) (i : X.ι) :
    (X.mulPoly n i).eval (X.coord x) = X.normer n x * X.coord (n • x) i :=
  (spec X).mulPoly_eval n x i

theorem dup_homogeneous (i : X.ι) : (X.dup i).IsHomogeneous 4 :=
  X.mulPoly_homogeneous 2 i

theorem dup_eval (x : X) (i : X.ι) :
    (X.dup i).eval (X.coord x) = X.normer 2 x * X.coord ((2 : ℕ) • x) i := by
  simpa only [dup, two_smul] using X.mulPoly_eval 2 x i

theorem addPoly_homogeneous (i j : X.ι) :
    (X.addPoly i j).IsHomogeneous 2 :=
  (spec X).addPoly_homogeneous i j

theorem addPoly_eval (x y : X) (i j : X.ι) :
    (X.addPoly i j).eval ((X.prod X).coord (x, y)) =
      X.para x y * X.coord (x + y) i * X.coord (x - y) j :=
  (spec X).addPoly_eval x y i j

private theorem form_of_poly (Y : PV) {d : ℕ} {f : Y → ℂ} {p : MvPolynomial Y.ι ℂ}
    (hp : p.IsHomogeneous d) (hf : ∀ y, p.eval (Y.coord y) = f y) :
    f ∈ Y.forms d := by
  refine ⟨p, hp, funext fun y => ?_⟩
  change MvPolynomial.aeval (Y.coord y) p = _
  simpa only [MvPolynomial.aeval_eq_eval] using hf y

theorem normer_mem (n : ℤ) (i : X.ι) :
    (fun x => X.normer n x * X.coord (n • x) i) ∈ X.forms (n.natAbs ^ 2) :=
  form_of_poly X (X.mulPoly_homogeneous n i) (fun x => X.mulPoly_eval n x i)

theorem para_mem (i j : X.ι) :
    (fun p : X.prod X =>
      X.para p.1 p.2 * X.coord (p.1 + p.2) i * X.coord (p.1 - p.2) j)
      ∈ (X.prod X).forms 2 :=
  form_of_poly _ (X.addPoly_homogeneous i j) (fun p => X.addPoly_eval p.1 p.2 i j)

variable {X} {g : AutC}

theorem Stable.normer_act (hg : X.Stable g) (n : ℤ) (x : X) :
    X.normer n (X.act g x) = g (X.normer n x) :=
  (spec X).normer_act g hg n x

theorem Stable.para_act (hg : X.Stable g) (x y : X) :
    X.para (X.act g x) (X.act g y) = g (X.para x y) :=
  (spec X).para_act g hg x y

theorem Stable.mulPoly_map (hg : X.Stable g) (n : ℤ) (i : X.ι) :
    (X.mulPoly n i).map g.toRingHom = X.mulPoly n i :=
  (spec X).mulPoly_map g hg n i

theorem Stable.dup_map (hg : X.Stable g) (i : X.ι) :
    (X.dup i).map g.toRingHom = X.dup i :=
  hg.mulPoly_map 2 i

theorem Stable.addPoly_map (hg : X.Stable g) (i j : X.ι) :
    (X.addPoly i j).map g.toRingHom = X.addPoly i j :=
  (spec X).addPoly_map g hg i j

variable {F : Amb} {x y : X}

theorem Defined.normer_mem (h : X.Defined F) (n : ℤ) (hx : X.Rat F x) :
    X.normer n x ∈ F :=
  mem_iff_fixed.mpr fun _ hg => by rw [← (h hg).normer_act, hx.act hg]

theorem Defined.para_mem (h : X.Defined F) (hx : X.Rat F x) (hy : X.Rat F y) :
    X.para x y ∈ F :=
  mem_iff_fixed.mpr fun _ hg => by rw [← (h hg).para_act, hx.act hg, hy.act hg]

theorem Defined.mulPoly_coeff_mem (h : X.Defined F) (n : ℤ) (i : X.ι) (d) :
    (X.mulPoly n i).coeff d ∈ F := by
  refine mem_iff_fixed.mpr fun g hg => ?_
  change g.toRingHom _ = _
  rw [← MvPolynomial.coeff_map, (h hg).mulPoly_map]

theorem Defined.dup_coeff_mem (h : X.Defined F) (i : X.ι) (d) :
    (X.dup i).coeff d ∈ F :=
  h.mulPoly_coeff_mem 2 i d

theorem Defined.addPoly_coeff_mem (h : X.Defined F) (i j : X.ι) (d) :
    (X.addPoly i j).coeff d ∈ F := by
  refine mem_iff_fixed.mpr fun g hg => ?_
  change g.toRingHom _ = _
  rw [← MvPolynomial.coeff_map, (h hg).addPoly_map]

end SAV.AV
end
end

-- === END OAI.NumberTheory.ShaAV.Line.Standard ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Sections ===
/-!
# Sections and the Picard group
-/

section
noncomputable section

namespace SAV.PV
open Filter

variable {X : PV} {L M : X.Line} {x : X} {f g : X → ℂ}

namespace Line

namespace RegAt

theorem one (X : PV) (x : X) : (1 : X.Line).RegAt x 1 :=
  regAt_one.mpr (PV.RegAt.one ..)

theorem const (X : PV) (x : X) (c : ℂ) : (1 : X.Line).RegAt x (fun _ => c) :=
  regAt_one.mpr (PV.RegAt.const ..)

theorem scalar_mul (hf : X.RegAt x f) (hg : L.RegAt x g) : L.RegAt x (f * g) := by
  simpa only [one_mul] using (regAt_one.mpr hf).mul hg

theorem smul (hf : L.RegAt x f) (c : ℂ) : L.RegAt x (c • f) :=
  scalar_mul (f := fun _ => c) (PV.RegAt.const ..) hf

theorem neg (hf : L.RegAt x f) : L.RegAt x (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1)

theorem sub (hf : L.RegAt x f) (hg : L.RegAt x g) : L.RegAt x (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem div (hf : L.RegAt x f) (hg : M.RegAt x g) (hne : g x ≠ 0) :
    (L / M).RegAt x (f / g) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hf.mul (hg.inv hne)

theorem pow (hf : L.RegAt x f) (n : ℕ) : (L ^ n).RegAt x (f ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one X x
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hf

theorem sum {ι : Type*} {s : Finset ι} {t : ι → X → ℂ}
    (h : ∀ i ∈ s, L.RegAt x (t i)) : L.RegAt x (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero L x
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem prod {ι : Type*} {s : Finset ι} {A : ι → X.Line} {t : ι → X → ℂ}
    (h : ∀ i ∈ s, (A i).RegAt x (t i)) :
    (∏ i ∈ s, A i).RegAt x (∏ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact one X x
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem mul_iff (hg : M.RegAt x g) (hne : g x ≠ 0) :
    (L * M).RegAt x (f * g) ↔ L.RegAt x f := by
  refine ⟨fun h => ?_, fun h => h.mul hg⟩
  have h' := h.div hg hne
  rw [mul_div_cancel_right] at h'
  exact h'.congr ((hg.nz hne).mono fun _ hy => mul_div_cancel_right₀ _ hy)

theorem div_iff (hg : M.RegAt x g) (hne : g x ≠ 0) :
    (L / M).RegAt x (f / g) ↔ L.RegAt x f := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact (hg.inv hne).mul_iff (inv_ne_zero hne)

/-- Local trivialization test for sections. -/
theorem test (hg : L.RegAt x g) (hne : g x ≠ 0) :
    L.RegAt x f ↔ X.RegAt x (f / g) := by
  rw [← hg.div_iff hne, div_self', regAt_one]

end RegAt

/-- Global sections in pointwise bases. -/
def Γ (L : X.Line) : Submodule ℂ (X → ℂ) :=
  { carrier := {f | ∀ x, L.RegAt x f}
    zero_mem' := fun x => RegAt.zero L x, add_mem' := fun hf hg x => (hf x).add (hg x)
    smul_mem' := fun c _ hf x => (hf x).smul c }

theorem mem_Γ : f ∈ L.Γ ↔ ∀ x, L.RegAt x f := Iff.rfl

theorem one_mem (X : PV) : 1 ∈ (1 : X.Line).Γ :=
  fun x => RegAt.one X x

theorem const_mem (X : PV) (c : ℂ) : (fun _ => c) ∈ (1 : X.Line).Γ :=
  fun x => RegAt.const X x c

theorem mul_mem (hf : f ∈ L.Γ) (hg : g ∈ M.Γ) :
    f * g ∈ (L * M).Γ := fun x => (hf x).mul (hg x)

theorem pow_mem (hf : f ∈ L.Γ) (n : ℕ) :
    f ^ n ∈ (L ^ n).Γ := fun x => (hf x).pow n

theorem prod_mem {ι : Type*} {s : Finset ι} {A : ι → X.Line} {t : ι → X → ℂ}
    (h : ∀ i ∈ s, t i ∈ (A i).Γ) :
    (∏ i ∈ s, t i) ∈ (∏ i ∈ s, A i).Γ :=
  fun x => RegAt.prod (fun i hi => h i hi x)

theorem inv_mem (hf : f ∈ L.Γ) (hne : ∀ x, f x ≠ 0) :
    f⁻¹ ∈ (L⁻¹).Γ := fun x => (hf x).inv (hne x)

theorem div_mem (hf : f ∈ L.Γ) (hg : g ∈ M.Γ) (hne : ∀ x, g x ≠ 0) :
    f / g ∈ (L / M).Γ := fun x => (hf x).div (hg x) (hne x)

theorem isOpen_support (hf : f ∈ L.Γ) : X.IsOpen (Function.support f) := by
  letI := X.top
  exact isOpen_iff_mem_nhds.mpr (fun x hx => (hf x).nz hx)

theorem isClosed_eq_zero (hf : f ∈ L.Γ) : X.IsClosed {x | f x = 0} :=
  letI := X.top
  ⟨isOpen_support hf⟩

theorem eq_zero_of_dense (hf : f ∈ L.Γ) {s : Set X} (hs : X.Dense s)
    (h : ∀ x ∈ s, f x = 0) : f = 0 := by
  letI := X.top
  have : X.closure s ⊆ {x | f x = 0} :=
    (isClosed_eq_zero hf).closure_subset_iff.mpr (fun x hx => h x hx)
  exact funext fun x => this (hs x)

theorem eq_of_dense (hf : f ∈ L.Γ) (hg : g ∈ L.Γ) {s : Set X} (hs : X.Dense s)
    (h : ∀ x ∈ s, f x = g x) : f = g :=
  sub_eq_zero.mp (eq_zero_of_dense (L.Γ.sub_mem hf hg) hs
    (fun x hx => sub_eq_zero.mpr (h x hx)))

theorem dense_support (hX : X.Irred) (hf : f ∈ L.Γ) (hne : f ≠ 0) :
    X.Dense (Function.support f) := by
  letI := X.top
  haveI : IrreducibleSpace X := hX
  exact (isOpen_support hf).dense (Function.support_nonempty_iff.mpr hne)

theorem mul_ne_zero_of_mem (hX : X.Irred) (hf : f ∈ L.Γ) (hg : g ∈ M.Γ)
    (hne : f ≠ 0) (hne' : g ≠ 0) : f * g ≠ 0 := by
  intro h
  apply hne'
  exact eq_zero_of_dense hg (dense_support hX hf hne)
    (fun x hx => (mul_eq_zero.mp (congrFun h x)).resolve_left hx)

/-- A nowhere-vanishing section (line trivialization). -/
structure Unit (L : X.Line) (f : X → ℂ) : Prop where
  mem : f ∈ L.Γ
  ne (x : X) : f x ≠ 0

namespace Unit

theorem regAt (hf : L.Unit f) (x : X) : L.RegAt x f :=
  hf.mem x

theorem one (X : PV) : (1 : X.Line).Unit 1 :=
  ⟨one_mem X, fun _ => one_ne_zero⟩

theorem smul (hf : L.Unit f) {c : ℂ} (hc : c ≠ 0) : L.Unit (c • f) :=
  ⟨L.Γ.smul_mem _ hf.mem, fun x => mul_ne_zero hc (hf.ne x)⟩

theorem mul (hf : L.Unit f) (hg : M.Unit g) : (L * M).Unit (f * g) :=
  ⟨mul_mem hf.mem hg.mem, fun x => mul_ne_zero (hf.ne x) (hg.ne x)⟩

theorem inv (hf : L.Unit f) : (L⁻¹).Unit f⁻¹ :=
  ⟨inv_mem hf.mem hf.ne, fun x => inv_ne_zero (hf.ne x)⟩

theorem div (hf : L.Unit f) (hg : M.Unit g) : (L / M).Unit (f / g) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hf.mul hg.inv

theorem pow (hf : L.Unit f) (n : ℕ) : (L ^ n).Unit (f ^ n) :=
  ⟨pow_mem hf.mem n, fun x => pow_ne_zero n (hf.ne x)⟩

theorem zpow (hf : L.Unit f) (n : ℤ) : (L ^ n).Unit (f ^ n) := by
  cases n with
  | ofNat n => simpa using hf.pow n
  | negSucc n => rw [zpow_negSucc, zpow_negSucc]; exact (hf.pow _).inv

theorem cast (hf : L.Unit f) (h : L = M) : M.Unit f :=
  h ▸ hf

theorem mul_mem_iff (hg : M.Unit g) : f * g ∈ (L * M).Γ ↔ f ∈ L.Γ :=
  forall_congr' (fun x => (hg.regAt x).mul_iff (hg.ne x))

theorem map_iff (hf : (L / M).Unit f) : f * g ∈ L.Γ ↔ g ∈ M.Γ := by
  simpa only [mul_comm g f, mul_div_cancel] using
    (hf.mul_mem_iff (L := M) (f := g))

theorem map (hf : (L / M).Unit f) (hg : g ∈ M.Γ) : f * g ∈ L.Γ :=
  hf.map_iff.mpr hg

end Unit

end Line

private def trivialLines (X : PV) : Subgroup X.Line where
  carrier := {L | ∃ f, L.Unit f}
  one_mem' := ⟨1, Line.Unit.one X⟩
  mul_mem' := by rintro L M ⟨f, hf⟩ ⟨g, hg⟩; exact ⟨_, hf.mul hg⟩
  inv_mem' := by rintro L ⟨f, hf⟩; exact ⟨_, hf.inv⟩

/-- Line bundles modulo isomorphism. -/
def Pic (X : PV) : Type := X.Line ⧸ trivialLines X

instance : CommGroup X.Pic := inferInstanceAs (CommGroup (X.Line ⧸ trivialLines X))

/-- Line class. -/
def cls (X : PV) : X.Line →* X.Pic := QuotientGroup.mk' (trivialLines X)

theorem cls_eq_one_iff : X.cls L = 1 ↔ ∃ f, L.Unit f :=
  QuotientGroup.eq_one_iff (N := trivialLines X) L

theorem cls_eq_iff : X.cls L = X.cls M ↔ ∃ f, (L / M).Unit f := by
  rw [← cls_eq_one_iff, map_div, div_eq_one]

theorem cls_surjective (X : PV) : Function.Surjective X.cls :=
  QuotientGroup.mk'_surjective (trivialLines X)

theorem Line.Unit.cls_eq_one (hf : L.Unit f) : X.cls L = 1 :=
  cls_eq_one_iff.mpr ⟨_, hf⟩

theorem Line.Unit.cls_eq (hf : (L / M).Unit f) : X.cls L = X.cls M :=
  cls_eq_iff.mpr ⟨_, hf⟩

theorem Line.exists_unit (h : X.cls L = 1) (x : X) :
    ∃ f, L.Unit f ∧ f x = 1 := by
  obtain ⟨f, hf⟩ := cls_eq_one_iff.mp h
  exact ⟨_, hf.smul (inv_ne_zero (hf.ne x)), inv_mul_cancel₀ (hf.ne x)⟩

end SAV.PV
end
end

-- === END OAI.NumberTheory.ShaAV.Line.Sections ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.KernelTest ===
/-!
# The linear kernel test

A specialization of `detect`. Unknowns are tuples of functions `v i` on a set `X`, lying
in a fixed finite-dimensional space `S`. The equations are pointwise proportionality
to a prescribed tuple `t`; we also have some test points `a` where the values are given.

In the application, `X` is a projective variety, `S` is a space of forms, and `t` is a
tuple of sections of the same degree twisted by an inverse line bundle. Solutions
correspond to sections of the line bundle if the tuple has no basepoints.
-/

section
noncomputable section

open Filter Module

namespace SAV.PV.KernelTest

variable {X ι : Type} {S : Submodule ℂ (X → ℂ)}

/-- `v` is pointwise proportional to `t` (assuming `t` is basepoint free). -/
def PropTo (t : ι → X → ℂ) (v : ι → S) : Prop :=
  ∀ i j x, t i x * (v j : X → ℂ) x = t j x * (v i : X → ℂ) x

/-- The homogeneous system. -/
def Homogeneous (a : Set X) (t : ι → X → ℂ) (v : ι → S) : Prop :=
  PropTo t v ∧ ∀ i x, x ∈ a → (v i : X → ℂ) x = 0

lemma propTo_of_mul {t : ι → X → ℂ} {v : ι → S} (f : X → ℂ)
    (hv : ∀ i, t i * f = (v i : X → ℂ)) :
    PropTo t v := by
  intro i j x
  rw [← hv, ← hv, Pi.mul_apply, Pi.mul_apply, mul_left_comm]

lemma PropTo.exists_mul {t : ι → X → ℂ} {v : ι → S}
    (h : PropTo t v) (ht : ∀ x, ∃ i, t i x ≠ 0) :
    ∃ f : X → ℂ, ∀ i, t i * f = (v i : X → ℂ) := by
  choose j hj using ht
  refine ⟨fun x => (v (j x) : X → ℂ) x / t (j x) x, fun i => funext fun x => ?_⟩
  rw [Pi.mul_apply, ← mul_div_assoc, h, mul_comm, mul_div_cancel_right₀ _ (hj x)]

private def read (i : ι) (x : X) : Dual ℂ (ι → S) :=
  LinearMap.proj x ∘ₗ S.subtype ∘ₗ LinearMap.proj i

private def equation (t : ι → X → ℂ) (i j k : ι) (x : X) : Dual ℂ (ι → S) :=
  (t i x / t k x) • read j x - (t j x / t k x) • read i x

private lemma equation_apply (t : ι → X → ℂ) (i j k : ι) (x : X) (v : ι → S) :
    equation t i j k x v =
      (t i x * (v j : X → ℂ) x - t j x * (v i : X → ℂ) x) / t k x := by
  rw [sub_div, mul_div_right_comm, mul_div_right_comm (t j x)]
  rfl

/-- If the homogeneous kernel is trivial at `b`, then it is trivial nearby, and
solutions `u` vary regularly as soon as their test values do. The only regularity
required of `t` is pointwise regularity of ratios. -/
lemma detect_proportional {Y : PV} {b : Y} [Finite ι] [FiniteDimensional ℂ S]
    (t : Y → ι → X → ℂ)
    (ht : ∀ x, ∃ k, t b k x ≠ 0)
    (htr : ∀ i k x, t b k x ≠ 0 → Y.RegAt b (fun y => t y i x / t y k x))
    (a : Set X) (h : ∀ v : ι → S, Homogeneous a (t b) v → v = 0)
    (u : Y → ι → S) (hu : ∀ y, PropTo (t y) (u y))
    (hur : ∀ i x, x ∈ a → Y.RegAt b (fun y => (u y i : X → ℂ) x)) :
    (∀ᶠ y in Y.nhds b, ∀ v : ι → S, Homogeneous a (t y) v → v = 0) ∧
    ∃ (κ : Type) (B : Basis κ ℂ (ι → S)), ∀ j, Y.RegAt b (fun y => B.repr (u y) j) := by
  refine detect b (fun y => Homogeneous a (t y)) u ?_
  intro v hv
  apply h
  constructor
  · intro i j x
    obtain ⟨k, hk⟩ := ht x
    have van (y) (c : ι → S) (hc : PropTo (t y) c) : equation (t y) i j k x c = 0 := by
      rw [equation_apply, hc, sub_self, zero_div]
    have hzero : equation (t b) i j k x v = 0 := by
      refine hv (fun y => equation (t y) i j k x) ?_ (fun y c hc => van y c hc.1) ?_
      · exact fun c => ((htr i k x hk).mul (RegAt.const _)).sub
          ((htr j k x hk).mul (RegAt.const _))
      · simp only [fun y => van y (u y) (hu y)]
        exact RegAt.zero
    rw [equation_apply, div_eq_zero_iff] at hzero
    exact sub_eq_zero.mp (hzero.resolve_right hk)
  · intro i x hx
    exact hv (fun _ => read i x) (fun _ => RegAt.const _) (fun _ _ hc => hc.2 i x hx) (hur i x hx)

end SAV.PV.KernelTest
end
end

-- === END OAI.NumberTheory.ShaAV.Line.KernelTest ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Compact ===
/-! # Noetherian property and consequences -/

section
noncomputable section

namespace SAV.PV

open TopologicalSpace

local instance (priority := low) _compact_top (X : PV) : TopologicalSpace X.pts := X.top

variable (X : PV)

theorem noetherian : NoetherianSpace X := by
  let I (U : Opens X) : Ideal (MvPolynomial X.ι ℂ) :=
    ⨅ x ∉ U, RingHom.ker (MvPolynomial.eval (X.coord x))
  have mem {U : Opens X} {p} : p ∈ I U ↔ ∀ x ∉ U, X.ev p x = 0 := by
    simp only [I, Ideal.mem_iInf, RingHom.mem_ker, ev_apply]
  have le (U V : Opens X) : I U ≤ I V ↔ U ≤ V := by
    constructor
    · intro h x hx
      by_contra hn
      obtain ⟨d,f,hf,hnz,hsub⟩ := X.mem_nhds.mp (U.isOpen.mem_nhds hx)
      obtain ⟨p,-,rfl⟩ := X.mem_forms.mp hf
      exact hnz (mem.mp (h (mem.mpr (fun _ hy => not_not.mp fun nz => hy (hsub nz)))) _ hn)
    · intro h p hp
      exact mem.mpr fun _ hx => mem.mp hp _ (mt (@h _) hx)
  exact StrictMono.wellFoundedGT (f := I) (by
    intro U V h
    rwa [lt_iff_le_not_ge, le, le, ← lt_iff_le_not_ge])

theorem t1Space : T1Space X :=
  ⟨fun x => (Reg.id X).isClosed_eq (Reg.const X X x)⟩

variable {X} {Y : PV} {φ : X → Y}

theorem Presents.isOpen_support {d : ℕ} {g : X → ℂ} (h : X.Presents Y φ d g) :
    X.IsOpen (Function.support g) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  refine X.mem_nhds.mpr ⟨_,_, h (Y.lead (φ x)), ?_, ?_⟩
  · simpa [var] using hx
  · exact fun _ hy => (mul_ne_zero_iff.mp hy).1

/-- All presentations needed to define the map can be taken in a single positive degree. -/
theorem Reg.uniform (h : X.Reg Y φ) :
    ∃ d > 0, ∀ x, ∃ g, g x ≠ 0 ∧ X.Presents Y φ d g := by
  haveI := X.noetherian
  let U (d : ℕ) := {x | ∃ g, g x ≠ 0 ∧ X.Presents Y φ d g}
  have ho (d : ℕ) : X.IsOpen (U d) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨g,hx,hg⟩
    exact Filter.mem_of_superset (hg.isOpen_support.mem_nhds hx) fun _ hy => ⟨g,hy,hg⟩

  have mono : Monotone U := by
    apply monotone_nat_of_le_succ
    rintro d x ⟨g,hx,hg⟩
    refine ⟨g * X.var (X.lead x), by simpa [var] using hx, fun j => ?_⟩
    rw [mul_right_comm]
    exact X.mul_mem (hg j) (X.var_mem _)
  obtain ⟨d,hd⟩ := isCompact_univ.elim_directed_cover U ho
    (fun x _ => Set.mem_iUnion.mpr (h.presents x)) mono.directed_le
  exact ⟨d+1,d.succ_pos,fun x => mono (Nat.le_succ _) (hd (Set.mem_univ x))⟩

end SAV.PV
end
end

-- === END OAI.NumberTheory.ShaAV.PV.Compact ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.ProdMap ===
/-! # Morphisms into products -/

section
noncomputable section

namespace SAV.PV

variable (X Y : PV)

theorem reg_fst : (X.prod Y).Reg X Prod.fst := by
  intro z
  refine ⟨1,Y.var (Y.lead z.2) ∘ Prod.snd, ?_, fun i => ?_⟩
  · simp [var]
  · rw [mul_comm]; exact (X.prod Y).var_mem (toLex (i,Y.lead z.2))

theorem reg_snd : (X.prod Y).Reg Y Prod.snd := by
  intro z
  refine ⟨1,X.var (X.lead z.1) ∘ Prod.fst, ?_, fun i => ?_⟩
  · simp [var]
  · exact (X.prod Y).var_mem (toLex (X.lead z.1,i))

variable {X Y} {Z : PV}

theorem Reg.pair {φ : Z → X} {ψ : Z → Y} (h : Z.Reg X φ) (k : Z.Reg Y ψ) :
    Z.Reg (X.prod Y) (fun z => (φ z, ψ z)) := by
  intro z
  obtain ⟨d,g,hx,hg⟩ := h z
  obtain ⟨e,t,kx,ht⟩ := k z
  refine ⟨d+e,g*t,mul_ne_zero hx kx,fun ij => ?_⟩
  change g * t * ((X.var (ofLex ij).1 ∘ φ) * (Y.var (ofLex ij).2 ∘ ψ)) ∈ _
  rw [mul_mul_mul_comm]
  exact Z.mul_mem (hg _) (ht _)


theorem Reg.fst {φ : Z → X.prod Y} (h : Z.Reg (X.prod Y) φ) :
    Z.Reg X (fun z => (φ z).1) :=
  (X.reg_fst Y).comp h

theorem Reg.snd {φ : Z → X.prod Y} (h : Z.Reg (X.prod Y) φ) :
    Z.Reg Y (fun z => (φ z).2) :=
  (X.reg_snd Y).comp h

theorem Reg.isClosed_graph {φ : X → Y} (h : X.Reg Y φ) :
    (X.prod Y).IsClosed {z | φ z.1 = z.2} :=
  (h.comp (X.reg_fst Y)).isClosed_eq (X.reg_snd Y)
end SAV.PV
end
end

-- === END OAI.NumberTheory.ShaAV.PV.ProdMap ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Sub ===
/-! # Projective subspaces -/

section
noncomputable section

namespace SAV.PV

variable (X : PV) {s : Set X}

/-- Closed subspace. -/
abbrev sub (h : X.IsClosed s) : PV where
  pts := s
  ι := X.ι
  coord x := X.coord x
  coord_injective := X.coord_injective.comp Subtype.val_injective
  normalized x := X.normalized x
  cut := by
    intro u hu hv
    obtain ⟨x,rfl⟩ := X.cut hu fun d p hp h0 => hv d p hp fun y => h0 y
    refine ⟨⟨x,?_⟩,rfl⟩
    refine X.isClosed_iff.mp h x fun d f hf h0 => ?_
    obtain ⟨p,hp,rfl⟩ := X.mem_forms.mp hf
    simp only [ev_apply] at h0 ⊢
    exact hv d p hp fun y => h0 y y.2

theorem reg_val (h : X.IsClosed s) : (X.sub h).Reg X Subtype.val := by
  intro x
  refine ⟨1,1,one_ne_zero,fun i => ?_⟩
  rw [one_mul]
  exact (X.sub h).var_mem i

theorem Reg.subtype_mk {X Y : PV} {s : Set Y} {φ : X → Y}
    (r : X.Reg Y φ) (h : Y.IsClosed s) (mem : ∀ x, φ x ∈ s) :
    X.Reg (Y.sub h) (fun x => ⟨φ x, mem x⟩) := r


open Filter Topology

theorem sub_embedding (h : X.IsClosed s) :
    @IsEmbedding _ _ (X.sub h).top X.top Subtype.val := by
  letI := X.top
  letI : TopologicalSpace s := (X.sub h).top
  refine ⟨isInducing_iff_nhds.mpr (fun x => le_antisymm
    (tendsto_iff_comap.mp ((X.reg_val h).tendsto x)) ?_), Subtype.val_injective⟩
  intro t hmem
  obtain ⟨d,f,hf,hx,hsub⟩ := (X.sub h).mem_nhds.mp hmem
  obtain ⟨p,hp,rfl⟩ := (X.sub h).mem_forms.mp hf
  have e (y : s) : (X.sub h).ev p y = X.ev p y := by rw [ev_apply, ev_apply]
  rw [e] at hx
  exact mem_comap.mpr ⟨_,
    (X.isOpen_support (X.ev_mem hp)).mem_nhds hx,
    fun y hy => hsub (by rwa [Function.mem_support, e])⟩

theorem sub_top (h : X.IsClosed s) :
    (X.sub h).top = TopologicalSpace.induced Subtype.val X.top := by
  letI := X.top
  letI : TopologicalSpace s := (X.sub h).top
  exact (X.sub_embedding h).eq_induced

theorem irred_sub (h : X.IsClosed s) :
    (X.sub h).Irred ↔ @IsIrreducible _ X.top s := by
  unfold Irred
  rw [X.sub_top h]
  exact (@isIrreducible_iff_irreducibleSpace _ X.top s).symm
end SAV.PV
end
end

-- === END OAI.NumberTheory.ShaAV.PV.Sub ===

-- === BEGIN OAI.NumberTheory.ShaAV.AV.Poly ===
/-!
# Galois-equivariant polynomial representatives

For each degree we fix a section of the evaluation map, i.e. a choice of
homogeneous polynomial representative of each form on a PV. This choice
is linear and commutes with all ambient automorphisms preserving the PV.
Indeed, we can insist that coefficients at certain pivot monomials vanish.
-/

section
noncomputable section
namespace SAV.PV
open OAI.NumberTheory.ShaFiniteness
open MvPolynomial hiding X

/-- Homogeneous vanishing polynomials of a given degree. -/
def equationsAt (X : PV) (d : ℕ) : Submodule ℂ (MvPolynomial X.ι ℂ) :=
  homogeneousSubmodule X.ι ℂ d ⊓ LinearMap.ker X.ev.toLinearMap

theorem mem_equationsAt {X : PV} {d : ℕ} {P : MvPolynomial X.ι ℂ} :
    P ∈ X.equationsAt d ↔ P.IsHomogeneous d ∧ X.ev P = 0 := Iff.rfl

instance (X : PV) (d : ℕ) : Module.Finite ℂ (X.equationsAt d) :=
  by
    have : Module.Finite ℂ (homogeneousSubmodule X.ι ℂ d) := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
    exact Submodule.finiteDimensional_of_le inf_le_left

variable (X : PV) (d : ℕ)

private theorem exists_slice :
    ∃ s : Set (X.ι →₀ ℕ), ∀ f ∈ X.forms d,
      ∃! P : MvPolynomial X.ι ℂ, P.IsHomogeneous d ∧ X.ev P = f ∧ ∀ i ∈ s, P.coeff i = 0 := by
  obtain ⟨p,e,he⟩ := exists_pivots
    (fun i => (lcoeff ℂ i).comp (X.equationsAt d).subtype)
    (fun Q hQ => Subtype.ext (MvPolynomial.ext _ _ fun i => (hQ i)))
  change ∀ Q i, e Q i = Q.val.coeff (p i) at he
  refine ⟨Set.range p, ?_⟩
  rintro _ ⟨R,hR,rfl⟩
  change R.IsHomogeneous d at hR
  let Q := e.symm (fun i => R.coeff (p i))
  have hQ := mem_equationsAt.mp Q.prop
  refine ⟨R - Q.val, ⟨hR.sub hQ.1, ?_, ?_⟩, ?_⟩
  · rw [map_sub, hQ.2, sub_zero]; rfl
  · rintro _ ⟨i,rfl⟩
    simp [coeff_sub, ← he, Q]
  · rintro P ⟨hP,hPR,hp⟩
    change X.ev P = X.ev R at hPR
    rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
    let U : X.equationsAt d :=
      ⟨R-P, mem_equationsAt.mpr ⟨hR.sub hP, by rw [map_sub, hPR, sub_self]⟩⟩
    apply congrArg Subtype.val (show Q = U from ?_)
    apply e.injective
    funext i
    rw [he U]
    simp [Q, U, hp _ (Set.mem_range_self i)]

open Classical in
/-- A choice of polynomial representative. Defined by zero on inputs that are not forms. -/
def poly (f : X → ℂ) : MvPolynomial X.ι ℂ :=
  if hf : f ∈ X.forms d then ((exists_slice X d).choose_spec f hf).choose else 0

variable {X d} {f f' : X → ℂ}

private theorem poly_spec (hf : f ∈ X.forms d) :
    (X.poly d f).IsHomogeneous d ∧ X.ev (X.poly d f) = f ∧
    ∀ i ∈ (exists_slice X d).choose, (X.poly d f).coeff i = 0 := by
  rw [poly, dif_pos hf]
  exact ((exists_slice X d).choose_spec f hf).choose_spec.1

private theorem poly_unique (hf : f ∈ X.forms d) (P : MvPolynomial X.ι ℂ)
    (hp : P.IsHomogeneous d) (he : X.ev P = f)
    (hz : ∀ i ∈ (exists_slice X d).choose, P.coeff i = 0) : X.poly d f = P :=
  ((exists_slice X d).choose_spec f hf).unique (poly_spec hf) ⟨hp,he,hz⟩

theorem poly_homogeneous (X : PV) (d : ℕ) (f : X → ℂ) : (X.poly d f).IsHomogeneous d := by
  by_cases hf : f ∈ X.forms d
  · exact (poly_spec hf).1
  · rw [poly, dif_neg hf]
    exact isHomogeneous_zero ..

theorem ev_poly (hf : f ∈ X.forms d) : X.ev (X.poly d f) = f := (poly_spec hf).2.1

theorem eval_poly (hf : f ∈ X.forms d) (x : X) :
    (X.poly d f).eval (X.coord x) = f x := by
  rw [← aeval_eq_eval]
  exact congrFun (ev_poly hf) x

theorem poly_add (hf : f ∈ X.forms d) (hf' : f' ∈ X.forms d) :
    X.poly d (f + f') = X.poly d f + X.poly d f' :=
  poly_unique (add_mem hf hf') _
    ((poly_spec hf).1.add (poly_spec hf').1)
    (by rw [map_add, ev_poly hf, ev_poly hf'])
    (fun i hi => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, (poly_spec hf).2.2 _ hi, (poly_spec hf').2.2 _ hi, add_zero])

theorem poly_smul (hf : f ∈ X.forms d) (c : ℂ) :
    X.poly d (c • f) = c • X.poly d f :=
  poly_unique (Submodule.smul_mem _ _ hf) _
    ((homogeneousSubmodule X.ι ℂ d).smul_mem c (poly_spec hf).1)
    (by rw [map_smul, ev_poly hf])
    (fun i hi => by rw [coeff_smul, (poly_spec hf).2.2 _ hi, smul_zero])

/-- The linear lift on forms. -/
def polyLinear (X : PV) (d : ℕ) :
    X.forms d →ₗ[ℂ] MvPolynomial X.ι ℂ where
  toFun f := X.poly d f
  map_add' f f' := poly_add f.prop f'.prop
  map_smul' c f := poly_smul f.prop c

variable {g : AutC}

theorem Stable.poly_gal (hg : X.Stable g) (hf : f ∈ X.forms d) :
    X.poly d (X.gal g f) = (X.poly d f).map g.toRingHom :=
  poly_unique (hg.gal_mem hf) _
    ((poly_spec hf).1.map _)
    (by rw [← hg.gal_ev, ev_poly hf])
    (fun i hi => by rw [coeff_map, (poly_spec hf).2.2 _ hi, map_zero])

theorem Stable.poly_fixed (hg : X.Stable g) (hf : f ∈ X.forms d)
    (he : ∀ x, f (X.act g x) = g (f x)) :
    (X.poly d f).map g.toRingHom = X.poly d f := by
  rw [← hg.poly_gal hf, hg.gal_eq_iff.mpr he]

theorem Defined.poly_coeff {F : Amb} (h : X.Defined F) (hf : f ∈ X.forms d)
    (he : ∀ g, Fixes g F → ∀ x, f (X.act g x) = g (f x))
    (m : X.ι →₀ ℕ) : (X.poly d f).coeff m ∈ F := by
  refine mem_iff_fixed.mpr (fun g hg => ?_)
  change g.toRingHom _ = _
  rw [← coeff_map, (h hg).poly_fixed hf (he g hg)]

end SAV.PV
end
end

-- === END OAI.NumberTheory.ShaAV.AV.Poly ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Reembed ===
section

namespace SAV

/-- Every AV admits a projective reembedding satisfying the Standard
hypotheses. The chosen isomorphism on varieties preserves the group law
and intertwines conjugation by the same field automorphisms. -/
class ReembedKit : Prop where
  reembed (X : AV) : ∃ (Y : AV) (e : X ≃+ Y),
    X.Reg Y e ∧ Y.Reg X e.symm ∧ Y.Standard ∧
    ∀ g, X.Stable g → Y.Stable g ∧ ∀ x, e (X.act g x) = Y.act g (e x)

export ReembedKit (reembed)

end SAV
end

-- === END OAI.NumberTheory.ShaAV.Line.Reembed ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Basic ===
/-!
# The hyperplane line bundle
-/

section
noncomputable section

namespace SAV.PV

variable (X : PV)

theorem var_lead_ne (x : X) : X.var (X.lead x) x ≠ 0 := by
  rw [var, coord_lead]
  exact one_ne_zero

private theorem exists_hyper : ∃ L : X.Line, ∀ i, X.var i ∈ L.Γ := by
  let t (x : X) := X.var (X.lead x)
  have ht x : t x ∈ X.forms 1 := X.var_mem _
  obtain ⟨L, h⟩ := Line.exists_line t
    (fun x => X.eventually_ne_zero (ht x) (X.var_lead_ne x))
    (fun x => Filter.Eventually.of_forall fun y =>
      X.regAt_div (ht x) (ht y) (X.var_lead_ne y))
  exact ⟨L, fun i x => ((h x).test (X.var_lead_ne x)).mpr
    (X.regAt_div (X.var_mem i) (ht x) (X.var_lead_ne x))⟩

/-- O(1), characterized by regularity of normalized coordinates. -/
def hyper : X.Line := X.exists_hyper.choose

theorem var_mem_Γ (i : X.ι) : X.var i ∈ X.hyper.Γ :=
  X.exists_hyper.choose_spec i

theorem eq_hyper {L : X.Line} (h : ∀ i, X.var i ∈ L.Γ) : L = X.hyper :=
  Line.ext (fun x => ⟨_, h (X.lead x) x, X.var_mem_Γ _ x, X.var_lead_ne x⟩)

theorem regAt_hyper_pow {d : ℕ} {f : X → ℂ} {x : X} {i : X.ι}
    (hi : X.var i x ≠ 0) :
    (X.hyper ^ d).RegAt x f ↔ X.RegAt x (f / X.var i ^ d) :=
  ((X.var_mem_Γ i x).pow d).test (pow_ne_zero _ hi)

theorem forms_le_Γ (d : ℕ) : X.forms d ≤ (X.hyper ^ d).Γ := by
  intro f hf x
  have hg : X.var (X.lead x) ^ d ∈ X.forms d := by
    simpa using X.pow_mem (X.var_mem (X.lead x)) d
  exact (X.regAt_hyper_pow (X.var_lead_ne x)).mpr
    (X.regAt_div hf hg (pow_ne_zero _ (X.var_lead_ne x)))

variable {X}

theorem Full.Γ_eq (h : X.Full) (d : ℕ) : (X.hyper ^ d).Γ = X.forms d :=
  le_antisymm
    (fun f hf => h d f (fun x _ hi => (X.regAt_hyper_pow hi).mp (hf x)))
    (X.forms_le_Γ d)

theorem full_of_Γ_le (h : ∀ d : ℕ, (X.hyper ^ d).Γ ≤ X.forms d) : X.Full :=
  fun d _ hf => h d (fun x =>
    (X.regAt_hyper_pow (X.var_lead_ne x)).mpr (hf x _ (X.var_lead_ne x)))

/-- Clearing a local section to a form. -/
theorem Line.RegAt.exists_mul_form {d : ℕ} {f : X → ℂ} {x : X}
    (hf : (X.hyper ^ d).RegAt x f) :
    ∃ e g, g ∈ X.forms e ∧ g x ≠ 0 ∧ f * g ∈ X.forms (d + e) := by
  let t := X.var (X.lead x) ^ d
  have ht : t ∈ X.forms d := by
    simpa using X.pow_mem (X.var_mem (X.lead x)) d
  have ht' : t x ≠ 0 := pow_ne_zero _ (X.var_lead_ne x)
  have hs : X.RegAt x (f / t) := (X.regAt_hyper_pow (X.var_lead_ne x)).mp hf
  obtain ⟨e, g, hg, hg', h⟩ := hs
  refine ⟨_, _, X.mul_mem ht hg, mul_ne_zero ht' hg', ?_⟩
  have he : f * (t * g) = t * (t * (g * (f / t))) := by
    funext y
    simp only [Pi.mul_apply, Pi.div_apply]
    by_cases h0 : t y = 0
    · simp [h0]
    · rw [mul_left_comm (t y) (g y), mul_div_cancel₀ _ h0]
      ac_rfl
  rw [he]
  exact X.mul_mem ht (X.mul_mem ht h)

end SAV.PV
end
end

-- === END OAI.NumberTheory.ShaAV.Line.Basic ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Unique ===
/-!
# Uniqueness up to constants
-/

section

namespace SAV.PV.Line

variable {X : PV} {L M : X.Line} {f g : X → ℂ}

theorem eq_of_mem_one (hf : f ∈ (1 : X.Line).Γ) (hX : X.Irred) (x y : X) :
    f x = f y :=
  X.regAt_const hX (fun z => regAt_one.mp (hf z)) x y

theorem eq_of_eval (hf : f ∈ L.Γ) (hg : L.Unit g) (hX : X.Irred)
    {x : X} (he : f x = g x) : f = g := by
  have h := div_mem hf hg.mem hg.ne
  rw [div_self'] at h
  funext y
  have h' : f y / g y = 1 :=
    (eq_of_mem_one h hX y x).trans (by rw [Pi.div_apply, he, div_self (hg.ne x)])
  exact (div_eq_one_iff_eq (hg.ne y)).mp h'

/-- Two nowhere-vanishing sections coincide if equal at a point. -/
theorem Unit.unique (hf : L.Unit f) (hg : M.Unit g) (hX : X.Irred) (h : L = M)
    {x : X} (he : f x = g x) : f = g :=
  eq_of_eval (hf.cast h).mem hg hX he

/-- If a line and its inverse both allow nonzero sections, each such section
is nowhere vanishing. -/
theorem unit_of_inverse (hf : f ∈ L.Γ) (hg : g ∈ (L⁻¹).Γ)
    (hf' : f ≠ 0) (hg' : g ≠ 0) (hX : X.Irred) :
    L.Unit f := by
  refine ⟨hf, ?_⟩
  intro x he
  have h := mul_mem hf hg
  rw [mul_inv_cancel] at h
  apply mul_ne_zero_of_mem hX hf hg hf' hg'
  funext y
  rw [eq_of_mem_one h hX y x, Pi.mul_apply, he, zero_mul, Pi.zero_apply]

end SAV.PV.Line
end

-- === END OAI.NumberTheory.ShaAV.Line.Unique ===

-- === BEGIN OAI.NumberTheory.ShaAV.AV.Group ===
/-!
# Group operations on regular maps to abelian varieties
-/

section
noncomputable section

namespace SAV
namespace PV.Reg

variable {Y : PV} {X : AV} {f g : Y → X}

theorem add (hf : Y.Reg X f) (hg : Y.Reg X g) :
    Y.Reg X (f + g) :=
  X.reg_add.comp (hf.pair hg)

theorem neg (hf : Y.Reg X f) : Y.Reg X (-f) :=
  X.reg_neg.comp hf

theorem sub (hf : Y.Reg X f) (hg : Y.Reg X g) :
    Y.Reg X (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem zero (Y : PV) (X : AV) : Y.Reg X 0 := const _ _ _

end PV.Reg

namespace AV

/-- The group of regular maps to an AV. -/
def maps (X : AV) (Y : PV) : AddSubgroup (Y → X) :=
  { carrier := {f | Y.Reg X f}
    zero_mem' := PV.Reg.zero _ _, add_mem' := PV.Reg.add
    neg_mem' := PV.Reg.neg }

end AV

namespace PV.Reg

variable {Y : PV} {X : AV} {f : Y → X}

theorem nsmul (hf : Y.Reg X f) (n : ℕ) :
    Y.Reg X (n • f) :=
  (X.maps Y).nsmul_mem hf n

theorem zsmul (hf : Y.Reg X f) (n : ℤ) :
    Y.Reg X (n • f) :=
  (X.maps Y).zsmul_mem hf n

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Y → X}
    (hf : ∀ i ∈ s, Y.Reg X (f i)) :
    Y.Reg X (∑ i ∈ s, f i) :=
  (X.maps Y).sum_mem hf

theorem sum_apply {ι : Type*} {s : Finset ι} {f : ι → Y → X}
    (hf : ∀ i ∈ s, Y.Reg X (f i)) :
    Y.Reg X (fun y => ∑ i ∈ s, f i y) := by
  simp_rw [← Finset.sum_apply]
  exact sum hf

end PV.Reg

namespace AV

variable (X : AV)

theorem reg_add_left (x : X) : X.Reg X (fun y => x + y) :=
  (PV.Reg.const X X x).add (PV.Reg.id X)

theorem reg_add_right (x : X) : X.Reg X (fun y => y + x) :=
  (PV.Reg.id X).add (PV.Reg.const X X x)

theorem reg_sub : (X.prod X).Reg X (fun z => z.1 - z.2) :=
  (X.reg_fst X).sub (X.reg_snd X)

theorem reg_nsmul (n : ℕ) : X.Reg X (fun x => n • x) :=
  (PV.Reg.id X).nsmul n

theorem reg_zsmul (n : ℤ) : X.Reg X (fun x => n • x) :=
  (PV.Reg.id X).zsmul n

end AV
end SAV
end
end

-- === END OAI.NumberTheory.ShaAV.AV.Group ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.ProdIrred ===
/-! # Irreducibility of the Segre product -/

section
noncomputable section

namespace SAV.PV

open Set

theorem irred_prod (X Y : PV) (h : X.Irred) (k : Y.Irred) : (X.prod Y).Irred := by
  letI := X.top
  letI := Y.top
  letI : TopologicalSpace (X × Y) := (X.prod Y).top
  change IrreducibleSpace (X × Y)
  rw [irreducibleSpace_def]
  have e : (image2 Prod.mk univ univ : Set (X × Y)) = ⊤ := by ext; simp
  rw [← e]
  exact isIrreducible_image2 ((irreducibleSpace_def X).mp h) ((irreducibleSpace_def Y).mp k) _
    (fun x => ((Reg.const Y X x).pair (Reg.id Y)).continuous)
    (fun y => ((Reg.id X).pair (Reg.const X Y y)).continuous)

end SAV.PV
end
end

-- === END OAI.NumberTheory.ShaAV.PV.ProdIrred ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Proper ===
/-!
# Closed projection

For a fiber missing a closed set `s`, specialize its vanishing forms; these specialization
spaces are full in high degree by projective Nullstellensatz. Fullness in a fixed degree
persists on an open set by rank minors.
-/

section
noncomputable section

namespace SAV.PV

open Filter

variable (X Y : PV) (s : Set (X × Y))

/-- Restrict to a fiber the degree-d forms vanishing on s. -/
private def spec (y : Y) (d : ℕ) : Submodule ℂ (X → ℂ) :=
  ((X.prod Y).forms d ⊓
    LinearMap.ker (precomp (Subtype.val : s → X × Y)).toLinearMap).map
    (precomp (fun x => (x, y))).toLinearMap

private theorem mem_spec {y : Y} {d : ℕ} {f : X → ℂ} :
    f ∈ spec X Y s y d ↔ ∃ p ∈ (X.prod Y).forms d,
      (∀ z ∈ s, p z = 0) ∧ (fun x => p (x, y)) = f := by
  constructor
  · rintro ⟨p, ⟨hp, h⟩, rfl⟩
    exact ⟨p, hp, fun z hz => congrFun (LinearMap.mem_ker.mp h) ⟨z, hz⟩, rfl⟩
  · rintro ⟨p, hp, h, rfl⟩
    exact ⟨p, ⟨hp, LinearMap.mem_ker.mpr (funext fun z => h z z.property)⟩, rfl⟩

private theorem spec_le (y : Y) (d : ℕ) : spec X Y s y d ≤ X.forms d := by
  intro f hf
  obtain ⟨p, hp, -, rfl⟩ := (mem_spec X Y s).mp hf
  exact X.restrict_left_mem Y hp y

private theorem form_one_at (x : X) (d : ℕ) :
    ∃ f ∈ X.forms d, f x = 1 :=
  ⟨X.var (X.lead x) ^ d,
    by simpa using X.pow_mem (X.var_mem (X.lead x)) d,
    by simp [var]⟩

private theorem full_iff (hs : (X.prod Y).IsClosed s) (y : Y) :
    (∃ d, X.forms d ≤ spec X Y s y d) ↔ y ∉ Prod.snd '' s := by
  constructor
  · rintro ⟨d, le⟩ ⟨⟨x, y⟩, hz, rfl⟩
    obtain ⟨f, hf, hx⟩ := form_one_at X x d
    obtain ⟨p, -, van, rfl⟩ := (mem_spec X Y s).mp (le hf)
    exact one_ne_zero (hx.symm.trans (van _ hz))
  · intro hy
    apply (X.eventually_forms_le (spec X Y s y) _ _).exists
    · intro m n
      refine Submodule.mul_le.mpr fun f hf g hg => (mem_spec X Y s).mpr ?_
      obtain ⟨p, hp, van, rfl⟩ := (mem_spec X Y s).mp hf
      obtain ⟨q, hq, e⟩ := form_one_at Y y n
      exact ⟨_, (X.prod Y).mul_mem hp (X.prod_mem Y hg hq),
        fun z hz => mul_eq_zero_of_left (van z hz) _,
        funext fun x => by simp [e]⟩
    · letI : TopologicalSpace (X × Y) := (X.prod Y).top
      intro x
      have hx : (x, y) ∈ sᶜ := fun h => hy ⟨_, h, rfl⟩
      obtain ⟨d, p, hp, hxy, hsub⟩ := (X.prod Y).mem_nhds.mp (hs.isOpen_compl.mem_nhds hx)
      refine ⟨d, _, (mem_spec X Y s).mpr ⟨p, hp, ?_, rfl⟩, X.restrict_left_mem Y hp y, hxy⟩
      exact fun z hz => not_not.mp fun h => hsub h hz

/-- Projection to the second factor is closed. -/
theorem isClosedMap_snd :
    @IsClosedMap (X × Y) Y (X.prod Y).top Y.top Prod.snd := by
  letI := Y.top
  intro s hs
  refine ⟨isOpen_iff_mem_nhds.mpr fun y hy => ?_⟩
  obtain ⟨d, le⟩ := (full_iff X Y s hs y).mpr hy
  have near : ∀ᶠ t in Y.nhds y, spec X Y s t d = X.forms d := by
    refine Y.eventually_submodule_eq (d := d) _ _ (fun t => spec_le X Y s t d) ?_
    intro f hf
    obtain ⟨p, hp, van, rfl⟩ := (mem_spec X Y s).mp (le hf)
    exact ⟨fun t x => p (x, t), fun _ => (mem_spec X Y s).mpr ⟨p, hp, van, rfl⟩,
      X.restrict_right_mem Y hp, rfl⟩
  exact mem_of_superset near fun t ht => (full_iff X Y s hs t).mp ⟨d, ge_of_eq ht⟩

variable {X Y} {φ : X → Y}

/-- Regular maps of classical projective algebraic sets are closed. -/
theorem Reg.isClosed_image (r : X.Reg Y φ) {u : Set X} (h : X.IsClosed u) :
    Y.IsClosed (φ '' u) := by
  letI := X.top
  letI : TopologicalSpace (X × Y) := (X.prod Y).top
  have e : φ '' u = Prod.snd '' (Prod.fst ⁻¹' u ∩ {z | φ z.1 = z.2}) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x, φ x), ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨hz, e⟩, rfl⟩
      exact ⟨z.1, hz, e⟩
  rw [e]
  exact X.isClosedMap_snd Y _
    ((h.preimage (X.reg_fst Y).continuous).inter r.isClosed_graph)

theorem Reg.isClosedMap (r : X.Reg Y φ) :
    @IsClosedMap X Y X.top Y.top φ :=
  fun _ => r.isClosed_image

theorem Reg.isClosed_range (r : X.Reg Y φ) : Y.IsClosed (Set.range φ) := by
  letI := X.top
  rw [← Set.image_univ]
  exact r.isClosed_image isClosed_univ

end SAV.PV
end
end

-- === END OAI.NumberTheory.ShaAV.PV.Proper ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Clearing ===
/-!
# Extending sections and generating by high twists

To extend a section on the nonvanishing locus of a form, multiply by a high power and
extend by zero. Regularity is tested in local frames, using homogeneous Nullstellensatz
applied to scalar denominators. This gives generation by global sections after high twist.
-/

section

open Filter
open scoped Topology

namespace SAV.PV

section
variable {X : Type*} [TopologicalSpace X]

lemma uniform_tail {s : Set X} (hs : IsCompact s) (P : ℕ → X → Prop)
    (h : ∀ x ∈ s, ∃ n, ∀ᶠ y in 𝓝 x, y ∈ s → ∀ m ≥ n, P m y) :
    ∀ᶠ m in atTop, ∀ x ∈ s, P m x := by
  refine hs.induction_on (p := fun t => ∀ᶠ m in atTop, ∀ x ∈ t, P m x) ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ ht h => h.mono fun _ hm x hx => hm x (ht hx)
  · exact fun _ _ h₁ h₂ => (h₁.and h₂).mono fun _ hm x hx => hx.elim (hm.1 x) (hm.2 x)
  · intro x hx
    obtain ⟨n, hn⟩ := h x hx
    exact ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds hn) self_mem_nhdsWithin,
      (eventually_ge_atTop n).mono fun m hm _ hy => hy.1 hy.2 m hm⟩

lemma uniform_tail_univ [CompactSpace X] (P : ℕ → X → Prop)
    (h : ∀ x, ∃ n, ∀ᶠ y in 𝓝 x, ∀ m ≥ n, P m y) :
    ∀ᶠ m in atTop, ∀ x, P m x := by
  simpa using uniform_tail isCompact_univ P (by simpa)

end

variable {X : PV} {d : ℕ} {t : X → ℂ}

/-- Denominator clearing for scalars. -/
lemma clear_scalar (hd : 0 < d) (ht : t ∈ X.forms d) {f : X → ℂ}
    (hf : ∀ x, t x ≠ 0 → X.RegAt x f) :
    ∀ᶠ n : ℕ in atTop, t ^ n * f ∈ X.forms (d * n) := by
  let R (m : ℕ) := (X.forms m).comap (LinearMap.mulRight ℂ f)
  refine X.eventually_pow_mem R ?_ hd ht ?_
  · refine fun a b => Submodule.mul_le.mpr fun p hp q hq => ?_
    change p * q * f ∈ X.forms (a + b)
    rw [mul_right_comm]
    exact X.mul_mem hp hq
  · intro x hx
    obtain ⟨m, p, hp, hpx, hpf⟩ := hf x hx
    exact ⟨m, p, hpf, hp, hpx⟩

namespace Line

/-- A pointwise basis nonzero everywhere and regular around a prescribed point. -/
lemma exists_nz_frame (L : X.Line) (x : X) : ∃ g, L.RegAt x g ∧ ∀ y, g y ≠ 0 := by
  classical
  obtain ⟨g, hg, hx⟩ := L.exists_frame x
  refine ⟨fun y => if g y = 0 then 1 else g y,
    hg.congr ((hg.nz hx).mono fun y hy => (if_neg hy).symm), ?_⟩
  intro y
  by_cases h : g y = 0 <;> simp [h]

local instance (priority := low) _lc_top (X : PV) : TopologicalSpace X.pts := X.top
local instance (priority := low) _lc_noeth (X : PV) : @TopologicalSpace.NoetherianSpace X.pts X.top := X.noetherian

/-- Extend a section from a basic open, after twisting by a high power. -/
lemma clear {L : X.Line} (hd : 0 < d) (ht : t ∈ X.forms d) {f : X → ℂ}
    (hf : ∀ x, t x ≠ 0 → L.RegAt x f) :
    ∀ᶠ n : ℕ in atTop, t ^ n * f ∈ (X.hyper ^ (d * n) * L).Γ := by
  apply uniform_tail_univ (fun n x => (X.hyper ^ (d * n) * L).RegAt x (t ^ n * f))
  intro x
  obtain ⟨g, hg, hgn⟩ := L.exists_nz_frame x
  obtain ⟨e, u, hu, hux, hreg⟩ := X.mem_nhds.mp hg.eventually
  have hscalar (y) (hy : (t * u) y ≠ 0) : X.RegAt y (f / g) := by
    obtain ⟨hty, huy⟩ := mul_ne_zero_iff.mp hy
    have hgy : L.RegAt y g := hreg huy
    exact (hgy.test (hgn y)).mp (hf y hty)
  have h := clear_scalar (Nat.add_pos_left hd _) (X.mul_mem ht hu) hscalar
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨N, ?_⟩
  filter_upwards [hg.eventually, X.eventually_ne_zero hu hux] with y hgy huy
  intro n hn
  rw [← (X.forms_le_Γ _ (X.pow_mem hu n) y).mul_iff (pow_ne_zero n huy),
    mul_right_comm _ L _, ← pow_add, ← Nat.add_mul]
  have hid : t ^ n * f * u ^ n = ((t * u) ^ n * (f / g)) * g := by
    rw [mul_right_comm _ f _, ← mul_pow, mul_assoc _ (f / g),
      show f / g * g = f from funext fun z => div_mul_cancel₀ _ (hgn z)]
  rw [hid]
  exact (X.forms_le_Γ _ (hN n hn) y).mul hgy

/-- Global generation after a high twist. -/
lemma eventually_generated (L : X.Line) :
    ∀ᶠ n : ℕ in atTop, ∀ x, ∃ f ∈ (X.hyper ^ n * L).Γ, f x ≠ 0 := by
  apply uniform_tail_univ
  intro x
  obtain ⟨f, hf, hfx⟩ := L.exists_frame x
  obtain ⟨d, t, hd, ht, htx, hreg⟩ := X.basis_nhds hf.eventually
  have htreg : ∀ y, t y ≠ 0 → L.RegAt y f := fun _ hy => hreg hy
  obtain ⟨n, hn⟩ := (clear hd ht htreg).exists
  refine ⟨d*n, ?_⟩
  filter_upwards [(hn x).nz (mul_ne_zero (pow_ne_zero _ htx) hfx)] with y hy
  intro m hm
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, pow_add, mul_assoc]
  exact ⟨_, mul_mem (pow_mem (X.var_mem_Γ _) a) hn,
    mul_ne_zero (pow_ne_zero a (X.var_lead_ne y)) hy⟩

lemma eventually_finite_generators (L : X.Line) :
    ∀ᶠ n : ℕ in atTop, ∃ (ι : Type) (_ : Finite ι) (t : ι → X → ℂ),
      (∀ i, t i ∈ (X.hyper ^ n * L).Γ) ∧ ∀ x, ∃ i, t i x ≠ 0 := by
  filter_upwards [L.eventually_generated] with n hn
  choose t ht h using hn
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover (fun x => Function.support (t x))
      (fun x _ => (ht x x).nz (h x))
  refine ⟨s, inferInstance, fun i => t i, fun i => ht i, ?_⟩
  intro x
  obtain ⟨i, hi, hix⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨⟨i, hi⟩, hix⟩

end Line
end SAV.PV
end

-- === END OAI.NumberTheory.ShaAV.Line.Clearing ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Pull ===
/-!
# Pullback of lines and sections
-/

section
noncomputable section

namespace SAV.PV

variable {X Y Z : PV} {f : X → Y}

private def IsPull (f : X → Y) (L : Y.Line) (M : X.Line) : Prop :=
  ∀ (x : X) s, L.RegAt (f x) s → M.RegAt x (s ∘ f)

private theorem exists_isPull (hf : X.Reg Y f) (L : Y.Line) :
    ∃ M : X.Line, IsPull f L M := by
  choose t ht hne using L.exists_frame
  obtain ⟨M, hM⟩ := Line.exists_line (fun x => t (f x) ∘ f)
    (fun x => (hf.tendsto x).eventually ((ht _).nz (hne (f x))))
    (fun x => ((hf.tendsto x).eventually (ht (f x)).eventually).mono
      fun y hy => (((ht _).test (hne (f y))).mp hy).comp hf)
  exact ⟨M, fun x s hs => ((hM x).test (hne (f x))).mpr
    ((((ht _).test (hne (f x))).mp hs).comp hf)⟩

private theorem exists_pull (hf : X.Reg Y f) :
    ∃ e : Y.Line →* X.Line, ∀ L, IsPull f L (e L) := by
  choose p hp using exists_isPull hf
  refine ⟨⟨⟨p, ?_⟩, ?_⟩, hp⟩
  · refine Line.ext (fun x => ⟨1, ?_, Line.RegAt.one X x, one_ne_zero⟩)
    exact hp (1 : Y.Line) x (fun _ => (1 : ℂ)) (Line.RegAt.one Y (f x))
  · intro L M
    refine Line.ext fun x => ?_
    obtain ⟨s, hs, hs'⟩ := L.exists_frame (f x)
    obtain ⟨t, ht, ht'⟩ := M.exists_frame (f x)
    refine ⟨(s * t) ∘ f, ?_, (hp L x s hs).mul (hp M x t ht), mul_ne_zero hs' ht'⟩
    exact hp (L * M) x (s * t) (hs.mul ht)

/-- Pullback, using the pulled-back pointwise bases. Only used on regular maps. -/
def pull (X Y : PV) (f : X → Y) : Y.Line →* X.Line :=
  Classical.epsilon (fun e => ∀ L, IsPull f L (e L))

namespace Line

variable {L : Y.Line} {s : Y → ℂ}

theorem RegAt.comp {x : X} (hf : X.Reg Y f) (hs : L.RegAt (f x) s) :
    (X.pull Y f L).RegAt x (s ∘ f) :=
  Classical.epsilon_spec (exists_pull hf) L x s hs

theorem comp_mem (hs : s ∈ L.Γ) (hf : X.Reg Y f) :
    s ∘ f ∈ (X.pull Y f L).Γ :=
  fun _ => (hs _).comp hf

theorem Unit.comp (hs : L.Unit s) (hf : X.Reg Y f) :
    (X.pull Y f L).Unit (s ∘ f) :=
  ⟨comp_mem hs.mem hf, fun _ => hs.ne _⟩

end Line

set_option maxHeartbeats 800000 in
theorem pull_comp {g : Y → Z} (hg : Y.Reg Z g) (hf : X.Reg Y f) (L : Z.Line) :
    X.pull Z (g ∘ f) L = X.pull Y f (Y.pull Z g L) :=
  Line.ext (fun x =>
    let ⟨_, hs, hs'⟩ := L.exists_frame (g (f x))
    ⟨_, hs.comp (hg.comp hf), (hs.comp hg).comp hf, hs'⟩)

@[simp]
theorem pull_id (X : PV) (L : X.Line) : X.pull X id L = L :=
  Line.ext (fun x =>
    let ⟨_, hs, hs'⟩ := L.exists_frame x
    ⟨_, hs.comp (Reg.id X), hs, hs'⟩)

@[simp]
theorem pull_const (X Y : PV) (y : Y) (L : Y.Line) :
    X.pull Y (fun _ => y) L = 1 :=
  Line.ext (fun x =>
    let ⟨s, hs, hs'⟩ := L.exists_frame y
    ⟨_, hs.comp (Reg.const X Y y), Line.RegAt.const X x (s y), hs'⟩)

theorem cls_pull_one {L : Y.Line} (h : Y.cls L = 1) (hf : X.Reg Y f) :
    X.cls (X.pull Y f L) = 1 := by
  obtain ⟨s, hs⟩ := cls_eq_one_iff.mp h
  exact (hs.comp hf).cls_eq_one

theorem cls_pull_congr {L M : Y.Line} (h : Y.cls L = Y.cls M) (hf : X.Reg Y f) :
    X.cls (X.pull Y f L) = X.cls (X.pull Y f M) := by
  rw [← div_eq_one, ← map_div, ← map_div]
  exact cls_pull_one (by rw [map_div, div_eq_one, h]) hf

theorem Line.comp_mem_iff {g : Y → X} (hf : X.Reg Y f) (hg : Y.Reg X g)
    (h : Function.RightInverse g f) {L : Y.Line} {s : Y → ℂ} :
    s ∘ f ∈ (X.pull Y f L).Γ ↔ s ∈ L.Γ := by
  refine ⟨fun hs => ?_, fun hs => comp_mem hs hf⟩
  have := comp_mem hs hg
  rw [← pull_comp hf hg, Function.comp_assoc, show f ∘ g = id from funext h, pull_id] at this
  exact this

variable {d : ℕ} {s : X → ℂ}

/-- A tuple of forms representing f where nonzero corresponds to a section. -/
theorem Presents.mem_Γ (hs : X.Presents Y f d s) (hf : X.Reg Y f) :
    s ∈ (X.hyper ^ d / X.pull Y f Y.hyper).Γ := by
  intro x
  let i := Y.lead (f x)
  rw [← (Line.comp_mem (Y.var_mem_Γ i) hf x).mul_iff (Y.var_lead_ne (f x)),
    div_mul_cancel]
  exact X.forms_le_Γ d (hs i) x

theorem Full.presents_iff (h : X.Full) (hf : X.Reg Y f) :
    X.Presents Y f d s ↔ s ∈ (X.hyper ^ d / X.pull Y f Y.hyper).Γ := by
  refine ⟨fun hs => hs.mem_Γ hf, fun hs i => ?_⟩
  have := Line.mul_mem hs (Line.comp_mem (Y.var_mem_Γ i) hf)
  rwa [div_mul_cancel, h.Γ_eq] at this

end SAV.PV
end
end

-- === END OAI.NumberTheory.ShaAV.Line.Pull ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Saturation ===
/-!
# High sections of the hyperplane bundle
-/

section

namespace SAV.PV

open Filter

theorem Saturated.Γ_eq {X : PV} {d : ℕ} (h : X.Saturated d) :
    (X.hyper ^ d).Γ = X.forms d := by
  refine le_antisymm ?_ (X.forms_le_Γ d)
  intro f hf
  exact h f fun x ↦ (hf x).exists_mul_form

theorem eventually_Γ_eq (X : PV) :
    ∀ᶠ d : ℕ in atTop, (X.hyper ^ d).Γ = X.forms d :=
  X.eventually_saturated.mono fun _ h ↦ h.Γ_eq

theorem full_of_saturated {X : PV} (h : ∀ d : ℕ, X.Saturated d) : X.Full :=
  full_of_Γ_le fun d ↦ (h d).Γ_eq.le

end SAV.PV
end

-- === END OAI.NumberTheory.ShaAV.Line.Saturation ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Product ===
section

namespace SAV.PV

set_option maxHeartbeats 1200000 in
theorem prod_hyper (X Y : PV) :
    (X.prod Y).hyper =
      (X.prod Y).pull X Prod.fst X.hyper * (X.prod Y).pull Y Prod.snd Y.hyper :=
  Eq.symm ((X.prod Y).eq_hyper fun i =>
    Line.mul_mem
      (Line.comp_mem (X.var_mem_Γ (ofLex i).1) (X.reg_fst Y))
      (Line.comp_mem (Y.var_mem_Γ (ofLex i).2) (X.reg_snd Y)))

variable {X Y Z : PV}

theorem pull_prod_hyper {f : Z → X} {g : Z → Y} (hf : Z.Reg X f) (hg : Z.Reg Y g) :
    Z.pull (X.prod Y) (fun z => (f z, g z)) (X.prod Y).hyper =
      Z.pull X f X.hyper * Z.pull Y g Y.hyper := by
  rw [prod_hyper, map_mul, ← pull_comp (X.reg_fst Y) (hf.pair hg),
    ← pull_comp (X.reg_snd Y) (hf.pair hg)]
  rfl

@[simp] theorem pull_prod_hyper_left (X Y : PV) (y : Y) :
    X.pull (X.prod Y) (fun x => (x, y)) (X.prod Y).hyper = X.hyper := by
  simpa using pull_prod_hyper (Reg.id X) (Reg.const X Y y)

@[simp] theorem pull_prod_hyper_right (X Y : PV) (x : X) :
    Y.pull (X.prod Y) (fun y => (x, y)) (X.prod Y).hyper = Y.hyper := by
  simpa using pull_prod_hyper (Reg.const Y X x) (Reg.id Y)

set_option maxHeartbeats 1200000 in
theorem sub_hyper (X : PV) {s : Set X} (h : X.IsClosed s) :
    (X.sub h).hyper = (X.sub h).pull X Subtype.val X.hyper :=
  Eq.symm ((X.sub h).eq_hyper fun i => Line.comp_mem (X.var_mem_Γ i) (X.reg_val h))

theorem pull_sub_hyper {f : X → Y} (hf : X.Reg Y f)
    {s : Set Y} (h : Y.IsClosed s) (mem : ∀ x, f x ∈ s) :
    X.pull (Y.sub h) (fun x => ⟨f x, mem x⟩) (Y.sub h).hyper = X.pull Y f Y.hyper := by
  rw [sub_hyper, ← pull_comp (Y.reg_val h) (hf.subtype_mk h mem)]
  rfl

end SAV.PV
end

-- === END OAI.NumberTheory.ShaAV.Line.Product ===

end Conjectures.Bsd.ShaAvCoarseReembedKit
