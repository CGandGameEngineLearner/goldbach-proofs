import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M02Bertini

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

namespace SAV.PV
open OAI.NumberTheory.ShaFiniteness
variable {F K : Amb} {g h : AutC} {X : PV} {x : X}
lemma act_eq {y : X} (h : X.coord y = g ∘ X.coord x) : X.act g x = y := by
  unfold Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.act
  split
  · rename_i e; exact X.coord_injective (e.choose_spec.trans h.symm)
  · rename_i he; exact (he ⟨_, h⟩).elim
lemma stable_of_exists (h : ∀ x, ∃ y, X.coord y = g ∘ X.coord x)
    (h' : ∀ x, ∃ y, X.coord y = (g⁻¹ : AutC) ∘ X.coord x) : X.Stable g where
  coord_act x i := by obtain ⟨y, e⟩ := h x; rw [act_eq e, e]; rfl
  coord_act_inv x i := by obtain ⟨y, e⟩ := h' x; rw [act_eq e, e]; rfl
lemma defined_of_exists (h : ∀ g : AutC, Fixes g F → ∀ x, ∃ y, X.coord y = g ∘ X.coord x) : X.Defined F :=
  fun _ hg => stable_of_exists (h _ hg) (h _ (Fixes.inv hg))
lemma act_one (X : PV) (x : X) : X.act 1 x = x := act_eq rfl
lemma Stable.mul (hg : X.Stable g) (hh : X.Stable h) : X.Stable (g * h) := by
  apply stable_of_exists
  · exact fun x => ⟨X.act g (X.act h x), funext fun i => by rw [hg.coord_act, hh.coord_act]; rfl⟩
  · rw [mul_inv_rev]; exact fun x => ⟨X.act h⁻¹ (X.act g⁻¹ x), funext fun i => by rw [hh.coord_act_inv, hg.coord_act_inv]; rfl⟩
lemma Stable.inv (hg : X.Stable g) : X.Stable g⁻¹ :=
  ⟨hg.coord_act_inv, by simpa only [inv_inv] using hg.coord_act⟩
lemma Stable.act_mul (hg : X.Stable g) (hh : X.Stable h) (x : X) : X.act (g * h) x = X.act g (X.act h x) :=
  act_eq (funext fun i => by rw [hg.coord_act, hh.coord_act]; rfl)
lemma Stable.act_inv_act (hg : X.Stable g) (x : X) : X.act g⁻¹ (X.act g x) = x := by
  rw [← Stable.act_mul (Stable.inv hg) hg, inv_mul_cancel, act_one]
lemma Stable.act_act_inv (hg : X.Stable g) (x : X) : X.act g (X.act g⁻¹ x) = x := by
  rw [← Stable.act_mul hg (Stable.inv hg), mul_inv_cancel, act_one]
lemma Stable.bijective (hg : X.Stable g) : Function.Bijective (X.act g) :=
  (Equiv.mk _ _ (Stable.act_inv_act hg) (Stable.act_act_inv hg)).bijective
lemma Stable.surjective (hg : X.Stable g) : Function.Surjective (X.act g) :=
  (Stable.bijective hg).surjective
lemma Defined.mono (h : X.Defined F) (hFK : F ≤ K) : X.Defined K :=
  fun _ hg => h (Fixes.mono hg hFK)
lemma Rat.mono (hx : X.Rat F x) (hFK : F ≤ K) : X.Rat K x := fun i => hFK (hx i)
lemma Rat.act (hx : X.Rat F x) (hg : Fixes g F) : X.act g x = x :=
  act_eq (funext fun i => (hg _ (hx i)).symm)
end SAV.PV

-- ==== SOURCE: OAI.NumberTheory.ShaAV.AV.Act ====
section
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

theorem norm_act {ι : Type} [LinearOrder ι] {u : ι → ℂ} (hu : Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Normalized u)
    (g : AutC) : Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Normalized (g ∘ u) := by
  obtain ⟨i,hi,hj⟩ := hu
  exact ⟨i, by simp [hi], fun j h => by simp [hj _ h]⟩

theorem Stable.lead_act (hg : X.Stable g) (x : X) :
    X.lead (X.act g x) = X.lead x := by
  have h1 : X.coord (X.act g x) (X.lead (X.act g x)) = 1 ∧ ∀ j < X.lead (X.act g x), X.coord (X.act g x) j = 0 :=
    ⟨X.coord_lead _, fun _ => X.coord_before _⟩
  have h2 : X.coord (X.act g x) (X.lead x) = 1 ∧ ∀ j < X.lead x, X.coord (X.act g x) j = 0 :=
    ⟨by simp [hg.coord_act, coord_lead], fun j h => by simp [hg.coord_act, X.coord_before _ h]⟩
  rcases lt_trichotomy (X.lead (X.act g x)) (X.lead x) with hl | he | hr
  · exact (one_ne_zero (h1.1.symm.trans (h2.2 _ hl))).elim
  · exact he
  · exact (one_ne_zero (h2.1.symm.trans (h1.2 _ hr))).elim

private theorem prod_coord_act (hx : X.Stable g) (hy : Y.Stable g) (z : X × Y) :
    (X.prod Y).coord (X.act g z.1, Y.act g z.2) = g ∘ (X.prod Y).coord z := by
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := toLex.surjective k
  change X.coord (X.act g z.1) i * Y.coord (Y.act g z.2) j = g (X.coord z.1 i * Y.coord z.2 j)
  rw [map_mul]
  exact congrArg₂ (· * ·) (hx.coord_act _ i) (hy.coord_act _ j)

theorem Stable.prod (hx : X.Stable g) (hy : Y.Stable g) :
    (X.prod Y).Stable g :=
  stable_of_exists (fun z => ⟨_, prod_coord_act hx hy z⟩)
    (fun z => ⟨_, prod_coord_act (Stable.inv hx) (Stable.inv hy) z⟩)

theorem Stable.act_prod (hx : X.Stable g) (hy : Y.Stable g) (z : X × Y) :
    (X.prod Y).act g z = (X.act g z.1, Y.act g z.2) :=
  act_eq (prod_coord_act hx hy z)

theorem Defined.prod (hx : X.Defined F) (hy : Y.Defined F) :
    (X.prod Y).Defined F :=
  fun _ hg => Stable.prod (hx hg) (hy hg)

theorem rat_prod (X Y : PV) (F : Amb) (z : X × Y) :
    (X.prod Y).Rat F z ↔ X.Rat F z.1 ∧ Y.Rat F z.2 := by
  constructor
  · intro hz
    constructor
    · intro i
      have : X.coord z.1 i * Y.coord z.2 (Y.lead z.2) ∈ F := hz (toLex (i,Y.lead z.2))
      simpa [coord_lead] using this
    · intro j
      have : X.coord z.1 (X.lead z.1) * Y.coord z.2 j ∈ F := hz (toLex (X.lead z.1,j))
      simpa [coord_lead] using this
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
  rw [gal_apply, Stable.act_inv_act hg]

theorem Stable.gal_eq_iff (hg : X.Stable g) {f f' : X → ℂ} :
    X.gal g f = f' ↔ ∀ x, f' (X.act g x) = g (f x) := by
  constructor
  · rintro rfl
    exact Stable.gal_act hg _
  · intro e
    funext y
    obtain ⟨x,rfl⟩ := Stable.surjective hg y
    rw [Stable.gal_act hg, e]

theorem gal_smul (X : PV) (g : AutC) (c : ℂ) (f : X → ℂ) :
    X.gal g (c • f) = g c • X.gal g f :=
  funext fun x => map_mul g c (f (X.act g⁻¹ x))

theorem Stable.gal_var (hg : X.Stable g) (i : X.ι) :
    X.gal g (X.var i) = X.var i :=
  (Stable.gal_eq_iff hg).mpr (fun x => hg.coord_act x i)

theorem Stable.gal_ev (hg : X.Stable g) (P : MvPolynomial X.ι ℂ) :
    X.gal g (X.ev P) = X.ev (P.map g.toRingHom) := by
  refine (Stable.gal_eq_iff hg).mpr fun x => ?_
  change aeval _ _ = g.toRingHom (aeval _ _)
  rw [aeval_eq_eval, aeval_eq_eval, map_eval]
  exact congrArg (fun v => eval v (P.map g.toRingHom)) (funext fun i => hg.coord_act x i)

theorem Stable.gal_mem (hg : X.Stable g) {d : ℕ} {f : X → ℂ} (hf : f ∈ X.forms d) :
    X.gal g f ∈ X.forms d := by
  obtain ⟨P,hP,rfl⟩ := hf
  change X.gal g (X.ev P) ∈ _
  rw [Stable.gal_ev hg]
  exact ⟨_, IsHomogeneous.map hP _, rfl⟩

theorem Stable.gal_mul (hg : X.Stable g) (hh : X.Stable h) (f : X → ℂ) :
    X.gal (g*h) f = X.gal g (X.gal h f) := by
  refine (Stable.gal_eq_iff (Stable.mul hg hh)).mpr fun x => ?_
  rw [Stable.act_mul hg hh, Stable.gal_act hg, Stable.gal_act hh]
  rfl

theorem gal_one (X : PV) (f : X → ℂ) : X.gal 1 f = f := by
  funext x
  rw [gal_apply, inv_one, act_one]
  rfl

theorem Stable.gal_inv_gal (hg : X.Stable g) (f : X → ℂ) :
    X.gal g⁻¹ (X.gal g f) = f := by
  rw [← Stable.gal_mul (Stable.inv hg) hg, inv_mul_cancel, gal_one]

theorem Stable.gal_gal_inv (hg : X.Stable g) (f : X → ℂ) :
    X.gal g (X.gal g⁻¹ f) = f := by
  rw [← Stable.gal_mul hg (Stable.inv hg), mul_inv_cancel, gal_one]

theorem Stable.continuous (hg : X.Stable g) :
    @Continuous X X X.top X.top (X.act g) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨d,f,hf,rfl⟩
  exact TopologicalSpace.GenerateOpen.basic _ ⟨d, _, Stable.gal_mem (Stable.inv hg) hf, by
    ext x
    change f (X.act g x) ≠ 0 ↔ X.gal g⁻¹ f x ≠ 0
    rw [gal_apply, inv_inv, map_ne_zero_iff _ (g⁻¹ : AutC).injective]⟩

def Stable.homeo (hg : X.Stable g) : @Homeomorph X X X.top X.top :=
  letI := X.top
  { toFun := X.act g
    invFun := X.act g⁻¹
    left_inv := Stable.act_inv_act hg
    right_inv := Stable.act_act_inv hg
    continuous_toFun := Stable.continuous hg
    continuous_invFun := Stable.continuous (Stable.inv hg) }

theorem Stable.gal_regAt (hg : X.Stable g) {x : X} {f : X → ℂ} (hf : X.RegAt x f) :
    X.RegAt (X.act g x) (X.gal g f) := by
  obtain ⟨d,a,ha,hax,haf⟩ := hf
  refine ⟨d, _, Stable.gal_mem hg ha, ?_, ?_⟩
  · rw [Stable.gal_act hg]
    exact (map_ne_zero _).mpr hax
  · rw [← map_mul]
    exact Stable.gal_mem hg haf

end PV
end SAV
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Polar.Jacobian ====
section
/-!
# Certificates for transversality

That a given point isn't a bad zero can be witnessed by nonvanishing of
a section, or by nonvanishing of a gradient minor in an affine chart.
We include the chart coordinate in the latter certificate. Control the
degrees as forms and in the parameters separately.
-/

namespace SAV.Polar.Family

noncomputable section

open MvPolynomial
open scoped Matrix

variable {X : PV} {S T : Type} {d : ℕ} (F : Family X S T d) [Fintype T]
variable (E : Equations X)

def row (a : S × T → ℂ) (i : X.ι) : Option (E.ι ⊕ S) → MvPolynomial X.ι ℂ
  | none => MvPolynomial.X i
  | some (.inl e) => E.f e
  | some (.inr j) => F.P a j

def rowDeg (S : Type) (d : ℕ) : Option (E.ι ⊕ S) → ℕ
  | none => 1
  | some (.inl e) => E.degree e
  | some (.inr _) => d

lemma row_hom (a i t) : (F.row E a i t).IsHomogeneous (rowDeg E S d t) := by
  rcases t with _ | (e | j)
  · exact isHomogeneous_X ℂ i
  · exact E.hom e
  · exact F.hom a j

def jac (a : S × T → ℂ) (i : X.ι) (x : X) : Matrix (Option (E.ι ⊕ S)) X.ι ℂ :=
  .of fun t k => eval (X.coord x) (pderiv k (F.row E a i t))

lemma jac_poly (i x t k) :
    Poly 1 (fun a => F.jac E a i x t k) := by
  rcases t with _ | (e | j) <;> simp only [jac, Matrix.of_apply, row]
  · exact Poly.const _
  · exact Poly.const _
  · simp only [pderiv_P]
    exact Poly.affine _ _ _

lemma jac_form (a i t k) :
    (fun x => F.jac E a i x t k) ∈ X.forms (rowDeg E S d t - 1) :=
  X.mem_forms.mpr ⟨MvPolynomial.pderiv k (F.row E a i t), (F.row_hom E a i t).pderiv, funext fun x => X.ev_apply _ x⟩

lemma jac_ker (a i x v) :
    F.jac E a i x *ᵥ v = 0 ↔
      v ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X x i ∧ ∀ j, dPol (F.P a j) (X.coord x) v = 0 := by
  have happly (t) : (F.jac E a i x *ᵥ v) t = dPol (F.row E a i t) (X.coord x) v := by
    simp [Matrix.mulVec, dotProduct, jac, dPol_apply, mul_comm]
  simp [Option.forall, Sum.forall, funext_iff, happly, row, E.test, dPol_X, and_assoc]

lemma jac_test (a i x) :
    (∀ v ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X x i, (∀ j, dPol (F.P a j) (X.coord x) v = 0) → v = 0) ↔
      ∃ r, ((F.jac E a i x).submatrix r id).det ≠ 0 := by
  simp only [← minor_test, F.jac_ker, and_imp]

/-- At each good pair of parameter and point, a test detects goodness. -/
theorem detect (B : ℕ) (hB : ∀ e, E.degree e ≤ B) {a x} (h : F.GoodAt a x) :
    ∃ k ≤ d + 1 + Fintype.card X.ι * (B + d),
      ∃ g : (S × T → ℂ) → X → ℂ, (∀ b, g b ∈ X.forms k) ∧
        (∀ y, Poly (Fintype.card X.ι + 1) (fun b => g b y)) ∧
        g a x ≠ 0 ∧ ∀ b y, g b y ≠ 0 → F.GoodAt b y := by
  by_cases hz : ∀ j, eval (X.coord x) (F.P a j) = 0
  · obtain ⟨i, hi, hi'⟩ := h hz
    obtain ⟨r, hr⟩ := (F.jac_test E a i x).mp hi'
    let M b y := (F.jac E b i y).submatrix r id
    refine ⟨1 + ∑ l, (rowDeg E S d (r l) - 1), ?_,
      fun b y => X.coord y i * (M b y).det, fun b => ?_, fun y => ?_,
      mul_ne_zero hi hr, fun b y hy _ => ?_⟩
    · have he (t) : rowDeg E S d t - 1 ≤ B + d := by
        rcases t with _ | (e | j)
        · simp [rowDeg]
        · exact (Nat.sub_le _ _).trans ((hB e).trans (Nat.le_add_right ..))
        · exact (Nat.sub_le _ _).trans (Nat.le_add_left ..)
      refine add_le_add (Nat.le_add_left ..) ?_
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun l _ => he (r l))
    · exact X.mul_mem (X.var_mem i)
        (X.forms_det_mem (M b) (fun l c => F.jac_form E b i (r l) c))
    · have hd := Poly.det (fun b => M b y) (fun l c => F.jac_poly E i y (r l) c)
      exact (hd.mono (by simp)).const_mul _
    · obtain ⟨hi', hd⟩ := mul_ne_zero_iff.mp hy
      exact ⟨i, hi', (F.jac_test E b i y).mpr ⟨r, hd⟩⟩
  · obtain ⟨j, hj⟩ := not_forall.mp hz
    refine ⟨d, by omega, fun b => X.ev (F.P b j),
      fun b => X.ev_mem (F.hom b j), fun y => ?_, ?_, ?_⟩
    · simp only [X.ev_apply, F.eval_P]
      exact (Poly.affine _ _ _).mono (by omega)
    · simpa only [X.ev_apply] using hj
    · intro b y hy hz
      exact (hy ((X.ev_apply ..).trans (hz j))).elim

end
end SAV.Polar.Family
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.AV.Poly ====
section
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
  poly_unique (Stable.gal_mem hg hf) _
    ((poly_spec hf).1.map _)
    (by rw [← Stable.gal_ev hg, ev_poly hf])
    (fun i hi => by rw [coeff_map, (poly_spec hf).2.2 _ hi, map_zero])

theorem Stable.poly_fixed (hg : X.Stable g) (hf : f ∈ X.forms d)
    (he : ∀ x, f (X.act g x) = g (f x)) :
    (X.poly d f).map g.toRingHom = X.poly d f := by
  rw [← Stable.poly_gal hg hf, (Stable.gal_eq_iff hg).mpr he]

theorem Defined.poly_coeff {F : Amb} (h : X.Defined F) (hf : f ∈ X.forms d)
    (he : ∀ g, Fixes g F → ∀ x, f (X.act g x) = g (f x))
    (m : X.ι →₀ ℕ) : (X.poly d f).coeff m ∈ F := by
  refine mem_iff_fixed.mpr (fun g hg => ?_)
  change g.toRingHom _ = _
  rw [← coeff_map, Stable.poly_fixed (h hg) hf (he g hg)]

end SAV.PV
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.AV.Equations ====
section
/-!
# Finite equations and fields of definition

We fix finite homogeneous generators of the ideal which are defined over
any field of definition of the variety.
-/

section
noncomputable section
namespace SAV.PV
open MvPolynomial hiding X
open Module OAI.NumberTheory.ShaFiniteness

variable {X : PV} {g : AutC}

theorem Stable.map_mem_equationsAt (hg : X.Stable g)
    {d : ℕ} {P : MvPolynomial X.ι ℂ} (hp : P ∈ X.equationsAt d) :
    P.map g.toRingHom ∈ X.equationsAt d := by
  obtain ⟨h1,h2⟩ := mem_equationsAt.mp hp
  exact mem_equationsAt.mpr ⟨h1.map _, by rw [← Stable.gal_ev hg, h2, map_zero]⟩

variable (X)

theorem exists_equations_basis (d : ℕ) :
    ∃ b : Basis (Fin (finrank ℂ (X.equationsAt d))) ℂ (X.equationsAt d),
      ∀ g, X.Stable g → ∀ j, (b j).val.map g.toRingHom = (b j).val := by
  obtain ⟨b,hb⟩ := exists_fixed_basis (fun i => (lcoeff ℂ i).comp (X.equationsAt d).subtype)
    (fun P h => Subtype.ext (MvPolynomial.ext _ _ fun i => (h i)))
  refine ⟨b, fun g hg j => MvPolynomial.ext _ _ fun i => (coeff_map ..).trans (hb g ?_ j i)⟩
  exact fun P => ⟨⟨_, Stable.map_mem_equationsAt hg P.prop⟩, fun i => coeff_map g.toRingHom _ _⟩

private theorem finite_equations :
    ∃ s : Finset (MvPolynomial X.ι ℂ), Ideal.span (s : Set _) = X.I ∧
      ∀ P ∈ s, (∃ d, P.IsHomogeneous d) ∧ ∀ g, X.Stable g → P.map g.toRingHom = P := by
  let S := {P | P ∈ X.I ∧ (∃ d, P.IsHomogeneous d) ∧ ∀ g, X.Stable g → P.map g.toRingHom = P}
  have le (d : ℕ) (Q : X.equationsAt d) : Q.val ∈ Ideal.span S := by
    obtain ⟨b,hb⟩ := X.exists_equations_basis d
    let U := Submodule.comap (X.equationsAt d).subtype ((Ideal.span S).restrictScalars ℂ)
    have h : ⊤ ≤ U := by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      obtain ⟨h1,h2⟩ := mem_equationsAt.mp (b j).prop
      exact Ideal.subset_span (s := S) ⟨(mem_I_homogeneous h1).mpr h2, ⟨d,h1⟩, fun g hg => hb g hg j⟩
    exact h (Submodule.mem_top (x := Q))
  have h : Ideal.span S = X.I := by
    refine le_antisymm (Ideal.span_le.mpr fun _ h => h.1) ?_
    intro P hp
    rw [← sum_homogeneousComponent P]
    exact sum_mem fun d _ => le d ⟨_, mem_equationsAt.mpr
      ⟨homogeneousComponent_isHomogeneous d P,
        ev_eq_zero_of_mem_I (homogeneousComponent_mem_I hp d)⟩⟩
  have hfg : (Ideal.span S).FG := IsNoetherian.noetherian _
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp hfg
  exact ⟨s, he.symm.trans h, fun _ hp => (hs hp).2⟩

/-- Finite homogeneous generators compatible with fields of definition. -/
def equations : Finset (MvPolynomial X.ι ℂ) :=
  (finite_equations X).choose

theorem span_equations : Ideal.span (X.equations : Set _) = X.I :=
  (finite_equations X).choose_spec.1

variable {X} {P : MvPolynomial X.ι ℂ}

theorem equations_mem (hp : P ∈ X.equations) : P ∈ X.I := by
  rw [← X.span_equations]
  exact Ideal.subset_span hp

theorem equations_homogeneous (hp : P ∈ X.equations) : ∃ d, P.IsHomogeneous d :=
  ((finite_equations X).choose_spec.2 P hp).1

theorem Stable.map_equations (hg : X.Stable g) (hp : P ∈ X.equations) :
    P.map g.toRingHom = P :=
  ((finite_equations X).choose_spec.2 P hp).2 _ hg

theorem equations_eval (hp : P ∈ X.equations) (x : X) : P.eval (X.coord x) = 0 := by
  simpa using mem_I_cone.mp (equations_mem hp) x 1

theorem cut_equations {u : X.ι → ℂ} (hu : Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Normalized u)
    (hv : ∀ P ∈ X.equations, P.eval u = 0) : ∃ x, X.coord x = u := by
  have h : X.I ≤ RingHom.ker (eval u) := by
    rw [← X.span_equations]
    exact Ideal.span_le.mpr fun P hp => hv P hp
  refine X.cut hu fun d P hp he => ?_
  have he' : X.ev P = 0 := by
    funext x
    change aeval (X.coord x) _ = 0
    rw [aeval_eq_eval, he]
  exact h ((mem_I_homogeneous hp).mpr he')

variable {F : Amb}

theorem Defined.coeff_equations (h : X.Defined F) (hp : P ∈ X.equations) (m : X.ι →₀ ℕ) :
    P.coeff m ∈ F := by
  refine mem_iff_fixed.mpr fun g hg => ?_
  change g.toRingHom _ = _
  rw [← coeff_map, Stable.map_equations (h hg) hp]

theorem defined_of_equations (h : ∀ P ∈ X.equations, ∀ m, P.coeff m ∈ F) : X.Defined F := by
  refine defined_of_exists fun g hg x => cut_equations (SAV.PV.norm_act (X.normalized x) g) fun P hp => ?_
  have e : P.map g.toRingHom = P :=
    MvPolynomial.ext _ _ fun m => (coeff_map ..).trans (hg _ (h P hp m))
  exact calc
    P.eval (g ∘ X.coord x) = g (P.eval (X.coord x)) := by
      have := map_eval g.toRingHom (X.coord x) P
      rw [e] at this
      exact this.symm
    _ = 0 := by rw [equations_eval hp, map_zero]

theorem defined_of_dense (h : @Dense X X.top {x | X.Rat F x}) : X.Defined F := by
  apply defined_of_exists
  intro g hg x
  apply X.cut (SAV.PV.norm_act (X.normalized x) g)
  intro d P hp he
  let Q := P.map g.symm.toRingHom
  have map (v : X.ι → ℂ) : Q.eval v = g.symm (P.eval (g ∘ v)) := by
    have := map_eval g.symm.toRingHom (g ∘ v) P
    rw [show g.symm.toRingHom ∘ (g ∘ v) = v from funext fun i => g.symm_apply_apply _] at this
    exact this.symm
  have hQ : X.ev Q ∈ X.forms d := ⟨_, hp.map _, rfl⟩
  letI := X.top
  have ho : IsOpen (Function.support (X.ev Q)) :=
    TopologicalSpace.GenerateOpen.basic _ ⟨_, _, hQ, rfl⟩
  by_contra hn
  have hx : x ∈ Function.support (X.ev Q) := by
    change aeval _ Q ≠ 0
    rw [aeval_eq_eval, map, map_ne_zero]
    exact hn
  obtain ⟨y,hy,hyr⟩ := h.inter_open_nonempty _ ho ⟨_,hx⟩
  apply hy
  change aeval _ Q = 0
  rw [aeval_eq_eval, map, show g ∘ X.coord y = X.coord y from
    funext fun i => hg _ (hyr i), he, map_zero]

private def finiteCoefficients (X : PV) : Set ℂ :=
  ⋃ P ∈ X.equations, Set.range (fun m => P.coeff m)

private theorem finite_coefficients (X : PV) : (finiteCoefficients X).Finite := by
  classical
  refine X.equations.finite_toSet.biUnion (fun P _ => ?_)
  apply ((P.support.finite_toSet.image (fun m => P.coeff m)).insert 0).subset
  rintro _ ⟨m,rfl⟩
  by_cases hm : P.coeff m = 0
  · exact Or.inl hm
  · exact Or.inr ⟨m, mem_support_iff.mpr hm, rfl⟩

theorem Defined.exists_numberField (h : X.Defined alg) :
    ∃ F : Amb, NumberField F ∧ X.Defined F := by
  have ha : ∀ x ∈ finiteCoefficients X, x ∈ alg := by
    intro x hx
    obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨m,rfl⟩ := hx
    exact Defined.coeff_equations h hP m
  exact ⟨_, numberField_adjoin (finite_coefficients X) ha,
    defined_of_equations fun P hp m => IntermediateField.subset_adjoin _ _
      (Set.mem_iUnion₂.mpr ⟨P,hp,m,rfl⟩)⟩

end SAV.PV
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.AG.CI.BaseFree ====
section
/-!
# Base point free systems

Uniform linear bound for generation of high degree forms, by the
homogeneous bound with fixed equations adjoined.
-/

section

namespace SAV

open MvPolynomial

namespace CI

variable (X : PV)

/-- Fixed homogeneous generators. -/
structure Generators where
  ι : Type
  poly : ι → MvPolynomial X.ι ℂ
  degree : ι → ℕ
  homogeneous (i) : (poly i).IsHomogeneous (degree i)
  span : Ideal.span (Set.range poly) = X.I
  bound : ℕ
  le_bound (i) : degree i ≤ bound

namespace Generators

variable {X} (G : Generators X)

lemma ev (i) : X.ev (G.poly i) = 0 := by
  have h : G.poly i ∈ X.I := by
    rw [← G.span]
    exact Ideal.subset_span ⟨_, rfl⟩
  exact PV.ev_eq_zero_of_mem_I h

lemma cut {u : X.ι → ℂ} (hu : u ≠ 0) (hv : ∀ i, eval u (G.poly i) = 0) :
    ∃ (x : X) (c : ℂ), u = c • X.coord x := by
  have hk : X.I ≤ RingHom.ker (eval u) := by
    rw [← G.span, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact hv i
  refine X.cut_smul hu fun d p hp hv => hk ?_
  exact (PV.mem_I_homogeneous hp).mpr (funext fun x => (X.ev_apply p x).trans (hv x))

lemma join_homogeneous {κ : Type*} {P : κ → MvPolynomial X.ι ℂ} {d : κ → ℕ}
    (hP : ∀ i, (P i).IsHomogeneous (d i)) :
    ∀ i, (Sum.elim G.poly P i).IsHomogeneous (Sum.elim G.degree d i) := by
  rintro (i | i)
  · exact G.homogeneous i
  · exact hP i

lemma ev_mul_span {κ : Type*} {P : κ → MvPolynomial X.ι ℂ} {d : κ → ℕ}
    {f : κ → X → ℂ} (hP : ∀ i, (P i).IsHomogeneous (d i))
    (he : ∀ i, X.ev (P i) = f i)
    {m : ℕ} {p : MvPolynomial X.ι ℂ} (hp : p.IsHomogeneous m)
    (h : p ∈ Ideal.span (Set.range (Sum.elim G.poly P))) :
    X.ev p ∈ Submodule.span ℂ {g | ∃ i, ∃ q ∈ X.forms (m - d i), g = q * f i} := by
  refine hom_induction (P := fun p => X.ev p ∈ Submodule.span ℂ {g | ∃ i, ∃ q ∈ X.forms (m - d i), g = q * f i}) (G.join_homogeneous hP) hp h ?_ ?_ ?_
  · rw [map_zero]
    exact zero_mem _
  · intro _ _ a b
    rw [map_add]
    exact add_mem a b
  · rintro (i | i) n q hn hq <;> rw [map_mul]
    · rw [Sum.elim_inl, G.ev, mul_zero]
      exact zero_mem _
    · rw [Sum.elim_inr, he]
      refine Submodule.subset_span ⟨i, _, ?_, rfl⟩
      rw [Sum.elim_inr] at hn
      rw [← hn, Nat.add_sub_cancel]
      exact X.ev_mem hq

lemma baseFree {κ : Type*} {d : κ → ℕ} {D m : ℕ} {f : κ → X → ℂ}
    (hG : G.bound ≤ D) (hd : ∀ i, d i ≤ D) (hm : Fintype.card X.ι * D < m)
    (hf : ∀ i, f i ∈ X.forms (d i)) (hz : ∀ x, ∃ i, f i x ≠ 0) :
    X.forms m ≤ Submodule.span ℂ {p | ∃ i, ∃ q ∈ X.forms (m - d i), p = q * f i} := by
  choose P hP hPe using fun i => X.mem_forms.mp (hf i)
  let Q := Sum.elim G.poly P
  let e := Sum.elim G.degree d
  have he : ∀ i, e i ≤ D := by
    rintro (i | i)
    · exact (G.le_bound i).trans hG
    · exact hd i
  have hzero : ∀ u, (∀ i, eval u (Q i) = 0) → u = 0 := by
    intro u h
    by_contra hu
    obtain ⟨x,c,rfl⟩ := G.cut hu fun i => h (.inl i)
    have hc : c ≠ 0 := by rintro rfl; exact hu (zero_smul ..)
    obtain ⟨i,hi⟩ := hz x
    have hi' : eval (c • X.coord x) (P i) = 0 := h (.inr i)
    rw [(hP i).eval_smul, ← X.ev_apply, hPe] at hi'
    exact mul_ne_zero (pow_ne_zero _ hc) hi hi'
  intro g hg
  obtain ⟨p, hp, rfl⟩ := X.mem_forms.mp hg
  refine G.ev_mul_span hP hPe hp (macaulay_mem (G.join_homogeneous hP) he hzero ?_ hp)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hm

end Generators

instance : Nonempty (Generators X) := by
  choose d hd using fun p : X.equations => PV.equations_homogeneous p.property
  refine ⟨⟨X.equations, Subtype.val, d, hd, ?_, Finset.univ.sup d, ?_⟩⟩
  · simpa using X.span_equations
  · exact fun i => Finset.le_sup (f := d) (Finset.mem_univ i)

end CI

namespace PV

variable (X : PV)

lemma exists_baseFree_mixed :
    ∃ c : ℕ, 0 < c ∧ ∀ {ι : Type} {d : ι → ℕ} {D m : ℕ} {f : ι → X → ℂ},
      0 < D → (∀ i, d i ≤ D) → c * D ≤ m → (∀ i, f i ∈ X.forms (d i)) →
      (∀ x, ∃ i, f i x ≠ 0) →
      X.forms m ≤ Submodule.span ℂ {p | ∃ i, ∃ q ∈ X.forms (m - d i), p = q * f i} := by
  obtain ⟨G⟩ : Nonempty (CI.Generators X) := inferInstance
  refine ⟨Fintype.card X.ι * (G.bound + 1) + 1, Nat.succ_pos _, ?_⟩
  intro ι d D m f hD hd hm hf hz
  refine G.baseFree (D := (G.bound + 1) * D) ?_ (fun i => ?_) ?_ hf hz
  · exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ hD)
  · exact (hd i).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · rw [← mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hD) hm

/-- Base point free systems of forms of degree `d` generate in all degrees above a
fixed linear bound in `d`. -/
lemma exists_baseFree :
    ∃ c : ℕ, 0 < c ∧ ∀ {ι : Type} {d m : ℕ} {f : ι → X → ℂ},
      0 < d → c * d ≤ m → (∀ i, f i ∈ X.forms d) → (∀ x, ∃ i, f i x ≠ 0) →
      X.forms m ≤ Submodule.span ℂ {p | ∃ i, ∃ q ∈ X.forms (m - d), p = q * f i} := by
  obtain ⟨c, hc, h⟩ := X.exists_baseFree_mixed
  exact ⟨c, hc, fun hd => h hd (fun _ => le_rfl)⟩

end PV
end SAV
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Polar.Proof ====
section
namespace SAV.Polar

open MvPolynomial

lemma equations_nonempty (X : PV) : Nonempty (Equations X) := by
  choose d hd using fun p : X.equations => PV.equations_homogeneous p.property
  exact ⟨{
    ι := X.equations
    f := Subtype.val
    degree := d
    hom := hd
    van := fun p => PV.equations_eval p.property
    test := fun x j v => by
      rw [SAV.PV.mem_tangent_of_generators X (SAV.PV.span_equations X)
        (fun _ hp => PV.equations_homogeneous hp)]
      simp
  }⟩

/-- One exponent per variety. -/
lemma certificate [SmoothKit] (X : AV) :
    ∃ C : ℕ, ∀ {d : ℕ} {T : Type} [Fintype T] (F : Family X.toPV (Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)) T d),
      ∃ p : MvPolynomial (Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) × T) ℂ, p ≠ 0 ∧ p.totalDegree ≤ (d + 2) ^ C ∧
        ∀ a, eval a p ≠ 0 → F.Good a := by
  obtain ⟨E⟩ := equations_nonempty X.toPV
  haveI : Finite E.ι := E.finite
  obtain ⟨B, hB⟩ := (Set.finite_range E.degree).bddAbove
  obtain ⟨c, hc, span⟩ := SAV.PV.exists_baseFree X.toPV
  let n := Fintype.card X.ι
  let D := fun d => d + 1 + n * (B + d)
  have hD : Growth D :=
    .add (.add .id (.const 1)) (.mul (.const n) (.add (.const B) .id))
  have hg : Growth (fun d => (c * D d + 1) ^ n * (n + 1)) :=
    .mul (.pow (.add (.mul (.const c) hD) (.const 1)) n) (.const _)
  obtain ⟨C, hC⟩ := hg
  refine ⟨C, ?_⟩
  intro d T _ F
  obtain ⟨a, ha⟩ := F.exists_good E fun x => by
    rw [Fintype.card_fin]
    exact Conjectures.Bsd.ShaAvApproxBaseV1.SmoothKit.dim X x (X.toPV.lead x) (by rw [SAV.PV.coord_lead]; exact one_ne_zero)
  have hpos : 0 < D d := by unfold D; omega
  obtain ⟨p, hp, hd, hp'⟩ := eliminate (D := D d) X.toPV F.GoodAt
    (fun _ _ h => F.detect E B (fun e => hB ⟨e, rfl⟩) h) a ha
    (c * D d) (Nat.le_mul_of_pos_left _ hc)
    (fun _ => span hpos le_rfl)
  exact ⟨p, fun h => hp (by rw [h, map_zero]), hd.trans (hC d), hp'⟩

lemma bertini_proof [SmoothKit] : Conjectures.Bsd.ShaAvApproxBaseV1.BertiniTheory where
  bertini X := by
    obtain ⟨C, hC⟩ := certificate X
    refine ⟨C, ?_⟩
    intro d T _ f u hf hu hfree v hv s hs hsep hsize
    choose P hP heP using fun j => (SAV.PV.mem_forms (X := X.toPV)).mp (hf j)
    choose Q hQ heQ using fun i => (SAV.PV.mem_forms (X := X.toPV)).mp (hu i)
    let F : Family X.toPV (Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)) T d := {
      u := Q
      f := P
      hu := hQ
      hf := hP
      free := fun x => by
        simp only [← SAV.PV.ev_apply, heQ]
        exact hfree x
    }
    obtain ⟨p, hp, hd, hp'⟩ := hC F
    obtain ⟨a, ha, ha'⟩ := avoid v hv s hs hsep p hp (hd.trans_lt hsize)
    refine ⟨Function.curry a, fun j i => ha (j, i), fun b hb x hx => ?_⟩
    let c := Function.uncurry b
    have hgood := hp' c (ha' c (fun t => hb t.1 t.2))
    have he (j) : X.ev (F.P c j) = f j + ∑ i, b j i • u i := by
      simp [Family.P, F, c, heP, heQ]
    obtain ⟨k, hk, hk'⟩ := hgood x (fun j => by rw [← SAV.PV.ev_apply, he]; exact hx j)
    exact (SAV.PV.transverseAt_iff_chart (X := X.toPV) (F.hom c) he hx hk).mpr hk'

end SAV.Polar
end

end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
