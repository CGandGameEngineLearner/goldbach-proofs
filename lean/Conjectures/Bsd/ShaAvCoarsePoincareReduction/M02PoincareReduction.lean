import Conjectures.Bsd.ShaAvCoarsePoincareReduction.M01PoincareReduction

/-!
Isolated port part 2/3 (30 upstream modules).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarsePoincareReduction

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Rank ===
section
/-! # Openness of rank conditions -/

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
section

/-!
# Galois action on coordinates and sections
-/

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
section
/-!
# Standard projective embeddings of abelian varieties

This lightweight interface records the addition and multiplication polynomials
we use, including their descent and the scalar identities expressing compatibility
of the underlying rigidified line bundle isomorphisms.

The construction (`ShaAV.Line.StandardProof`) proves `AV.Standard` whenever the
embedding is full with symmetric O(1), using the theorem of the cube.
-/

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

-- === BEGIN OAI.NumberTheory.ShaAV.Poincare.Simple ===
section
/-!
# Simple abelian varieties

We only need simplicity in the form: every proper closed subgroup is finite.
-/


namespace SAV.AV

/-- Nontrivial; every proper closed subgroup is finite. -/
class Simple (X : AV) : Prop where
  nontrivial : Nontrivial X
  finite (H : AddSubgroup X) (hc : X.IsClosed H) (hne : H ≠ ⊤) : (H : Set X).Finite

variable {X Y : AV}

/-- Simplicity passes along a continuous additive isomorphism. -/
lemma simple_of_equiv [X.Simple] (e : X ≃+ Y)
    (he : ∀ s, Y.IsClosed s → X.IsClosed (e ⁻¹' s)) :
    Y.Simple where
  nontrivial := by
    have : Nontrivial X := Simple.nontrivial
    exact e.injective.nontrivial
  finite H hc hne := by
    have hpre := Simple.finite (X := X) (H.comap e.toAddMonoidHom) (he _ hc) (by
      intro h
      apply hne
      refine top_unique fun y _ ↦ ?_
      obtain ⟨x, rfl⟩ := e.surjective y
      change x ∈ H.comap e.toAddMonoidHom
      rw [h]
      trivial)
    exact (hpre.image e).subset fun y hy ↦ by
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, hy, rfl⟩

end SAV.AV
end
-- === END OAI.NumberTheory.ShaAV.Poincare.Simple ===

-- === BEGIN OAI.NumberTheory.ShaAV.Smooth.Basic ===
section
/-!
# Linear parameters at the identity of an abelian variety

We measure dimension directly by the identity tangent space.
`Params` bundles a linear projection in the canonical affine chart at the identity,
whose differential gives coordinates on the tangent space.
-/

noncomputable section

namespace SAV.AV

variable (X : AV)

/-- Denominator coordinate for the identity chart. -/
def den : X.ι := X.lead 0

/-- Dimension: dimension of the identity tangent space. -/
def g : ℕ := Module.finrank ℂ (X.tangent 0 X.den)

@[simp] theorem coord_zero_den : X.coord 0 X.den = 1 :=
  (X.normalized 0).choose_spec.1

/-- Linear parameters at the identity. -/
structure Params where
  mat : Fin X.g → X.ι → ℂ
  center : ∀ a, ∑ j, mat a j * X.coord 0 j = 0
  sep : ∀ v ∈ X.tangent 0 X.den, (∀ a, ∑ j, mat a j * v j = 0) → v = 0

namespace Params

variable {X} (p : X.Params)

/-- Parameter values. Used where denominator coordinate is nonzero. -/
def eval (x : X) (a : Fin X.g) : ℂ :=
  ∑ j, p.mat a j * (X.coord x j / X.coord x X.den)

@[simp] theorem eval_zero : p.eval 0 = 0 := by
  funext a
  simp [eval, p.center]

/-- Parameters regular at a center: denominator nonzero and parameters
separate tangent vectors. -/
def Reg (x : X) : Prop :=
  X.coord x X.den ≠ 0 ∧
    ∀ v ∈ X.tangent x X.den, (∀ a, ∑ j, p.mat a j * v j = 0) → v = 0

theorem reg_zero : p.Reg 0 :=
  ⟨by simp, p.sep⟩

/-- Coefficients defined over a subfield. -/
def Defined (F : IntermediateField ℚ ℂ) : Prop :=
  ∀ a j, p.mat a j ∈ F

theorem Defined.mono {p : X.Params} {F K : IntermediateField ℚ ℂ} (h : p.Defined F)
    (hle : F ≤ K) : p.Defined K :=
  fun a j => hle (h a j)

end Params
end SAV.AV
end
end
-- === END OAI.NumberTheory.ShaAV.Smooth.Basic ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Action ===
section
/-!
# Actions and twists

We use the ambient-field convention of the earlier Sha proof: all
automorphisms of ℂ over a subfield, and local field embeddings by
means of isomorphisms ℂ ≃ ℂ_p. We model twists by modifying the
Galois action on points. Only local solubility at finite places is
required here.

This file concerns an additive group `X` with action by the
automorphisms fixing `F`. We also use general actions in this setting
to state results about fields of definition once for twisted and
untwisted points.

Adapted from `ShaFiniteness.Twist`, `ShaFiniteness.Descent`.
-/

noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness

variable {F K : Amb} {X Y : Type*}

/-- Action of automorphisms of ℂ fixing `F`. -/
structure Action (F : Amb) (X : Type*) where
  act : fixer F → X → X
  act_one (x) : act 1 x = x
  act_mul (g h) (x) : act (g*h) x = act g (act h x)

namespace Action

variable (A : Action F X)

/-- Fixed by automorphisms fixing both F and K. -/
def Defined (K : Amb) (x : X) : Prop :=
  ∀ g : fixer F, Fixes g.val K → A.act g x = x

/-- The point has open stabilizer (smoothness in the sense of smooth representations). -/
def Smooth (x : X) : Prop :=
  ∃ K : Amb, NumberField K ∧ A.Defined K x

/-- Orbit over K. -/
def orbit (K : Amb) (x : X) : Set X :=
  {y | ∃ g : fixer F, Fixes g.val K ∧ A.act g x = y}

/-- Field of definition (when smooth), relative to F ⊔ K. -/
def field (K : Amb) (x : X) : Amb :=
  ⨅ (L : Amb) (_ : F ≤ L) (_ : K ≤ L) (_ : A.Defined L x), L

/-- Base change. -/
def rest (h : F ≤ K) : Action K X where
  act g := A.act ⟨g.val, fixer_le.mpr h g.property⟩
  act_one := A.act_one
  act_mul g i := A.act_mul ⟨_, fixer_le.mpr h g.property⟩ ⟨_, fixer_le.mpr h i.property⟩

end Action

/-- Additive group with action. -/
structure GAction (F : Amb) (X : Type*) [AddCommGroup X] extends Action F X where
  act_add (g) (x y) : act g (x + y) = act g x + act g y

variable [AddCommGroup X]

namespace GAction

variable (A : GAction F X)

/-- Base change. -/
def rest (h : F ≤ K) : GAction K X where
  toAction := A.toAction.rest h
  act_add _ := A.act_add _

/-- Action bundled as an additive homomorphism. -/
def actHom (g : fixer F) : X →+ X where
  toFun := A.act g
  map_zero' := add_left_cancel (show A.act g 0 + A.act g 0 = A.act g 0 + 0 by
    rw [← A.act_add, add_zero, add_zero])
  map_add' := A.act_add g

/-- Coboundary. -/
def boundary : X →+ (fixer F → X) where
  toFun x g := A.act g x - x
  map_zero' := funext fun g => by change A.actHom g 0 - 0 = 0; simp
  map_add' x y := funext fun g => by
    change A.act g (x+y) - (x+y) = A.act g x - x + (A.act g y - y)
    rw [A.act_add]
    abel

/-- All functions on the automorphism group modulo coboundaries. -/
abbrev Class := (fixer F → X) ⧸ A.boundary.range

def mkClass : (fixer F → X) →+ A.Class := QuotientAddGroup.mk' _

end GAction

/-- Twisted action, locally soluble at every finite place, with chosen centers. -/
structure Twist (A : GAction F X) extends Action F X where
  act_add_auto (g) (x y) : act g (x+y) = act g x + A.act g y
  smooth_zero : toAction.Smooth 0
  ctr {p : Nat.Primes} : Pad p → X
  cov {p} (e e' : Pad p) (g : fixer F) (h : ∀ z, ‖e' (g.val z)‖ = ‖e z‖) :
    act g (ctr e) = ctr e'
  defined_ctr {p} (e : Pad p) : toAction.Defined (padQ e) (ctr e)

namespace Twist

variable {A : GAction F X} (T : Twist A)

/-- Cocycle. -/
def coc (g : fixer F) : X := T.act g 0

def Killed (m : ℕ) : Prop := ∀ g, m • T.coc g = 0

/-- Class of cocycle modulo coboundaries. -/
def toClass : A.Class := A.mkClass T.coc

/-- Period of twist. -/
def period : ℕ := addOrderOf T.toClass

/-- Every finite set containing a twisted orbit has large cardinality. -/
def Hard (r : ℝ) : Prop :=
  ∀ (x : X) (S : Finset X), (∀ g, T.act g x ∈ S) → r ≤ S.card

end Twist

/-- There are twists of arbitrarily large period. -/
def GAction.Unbounded (A : GAction F X) : Prop :=
  ∀ n : ℕ, ∃ T : Twist A, n ≤ T.period

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Action ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Sections ===
section
/-!
# Sections and the Picard group
-/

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
def Γ (L : X.Line) : Submodule ℂ (X → ℂ) where
  carrier := {f | ∀ x, L.RegAt x f}
  zero_mem' x := RegAt.zero L x; add_mem' hf hg x := (hf x).add (hg x)
  smul_mem' c _ hf x := (hf x).smul c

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
section
/-!
# The linear kernel test

A specialization of `detect`. Unknowns are tuples of functions `v i` on a set `X`, lying
in a fixed finite-dimensional space `S`. The equations are pointwise proportionality
to a prescribed tuple `t`; we also have some test points `a` where the values are given.

In the application, `X` is a projective variety, `S` is a space of forms, and `t` is a
tuple of sections of the same degree twisted by an inverse line bundle. Solutions
correspond to sections of the line bundle if the tuple has no basepoints.
-/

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
section
/-! # Noetherian property and consequences -/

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
section
/-! # Morphisms into products -/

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

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Proj ===
section
/-! # Projective space -/

noncomputable section


namespace SAV.PV

/-- Projective space on coordinates `ι`. -/
abbrev proj (ι : Type) [Fintype ι] [LinearOrder ι] : PV where
  pts := {u : ι → ℂ // Normalized u}
  ι := ι
  coord := Subtype.val
  coord_injective := Subtype.val_injective
  normalized u := u.2
  cut hu _ := ⟨⟨_,hu⟩,rfl⟩

/-- Affine coordinate of the projective line. -/
def affine (t : ℂ) : proj (Fin 2) :=
  ⟨fun i => if i = 0 then 1 else t,0,rfl,fun _ hj => (not_lt_bot hj).elim⟩

@[simp] theorem coord_affine_zero (t : ℂ) : (proj (Fin 2)).coord (affine t) 0 = 1 := rfl

@[simp] theorem coord_affine_one (t : ℂ) : (proj (Fin 2)).coord (affine t) 1 = t := rfl

theorem affine_injective : Function.Injective affine :=
  fun _ _ h => congrArg ((proj (Fin 2)).var 1) h

/-- The point at infinity. -/
def infinity : proj (Fin 2) :=
  ⟨fun i => if i = 0 then 0 else 1,1,rfl,fun j hj => if_pos (by omega)⟩

@[simp] theorem coord_infinity_zero : (proj (Fin 2)).coord infinity 0 = 0 := rfl
@[simp] theorem coord_infinity_one : (proj (Fin 2)).coord infinity 1 = 1 := rfl

theorem affine_ne_infinity (t : ℂ) : affine t ≠ infinity :=
  fun h => one_ne_zero (α := ℂ) (congrArg ((proj (Fin 2)).var 0) h)

/-- Scalar regular functions as maps to the projective line. -/
theorem reg_affine (X : PV) {f : X → ℂ} :
    X.Reg (proj (Fin 2)) (fun x => affine (f x)) ↔ ∀ x, X.RegAt x f := by
  constructor
  · intro h x
    obtain ⟨d,g,hx,hg⟩ := h x
    refine ⟨d,g,?_,hx,hg 1⟩
    simpa using show g * 1 ∈ X.forms d from hg 0
  · intro h x
    obtain ⟨d,g,hg,hx,hf⟩ := h x
    refine ⟨d,g,hx,?_⟩
    intro i
    change Fin 2 at i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · change g * 1 ∈ _
      rwa [mul_one]
    · exact hf

end SAV.PV
end
end
-- === END OAI.NumberTheory.ShaAV.PV.Proj ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Sub ===
section
/-! # Projective subspaces -/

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
section
/-!
# Galois-equivariant polynomial representatives

For each degree we fix a section of the evaluation map, i.e. a choice of
homogeneous polynomial representative of each form on a PV. This choice
is linear and commutes with all ambient automorphisms preserving the PV.
Indeed, we can insist that coefficients at certain pivot monomials vanish.
-/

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

/-- Every AV allows a projective reembedding satisfying the Standard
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

-- === BEGIN OAI.NumberTheory.ShaAV.Torus.API ===
section
/-!
# Interface to torus uniformization for torsion
-/

noncomputable section

namespace SAV

def AV.torsion (X : AV) (n : ℕ) : AddSubgroup X := (nsmulAddMonoidHom n).ker

theorem AV.mem_torsion (X : AV) (n : ℕ) (x : X) : x ∈ X.torsion n ↔ n • x = 0 := Iff.rfl

class TorusKit : Prop where
  torus (X : AV) : ∃ e : X ≃+ Torus X.g, @Continuous _ _ _ X.toPV.top e.symm

namespace AV

variable [hT : TorusKit] (X : AV)
include hT

theorem nsmul_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective fun x : X => n • x :=
  Torus.nsmul_surjective (TorusKit.torus X).choose n hn

theorem g_pos_iff : 0 < X.g ↔ Nontrivial X :=
  Torus.pos_iff (TorusKit.torus X).choose

def torsionEquiv (n : ℕ) (hn : 0 < n) :
    X.torsion n ≃+ (Fin (2 * X.g) → ZMod n) :=
  Torus.torsionEquiv (TorusKit.torus X).choose n hn

theorem torsion_card (n : ℕ) (hn : 0 < n) :
    Nat.card (X.torsion n) = n ^ (2 * X.g) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [Nat.card_congr (X.torsionEquiv n hn).toEquiv]
  simp [Nat.card_eq_fintype_card]

instance torsion_finite (n : ℕ) [NeZero n] : Finite (X.torsion n) :=
  Finite.of_equiv _ (X.torsionEquiv n (NeZero.pos n)).toEquiv.symm

theorem dense_torsion (ℓ : ℕ) (hl : 1 < ℓ) (s : Set X) (hs : X.IsClosed s)
    (ht : ∀ (m : ℕ) (x : X), (ℓ ^ m) • x = 0 → x ∈ s) :
    s = Set.univ := by
  letI := X.toPV.top
  obtain ⟨e,he⟩ := TorusKit.torus X
  have hs' : {x : Torus X.g | ∃ m : ℕ, (ℓ ^ m) • x = 0} ⊆ e.symm ⁻¹' s := by
    rintro x ⟨m,hx⟩
    exact ht m _ (by rw [← map_nsmul, hx, map_zero])
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨x,rfl⟩ := e.symm.surjective x
  exact closure_minimal hs' (hs.preimage he) (Torus.dense_torsion X.g ℓ hl x)

theorem dense_torsion' {d : ℕ} {f : X → ℂ} (hf : f ∈ X.forms d)
    (h : ∀ x : X, IsOfFinAddOrder x → f x = 0) :
    f = 0 := by
  have hclose : X.IsClosed (Function.support f)ᶜ := by
    letI := X.toPV.top
    apply isOpen_compl_iff.mp
    rw [compl_compl]
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨d,f,hf,rfl⟩
  have ht (m : ℕ) (x : X) (hx : (2 ^ m : ℕ) • x = 0) :
      x ∈ (Function.support f)ᶜ := by
    exact not_not.mpr (h x (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, by positivity, hx⟩))
  have he := X.dense_torsion 2 (by decide) _ hclose ht
  funext x
  exact not_not.mp (show x ∈ (Function.support f)ᶜ from he.symm ▸ Set.mem_univ _)

end AV
end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Torus.API ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Basic ===
section
/-!
# Basic API for actions and twists

Adapted from `ShaFiniteness.Twist.Basic`.
-/

noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness

variable {F K L : Amb} {X Y : Type*} {x y : X}

/-- Inclusion on automorphism groups. -/
def incl (h : F ≤ K) : fixer K →* fixer F :=
  Subgroup.inclusion (fixer_le.mpr h)

@[simp] lemma incl_val (h : F ≤ K) (g : fixer K) : (incl h g).val = g.val := rfl

namespace Action

variable (A : Action F X)


@[simp] lemma act_inv_act (g : fixer F) (x : X) :
    A.act g⁻¹ (A.act g x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

@[simp] lemma act_act_inv (g : fixer F) (x : X) :
    A.act g (A.act g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

lemma act_injective (g : fixer F) : Function.Injective (A.act g) :=
  (Function.LeftInverse.injective <| A.act_inv_act g)

open scoped Classical in
/-- Extension by identity for automorphisms not fixing `F`. -/
def actAll (g : AutC) : X → X :=
  if h : Fixes g F then A.act ⟨g, h⟩ else id

lemma actAll_eq {g : AutC} (h : Fixes g F) : A.actAll g = A.act ⟨g, h⟩ :=
  dif_pos h

@[simp] lemma actAll_val (g : fixer F) : A.actAll g.val = A.act g :=
  A.actAll_eq g.property

lemma rest_act (h : F ≤ K) (g : fixer K) :
    (A.rest h).act g = A.act (incl h g) := rfl

variable {A}

lemma Defined.mono (hx : A.Defined K x) (h : K ≤ L) : A.Defined L x :=
  fun g hg => hx g (hg.mono h)

lemma Defined.act_eq (hx : A.Defined F x) (g : fixer F) : A.act g x = x :=
  hx g g.property

lemma defined_iff : A.Defined F x ↔ ∀ g, A.act g x = x :=
  ⟨Defined.act_eq, fun h g _ => h g⟩

lemma Defined.act_congr (hx : A.Defined K x) {g g' : fixer F}
    (h : ∀ z ∈ K, g.val z = g'.val z) : A.act g x = A.act g' x := by
  apply A.act_injective g⁻¹
  rw [act_inv_act, ← act_mul]
  exact (hx (g⁻¹ * g') (mem_fixer_iff.mpr h)).symm

lemma Defined.act (hx : A.Defined K x) (g : fixer F) :
    A.Defined (K.map g.val.toRingHom.toRatAlgHom) (A.act g x) :=
  fun _ h => by
    rw [← act_mul]
    exact hx.act_congr fun z hz => h _ ⟨z,hz,rfl⟩

lemma Defined.smooth [NumberField K] (hx : A.Defined K x) : A.Smooth x :=
  ⟨K, inferInstance, hx⟩

lemma Smooth.act (hx : A.Smooth x) (g : fixer F) : A.Smooth (A.act g x) := by
  obtain ⟨K, _, h⟩ := hx
  exact (h.act g).smooth

lemma Smooth.alg (hx : A.Smooth x) : A.Defined alg x := by
  obtain ⟨K, _, h⟩ := hx
  exact h.mono (le_alg _)

lemma exists_common {ι : Type*} [Finite ι] (x : ι → X) (h : ∀ i, A.Smooth (x i)) :
    ∃ K : Amb, NumberField K ∧ ∀ i, A.Defined K (x i) := by
  choose K hK hd using h
  exact ⟨⨆ i, K i, inferInstance, fun i => (hd i).mono (le_iSup K i)⟩

lemma Defined.rest (hx : A.Defined L x) (h : F ≤ K) : (A.rest h).Defined L x :=
  fun g hg => hx (incl h g) hg

lemma Smooth.rest (hx : A.Smooth x) (h : F ≤ K) : (A.rest h).Smooth x := by
  obtain ⟨_, _, h'⟩ := hx
  exact (h'.rest h).smooth

lemma defined_rest_iff (h : F ≤ K) : (A.rest h).Defined L x ↔ A.Defined (K ⊔ L) x :=
  ⟨fun hx g hg => hx ⟨g.val, (fixes_sup.mp hg).1⟩ (fixes_sup.mp hg).2,
    fun hx g hg => hx (incl h g) (fixes_sup.mpr ⟨g.property, hg⟩)⟩

lemma smooth_rest_iff [NumberField K] (h : F ≤ K) :
    (A.rest h).Smooth x ↔ A.Smooth x := by
  refine ⟨?_, fun hx => hx.rest h⟩
  rintro ⟨_, _, hx⟩
  exact ((defined_rest_iff h).mp hx).smooth

lemma Defined.map (hx : A.Defined K x) {B : Action F Y} (f : X → Y)
    (hf : ∀ g z, f (A.act g z) = B.act g (f z)) : B.Defined K (f x) :=
  fun g hg => by rw [← hf, hx g hg]

lemma Smooth.map (hx : A.Smooth x) {B : Action F Y} (f : X → Y)
    (hf : ∀ g z, f (A.act g z) = B.act g (f z)) : B.Smooth (f x) := by
  obtain ⟨_, _, hx⟩ := hx
  exact (hx.map f hf).smooth

end Action

variable [AddCommGroup X] (A : GAction F X)

namespace GAction

@[simp] lemma actHom_apply (g : fixer F) (x : X) : A.actHom g x = A.act g x := rfl

@[simp] lemma act_zero (g : fixer F) : A.act g 0 = 0 := (A.actHom g).map_zero

lemma act_neg (g : fixer F) (x : X) : A.act g (-x) = -A.act g x := (A.actHom g).map_neg _

lemma act_sub (g : fixer F) (x y : X) :
    A.act g (x-y) = A.act g x - A.act g y :=
  (A.actHom g).map_sub _ _

lemma act_nsmul (g : fixer F) (n : ℕ) (x : X) : A.act g (n • x) = n • A.act g x :=
  map_nsmul (A.actHom g) _ _

lemma act_zsmul (g : fixer F) (n : ℤ) (x : X) : A.act g (n • x) = n • A.act g x :=
  map_zsmul (A.actHom g) _ _

lemma defined_zero (K : Amb) : A.Defined K 0 :=
  fun g _ => A.act_zero g

/-- Subgroup of points defined over the composite `F ⊔ K`. -/
def fixed (K : Amb) : AddSubgroup X where
  carrier := {x | A.Defined K x}; add_mem' hx hy g hg := by rw [act_add, hx g hg, hy g hg]
  zero_mem' := A.defined_zero K
  neg_mem' hx g hg := by rw [act_neg, hx g hg]

lemma smooth_zero : A.Smooth 0 := (A.defined_zero ⊥).smooth

end GAction

variable {A}

namespace Action

lemma Defined.add (hx : A.Defined K x) (hy : A.Defined K y) : A.Defined K (x + y) :=
  (A.fixed K).add_mem hx hy

lemma Defined.neg (hx : A.Defined K x) : A.Defined K (-x) :=
  (A.fixed K).neg_mem hx

lemma Defined.sub (hx : A.Defined K x) (hy : A.Defined K y) : A.Defined K (x - y) :=
  (A.fixed K).sub_mem hx hy

lemma Defined.nsmul (hx : A.Defined K x) (n : ℕ) : A.Defined K (n • x) :=
  (A.fixed K).nsmul_mem hx n

lemma Defined.zsmul (hx : A.Defined K x) (n : ℤ) : A.Defined K (n • x) :=
  (A.fixed K).zsmul_mem hx n

lemma Smooth.add (hx : A.Smooth x) (hy : A.Smooth y) : A.Smooth (x + y) := by
  obtain ⟨K, _, hx⟩ := hx
  obtain ⟨L, _, hy⟩ := hy
  exact ((hx.mono le_sup_left).add (hy.mono le_sup_right)).smooth

lemma Smooth.neg (hx : A.Smooth x) : A.Smooth (-x) := by
  obtain ⟨_, _, hx⟩ := hx
  exact hx.neg.smooth

lemma Smooth.sub (hx : A.Smooth x) (hy : A.Smooth y) : A.Smooth (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma Smooth.nsmul (hx : A.Smooth x) (n : ℕ) : A.Smooth (n • x) :=
  hx.map _ (fun g x => (A.act_nsmul g n x).symm)

lemma Smooth.zsmul (hx : A.Smooth x) (n : ℤ) : A.Smooth (n • x) :=
  hx.map _ (fun g x => (A.act_zsmul g n x).symm)

end Action

namespace Twist

variable (T : Twist A) {p : Nat.Primes}

lemma act_apply (g : fixer F) (x : X) : T.act g x = T.coc g + A.act g x := by
  simpa only [zero_add, coc] using T.act_add_auto g 0 x

lemma coc_mul (g h : fixer F) : T.coc (g*h) = T.coc g + A.act g (T.coc h) :=
  (T.act_mul g h 0).trans (T.act_apply g _)

@[simp] lemma coc_one : T.coc 1 = 0 := T.act_one 0

lemma act_sub_auto (g : fixer F) (x y : X) :
    T.act g (x-y) = T.act g x - A.act g y := by
  rw [sub_eq_add_neg, act_add_auto, A.act_neg, sub_eq_add_neg]

lemma sub_act (g : fixer F) (x y : X) :
    T.act g x - T.act g y = A.act g (x-y) := by
  rw [act_apply, act_apply, A.act_sub]
  abel

lemma defined_iff (h : T.Defined K 0) : T.Defined K x ↔ A.Defined K x :=
  forall_congr' fun g => forall_congr' fun hg => by
    rw [act_apply, show T.coc g = 0 from h g hg, zero_add]

lemma smooth_iff : T.Smooth x ↔ A.Smooth x := by
  obtain ⟨K, _, h⟩ := T.smooth_zero
  constructor
  · rintro ⟨L, _, hx⟩
    exact ((T.defined_iff (h.mono le_sup_left)).mp (hx.mono le_sup_right)).smooth
  · rintro ⟨L, _, hx⟩
    exact ((T.defined_iff (h.mono le_sup_left)).mpr (hx.mono le_sup_right)).smooth

lemma coc_smooth (g : fixer F) : A.Smooth (T.coc g) :=
  T.smooth_iff.mp (T.smooth_zero.act g)

lemma ctr_eq {e e' : Pad p} (h : ∀ z, ‖e z‖ = ‖e' z‖) : T.ctr e = T.ctr e' := by
  simpa only [Action.act_one] using T.cov e e' 1 (fun z => (h z).symm)

end Twist

namespace Action

variable {T : Twist A}

lemma Defined.add_auto (hx : T.Defined K x) (hy : A.Defined K y) :
    T.Defined K (x + y) :=
  fun g hg => by rw [T.act_add_auto, hx g hg, hy g hg]

lemma Defined.sub_auto (hx : T.Defined K x) (hy : A.Defined K y) :
    T.Defined K (x - y) :=
  fun g hg => by rw [T.act_sub_auto, hx g hg, hy g hg]

lemma Defined.sub_twist (hx : T.Defined K x) (hy : T.Defined K y) :
    A.Defined K (x - y) :=
  fun g hg => by rw [← T.sub_act, hx g hg, hy g hg]

end Action

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Basic ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Basic ===
section
/-!
# The hyperplane line bundle
-/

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
section
/-!
# Uniqueness up to constants
-/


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
section
/-!
# Group operations on regular maps to abelian varieties
-/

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
def maps (X : AV) (Y : PV) : AddSubgroup (Y → X) where
  carrier := {f | Y.Reg X f}; add_mem' := PV.Reg.add
  neg_mem' := PV.Reg.neg
  zero_mem' := PV.Reg.zero _ _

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
section
/-! # Irreducibility of the Segre product -/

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
section
/-!
# Closed projection

For a fiber missing a closed set `s`, specialize its vanishing forms; these specialization
spaces are full in high degree by projective Nullstellensatz. Fullness in a fixed degree
persists on an open set by rank minors.
-/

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

-- === BEGIN OAI.NumberTheory.ShaAV.AV.Equations ===
section
/-!
# Finite equations and fields of definition

We fix finite homogeneous generators of the ideal which are defined over
any field of definition of the variety.
-/

noncomputable section
namespace SAV.PV
open MvPolynomial hiding X
open Module OAI.NumberTheory.ShaFiniteness

variable {X : PV} {g : AutC}

theorem Stable.map_mem_equationsAt (hg : X.Stable g)
    {d : ℕ} {P : MvPolynomial X.ι ℂ} (hp : P ∈ X.equationsAt d) :
    P.map g.toRingHom ∈ X.equationsAt d := by
  obtain ⟨h1,h2⟩ := mem_equationsAt.mp hp
  exact mem_equationsAt.mpr ⟨h1.map _, by rw [← hg.gal_ev, h2, map_zero]⟩

variable (X)

theorem exists_equations_basis (d : ℕ) :
    ∃ b : Basis (Fin (finrank ℂ (X.equationsAt d))) ℂ (X.equationsAt d),
      ∀ g, X.Stable g → ∀ j, (b j).val.map g.toRingHom = (b j).val := by
  obtain ⟨b,hb⟩ := exists_fixed_basis (fun i => (lcoeff ℂ i).comp (X.equationsAt d).subtype)
    (fun P h => Subtype.ext (MvPolynomial.ext _ _ fun i => (h i)))
  refine ⟨b, fun g hg j => MvPolynomial.ext _ _ fun i => (coeff_map ..).trans (hb g ?_ j i)⟩
  exact fun P => ⟨⟨_, hg.map_mem_equationsAt P.prop⟩, fun i => coeff_map g.toRingHom _ _⟩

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

theorem cut_equations {u : X.ι → ℂ} (hu : Normalized u)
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
  rw [← coeff_map, (h hg).map_equations hp]

theorem defined_of_equations (h : ∀ P ∈ X.equations, ∀ m, P.coeff m ∈ F) : X.Defined F := by
  refine defined_of_exists fun g hg x => cut_equations ((X.normalized x).act g) fun P hp => ?_
  have e : P.map g.toRingHom = P :=
    MvPolynomial.ext _ _ fun m => (coeff_map ..).trans (hg _ (h P hp m))
  exact calc
    P.eval (g ∘ X.coord x) = g (P.eval (X.coord x)) := by
      have := map_eval g.toRingHom (X.coord x) P
      rw [e] at this
      exact this.symm
    _ = 0 := by rw [equations_eval hp, map_zero]

theorem defined_of_dense (h : X.Dense {x | X.Rat F x}) : X.Defined F := by
  apply defined_of_exists
  intro g hg x
  apply X.cut ((X.normalized x).act g)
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
    exact h.coeff_equations hP m
  exact ⟨_, numberField_adjoin (finite_coefficients X) ha,
    defined_of_equations fun P hp m => IntermediateField.subset_adjoin _ _
      (Set.mem_iUnion₂.mpr ⟨P,hp,m,rfl⟩)⟩

end SAV.PV
end
end
-- === END OAI.NumberTheory.ShaAV.AV.Equations ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Field ===
section
/-!
# Fields of definition

For smooth points and a number field base, there is a minimal field of definition
(over any larger field). Its fixing subgroup is the stabilizer, so relative degree
is orbit size.

Also: finite orbit implies smoothness in the presence of coordinates, and the same
holds after twisting.

Adapted from `ShaFiniteness.Twist.Field`.
-/

noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness Module

variable {F K L : Amb} {X Y : Type*} {x y : X}

namespace Action

variable (A : Action F X)

lemma mem_orbit : y ∈ A.orbit K x ↔ ∃ g : fixer F, Fixes g.val K ∧ A.act g x = y :=
  Iff.rfl

lemma self_mem_orbit (K : Amb) (x : X) : x ∈ A.orbit K x :=
  ⟨1, Fixes.one _, act_one ..⟩

lemma act_mem_orbit (g : fixer F) (hg : Fixes g.val K) (h : y ∈ A.orbit K x) :
    A.act g y ∈ A.orbit K x := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨g*i, hg.mul hi, A.act_mul ..⟩

lemma orbit_mono (h : K ≤ L) : A.orbit L x ⊆ A.orbit K x := by
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, hg.mono h, rfl⟩

lemma orbit_subset_F : A.orbit K x ⊆ A.orbit F x := by
  rintro _ ⟨g, _, rfl⟩
  exact ⟨g, g.property, rfl⟩

lemma card_orbit_pos (h : (A.orbit K x).Finite) : 0 < (A.orbit K x).ncard :=
  (Set.ncard_pos h).mpr ⟨x, A.self_mem_orbit ..⟩

variable {A}

lemma Defined.orbit_factor (hx : A.Defined L x) :
    ∃ f : (L →ₐ[ℚ] ℂ) → X, A.orbit K x ⊆ Set.range f := by
  have : Nonempty X := ⟨x⟩
  have h : Function.FactorsThrough (fun g => A.act g x) (fun g => embC L g.val) :=
    fun _ _ he => hx.act_congr (mem_fixer_iff.mp (embC_eq.mp he))
  obtain ⟨f, he⟩ := (Function.factorsThrough_iff _).mp h
  refine ⟨f, ?_⟩
  rintro _ ⟨g, _, rfl⟩
  exact ⟨_, (congrFun he g).symm⟩

lemma Smooth.finite_orbit (hx : A.Smooth x) (K : Amb) : (A.orbit K x).Finite := by
  obtain ⟨_, _, hx⟩ := hx
  obtain ⟨f, hf⟩ := hx.orbit_factor (K := K)
  exact (Set.finite_range f).subset hf

lemma Defined.card_orbit_le [NumberField L] (hx : A.Defined L x) (K : Amb) :
    (A.orbit K x).ncard ≤ finrank ℚ L := by
  obtain ⟨f, hf⟩ := hx.orbit_factor (K := K)
  refine (Set.ncard_le_ncard hf (Set.finite_range f)).trans ?_
  rw [← AlgHom.card ℚ L ℂ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← Set.image_univ]
  exact Set.ncard_image_le Set.finite_univ

variable (A)

/-- Stabilizer as subgroup of all automorphisms. -/
def stabilizer (x : X) : Subgroup AutC where
  carrier := {g | ∃ h : Fixes g F, A.act ⟨g,h⟩ x = x}
  one_mem' := ⟨Fixes.one _, A.act_one _⟩
  mul_mem' := by
    rintro g i ⟨h, hg⟩ ⟨h', hi⟩
    exact ⟨h.mul h', (A.act_mul ⟨g,h⟩ ⟨i,h'⟩ x).trans (by rw [hi,hg])⟩
  inv_mem' := by
    rintro g ⟨h, hg⟩
    exact ⟨h.inv, A.act_injective ⟨g,h⟩ ((A.act_act_inv ..).trans hg.symm)⟩

lemma mem_stabilizer (g : fixer F) :
    g.val ∈ A.stabilizer x ↔ A.act g x = x :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨g.property, h⟩⟩

lemma inv_mul_mem_stabilizer (g h : fixer F) :
    (g⁻¹ * h).val ∈ A.stabilizer x ↔ A.act g x = A.act h x := by
  rw [mem_stabilizer, act_mul, ← (A.act_injective g).eq_iff, act_act_inv, eq_comm]

lemma fixer_le_stabilizer :
    fixer K ≤ A.stabilizer x ↔ F ≤ K ∧ A.Defined K x := by
  refine ⟨fun h => ⟨fixer_le.mp (fun _ hg => ?_),
    fun g hg => (A.mem_stabilizer g).mp (h hg)⟩, ?_⟩
  · obtain ⟨h', _⟩ := h hg
    exact h'
  · rintro ⟨h, hx⟩ g hg
    exact ⟨fixer_le.mpr h hg, hx ⟨g,_⟩ hg⟩

lemma ncard_orbit (h : F ≤ K) (x : X) :
    (A.orbit K x).ncard = (A.stabilizer x).relIndex (fixer K) := by
  have : A.orbit K x = Set.range (fun g => A.act (incl h g) x) :=
    Set.ext fun _ => ⟨fun ⟨g,hg,e⟩ => ⟨⟨g.val,hg⟩,e⟩,
      fun ⟨g,e⟩ => ⟨incl h g,g.property,e⟩⟩
  rw [this, ← Nat.card_coe_set_eq]
  exact (index_range ((A.stabilizer x).subgroupOf (fixer K)) _
    (fun g i => (A.inv_mul_mem_stabilizer (incl h g) (incl h i)).symm)).symm

lemma le_field (K : Amb) (x : X) : K ≤ A.field K x :=
  le_iInf fun _ => le_iInf fun _ => le_iInf fun h => le_iInf fun _ => h

lemma base_le_field (K : Amb) (x : X) : F ≤ A.field K x :=
  le_iInf fun _ => le_iInf fun h => le_iInf fun _ => le_iInf fun _ => h

variable {A}

lemma Defined.field_le (hx : A.Defined L x) (hF : F ≤ L) (hK : K ≤ L) :
    A.field K x ≤ L :=
  iInf_le_of_le L (iInf_le_of_le hF (iInf_le_of_le hK (iInf_le _ hx)))

namespace Smooth

variable [NumberField F]

lemma numberField_field (hx : A.Smooth x) (K : Amb) [NumberField K] :
    NumberField (A.field K x) := by
  obtain ⟨L, _, hx⟩ := hx
  refine numberField_mono (L := F ⊔ K ⊔ L) ?_
  exact (hx.mono le_sup_right).field_le
    (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left)

lemma fixer_field (hx : A.Smooth x) (K : Amb) :
    fixer (A.field K x) = fixer K ⊓ A.stabilizer x := by
  obtain ⟨L, _, hx⟩ := hx
  let P := invariants (A.stabilizer x)
  have e : fixer P = A.stabilizer x :=
    fixer_invariants _ (F ⊔ L)
      (A.fixer_le_stabilizer.mpr ⟨le_sup_left, hx.mono le_sup_right⟩)
  obtain ⟨hF, hd⟩ := A.fixer_le_stabilizer.mp e.le
  suffices A.field K x = K ⊔ P by rw [this, fixer_sup, e]
  refine le_antisymm ((hd.mono le_sup_right).field_le (hF.trans le_sup_right) le_sup_left) ?_
  exact le_iInf fun _ => le_iInf fun h => le_iInf fun h' => le_iInf fun h'' =>
    sup_le h' (invariants_le (A.fixer_le_stabilizer.mpr ⟨h, h''⟩))

lemma fixes_field_iff (hx : A.Smooth x) (g : fixer F) :
    Fixes g.val (A.field K x) ↔ Fixes g.val K ∧ A.act g x = x := by
  rw [← mem_fixer, hx.fixer_field, ← A.mem_stabilizer]
  rfl

lemma defined_field (hx : A.Smooth x) (K : Amb) : A.Defined (A.field K x) x :=
  fun g hg => ((hx.fixes_field_iff g).mp hg).2

lemma field_le (hx : A.Smooth x) :
    A.field K x ≤ L ↔ F ≤ L ∧ K ≤ L ∧ A.Defined L x :=
  ⟨fun h => ⟨(A.base_le_field ..).trans h, (A.le_field ..).trans h, (hx.defined_field K).mono h⟩,
    fun h => h.2.2.field_le h.1 h.2.1⟩

lemma finrank_field [NumberField K] (hx : A.Smooth x) (h : F ≤ K) :
    finrank ℚ (A.field K x) = (A.orbit K x).ncard * finrank ℚ K := by
  have := hx.numberField_field K
  rw [A.ncard_orbit h, ← index_fixer, ← index_fixer, hx.fixer_field K,
    ← Subgroup.relIndex_mul_index (H := fixer K ⊓ _) inf_le_left,
    Subgroup.inf_relIndex_left]

end Smooth

/-- Smoothness can be detected by finiteness of orbit, even after base change
to the algebraic numbers. -/
def Modest (A : Action F X) : Prop :=
  ∀ x, (A.orbit alg x).Finite → A.Smooth x

lemma Modest.smooth (hm : A.Modest) [NumberField K] (h : (A.orbit K x).Finite) :
    A.Smooth x :=
  hm _ (h.subset (A.orbit_mono (le_alg _)))

lemma modest_of_coord [NumberField F] {ι : Type*} [Finite ι]
    (coord : X → ι → ℂ) (inj : Function.Injective coord)
    (cov : ∀ g x i, coord (A.act g x) i = g.val (coord x i)) : A.Modest := by
  intro x hx
  have h (i) : coord x i ∈ alg :=
    mem_alg_of_finite_orbit (hx.image (fun y => coord y i)) fun g hg =>
      ⟨_, ⟨⟨g,hg.mono (le_alg F)⟩, hg, rfl⟩, cov _ x i⟩
  choose K hK hmem using fun i => exists_numberField (h i)
  refine ⟨⨆ i, K i, inferInstance, fun g hg => inj (funext fun i => ?_)⟩
  rw [cov, hg _ ((le_iSup K i) (hmem i))]

lemma modest_rest_iff [NumberField K] (h : F ≤ K) :
    (A.rest h).Modest ↔ A.Modest := by
  have he (x) : (A.rest h).orbit alg x = A.orbit alg x :=
    Set.ext fun _ => ⟨fun ⟨g,hg,e⟩ => ⟨incl h g,hg,e⟩,
      fun ⟨g,hg,e⟩ => ⟨⟨_, hg.mono (le_alg K)⟩,hg,e⟩⟩
  simp only [Modest, he, smooth_rest_iff]

lemma modest_of_injective {B : Action F Y} (hm : B.Modest) (f : X → Y)
    (inj : Function.Injective f) (hf : ∀ g x, f (A.act g x) = B.act g (f x)) :
    A.Modest := by
  intro x hx
  have sub : B.orbit alg (f x) ⊆ f '' A.orbit alg x := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, ⟨g,hg,rfl⟩, hf g x⟩
  obtain ⟨K, _, hd⟩ := hm _ ((hx.image f).subset sub)
  exact ⟨K, inferInstance, fun g hg => inj ((hf g x).trans (hd g hg))⟩

end Action

lemma Twist.modest [AddCommGroup X] {A : GAction F X} (T : Twist A) (hm : A.Modest) :
    T.Modest := by
  intro x hx
  apply T.smooth_iff.mpr
  apply hm x
  apply hx.subset
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g,hg,by rw [T.act_apply, show T.coc g = 0 from T.smooth_zero.alg g hg, zero_add]⟩

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Field ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Ops ===
section
/-!
# Operations on twists

Adapted from `ShaFiniteness.Descent.Class`.
-/

noncomputable section
namespace SAV.Twist

open OAI.NumberTheory.ShaFiniteness

variable {F K : Amb} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
variable {A : GAction F X} (T : Twist A) {p : Nat.Primes}

/-- Construct a twist from a cocycle with its smoothness and local-solubility data. -/
def ofCoc (A : GAction F X)
    (c : fixer F → X)
    (coc : ∀ g h, c (g*h) = c g + A.act g (c h))
    (smooth : ∃ K : Amb, NumberField K ∧ ∀ g : fixer F, Fixes g.val K → c g = 0)
    (ctr : ∀ {p : Nat.Primes}, Pad p → X)
    (cov : ∀ {p} (e e' : Pad p) (g : fixer F), (∀ z, ‖e' (g.val z)‖ = ‖e z‖) →
      c g + A.act g (ctr e) = ctr e')
    (fix : ∀ {p} (e : Pad p) (g : fixer F), Fixes g.val (padQ e) →
      c g + A.act g (ctr e) = ctr e) : Twist A where
  act g x := c g + A.act g x
  act_one x := by
    have : c 1 = 0 := by simpa [A.act_one] using (coc 1 1).symm
    simp [this, A.act_one]
  act_mul g h x := by rw [coc, A.act_mul, A.act_add, add_assoc]
  act_add_auto g x y := by rw [A.act_add, add_assoc]
  smooth_zero := by
    obtain ⟨K, _, h⟩ := smooth
    exact ⟨K, inferInstance, fun g hg => by change c g + _ = _; rw [h g hg, A.act_zero, add_zero]⟩
  ctr := ctr
  cov := cov
  defined_ctr := fix

lemma ofCoc_coc (c coc smooth ctr cov fix) :
    (ofCoc A c coc smooth ctr cov fix).coc = c :=
  funext fun g => by change c g + _ = _; rw [A.act_zero, add_zero]

/-- Trivial twist. -/
def trivial (A : GAction F X) : Twist A where
  toAction := A.toAction
  act_add_auto := A.act_add
  smooth_zero := A.smooth_zero
  ctr _ := 0
  cov _ _ g _ := A.act_zero g
  defined_ctr _ := A.defined_zero _

lemma trivial_coc : (trivial A).coc = 0 :=
  funext fun g => A.act_zero g

/-- Base change. -/
def rest (h : F ≤ K) : Twist (A.rest h) where
  toAction := T.toAction.rest h
  act_add_auto g := T.act_add_auto (incl h g)
  smooth_zero := T.smooth_zero.rest h
  ctr := T.ctr
  cov e e' g := T.cov e e' (incl h g)
  defined_ctr e := (T.defined_ctr e).rest h

lemma rest_coc (h : F ≤ K) (g) : (T.rest h).coc g = T.coc (incl h g) := rfl

lemma rest_ctr (h : F ≤ K) (e : Pad p) : (T.rest h).ctr e = T.ctr e := rfl

lemma Killed.rest {T : Twist A} {n} (k : T.Killed n) (h : F ≤ K) :
    (T.rest h).Killed n :=
  fun g => k (incl h g)

/-- Shift coordinates by a smooth point (and so the cocycle by its coboundary). -/
def shift (x : X) (hx : A.Smooth x) : Twist A where
  act g y := T.act g (y - x) + x
  act_one y := by rw [T.act_one, sub_add_cancel]
  act_mul g h y := by rw [T.act_mul, add_sub_cancel_right]
  act_add_auto g y z := by
    rw [add_sub_right_comm, T.act_add_auto, add_right_comm]
  smooth_zero := by
    obtain ⟨K, _, h⟩ := T.smooth_iff.mpr hx.neg
    exact ⟨K, inferInstance, fun g hg => by
      change T.act g (0 - x) + _ = _
      rw [zero_sub, h g hg, neg_add_cancel]⟩
  ctr e := T.ctr e + x
  cov e e' g h := by rw [add_sub_cancel_right, T.cov e e' g h]
  defined_ctr e g h := by
    change T.act g (_ - _) + _ = _
    rw [add_sub_cancel_right, T.defined_ctr e g h]

lemma shift_coc (x hx) : (T.shift x hx).coc = T.coc - A.boundary x :=
  funext fun g => by
    change T.act g (0 - x) + _ = T.coc g - (A.act g x - x)
    rw [zero_sub, act_apply, A.act_neg]
    abel

section Map

variable (B : GAction F Y) (f : X →+ Y) (hf : ∀ g x, f (A.act g x) = B.act g (f x))

/-- Push along an equivariant additive map. -/
def map : Twist B :=
  ofCoc B (fun g => f (T.coc g))
    (fun g h => by rw [coc_mul, map_add, hf])
    (by
      obtain ⟨K, _, h⟩ := T.smooth_zero
      exact ⟨K, inferInstance, fun g hg => by
        rw [show T.coc g = 0 from h g hg, map_zero]⟩)
    (fun e => f (T.ctr e))
    (fun e e' g h => by rw [← hf, ← map_add, ← act_apply, T.cov e e' g h])
    (fun e g h => by rw [← hf, ← map_add, ← act_apply, T.defined_ctr e g h])

lemma map_coc (g : fixer F) : (T.map B f hf).coc g = f (T.coc g) := by
  unfold map
  rw [ofCoc_coc]

lemma map_ctr (e : Pad p) : (T.map B f hf).ctr e = f (T.ctr e) := rfl

lemma map_act (g : fixer F) (x : X) : (T.map B f hf).act g (f x) = f (T.act g x) := by
  rw [act_apply, map_coc, ← hf, ← map_add, ← act_apply]

lemma Killed.map {T : Twist A} {n} (k : T.Killed n) : (T.map B f hf).Killed n :=
  fun g => by rw [map_coc, ← map_nsmul, k g, map_zero]

end Map

/-- Multiply a twist. -/
def scale (n : ℤ) : Twist A :=
  T.map A (n • AddMonoidHom.id X) (fun g x => (A.act_zsmul g n x).symm)

lemma scale_coc (n g) : (T.scale n).coc g = n • T.coc g := by
  unfold scale
  rw [map_coc]
  rfl

lemma scale_ctr (n) (e : Pad p) : (T.scale n).ctr e = n • T.ctr e := rfl

lemma scale_act (n g) (x : X) : (T.scale n).act g (n • x) = n • T.act g x := by
  rw [act_apply, scale_coc, A.act_zsmul, ← smul_add, ← act_apply]

lemma Killed.scale {T : Twist A} {n} (k : T.Killed n) (z) : (T.scale z).Killed n :=
  k.map A (z • AddMonoidHom.id X) (fun g x => (A.act_zsmul g z x).symm)

end SAV.Twist
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Ops ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Clearing ===
section
/-!
# Extending sections and generating by high twists

To extend a section on the nonvanishing locus of a form, multiply by a high power and
extend by zero. Regularity is tested in local frames, using homogeneous Nullstellensatz
applied to scalar denominators. This gives generation by global sections after high twist.
-/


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
section
/-!
# Pullback of lines and sections
-/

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

private theorem _pull_ext_aux {X : PV} (L₁ L₂ : X.Line)
    (h : ∀ x, ∃ t, L₁.RegAt x t ∧ L₂.RegAt x t ∧ t x ≠ 0) : L₁ = L₂ :=
  Line.ext h

set_option maxHeartbeats 1000000 in
theorem pull_comp {g : Y → Z} (hg : Y.Reg Z g) (hf : X.Reg Y f) (L : Z.Line) :
    X.pull Z (g ∘ f) L = X.pull Y f (Y.pull Z g L) :=
  _pull_ext_aux _ _ fun x => by
    obtain ⟨s, hs, hs'⟩ := L.exists_frame (g (f x))
    exact ⟨s ∘ (g ∘ f), hs.comp (hg.comp hf), (hs.comp hg).comp hf, hs'⟩

@[simp]
theorem pull_id (X : PV) (L : X.Line) : X.pull X id L = L := by
  have h1 : ∀ (x : X) (s : X → ℂ), L.RegAt x s →
      (X.pull X id L).RegAt x s := fun x s hs => hs.comp (Reg.id X)
  generalize X.pull X id L = L₁ at h1 ⊢
  exact Line.ext fun x => by
    obtain ⟨s, hs, hs'⟩ := L.exists_frame x
    exact ⟨s, h1 x s hs, hs, hs'⟩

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
section
/-!
# High sections of the hyperplane bundle
-/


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

-- === BEGIN OAI.NumberTheory.ShaAV.Poincare.SquareRoot ===
section
/-!
# Descent of square roots

On a variety, a square root of a unit which is regular after pullback by a proper
surjection is regular.

Indeed properness gives an equation vanishing on the graph but not at the opposite
root. Reduce to an equation of degree 1, which exhibits the root as a ratio of regular
functions with denominator locally nonzero.
-/


namespace SAV.PV

open Filter

variable {X Y : PV} {φ : Y → X} {x : X} {f : X → ℂ}

private theorem affine_value (t : ℂ) : (proj (Fin 2)).aff (affine t) 0 1 = t := div_one t

private theorem graph_separate (r : Y.Reg X φ) (hsur : Function.Surjective φ)
    (h : ∀ y, φ y = x → Y.RegAt y (f ∘ φ)) {c : ℂ} (hne : c ≠ f x) :
    ∃ d p, p ∈ (X.prod (proj (Fin 2))).forms d ∧ p (x, affine c) ≠ 0 ∧
      ∀ z, p (z, affine (f z)) = 0 := by
  letI : TopologicalSpace (X × (proj (Fin 2))) := (X.prod (proj (Fin 2))).top
  letI : TopologicalSpace (Y × (proj (Fin 2))) := (Y.prod (proj (Fin 2))).top
  let α : Y × (proj (Fin 2)) → X × (proj (Fin 2)) := fun q ↦ (φ q.1, q.2)
  let g : Y × (proj (Fin 2)) → ℂ := fun q ↦ (proj (Fin 2)).aff q.2 0 1 - f (φ q.1)
  have him : (X.prod (proj (Fin 2))).IsClosed (α '' closure {q | g q = 0}) :=
    ((r.comp (Y.reg_fst (proj (Fin 2)))).pair (Y.reg_snd (proj (Fin 2)))).isClosed_image isClosed_closure
  have hnot : (x, affine c) ∉ α '' closure {q | g q = 0} := by
    rintro ⟨⟨y, u⟩, hu, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have rg : (Y.prod (proj (Fin 2))).RegAt (y, affine c) g :=
      (((proj (Fin 2)).regAt_aff one_ne_zero 1).comp (Y.reg_snd (proj (Fin 2)))).sub
        ((h y rfl).comp (f := f ∘ φ) (Y.reg_fst (proj (Fin 2))))
    have hg : g (y, affine c) ≠ 0 :=
      sub_ne_zero.mpr ((affine_value c).trans_ne hne)
    exact mem_closure_iff_frequently.mp hu (rg.eventually_ne hg)
  obtain ⟨d, p, hp, hpx, hsub⟩ := (X.prod (proj (Fin 2))).mem_nhds.mp (him.isOpen_compl.mem_nhds hnot)
  refine ⟨d, p, hp, hpx, fun z ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hsur z
  by_contra hpy
  exact hsub hpy ⟨(y, _), subset_closure (sub_eq_zero.mpr (affine_value _)), rfl⟩

private theorem reduce_sq (hf : X.RegAt x (f ^ 2)) {i : X.ι} (hi : X.coord x i ≠ 0)
    {d : ℕ} {p : X × (proj (Fin 2)) → ℂ} (hp : p ∈ (X.prod (proj (Fin 2))).forms d) :
    ∃ a b, X.RegAt x a ∧ X.RegAt x b ∧ ∀ z t, t ^ 2 = (f z) ^ 2 →
      p (z, affine t) / X.coord z i ^ d = a z + b z * t := by
  revert d p
  refine @form_induction (X.prod (proj (Fin 2))) _ ?_ ?_ ?_ ?_ ?_
  · intro c
    exact ⟨_, _, .const c, .zero, by simp⟩
  · intro l
    obtain ⟨⟨j, k⟩, rfl⟩ := toLex.surjective l
    change Fin 2 at k
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · refine ⟨_, _, X.regAt_aff hi j, .zero, fun z t _ ↦ ?_⟩
      change X.coord z j * 1 / _ = _
      simp [aff]
    · refine ⟨_, _, .zero, X.regAt_aff hi j, fun z t _ ↦ ?_⟩
      change X.coord z j * t / _ = _
      simp [aff, div_mul_eq_mul_div]
  · intro d
    exact ⟨_, _, .zero, .zero, by simp⟩
  · rintro d p q ⟨a, b, ra, rb, h⟩ ⟨a', b', ra', rb', h'⟩
    refine ⟨_, _, ra.add ra', rb.add rb', fun z t ht ↦ ?_⟩
    rw [Pi.add_apply, add_div, h z t ht, h' z t ht, Pi.add_apply, Pi.add_apply]
    ring
  · rintro d e p q ⟨a, b, ra, rb, h⟩ ⟨a', b', ra', rb', h'⟩
    refine ⟨_, _, (ra.mul ra').add ((rb.mul rb').mul hf), (ra.mul rb').add (rb.mul ra'),
      fun z t ht ↦ ?_⟩
    rw [Pi.mul_apply, pow_add, ← div_mul_div_comm, h z t ht, h' z t ht]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, ← ht]
    ring

/-- A square root of a local unit which is regular after proper surjective pullback
is regular. Only regularity at points of the fiber is needed. -/
theorem regAt_of_sq_of_comp (r : Y.Reg X φ) (hsur : Function.Surjective φ)
    (hne : f x ≠ 0) (hf : X.RegAt x (f ^ 2)) (h : ∀ y, φ y = x → Y.RegAt y (f ∘ φ)) :
    X.RegAt x f := by
  obtain ⟨d, p, hp, hpx, he⟩ := graph_separate r hsur h (neg_ne_self.mpr hne)
  obtain ⟨a, b, ra, rb, hab⟩ := reduce_sq hf (by simp : X.coord x (X.lead x) ≠ 0) hp
  have hv (z : X) : -a z = b z * f z := by
    apply neg_eq_of_add_eq_zero_right
    rw [← hab z (f z) rfl, he, zero_div]
  have hb : b x ≠ 0 := by
    intro hz
    have ha : a x = 0 := by simpa [hz] using hv x
    exact hpx (by simpa [hz, ha] using hab x (-f x) (neg_sq _))
  refine (ra.neg.div rb hb).congr ?_
  filter_upwards [rb.eventually_ne hb] with z hz
  rw [Pi.div_apply, Pi.neg_apply, hv, mul_div_cancel_left₀ _ hz]

end SAV.PV
end
-- === END OAI.NumberTheory.ShaAV.Poincare.SquareRoot ===

-- === BEGIN OAI.NumberTheory.ShaAV.Poincare.Sub ===
section
/-!
# Subvarieties as AVs

An irreducible closed subgroup of an abelian variety is again an abelian variety.
-/

noncomputable section

namespace SAV.AV

variable (X : AV)

/-- Property of being an abelian subvariety. -/
structure GoodSubgroup (H : AddSubgroup X) : Prop where
  closed : X.IsClosed H
  irred : @IsIrreducible X X.top H

variable {X} {H K : AddSubgroup X}

/-- The subvariety as an AV. -/
abbrev GoodSubgroup.av (h : X.GoodSubgroup H) : AV where
  toPV := X.sub h.closed
  add := inferInstanceAs (AddCommGroup H)
  irred := (X.irred_sub h.closed).mpr h.irred
  reg_add :=
    (((X.reg_val h.closed).comp (PV.reg_fst _ _)).add
      ((X.reg_val h.closed).comp (PV.reg_snd _ _))).subtype_mk h.closed
      (fun x ↦ H.add_mem x.1.2 x.2.2)
  reg_neg := (X.reg_val h.closed).neg.subtype_mk h.closed (fun x ↦ H.neg_mem x.2)

theorem GoodSubgroup.reg (h : X.GoodSubgroup H) : h.av.Reg X H.subtype :=
  X.reg_val h.closed

/-- Every closed subgroup contains an abelian subvariety of finite index. -/
theorem exists_goodSubgroup (h : X.IsClosed H) :
    ∃ K : AddSubgroup X, K ≤ H ∧ X.GoodSubgroup K ∧ K.relIndex H ≠ 0 := by
  letI := X.top
  haveI := X.noetherian
  obtain ⟨K, hK, hc, hi, hf⟩ := exists_irreducible_finite_relIndex
    (fun x ↦ ((PV.Reg.const X X x).sub (PV.Reg.id X)).continuous)
    (fun y ↦ ((PV.Reg.id X).sub (PV.Reg.const X X y)).continuous)
    H h
  exact ⟨K, hK, ⟨hc, hi⟩, hf⟩

theorem isClosed_sup (h : X.IsClosed H) (k : X.IsClosed K) :
    X.IsClosed (H ⊔ K : AddSubgroup X) := by
  letI := X.top
  letI := (X.prod X).top
  have : (↑(H ⊔ K) : Set X) =
      (fun z : X × X ↦ z.1 + z.2) '' (Prod.fst ⁻¹' H ∩ Prod.snd ⁻¹' K) := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, v, hv, e⟩ := AddSubgroup.mem_sup.mp hx
      exact ⟨(u, v), ⟨hu, hv⟩, e⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, e⟩
      exact AddSubgroup.mem_sup.mpr ⟨u, hu, v, hv, e⟩
  rw [this]
  exact X.reg_add.isClosed_image
    ((h.preimage (X.reg_fst X).continuous).inter (k.preimage (X.reg_snd X).continuous))

variable [TorusKit]

theorem eq_top_of_torsion_le (h : X.IsClosed H)
    (ht : ∀ m : ℕ, X.torsion (2 ^ m) ≤ H) : H = ⊤ :=
  SetLike.coe_injective (X.dense_torsion 2 (by decide) _ h fun m _ hx ↦ ht m hx)

/-- Proper abelian subvarieties have strictly less 2-torsion. -/
theorem GoodSubgroup.card_lt (h : X.GoodSubgroup H) (hne : H ≠ ⊤) :
    Nat.card (h.av.torsion 2) < Nat.card (X.torsion 2) := by
  have hk : Finite H.subtype.ker := by
    rw [H.subtype.ker_eq_bot H.subtype_injective]
    infer_instance
  contrapose! hne
  apply eq_top_of_torsion_le h.closed
  intro m
  rw [← H.range_subtype]
  exact pow_torsion_le_range _ hk (h.av.nsmul_surjective 2 (by decide))
    (X.torsion_finite 2) hne m

end SAV.AV
end
end
-- === END OAI.NumberTheory.ShaAV.Poincare.Sub ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.AV ===
section
/-!
# The points of an abelian variety with action
-/

noncomputable section
namespace SAV.AV

open OAI.NumberTheory.ShaFiniteness

variable (X : AV) {F K : Amb} (d : X.Defined F)

/-- Action by conjugating coordinates, over any field of definition. -/
def auto (d : X.Defined F) : GAction F X where
  act g := X.act g.val
  act_one := X.act_one
  act_mul g h := (d g.property).act_mul (d h.property)
  act_add g := (d g.property).act_add

lemma auto_act (g : fixer F) : (X.auto d).act g = X.act g.val := rfl

lemma auto_rest (h : F ≤ K) : (X.auto d).rest h = X.auto (d.mono h) := rfl

lemma auto_defined_iff (K : Amb) (x : X) :
    (X.auto d).Defined K x ↔ X.Rat (F ⊔ K) x := by
  rw [(d.mono le_sup_left).rat_iff]
  exact ⟨fun hx g hg => hx ⟨g, (fixes_sup.mp hg).1⟩ (fixes_sup.mp hg).2,
    fun hx g hg => hx _ (fixes_sup.mpr ⟨g.property, hg⟩)⟩

lemma auto_defined_of_le (h : F ≤ K) {x : X} :
    (X.auto d).Defined K x ↔ X.Rat K x := by
  rw [auto_defined_iff, sup_eq_right.mpr h]

variable [NumberField F]

lemma auto_modest : (X.auto d).Modest :=
  Action.modest_of_coord X.coord X.coord_injective fun g => (d g.property).coord_act

lemma auto_smooth_iff {x : X} : (X.auto d).Smooth x ↔ X.Rat alg x := by
  rw [← X.auto_defined_of_le d (le_alg _)]
  refine ⟨fun hx => hx.alg, fun hx => X.auto_modest d x ?_⟩
  apply (Set.finite_singleton x).subset
  rintro _ ⟨g, hg, rfl⟩
  exact hx g hg

end SAV.AV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.AV ===

end Conjectures.Bsd.ShaAvCoarsePoincareReduction
