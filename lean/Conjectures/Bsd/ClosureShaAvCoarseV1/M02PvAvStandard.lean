import Conjectures.Bsd.ClosurePatchShaFaithful
import Conjectures.Bsd.ClosureShaAvCoarseV1.M01GreenAndWorld

/-!
Faithful, zero-instance, zero-theorem, zero-proxy export of classical projective
varieties (PV), abelian varieties (AV), standard embeddings (AV.Standard),
simplicity (AV.Simple), torus uniformization (TorusKit, ArchTorusKit),
metric laws (MetricKit), smoothness (SmoothKit), and projectivization
(HasProjectiveModel, referencing PatchShaFaithful.SAV.AbVar directly with zero
adapter gap).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/PV/{Basic,Product}
  OAI/NumberTheory/ShaAV/AV/Basic
  OAI/NumberTheory/ShaAV/Line/{Full,Standard}
  OAI/NumberTheory/ShaAV/Poincare/Simple
  OAI/NumberTheory/ShaAV/Projectivize/Interface
  OAI/NumberTheory/ShaAV/Metric/{Size,API}
  OAI/NumberTheory/ShaAV/Torus/{Basic,API,Arch}
  OAI/NumberTheory/ShaAV/Smooth/{Tangent,Basic}
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV

open Conjectures.Bsd.ShaAvCoarseV1

/-! ## Classical projective varieties (PV.Basic, PV.Product) -/

/-- First nonzero coordinate is 1. -/
def PV.Normalized {ι : Type} [LinearOrder ι] (u : ι → ℂ) : Prop :=
  ∃ i, u i = 1 ∧ ∀ j < i, u j = 0

/-- Classical projective algebraic set over the complex field (not assumed irreducible). -/
structure PV where
  pts : Type
  ι : Type
  fin : Fintype ι
  ord : LinearOrder ι
  coord : pts → ι → ℂ
  coord_injective : Function.Injective coord
  normalized : ∀ x, @PV.Normalized ι ord (coord x)
  cut : ∀ {u}, @PV.Normalized ι ord u →
    (∀ (d : ℕ) (P : MvPolynomial ι ℂ), P.IsHomogeneous d →
      (∀ x, P.eval (coord x) = 0) → P.eval u = 0) →
    ∃ x, coord x = u

namespace PV

def lead (X : PV) (x : X.pts) : X.ι :=
  letI : LinearOrder X.ι := X.ord
  (X.normalized x).choose

abbrev var (X : PV) (i : X.ι) (x : X.pts) : ℂ := X.coord x i

/-- Evaluate on normalized coordinates. -/
def ev (X : PV) : MvPolynomial X.ι ℂ →ₐ[ℂ] (X.pts → ℂ) :=
  AlgHom.pi fun x => MvPolynomial.aeval (X.coord x)

/-- Homogeneous polynomials as functions on normalized coordinates. -/
def forms (X : PV) (d : ℕ) : Submodule ℂ (X.pts → ℂ) :=
  (MvPolynomial.homogeneousSubmodule X.ι ℂ d).map X.ev.toLinearMap

/-- Ideal of the punctured cone. -/
def I (X : PV) : Ideal (MvPolynomial X.ι ℂ) :=
  ⨅ x : X.pts, ⨅ c : ℂ, RingHom.ker (MvPolynomial.eval (c • X.coord x))

/-- Zariski topology on a projective variety. -/
def top (X : PV) : TopologicalSpace X.pts :=
  TopologicalSpace.generateFrom {s | ∃ d f, f ∈ X.forms d ∧ s = Function.support f}

protected abbrev IsClosed (X : PV) (s : Set X.pts) : Prop := @IsClosed X.pts X.top s

protected abbrev IsOpen (X : PV) (s : Set X.pts) : Prop := @IsOpen X.pts X.top s

abbrev Irred (X : PV) : Prop := @IrreducibleSpace X.pts X.top

/-- Regularity of a scalar function at a point. -/
def RegAt (X : PV) (x : X.pts) (f : X.pts → ℂ) : Prop :=
  ∃ d g, g ∈ X.forms d ∧ g x ≠ 0 ∧ g * f ∈ X.forms d

/-- Regularity of a map. -/
def Reg (X Y : PV) (f : X.pts → Y.pts) : Prop :=
  ∀ x, ∃ (d : ℕ) (g : X.pts → ℂ), g x ≠ 0 ∧ ∀ i, g * (Y.var i ∘ f) ∈ X.forms d

/-- Segre coordinates on a product. -/
abbrev segre (X Y : PV) (z : X.pts × Y.pts) : Lex (X.ι × Y.ι) → ℂ :=
  fun i => X.coord z.1 (ofLex i).1 * Y.coord z.2 (ofLex i).2

/-- Segre product of projective varieties. -/
def prod (X Y : PV) : PV :=
  letI : Fintype X.ι := X.fin
  letI : Fintype Y.ι := Y.fin
  letI : LinearOrder X.ι := X.ord
  letI : LinearOrder Y.ι := Y.ord
  have norm_eq : ∀ {ι : Type} [LinearOrder ι] {u v : ι → ℂ},
      PV.Normalized u → PV.Normalized v →
      (∀ i j, u i * v j = u j * v i) → u = v := by
    intro ι _ u v hu hv e
    obtain ⟨i, hi, i0⟩ := hu
    obtain ⟨j, hj, j0⟩ := hv
    have q : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · simpa [hi, hj, j0 _ h] using e i j
      · exact h
      · simpa [hi, hj, i0 _ h] using e i j
    subst j
    funext l
    simpa [hi, hj] using e l i
  have norm_uniq : ∀ {ι : Type} [LinearOrder ι] {u : ι → ℂ} {i j : ι},
      (u i = 1 ∧ ∀ k < i, u k = 0) → (u j = 1 ∧ ∀ k < j, u k = 0) → i = j := by
    intro ι _ u i j h k
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (one_ne_zero (h.1.symm.trans (k.2 _ h'))).elim
    · exact h'
    · exact (one_ne_zero (k.1.symm.trans (h.2 _ h'))).elim
  have eval_smul : ∀ {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {d : ℕ},
      P.IsHomogeneous d → ∀ (c : ℂ) (u : ι → ℂ),
      P.eval (c • u) = c ^ d * P.eval u := by
    intro ι _ P d h c u
    rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvd : Finsupp.degree v = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact h (MvPolynomial.mem_support_iff.mp hv)
    change (∑ i ∈ v.support, v i) = d at hvd
    simp_rw [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hvd, mul_left_comm]
  have segre_top : ∀ z : X.pts × Y.pts,
      X.segre Y z (toLex (X.lead z.1, Y.lead z.2)) = 1 ∧
      ∀ j < toLex (X.lead z.1, Y.lead z.2), X.segre Y z j = 0 := by
    intro z
    have h1 : X.coord z.1 (X.lead z.1) = 1 := (X.normalized z.1).choose_spec.1
    have h2 : Y.coord z.2 (Y.lead z.2) = 1 := (Y.normalized z.2).choose_spec.1
    refine ⟨by simp [segre, h1, h2], fun j h => ?_⟩
    rcases (Prod.Lex.toLex_lt_toLex (x := ofLex j)).mp h with h | h
    · exact mul_eq_zero_of_left ((X.normalized z.1).choose_spec.2 _ h) _
    · exact mul_eq_zero_of_right _ ((Y.normalized z.2).choose_spec.2 _ h.2)
  have segre_inj : Function.Injective (X.segre Y) := by
    intro z w h
    have hz := segre_top z
    rw [h] at hz
    have hi := toLex.injective (norm_uniq hz (segre_top w))
    obtain ⟨h1, h2⟩ := Prod.mk.inj hi
    refine Prod.ext (X.coord_injective (funext fun i => ?_))
      (Y.coord_injective (funext fun j => ?_))
    · have ez : Y.coord z.2 (Y.lead z.2) = 1 := (Y.normalized z.2).choose_spec.1
      have ew : Y.coord w.2 (Y.lead z.2) = 1 := h2 ▸ (Y.normalized w.2).choose_spec.1
      simpa [segre, ez, ew] using congrFun h (toLex (i, Y.lead z.2))
    · have ez : X.coord z.1 (X.lead z.1) = 1 := (X.normalized z.1).choose_spec.1
      have ew : X.coord w.1 (X.lead z.1) = 1 := h1 ▸ (X.normalized w.1).choose_spec.1
      simpa [segre, ez, ew] using congrFun h (toLex (X.lead z.1, j))
  have segre_cut : ∀ {u : Lex (X.ι × Y.ι) → ℂ}, PV.Normalized u →
      (∀ (d : ℕ) (P : MvPolynomial _ ℂ), P.IsHomogeneous d →
        (∀ z, P.eval (X.segre Y z) = 0) → P.eval u = 0) →
      ∃ z, X.segre Y z = u := by
    intro u h k
    obtain ⟨ij, e, l⟩ := h
    let i := (ofLex ij).1
    let j := (ofLex ij).2
    let a (s : X.ι) := toLex (s, j)
    let b (t : Y.ι) := toLex (i, t)
    obtain ⟨x, hx⟩ : ∃ x, X.coord x = u ∘ a := by
      apply X.cut ⟨i, e, fun s h => l (a s)
        ((Prod.Lex.toLex_lt_toLex (y := (i, j))).mpr (.inl h))⟩
      intro d P hP vanish
      change P.eval (u ∘ a) = 0
      rw [← MvPolynomial.eval_rename]
      refine k d _ hP.rename_isHomogeneous fun z => ?_
      have e' : X.segre Y z ∘ a = Y.coord z.2 j • X.coord z.1 := funext fun _ => mul_comm _ _
      rw [MvPolynomial.eval_rename, e', eval_smul hP, vanish, mul_zero]
    obtain ⟨y, hy⟩ : ∃ y, Y.coord y = u ∘ b := by
      apply Y.cut ⟨j, e, fun t h => l (b t)
        ((Prod.Lex.toLex_lt_toLex (y := (i, j))).mpr (.inr ⟨rfl, h⟩))⟩
      intro d P hP vanish
      change P.eval (u ∘ b) = 0
      rw [← MvPolynomial.eval_rename]
      refine k d _ hP.rename_isHomogeneous fun z => ?_
      have e' : X.segre Y z ∘ b = X.coord z.1 i • Y.coord z.2 := rfl
      rw [MvPolynomial.eval_rename, e', eval_smul hP, vanish, mul_zero]
    refine ⟨(x, y), funext fun c => ?_⟩
    change X.coord x _ * Y.coord y _ = _
    rw [hx, hy]
    have hc := k _ _
      (((MvPolynomial.isHomogeneous_X ℂ (a (ofLex c).1)).mul
        (MvPolynomial.isHomogeneous_X ℂ (b (ofLex c).2))).sub
        ((MvPolynomial.isHomogeneous_X ℂ c).mul
          (MvPolynomial.isHomogeneous_X ℂ ij))) (by
        intro z
        simp only [map_sub, map_mul, MvPolynomial.eval_X, sub_eq_zero]
        change (X.coord z.1 (ofLex c).1 * Y.coord z.2 j) *
            (X.coord z.1 i * Y.coord z.2 (ofLex c).2) =
          (X.coord z.1 (ofLex c).1 * Y.coord z.2 (ofLex c).2) *
            (X.coord z.1 i * Y.coord z.2 j)
        ac_rfl)
    simpa [e, sub_eq_zero] using hc
  { pts := X.pts × Y.pts
    ι := Lex (X.ι × Y.ι)
    fin := inferInstanceAs (Fintype (X.ι × Y.ι))
    ord := inferInstanceAs (LinearOrder (Lex (X.ι × Y.ι)))
    coord := X.segre Y
    coord_injective := segre_inj
    normalized := fun z => ⟨_, segre_top z⟩
    cut := segre_cut }

/-- Projective normality / saturation of the section ring. -/
def Full (X : PV) : Prop :=
  ∀ (d : ℕ) (f : X.pts → ℂ),
    (∀ x i, X.var i x ≠ 0 → X.RegAt x (f / X.var i ^ d)) →
      f ∈ X.forms d

/-- Coordinate conjugation on a projective variety. -/
def act (X : PV) (g : AutC) (x : X.pts) : X.pts :=
  open Classical in
  if h : ∃ y, X.coord y = g ∘ X.coord x then h.choose else x

/-- Stability under g and its inverse. -/
structure Stable (X : PV) (g : AutC) : Prop where
  coord_act (x : X.pts) (i : X.ι) : X.coord (X.act g x) i = g (X.coord x i)
  coord_act_inv (x : X.pts) (i : X.ι) : X.coord (X.act g⁻¹ x) i = g⁻¹ (X.coord x i)

def Defined (X : PV) (F : Amb) : Prop :=
  ∀ ⦃g : AutC⦄, Fixes g F → X.Stable g

/-- Rationality of a point. -/
def Rat (X : PV) (F : Amb) (x : X.pts) : Prop :=
  ∀ i, X.coord x i ∈ F

/-- Maximum norm of normalized coordinates. -/
def size (X : PV) (w : World) (x : X.pts) : ℝ := w.sup (X.coord x)

/-- Maximum attained at coordinate i. -/
def Peak (X : PV) (w : World) (x : X.pts) (i : X.ι) : Prop :=
  w.v (X.coord x i) = X.size w x

/-- Sup-norm chordal distance. -/
def chord (X : PV) (w : World) (x y : X.pts) : ℝ :=
  w.wedge (X.coord x) (X.coord y) / (X.size w x * X.size w y)

end PV

/-! ## Classical abelian varieties (AV.Basic, Line.Standard, Poincare.Simple) -/

/-- An irreducible projective variety with a commutative group structure
whose addition and negation are regular. -/
structure AV extends PV where
  add : AddCommGroup toPV.pts
  irred : toPV.Irred
  reg_add : PV.Reg (toPV.prod toPV) toPV fun x =>
    letI : AddCommGroup toPV.pts := add
    x.1 + x.2
  reg_neg : PV.Reg toPV toPV fun x =>
    letI : AddCommGroup toPV.pts := add
    (-x)

namespace AV

structure Stable (X : AV) (g : AutC) : Prop extends X.toPV.Stable g where
  act_add (x y : X.pts) :
    letI : AddCommGroup X.pts := X.add
    X.toPV.act g (x + y) = X.toPV.act g x + X.toPV.act g y

def Defined (X : AV) (F : Amb) : Prop :=
  ∀ ⦃g : AutC⦄, Fixes g F → X.Stable g

class Algebraic (X : AV) : Prop where
  exists_defined : ∃ F : Amb, NumberField F ∧ X.Defined F

/-- Witness data for Standard embeddings. -/
structure LawData (X : AV) where
  normer : ℤ → X.pts → ℂ
  para : X.pts → X.pts → ℂ
  mulPoly : ℤ → X.ι → MvPolynomial X.ι ℂ
  addPoly : X.ι → X.ι → MvPolynomial (X.toPV.prod X.toPV).ι ℂ

/-- Properties of the chosen multiplication and addition laws. -/
structure LawData.Valid (X : AV) (D : LawData X) : Prop where
  normer_ne_zero (n : ℤ) (x : X.pts) : D.normer n x ≠ 0
  normer_zero (n : ℤ) :
    letI : AddCommGroup X.pts := X.add
    D.normer n 0 = 1
  para_ne_zero (x y : X.pts) : D.para x y ≠ 0
  para_zero_right (x : X.pts) :
    letI : AddCommGroup X.pts := X.add
    D.para x 0 = 1
  para_zero_left (y : X.pts) :
    letI : AddCommGroup X.pts := X.add
    D.para 0 y = D.normer (-1) y
  para_self (x : X.pts) : D.para x x = D.normer 2 x
  normer_mul (m n : ℤ) (x : X.pts) :
    letI : AddCommGroup X.pts := X.add
    D.normer (m * n) x = D.normer m (n • x) * D.normer n x ^ (m.natAbs ^ 2)
  para_zsmul (n : ℤ) (x y : X.pts) :
    letI : AddCommGroup X.pts := X.add
    D.para (n • x) (n • y) * D.normer n x ^ 2 * D.normer n y ^ 2 =
      D.para x y ^ (n.natAbs ^ 2) * D.normer n (x + y) * D.normer n (x - y)
  mulPoly_homogeneous (n : ℤ) (i : X.ι) : (D.mulPoly n i).IsHomogeneous (n.natAbs ^ 2)
  mulPoly_eval (n : ℤ) (x : X.pts) (i : X.ι) :
    letI : AddCommGroup X.pts := X.add
    (D.mulPoly n i).eval (X.coord x) = D.normer n x * X.coord (n • x) i
  addPoly_homogeneous (i j : X.ι) : (D.addPoly i j).IsHomogeneous 2
  addPoly_eval (x y : X.pts) (i j : X.ι) :
    letI : AddCommGroup X.pts := X.add
    (D.addPoly i j).eval ((X.toPV.prod X.toPV).coord (x, y)) =
      D.para x y * X.coord (x + y) i * X.coord (x - y) j
  normer_act (g : AutC) (hg : X.Stable g) (n : ℤ) (x : X.pts) :
    D.normer n (X.toPV.act g x) = g (D.normer n x)
  para_act (g : AutC) (hg : X.Stable g) (x y : X.pts) :
    D.para (X.toPV.act g x) (X.toPV.act g y) = g (D.para x y)
  mulPoly_map (g : AutC) (hg : X.Stable g) (n : ℤ) (i : X.ι) :
    (D.mulPoly n i).map g.toRingHom = D.mulPoly n i
  addPoly_map (g : AutC) (hg : X.Stable g) (i j : X.ι) :
    (D.addPoly i j).map g.toRingHom = D.addPoly i j

/-- Standard projective embedding of an abelian variety. -/
class Standard (X : AV) : Prop where
  full : X.toPV.Full
  exists_laws : ∃ D : LawData X, D.Valid X

def laws (X : AV) : LawData X :=
  have : Nonempty (LawData X) := ⟨⟨0, 0, 0, 0⟩⟩
  Classical.epsilon (LawData.Valid X)

def normer (X : AV) : ℤ → X.pts → ℂ := (laws X).normer
def para (X : AV) : X.pts → X.pts → ℂ := (laws X).para
def mulPoly (X : AV) : ℤ → X.ι → MvPolynomial X.ι ℂ := (laws X).mulPoly
def dup (X : AV) : X.ι → MvPolynomial X.ι ℂ := X.mulPoly 2
def addPoly (X : AV) : X.ι → X.ι → MvPolynomial (X.toPV.prod X.toPV).ι ℂ := (laws X).addPoly

/-- Simple abelian variety: nontrivial and every proper closed subgroup is finite. -/
class Simple (X : AV) : Prop where
  nontrivial : Nontrivial X.pts
  finite :
    letI : AddCommGroup X.pts := X.add
    ∀ (H : AddSubgroup X.pts), X.toPV.IsClosed H.carrier → H ≠ ⊤ → (H : Set X.pts).Finite

/-- n-torsion subgroup of an abelian variety. -/
def torsion (X : AV) (n : ℕ) : @AddSubgroup X.pts X.add.toAddGroup :=
  letI : AddCommGroup X.pts := X.add
  (nsmulAddMonoidHom n).ker

/-- Differential of a polynomial at a point (Smooth.Tangent). -/
def dPol {σ : Type*} [Fintype σ] (f : MvPolynomial σ ℂ) (z : σ → ℂ) : (σ → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ i, v i * MvPolynomial.eval z (MvPolynomial.pderiv i f)
  map_add' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by simp [mul_assoc, Finset.mul_sum]

/-- Tangent vectors in chart i. -/
def tangent (X : PV) (x : X.pts) (i : X.ι) : Submodule ℂ (X.ι → ℂ) :=
  letI : Fintype X.ι := X.fin
  { carrier := {v | v i = 0 ∧ ∀ (d : ℕ) (f : MvPolynomial X.ι ℂ),
      f.IsHomogeneous d → (∀ y, f.eval (X.coord y) = 0) → dPol f (X.coord x) v = 0}
    zero_mem' := by simp, add_mem' := by
      rintro a b ⟨ai, ha⟩ ⟨bi, hb⟩
      refine ⟨by simp [ai, bi], fun d f hf hv => ?_⟩
      rw [map_add, ha d f hf hv, hb d f hf hv, zero_add]
    smul_mem' := by
      rintro c a ⟨ai, ha⟩
      refine ⟨by simp [ai], fun d f hf hv => ?_⟩
      rw [map_smul, ha d f hf hv, smul_zero] }

/-- Denominator coordinate for the identity chart (Smooth.Basic). -/
def den (X : AV) : X.ι :=
  letI : AddCommGroup X.pts := X.add
  X.toPV.lead 0

/-- Dimension of the identity tangent space. -/
def g (X : AV) : ℕ :=
  letI : AddCommGroup X.pts := X.add
  Module.finrank ℂ (tangent X.toPV 0 X.den)

/-- Local metric properties and bounds with constant C >= 1 (Metric.API). -/
structure MetricLaws (X : AV) (w : World) (C : ℝ) (wt : X.pts → ℝ) : Prop where
  one_le : 1 ≤ C
  pos : ∀ x, 0 < wt x
  zero :
    letI : AddCommGroup X.pts := X.add
    wt 0 = 1
  upper : ∀ x, wt x * X.toPV.size w x ≤ C
  lower : ∀ x, C⁻¹ ≤ wt x * X.toPV.size w x
  normer : ∀ (n : ℤ) (x : X.pts),
    letI : AddCommGroup X.pts := X.add
    w.v (X.normer n x) * wt x ^ (n.natAbs ^ 2) = wt (n • x)
  para : ∀ (x y : X.pts),
    letI : AddCommGroup X.pts := X.add
    w.v (X.para x y) * wt x ^ 2 * wt y ^ 2 = wt (x + y) * wt (x - y)
  const : ∀ [Ultra w.v], ∀ x y, X.toPV.chord w x y < C⁻¹ →
    wt x * X.toPV.size w x = wt y * X.toPV.size w y
  dup : ∀ i d, w.v ((X.dup i).coeff d) ≤ C
  addPoly : ∀ i j d, w.v ((X.addPoly i j).coeff d) ≤ C
  add : ∀ (x y x' y' : X.pts),
    letI : AddCommGroup X.pts := X.add
    X.toPV.chord w (x + y) (x' + y') ≤
      C * max (X.toPV.chord w x x') (X.toPV.chord w y y')
  nsmul : ∀ [Ultra w.v], C = 1 → ∀ n : ℕ, w.v n = 1 →
    ∀ (x : X.pts),
      letI : AddCommGroup X.pts := X.add
      X.toPV.chord w x 0 < 1 → X.toPV.chord w (n • x) 0 = X.toPV.chord w x 0
  surj : ∀ [Ultra w.v], C = 1 → ∀ n : ℕ, w.v n = 1 →
    ∀ (x : X.pts),
      letI : AddCommGroup X.pts := X.add
      X.toPV.chord w x 0 < 1 → ∃ y, X.toPV.chord w y 0 < 1 ∧ n • y = x

/-- Chosen adelic slack for local estimates. -/
def slack (X : AV) : Slack :=
  have : Nonempty Slack :=
    ⟨⟨fun _ => 1, fun _ => le_rfl, fun _ _ => rfl, Filter.Eventually.of_forall fun _ _ => rfl⟩⟩
  Classical.epsilon (fun c : Slack => ∀ w, ∃ wt, X.MetricLaws w (c.toFun w) wt)

/-- Metric weight in the normalized frame. -/
def weight (X : AV) (w : World) : X.pts → ℝ :=
  Classical.epsilon (X.MetricLaws w (X.slack.toFun w))

/-- Height associated to the canonical metrics. -/
def height (X : AV) (x : X.pts) : ℝ :=
  -asum (fun w => Real.log (X.weight w x))

end AV

/-! ## Background geometry interface classes -/

/-- Complex torus of dimension g (Torus.Basic). -/
abbrev Torus (g : ℕ) := Fin (2 * g) → AddCircle (1 : ℝ)

/-- Existence of adelic metrics with adelic bounds (Metric.API). -/
class MetricKit : Prop where
  exists_laws (X : AV) [X.Standard] [X.Algebraic] :
    ∃ c : Slack, ∀ w, ∃ wt, X.MetricLaws w (c.toFun w) wt

/-- Interface to torus uniformization for torsion (Torus.API). -/
class TorusKit : Prop where
  torus (X : AV) :
    letI : AddCommGroup X.pts := X.add
    ∃ e : X.pts ≃+ Torus X.g, @Continuous _ _ _ X.toPV.top e.symm

/-- Archimedean uniformization interface (Torus.Arch). -/
class ArchTorusKit : Prop where
  torus (X : AV) [X.Algebraic] :
    ∃ C > (0 : ℝ), ∀ e : AutC,
      ∃ t : @AddEquiv X.pts (Torus X.g) X.add.toAdd inferInstance, ∀ x y : X.pts,
        dist (t x) (t y) ≤ C * X.toPV.chord (.inf e) x y ∧
        X.toPV.chord (.inf e) x y ≤ C * dist (t x) (t y)

/-- Projectivization interface directly linking PatchShaFaithful.SAV.AbVar
to classical projective abelian varieties (zero adapter gap). -/
class HasProjectiveModel : Prop where
  exists_model {k : Type} [Field k]
    (A : Conjectures.Bsd.PatchShaFaithful.SAV.AbVar k) [Algebra k ℂ] :
    ∃ (X : AV)
      (e : @AddEquiv (A.Point ℂ) X.pts (A.pointAddCommGroup ℂ).toAdd X.add.toAdd),
      ∀ (σ : ℂ ≃ₐ[k] ℂ) (p : A.Point ℂ),
        X.coord (e (A.map σ.toAlgHom p)) = σ ∘ X.coord (e p)

end Conjectures.Bsd.ShaAvCoarseV1.SAV
