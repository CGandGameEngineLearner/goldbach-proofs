import Conjectures.Bsd.ClosureShaAvCoarseV1
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Irreducible
import Mathlib.Order.Prod.Lex.Basic

noncomputable section

abbrev Conjectures.Bsd.ShaAvProjectivizeV1.Aux.proj_nhds {α : Type} (t : TopologicalSpace α) (x : α) := @nhds α t x
abbrev Conjectures.Bsd.ShaAvProjectivizeV1.Aux.proj_IsClosed {α : Type} (t : TopologicalSpace α) (s : Set α) := @IsClosed α t s
abbrev Conjectures.Bsd.ShaAvProjectivizeV1.Aux.proj_IsOpen {α : Type} (t : TopologicalSpace α) (s : Set α) := @IsOpen α t s
abbrev Conjectures.Bsd.ShaAvProjectivizeV1.Aux.proj_Dense {α : Type} (t : TopologicalSpace α) (s : Set α) := @Dense α t s
abbrev Conjectures.Bsd.ShaAvProjectivizeV1.Aux.proj_closure {α : Type} (t : TopologicalSpace α) (s : Set α) := @closure α t s
abbrev Conjectures.Bsd.ShaAvProjectivizeV1.Aux.proj_Irred {α : Type} (t : TopologicalSpace α) := @IrreducibleSpace α t

open MvPolynomial hiding X
namespace Conjectures.Bsd.ShaAvProjectivizeV1



/-! ### Verbatim from OAI/NumberTheory/ShaAV/PV/Basic.lean -/

/-!
# Classical projective geometry over the complex field

We work directly on points, retaining normalized homogeneous coordinates.
This file contains the lightweight core only.
-/

section

namespace SAV

/-- Reuse `ClosureShaAvCoarseV1.SAV.PV` directly (zero duplicate structure). -/
abbrev PV := Conjectures.Bsd.ShaAvCoarseV1.SAV.PV
/-- Reuse `ClosureShaAvCoarseV1.SAV.AV` directly (zero duplicate structure). -/
abbrev AV := Conjectures.Bsd.ShaAvCoarseV1.SAV.AV
/-- Reuse `ClosureShaAvCoarseV1.SAV.HasProjectiveModel` directly (zero adapter gap). -/
abbrev HasProjectiveModel := Conjectures.Bsd.ShaAvCoarseV1.SAV.HasProjectiveModel

namespace PV

abbrev Normalized := @Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Normalized
abbrev lead := Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.lead
abbrev var := Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.var
abbrev ev := Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.ev
abbrev forms := Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.forms
abbrev I := Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.I
abbrev top := Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.top
abbrev segre := Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.segre
abbrev prod := Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.prod
abbrev IsClosed := Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.IsClosed
abbrev IsOpen := Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.IsOpen
abbrev Irred := Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Irred
abbrev RegAt := Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.RegAt
abbrev Reg := Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Reg

scoped instance instPVFintype (X : PV) : Fintype X.ι := X.fin
scoped instance instPVLinearOrder (X : PV) : LinearOrder X.ι := X.ord
scoped instance instPVCoeSort : CoeSort PV Type := ⟨Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.pts⟩

protected abbrev nhds (X : PV) (x : X) : Filter X := Aux.proj_nhds (top X) x

protected abbrev Dense (X : PV) (s : Set X) : Prop := Aux.proj_Dense (top X) s

protected abbrev closure (X : PV) (s : Set X) : Set X := Aux.proj_closure (top X) s

end PV

end SAV
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/PV/Coord.lean -/

/-! # Normalized coordinates -/

section

theorem MvPolynomial.IsHomogeneous.eval_smul
    {ι R : Type*} [CommSemiring R] {P : MvPolynomial ι R} {d : ℕ} (h : P.IsHomogeneous d)
    (c : R) (u : ι → R) :
    P.eval (c • u) = c ^ d * P.eval u := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvd : Finsupp.degree v = d := by rw [Finsupp.degree_eq_weight_one]; exact h (MvPolynomial.mem_support_iff.mp hv)
  change (∑ i ∈ v.support, v i) = d at hvd
  simp_rw [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hvd, mul_left_comm]

namespace SAV.PV

section

variable {ι : Type} [LinearOrder ι] {u v : ι → ℂ}

theorem Normalized.ne_zero (h : Normalized u) : u ≠ 0 := by
  rintro rfl
  obtain ⟨i, hi, -⟩ := h
  exact zero_ne_one hi

theorem Normalized.unique {i j : ι}
    (h : u i = 1 ∧ ∀ k < i, u k = 0)
    (k : u j = 1 ∧ ∀ k < j, u k = 0) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'

  · exact (one_ne_zero (h.1.symm.trans (k.2 _ h'))).elim
  · exact h'
  · exact (one_ne_zero (k.1.symm.trans (h.2 _ h'))).elim

theorem Normalized.ext (h : Normalized u) (k : Normalized v)
    (e : ∀ i j, u i * v j = u j * v i) : u = v := by
  obtain ⟨i, hi, i0⟩ := h
  obtain ⟨j, hj, j0⟩ := k
  have q : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · simpa [hi, hj, j0 _ h] using e i j
    · exact h
    · simpa [hi, hj, i0 _ h] using e i j
  subst j
  funext l
  simpa [hi, hj] using e l i

end

variable (X : PV)

@[simp] theorem coord_lead (x : X) : X.coord x (lead X x) = 1 :=
  (X.normalized x).choose_spec.1

theorem coord_before (x : X) {i : X.ι} (h : i < lead X x) : X.coord x i = 0 :=
  (X.normalized x).choose_spec.2 i h

theorem ext {x y : X}
    (e : ∀ i j, X.coord x i * X.coord y j = X.coord x j * X.coord y i) : x = y :=
  X.coord_injective (Normalized.ext (X.normalized x) (X.normalized y) e)
end SAV.PV
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/PV/Product.lean -/

/-! # Segre product -/

section

namespace SAV.PV

theorem segre_top (X Y : PV) (z : X × Y) :
    segre X Y z (toLex (lead X z.1, lead Y z.2)) = 1 ∧
    ∀ j < toLex (lead X z.1, lead Y z.2), segre X Y z j = 0 := by
  refine ⟨by
    change X.coord z.1 (lead X z.1) * Y.coord z.2 (lead Y z.2) = 1
    rw [show X.coord z.1 (lead X z.1) = 1 from (X.normalized z.1).choose_spec.1,
        show Y.coord z.2 (lead Y z.2) = 1 from (Y.normalized z.2).choose_spec.1, mul_one],
    fun j h => ?_⟩
  rcases (Prod.Lex.toLex_lt_toLex (x := ofLex j)).mp h with h | h
  · exact mul_eq_zero_of_left (coord_before X z.1 h) _
  · exact mul_eq_zero_of_right _ (coord_before Y z.2 h.2)

theorem prod_coord (X Y : PV) (z : X × Y) (i : X.ι) (j : Y.ι) :
    (prod X Y).coord z (toLex (i,j)) = X.coord z.1 i * Y.coord z.2 j := rfl

theorem prod_lead (X Y : PV) (z : X × Y) :
    lead (prod X Y) z = toLex (lead X z.1, lead Y z.2) :=
  Normalized.unique ((prod X Y).normalized z).choose_spec (segre_top X Y z)
end SAV.PV
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/PV/Forms.lean -/

/-! # Forms on a projective algebraic set -/

section

namespace SAV.PV


variable (X : PV) {d e : ℕ} {f g : X → ℂ}

/-- Coordinates on the i-th affine open. -/
def aff (x : X) (i j : X.ι) : ℂ := X.coord x j / X.coord x i

theorem exists_smul_normalized {ι : Type} [Fintype ι] [LinearOrder ι]
    {u : ι → ℂ} (hne : u ≠ 0) :
    ∃ (v : ι → ℂ) (c : ℂ), Normalized v ∧ u = c • v := by
  classical
  let s := Finset.univ.filter (fun i => u i ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    exact hne (funext fun i => not_not.mp fun hi => h ⟨i, by simpa [s] using hi⟩)
  let i := s.min' hs
  have hi : u i ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
  refine ⟨(u i)⁻¹ • u, u i, ⟨i, inv_mul_cancel₀ hi, fun j hj => ?_⟩, ?_⟩
  · have h : u j = 0 := not_not.mp fun hj' => hj.not_ge (s.min'_le _ (by simp [s, hj']))
    simp [h]
  · exact (smul_inv_smul₀ hi _).symm

theorem cut_smul {u : X.ι → ℂ} (hne : u ≠ 0)
    (h : ∀ (d : ℕ) (P : MvPolynomial X.ι ℂ), P.IsHomogeneous d →
      (∀ x, P.eval (X.coord x) = 0) → P.eval u = 0) :

    ∃ (x : X) (c : ℂ), u = c • X.coord x := by
  obtain ⟨v,c,hv,rfl⟩ := exists_smul_normalized hne
  have hc : c ≠ 0 := by rintro rfl; exact hne (zero_smul ..)
  obtain ⟨x,rfl⟩ := X.cut hv fun d P hP hvan => by
    have he := h d P hP hvan
    rw [hP.eval_smul] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hc)
  exact ⟨x,c,rfl⟩

theorem ev_apply (p : MvPolynomial X.ι ℂ) (x : X) :
    ev X p x = p.eval (X.coord x) := by
  change (AlgHom.pi fun x => MvPolynomial.aeval (X.coord x)) p x = p.eval (X.coord x)
  rw [AlgHom.pi_apply, aeval_eq_eval]

theorem ev_X (i : X.ι) : ev X (MvPolynomial.X i) = var X i :=
  funext fun x => by rw [ev_apply, eval_X]

theorem mem_forms :
    f ∈ forms X d ↔ ∃ p : MvPolynomial X.ι ℂ, p.IsHomogeneous d ∧ ev X p = f :=
  Submodule.mem_map

theorem ev_mem {p : MvPolynomial X.ι ℂ} (hp : p.IsHomogeneous d) :
    ev X p ∈ forms X d :=
  (mem_forms X).mpr ⟨p,hp,rfl⟩

theorem var_mem (i : X.ι) : var X i ∈ forms X 1 :=
  (mem_forms X).mpr ⟨_, isHomogeneous_X ℂ i, (ev_X X) i⟩

theorem forms_zero : forms X 0 = 1 := by
  change (MvPolynomial.homogeneousSubmodule X.ι ℂ 0).map (ev X).toLinearMap = 1
  rw [homogeneousSubmodule_zero]; exact Submodule.map_one (ev X)

theorem forms_one : forms X 1 = Submodule.span ℂ (Set.range (var X)) := by
  change (MvPolynomial.homogeneousSubmodule X.ι ℂ 1).map (ev X).toLinearMap =
    Submodule.span ℂ (Set.range (var X))
  rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
  exact congrArg (fun v : X.ι → X → ℂ => Submodule.span ℂ (Set.range v)) (funext (ev_X X))

theorem const_mem (c : ℂ) : (fun _ => c) ∈ forms X 0 := by
  rw [forms_zero]
  exact Submodule.mem_one.mpr ⟨c,rfl⟩

theorem one_mem : 1 ∈ forms X 0 := (const_mem X) 1

theorem forms_pow (n : ℕ) : forms X 1 ^ n = forms X n := by
  change ((MvPolynomial.homogeneousSubmodule X.ι ℂ 1).map (ev X).toLinearMap) ^ n = (MvPolynomial.homogeneousSubmodule X.ι ℂ n).map (ev X).toLinearMap
  rw [← Submodule.map_pow, homogeneousSubmodule_one_pow]

theorem forms_mul (d e : ℕ) : forms X d * forms X e = forms X (d + e) := by
  rw [← forms_pow X d, ← (forms_pow X) e, ← pow_add, (forms_pow X)]

theorem mul_mem (hf : f ∈ forms X d) (hg : g ∈ forms X e) :
    f * g ∈ forms X (d + e) := by
  rw [← forms_mul X]
  exact Submodule.mul_mem_mul hf hg

theorem pow_mem (hf : f ∈ forms X d) (n : ℕ) : f ^ n ∈ forms X (d * n) := by
  rw [← forms_pow X, pow_mul, (forms_pow X)]
  exact Submodule.pow_mem_pow _ hf n

instance (d : ℕ) : Module.Finite ℂ (forms X d) :=
  Module.Finite.iff_fg.mpr ((homogeneousSubmodule_fg ..).map _)
end SAV.PV
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/PV/Regular.lean -/

/-! # Topology and regular functions -/

section

namespace SAV.PV

open Filter TopologicalSpace

local instance (X : PV) : TopologicalSpace X := top X

variable (X : PV) {d e : ℕ} {f g : X → ℂ} {x : X}

theorem basic_opens :
    IsTopologicalBasis {s : Set X | ∃ d f, f ∈ forms X d ∧ s = Function.support f} := by
  apply isTopologicalBasis_of_subbasis_of_finiteInter rfl
  constructor
  · exact ⟨0,1,(one_mem X),Set.ext (by simp)⟩
  · rintro - ⟨d,f,hf,rfl⟩ - ⟨e,g,hg,rfl⟩
    exact ⟨_,_,(mul_mem X) hf hg,Set.ext (by simp)⟩

theorem mem_nhds {s : Set X} :
    s ∈ PV.nhds X x ↔ ∃ d f, f ∈ forms X d ∧ f x ≠ 0 ∧ Function.support f ⊆ s := by
  constructor
  · intro h
    obtain ⟨_,⟨d,f,hf,rfl⟩,hx,hsub⟩ := (basic_opens X).mem_nhds_iff.mp h
    exact ⟨d,f,hf,hx,hsub⟩
  · rintro ⟨d,f,hf,hx,hsub⟩
    exact (basic_opens X).mem_nhds_iff.mpr ⟨_,⟨d,f,hf,rfl⟩,hx,hsub⟩


theorem basis_nhds {s : Set X} (h : s ∈ PV.nhds X x) :
    ∃ d f, 0 < d ∧ f ∈ forms X d ∧ f x ≠ 0 ∧ Function.support f ⊆ s := by
  obtain ⟨d,f,hf,hx,hsub⟩ := (mem_nhds X).mp h
  refine ⟨_, _, Nat.succ_pos d, (mul_mem X) hf ((var_mem X) (lead X x)), ?_, ?_⟩
  · simpa [var] using hx
  · intro y hy
    exact hsub ((mul_ne_zero_iff.mp hy).1)

theorem isOpen_support (hf : f ∈ forms X d) : IsOpen X (Function.support f) :=
  (basic_opens X).isOpen ⟨_,_,hf,rfl⟩

theorem isClosed_zero (hf : f ∈ forms X d) : IsClosed X {x | f x = 0} :=
  ⟨(isOpen_support X) hf⟩

theorem eventually_ne_zero (hf : f ∈ forms X d) (hx : f x ≠ 0) :
    ∀ᶠ y in PV.nhds X x, f y ≠ 0 :=
  ((isOpen_support X) hf).mem_nhds hx

theorem isClosed_iff {s : Set X} :
    IsClosed X s ↔ ∀ x, (∀ d f, f ∈ forms X d → (∀ y ∈ s, f y = 0) → f x = 0) → x ∈ s := by
  constructor
  · intro hs x hx
    by_contra hn
    obtain ⟨d,f,hf,hfx,hsub⟩ := (mem_nhds X).mp (hs.isOpen_compl.mem_nhds hn)
    refine hfx (hx d f hf (fun y hy => not_not.mp fun h => ?_))
    exact hsub h hy

  · intro hs
    refine ⟨isOpen_iff_mem_nhds.mpr fun x hn => ?_⟩
    by_contra h
    refine hn (hs x fun d f hf hvan => not_not.mp fun hx => ?_)
    exact h ((mem_nhds X).mpr ⟨d,f,hf,hx,fun y hy hys => hy (hvan y hys)⟩)

namespace RegAt

variable {X}

theorem const (c : ℂ) : RegAt X x (fun _ => c) :=
  ⟨0,1,(one_mem X),one_ne_zero,by rw [one_mul]; exact (const_mem X) _⟩

theorem zero : RegAt X x 0 := const 0

theorem one : RegAt X x 1 := const 1

theorem add (h : RegAt X x f) (k : RegAt X x g) : RegAt X x (f + g) := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  obtain ⟨e,b,hb,hbx,hbg⟩ := k
  refine ⟨_,_,(mul_mem X) ha hb,mul_ne_zero hax hbx, ?_⟩
  rw [mul_add, mul_right_comm a b f, mul_assoc a b g]
  exact Submodule.add_mem _ ((mul_mem X) haf hb) ((mul_mem X) ha hbg)

theorem neg (h : RegAt X x f) : RegAt X x (-f) := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  exact ⟨d,a,ha,hax,by rw [mul_neg]; exact Submodule.neg_mem _ haf⟩

theorem sub (h : RegAt X x f) (k : RegAt X x g) : RegAt X x (f - g) := by
  rw [sub_eq_add_neg]
  exact (RegAt.add h (RegAt.neg k))


theorem mul (h : RegAt X x f) (k : RegAt X x g) : RegAt X x (f * g) := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  obtain ⟨e,b,hb,hbx,hbg⟩ := k
  refine ⟨_,_,(mul_mem X) ha hb,mul_ne_zero hax hbx, ?_⟩
  rw [mul_mul_mul_comm]
  exact (mul_mem X) haf hbg

theorem pow (h : RegAt X x f) (n : ℕ) : RegAt X x (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact (RegAt.mul ih h)

theorem eventually (h : RegAt X x f) : ∀ᶠ y in PV.nhds X x, RegAt X y f := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  exact ((eventually_ne_zero X) ha hax).mono fun y hy => ⟨d,a,ha,hy,haf⟩

theorem eventually_ne (h : RegAt X x f) (hx : f x ≠ 0) :
    ∀ᶠ y in PV.nhds X x, f y ≠ 0 := by
  obtain ⟨_d,a,_ha,hax,haf⟩ := h
  exact ((eventually_ne_zero X) haf (mul_ne_zero hax hx)).mono fun y hy =>
    (mul_ne_zero_iff.mp hy).2

end RegAt

theorem regAt_of_fraction {a b : X → ℂ} (ha : a ∈ forms X d) (hb : b ∈ forms X d)
    (hx : b x ≠ 0) (h : ∀ᶠ y in PV.nhds X x, b y * f y = a y) : RegAt X x f := by

  obtain ⟨e,c,hc,hcx,hsub⟩ := (mem_nhds X).mp h
  refine ⟨_,_,(mul_mem X) hc hb, mul_ne_zero hcx hx, ?_⟩
  have eq : c * b * f = c * a := funext fun y => by
    simp only [Pi.mul_apply, mul_assoc]
    by_cases hy : c y = 0
    · rw [hy, zero_mul, zero_mul]
    exact congrArg _ (hsub hy)
  rw [eq]
  exact (mul_mem X) hc ha

theorem regAt_div (hf : f ∈ forms X d) (hg : g ∈ forms X d) (hx : g x ≠ 0) :
    RegAt X x (f / g) :=
  (regAt_of_fraction X) hf hg hx (((eventually_ne_zero X) hg hx).mono fun _ hy =>
    mul_div_cancel₀ _ hy)

theorem regAt_aff {i : X.ι} (hx : X.coord x i ≠ 0) (j : X.ι) :
    RegAt X x (fun y => aff X y i j) :=
  (regAt_div X) ((var_mem X) j) ((var_mem X) i) hx

namespace RegAt

variable {X}

theorem congr (h : RegAt X x f) (k : f =ᶠ[PV.nhds X x] g) : RegAt X x g := by
  obtain ⟨_d,a,ha,hax,haf⟩ := h
  exact (regAt_of_fraction X) haf ha hax (k.mono fun y hy => by rw [← hy]; rfl)


theorem inv (h : RegAt X x f) (hx : f x ≠ 0) : RegAt X x f⁻¹ := by
  have hev := (RegAt.eventually_ne h hx)
  obtain ⟨_d,a,ha,hax,haf⟩ := h
  refine (regAt_of_fraction X) ha haf (mul_ne_zero hax hx) (hev.mono fun y hy => ?_)
  rw [Pi.mul_apply, Pi.inv_apply, mul_assoc, mul_inv_cancel₀ hy, mul_one]

theorem div (h : RegAt X x f) (k : RegAt X x g) (hx : g x ≠ 0) : RegAt X x (f / g) := by
  rw [div_eq_mul_inv]
  exact (RegAt.mul h (RegAt.inv k hx))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → ℂ}
    (h : ∀ i ∈ s, RegAt X x (f i)) : RegAt X x (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact RegAt.add (h i (by simp)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end RegAt

end SAV.PV
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/PV/Morphisms.lean -/

/-! # Projective morphisms -/

section

namespace SAV.PV

open Filter

/-- Induction on a form by adding and multiplying. -/
theorem form_induction (X : PV) {P : ℕ → (X → ℂ) → Prop}
    (const : ∀ c : ℂ, P 0 (fun _ => c))
    (var_h : ∀ i, P 1 (var X i))
    (zero : ∀ d, P d 0)
    (add : ∀ {d f g}, P d f → P d g → P d (f + g))
    (mul : ∀ {d e f g}, P d f → P e g → P (d + e) (f * g))
    {d : ℕ} {f : X → ℂ} (hf : f ∈ forms X d) : P d f := by
  induction d generalizing f with
  | zero =>
    rw [forms_zero, Submodule.mem_one] at hf
    obtain ⟨c,rfl⟩ := hf
    exact const c
  | succ d ih =>
    rw [← (forms_mul X) d 1] at hf
    refine Submodule.mul_induction_on hf (fun f hf g hg => mul (ih hf) ?_) (fun _ _ => add)
    rw [forms_one X] at hg
    induction hg using Submodule.span_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h; exact var_h i
    | zero => exact zero _
    | add _ _ _ _ a b => exact add a b
    | smul c _ _ a => exact mul (const c) a

/-- The degree-d forms presenting φ run as a tuple with common scalar factor g. -/
def Presents (X Y : PV) (φ : X → Y) (d : ℕ) (g : X → ℂ) : Prop :=
  ∀ i, g * (var Y i ∘ φ) ∈ forms X d


variable {X Y Z : PV} {φ : X → Y} {ψ : Y → Z}

theorem Presents.pull {d : ℕ} {g : X → ℂ} (h : (Presents X) Y φ d g)
    {n : ℕ} {f : Y → ℂ} (hf : f ∈ forms Y n) :
    g ^ n * (f ∘ φ) ∈ forms X (d * n) := by
  refine form_induction Y (P := fun n f => g ^ n * (f ∘ φ) ∈ forms X (d*n))
    ?_ ?_ ?_ ?_ ?_ hf
  · intro c; rw [pow_zero, one_mul, mul_zero]; exact (const_mem X) c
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
    exact (mul_mem X) h1 h2

theorem Reg.presents (h : Reg X Y φ) (x : X) :
    ∃ d g, g x ≠ 0 ∧ (Presents X) Y φ d g := h x

theorem Reg.id (X : PV) : Reg X X id := by
  intro x
  refine ⟨1,1,one_ne_zero, fun i => ?_⟩
  rw [one_mul]; exact (var_mem X) _


theorem Reg.const (X Y : PV) (y : Y) : Reg X Y (fun _ => y) := by
  intro x
  refine ⟨0,1,one_ne_zero, fun i => ?_⟩
  rw [one_mul]; exact (const_mem X) _

theorem Reg.comp (k : Reg Y Z ψ) (h : Reg X Y φ) : Reg X Z (ψ ∘ φ) := by
  intro x
  obtain ⟨d,g,hx,hg⟩ := (Reg.presents h x)
  obtain ⟨e,t,hy,ht⟩ := k (φ x)
  refine ⟨d * e, g ^ e * (t ∘ φ), mul_ne_zero (pow_ne_zero _ hx) hy, fun i => ?_⟩
  rw [mul_assoc]
  exact (Presents.pull hg) (ht i)

theorem Reg.tendsto (h : Reg X Y φ) (x : X) : Tendsto φ (PV.nhds X x) (PV.nhds Y (φ x)) := by
  obtain ⟨d,g,hx,hg⟩ := (Reg.presents h x)
  refine tendsto_def.mpr (fun s hs => (mem_nhds X).mpr ?_)
  obtain ⟨n,f,hf,hfx,hsub⟩ := (mem_nhds Y).mp hs
  exact ⟨_,_,(Presents.pull hg) hf,mul_ne_zero (pow_ne_zero _ hx) hfx,
    fun _ hz => hsub (mul_ne_zero_iff.mp hz).2⟩

local instance (X : PV) : TopologicalSpace X := top X
theorem Reg.continuous (h : Reg X Y φ) : @Continuous X Y (top X) (top Y) φ :=
  (@continuous_iff_continuousAt X Y (top X) (top Y) φ).mpr (Reg.tendsto h)


theorem RegAt.comp {x : X} {f : Y → ℂ} (k : RegAt Y (φ x) f) (h : Reg X Y φ) :
    RegAt X x (f ∘ φ) := by
  obtain ⟨d,g,hx,hg⟩ := (Reg.presents h x)
  obtain ⟨n,b,hb,hbx,hbf⟩ := k
  refine ⟨_,_, (Presents.pull hg) hb,mul_ne_zero (pow_ne_zero _ hx) hbx,?_⟩
  rw [mul_assoc]
  exact (Presents.pull hg) hbf

theorem Reg.isClosed_eq {φ' : X → Y} (h : Reg X Y φ) (k : Reg X Y φ') :
    IsClosed X {x | φ x = φ' x} := by
  rw [(isClosed_iff X)]
  intro x van
  change φ x = φ' x
  obtain ⟨d,g,hx,hg⟩ := h x
  obtain ⟨e,t,kx,ht⟩ := k x
  refine (PV.ext Y) fun i j => ?_
  apply mul_left_cancel₀ (mul_ne_zero hx kx)
  have hvan := van _ _ ((forms X (d+e)).sub_mem
    ((mul_mem X) (hg i) (ht j)) ((mul_mem X) (hg j) (ht i))) (by
      intro z hz
      change φ z = φ' z at hz
      simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, hz]
      exact sub_eq_zero.mpr (by ac_rfl))

  rw [mul_mul_mul_comm (g x) (t x), mul_mul_mul_comm (g x) (t x)]
  exact sub_eq_zero.mp hvan
end SAV.PV
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/PV/ProdMap.lean -/

/-! # Morphisms into products -/

section

namespace SAV.PV

variable (X Y : PV)

theorem reg_fst : Reg (prod X Y) X Prod.fst := by
  intro z
  refine ⟨1, var Y (lead Y z.2) ∘ Prod.snd, ?_, fun i => ?_⟩
  · change Y.coord z.2 (lead Y z.2) ≠ 0
    have h1 : Y.coord z.2 (lead Y z.2) = 1 := (Y.normalized z.2).choose_spec.1
    rw [h1]; exact one_ne_zero
  · rw [mul_comm]; exact var_mem (prod X Y) (toLex (i, lead Y z.2))

theorem reg_snd : Reg (prod X Y) Y Prod.snd := by
  intro z
  refine ⟨1, var X (lead X z.1) ∘ Prod.fst, ?_, fun i => ?_⟩
  · change X.coord z.1 (lead X z.1) ≠ 0
    have h1 : X.coord z.1 (lead X z.1) = 1 := (X.normalized z.1).choose_spec.1
    rw [h1]; exact one_ne_zero
  · exact var_mem (prod X Y) (toLex (lead X z.1, i))

variable {X Y} {Z : PV}

theorem Reg.pair {φ : Z → X} {ψ : Z → Y} (h : Reg Z X φ) (k : Reg Z Y ψ) :
    Reg Z (prod X Y) (fun z => (φ z, ψ z)) := by
  intro z
  obtain ⟨d,g,hx,hg⟩ := h z
  obtain ⟨e,t,kx,ht⟩ := k z
  refine ⟨d+e,g*t,mul_ne_zero hx kx,fun ij => ?_⟩
  change g * t * ((var X (ofLex ij).1 ∘ φ) * (var Y (ofLex ij).2 ∘ ψ)) ∈ _
  rw [mul_mul_mul_comm]
  exact (mul_mem Z) (hg _) (ht _)


theorem Reg.fst {φ : Z → prod X Y} (h : Reg Z (prod X Y) φ) :
    Reg Z X (fun z => (φ z).1) :=
  (reg_fst X Y).comp h

theorem Reg.snd {φ : Z → prod X Y} (h : Reg Z (prod X Y) φ) :
    Reg Z Y (fun z => (φ z).2) :=
  (reg_snd X Y).comp h

theorem Reg.isClosed_graph {φ : X → Y} (h : Reg X Y φ) :
    IsClosed (prod X Y) {z | φ z.1 = z.2} :=
  ((Reg.comp h (reg_fst X Y))).isClosed_eq (reg_snd X Y)
end SAV.PV
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/PV/Proj.lean -/

/-! # Projective space -/

section


namespace SAV.PV

/-- Projective space on coordinates `ι`. -/
abbrev proj (ι : Type) [Fintype ι] [LinearOrder ι] : PV where
  pts := {u : ι → ℂ // Normalized u}
  ι := ι
  fin := inferInstance
  ord := inferInstance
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
  fun _ _ h => congrArg (var (proj (Fin 2)) 1) h

/-- The point at infinity. -/
def infinity : proj (Fin 2) :=
  ⟨fun i => if i = 0 then 0 else 1,1,rfl,fun j hj => if_pos (by omega)⟩

@[simp] theorem coord_infinity_zero : (proj (Fin 2)).coord infinity 0 = 0 := rfl
@[simp] theorem coord_infinity_one : (proj (Fin 2)).coord infinity 1 = 1 := rfl

theorem affine_ne_infinity (t : ℂ) : affine t ≠ infinity :=
  fun h => one_ne_zero (α := ℂ) (congrArg (var (proj (Fin 2)) 0) h)

/-- Scalar regular functions as maps to the projective line. -/
theorem reg_affine (X : PV) {f : X → ℂ} :
    Reg X (proj (Fin 2)) (fun x => affine (f x)) ↔ ∀ x, RegAt X x f := by
  constructor
  · intro h x
    obtain ⟨d,g,hx,hg⟩ := h x
    refine ⟨d,g,?_,hx,hg 1⟩
    simpa using show g * 1 ∈ forms X d from hg 0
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

namespace SAV

scoped instance instAVAdd (X : AV) : AddCommGroup X.pts := X.add
scoped instance instAVCoePV : Coe AV PV := ⟨Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.toPV⟩
scoped instance instAVCoeSort : CoeSort AV Type := ⟨fun X => X.pts⟩

end SAV

end Conjectures.Bsd.ShaAvProjectivizeV1
