import Conjectures.Bsd.ClosureShaAvTorusV1.M02GreenPvAv

/-!
Properness (`PV.Reg.isClosed_range`) and linear parameter existence
(`AV.params_nonempty`) wired directly onto `Conjectures.Bsd.ClosureShaAvCoarseV1`.
Zero shadow definitions; zero unused `Inf`/`Arc`/`SmoothKit` dependencies.

Attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/Polar/{Minor,FormsDet},
  OAI/NumberTheory/ShaAV/PV/{Rank,Biforms,Basepoint,Proper},
  OAI/NumberTheory/ShaAV/Smooth/ParamsLinear.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTorusV1

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw

local instance instCoeAVPV3 : Coe AV PV := ⟨AV.toPV⟩

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Polar/Minor -/
/-!
# Square minors for infinite row sets

The matrix still has finitely many columns. Related finite-index rank
lemma: `BSD.C04.Minor.exists_minor`.
-/

namespace Polar

open Module Matrix

variable {K V ι σ : Type*} [Field K]

/-- Extract an independent family of the given size. -/
lemma select_independent [AddCommGroup V] [Module K V] [Fintype ι]
    {u : σ → V} {W : Submodule K V} [Module.Finite K W]
    (hu : Submodule.span K (Set.range u) = W)
    (hd : finrank K W = Fintype.card ι) :
    ∃ c : ι → σ, LinearIndependent K (u ∘ c) := by
  obtain ⟨s, hsu, hs, hli⟩ := exists_linearIndependent K (Set.range u)
  have hs' : Submodule.span K (Set.range (Subtype.val : s → V)) = W := by
    rwa [Subtype.range_val, hs]
  haveI : Module.Finite K (Submodule.span K (Set.range (Subtype.val : s → V))) :=
    hs'.symm ▸ ‹_›
  haveI := (Basis.span hli).linearIndependent.finite
  letI := Fintype.ofFinite s
  let e : ι ≃ s := Fintype.equivOfCardEq (by rw [← hd, ← hs', finrank_span_eq_card hli])
  choose c hc using fun i => hsu (e i).property
  have h : u ∘ c = Subtype.val ∘ e := funext hc
  exact ⟨c, h.symm ▸ hli.comp _ e.injective⟩

variable [Fintype ι] [DecidableEq ι]

/-- Injectivity is detected by a nonzero square minor. -/
theorem minor_test (M : Matrix σ ι K) :
    (∀ v, M *ᵥ v = 0 → v = 0) ↔ ∃ r : ι → σ, (M.submatrix r id).det ≠ 0 := by
  constructor
  · intro h
    let rows (i : σ) : (ι → K) →ₗ[K] K := (LinearMap.proj i).comp M.mulVecLin
    have sp : Submodule.span K (Set.range rows) = ⊤ := by
      refine Submodule.span_eq_top_of_ne_zero ?_
      intro v hv
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (mt (h v) hv)
      exact ⟨rows i, ⟨i, rfl⟩, hi⟩
    have hd : finrank K ((ι → K) →ₗ[K] K) = Fintype.card ι :=
      Subspace.dual_finrank_eq.trans (finrank_fintype_fun_eq_card ..)
    obtain ⟨r, hr⟩ := select_independent sp (by rwa [finrank_top])
    refine ⟨r, fun hdet => ?_⟩
    obtain ⟨v, hv, hv'⟩ := exists_mulVec_eq_zero_iff.mpr hdet
    let Z : Submodule K ((ι → K) →ₗ[K] K) := LinearMap.ker (LinearMap.applyₗ v)
    have hZ : ⊤ ≤ Z := by
      rw [← hr.span_eq_top_of_card_eq_finrank' hd.symm]
      exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact congrFun hv' i)
    exact hv (h v (funext fun i => hZ (show rows i ∈ ⊤ from trivial)))
  · rintro ⟨r, hr⟩ v hv
    exact not_ne_iff.mp fun h => hr (exists_mulVec_eq_zero_iff.mp
      ⟨v, h, funext fun i => congrFun hv (r i)⟩)

/-- Independence of functions is detected by a square evaluation minor. -/
theorem eval_minor_test (f : ι → σ → K) :
    LinearIndependent K f ↔ ∃ x : ι → σ, (Matrix.of fun i j => f j (x i)).det ≠ 0 := by
  let M : Matrix σ ι K := .of fun i j => f j i
  change _ ↔ ∃ x : ι → σ, (M.submatrix x id).det ≠ 0
  have h (v : ι → K) : ∑ j, v j • f j = M *ᵥ v := by
    ext i
    simp [mulVec, dotProduct, M, mul_comm]
  rw [← minor_test, Fintype.linearIndependent_iff]
  simp only [h]
  exact ⟨fun h v hv => funext (h v hv), fun h v hv => congrFun (h v hv)⟩

end Polar


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Polar/FormsDet -/
/-!
# Determinants of forms
-/

namespace PV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

/-- If each row has a fixed degree, the determinant is a form of the total degree. -/
theorem forms_det_mem (X : PV) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (M : X → Matrix ι ι ℂ)
    (h : ∀ i j, (fun x => M x i j) ∈ X.forms (d i)) :
    (fun x => (M x).det) ∈ X.forms (∑ i, d i) := by
  let N (i j : ι) (x : X) := M x j i
  have he : (fun x => (M x).det) = (Matrix.of N).det := by
    funext x
    rw [← Matrix.det_transpose (M x)]
    exact ((Pi.evalRingHom _ x).map_det (Matrix.of N)).symm
  rw [he, Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  apply Submodule.smul_of_tower_mem _ (σ.sign : ℤ)
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using (PV.one_mem X)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (PV.mul_mem X) (h a (σ a)) ih

end PV


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/PV/Rank -/
/-! # Openness of rank conditions -/

section
noncomputable section

namespace PV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

open Filter

variable (X : PV) {σ : Type*} {d : ℕ} {x : X}

theorem eventually_linearIndependent {ι : Type*} [Finite ι]
    (p : X → ι → σ → ℂ) (hp : ∀ i t, (fun x => p x i t) ∈ X.forms d)
    (h : LinearIndependent ℂ (p x)) :
    ∀ᶠ y in PVX.pnhds X x, LinearIndependent ℂ (p y) := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨t, hx⟩ := (Polar.eval_minor_test _).mp h
  have hdet := PV.forms_det_mem X (d := fun _ => d)
    (fun y => Matrix.of fun i j => p y j (t i)) (fun _ _ => hp _ _)
  exact ((PV.eventually_ne_zero X) hdet hx).mono fun _ hy => (Polar.eval_minor_test _).mpr ⟨t, hy⟩

/-- A polynomially moving subspace of a fixed finite-dimensional function space,
full at `x` with specialization lifts, stays full near `x`. -/
theorem eventually_submodule_eq
    (V : Submodule ℂ (σ → ℂ)) [Module.Finite ℂ V]
    (R : X → Submodule ℂ (σ → ℂ)) (le : ∀ y, R y ≤ V)
    (lift : ∀ f ∈ V, ∃ p : X → σ → ℂ,
      (∀ y, p y ∈ R y) ∧ (∀ t, (fun y => p y t) ∈ X.forms d) ∧ p x = f) :
    ∀ᶠ y in PVX.pnhds X x, R y = V := by
  let b := Module.finBasis ℂ V
  choose p hp form eval using fun i => lift (b i) (b i).property
  have li : LinearIndependent ℂ (fun i => p i x) := by
    rw [funext eval]
    exact b.linearIndependent.map' V.subtype V.ker_subtype
  refine ((PV.eventually_linearIndependent X) (fun y i => p i y) form li).mono ?_
  intro y hy
  have span : Submodule.span ℂ (Set.range (fun i => p i y)) ≤ R y :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hp i y)
  have eq := Submodule.eq_of_le_of_finrank_le (span.trans (le y))
    (by rw [finrank_span_eq_card hy, Fintype.card_fin])
  rw [eq] at span
  exact le_antisymm (le y) span

end PV
end
end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/PV/Biforms -/
/-! # Forms on products -/

section
noncomputable section

namespace PV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

/-- Pullback all scalar functions along a map of sets. -/
def precomp {α β : Type*} (f : α → β) : (β → ℂ) →ₐ[ℂ] (α → ℂ) :=
  AlgHom.pi fun x => Pi.evalAlgHom ℂ (fun _ => ℂ) (f x)

variable (X Y : PV) {d : ℕ}

/-- Forms on the Segre product are spanned by outer products of forms. -/
theorem forms_prod (d : ℕ) :
    (SAV.PV.prod X Y).forms d =
      ((X.forms d).map (precomp Prod.fst).toLinearMap *
        (Y.forms d).map (precomp Prod.snd).toLinearMap :
        Submodule ℂ (X × Y → ℂ)) := by
  rw [← PV.forms_pow (SAV.PV.prod X Y) d, ← PV.forms_pow X d, ← PV.forms_pow Y d,
    Submodule.map_pow, Submodule.map_pow, ← mul_pow]
  congr 1
  rw [forms_one, forms_one, forms_one, Submodule.map_span, Submodule.map_span,
    Submodule.span_mul_span]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨ij,rfl⟩
    exact ⟨_,⟨_,⟨(ofLex ij).1,rfl⟩,rfl⟩,_,⟨_,⟨(ofLex ij).2,rfl⟩,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
    exact ⟨toLex (i,j),rfl⟩

theorem prod_mem {f : X → ℂ} {g : Y → ℂ} (hf : f ∈ X.forms d) (hg : g ∈ Y.forms d) :
    (fun z => f z.1 * g z.2) ∈ (SAV.PV.prod X Y).forms d := by
  rw [(PV.forms_prod X Y)]
  exact Submodule.mul_mem_mul
    (M := (X.forms d).map (precomp Prod.fst).toLinearMap)
    (N := (Y.forms d).map (precomp Prod.snd).toLinearMap)
    (Submodule.mem_map.mpr ⟨_,hf,rfl⟩)
    (Submodule.mem_map.mpr ⟨_,hg,rfl⟩)

variable {p : X × Y → ℂ}

theorem prod_induction (hp : p ∈ (SAV.PV.prod X Y).forms d)
    {P : (X × Y → ℂ) → Prop}
    (prod : ∀ f ∈ X.forms d, ∀ g ∈ Y.forms d, P (fun z => f z.1 * g z.2))
    (add : ∀ f g, P f → P g → P (f + g)) :
    P p := by
  rw [(PV.forms_prod X Y)] at hp
  refine Submodule.mul_induction_on hp ?_ add
  rintro _ ⟨_,hf,rfl⟩ _ ⟨_,hg,rfl⟩
  exact prod _ hf _ hg

theorem restrict_left_mem (hp : p ∈ (SAV.PV.prod X Y).forms d) (y : Y) :
    (fun x => p (x,y)) ∈ X.forms d := by
  refine (PV.prod_induction X Y) hp (P := fun p => (fun x => p (x,y)) ∈ X.forms d)
    (fun f hf g _ => ?_) (fun _ _ => Submodule.add_mem _)
  change (fun x => f x * g y) ∈ _
  simp_rw [mul_comm _ (g y)]
  exact Submodule.smul_mem _ _ hf

theorem restrict_right_mem (hp : p ∈ (SAV.PV.prod X Y).forms d) (x : X) :
    (fun y => p (x,y)) ∈ Y.forms d :=
  (PV.prod_induction X Y) hp (P := fun p => (fun y => p (x,y)) ∈ Y.forms d)
    (fun f _ _ hg => Submodule.smul_mem _ (f x) hg)
    (fun _ _ => Submodule.add_mem _)

end PV
end
end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/PV/Basepoint -/
/-!
# Basepoint ideals on a classical projective variety

We use a projective Nullstellensatz in the ring of forms.  We take forms in
the concrete sense of polynomial functions on normalized points; their
degree is a predicate rather than part of the function type.
-/

section

open MvPolynomial Filter

namespace PV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

variable (X : PV) (R : ℕ → Submodule ℂ (X → ℂ))

/-- Homogeneous ideal lifted to the ambient polynomial ring. -/
private noncomputable def liftIdeal : Ideal (MvPolynomial X.ι ℂ) :=
  Ideal.span {P | ∃ n, IsHomogeneous P n ∧ X.ev P ∈ R n}

private theorem of_mem_liftIdeal
    (hmul : ∀ m n, R m * X.forms n ≤ R (m + n))
    {d : ℕ} {P : MvPolynomial X.ι ℂ} (hP : IsHomogeneous P d)
    (h : P ∈ liftIdeal X R) : X.ev P ∈ R d := by
  rw [← homogeneousComponent_eq_self hP]
  clear hP
  unfold liftIdeal Ideal.span at h
  induction h using Submodule.closure_induction with
  | zero => simp
  | add _ _ _ _ h k =>
      rw [map_add, map_add]
      exact (R d).add_mem h k
  | smul_mem A B h =>
      obtain ⟨m, hB, h⟩ := h
      rw [smul_eq_mul, mul_comm, ← sum_homogeneousComponent A, Finset.mul_sum, map_sum, map_sum]
      apply Submodule.sum_mem
      intro n _
      have hA := homogeneousComponent_isHomogeneous n A
      rw [homogeneousComponent_of_mem (hB.mul hA)]
      split
      · subst d
        rw [map_mul]
        exact hmul m n (Submodule.mul_mem_mul h ⟨_, hA, rfl⟩)
      · simp

private theorem radical_liftIdeal
    {d : ℕ} (hd : 0 < d) {P : MvPolynomial X.ι ℂ} (hP : IsHomogeneous P d)
    (hbase : ∀ x, X.ev P x ≠ 0 → ∃ m g, g ∈ R m ∧ g ∈ X.forms m ∧ g x ≠ 0) :
    P ∈ (liftIdeal X R).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  intro u hu
  rw [aeval_eq_eval]
  by_cases hz : u = 0
  · subst u
    simpa [zero_pow hd.ne'] using hP.eval_smul 0 0
  have hub {m : ℕ} {Q : MvPolynomial X.ι ℂ} (hQ : IsHomogeneous Q m)
      (h : X.ev Q ∈ R m) : eval u Q = 0 := by
    rw [← aeval_eq_eval]
    exact hu Q (Ideal.subset_span ⟨_, hQ, h⟩)
  obtain ⟨x, c, hx⟩ : ∃ (x : X) (c : ℂ), u = c • X.coord x := by
    apply (PV.cut_smul X) hz
    intro m Q hQ h
    apply hub hQ
    have he : X.ev Q = 0 := funext fun y ↦ by rw [ev_apply, h]; rfl
    rw [he]
    exact (R m).zero_mem
  rw [hx, hP.eval_smul]
  by_contra hn
  have hnx : X.ev P x ≠ 0 := by
    rw [ev_apply]
    exact (mul_ne_zero_iff.mp hn).2
  obtain ⟨m, _, h, hform, hne⟩ := hbase x hnx
  obtain ⟨Q, hQ, rfl⟩ := (PV.mem_forms X).mp hform
  have hc : c ≠ 0 := by
    rintro rfl
    exact hz (by simpa using hx)
  have hzQ := hub hQ h
  rw [hx, hQ.eval_smul] at hzQ
  rw [ev_apply] at hne
  exact mul_ne_zero (pow_ne_zero _ hc) hne hzQ

private theorem eventually_radical_pow :
    ∀ᶠ k : ℕ in atTop, (liftIdeal X R).radical ^ k ≤ liftIdeal X R := by
  obtain ⟨n, hn⟩ := (liftIdeal X R).exists_radical_pow_le_of_fg
    (IsNoetherian.noetherian _)
  exact (eventually_ge_atTop n).mono fun _ h ↦ (Ideal.pow_le_pow_right h).trans hn

/-- In a graded module of scalar functions over forms, membership of a
positive-degree form up to taking powers can be checked by basepoints. -/
theorem eventually_pow_mem
    (hmul : ∀ m n, R m * X.forms n ≤ R (m + n))
    {d : ℕ} (hd : 0 < d) {f : X → ℂ} (hf : f ∈ X.forms d)
    (hbase : ∀ x, f x ≠ 0 → ∃ m g, g ∈ R m ∧ g ∈ X.forms m ∧ g x ≠ 0) :
    ∀ᶠ k : ℕ in atTop, f ^ k ∈ R (d * k) := by
  obtain ⟨P, hP, rfl⟩ := (PV.mem_forms X).mp hf
  have h := radical_liftIdeal X R hd hP hbase
  refine (eventually_radical_pow X R).mono fun k hk ↦ ?_
  rw [← map_pow]
  exact of_mem_liftIdeal X R hmul (hP.pow k) (hk (Ideal.pow_mem_pow h k))

/-- If there are no basepoints, the graded module contains all forms in
sufficiently high degrees. -/
theorem eventually_forms_le
    (hmul : ∀ m n, R m * X.forms n ≤ R (m + n))
    (hbase : ∀ x, ∃ m g, g ∈ R m ∧ g ∈ X.forms m ∧ g x ≠ 0) :
    ∀ᶠ k : ℕ in atTop, X.forms k ≤ R k := by
  have h : ∀ k : ℕ, ∀ P ∈ homogeneousSubmodule X.ι ℂ 1 ^ k,
      P ∈ (liftIdeal X R).radical ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, pow_succ]
        intro P hP
        refine Submodule.mul_induction_on hP ?_ (fun _ _ ↦ Ideal.add_mem _)
        intro A hA B hB
        exact Ideal.mul_mem_mul (ih A hA)
          (radical_liftIdeal X R Nat.one_pos hB fun x _ ↦ hbase x)
  simp only [homogeneousSubmodule_one_pow] at h
  refine (eventually_radical_pow X R).mono ?_
  rintro k hk _ ⟨P, hP, rfl⟩
  exact of_mem_liftIdeal X R hmul hP (hk (h k P hP))

/-- A basepoint-free vector space of forms generates sufficiently high degrees. -/
theorem eventually_mul_forms_eq
    {d : ℕ} (V : Submodule ℂ (X → ℂ)) (hV : V ≤ X.forms d)
    (hbase : ∀ x, ∃ f ∈ V, f x ≠ 0) :
    ∀ᶠ n : ℕ in atTop, V * X.forms n = X.forms (d + n) := by
  let J := fun k ↦ if d ≤ k then V * X.forms (k - d) else 0
  have h : ∀ᶠ k : ℕ in atTop, X.forms k ≤ J k := by
    apply (PV.eventually_forms_le X) J
    · intro m n
      by_cases h : d ≤ m
      · have h' : d ≤ m + n := by omega
        simp only [J, if_pos h, if_pos h', mul_assoc, forms_mul,
          show m + n - d = m - d + n by omega, le_refl]
      · simp [J, h]
    · intro x
      obtain ⟨f, hf, hfx⟩ := hbase x
      exact ⟨d, f, by simpa [J, forms_zero] using hf, hV hf, hfx⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  refine (eventually_ge_atTop k).mono fun n hn ↦ le_antisymm ?_ ?_
  · rw [← forms_mul]
    gcongr
  · simpa [J] using hk (d + n) (by omega)

open scoped Pointwise in
theorem eventually_span_eq
    {d : ℕ} (s : Set (X → ℂ)) (hs : ∀ f ∈ s, f ∈ X.forms d)
    (hbase : ∀ x, ∃ f ∈ s, f x ≠ 0) :
    ∀ᶠ n : ℕ in atTop,
      Submodule.span ℂ {h | ∃ f ∈ s, ∃ g ∈ X.forms n, h = f * g} =
      X.forms (d + n) := by
  have hs' : Submodule.span ℂ s ≤ X.forms d :=
    Submodule.span_le.mpr fun f hf ↦ hs f hf
  have hb : ∀ x, ∃ f ∈ Submodule.span ℂ s, f x ≠ 0 := by
    intro x
    obtain ⟨f, hf, hfx⟩ := hbase x
    exact ⟨f, Submodule.subset_span hf, hfx⟩
  refine ((PV.eventually_mul_forms_eq X) _ hs' hb).mono ?_
  intro n hn
  have : {h | ∃ f ∈ s, ∃ g ∈ X.forms n, h = f * g} = s * (X.forms n : Set (X → ℂ)) := by
    ext h
    simp only [Set.mem_setOf_eq, Set.mem_mul, SetLike.mem_coe]
    simp [eq_comm]
  rw [this, ← Submodule.span_mul_span, Submodule.span_eq, hn]

end PV

/-!
### Eventual saturation

Call `f` in degree `d` a candidate if it becomes a form after multiplying
by *any* form of positive degree. Multiplying by the coordinates realizes
candidates inside tuples of forms of degree `d + 1`. Noetherianity forces
bounded generating degrees, so at high degree every candidate already is
a form.
-/

namespace PV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

variable (X : PV)

private def Candidate (d : ℕ) (f : X → ℂ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ g ∈ X.forms m, f * g ∈ X.forms (d + m)

/-- Recover a candidate from a tuple of its coordinate multiples. -/
private noncomputable def readCoeff (d : ℕ) :
    (X.ι → MvPolynomial X.ι ℂ) →+ (X → ℂ) where
  toFun A x := X.ev (homogeneousComponent (d + 1) (A (X.lead x))) x
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- Growing submodules generated by polynomial tables for candidates. -/
private noncomputable def candidateSpan (D : ℕ) :
    Submodule (MvPolynomial X.ι ℂ) (X.ι → MvPolynomial X.ι ℂ) :=
  Submodule.span _ {A | ∃ d ≤ D, ∃ f, Candidate X d f ∧
    ∀ i, IsHomogeneous (A i) (d + 1) ∧ X.ev (A i) = f * X.var i}

private theorem readCoeff_smul (n : ℕ) {d : ℕ} {A : X.ι → MvPolynomial X.ι ℂ}
    {f : X → ℂ}
    (hA : ∀ i, IsHomogeneous (A i) (d + 1) ∧ X.ev (A i) = f * X.var i)
    {m : ℕ} {B : MvPolynomial X.ι ℂ} (hB : IsHomogeneous B m) :
    readCoeff X n (B • A) = if n = d + m then f * X.ev B else 0 := by
  funext x
  have hx : X.var (X.lead x) x = 1 := (PV.coord_lead X) x
  change X.ev (homogeneousComponent (n + 1) (B * A (X.lead x))) x = _
  rw [homogeneousComponent_of_mem (hB.mul (hA _).1),
      show m + (d + 1) = d + m + 1 by omega]
  simp only [add_left_inj]
  split
  · rw [map_mul, (hA _).2, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, hx, mul_one, mul_comm]
  · rw [map_zero]

private theorem readCoeff_mem {D n : ℕ} (hn : D < n)
    {A : X.ι → MvPolynomial X.ι ℂ} (h : A ∈ candidateSpan X D) :
    readCoeff X n A ∈ X.forms n := by
  unfold candidateSpan at h
  induction h using Submodule.closure_induction with
  | zero => simp
  | add _ _ _ _ h k =>
      rw [map_add]
      exact Submodule.add_mem _ h k
  | smul_mem B A h =>
      obtain ⟨d, hd, f, hf, hA⟩ := h
      rw [← sum_homogeneousComponent B, Finset.sum_smul, map_sum]
      apply Submodule.sum_mem
      intro m _
      have hB := homogeneousComponent_isHomogeneous m B
      rw [readCoeff_smul X n hA hB]
      split
      · subst n
        exact hf m (by omega) _ ⟨_, hB, rfl⟩
      · exact Submodule.zero_mem _

private theorem eventually_candidate :
    ∀ᶠ n in atTop, ∀ f, Candidate X n f → f ∈ X.forms n := by
  have hm : Monotone (candidateSpan X) := by
    intro d e h
    apply Submodule.span_mono
    rintro A ⟨n, hn, hA⟩
    exact ⟨n, hn.trans h, hA⟩
  obtain ⟨D, hD⟩ : ∃ D, ∀ n, D ≤ n → candidateSpan X D = candidateSpan X n :=
    monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨_, hm⟩
  refine (eventually_gt_atTop D).mono fun n hn f hf ↦ ?_
  have hmultiples (i : X.ι) : ∃ P, IsHomogeneous P (n + 1) ∧ X.ev P = f * X.var i :=
    hf 1 Nat.one_pos _ ((PV.var_mem X) i)
  choose A hA using hmultiples
  have hr : readCoeff X n A = f := by
    simpa using readCoeff_smul X n hA (isHomogeneous_one _ _)
  rw [← hr]
  apply readCoeff_mem X hn
  rw [hD n hn.le]
  exact Submodule.subset_span ⟨n, le_rfl, f, hf, hA⟩

private theorem downward {p : ℕ → Prop}
    (he : ∀ᶠ k in atTop, p k)
    (step : ∀ k, (∀ l > k, p l) → p k) : p 0 := by
  obtain ⟨K, h⟩ := eventually_atTop.mp he
  induction K with
  | zero => exact h 0 le_rfl
  | succ K ih => exact ih fun k hk ↦ step k fun l hl ↦ h l (by omega)

/-- A scalar function that locally looks like a form of degree `d`
(with denominators cleared) is indeed a form. -/
def Saturated (d : ℕ) : Prop :=
  ∀ f : X → ℂ,
    (∀ x, ∃ n, ∃ g ∈ X.forms n, g x ≠ 0 ∧ f * g ∈ X.forms (d + n)) →
    f ∈ X.forms d

/-- Sections of sufficiently high degree are forms. Only the local
representation as a ratio of forms is needed. -/
theorem eventually_saturated : ∀ᶠ d in atTop, (PV.Saturated X) d := by
  obtain ⟨D, hD⟩ := eventually_atTop.mp (eventually_candidate X)
  refine (eventually_ge_atTop D).mono fun d hd f hf ↦ ?_
  let R (n) := (X.forms (d + n)).comap (LinearMap.mulLeft ℂ f)
  have he : ∀ᶠ n in atTop, X.forms n ≤ R n := by
    apply (PV.eventually_forms_le X) R
    · intro m n
      apply Submodule.mul_le.mpr
      intro g hg h hh
      change f * g ∈ X.forms (d + m) at hg
      change f * (g * h) ∈ X.forms (d + (m + n))
      rw [← mul_assoc, ← add_assoc, ← forms_mul]
      exact Submodule.mul_mem_mul hg hh
    · intro x
      obtain ⟨n, g, hg, hx, hfg⟩ := hf x
      exact ⟨n, g, hfg, hg, hx⟩
  have h0 : X.forms 0 ≤ R 0 := by
    apply downward he
    intro n ih g hg
    change f * g ∈ X.forms (d + n)
    apply hD _ (by omega)
    intro m hm h hh
    rw [mul_assoc, add_assoc]
    apply ih (n + m) (by omega)
    rw [← forms_mul]
    exact Submodule.mul_mem_mul hg hh
  simpa using (show f * 1 ∈ X.forms (d + 0) from h0 (PV.one_mem X))

end PV
end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/PV/Proper -/
/-!
# Closed projection

For a fiber missing a closed set `s`, specialize its vanishing forms; these specialization
spaces are full in high degree by projective Nullstellensatz. Fullness in a fixed degree
persists on an open set by rank minors.
-/

section
noncomputable section

namespace PV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

open Filter

variable (X Y : PV) (s : Set (X × Y))

/-- Restrict to a fiber the degree-d forms vanishing on s. -/
private def spec (y : Y) (d : ℕ) : Submodule ℂ (X → ℂ) :=
  ((SAV.PV.prod X Y).forms d ⊓
    LinearMap.ker (precomp (Subtype.val : s → X × Y)).toLinearMap).map
    (precomp (fun x => (x, y))).toLinearMap

private theorem mem_spec {y : Y} {d : ℕ} {f : X → ℂ} :
    f ∈ spec X Y s y d ↔ ∃ p ∈ (SAV.PV.prod X Y).forms d,
      (∀ z ∈ s, p z = 0) ∧ (fun x => p (x, y)) = f := by
  constructor
  · rintro ⟨p, ⟨hp, h⟩, rfl⟩
    exact ⟨p, hp, fun z hz => congrFun (LinearMap.mem_ker.mp h) ⟨z, hz⟩, rfl⟩
  · rintro ⟨p, hp, h, rfl⟩
    exact ⟨p, ⟨hp, LinearMap.mem_ker.mpr (funext fun z => h z z.property)⟩, rfl⟩

private theorem spec_le (y : Y) (d : ℕ) : spec X Y s y d ≤ X.forms d := by
  intro f hf
  obtain ⟨p, hp, -, rfl⟩ := (mem_spec X Y s).mp hf
  exact (PV.restrict_left_mem X) Y hp y

private theorem form_one_at (x : X) (d : ℕ) :
    ∃ f ∈ X.forms d, f x = 1 :=
  ⟨X.var (X.lead x) ^ d,
    by simpa using (PV.pow_mem X) ((PV.var_mem X) (X.lead x)) d,
    by simp [var]⟩

private theorem full_iff (hs : (SAV.PV.prod X Y).IsClosed s) (y : Y) :
    (∃ d, X.forms d ≤ spec X Y s y d) ↔ y ∉ Prod.snd '' s := by
  constructor
  · rintro ⟨d, le⟩ ⟨⟨x, y⟩, hz, rfl⟩
    obtain ⟨f, hf, hx⟩ := form_one_at X x d
    obtain ⟨p, -, van, rfl⟩ := (mem_spec X Y s).mp (le hf)
    exact one_ne_zero (hx.symm.trans (van _ hz))
  · intro hy
    apply ((PV.eventually_forms_le X) (spec X Y s y) _ _).exists
    · intro m n
      refine Submodule.mul_le.mpr fun f hf g hg => (mem_spec X Y s).mpr ?_
      obtain ⟨p, hp, van, rfl⟩ := (mem_spec X Y s).mp hf
      obtain ⟨q, hq, e⟩ := form_one_at Y y n
      exact ⟨_, PV.mul_mem (SAV.PV.prod X Y) hp ((PV.prod_mem X Y) hg hq),
        fun z hz => mul_eq_zero_of_left (van z hz) _,
        funext fun x => by change p (x, y) * (g x * q y) = p (x, y) * g x; rw [e, mul_one]⟩
    · intro x
      have hx : (x, y) ∈ sᶜ := fun h => hy ⟨_, h, rfl⟩
      have hopen : @IsOpen (X.pts × Y.pts) (SAV.PV.prod X Y).top sᶜ :=
        @IsClosed.isOpen_compl _ (SAV.PV.prod X Y).top _ hs
      obtain ⟨d, p, hp, hxy, hsub⟩ := (PV.mem_nhds (SAV.PV.prod X Y)).mp (@IsOpen.mem_nhds (X.pts × Y.pts) (SAV.PV.prod X Y).top (x, y) sᶜ hopen hx)
      refine ⟨d, _, (mem_spec X Y s).mpr ⟨p, hp, ?_, rfl⟩, (PV.restrict_left_mem X) Y hp y, hxy⟩
      exact fun z hz => not_not.mp fun h => hsub h hz

/-- Projection to the second factor is closed. -/
theorem isClosedMap_snd :
    @IsClosedMap (X × Y) Y (SAV.PV.prod X Y).top Y.top Prod.snd := by
  letI := Y.top
  intro s hs
  refine ⟨isOpen_iff_mem_nhds.mpr fun y hy => ?_⟩
  obtain ⟨d, le⟩ := (full_iff X Y s hs y).mpr hy
  have near : ∀ᶠ t in PVX.pnhds Y y, spec X Y s t d = X.forms d := by
    refine @PV.eventually_submodule_eq Y X.pts d y (X.forms d) _ (fun t => spec X Y s t d) (fun t => spec_le X Y s t d) ?_
    intro f hf
    obtain ⟨p, hp, van, rfl⟩ := (mem_spec X Y s).mp (le hf)
    exact ⟨fun t x => p (x, t), fun _ => (mem_spec X Y s).mpr ⟨p, hp, van, rfl⟩,
      (PV.restrict_right_mem X) Y hp, rfl⟩
  exact mem_of_superset near fun t ht => (full_iff X Y s hs t).mp ⟨d, ge_of_eq ht⟩

variable {X Y} {φ : X → Y}

/-- Regular maps of classical projective algebraic sets are closed. -/
theorem Reg.isClosed_image (r : X.Reg Y φ) {u : Set X} (h : X.IsClosed u) :
    Y.IsClosed (φ '' u) := by
  letI := X.top
  letI : TopologicalSpace (X × Y) := (SAV.PV.prod X Y).top
  have e : φ '' u = Prod.snd '' (Prod.fst ⁻¹' u ∩ {z | φ z.1 = z.2}) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x, φ x), ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨hz, e⟩, rfl⟩
      exact ⟨z.1, hz, e⟩
  rw [e]
  have hpre : @IsClosed (X.pts × Y.pts) (SAV.PV.prod X Y).top (Prod.fst ⁻¹' u) :=
    @IsClosed.preimage (X.pts × Y.pts) X.pts (SAV.PV.prod X Y).top X.top Prod.fst
      (PV.Reg.continuous (PV.reg_fst X Y)) u h
  have hgr : @IsClosed (X.pts × Y.pts) (SAV.PV.prod X Y).top {z | φ z.1 = z.2} :=
    PV.Reg.isClosed_graph r
  exact (PV.isClosedMap_snd X Y) _
    (@IsClosed.inter (X.pts × Y.pts) (Prod.fst ⁻¹' u) {z | φ z.1 = z.2} (SAV.PV.prod X Y).top hpre hgr)

theorem Reg.isClosedMap (r : X.Reg Y φ) :
    @IsClosedMap X Y X.top Y.top φ :=
  fun _ => Reg.isClosed_image r

theorem Reg.isClosed_range (r : X.Reg Y φ) : Y.IsClosed (Set.range φ) := by
  letI := X.top
  rw [← Set.image_univ]
  exact Reg.isClosed_image r isClosed_univ

end PV
end
end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Smooth/ParamsLinear -/
/-!
# Parameter linear algebra
-/

section
noncomputable section

namespace AV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.AV

theorem params_nonempty (X : AV) : Nonempty (AV.Params X) := by
  let e : (SAV.AV.tangent X 0 X.den) ≃ₗ[ℂ] (Fin X.g → ℂ) := (Module.finBasis ℂ _).equivFun
  obtain ⟨g, hg⟩ := e.toLinearMap.exists_extend
  let f := g - (LinearMap.proj X.den).smulRight (g (X.coord 0))
  have hf (v : X.ι → ℂ) : f v = g v - v X.den • g (X.coord 0) := rfl
  refine ⟨⟨LinearMap.toMatrix' f, ?_, ?_⟩⟩
  · intro a
    change (LinearMap.toMatrix' f).mulVec (X.coord 0) a = 0
    rw [LinearMap.toMatrix'_mulVec, hf, (AV.coord_zero_den X), one_smul, sub_self]
    rfl
  · intro v hv h
    have h' : (LinearMap.toMatrix' f).mulVec v = 0 := funext h
    rw [LinearMap.toMatrix'_mulVec, hf, (mem_tangent X |>.mp hv).1, zero_smul, sub_zero] at h'
    have he : (⟨v, hv⟩ : SAV.AV.tangent X 0 X.den) = 0 := by
      apply e.injective
      rw [map_zero]
      change e.toLinearMap _ = 0
      rw [← hg]
      exact h'
    exact congrArg Subtype.val he

namespace Params

variable {X : AV} (p : (AV.Params X))

/-- The linear map defined by the parameter matrix. -/
def lin : (X.ι → ℂ) →ₗ[ℂ] (Fin X.g → ℂ) :=
  Matrix.toLin' p.mat

lemma lin_apply (v : X.ι → ℂ) (a : Fin X.g) :
    p.lin v a = ∑ j, p.mat a j * v j := rfl

lemma reg_iff_injective {x : X} (hx : X.coord x X.den ≠ 0) :
    p.Reg x ↔ Function.Injective (p.lin.comp (SAV.AV.tangent X x X.den).subtype) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h v hv
    exact Subtype.ext (h.2 _ v.property (congrFun hv))
  · intro h
    exact ⟨hx, fun v hv he => congrArg Subtype.val (h ⟨v,hv⟩ (funext he))⟩

lemma reg_iff_surjective {x : X} (hx : X.coord x X.den ≠ 0)
    (hdim : Module.finrank ℂ (SAV.AV.tangent X x X.den) = X.g) :
    p.Reg x ↔ Function.Surjective (p.lin.comp (SAV.AV.tangent X x X.den).subtype) := by
  rw [p.reg_iff_injective hx,
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdim])]

lemma reg_iff_exists {x : X} (hx : X.coord x X.den ≠ 0)
    (hdim : Module.finrank ℂ (SAV.AV.tangent X x X.den) = X.g) :
    p.Reg x ↔ ∀ z, ∃ v ∈ SAV.AV.tangent X x X.den, p.lin v = z := by
  rw [p.reg_iff_surjective hx hdim]
  simp only [Function.Surjective, Subtype.exists, LinearMap.comp_apply, Submodule.coe_subtype, exists_prop]

end Params
end AV
end
end

end Conjectures.Bsd.ShaAvTorusV1
