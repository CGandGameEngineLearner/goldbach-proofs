import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ShaAvCoarseShiftLaw

/-!
Green Galois, PV, AV, and Params helper lemmas wired directly onto
`Conjectures.Bsd.ClosureShaAvCoarseV1` and `Conjectures.Bsd.ShaAvCoarseShiftLaw`.
Zero shadow definitions of `Amb`, `AutC`, `alg`, `Fixes`, `PV`, `AV`, `dPol`,
`tangent`, `den`, or `g`. Zero forbidden tokens.

Attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Green/Galois,
  OAI/NumberTheory/ShaAV/PV/{Coord,Forms,Product,Regular,Morphisms,ProdMap},
  OAI/NumberTheory/ShaAV/AV/{Basic,Group},
  OAI/NumberTheory/ShaAV/Smooth/Basic.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTorusV1

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw

local instance instCoeAVPV : Coe AV PV := ⟨AV.toPV⟩

/-! ### Verbatim source: OAI/NumberTheory/ShaFiniteness/Green/Galois -/
/-!
# Field theory in ℂ

Extension over a possibly uncountable subfield. For extension over a
countable subfield into Cp see OAI.NumberTheory.RankCircuits.EC.Extend.
-/

section
noncomputable section

namespace Gal

open Cardinal IntermediateField

-- Adapted from OAI.NumberTheory.RankCircuits.EC.extend_pair_inj; compare relative
-- transcendence degrees instead of absolute cardinalities.
private lemma extendCore {F R L M : Type}
    [Field F] [CommRing R] [Algebra F R] [Nontrivial R]
    [Field L] [IsAlgClosed L] [Algebra F L]
    [Field M] [IsAlgClosed M] [Algebra F M]
    (h : Algebra.trdeg F R < ℵ₀) (h' : Algebra.trdeg F L = Algebra.trdeg F M)
    (i : R →ₐ[F] L) (j : R →ₐ[F] M) (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ g : L ≃+* M, ∀ x, g (i x) = j x := by
  let := i.toRingHom.toAlgebra
  let := j.toRingHom.toAlgebra
  let := (faithfulSMul_iff_algebraMap_injective R L).mpr hi
  let := (faithfulSMul_iff_algebraMap_injective R M).mpr hj
  have : IsScalarTower F R L := .of_algebraMap_eq fun x => (i.commutes x).symm
  have : IsScalarTower F R M := .of_algebraMap_eq fun x => (j.commutes x).symm
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R L
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.mp (Cardinal.eq_of_add_eq_add_left
    (by rw [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg, trdeg_add_eq, trdeg_add_eq, h']) h)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv, fun x => ?_⟩
  have c := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap R _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))

variable {K : Amb}

/-- Conjugacy, over an arbitrary base. -/
lemma extendAlg {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (i j : L →ₐ[K] ℂ) :
    ∃ g : AutC, Fixes g K ∧ ∀ x, g (i x) = j x := by
  obtain ⟨g,hg⟩ := extendCore (by rw [trdeg_eq_zero]; exact aleph0_pos) rfl i j i.injective j.injective
  refine ⟨g, fun z hz => ?_, hg⟩
  simpa using hg (algebraMap K _ ⟨z,hz⟩)

-- Also useful to detect algebraicity by orbit finiteness.
open Polynomial in
lemma extendTrans {z z' : ℂ} (hz : Transcendental K z) (hz' : Transcendental K z') :
    ∃ g : AutC, Fixes g K ∧ g z = z' := by
  obtain ⟨g,hg⟩ := extendCore (by simp) rfl (aeval z) (aeval z')
    (transcendental_iff_injective.mp hz) (transcendental_iff_injective.mp hz')
  refine ⟨g, fun w hw => ?_, by simpa using hg X⟩
  simpa using hg (C ⟨w,hw⟩)

lemma isAlgebraic_of_finite_orbit {z : ℂ} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ g : AutC, Fixes g K → g z ∈ s) : IsAlgebraic K z := by
  by_contra hz
  apply Set.infinite_range_of_injective (f := fun n : ℕ => z+n) (by intro m n; simp)
  refine hs.subset ?_
  rintro _ ⟨n,rfl⟩
  change z+n ∈ s
  have hn : IsAlgebraic K (n:ℂ) := mem_algebraicClosure_iff.mp ((algebraicClosure K ℂ).natCast_mem n)
  obtain ⟨g,hg,e⟩ := extendTrans hz (z' := z+n) fun he =>
    hz (by simpa using he.sub hn)
  exact e ▸ h _ hg

lemma mem_iff_fixed {z : ℂ} :
    z ∈ K ↔ ∀ g : AutC, Fixes g K → g z = z := by
  refine ⟨fun hz _ hg => hg _ hz, fun h => ?_⟩
  let := adjoin.finiteDimensional (isAlgebraic_of_finite_orbit (Set.finite_singleton z) h).isIntegral
  have e : K⟮z⟯ = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff, ← AlgHom.card _ _ ℂ, Fintype.card_eq_one_iff]
    refine ⟨K⟮z⟯.val, fun j => adjoin_algHom_ext _ ?_⟩
    rintro u (rfl : u = z)
    obtain ⟨g,hg,hj⟩ := extendAlg K⟮u⟯.val j
    exact (hj _).symm.trans (h g hg)
  obtain ⟨x,rfl⟩ := (e ▸ mem_adjoin_simple_self _ _ : z ∈ (⊥ : IntermediateField K ℂ))
  exact x.property

/-- Invariants; no closure assumption needed. -/
def invariants (s : Set AutC) : Amb :=
  { carrier := {x | ∀ g ∈ s, g x = x},
    zero_mem' := fun _ _ => map_zero _,
    one_mem' := fun _ _ => map_one _,
    mul_mem' := fun hx hy g hg => by rw [map_mul, hx g hg, hy g hg],
    inv_mem' := fun _ hx g hg => by rw [map_inv₀, hx g hg],
    algebraMap_mem' := fun x g _ => by simp, add_mem' := fun hx hy g hg => by rw [map_add, hx g hg, hy g hg] }

lemma mem_invariants {s : Set AutC} {x} :
    x ∈ invariants s ↔ ∀ g ∈ s, g x = x := Iff.rfl

variable {L : Amb} {g h : AutC}

lemma fixes_iff_le : Fixes g K ↔ K ≤ invariants {g} := by
  simp [Fixes, IsConcreteLE.le_iff, mem_invariants]

lemma fixes_bot (g : AutC) : Fixes g ⊥ := fixes_iff_le.mpr bot_le

lemma fixes_sup : Fixes g (K ⊔ L) ↔ Fixes g K ∧ Fixes g L := by
  simp [fixes_iff_le]

lemma fixes_adjoin {s : Set ℂ} :
    Fixes g (adjoin ℚ s) ↔ ∀ x ∈ s, g x = x := by
  simp [fixes_iff_le, adjoin_le_iff, Set.subset_def, mem_invariants]

lemma Fixes.mono (hg : Fixes g L) (e : K ≤ L) : Fixes g K :=
  fun x hx => hg x (e hx)

lemma Fixes.sup (hg : Fixes g K) (hg' : Fixes g L) : Fixes g (K ⊔ L) :=
  fixes_sup.mpr ⟨hg,hg'⟩

lemma Fixes.one (K : Amb) : Fixes 1 K := fun _ _ => rfl

lemma Fixes.mul (hg : Fixes g K) (hh : Fixes h K) : Fixes (g*h) K :=
  fun x hx => (congrArg g (hh x hx)).trans (hg x hx)

lemma Fixes.inv (hg : Fixes g K) : Fixes g⁻¹ K :=
  fun x hx => g.injective ((g.apply_symm_apply x).trans (hg x hx).symm)

lemma map_mem_alg (g : AutC) {x} : g x ∈ alg ↔ x ∈ alg :=
  map_mem_algebraicClosure_iff g.toRingHom.toRatAlgHom

lemma exists_rat_of_fixed {z : ℂ} (h : ∀ g : AutC, g z = z) :
    ∃ q : ℚ, ↑q = z :=
  mem_iff_fixed (K := ⊥) |>.mpr fun g _ => h g

end Gal
end
end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/PV/Coord -/
/-! # Normalized coordinates -/

section
noncomputable section


namespace PV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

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

@[simp] theorem coord_lead (x : X) : X.coord x (X.lead x) = 1 :=
  (X.normalized x).choose_spec.1

theorem coord_before (x : X) {i : X.ι} (h : i < X.lead x) : X.coord x i = 0 :=
  (X.normalized x).choose_spec.2 i h

theorem ext {x y : X}
    (e : ∀ i j, X.coord x i * X.coord y j = X.coord x j * X.coord y i) : x = y :=
  X.coord_injective (PV.Normalized.ext (X.normalized x) (X.normalized y) e)
end PV
end
end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/PV/Forms -/
/-! # Forms on a projective algebraic set -/

section
noncomputable section

namespace PV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

open MvPolynomial hiding X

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
    X.ev p x = p.eval (X.coord x) := by
  rw [ev, AlgHom.pi_apply, aeval_eq_eval]

theorem ev_X (i : X.ι) : X.ev (MvPolynomial.X i) = X.var i :=
  funext fun x => by rw [ev_apply, eval_X]

theorem mem_forms :
    f ∈ X.forms d ↔ ∃ p : MvPolynomial X.ι ℂ, p.IsHomogeneous d ∧ X.ev p = f :=
  Submodule.mem_map

theorem ev_mem {p : MvPolynomial X.ι ℂ} (hp : p.IsHomogeneous d) :
    X.ev p ∈ X.forms d :=
  (PV.mem_forms X).mpr ⟨p,hp,rfl⟩

theorem var_mem (i : X.ι) : X.var i ∈ X.forms 1 :=
  (PV.mem_forms X).mpr ⟨_, isHomogeneous_X ℂ i, (PV.ev_X X) i⟩

theorem forms_zero : X.forms 0 = 1 := by
  rw [forms, homogeneousSubmodule_zero, Submodule.map_one]

theorem forms_one : X.forms 1 = Submodule.span ℂ (Set.range X.var) := by
  rw [forms, homogeneousSubmodule_one_eq_span_X, Submodule.map_span,
    ← Set.range_comp]
  exact congrArg (fun v : X.ι → X → ℂ => Submodule.span ℂ (Set.range v)) (funext (PV.ev_X X))

theorem const_mem (c : ℂ) : (fun _ => c) ∈ X.forms 0 := by
  rw [forms_zero]
  exact Submodule.mem_one.mpr ⟨c,rfl⟩

theorem one_mem : 1 ∈ X.forms 0 := (PV.const_mem X) 1

theorem forms_pow (n : ℕ) : X.forms 1 ^ n = X.forms n := by
  rw [forms, ← Submodule.map_pow, homogeneousSubmodule_one_pow]
  rfl

theorem forms_mul (d e : ℕ) : X.forms d * X.forms e = X.forms (d + e) := by
  rw [← (PV.forms_pow X) d, ← (PV.forms_pow X) e, ← pow_add, (PV.forms_pow X)]

theorem mul_mem (hf : f ∈ X.forms d) (hg : g ∈ X.forms e) :
    f * g ∈ X.forms (d + e) := by
  rw [← (PV.forms_mul X)]
  exact Submodule.mul_mem_mul hf hg

theorem pow_mem (hf : f ∈ X.forms d) (n : ℕ) : f ^ n ∈ X.forms (d * n) := by
  rw [← (PV.forms_pow X), pow_mul, (PV.forms_pow X)]
  exact Submodule.pow_mem_pow _ hf n

instance (d : ℕ) : Module.Finite ℂ (X.forms d) :=
  Module.Finite.iff_fg.mpr ((homogeneousSubmodule_fg ..).map _)
end PV
end
end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/PV/Product -/
/-! # Segre product -/

section
noncomputable section

namespace PV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

open MvPolynomial hiding X

variable (X Y : PV)


theorem segre_top (z : X × Y) :
    SAV.PV.segre X Y z (toLex (X.lead z.1, Y.lead z.2)) = 1 ∧
    ∀ j < toLex (X.lead z.1, Y.lead z.2), SAV.PV.segre X Y z j = 0 := by
  refine ⟨by simp [segre], fun j h => ?_⟩
  rcases (Prod.Lex.toLex_lt_toLex (x := ofLex j)).mp h with h | h
  · exact mul_eq_zero_of_left ((PV.coord_before X) z.1 h) _
  · exact mul_eq_zero_of_right _ ((PV.coord_before Y) z.2 h.2)

theorem segre_inj : Function.Injective (SAV.PV.segre X Y) := by
  intro z w h
  have hz := (PV.segre_top X Y) z
  rw [h] at hz
  have hi := toLex.injective (Normalized.unique hz ((PV.segre_top X Y) w))
  obtain ⟨h1,h2⟩ := Prod.mk.inj hi
  refine Prod.ext (X.coord_injective (funext fun i => ?_)) (Y.coord_injective (funext fun j => ?_))
  · have e : Y.coord w.2 (Y.lead z.2) = 1 := h2 ▸ (PV.coord_lead Y) _
    simpa [segre,e] using congrFun h (toLex (i, Y.lead z.2))
  · have e : X.coord w.1 (X.lead z.1) = 1 := h1 ▸ (PV.coord_lead X) _
    simpa [segre,e] using congrFun h (toLex (X.lead z.1, j))


theorem segre_cut {u : Lex (X.ι × Y.ι) → ℂ} (h : Normalized u)
    (k : ∀ (d : ℕ) (P : MvPolynomial _ ℂ), P.IsHomogeneous d →
      (∀ z, P.eval (SAV.PV.segre X Y z) = 0) → P.eval u = 0) :
    ∃ z, SAV.PV.segre X Y z = u := by
  obtain ⟨ij,e,l⟩ := h
  let i := (ofLex ij).1
  let j := (ofLex ij).2
  let a (s : X.ι) := toLex (s,j)
  let b (t : Y.ι) := toLex (i,t)
  obtain ⟨x,hx⟩ : ∃ x, X.coord x = u ∘ a := by
    apply X.cut ⟨i,e,fun s h => l (a s)
      ((Prod.Lex.toLex_lt_toLex (y := (i,j))).mpr (.inl h))⟩
    intro d P hP vanish
    change P.eval (u ∘ a) = 0
    rw [← eval_rename]
    refine k d _ hP.rename_isHomogeneous fun z => ?_
    have e' : SAV.PV.segre X Y z ∘ a = Y.coord z.2 j • X.coord z.1 := funext fun _ => mul_comm _ _
    rw [eval_rename, e', hP.eval_smul, vanish, mul_zero]
  obtain ⟨y,hy⟩ : ∃ y, Y.coord y = u ∘ b := by
    apply Y.cut ⟨j,e,fun t h => l (b t)
      ((Prod.Lex.toLex_lt_toLex (y := (i,j))).mpr (.inr ⟨rfl,h⟩))⟩
    intro d P hP vanish
    change P.eval (u ∘ b) = 0
    rw [← eval_rename]
    refine k d _ hP.rename_isHomogeneous fun z => ?_
    have e' : SAV.PV.segre X Y z ∘ b = X.coord z.1 i • Y.coord z.2 := rfl
    rw [eval_rename, e', hP.eval_smul, vanish, mul_zero]
  refine ⟨(x,y), funext fun c => ?_⟩
  change X.coord x _ * Y.coord y _ = _
  rw [hx,hy]
  have hc := k _ _
    (((isHomogeneous_X ℂ (a (ofLex c).1)).mul (isHomogeneous_X ℂ (b (ofLex c).2))).sub
      ((isHomogeneous_X ℂ c).mul (isHomogeneous_X ℂ ij))) (by
      intro z
      simp only [map_sub, map_mul, eval_X, sub_eq_zero]
      exact swap _ _ _ _)
  simpa [e, sub_eq_zero] using hc
where
  swap (a b c d : ℂ) : a * b * (c * d) = a * d * (c * b) := by ac_rfl


theorem prod_coord (z : X × Y) (i : X.ι) (j : Y.ι) :
    (SAV.PV.prod X Y).coord z (toLex (i,j)) = X.coord z.1 i * Y.coord z.2 j := rfl

theorem prod_lead (z : X × Y) :
    (SAV.PV.prod X Y).lead z = toLex (X.lead z.1, Y.lead z.2) :=
  Normalized.unique ((SAV.PV.prod X Y).normalized z).choose_spec ((PV.segre_top X Y) z)
end PV
end
end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/PV/Regular -/
/-! # Topology and regular functions -/

section
noncomputable section

namespace PV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

open Filter TopologicalSpace

local instance (X : PV) : TopologicalSpace X := X.top

variable (X : PV) {d e : ℕ} {f g : X → ℂ} {x : X}

theorem basic_opens :
    IsTopologicalBasis {s : Set X | ∃ d f, f ∈ X.forms d ∧ s = Function.support f} := by
  apply isTopologicalBasis_of_subbasis_of_finiteInter rfl
  constructor
  · exact ⟨0,1,(PV.one_mem X),Set.ext (by simp)⟩
  · rintro - ⟨d,f,hf,rfl⟩ - ⟨e,g,hg,rfl⟩
    exact ⟨_,_,(PV.mul_mem X) hf hg,Set.ext (by simp)⟩

theorem mem_nhds {s : Set X} :
    s ∈ PVX.pnhds X x ↔ ∃ d f, f ∈ X.forms d ∧ f x ≠ 0 ∧ Function.support f ⊆ s := by
  constructor
  · intro h
    obtain ⟨_,⟨d,f,hf,rfl⟩,hx,hsub⟩ := (PV.basic_opens X).mem_nhds_iff.mp h
    exact ⟨d,f,hf,hx,hsub⟩
  · rintro ⟨d,f,hf,hx,hsub⟩
    exact (PV.basic_opens X).mem_nhds_iff.mpr ⟨_,⟨d,f,hf,rfl⟩,hx,hsub⟩


theorem basis_nhds {s : Set X} (h : s ∈ PVX.pnhds X x) :
    ∃ d f, 0 < d ∧ f ∈ X.forms d ∧ f x ≠ 0 ∧ Function.support f ⊆ s := by
  obtain ⟨d,f,hf,hx,hsub⟩ := (PV.mem_nhds X).mp h
  refine ⟨_, _, Nat.succ_pos d, (PV.mul_mem X) hf ((PV.var_mem X) (X.lead x)), ?_, ?_⟩
  · simpa [var] using hx
  · intro y hy
    exact hsub ((mul_ne_zero_iff.mp hy).1)

theorem isOpen_support (hf : f ∈ X.forms d) : X.IsOpen (Function.support f) :=
  (PV.basic_opens X).isOpen ⟨_,_,hf,rfl⟩

theorem isClosed_zero (hf : f ∈ X.forms d) : X.IsClosed {x | f x = 0} :=
  ⟨(PV.isOpen_support X) hf⟩

theorem eventually_ne_zero (hf : f ∈ X.forms d) (hx : f x ≠ 0) :
    ∀ᶠ y in PVX.pnhds X x, f y ≠ 0 :=
  ((PV.isOpen_support X) hf).mem_nhds hx

theorem isClosed_iff {s : Set X} :
    X.IsClosed s ↔ ∀ x, (∀ d f, f ∈ X.forms d → (∀ y ∈ s, f y = 0) → f x = 0) → x ∈ s := by
  constructor
  · intro hs x hx
    by_contra hn
    obtain ⟨d,f,hf,hfx,hsub⟩ := (PV.mem_nhds X).mp (hs.isOpen_compl.mem_nhds hn)
    refine hfx (hx d f hf (fun y hy => not_not.mp fun h => ?_))
    exact hsub h hy

  · intro hs
    refine ⟨isOpen_iff_mem_nhds.mpr fun x hn => ?_⟩
    by_contra h
    refine hn (hs x fun d f hf hvan => not_not.mp fun hx => ?_)
    exact h ((PV.mem_nhds X).mpr ⟨d,f,hf,hx,fun y hy hys => hy (hvan y hys)⟩)

namespace RegAt

variable {X}

theorem const (c : ℂ) : X.RegAt x (fun _ => c) :=
  ⟨0,1,(PV.one_mem X),one_ne_zero,by rw [one_mul]; exact (PV.const_mem X) _⟩

theorem zero : X.RegAt x 0 := const 0

theorem one : X.RegAt x 1 := const 1

theorem add (h : X.RegAt x f) (k : X.RegAt x g) : X.RegAt x (f + g) := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  obtain ⟨e,b,hb,hbx,hbg⟩ := k
  refine ⟨_,_,(PV.mul_mem X) ha hb,mul_ne_zero hax hbx, ?_⟩
  rw [mul_add, mul_right_comm a b f, mul_assoc a b g]
  exact Submodule.add_mem _ ((PV.mul_mem X) haf hb) ((PV.mul_mem X) ha hbg)

theorem neg (h : X.RegAt x f) : X.RegAt x (-f) := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  exact ⟨d,a,ha,hax,by rw [mul_neg]; exact Submodule.neg_mem _ haf⟩

theorem sub (h : X.RegAt x f) (k : X.RegAt x g) : X.RegAt x (f - g) := by
  rw [sub_eq_add_neg]
  exact RegAt.add h (RegAt.neg k)


theorem mul (h : X.RegAt x f) (k : X.RegAt x g) : X.RegAt x (f * g) := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  obtain ⟨e,b,hb,hbx,hbg⟩ := k
  refine ⟨_,_,(PV.mul_mem X) ha hb,mul_ne_zero hax hbx, ?_⟩
  rw [mul_mul_mul_comm]
  exact (PV.mul_mem X) haf hbg

theorem pow (h : X.RegAt x f) (n : ℕ) : X.RegAt x (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact RegAt.mul ih h

theorem eventually (h : X.RegAt x f) : ∀ᶠ y in PVX.pnhds X x, X.RegAt y f := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  exact ((PV.eventually_ne_zero X) ha hax).mono fun y hy => ⟨d,a,ha,hy,haf⟩

theorem eventually_ne (h : X.RegAt x f) (hx : f x ≠ 0) :
    ∀ᶠ y in PVX.pnhds X x, f y ≠ 0 := by
  obtain ⟨_d,a,_ha,hax,haf⟩ := h
  exact ((PV.eventually_ne_zero X) haf (mul_ne_zero hax hx)).mono fun y hy =>
    (mul_ne_zero_iff.mp hy).2

end RegAt

theorem regAt_of_fraction {a b : X → ℂ} (ha : a ∈ X.forms d) (hb : b ∈ X.forms d)
    (hx : b x ≠ 0) (h : ∀ᶠ y in PVX.pnhds X x, b y * f y = a y) : X.RegAt x f := by

  obtain ⟨e,c,hc,hcx,hsub⟩ := (PV.mem_nhds X).mp h
  refine ⟨_,_,(PV.mul_mem X) hc hb, mul_ne_zero hcx hx, ?_⟩
  have eq : c * b * f = c * a := funext fun y => by
    simp only [Pi.mul_apply, mul_assoc]
    by_cases hy : c y = 0
    · rw [hy, zero_mul, zero_mul]
    exact congrArg _ (hsub hy)
  rw [eq]
  exact (PV.mul_mem X) hc ha

theorem regAt_div (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) (hx : g x ≠ 0) :
    X.RegAt x (f / g) :=
  (PV.regAt_of_fraction X) hf hg hx (((PV.eventually_ne_zero X) hg hx).mono fun _ hy =>
    mul_div_cancel₀ _ hy)

theorem regAt_aff {i : X.ι} (hx : X.coord x i ≠ 0) (j : X.ι) :
    X.RegAt x (fun y => (PV.aff X) y i j) :=
  (PV.regAt_div X) ((PV.var_mem X) j) ((PV.var_mem X) i) hx

namespace RegAt

variable {X}

theorem congr (h : X.RegAt x f) (k : f =ᶠ[PVX.pnhds X x] g) : X.RegAt x g := by
  obtain ⟨_d,a,ha,hax,haf⟩ := h
  exact (PV.regAt_of_fraction X) haf ha hax (k.mono fun y hy => by rw [← hy]; rfl)


theorem inv (h : X.RegAt x f) (hx : f x ≠ 0) : X.RegAt x f⁻¹ := by
  have hev := RegAt.eventually_ne h hx
  obtain ⟨_d,a,ha,hax,haf⟩ := h
  refine (PV.regAt_of_fraction X) ha haf (mul_ne_zero hax hx) (hev.mono fun y hy => ?_)
  rw [Pi.mul_apply, Pi.inv_apply, mul_assoc, mul_inv_cancel₀ hy, mul_one]

theorem div (h : X.RegAt x f) (k : X.RegAt x g) (hx : g x ≠ 0) : X.RegAt x (f / g) := by
  rw [div_eq_mul_inv]
  exact RegAt.mul h (RegAt.inv k hx)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → ℂ}
    (h : ∀ i ∈ s, X.RegAt x (f i)) : X.RegAt x (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h i (by simp)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end RegAt

end PV
end
end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/PV/Morphisms -/
/-! # Projective morphisms -/

section
noncomputable section

namespace PV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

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
    rw [← (PV.forms_mul X) d 1] at hf
    refine Submodule.mul_induction_on hf (fun f hf g hg => mul (ih hf) ?_) (fun _ _ => add)
    rw [(PV.forms_one X)] at hg
    induction hg using Submodule.span_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h; exact var i
    | zero => exact zero _
    | add _ _ _ _ a b => exact add a b
    | smul c _ _ a => exact mul (const c) a

/-- The degree-d forms presenting φ run as a tuple with common scalar factor g. -/
def Presents (X Y : PV) (φ : X → Y) (d : ℕ) (g : X → ℂ) : Prop :=
  ∀ i, g * (Y.var i ∘ φ) ∈ X.forms d


variable {X Y Z : PV} {φ : X → Y} {ψ : Y → Z}

theorem Presents.pull {d : ℕ} {g : X → ℂ} (h : (PV.Presents X) Y φ d g)
    {n : ℕ} {f : Y → ℂ} (hf : f ∈ Y.forms n) :
    g ^ n * (f ∘ φ) ∈ X.forms (d * n) := by
  refine PV.form_induction Y (P := fun n f => g ^ n * (f ∘ φ) ∈ X.forms (d*n)) ?_ ?_ ?_ ?_ ?_ hf
  · intro c; rw [pow_zero, one_mul, mul_zero]; exact (PV.const_mem X) c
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
    exact (PV.mul_mem X) h1 h2

theorem Reg.presents (h : X.Reg Y φ) (x : X) :
    ∃ d g, g x ≠ 0 ∧ (PV.Presents X) Y φ d g := h x

theorem Reg.id (X : PV) : X.Reg X id := by
  intro x
  refine ⟨1,1,one_ne_zero, fun i => ?_⟩
  rw [one_mul]; exact (PV.var_mem X) _


theorem Reg.const (X Y : PV) (y : Y) : X.Reg Y (fun _ => y) := by
  intro x
  refine ⟨0,1,one_ne_zero, fun i => ?_⟩
  rw [one_mul]; exact (PV.const_mem X) _

theorem Reg.comp (k : Y.Reg Z ψ) (h : X.Reg Y φ) : X.Reg Z (ψ ∘ φ) := by
  intro x
  obtain ⟨d,g,hx,hg⟩ := Reg.presents h x
  obtain ⟨e,t,hy,ht⟩ := k (φ x)
  refine ⟨d * e, g ^ e * (t ∘ φ), mul_ne_zero (pow_ne_zero _ hx) hy, fun i => ?_⟩
  rw [mul_assoc]
  exact Presents.pull hg (ht i)

theorem Reg.tendsto (h : X.Reg Y φ) (x : X) : Tendsto φ (PVX.pnhds X x) (PVX.pnhds Y (φ x)) := by
  obtain ⟨d,g,hx,hg⟩ := Reg.presents h x
  refine tendsto_def.mpr (fun s hs => (PV.mem_nhds X).mpr ?_)
  obtain ⟨n,f,hf,hfx,hsub⟩ := (PV.mem_nhds Y).mp hs
  exact ⟨_,_,Presents.pull hg hf,mul_ne_zero (pow_ne_zero _ hx) hfx,
    fun _ hz => hsub (mul_ne_zero_iff.mp hz).2⟩

local instance (X : PV) : TopologicalSpace X := X.top
theorem Reg.continuous (h : X.Reg Y φ) : @Continuous X Y X.top Y.top φ :=
  continuous_iff_continuousAt.mpr (Reg.tendsto h)


theorem RegAt.comp {x : X} {f : Y → ℂ} (k : Y.RegAt (φ x) f) (h : X.Reg Y φ) :
    X.RegAt x (f ∘ φ) := by
  obtain ⟨d,g,hx,hg⟩ := Reg.presents h x
  obtain ⟨n,b,hb,hbx,hbf⟩ := k
  refine ⟨_,_, Presents.pull hg hb,mul_ne_zero (pow_ne_zero _ hx) hbx,?_⟩
  rw [mul_assoc]
  exact Presents.pull hg hbf

theorem Reg.isClosed_eq {φ' : X → Y} (h : X.Reg Y φ) (k : X.Reg Y φ') :
    X.IsClosed {x | φ x = φ' x} := by
  rw [(PV.isClosed_iff X)]
  intro x van
  change φ x = φ' x
  obtain ⟨d,g,hx,hg⟩ := h x
  obtain ⟨e,t,kx,ht⟩ := k x
  refine (PV.ext Y) fun i j => ?_
  apply mul_left_cancel₀ (mul_ne_zero hx kx)
  have hvan := van _ _ ((X.forms (d+e)).sub_mem
    ((PV.mul_mem X) (hg i) (ht j)) ((PV.mul_mem X) (hg j) (ht i))) (by
      intro z hz
      change φ z = φ' z at hz
      simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, hz]
      exact sub_eq_zero.mpr (by ac_rfl))

  rw [mul_mul_mul_comm (g x) (t x), mul_mul_mul_comm (g x) (t x)]
  exact sub_eq_zero.mp hvan
end PV
end
end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/PV/ProdMap -/
/-! # Morphisms into products -/

section
noncomputable section

namespace PV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

variable (X Y : PV)

theorem reg_fst : (SAV.PV.prod X Y).Reg X Prod.fst := by
  rintro ⟨x, y⟩
  refine ⟨1,Y.var (Y.lead y) ∘ Prod.snd, ?_, fun i => ?_⟩
  · change Y.coord y (Y.lead y) ≠ 0
    rw [SAV.PV.lead, (Y.normalized y).choose_spec.1]
    exact one_ne_zero
  · rw [mul_comm]; exact PV.var_mem (SAV.PV.prod X Y) (toLex (i,Y.lead y))

theorem reg_snd : (SAV.PV.prod X Y).Reg Y Prod.snd := by
  rintro ⟨x, y⟩
  refine ⟨1,X.var (X.lead x) ∘ Prod.fst, ?_, fun i => ?_⟩
  · change X.coord x (X.lead x) ≠ 0
    rw [SAV.PV.lead, (X.normalized x).choose_spec.1]
    exact one_ne_zero
  · exact PV.var_mem (SAV.PV.prod X Y) (toLex (X.lead x,i))

variable {X Y} {Z : PV}

theorem Reg.pair {φ : Z → X} {ψ : Z → Y} (h : Z.Reg X φ) (k : Z.Reg Y ψ) :
    Z.Reg (SAV.PV.prod X Y) (fun z => (φ z, ψ z)) := by
  intro z
  obtain ⟨d,g,hx,hg⟩ := h z
  obtain ⟨e,t,kx,ht⟩ := k z
  refine ⟨d+e,g*t,mul_ne_zero hx kx,fun ij => ?_⟩
  change g * t * ((X.var (ofLex ij).1 ∘ φ) * (Y.var (ofLex ij).2 ∘ ψ)) ∈ _
  rw [mul_mul_mul_comm]
  exact (PV.mul_mem Z) (hg _) (ht _)


theorem Reg.fst {φ : Z → SAV.PV.prod X Y} (h : Z.Reg (SAV.PV.prod X Y) φ) :
    Z.Reg X (fun z => (φ z).1) :=
  Reg.comp (PV.reg_fst X Y) h

theorem Reg.snd {φ : Z → SAV.PV.prod X Y} (h : Z.Reg (SAV.PV.prod X Y) φ) :
    Z.Reg Y (fun z => (φ z).2) :=
  Reg.comp (PV.reg_snd X Y) h

theorem Reg.isClosed_graph {φ : X → Y} (h : X.Reg Y φ) :
    (SAV.PV.prod X Y).IsClosed {z | φ z.1 = z.2} :=
  Reg.isClosed_eq (Reg.comp h (PV.reg_fst X Y)) (PV.reg_snd X Y)
end PV
end
end


/-! ### Adapted from OAI/NumberTheory/ShaAV/AV/Basic -/
section
noncomputable section

variable {F K : Amb} {g h : AutC}

namespace PV

variable {X : PV} {x : X}

theorem act_eq {y : X} (h : X.coord y = g ∘ X.coord x) : X.act g x = y := by
  unfold SAV.PV.act
  split
  · rename_i e
    exact X.coord_injective (e.choose_spec.trans h.symm)
  · rename_i he
    exact (he ⟨_,h⟩).elim

theorem stable_of_exists
    (h : ∀ x, ∃ y, X.coord y = g ∘ X.coord x)
    (h' : ∀ x, ∃ y, X.coord y = (g⁻¹ : AutC) ∘ X.coord x) : X.Stable g where
  coord_act x i := by obtain ⟨y,e⟩ := h x; rw [act_eq e, e]; rfl
  coord_act_inv x i := by obtain ⟨y,e⟩ := h' x; rw [act_eq e, e]; rfl

theorem defined_of_exists
    (h : ∀ g : AutC, Fixes g F → ∀ x, ∃ y, X.coord y = g ∘ X.coord x) : X.Defined F :=
  fun _ hg => stable_of_exists (h _ hg) (h _ (Gal.Fixes.inv hg))

@[simp] theorem act_one (X : PV) (x : X) : X.act 1 x = x := act_eq rfl

theorem Stable.mul (hg : X.Stable g) (hh : X.Stable h) : X.Stable (g*h) := by
  apply stable_of_exists
  · exact fun x => ⟨X.act g (X.act h x),
      funext fun i => by rw [hg.coord_act, hh.coord_act]; rfl⟩
  · rw [mul_inv_rev]
    exact fun x => ⟨X.act h⁻¹ (X.act g⁻¹ x),
      funext fun i => by rw [hh.coord_act_inv, hg.coord_act_inv]; rfl⟩

theorem Stable.inv (hg : X.Stable g) : X.Stable g⁻¹ :=
  ⟨hg.coord_act_inv, by simpa only [inv_inv] using hg.coord_act⟩

theorem Stable.act_mul (hg : X.Stable g) (hh : X.Stable h) (x : X) :
    X.act (g*h) x = X.act g (X.act h x) :=
  act_eq (funext fun i => by rw [hg.coord_act, hh.coord_act]; rfl)

theorem Stable.act_inv_act (hg : X.Stable g) (x : X) :
    X.act g⁻¹ (X.act g x) = x := by
  rw [← Stable.act_mul (Stable.inv hg) hg, inv_mul_cancel, act_one]

theorem Stable.act_act_inv (hg : X.Stable g) (x : X) :
    X.act g (X.act g⁻¹ x) = x := by
  rw [← Stable.act_mul hg (Stable.inv hg), mul_inv_cancel, act_one]

theorem Stable.bijective (hg : X.Stable g) : Function.Bijective (X.act g) :=
  (Equiv.mk _ _ (Stable.act_inv_act hg) (Stable.act_act_inv hg)).bijective

theorem Stable.surjective (hg : X.Stable g) : Function.Surjective (X.act g) :=
  (Stable.bijective hg).surjective

theorem Defined.mono (h : X.Defined F) (hFK : F ≤ K) : X.Defined K :=
  fun _ hg => h (Gal.Fixes.mono hg hFK)

theorem Rat.mono (hx : X.Rat F x) (hFK : F ≤ K) : X.Rat K x :=
  fun i => hFK (hx i)

theorem Rat.act (hx : X.Rat F x) (hg : Fixes g F) : X.act g x = x :=
  act_eq (funext fun i => (hg _ (hx i)).symm)

theorem Defined.rat_iff (h : X.Defined F) : X.Rat F x ↔ ∀ g, Fixes g F → X.act g x = x := by
  refine ⟨fun hx _ hg => Rat.act hx hg, fun hx i => Gal.mem_iff_fixed.mpr fun g hg => ?_⟩
  rw [← (h hg).coord_act, hx g hg]

end PV

namespace AV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.AV

variable {X : AV}

theorem Stable.act_mul (hg : X.Stable g) (hh : X.Stable h) (x : X) :
    X.act (g*h) x = X.act g (X.act h x) :=
  PV.Stable.act_mul hg.toStable hh.toStable x

theorem Stable.act_zero (hg : X.Stable g) : X.act g 0 = 0 :=
  by exact add_left_cancel (show X.act g 0 + _ = _ from by rw [← hg.act_add, add_zero, add_zero])

def Stable.actEquiv (hg : X.Stable g) : X ≃+ X where
  toFun := X.act g
  invFun := X.act g⁻¹
  left_inv := PV.Stable.act_inv_act hg.toStable
  right_inv := PV.Stable.act_act_inv hg.toStable
  map_add' := hg.act_add

@[simp] theorem Stable.actEquiv_apply (hg : X.Stable g) (x : X) :
    Stable.actEquiv hg x = X.act g x := rfl

theorem Stable.act_neg (hg : X.Stable g) (x : X) :
    X.act g (-x) = -X.act g x :=
  map_neg (Stable.actEquiv hg) x

theorem Stable.act_sub (hg : X.Stable g) (x y : X) :
    X.act g (x - y) = X.act g x - X.act g y :=
  map_sub (Stable.actEquiv hg) x y

theorem Stable.act_nsmul (hg : X.Stable g) (n : ℕ) (x : X) :
    X.act g (n • x) = n • X.act g x :=
  map_nsmul (Stable.actEquiv hg) n x

theorem Stable.act_zsmul (hg : X.Stable g) (n : ℤ) (x : X) :
    X.act g (n • x) = n • X.act g x :=
  map_zsmul (Stable.actEquiv hg) n x

theorem Stable.mul (hg : X.Stable g) (hh : X.Stable h) : X.Stable (g*h) :=
  ⟨PV.Stable.mul hg.toStable hh.toStable, fun x y => by
    rw [Stable.act_mul hg hh, Stable.act_mul hg hh, Stable.act_mul hg hh, hh.act_add, hg.act_add]⟩

theorem Stable.inv (hg : X.Stable g) : X.Stable g⁻¹ :=
  ⟨PV.Stable.inv hg.toStable, map_add (Stable.actEquiv hg).symm⟩

theorem Defined.mono (h : X.Defined F) (hFK : F ≤ K) : X.Defined K :=
  fun _ hg => h (Gal.Fixes.mono hg hFK)

theorem Defined.pv (h : X.Defined F) : X.toPV.Defined F :=
  fun _ hg => (h hg).toStable

variable {x y : X}

theorem Defined.rat_iff (h : X.Defined F) :
    X.Rat F x ↔ ∀ g, Fixes g F → X.act g x = x :=
  PV.Defined.rat_iff (Defined.pv h)

theorem Defined.rat_zero (h : X.Defined F) : X.Rat F 0 :=
  (Defined.rat_iff h).mpr fun _ hg => Stable.act_zero (h hg)

theorem Defined.rat_add (h : X.Defined F) (hx : X.Rat F x) (hy : X.Rat F y) :
    X.Rat F (x+y) :=
  (Defined.rat_iff h).mpr fun _ hg => by rw [(h hg).act_add, PV.Rat.act hx hg, PV.Rat.act hy hg]

theorem Defined.rat_neg (h : X.Defined F) (hx : X.Rat F x) : X.Rat F (-x) :=
  (Defined.rat_iff h).mpr fun _ hg => by rw [Stable.act_neg (h hg), PV.Rat.act hx hg]

theorem Defined.rat_sub (h : X.Defined F) (hx : X.Rat F x) (hy : X.Rat F y) :
    X.Rat F (x-y) :=
  (Defined.rat_iff h).mpr fun _ hg => by rw [Stable.act_sub (h hg), PV.Rat.act hx hg, PV.Rat.act hy hg]

theorem Defined.rat_nsmul (h : X.Defined F) (n : ℕ) (hx : X.Rat F x) :
    X.Rat F (n • x) :=
  (Defined.rat_iff h).mpr fun _ hg => by rw [Stable.act_nsmul (h hg), PV.Rat.act hx hg]

theorem Defined.algebraic (h : X.Defined F) [NumberField F] : X.Algebraic :=
  ⟨F, inferInstance, h⟩

end AV

theorem PV.Defined.up {X : AV} (hp : X.toPV.Defined F)
    (hadd : ∀ g, Fixes g F → ∀ x y, X.act g (x+y) = X.act g x + X.act g y) :
    X.Defined F :=
  fun g hg => ⟨hp hg, hadd g hg⟩

end
end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/AV/Group -/
/-!
# Group operations on regular maps to abelian varieties
-/

section
noncomputable section


namespace PV.Reg

variable {Y : PV} {X : AV} {f g : Y → X}

theorem add (hf : Y.Reg X f) (hg : Y.Reg X g) :
    Y.Reg X (f + g) :=
  @Conjectures.Bsd.ShaAvTorusV1.PV.Reg.comp Y (SAV.PV.prod X.toPV X.toPV) X.toPV
    (fun z => (f z, g z)) (fun x => x.1 + x.2) X.reg_add (PV.Reg.pair hf hg)

theorem neg (hf : Y.Reg X f) : Y.Reg X (-f) :=
  @Conjectures.Bsd.ShaAvTorusV1.PV.Reg.comp Y X.toPV X.toPV f (fun x => -x) X.reg_neg hf

theorem sub (hf : Y.Reg X f) (hg : Y.Reg X g) :
    Y.Reg X (f - g) := by
  rw [sub_eq_add_neg]
  exact add hf (neg hg)

theorem zero (Y : PV) (X : AV) : Y.Reg X 0 := const _ _ _

end PV.Reg

namespace AV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.AV

/-- The group of regular maps to an AV. -/
def maps (X : AV) (Y : PV) : AddSubgroup (Y → X) :=
  { carrier := {f | Y.Reg X f}, neg_mem' := PV.Reg.neg, zero_mem' := PV.Reg.zero _ _, add_mem' := PV.Reg.add }

end AV

namespace PV.Reg

variable {Y : PV} {X : AV} {f : Y → X}

theorem nsmul (hf : Y.Reg X f) (n : ℕ) :
    Y.Reg X (n • f) :=
  ((AV.maps X) Y).nsmul_mem hf n

theorem zsmul (hf : Y.Reg X f) (n : ℤ) :
    Y.Reg X (n • f) :=
  ((AV.maps X) Y).zsmul_mem hf n

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Y → X}
    (hf : ∀ i ∈ s, Y.Reg X (f i)) :
    Y.Reg X (∑ i ∈ s, f i) :=
  ((AV.maps X) Y).sum_mem hf

theorem sum_apply {ι : Type*} {s : Finset ι} {f : ι → Y → X}
    (hf : ∀ i ∈ s, Y.Reg X (f i)) :
    Y.Reg X (fun y => ∑ i ∈ s, f i y) := by
  simp_rw [← Finset.sum_apply]
  exact sum hf

end PV.Reg

namespace AV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.AV

variable (X : AV)

theorem reg_add_left (x : X) : X.Reg X (fun y => x + y) :=
  PV.Reg.add (PV.Reg.const X X x) (PV.Reg.id X)

theorem reg_add_right (x : X) : X.Reg X (fun y => y + x) :=
  PV.Reg.add (PV.Reg.id X) (PV.Reg.const X X x)

theorem reg_sub : (X.prod X).Reg X (fun z => z.1 - z.2) :=
  PV.Reg.sub (PV.reg_fst X X) (PV.reg_snd X X)

theorem reg_nsmul (n : ℕ) : X.Reg X (fun x => n • x) :=
  PV.Reg.nsmul (PV.Reg.id X) n

theorem reg_zsmul (n : ℤ) : X.Reg X (fun x => n • x) :=
  PV.Reg.zsmul (PV.Reg.id X) n

end AV
end
end



/-! ### Tangent helpers wired directly to ClosureShaAvCoarseV1.SAV.AV.{dPol, tangent} -/
section
noncomputable section

theorem dPol_apply {σ : Type*} [Fintype σ] (f : MvPolynomial σ ℂ) (z v : σ → ℂ) :
    SAV.AV.dPol f z v = ∑ i, v i * MvPolynomial.eval z (MvPolynomial.pderiv i f) := rfl

theorem mem_tangent (X : PV) {x : X} {i : X.ι} {v : X.ι → ℂ} :
    v ∈ SAV.AV.tangent X x i ↔
      v i = 0 ∧ ∀ (d : ℕ) (f : MvPolynomial X.ι ℂ),
        f.IsHomogeneous d → (∀ y, f.eval (X.coord y) = 0) → SAV.AV.dPol f (X.coord x) v = 0 :=
  Iff.rfl

end
end

/-! ### Adapted from OAI/NumberTheory/ShaAV/Smooth/Basic -/
section
noncomputable section

namespace AV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.AV

variable (X : AV)

@[simp] theorem coord_zero_den : X.coord 0 X.den = 1 :=
  (X.normalized 0).choose_spec.1

/-- Linear parameters at the identity. -/
structure Params where
  mat : Fin X.g → X.ι → ℂ
  center : ∀ a, ∑ j, mat a j * X.coord 0 j = 0
  sep : ∀ v ∈ SAV.AV.tangent X 0 X.den, (∀ a, ∑ j, mat a j * v j = 0) → v = 0

namespace Params

variable {X} (p : (AV.Params X))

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
    ∀ v ∈ SAV.AV.tangent X x X.den, (∀ a, ∑ j, p.mat a j * v j = 0) → v = 0

theorem reg_zero : p.Reg 0 :=
  ⟨by simp, p.sep⟩

/-- Coefficients defined over a subfield. -/
def Defined (F : Amb) : Prop :=
  ∀ a j, p.mat a j ∈ F

theorem Defined.mono {p : (AV.Params X)} {F K : Amb} (h : p.Defined F)
    (hle : F ≤ K) : p.Defined K :=
  fun a j => hle (h a j)

end Params
end AV
end
end

end Conjectures.Bsd.ShaAvTorusV1
