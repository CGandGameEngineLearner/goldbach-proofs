import Mathlib
import Conjectures.Bsd.ClosureExportShaSeedMainMega
import Conjectures.Goldbach.BsdClosurePlaceUnramLeInvP
import Conjectures.Goldbach.BsdClosurePlaceRatProductFormula
import Conjectures.Bsd.LfunctionRational.Part61

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/ShaFiniteness/{Pad,Green,Twist} and
   RankCircuits/{EC/Extend,Place}. Uses the verified EC extension port,
   the XL local field and counting results of LfunctionRational.Part61,
   and the verified place approximation and rational product formula.
   Changes include a direct spectral-norm comparison in the algebraic
   closure and a field-image argument for the unramified norm bound. -/

noncomputable section
namespace Conjectures.Bsd.ShaSeedMainMega

open SeedPlace (cpInt cpIntEmb cp_norm_int_unit cp_norm_nat_unit cp_norm_int
  finEmb_norm_le_one weak_single cofinite_nat_unit out_finset)

/- Fixed fields of subgroups of the ambient automorphism group. -/

section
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

lemma mem_invariants {s : Set AutC} {x} :
    x ∈ invariants s ↔ ∀ g ∈ s, g x = x := Iff.rfl

variable {L : Amb} {g h : AutC}

lemma fixes_iff_le : Fixes g K ↔ K ≤ invariants {g} := by
  simp [Fixes, SetLike.le_def, mem_invariants]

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
end

/- Extensions of countable embeddings and the size of the completed algebraic closure. -/

section
open Cardinal

private lemma dense_le {X Y : Type} [MetricSpace Y] {f : X → Y}
    (hf : DenseRange f) (h : #X ≤ 𝔠) : #Y ≤ 𝔠 := by
  choose s hs using show ∀ y, ∃ s : ℕ → X, Filter.Tendsto (f ∘ s) Filter.atTop (nhds y) from by
    intro y
    obtain ⟨t,tin,ht⟩ := mem_closure_iff_seq_limit.mp (hf y)
    choose s hs using tin
    exact ⟨s,by rwa [show f ∘ s = t from funext hs]⟩
  have hi : Function.Injective s :=
    fun y z e => tendsto_nhds_unique (hs y) (e.symm ▸ hs z)
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  exact (power_le_power_right h).trans continuum_power_aleph0.le

lemma mk_Cp (p : Nat.Primes) : #(Cp p) = 𝔠 := by
  refine le_antisymm (dense_le (X:=PadicAlgCl p.val)
    UniformSpace.Completion.denseRange_coe ?_)
    (continuum_le_cardinal_of_nontriviallyNormedField _)
  exact (Algebra.IsAlgebraic.cardinalMk_le_max (Padic p.val) _).trans (max_le
    (dense_le (Padic.denseRange_ratCast p.val)
      (mk_le_aleph0.trans aleph0_lt_continuum.le)) aleph0_lt_continuum.le)

variable {K L M : Type}
  [Field L] [IsAlgClosed L]
  [Field M] [IsAlgClosed M]

lemma extend_pair_inj [CommRing K] [Nontrivial K] [Countable K]
    (i : K →+* L) (j : K →+* M)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hL : #L = 𝔠) (hM : #M = 𝔠) :
    ∃ g : L ≃+* M, ∀ x, g (i x) = j x := by
  let := i.toAlgebra
  let := j.toAlgebra
  let := (faithfulSMul_iff_algebraMap_injective K L).mpr hi
  let := (faithfulSMul_iff_algebraMap_injective K M).mpr hj
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis K M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := by
    apply Cardinal.eq.mp
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ hs mk_le_aleph0 (by rw [hL]; exact aleph0_lt_continuum),
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ ht mk_le_aleph0 (by rw [hM]; exact aleph0_lt_continuum), hL,hM]
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv, fun x => ?_⟩
  have c := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap K _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))

variable [Field K] [Countable K]

lemma extend_pair (i : K →+* ℂ) (j : K →+* ℂ) :
    ∃ g : ℂ ≃+* ℂ, ∀ x, g (i x) = j x :=
  extend_pair_inj i j i.injective j.injective mk_complex mk_complex

lemma extend_pair_Cp {p} (i : K →+* ℂ) (j : K →+* Cp p) :
    ∃ g : ℂ ≃+* Cp p, ∀ x, g (i x) = j x :=
  extend_pair_inj i j i.injective j.injective mk_complex (mk_Cp _)

instance (p) : Nonempty (ℂ ≃+* Cp p) :=
  (extend_pair_Cp (algebraMap ℚ ℂ) (algebraMap ℚ (Cp p))).nonempty
end

section
open Module

section
variable {G X : Type*} [Group G]

lemma index_of_surjective (H : Subgroup G) (f : G → X) (hf : Function.Surjective f)
    (he : ∀ g h, f g = f h ↔ g⁻¹ * h ∈ H) :
    H.index = Nat.card X := by
  let F : G ⧸ H → X := Quotient.lift f fun g h e =>
    (he g h).mpr (QuotientGroup.eq.mp (Quotient.sound e))
  have bi : Function.Bijective F := by
    constructor
    · intro g h
      induction g, h using Quotient.inductionOn₂ with
      | _ g h => exact fun e => QuotientGroup.eq.mpr ((he g h).mp e)
    · intro x
      obtain ⟨g,rfl⟩ := hf x
      exact ⟨↑g,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective _ bi)

lemma index_range (H : Subgroup G) (f : G → X)
    (he : ∀ g h, f g = f h ↔ g⁻¹ * h ∈ H) :
    H.index = Nat.card (Set.range f) :=
  index_of_surjective H (Set.rangeFactorization f) Set.rangeFactorization_surjective
    fun g h => Subtype.ext_iff.trans (he g h)

end

variable {K L : Amb} {g h : AutC}

lemma mem_fixer : g ∈ fixer K ↔ Fixes g K := Iff.rfl

lemma fixer_le : fixer K ≤ fixer L ↔ L ≤ K :=
  ⟨fun h _ hx => mem_iff_fixed.mpr fun g hg => h (show g ∈ fixer K from hg) _ hx,
   fun h _ hg => Fixes.mono hg h⟩

lemma fixer_sup (K L : Amb) : fixer (K ⊔ L) = fixer K ⊓ fixer L :=
  Subgroup.ext fun _ => fixes_sup

lemma fixer_bot : fixer ⊥ = ⊤ :=
  top_unique fun _ _ => fixes_bot _

lemma mem_fixer_iff : g⁻¹ * h ∈ fixer K ↔ ∀ x ∈ K, g x = h x := by
  change (∀ x ∈ K, g.symm (h x) = x) ↔ _
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [← g.injective.eq_iff, g.apply_symm_apply, eq_comm]

def embC (K : Amb) (g : AutC) : K →ₐ[ℚ] ℂ :=
  g.toRingHom.toRatAlgHom.comp K.val

lemma embC_apply (x : K) : embC K g x = g x := rfl

lemma embC_eq : embC K g = embC K h ↔ g⁻¹ * h ∈ fixer K := by
  rw [mem_fixer_iff, DFunLike.ext_iff]
  simp only [embC_apply, Subtype.forall]

open Cardinal in
theorem countable_alg (F : Type) [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] :
    Countable F :=
  mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ F).trans
    (max_le mk_le_aleph0 le_rfl))

lemma embC_surjective (K : Amb) [Algebra.IsAlgebraic ℚ K] : Function.Surjective (embC K) :=
  fun j => by
    have := countable_alg K
    obtain ⟨g,hg⟩ := extend_pair K.val.toRingHom j.toRingHom
    exact ⟨g,DFunLike.ext _ _ hg⟩

lemma index_fixer (K : Amb) [NumberField K] : (fixer K).index = finrank ℚ K := by
  rw [index_of_surjective _ _ (embC_surjective K) (fun _ _ => embC_eq),
    Nat.card_eq_fintype_card, AlgHom.card]

instance (K : Amb) [NumberField K] : (fixer K).FiniteIndex :=
  ⟨by rw [index_fixer]; exact finrank_pos.ne'⟩

lemma padRes_surjective (K : Amb) [Algebra.IsAlgebraic ℚ K] (p : Nat.Primes) :
    Function.Surjective (padRes (p := p) K) :=
  fun v => by
    have := countable_alg K
    obtain ⟨e,h⟩ := extend_pair_Cp K.val.toRingHom v
    exact ⟨e,DFunLike.ext _ _ h⟩
end

/- Algebraicity and transport along p-adic embeddings. -/

section
open Polynomial IntermediateField

variable {p : Nat.Primes}

lemma exists_coe_padicAlgCl {x : Cp p} (hx : IsAlgebraic ℚ_[p.val] x) :
    ∃ z : PadicAlgCl p.val, algebraMap _ _ z = x := by
  have h : x ∈ algebraicClosure (PadicAlgCl p.val) (Cp p) :=
    mem_algebraicClosure_iff.mpr (hx.tower_top _)
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure _ _)] at h
  exact h

lemma apply_padMap (e : Pad p) (x : ℚ_[p.val]) : e (padMap e x) = algebraMap _ _ x :=
  e.apply_symm_apply _

lemma padMap_mem (e : Pad p) (x : ℚ_[p.val]) : padMap e x ∈ padQ e := ⟨x,rfl⟩

lemma fixes_padQ {e : Pad p} {g : AutC} :
    Fixes g (padQ e) ↔ ∀ x, g (padMap e x) = padMap e x :=
  ⟨fun h x => h _ (padMap_mem _ _), by rintro h _ ⟨x,rfl⟩; exact h x⟩

lemma mem_padAlg {e : Pad p} {x : ℂ} :
    x ∈ padAlg e ↔ IsAlgebraic ℚ_[p.val] (e x) :=
  mem_algebraicClosure_iff

lemma padQ_le (e : Pad p) : padQ e ≤ padAlg e := by
  rintro _ ⟨x,rfl⟩
  change padMap e x ∈ _
  rw [mem_padAlg, apply_padMap, ← mem_algebraicClosure_iff]
  exact IntermediateField.algebraMap_mem _ _

lemma alg_map_aux {F L : Type} [Field F] [Field L] [CharZero F] [CharZero L] [Algebra L F]
    (σ : ℂ →+* F) {x : ℂ} (hx : IsAlgebraic ℚ x) : IsAlgebraic L (σ x) :=
  (hx.isIntegral.map σ.toRatAlgHom).isAlgebraic.tower_top _

lemma alg_le_padAlg (e : Pad p) : alg ≤ padAlg e := by
  intro x hx
  exact mem_padAlg.mpr (alg_map_aux e.toRingHom (mem_algebraicClosure_iff.mp hx))

lemma Fixes.cp_conj {e : Pad p} {g : AutC} (hg : Fixes g (padQ e)) (x : ℂ) :
    IsConjRoot ℚ_[p.val] (e x) (e (g x)) := by
  let σ : Gal(Cp p/ℚ_[p.val]) :=
    { e.symm.trans (g.trans e) with
      commutes' := fun y => show e (g (padMap e y)) = _ by
        rw [fixes_padQ.mp hg, apply_padMap] }
  have : σ (e x) = e (g x) := congrArg (fun z => e (g z)) (e.symm_apply_apply _)
  exact this ▸ isConjRoot_of_algEquiv _ σ

lemma Fixes.map_mem_padAlg {e : Pad p} {g : AutC} (hg : Fixes g (padQ e))
    {x} (hx : x ∈ padAlg e) : g x ∈ padAlg e :=
  mem_padAlg.mpr ((hg.cp_conj x).isIntegral_iff.mp
    (mem_padAlg.mp hx).isIntegral).isAlgebraic
end

/- Compute the norms of conjugate elements inside their common algebraic subfield. -/

section
open IntermediateField

theorem conjNorm {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedField L] [NormedAlgebra K L] {x y : L}
    (a : IsAlgebraic K x) (b : IsAlgebraic K y) (h : IsConjRoot K x y) :
    ‖x‖ = ‖y‖ := by
  let E := algebraicClosure K L
  let u : E := ⟨x,mem_algebraicClosure_iff.mpr a⟩
  let v : E := ⟨y,mem_algebraicClosure_iff.mpr b⟩
  have e : minpoly K u = minpoly K v := (isConjRoot_algHom_iff E.val).mp h
  change ‖u‖ = ‖v‖
  rw [NormedAlgebra.norm_eq_spectralNorm K, NormedAlgebra.norm_eq_spectralNorm K v,
    spectralNorm, spectralNorm, e]

variable {p : Nat.Primes}

lemma Fixes.pad_norm {e : Pad p} {g : AutC} (hg : Fixes g (padQ e))
    {x} (hx : x ∈ padAlg e) : ‖e (g x)‖ = ‖e x‖ :=
  (conjNorm (mem_padAlg.mp hx) (mem_padAlg.mp (hg.map_mem_padAlg hx)) (hg.cp_conj x)).symm

lemma le_alg (K : Amb) [NumberField K] : K ≤ alg :=
  le_algebraicClosure _ _ K
end

section
variable {p : Nat.Primes}
lemma fixes_padQ_of_inertia {e : Pad p} {g : AutC} (h : g ∈ inertia e) :
    Fixes g (padQ e) :=
  (show Fixes g (ur e) from h).mono le_sup_left

namespace Ram
open NumberField IntermediateField

lemma ur_le (e : Pad p) : ur e ≤ padAlg e := by
  refine sup_le (padQ_le e) (adjoin_le_iff.mpr ?_)
  rintro x ⟨m,hm,hx⟩
  have h : 0 < m := Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero _)
  exact alg_le_padAlg e (mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow h (by rw [hx]; exact isAlgebraic_one)))

lemma root_mem_ur (e : Pad p) {x : ℂ} {m : ℕ} (hm : ¬ p.val ∣ m)
    (hx : x ^ m = 1) : x ∈ ur e :=
  (show adjoin ℚ _ ≤ ur e from le_sup_right) (subset_adjoin _ _ ⟨m,hm,hx⟩)

variable {K : Type} [Field K] [NumberField K]
open scoped Classical in
def cluster (v : FinEmb K p) : Finset (FinEmb K p) :=
  Finset.univ.filter fun w => ∀ x : 𝓞 K, ‖w x - v x‖ < 1

lemma mem_cluster {v w : FinEmb K p} :
    w ∈ cluster v ↔ ∀ x : 𝓞 K, ‖w x - v x‖ < 1 := by
  simp [cluster]

end Ram
end

section
variable {p : Nat.Primes}

lemma cp_norm_eq_of_sub_lt {x y : Cp p} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  apply le_antisymm
  · rw [← sub_add_cancel x y]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h.le le_rfl)
  · have h' := IsUltrametricDist.norm_add_le_max (y - x) x
    rw [sub_add_cancel, norm_sub_rev] at h'
    exact (le_max_iff.mp h').resolve_left h.not_ge
end

/- Averages over embeddings and the discriminant sum. -/

section
open Module Filter

open scoped BigOperators

variable {K L A : Type*} [Field K] [Field L]
variable [NumberField K] [NumberField L] [Field A] [CharZero A] [IsAlgClosed A]

omit [CharZero A] in
lemma card_embeddings_over [Algebra K L] (g : K →+* A) :
    Nat.card {v : L →+* A // v.comp (algebraMap K L) = g} = finrank K L := by
  let := g.toAlgebra
  rw [← AlgHom.card _ _ A, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr {
    toFun v := { v.1 with commutes' := RingHom.congr_fun v.2 }
    invFun v := ⟨v, RingHom.ext v.commutes⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }

lemma expect_embeddings_restrict (i : K →+* L) (f : (K →+* A) → ℝ) :
    (𝔼 v : L →+* A, f (v.comp i)) = 𝔼 v, f v := by
  classical
  let := i.toAlgebra
  change (𝔼 v : L →+* A, f (v.comp (algebraMap K L))) = _
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card]
  rw [← Fintype.sum_fiberwise' _ f, ← finrank_mul_finrank ℚ K L]
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_embeddings_over,
    nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
  have : 0 < finrank K L := finrank_pos
  rw [mul_comm (finrank ℚ K : ℝ), mul_div_mul_left _ _ (by positivity)]
end

section
open NumberField Module Real Filter
variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

lemma rat_product_formula (x : ℚ) :
    log |(x:ℝ)| + ∑ᶠ p : Nat.Primes, log ‖(x:Cp p)‖ = 0 :=
  Conjectures.Goldbach.BsdClosurePlaceRatProductFormula x

lemma cofinite_unram (K : Type*) [Field K] [NumberField K] :
    ∀ᶠ p in cofinite, Unram K p := by
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr (discr_ne_zero K))] with p hp
  rw [Unram, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  exact cp_norm_nat_unit.mp hp

lemma rdLog_sum (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K = ∑ p ∈ s, diffLog K p := by
  have h := rat_product_formula (discr K)
  simp only [Rat.cast_intCast] at h
  rw [finsum_eq_sum_of_support_subset _ (s := s)] at h
  · rw [rdLog, eq_neg_of_add_eq_zero_left h]
    simp [diffLog, ← Finset.sum_div]
  · intro p hp
    by_contra hn
    exact hp (by dsimp only; rw [cp_norm_int_unit.mpr (hs p hn), log_one])

namespace PadTrace
lemma nat_log_sum {n : ℕ} (hn : n ≠ 0) (s : Finset Nat.Primes) :
    - (∑ p ∈ s, log ‖(n : Cp p)‖) ≤ log n := by
  classical
  obtain ⟨t,ht⟩ := out_finset (cofinite_nat_unit hn)
  have h := rat_product_formula n
  push_cast at h
  rw [abs_of_nonneg (by positivity), finsum_eq_sum_of_support_subset _ (s := s ∪ t)] at h
  · rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
    intro p _ _
    apply neg_nonneg.mpr; exact log_nonpos (norm_nonneg _) (natCast_mem (cpInt p) n)
  · intro p hp
    exact Finset.mem_union_right _ (by_contra fun hn => hp (by dsimp only; rw [ht p hn, log_one]))

end PadTrace
end

/- Isometric identification of the closed algebraic model with the algebraic part of the completion. -/

section
lemma equivNorm {K L M : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedField L] [NormedField M] [NormedAlgebra K L]
    [NormedAlgebra K M] [Algebra.IsAlgebraic K L] [Algebra.IsAlgebraic K M]
    (i : L ≃ₐ[K] M) (x : L) : ‖i x‖ = ‖x‖ := by
  rw [NormedAlgebra.norm_eq_spectralNorm K, NormedAlgebra.norm_eq_spectralNorm K x,
    spectralNorm, spectralNorm, minpoly.algEquiv_eq]
end

section
open IntermediateField

theorem algebraicBridge (K L M : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedField L] [NormedField M] [NormedAlgebra K L]
    [NormedAlgebra K M] [IsAlgClosure K L] [IsAlgClosed M] :
    ∃ i : L →ₐ[K] M, (∀ x, ‖i x‖ = ‖x‖) ∧ ∀ y : M, IsAlgebraic K y → ∃ x, i x = y := by
  let A := algebraicClosure K M
  let e := IsAlgClosure.equiv K L A
  refine ⟨A.val.comp e.toAlgHom, equivNorm e, ?_⟩
  intro y hy
  obtain ⟨x,hx⟩ := e.surjective ⟨y,mem_algebraicClosure_iff.mpr hy⟩
  exact ⟨x, congrArg Subtype.val hx⟩

namespace Ram
open OAI.NumberTheory.RankCircuits.XL.North
variable {p : Nat.Primes}

private def j (p : Nat.Primes) : QL p →ₐ[ℚ_[p.val]] Cp p :=
  (algebraicBridge ℚ_[p.val] (QL p) (Cp p)).choose

private lemma j_norm (x : QL p) : ‖j p x‖ = ‖x‖ :=
  (algebraicBridge ℚ_[p.val] (QL p) (Cp p)).choose_spec.1 x

private lemma j_lift {e : Pad p} {x : ℂ} (hx : x ∈ padAlg e) : ∃ y, j p y = e x :=
  (algebraicBridge ℚ_[p.val] (QL p) (Cp p)).choose_spec.2 _ (mem_padAlg.mp hx)
end Ram
end

/- Lift residue classes by roots of unity and bound the size of each fiber. -/

section
namespace Ram
open NumberField IntermediateField

variable {p : Nat.Primes}

open OAI.NumberTheory.RankCircuits.XL.North

lemma residue_lift {e : Pad p} {x : ℂ} (hx : x ∈ padAlg e) (hi : ‖e x‖ ≤ 1) :
    ∃ z ∈ ur e, ‖e (x - z)‖ < 1 := by
  rcases hi.lt_or_eq with hi'|hi'
  · exact ⟨0, zero_mem _, by simpa⟩
  obtain ⟨y,hy⟩ := j_lift hx
  rw [← hy, j_norm] at hi hi'
  have hy0 := (small_ne_zero p).mpr hi'
  obtain ⟨n,hn,h⟩ := residue_torsion p hy0
  obtain ⟨z,hz,hzn⟩ := lift_root p h hn
  refine ⟨e.symm (j p z), root_mem_ur e hn ?_, ?_⟩
  · rw [← map_pow, ← map_pow, hzn, map_one, map_one]
  rw [map_sub, e.apply_symm_apply, ← hy, ← map_sub, j_norm]
  exact (small_eq_iff p hi ((small_ne_zero p).mp (hz ▸ hy0)).le).mp hz.symm

open OAI.NumberTheory.RankCircuits.XL.Seed OAI.NumberTheory.RankCircuits.XL.North.Neck
variable {K : Type} [Field K] [NumberField K]

private def push (p : Nat.Primes) (a : Emb K) : FinEmb K p :=
  (j p).toRingHom.comp (here p a)

private lemma surj : Function.Surjective (push (K := K) p) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => Emb.ext fun x =>
      (via p).injective ((j p).injective (DFunLike.congr_fun h x)),
      (Emb.card K).trans (Embeddings.card K (Cp p)).symm⟩).2

private lemma cluster_bound (a : Emb K) :
    (cluster (push p a)).card ≤ (label p a).e := by
  obtain ⟨φ,hφ⟩ := exists_froben p
  let c := cluster (push p a)
  choose b hb using fun w : c => surj w.val
  have sb (w : c) : spot p (b w) = spot p a := by
    refine RingHom.ext fun x => ?_
    rw [spot_eq, spot_eq, small_eq_iff p (bound_here ..) (bound_here ..), ← j_norm, map_sub]
    change ‖push p (b w) _ - _‖ < 1
    rw [hb]
    exact mem_cluster.mp w.property x
  let v := label p a
  have lb (w : c) : label p (b w) = label p a := by
    ext; rw [label_ideal, label_ideal, sb]
  let s := {x : Emb K | label p x = v}
  let f (t : c × Fin v.f) : s :=
    ⟨loc p (φ ^ t.2.val) • b t.1, (label_smul ..).trans (lb _)⟩
  have hit (t) (x : 𝓞 K) : spot p (f t) x = spot p a x ^ p.val ^ t.2.val := by
    dsimp only [f]
    rw [spot_smul, sb, map_pow, (air_eq_drift p).mpr hφ, drift_pow]
  have hf : Function.Injective f := by
    rintro ⟨w,i⟩ ⟨z,k⟩ h
    obtain rfl : i = k := Fin.ext (spot_exponent p a i.isLt k.isLt fun x =>
      (hit (w,i) x).symm.trans (h.symm ▸ hit (z,k) x))
    have he : b w = b z := smul_left_cancel _ (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (by rw [← hb w, ← hb z, he])) rfl
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_finsetCard, Nat.card_coe_set_eq] at hc
  rw [show s.ncard = _ from count p _ (prime_label p a)] at hc
  exact Nat.le_of_mul_le_mul_right hc v.f_pos

lemma exists_uniform_aux (v : FinEmb K p) :
    ∃ x : K, ∃ n ≥ (cluster v).card, ‖v x‖ ^ n = (p.val : ℝ)⁻¹ := by
  obtain ⟨a,rfl⟩ := surj v
  obtain ⟨x,h0,hx⟩ := V.exists_at (label p a) 1
  refine ⟨x,_,cluster_bound a,?_⟩
  change ‖j p (here p a x)‖ ^ _ = _
  rw [j_norm, norm_pow_p p a h0, show (label p a).ord x = 1 from hx, zpow_one, norm_p]

end Ram
end

/- Work with elements of the image of the fixed field to avoid changing scalar towers. -/

section
open IntermediateField

theorem supRange {M L : Type} [Field M] [Field L] (e : ℂ →+* M) (j : L →+* M)
    (H : Subfield L) (A : Amb) (S : Set ℂ)
    (a : ∀ z ∈ A, ∃ y ∈ H, j y = e z)
    (s : ∀ z ∈ S, ∃ y ∈ H, j y = e z) {x : ℂ} (hx : x ∈ A ⊔ adjoin ℚ S) :
    ∃ y ∈ H, j y = e x := by
  let D : Amb := ((H.map j).comap e).toIntermediateField fun q => a _ (A.algebraMap_mem q)
  have h : A ⊔ adjoin ℚ S ≤ D := sup_le (fun _ h => a _ h) (adjoin_le_iff.mpr fun _ h => s _ h)
  exact h hx
end

section
namespace Ram
open NumberField IntermediateField

variable {p : Nat.Primes}

open OAI.NumberTheory.RankCircuits.XL.North

lemma ur_bound {e : Pad p} {x : ℂ} (hx : x ∈ ur e) (hn : ‖e x‖ < 1) :
    ‖e x‖ ≤ (p.val : ℝ)⁻¹ := by
  let F := fixedField (OAI.NumberTheory.RankCircuits.XL.North.inertia p)
  have h : ∃ y ∈ F, j p y = e x := by
    refine supRange e.toRingHom (j p).toRingHom F.toSubfield (padQ e)
      {z : ℂ | ∃ m : ℕ, ¬ p.val ∣ m ∧ z ^ m = 1} ?_ ?_ hx
    · rintro _ ⟨z,rfl⟩
      exact ⟨_, F.algebraMap_mem z, ((j p).commutes z).trans (apply_padMap e z).symm⟩
    rintro z ⟨m,hm,hz⟩
    obtain ⟨y,hy⟩ := j_lift (ur_le e (root_mem_ur _ hm hz))
    have hy' : y ^ m = 1 := (j p).injective (show j p _ = j p _ by
      rw [map_pow, hy, ← map_pow, hz, map_one, map_one])
    exact ⟨y, (mem_fixedField_iff ..).mpr (fun g hg => inertia_root p hg hy' hm), hy⟩
  obtain ⟨y,hy,he⟩ := h
  change j p y = e x at he
  rw [← he, j_norm] at hn ⊢
  exact (unram_bound ((mem_fixedField_iff ..).mp hy) hn).trans_eq (norm_p p)

end Ram
end

/- Inertia orbits and the index of their stabilizers. -/

section
namespace Ram
open NumberField IntermediateField

variable {p : Nat.Primes}

section
variable (K : Amb) (e : Pad p)

def loc : Amb := K ⊔ ur e

def stab : Subgroup (inertia e) := (fixer K).subgroupOf _

abbrev Orbit := inertia e ⧸ stab K e

def mk {e : Pad p} (g : inertia e) : Orbit K e := g

def idx : ℕ := (stab K e).index

end

variable {K L : Amb} {e : Pad p}

instance [NumberField K] : (stab K e).FiniteIndex :=
  Subgroup.instFiniteIndex_subgroupOf _ _

scoped instance [NumberField K] : Fintype (Orbit K e) :=
  Fintype.ofFinite _

lemma le_loc : K ≤ loc K e := le_sup_left
lemma ur_le_loc : ur e ≤ loc K e := le_sup_right

lemma mem_loc {x : ℂ} :
    x ∈ loc K e ↔ ∀ g : inertia e, g ∈ stab K e → g.val x = x := by
  rw [mem_iff_fixed]
  exact ⟨fun h g hg => h _ (fixes_sup.mpr ⟨hg,g.property⟩),
    fun h g hg => h ⟨g,(fixes_sup.mp hg).2⟩ (fixes_sup.mp hg).1⟩

lemma loc_mono (h : K ≤ L) : loc K e ≤ loc L e :=
  sup_le_sup_right h _

lemma stab_anti (h : K ≤ L) : stab L e ≤ stab K e :=
  fun _ hg => fixer_le.mpr h hg

lemma mk_surjective : Function.Surjective (mk K (e := e)) :=
  QuotientGroup.mk_surjective

lemma mk_out (a : Orbit K e) : mk K a.out = a :=
  Quotient.out_eq a

scoped instance : One (Orbit K e) := ⟨mk K 1⟩

lemma mk_one : mk K (1 : inertia e) = 1 := rfl

lemma mk_eq {g h : inertia e} :
    mk K g = mk K h ↔ g⁻¹ * h ∈ stab K e :=
  QuotientGroup.eq

lemma mk_eq_one {g : inertia e} : mk K g = 1 ↔ g ∈ stab K e := by
  rw [eq_comm, ← mk_one, mk_eq, inv_one, one_mul]

lemma smul_mk (g h : inertia e) : g • mk K h = mk K (g * h) := rfl

def rep (a : Orbit K e) : AutC := a.out.val

lemma rep_mk (g : inertia e) {x : ℂ} (hx : x ∈ loc K e) :
    rep (mk K g) x = g.val x := by
  have h := mem_loc.mp hx _ (mk_eq.mp (mk_out (mk K g)))
  exact (rep (mk K g)).eq_symm_apply.mp h.symm

lemma rep_one {x : ℂ} (hx : x ∈ loc K e) : rep (1 : Orbit K e) x = x :=
  rep_mk 1 hx

lemma rep_smul (g : inertia e) (a : Orbit K e) {x : ℂ} (hx : x ∈ loc K e) :
    rep (g • a) x = g.val (rep a x) := by
  obtain ⟨h,rfl⟩ := mk_surjective a
  rw [smul_mk, rep_mk _ hx, rep_mk _ hx]; rfl

def emb (a : Orbit K e) : FinEmb K p :=
  padRes K ((rep a).trans e)

lemma emb_one : emb (1 : Orbit K e) = padRes K e :=
  RingHom.ext fun x => congrArg e (rep_one (le_loc x.property))

lemma emb_mk (g : inertia e) (x : K) :
    emb (mk K g) x = e (g.val x) :=
  congrArg e (rep_mk g (le_loc x.property))

lemma emb_injective : Function.Injective (emb (K := K) (e := e)) := by
  intro a b h
  rw [← mk_out a, ← mk_out b, mk_eq]
  change a.out.val⁻¹ * b.out.val ∈ fixer K
  exact mem_fixer_iff.mpr fun x hx => e.injective (DFunLike.congr_fun h ⟨x,hx⟩)

variable [NumberField K]

lemma card_orbit : Fintype.card (Orbit K e) = idx K e :=
  Nat.card_eq_fintype_card.symm

lemma idx_pos : 0 < idx K e := by
  rw [← card_orbit]; exact Fintype.card_pos

lemma loc_le : loc K e ≤ padAlg e :=
  sup_le ((le_alg K).trans (alg_le_padAlg e)) (ur_le e)

lemma rep_mem (a : Orbit K e) {x : ℂ} (hx : x ∈ loc K e) : rep a x ∈ padAlg e :=
  (fixes_padQ_of_inertia a.out.property).map_mem_padAlg (loc_le hx)

lemma rep_norm (a : Orbit K e) {x : ℂ} (hx : x ∈ loc K e) :
    ‖e (rep a x)‖ = ‖e x‖ :=
  (fixes_padQ_of_inertia a.out.property).pad_norm (loc_le hx)

lemma residue {e : Pad p} {g : AutC} (hg : g ∈ Conjectures.Bsd.ShaSeedMainMega.inertia e)
    {x : ℂ} (hx : x ∈ padAlg e) (hi : ‖e x‖ ≤ 1) :
    ‖e (g x - x)‖ < 1 := by
  obtain ⟨z,hz,h⟩ := residue_lift hx hi
  rw [show g x - x = g (x - z) - (x - z) by rw [map_sub, (show Fixes g _ from hg) z hz]; ring, map_sub]
  rw [sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
  rw [(fixes_padQ_of_inertia hg).pad_norm (sub_mem hx (ur_le e hz)), norm_neg, max_self]
  exact h

lemma emb_mem (a : Orbit K e) : emb a ∈ cluster (padRes K e) := by
  refine mem_cluster.mpr fun x => ?_
  change ‖e (rep a x) - e x‖ < 1
  rw [← map_sub]
  exact residue a.out.property (loc_le (le_loc (x : K).property))
    (finEmb_norm_le_one (padRes K e) x)

end Ram
end

/- A uniformizer from the orbit count and single-place approximation. -/

section
namespace Ram
open NumberField IntermediateField

variable {p : Nat.Primes} {K : Amb} [NumberField K] {e : Pad p}

open Real

def rad (K : Amb) (e : Pad p) : ℝ := exp (-log p.val / idx K e)

lemma invp_pos (p : Nat.Primes) : 0 < (p.val : ℝ)⁻¹ :=
  inv_pos_of_pos (by exact_mod_cast p.property.pos)

omit [NumberField K] in
lemma rad_pos : 0 < rad K e := exp_pos _

lemma rad_lt : rad K e < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (log_pos (by exact_mod_cast p.property.one_lt)))
    (Nat.cast_pos.mpr idx_pos))

lemma rad_pow : rad K e ^ idx K e = (p.val : ℝ)⁻¹ := by
  rw [rad, ← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr idx_pos).ne', exp_neg,
    exp_log (by exact_mod_cast p.property.pos)]

open scoped Classical

private def images (K : Amb) [NumberField K] (e : Pad p) (x : ℂ) :=
  Finset.univ.image (fun a : Orbit K e => rep a x)

private lemma image_pow {x : ℂ} (hx : x ∈ loc K e) (lt : ‖e x‖ < 1) :
    ‖e x‖ ^ (images K e x).card ≤ (p.val : ℝ)⁻¹ := by
  let s := images K e x
  have perm {g : AutC} (hg : g ∈ inertia e) {y} (hy : y ∈ s) : g y ∈ s := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rep_smul ⟨g,hg⟩ a hx⟩
  have hm : (∏ y ∈ s, y) ∈ ur e := by
    refine mem_iff_fixed.mpr fun g hg => ?_
    rw [map_prod]
    refine Finset.prod_bijective g g.bijective
      (fun y => ⟨perm hg, fun hy => ?_⟩) (fun _ _ => rfl)
    exact g.symm_apply_apply y ▸ perm ((inertia e).inv_mem hg) hy
  have he : ‖e (∏ y ∈ s, y)‖ = ‖e x‖ ^ s.card := by
    rw [map_prod, norm_prod, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun y hy => ?_
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    exact rep_norm a hx
  have hs : 0 < s.card := by simp [s, images]
  exact he ▸ ur_bound hm (he.trans_lt (pow_lt_one₀ (norm_nonneg _) lt hs.ne'))

lemma le_rad {x : ℂ} (hx : x ∈ loc K e) (lt : ‖e x‖ < 1) : ‖e x‖ ≤ rad K e := by
  apply le_of_pow_le_pow_left₀ (idx_pos (K := K) (e := e)).ne' rad_pos.le
  rw [rad_pow]
  refine le_trans (pow_le_pow_of_le_one (norm_nonneg _) lt.le ?_) (image_pow hx lt)
  rw [← card_orbit, ← Finset.card_univ]
  exact Finset.card_image_le

structure Uniform (K : Amb) (e : Pad p) (x : ℂ) : Prop where
  mem : x ∈ loc K e
  norm : ‖e x‖ = rad K e

lemma Uniform.inj {x} (hx : Uniform K e x) :
    Function.Injective (fun a : Orbit K e => rep a x) := by
  have h := image_pow hx.mem (hx.norm.trans_lt rad_lt)
  rw [hx.norm, ← rad_pow (K := K) (e := e)] at h
  have hi := (pow_right_strictAnti₀ rad_pos rad_lt).le_iff_ge.mp h
  rw [← card_orbit, ← Finset.card_univ] at hi
  simpa using Finset.card_image_iff.mp (hi.antisymm' Finset.card_image_le)

private lemma orbit_result (K : Amb) [NumberField K] (e : Pad p) :
    cluster (padRes K e) = Finset.univ.image (emb (K := K) (e := e)) ∧
      ∃ x : K, Uniform K e x := by
  obtain ⟨x,n,hn,hx⟩ := exists_uniform_aux (padRes K e)
  change ‖e x‖ ^ n = _ at hx
  let S := Finset.univ.image (emb (K := K) (e := e))
  have hc : S.card = idx K e := (Finset.card_image_of_injective _ emb_injective).trans
    (Finset.card_univ.trans card_orbit)
  have hs : S ⊆ cluster (padRes K e) := Finset.image_subset_iff.mpr fun a _ => emb_mem a
  have hm := le_loc (e := e) x.property
  have hl : ‖e x‖ < 1 := by
    by_contra! h
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)).not_ge
      ((one_le_pow₀ h).trans_eq hx)
  have hu := le_rad hm hl
  have hn' : n ≤ idx K e := (pow_right_strictAnti₀ rad_pos rad_lt).le_iff_ge.mp
    ((rad_pow (K := K) (e := e)).trans_le
      (hx.symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) hu _)))
  refine ⟨(Finset.eq_of_subset_of_card_le hs (by rw [hc]; exact hn.trans hn')).symm,
    x, hm, hu.antisymm (le_of_pow_le_pow_left₀
      (idx_pos (K := K) (e := e)).ne' (norm_nonneg _) ?_)⟩
  rw [rad_pow, ← hx, hn'.antisymm (by rw [← hc]; exact (Finset.card_le_card hs).trans hn)]

lemma exists_uniform (K : Amb) [NumberField K] (e : Pad p) : ∃ x : 𝓞 K, Uniform K e x := by
  obtain ⟨y,hy⟩ := (orbit_result K e).2
  let v := padRes K e
  obtain ⟨x,hx,_⟩ := weak_single v y (hy.norm.trans_le rad_lt.le)
    (fun _ => rad K e) (fun _ => rad_pos)
  exact ⟨x, le_loc (x : K).property, (cp_norm_eq_of_sub_lt
    ((hx v rfl).trans_eq hy.norm.symm)).trans hy.norm⟩

lemma cluster_iff {w : FinEmb K p} :
    w ∈ cluster (padRes K e) ↔ ∃ a : Orbit K e, emb a = w := by
  simp [(orbit_result K e).1]

end Ram
end

/- Polynomial expansions in a uniformizer. -/

section
namespace Ram
open NumberField IntermediateField

variable {p : Nat.Primes} {e : Pad p}

open Polynomial

lemma cp_sum_dominant {ι : Type*} {s : Finset ι} {f : ι → Cp p}
    {i : ι} (hi : i ∈ s) (pos : 0 < ‖f i‖)
    (h : ∀ j ∈ s, j ≠ i → ‖f j‖ < ‖f i‖) :
    ‖∑ j ∈ s, f j‖ = ‖f i‖ := by
  classical
  apply cp_norm_eq_of_sub_lt
  rw [← Finset.sum_erase_eq_sub hi]
  rcases (s.erase i).eq_empty_or_nonempty with h0|hne
  · simpa [h0] using pos
  obtain ⟨j,hj,hj'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne f
  exact hj'.trans_lt (h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))

lemma term_le (N : Amb) {x : ℂ} (pos : 0 < ‖e x‖) (lt : ‖e x‖ < 1) {d : ℕ}
    (gap : ∀ y ∈ N, ‖e y‖ < 1 → ‖e y‖ ≤ ‖e x‖ ^ d)
    {P : ℂ[X]} (hP : ∀ i, P.coeff i ∈ N) (hd : P.natDegree < d)
    {i : ℕ} (hi : i < d) :
    ‖e (P.coeff i)‖ * ‖e x‖ ^ i ≤ ‖e (P.eval x)‖ := by
  let f j := e (P.coeff j * x ^ j)
  have eh j : ‖f j‖ = ‖e (P.coeff j)‖ * ‖e x‖ ^ j := by simp [f, norm_mul]
  have ne {j k : ℕ} (l : j < k) (hk : k < d) (pk : 0 < ‖f k‖) :
      ‖f j‖ ≠ ‖f k‖ := by
    intro eq
    have rat : ‖e (P.coeff j / P.coeff k)‖ = ‖e x‖ ^ (k - j) := by
      rw [eh] at pk
      rw [map_div₀, norm_div, div_eq_iff (left_ne_zero_of_mul pk.ne')]
      apply mul_right_cancel₀ (pow_pos pos j).ne'
      rw [← eh, eq, eh, mul_comm (_ ^ (k-j)), mul_assoc, ← pow_add, Nat.sub_add_cancel l.le]
    have h := gap _ (N.div_mem (hP j) (hP k))
      (rat.trans_lt (pow_lt_one₀ pos.le lt (by omega)))
    exact (pow_right_strictAnti₀ pos lt (by omega)).not_ge (rat.symm.trans_le h)
  rw [← eh, eval_eq_sum_range' hd, map_sum]
  obtain ⟨k,hk,h⟩ := Finset.exists_max_image (Finset.range d) (fun j => ‖f j‖)
    ⟨i, Finset.mem_range.mpr hi⟩
  refine (h i (Finset.mem_range.mpr hi)).trans ?_
  by_cases pk : 0 < ‖f k‖
  · refine (cp_sum_dominant hk pk fun j hj hn => (h j hj).lt_of_ne ?_).ge
    rcases hn.lt_or_gt with l|l
    · exact ne l (Finset.mem_range.mp hk) pk
    · exact fun e => ne l (Finset.mem_range.mp hj) (pk.trans_eq e.symm) e.symm
  exact (not_lt.mp pk).trans (norm_nonneg _)

variable {K : Amb} [NumberField K] {x : ℂ}

lemma Uniform.expand (hx : Uniform K e x) {y : ℂ} (hy : y ∈ loc K e)
    (hi : ‖e y‖ ≤ 1) :
    ∃ P : ℂ[X], (∀ i, ‖e (P.coeff i)‖ ≤ 1) ∧
      ∀ a : Orbit K e, P.eval (rep a x) = rep a y := by
  classical
  let s : Finset (Orbit K e) := Finset.univ
  let r (a : Orbit K e) := rep a y
  let P := Lagrange.interpolate s (fun a => rep a x) r
  have he (a : Orbit K e) : P.eval (rep a x) = rep a y :=
    Lagrange.eval_interpolate_at_node _ hx.inj.injOn (Finset.mem_univ a)
  have h0 := he 1
  rw [rep_one hx.mem, rep_one hy] at h0
  have hd : P.degree < s.card := Lagrange.degree_interpolate_lt _ hx.inj.injOn
  have hP i : P.coeff i ∈ ur e := by
    rw [mem_iff_fixed]
    intro g hg
    have h : P.map g.toRingHom = P := by
      refine Polynomial.eq_of_degrees_lt_of_eval_index_eq s hx.inj.injOn
        (degree_map_le.trans_lt hd) hd (fun a _ => ?_)
      let u : inertia e := ⟨g,hg⟩
      rw [he, ← smul_inv_smul u a, rep_smul _ _ hx.mem, rep_smul _ _ hy]
      change (P.map g.toRingHom).eval (g.toRingHom _) = _
      rw [eval_map_apply, he]
      rfl
    exact (coeff_map g.toRingHom i).symm.trans (congrArg (fun Q => Q.coeff i) h)

  have hdn : P.natDegree < idx K e := by
    by_cases hz : P = 0
    · simpa [hz] using (idx_pos (K := K) (e := e))
    rw [natDegree_lt_iff_degree_lt hz]
    simpa only [s, Finset.card_univ, card_orbit] using hd
  refine ⟨P, fun i => ?_, he⟩
  rcases lt_or_ge i (idx K e) with hil|hig
  · have pos := rad_pos.trans_eq hx.norm.symm
    have lt := hx.norm.trans_lt rad_lt
    have hb := term_le _ pos lt
      (fun _ hm hlt => (ur_bound hm hlt).trans_eq (by rw [hx.norm, rad_pow])) hP hdn hil
    rw [h0, hx.norm] at hb
    by_contra! hn
    have hi' : ‖e (P.coeff i)‖⁻¹ ≤ (p.val : ℝ)⁻¹ := by
      have hv : ‖e (P.coeff i)⁻¹‖ < 1 := by rw [map_inv₀, norm_inv]; exact inv_lt_one_of_one_lt₀ hn
      simpa using ur_bound ((ur e).inv_mem (hP i)) hv
    have hr := pow_right_strictAnti₀ (rad_pos (K := K) (e := e)) rad_lt hil
    refine (hi'.trans_lt (rad_pow.symm.trans_lt hr)).not_ge ?_
    rw [← one_div, le_div_iff₀' (zero_lt_one.trans hn)]
    exact hb.trans hi
  · simp [coeff_eq_zero_of_natDegree_lt (hdn.trans_le hig)]

lemma cp_le {a b : cpInt p} (h : a ∣ b) : ‖(b : Cp p)‖ ≤ ‖(a : Cp p)‖ := by
  obtain ⟨z,rfl⟩ := h
  change ‖(a : Cp p) * z‖ ≤ _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) z.property

def Uniform.node (hx : Uniform K e x) (a : Orbit K e) : cpInt p :=
  ⟨e (rep a x), (rep_norm a hx.mem).trans_le (hx.norm.trans_le rad_lt.le)⟩

lemma Uniform.node_injective (hx : Uniform K e x) : Function.Injective hx.node :=
  fun _ _ h => hx.inj (e.injective (congrArg Subtype.val h))

lemma Uniform.expand_cp (hx : Uniform K e x) {y : ℂ} (hy : y ∈ loc K e)
    (hi : ‖e y‖ ≤ 1) :
    ∃ P : Polynomial (cpInt p),
      ∀ a, (↑(P.eval (hx.node a) : cpInt p) : Cp p) = e (rep a y) := by
  obtain ⟨P,hP,h⟩ := hx.expand hy hi
  let i := algebraMap (cpInt p) (Cp p)
  have hl : P.map e.toRingHom ∈ lifts i := (lifts_iff_coeff_lifts ..).mpr (fun j => by
    rw [coeff_map]; exact ⟨⟨_, hP j⟩, rfl⟩)
  obtain ⟨Q,hQ⟩ := (mem_lifts ..).mp hl
  refine ⟨Q,fun a => ?_⟩
  change i _ = _
  rw [← eval_map_apply, hQ]
  change (P.map _).eval (e.toRingHom _) = _
  rw [eval_map_apply, h]
  rfl

lemma Uniform.distance_le (hx : Uniform K e x) {y : ℂ} (hy : y ∈ loc K e)
    (hi : ‖e y‖ ≤ 1) (a b : Orbit K e) :
    ‖e (rep a y) - e (rep b y)‖ ≤ ‖e (rep a x) - e (rep b x)‖ := by
  obtain ⟨P,hP⟩ := hx.expand_cp hy hi
  rw [← hP, ← hP]
  exact cp_le (sub_dvd_eval_sub (hx.node a) (hx.node b) P)

end Ram
end

/- The local different as the sum of the costs of the inertia orbit. -/

section
namespace Ram
open NumberField IntermediateField

variable {p : Nat.Primes} {K : Amb} [NumberField K] {e : Pad p}
open Real

section
variable {v w : FinEmb K p}

section

def sep (v w : FinEmb K p) : ℝ :=
  ⨆ x : 𝓞 K, ‖v x - w x‖

lemma sep_symm (v w : FinEmb K p) : sep v w = sep w v :=
  iSup_congr fun _ => norm_sub_rev _ _

private lemma up (v w : FinEmb K p) (x : 𝓞 K) : ‖v x - w x‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_neg]
  exact max_le (finEmb_norm_le_one ..) (finEmb_norm_le_one ..)

lemma sep_le (v w : FinEmb K p) : sep v w ≤ 1 :=
  ciSup_le (up v w)

lemma le_sep (v w : FinEmb K p) (x : 𝓞 K) : ‖v x - w x‖ ≤ sep v w :=
  le_ciSup (f := fun x : 𝓞 K => ‖v x - w x‖) ⟨1, by rintro _ ⟨y,rfl⟩; exact up _ _ _⟩ x

lemma contact_eq (v w : FinEmb K p) : padContact v w = -log (sep v w) :=
  rfl

lemma contact_self (v : FinEmb K p) : padContact v v = 0 := by
  simp [padContact]

lemma contact_nonneg (v w : FinEmb K p) : 0 ≤ padContact v w :=
  neg_nonneg.mpr (log_nonpos ((norm_nonneg _).trans (le_sep v w 0)) (sep_le v w))

end

private lemma outside (h : w ∉ cluster v) : ∃ x : 𝓞 K, ‖v x - w x‖ = 1 := by
  rw [mem_cluster] at h
  push Not at h
  obtain ⟨x,h⟩ := h
  exact ⟨x, (norm_sub_rev ..).trans (h.antisymm' (up ..))⟩

lemma sep_one (h : w ∉ cluster v) : sep v w = 1 := by
  obtain ⟨x,h⟩ := outside h
  exact (sep_le ..).antisymm (h ▸ le_sep v w x)

end

variable {x : ℂ}

lemma Uniform.sep (hx : Uniform K e x) (a b : Orbit K e) :
    sep (emb a) (emb b) = ‖e (rep a x) - e (rep b x)‖ := by
  apply le_antisymm
  · exact ciSup_le fun y => hx.distance_le (le_loc (y : K).property)
      (finEmb_norm_le_one (padRes K e) y) a b
  · obtain ⟨y,hy⟩ := exists_uniform K e
    exact (hy.distance_le hx.mem (hx.norm.trans_le rad_lt.le) a b).trans (le_sep (emb a) (emb b) y)

lemma sep_orbit_pos {a b : Orbit K e} (h : a ≠ b) : 0 < sep (emb a) (emb b) := by
  obtain ⟨x,hx⟩ := exists_uniform K e
  rw [hx.sep, norm_pos_iff, sub_ne_zero]
  exact e.injective.ne (hx.inj.ne h)

lemma sep_pos {v w : FinEmb K p} (h : v ≠ w) : 0 < sep v w := by
  by_cases hw : w ∈ cluster v
  · obtain ⟨e,rfl⟩ := padRes_surjective K p v
    obtain ⟨b,rfl⟩ := cluster_iff.mp hw
    rw [← emb_one] at h ⊢
    exact sep_orbit_pos (ne_of_apply_ne _ h)
  · rw [sep_one hw]; exact zero_lt_one

lemma sep_attained (v w : FinEmb K p) : ∃ x : 𝓞 K, ‖v x - w x‖ = sep v w := by
  by_cases hw : w ∈ cluster v
  · obtain ⟨e,rfl⟩ := padRes_surjective K p v
    obtain ⟨b,rfl⟩ := cluster_iff.mp hw
    obtain ⟨x,hx⟩ := exists_uniform K e
    rw [← emb_one]
    exact ⟨x, (hx.sep 1 b).symm⟩
  · rw [sep_one hw]; exact outside hw

def cost (a : Orbit K e) : ℝ := padContact (padRes K e) (emb a)

lemma Uniform.cost (hx : Uniform K e x) (a : Orbit K e) :
    cost a = -log ‖e x - e (rep a x)‖ := by
  rw [Ram.cost, ← emb_one, contact_eq, hx.sep, rep_one hx.mem]

lemma cost_nonneg (a : Orbit K e) : 0 ≤ cost a := contact_nonneg _ _

lemma cost_one : cost (1 : Orbit K e) = 0 := by
  rw [cost, emb_one, contact_self]

lemma Uniform.sep_pos (hx : Uniform K e x) {a : Orbit K e} (h : a ≠ 1) :
    0 < ‖e x - e (rep a x)‖ := by
  have hp := sep_orbit_pos h.symm
  rwa [hx.sep, rep_one hx.mem] at hp

lemma cost_lb {a : Orbit K e} (h : a ≠ 1) : log p.val / idx K e ≤ cost a := by
  obtain ⟨x,hx⟩ := exists_uniform K e
  rw [hx.cost, le_neg, ← neg_div, ← log_exp (-log p.val / idx K e)]
  refine log_le_log (hx.sep_pos h) ?_
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
  rw [norm_neg, rep_norm a hx.mem, hx.norm, max_self]
  exact le_rfl

lemma diff_eq (K : Amb) [NumberField K] (e : Pad p) :
    localDiff K e = ∑ a : Orbit K e, cost a := by
  rw [localDiff, localDiffAt, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_of_injective _ emb_injective _ _ (fun w hw => ?_) (fun _ => rfl)).symm
  rw [contact_eq, sep_one (fun h => hw (cluster_iff.mp h)), log_one, neg_zero]

lemma diff_nonneg (K : Amb) [NumberField K] (e : Pad p) : 0 ≤ localDiff K e := by
  rw [diff_eq]
  exact Finset.sum_nonneg fun _ _ => cost_nonneg _

lemma diff_zero_of (h : ∀ a : Orbit K e, a = 1) : localDiff K e = 0 := by
  rw [diff_eq]
  exact Finset.sum_eq_zero fun a _ => by rw [h a, cost_one]

lemma diff_lb (h : ∃ a : Orbit K e, a ≠ 1) : log p.val / 2 ≤ localDiff K e := by
  classical
  have h2 : 2 ≤ idx K e := by
    rw [← card_orbit]
    obtain ⟨a,ha⟩ := h
    have : Nontrivial (Orbit K e) := ⟨a,1,ha⟩
    exact Fintype.one_lt_card
  have hp := log_pos (show (1 : ℝ) < p.val by exact_mod_cast p.property.one_lt)
  rw [diff_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Orbit K e)), cost_one, zero_add]
  refine le_trans ?_ (Finset.sum_le_sum (fun a ha => cost_lb (Finset.ne_of_mem_erase ha)))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, card_orbit, Nat.cast_sub (by omega), Nat.cast_one, ← mul_div_assoc]

  rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr idx_pos)]
  nlinarith [show (2 : ℝ) ≤ idx K e by exact_mod_cast h2]

lemma diff_zero_iff : localDiff K e = 0 ↔ ∀ g ∈ inertia e, Fixes g K := by
  constructor
  · intro h g hg
    suffices mk K (⟨g,hg⟩ : inertia e) = 1 from mk_eq_one.mp this
    by_contra ne
    have hp := log_pos (show (1 : ℝ) < p.val by exact_mod_cast p.property.one_lt)
    have := diff_lb ⟨_,ne⟩
    linarith
  · intro h
    apply diff_zero_of
    intro a
    rw [← mk_out a, mk_eq_one]
    exact h _ a.out.property

end Ram
end

/- An integral evaluation matrix for separating the embeddings. -/

section
namespace Ram
open NumberField IntermediateField

variable {p : Nat.Primes} {K : Amb} [NumberField K] {e : Pad p}
open Real

open scoped Classical

def table (p : Nat.Primes) : 𝓞 K →+* (FinEmb K p → cpInt p) :=
  RingHom.pi cpIntEmb

def cols (K : Amb) (p : Nat.Primes) : Submodule (cpInt p) (FinEmb K p → cpInt p) :=
  Submodule.span _ (Set.range (table p))

omit [NumberField K] in
lemma table_mem (x : 𝓞 K) : table p x ∈ cols K p :=
  Submodule.subset_span ⟨x,rfl⟩

lemma cols_attain (v : FinEmb K p) (t : Finset (FinEmb K p)) :
    ∃ c ∈ cols K p, (∀ w ∈ t, c w = 0) ∧ ‖(c v : Cp p)‖ = ∏ w ∈ t, sep v w := by
  choose x hx using sep_attained v
  let c := ∏ w ∈ t, (table p (x w) - algebraMap _ _ (table p (x w) w))
  let A := Algebra.adjoin (cpInt p) (Set.range (table (K := K) p))
  have ha : A.toSubmodule = cols K p := by
    rw [Algebra.adjoin_eq_span]
    rw [show Submonoid.closure (Set.range (table (K := K) p)) = _
          from Submonoid.closure_eq (table p).range.toSubmonoid]
    rfl
  refine ⟨c, ?_, fun w hw => ?_, ?_⟩
  · rw [← ha]
    change ∏ w ∈ t, _ ∈ A
    exact prod_mem fun w _ =>
      A.sub_mem (Algebra.subset_adjoin ⟨_,rfl⟩) (A.algebraMap_mem _)
  · unfold c
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero hw (sub_self _)
  · unfold c
    rw [Finset.prod_apply]
    change ‖algebraMap (cpInt p) (Cp p) _‖ = _
    rw [map_prod, norm_prod]
    exact Finset.prod_congr rfl (fun w _ => hx w)

open Polynomial
variable {c : FinEmb K p → cpInt p}

lemma cols_expand (hc : c ∈ cols K p) {x : ℂ} (hx : Uniform K e x) :
    ∃ P : Polynomial (cpInt p), ∀ a, P.eval (hx.node a) = c (emb a) := by
  induction hc using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z,rfl⟩ := hy
    obtain ⟨P,hP⟩ := hx.expand_cp (le_loc (z : K).property)
      (finEmb_norm_le_one (padRes K e) z)
    exact ⟨P, fun a => Subtype.ext (hP a)⟩
  | zero => exact ⟨0,fun _ => eval_zero⟩
  | add y z _ _ hy hz =>
    obtain ⟨P,hP⟩ := hy
    obtain ⟨Q,hQ⟩ := hz
    exact ⟨P+Q, fun a => by rw [eval_add, hP, hQ, Pi.add_apply]⟩
  | smul k y _ hy =>
    obtain ⟨P,hP⟩ := hy
    exact ⟨C k * P, fun a => by rw [eval_mul, eval_C, hP, Pi.smul_apply, smul_eq_mul]⟩

private lemma root_dvd {R ι : Type*} [CommRing R] [IsDomain R] {f : ι → R}
    (hf : Function.Injective f) {s : Finset ι} {P : Polynomial R}
    (hz : ∀ i ∈ s, P.eval (f i) = 0) (y : R) :
    ∏ i ∈ s, (y - f i) ∣ P.eval y := by
  have h : ∏ i ∈ s, (X - C (f i)) ∣ P := by
    by_cases hp : P = 0
    · rw [hp]; exact dvd_zero _
    have hl : s.val.map f ≤ P.roots := by
      rw [Multiset.le_iff_subset (s.nodup.map hf)]
      intro z hz'
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hz'
      exact (mem_roots hp).mpr (hz i hi)
    rw [← Multiset.prod_X_sub_C_dvd_iff_le_roots hp, Multiset.map_map] at hl
    exact hl
  have : (∏ i ∈ s, (X - C (f i))).eval y ∣ P.eval y := eval_dvd h
  simpa [eval_prod] using this

lemma cols_le (hc : c ∈ cols K p) (v : FinEmb K p) {t : Finset (FinEmb K p)}
    (hz : ∀ w ∈ t, c w = 0) :
    ‖(c v : Cp p)‖ ≤ ∏ w ∈ t, sep v w := by
  obtain ⟨e,rfl⟩ := padRes_surjective K p v
  obtain ⟨x,hx⟩ := exists_uniform K e
  obtain ⟨P,hP⟩ := cols_expand hc hx
  let s := Finset.univ.filter fun a : Orbit K e => emb a ∈ t
  have hd : ∏ a ∈ s, (hx.node 1 - hx.node a) ∣ c (padRes K e) := by
    rw [← emb_one, ← hP]
    apply root_dvd hx.node_injective
    intro a ha; rw [hP, hz _ (Finset.mem_filter.mp ha).2]
  refine (cp_le hd).trans_eq ?_
  have q : ∏ w ∈ s.image emb, sep (padRes K e) w = ∏ w ∈ t, sep (padRes K e) w := by
    refine Finset.prod_subset (Finset.image_subset_iff.mpr (fun a ha =>
      (Finset.mem_filter.mp ha).2)) (fun w hw hn => sep_one (fun h => ?_))
    obtain ⟨a,rfl⟩ := cluster_iff.mp h
    exact hn (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩, rfl⟩)
  rw [← q, Finset.prod_image emb_injective.injOn, ← emb_one]
  change ‖algebraMap (cpInt p) (Cp p) _‖ = _
  rw [map_prod, norm_prod]
  exact Finset.prod_congr rfl (fun a _ => (hx.sep _ a).symm)

end Ram
end

section
namespace Ram
open NumberField IntermediateField

variable {p : Nat.Primes} {K : Amb} [NumberField K] {e : Pad p}
open Real

private lemma cp_dvd {x y : cpInt p} (h : ‖(y : Cp p)‖ ≤ ‖(x : Cp p)‖) : x ∣ y := by
  rcases (norm_nonneg (x : Cp p)).lt_or_eq with hx|hx
  · exact ⟨⟨(y : Cp p) / x, show ‖_‖ ≤ 1 by rw [norm_div]; exact (div_le_one hx).mpr h⟩,
      Subtype.ext (mul_div_cancel₀ _ (norm_pos_iff.mp hx)).symm⟩
  · have : y = 0 := Subtype.ext (norm_le_zero_iff.mp (h.trans_eq hx.symm))
    rw [this]; exact dvd_zero _

private lemma det_dvd {ι R : Type} [DecidableEq ι] [Fintype ι] [CommRing R]
    (M N : Matrix ι ι R)
    (h : Submodule.span R (Set.range N.col) ≤ Submodule.span R (Set.range M.col)) :
    M.det ∣ N.det := by
  rw [← Matrix.range_mulVecLin M] at h
  choose x hx using fun i => LinearMap.mem_range.mp (h (Submodule.subset_span ⟨i,rfl⟩))
  let X : Matrix ι ι R := .of fun i j => x j i
  have : M * X = N := Matrix.ext fun i j => congrFun (hx j) i
  rw [← this, Matrix.det_mul]
  exact dvd_mul_right _ _

private lemma triang {ι R : Type} [Finite ι] [LinearOrder ι] [CommRing R]
    (S : Submodule R (ι → R)) (b : ι → (ι → R)) (hb : ∀ i, b i ∈ S)
    (ht : ∀ i j, j < i → b i j = 0)
    (hp : ∀ x ∈ S, ∀ i, (∀ j, j < i → x j = 0) → b i i ∣ x i) :
    Submodule.span R (Set.range b) = S := by
  let M := Submodule.span R (Set.range b)
  have step {x} (hn : x ∉ M) : ∃ i : ι, x i ≠ 0 ∧ ∀ j, j < i → x j = 0 := by
    have ne : x ≠ 0 := fun hz => hn (hz ▸ M.zero_mem)
    obtain ⟨i,hi,h⟩ := Set.exists_min_image {i | x i ≠ 0} id (Set.toFinite _)
      (Function.ne_iff.mp ne)
    exact ⟨i,hi,fun j hj => by_contra fun h' => hj.not_ge (h _ h')⟩
  apply le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hb))
  intro x hx
  by_contra hn
  obtain ⟨i,⟨y,hy,hm,hyz⟩,hi⟩ := Set.exists_max_image
    {i | ∃ y ∈ S, y ∉ M ∧ ∀ j, j < i → y j = 0} id (Set.toFinite _)
    (by obtain ⟨j,_,hj⟩ := step hn; exact ⟨j,x,hx,hn,hj⟩)
  obtain ⟨a,ha⟩ := hp y hy i hyz
  have hmn : y - a • b i ∉ M := fun h => hm (sub_add_cancel y (a • b i) ▸
    M.add_mem h (M.smul_mem a (Submodule.subset_span ⟨i,rfl⟩)))
  obtain ⟨j,hj,hjz⟩ := step hmn
  have hle : j ≤ i := hi j ⟨_,S.sub_mem hy (S.smul_mem a (hb i)),hmn,hjz⟩
  apply hj
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rcases hle.lt_or_eq with hjl|rfl
  · rw [hyz j hjl, ht i j hjl, mul_zero, sub_self]
  · rw [ha, mul_comm, sub_self]

variable [LinearOrder (FinEmb K p)]

lemma det_norm (M : Matrix (FinEmb K p) (FinEmb K p) (cpInt p))
    (hM : Submodule.span (cpInt p) (Set.range M.col) = cols K p) :
    ‖(M.det : Cp p)‖ = ∏ v : FinEmb K p, ∏ w with w < v, sep v w := by
  let t (v : FinEmb K p) := Finset.univ.filter (· < v)
  choose b hb hz he using fun v => cols_attain v (t v)
  let T := Matrix.of fun i j => b j i
  have low i j (h : j < i) : b i j = 0 :=
    hz i j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hs : Submodule.span (cpInt p) (Set.range T.col) = cols K p :=
    triang _ b hb low (fun x hx i hi => cp_dvd ((cols_le hx i
      (fun j hj => hi _ (Finset.mem_filter.mp hj).2)).trans_eq (he i).symm))
  rw [← hM] at hs
  rw [le_antisymm (cp_le (det_dvd T M hs.ge)) (cp_le (det_dvd M T hs.le)),
    Matrix.det_of_isLowerTriangular T (fun i j h => low j i h)]
  change ‖algebraMap (cpInt p) (Cp p) _‖ = _
  rw [map_prod, norm_prod]
  exact Finset.prod_congr rfl fun i _ => he i

private lemma lower_sum {ι : Type} [Fintype ι] [LinearOrder ι] (f : ι → ι → ℝ)
    (hf : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j with j < i, f i j := by
  simp_rw [two_mul, Finset.sum_filter]
  conv => rhs; rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hf j i]
  rcases lt_trichotomy j i with h|rfl|h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
  · simp [hz]
  · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add]

lemma det_contacts (M : Matrix (FinEmb K p) (FinEmb K p) (cpInt p))
    (hM : Submodule.span (cpInt p) (Set.range M.col) = cols K p) :
    -log (‖(M.det : Cp p)‖ ^ 2) = ∑ v : FinEmb K p, localDiffAt v := by
  have ne (v w : FinEmb K p) (h : w ∈ Finset.univ.filter (· < v)) : sep v w ≠ 0 :=
    (sep_pos (Finset.mem_filter.mp h).2.ne').ne'
  simp only [localDiffAt, finsum_eq_sum_of_fintype]
  rw [lower_sum _ (fun i j => by rw [contact_eq, contact_eq, sep_symm]) contact_self,
      det_norm M hM, log_pow, log_prod (fun v _ => Finset.prod_ne_zero_iff.mpr (ne v))]
  simp [contact_eq, log_prod (ne _)]

end Ram
end

/- The absolute discriminant and the average of the local differents. -/

section
namespace Ram
open NumberField IntermediateField

variable {p : Nat.Primes} {K : Amb} [NumberField K] {e : Pad p}
open Real
open Module

private lemma discr_matrix (F : Type) [Field F] [NumberField F] (p : Nat.Primes)
    [DecidableEq (FinEmb F p)] :
    ∃ b : Basis (FinEmb F p) ℤ (𝓞 F),
      (discr F : Cp p) = (Matrix.of fun i j : FinEmb F p => i (b j)).det ^ 2 := by
  let f : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ FinEmb F p :=
    Fintype.equivOfCardEq (((Embeddings.card F (Cp p)).trans
      (finrank_eq_card_basis (integralBasis F))).symm)
  refine ⟨(RingOfIntegers.basis F).reindex f, ?_⟩
  rw [← map_intCast (algebraMap ℚ (Cp p)), coe_discr, ← Algebra.discr_reindex _ _ f,
    Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two _ _ _ (RingHom.equivRatAlgHom _ _),
    ← Matrix.det_transpose]
  congr 2
  ext i j
  change i (integralBasis F (f.symm j)) = i _
  rw [integralBasis_apply, Basis.reindex_apply]

lemma discr_sum (K : Amb) [NumberField K] (p : Nat.Primes) :
    -log ‖(discr K : Cp p)‖ = ∑ v : FinEmb K p, localDiffAt v := by
  let := LinearOrder.lift' _ (Fintype.equivFin (FinEmb K p)).injective
  obtain ⟨b,hb⟩ := discr_matrix K p
  let M := Matrix.of fun i j : FinEmb K p => table p (b j) i
  have hi : (discr K : Cp p) = (algebraMap (cpInt p) (Cp p)) M.det ^ 2 := by
    rw [hb, RingHom.map_det]
    rfl
  rw [hi, norm_pow]
  refine det_contacts M (le_antisymm (Submodule.span_le.mpr
    (Set.range_subset_iff.mpr fun j => table_mem _)) (Submodule.span_le.mpr ?_))
  rintro _ ⟨x,rfl⟩
  rw [← b.sum_repr x, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_zsmul]
  apply Submodule.smul_of_tower_mem
  exact Submodule.subset_span ⟨i,rfl⟩

open scoped BigOperators

lemma diffLog_avg (K : Amb) [NumberField K] (p : Nat.Primes) :
    diffLog K p = 𝔼 v : FinEmb K p, localDiffAt v := by
  rw [Fintype.expect_eq_sum_div_card, Embeddings.card, diffLog, discr_sum]

lemma unram_iff :
    Unram K p ↔ ∀ e : Pad p, localDiff K e = 0 := by
  have hp : 0 < ‖(discr K : Cp p)‖ := norm_pos_iff.mpr
    (Int.cast_ne_zero.mpr (discr_ne_zero _))
  have nn (v : FinEmb K p) : 0 ≤ localDiffAt v := by
    obtain ⟨e,rfl⟩ := padRes_surjective K p v; exact diff_nonneg K e
  rw [Unram, ← cp_norm_int_unit, ← exp_log hp, exp_eq_one_iff, ← neg_eq_zero, discr_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun v _ => nn v)]
  refine ⟨fun h e => h _ (Finset.mem_univ _), fun h v _ => ?_⟩
  obtain ⟨e,rfl⟩ := padRes_surjective K p v
  exact h e

end Ram
end

/- Relative inertia orbits and the tower formula. -/

section
namespace Ram
open NumberField IntermediateField

variable {p : Nat.Primes} {K L : Amb} {e : Pad p} (h : stab L e ≤ stab K e)

open scoped Classical

def restrict (_h : stab L e ≤ stab K e) (a : Orbit L e) : Orbit K e :=
  mk K a.out

lemma restrict_mk (g : inertia e) : restrict h (mk L g) = mk K g :=
  mk_eq.mpr (h (mk_eq.mp (mk_out (mk L g))))

lemma restrict_one : restrict h 1 = 1 := restrict_mk h 1

lemma restrict_smul (g : inertia e) (b : Orbit L e) :
    restrict h (g • b) = g • restrict h b := by
  rw [← mk_out b, smul_mk, restrict_mk, restrict_mk, smul_mk]

def rel (L K : Amb) (e : Pad p) : ℕ :=
  (stab L e).relIndex (stab K e)

include h in
lemma rel_mul : rel L K e * idx K e = idx L e :=
  Subgroup.relIndex_mul_index h

variable [NumberField L]

include h in
lemma rel_pos : 0 < rel L K e :=
  Nat.pos_of_ne_zero (left_ne_zero_of_mul ((rel_mul h).trans_ne idx_pos.ne'))

def fiber (h : stab L e ≤ stab K e) (a : Orbit K e) : Finset (Orbit L e) :=
  Finset.univ.filter (fun b => restrict h b = a)

lemma mem_fiber {a : Orbit K e} {b : Orbit L e} :
    b ∈ fiber h a ↔ restrict h b = a := by simp [fiber]

lemma fiber_smul (g : inertia e) (b : Orbit L e) (a : Orbit K e) :
    b ∈ fiber h a ↔ g • b ∈ fiber h (g • a) := by
  rw [mem_fiber, mem_fiber, restrict_smul, smul_left_cancel_iff]

lemma smul_base (g : inertia e) : g • (1 : Orbit K e) = mk K g := by
  rw [← mk_one, smul_mk, mul_one]

variable [NumberField K]

lemma card_fiber (a : Orbit K e) : (fiber h a).card = rel L K e := by
  have hc (b : Orbit K e) : (fiber h b).card = (fiber h 1).card := by
    rw [← mk_out b, ← smul_base]
    exact (Finset.card_bijective _ (MulAction.bijective b.out)
      (fun i => fiber_smul h _ i 1)).symm
  have hsum : ∑ b, (fiber h b).card = idx L e := by
    simpa [fiber, card_orbit] using Finset.sum_card_fiberwise_eq_card_filter
      Finset.univ Finset.univ (restrict h)
  rw [Finset.sum_congr rfl (fun b _ => hc b), Finset.sum_const, Finset.card_univ,
      card_orbit, smul_eq_mul, mul_comm, ← rel_mul h] at hsum
  exact (hc a).trans (mul_right_cancel₀ idx_pos.ne' hsum)

include h in
lemma rad_rel : rad L e ^ rel L K e = rad K e := by
  apply (pow_left_inj₀ (pow_pos rad_pos _).le rad_pos.le (idx_pos (K := K) (e := e)).ne').mp
  rw [← pow_mul, rel_mul h, rad_pow, rad_pow]

open Module in
lemma rel_bound (e : Pad p) (hkl : K ≤ L)
    {n : ℕ} (hn : finrank ℚ L ≤ n * finrank ℚ K) :
    rel L K e ≤ n := by
  have t := Subgroup.relIndex_mul_index (fixer_le.mpr hkl)
  rw [index_fixer, index_fixer] at t
  change ((fixer L).comap (inertia e).subtype).relIndex _ ≤ _
  rw [Subgroup.relIndex_comap]
  exact (Subgroup.relIndex_le_of_le_right (Subgroup.map_comap_le _ (fixer K))
    (left_ne_zero_of_mul (t.trans_ne finrank_pos.ne'))).trans
    (Nat.le_of_mul_le_mul_right (t.trans_le hn) finrank_pos)

end Ram
end

section
namespace Ram
open NumberField IntermediateField

variable {p : Nat.Primes} {K L : Amb} {e : Pad p} (h : stab L e ≤ stab K e)

open scoped Classical

open Polynomial
variable [NumberField L] {x : ℂ}

def relpoly (h : stab L e ≤ stab K e) (x : ℂ) (a : Orbit K e) : ℂ[X] :=
  ∏ b ∈ fiber h a, (X - C (rep b x))

lemma relpoly_monic (x : ℂ) (a : Orbit K e) : (relpoly h x a).Monic :=
  monic_prod_X_sub_C _ _

lemma eval_relpoly (x : ℂ) (a : Orbit K e) (y : ℂ) :
    (relpoly h x a).eval y = ∏ b ∈ fiber h a, (y - rep b x) := by
  simp [relpoly, eval_prod]

lemma relpoly_coeff_move (hx : x ∈ loc L e) (g : inertia e) (i : ℕ) :
    g.val ((relpoly h x 1).coeff i) = (relpoly h x (mk K g)).coeff i := by
  have hm : (relpoly h x 1).map g.val.toRingHom = relpoly h x (mk K g) := by
    unfold relpoly
    rw [Polynomial.map_prod, ← smul_base]
    refine Finset.prod_bijective _ (MulAction.bijective g) (fun b => fiber_smul h _ b 1)
      (fun b _ => ?_)
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, rep_smul _ _ hx]
    rfl
  rw [← hm, coeff_map]
  rfl

lemma relpoly_coeff_mem (hx : x ∈ loc L e) (i : ℕ) :
    (relpoly h x 1).coeff i ∈ loc K e :=
  mem_loc.mpr fun g hg => by rw [relpoly_coeff_move h hx, mk_eq_one.mpr hg]

lemma relpoly_integral (hx : Uniform L e x) (i : ℕ) :
    ‖e ((relpoly h x 1).coeff i)‖ ≤ 1 := by
  let f := e.symm.toRingHom.comp (algebraMap (cpInt p) (Cp p))
  have he (y : ℂ) : y ∈ Set.range f ↔ ‖e y‖ ≤ 1 := by
    refine ⟨?_, fun hy => ⟨⟨e y,hy⟩,e.symm_apply_apply y⟩⟩
    rintro ⟨z,rfl⟩
    change ‖e (e.symm _)‖ ≤ 1
    rw [e.apply_symm_apply]
    exact z.property
  have hr : relpoly h x 1 ∈ liftsRing f := by
    refine prod_mem fun b _ => (liftsRing f).sub_mem (X_mem_lifts f) (C'_mem_lifts ((he _).mpr ?_))
    rw [rep_norm b hx.mem, hx.norm]
    exact rad_lt.le
  exact (he _).mp ((lifts_iff_coeff_lifts _).mp hr i)

variable [NumberField K]

lemma relpoly_natDegree (x : ℂ) (a : Orbit K e) : (relpoly h x a).natDegree = rel L K e :=
  (natDegree_finsetProd_X_sub_C_eq_card ..).trans (card_fiber h a)

lemma relpoly_uniform (hx : Uniform L e x) :
    Uniform K e ((relpoly h x 1).coeff 0) := by
  refine ⟨relpoly_coeff_mem h hx.mem _, ?_⟩
  rw [coeff_zero_eq_eval_zero, eval_relpoly, map_prod, norm_prod, ← rad_rel h, ← card_fiber h 1,
    ← Finset.prod_const]
  exact Finset.prod_congr rfl (fun b _ => by rw [zero_sub, map_neg, norm_neg, rep_norm b hx.mem,
    hx.norm])

lemma eval_relpoly_norm (hx : Uniform L e x) {a : Orbit K e} (ha : a ≠ 1) :
    ‖e ((relpoly h x a).eval x)‖ = sep (padRes K e) (emb a) := by
  have u := relpoly_uniform h hx
  have sep := u.sep a 1
  rw [Ram.sep_symm, emb_one, rep_one u.mem] at sep
  rw [sep]
  have hz : (relpoly h x 1).eval x = 0 := by
    rw [eval_relpoly]
    exact Finset.prod_eq_zero ((mem_fiber h).mpr (restrict_one h))
      (by rw [rep_one hx.mem, sub_self])
  let R := relpoly h x a - relpoly h x 1
  let f i := e (R.coeff i * x ^ i)
  have hf i :
      ‖f i‖ =
        ‖e (rep a ((relpoly h x 1).coeff i)) - e ((relpoly h x 1).coeff i)‖ * rad L e ^ i := by
    have hh := relpoly_coeff_move h hx.mem a.out i
    rw [mk_out] at hh
    dsimp only [f,R]
    rw [coeff_sub, map_mul, map_pow, ← hh, map_sub, norm_mul, norm_pow, hx.norm]
    rfl
  have h0 := hf 0
  rw [pow_zero, mul_one] at h0
  have hp : 0 < ‖f 0‖ := by
    rw [h0, norm_sub_rev]
    exact u.sep_pos ha
  have hm : (relpoly h x a).eval x = R.eval x := by rw [eval_sub, hz, sub_zero]
  rw [hm, eval_eq_sum_range, map_sum, ← h0]
  refine cp_sum_dominant (f := f) (Finset.mem_range.mpr (Nat.succ_pos _)) hp (fun i _ hi => ?_)
  rw [hf]
  apply lt_of_le_of_lt _ (mul_lt_of_lt_one_right hp (pow_lt_one₀ (rad_pos (K := L) (e := e)).le rad_lt hi))
  apply mul_le_mul_of_nonneg_right _ (pow_pos rad_pos i).le
  rw [h0]
  have hs := u.distance_le (relpoly_coeff_mem h hx.mem i) (relpoly_integral h hx i) a 1
  rwa [rep_one u.mem, rep_one (relpoly_coeff_mem h hx.mem i)] at hs

open Real

lemma sum_cost_fiber {a : Orbit K e} (ha : a ≠ 1) :
    ∑ b ∈ fiber h a, cost b = cost a := by
  obtain ⟨x,hx⟩ := exists_uniform L e
  rw [show cost a = -log (sep (padRes K e) (emb a)) from rfl, ← eval_relpoly_norm h hx ha,
    eval_relpoly, map_prod, norm_prod, log_prod, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl (fun b _ => by rw [map_sub, hx.cost])
  · intro b hb
    rw [map_sub]
    exact (hx.sep_pos (fun he => ha (by rw [← (mem_fiber h).mp hb, he, restrict_one]))).ne'

lemma localDiff_filter :
    localDiff K e = ∑ b with restrict h b ≠ 1, cost b := by
  have H := Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.univ.erase 1)
    (restrict h) cost
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at H
  rw [diff_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1), cost_one, zero_add, ← H]
  exact Finset.sum_congr rfl fun _ ha => (sum_cost_fiber h (Finset.ne_of_mem_erase ha)).symm

lemma localDiff_tower :
    localDiff L e = localDiff K e + ∑ b ∈ fiber h 1, cost b := by
  rw [localDiff_filter h, diff_eq, add_comm]
  exact (Finset.sum_filter_add_sum_filter_not ..).symm

include h in
lemma localDiff_mono : localDiff K e ≤ localDiff L e := by
  rw [localDiff_tower h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => cost_nonneg _))

end Ram
end

/- Bound the relative different by the derivative at a uniformizer. -/

section
namespace Ram
open NumberField IntermediateField

variable {p : Nat.Primes} {K L : Amb} {e : Pad p} (h : stab L e ≤ stab K e)

open scoped Classical

open Polynomial Real
variable [NumberField L] {x : ℂ}

lemma relative_log (hx : Uniform L e x) :
    ∑ b ∈ fiber h 1, cost b = -log ‖e ((derivative (relpoly h x 1)).eval x)‖ := by
  have hm : 1 ∈ fiber h 1 := (mem_fiber h).mpr (restrict_one h)
  rw [← Finset.add_sum_erase _ _ hm, cost_one, zero_add]
  unfold relpoly
  rw [← Finset.mul_prod_erase _ _ hm, rep_one hx.mem, derivative_mul]
  simp only [derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_C, eval_X,
    sub_self, zero_mul, add_zero, eval_prod]
  rw [map_prod, norm_prod, log_prod, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl (fun b _ => by rw [map_sub, hx.cost])
  · intro b hb
    rw [map_sub]
    exact (hx.sep_pos (Finset.ne_of_mem_erase hb)).ne'

variable [NumberField K]

lemma derivative_le (hx : Uniform L e x) :
    ‖(rel L K e : Cp p)‖ * (p.val : ℝ)⁻¹ ≤ ‖e ((derivative (relpoly h x 1)).eval x)‖ := by
  let i := rel L K e - 1
  have hi : i < rel L K e := Nat.sub_lt (rel_pos h) (by simp)
  have dn := relpoly_natDegree h x 1
  let P := derivative (relpoly h x 1)
  have top : P.coeff i = rel L K e := by
    have hh : i + 1 = (relpoly h x 1).natDegree := dn.symm ▸ Nat.sub_add_cancel (rel_pos h)
    rw [coeff_derivative, ← Nat.cast_succ, hh, (relpoly_monic ..).coeff_natDegree, one_mul]
    exact congrArg Nat.cast (hh.trans dn)
  have hp : (p.val : ℝ)⁻¹ ≤ ‖e x‖ ^ i := by
    rw [← rad_pow (K := L) (e := e), hx.norm]
    apply pow_le_pow_of_le_one rad_pos.le rad_lt.le
    rw [← rel_mul h]
    exact hi.le.trans (Nat.le_mul_of_pos_right _ idx_pos)
  refine le_trans ?_ (term_le (loc K e) (P := P) (rad_pos.trans_eq hx.norm.symm)
    (hx.norm.trans_lt rad_lt)
    (fun y hy hlt => (le_rad hy hlt).trans_eq (by rw [hx.norm, rad_rel h]))
    ?_ ?_ hi)
  · rw [top, map_natCast]
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  · intro j
    rw [coeff_derivative, ← Nat.cast_succ]
    exact mul_mem (relpoly_coeff_mem h hx.mem _) (IntermediateField.natCast_mem _ _)
  · exact (natDegree_derivative_lt (dn.trans_ne (rel_pos h).ne')).trans_eq dn

include h in
lemma extension_rel :
    localDiff L e ≤ localDiff K e + log p.val - log ‖(rel L K e : Cp p)‖ := by
  obtain ⟨x,hx⟩ := exists_uniform L e
  have pos : 0 < ‖(rel L K e : Cp p)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (rel_pos h).ne')
  have H := log_le_log (mul_pos pos (invp_pos _)) (derivative_le h hx)
  rw [log_mul pos.ne' (invp_pos _).ne', log_inv] at H
  rw [localDiff_tower h, relative_log h hx]
  linarith

open Module in
lemma extension (e : Pad p) (h : K ≤ L)
    {n : ℕ} (hn : finrank ℚ L ≤ n * finrank ℚ K) :
    localDiff L e ≤ localDiff K e + log p.val + log n := by
  refine (extension_rel (e := e) (stab_anti h)).trans ?_
  rw [sub_eq_add_neg]
  gcongr
  have pos := rel_pos (e := e) (stab_anti h)
  have t := PadTrace.nat_log_sum pos.ne' {p}
  rw [Finset.sum_singleton] at t
  exact t.trans (log_le_log (Nat.cast_pos.mpr pos) (by exact_mod_cast rel_bound e h hn))

end Ram
end

section
namespace Ram
open NumberField IntermediateField

variable {p : Nat.Primes} {L : Amb} [NumberField L] {e : Pad p}

open Real
open scoped Classical

lemma cost_smul (g : inertia e) (b : Orbit L e)
    (h : mk L g ≠ 1) (h' : g • b ≠ 1) (max : cost b ≤ cost (mk L g)) :
    cost b ≤ cost (g • b) := by
  rcases eq_or_ne b 1 with hb|hb
  · rw [hb, cost_one]; exact cost_nonneg _
  obtain ⟨x,hx⟩ := exists_uniform L e
  rw [hx.cost, hx.cost, neg_le_neg_iff, log_le_log_iff (hx.sep_pos h) (hx.sep_pos hb),
    rep_mk _ hx.mem] at max
  rw [hx.cost, hx.cost, neg_le_neg_iff, log_le_log_iff (hx.sep_pos h') (hx.sep_pos hb),
    rep_smul _ _ hx.mem]
  rw [← sub_add_sub_cancel (e x) (e (g.val x)) (e _)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le max ?_)
  rw [← map_sub, ← map_sub g.val, (fixes_padQ_of_inertia g.property).pad_norm
    (sub_mem (loc_le hx.mem) (rep_mem b hx.mem)), map_sub]

lemma last_break (h : localDiff L e ≠ 0) :
    ∃ g ∈ inertia e, ¬ Fixes g L ∧
      ∀ (K : Amb) [NumberField K], K ≤ L → ¬ Fixes g K → localDiff L e ≤ 2 * localDiff K e := by
  obtain ⟨a,_,max⟩ := Finset.exists_max_image Finset.univ cost
    (Finset.univ_nonempty (α := Orbit L e))
  let g := a.out
  have ha : mk L g ≠ 1 := by
    rw [mk_out]
    intro hz
    rw [diff_eq] at h
    exact h (Finset.sum_eq_zero fun b hb => (cost_nonneg _).antisymm' (by
      simpa only [hz, cost_one] using max b hb))
  refine ⟨g.val,g.property,fun hf => ha (mk_eq_one.mpr hf), fun K _ hk hn => ?_⟩
  have t := stab_anti (e := e) hk
  have hne : mk K g ≠ 1 := mt mk_eq_one.mp hn
  rw [localDiff_tower t, two_mul]
  gcongr
  rw [localDiff_filter t]
  have hs {b} (hb : b ∈ fiber t 1) : restrict t (g • b) ≠ 1 := by
    rw [restrict_smul, (mem_fiber t).mp hb, smul_base]
    exact hne
  refine (Finset.sum_le_sum fun b hb => cost_smul g b ha
    (fun hz => hs hb (by rw [hz, restrict_one]))
    (by rw [mk_out]; exact max b (Finset.mem_univ _))).trans ?_
  rw [← Finset.sum_image (MulAction.injective g).injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun _ hb =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs hb⟩) (fun _ _ _ => cost_nonneg _)

lemma localDiff_sup (K L : Amb) [NumberField K] [NumberField L] (e : Pad p) :
    localDiff (K ⊔ L) e ≤ localDiff K e + localDiff L e := by
  have l := stab_anti (e := e) (le_sup_left (a := K) (b := L))
  have r := stab_anti (e := e) (le_sup_right (a := K) (b := L))
  rw [localDiff_tower l, localDiff_filter r]
  gcongr 1
  rw [← Finset.add_sum_erase _ _ ((mem_fiber l).mpr (restrict_one l)), cost_one, zero_add]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ?_⟩) (fun _ _ _ => cost_nonneg _)
  obtain ⟨g,rfl⟩ := mk_surjective b
  rw [restrict_mk]
  rw [Finset.mem_erase, mem_fiber, restrict_mk] at hb
  exact fun he => hb.1 (mk_eq_one.mpr (fixes_sup.mpr ⟨mk_eq_one.mp hb.2, mk_eq_one.mp he⟩))

end Ram
end

/- Transport to normal fields and sum the bounds over the finite places. -/

section
namespace Ram
open NumberField IntermediateField

variable {p : Nat.Primes} {K L : Amb} [NumberField K] [NumberField L]

open scoped BigOperators

lemma localDiffAt_equiv (f : K ≃+* L) (v : FinEmb L p) :
    localDiffAt (v.comp f.toRingHom) = localDiffAt v := by
  let σ : FinEmb L p ≃ FinEmb K p :=
    { toFun := fun w => w.comp f.toRingHom
      invFun := fun w => w.comp f.symm.toRingHom
      left_inv := fun w => RingHom.ext fun _ => congrArg w (f.apply_symm_apply _)
      right_inv := fun w => RingHom.ext fun _ => congrArg w (f.symm_apply_apply _) }
  simp only [localDiffAt, finsum_eq_sum_of_fintype]
  symm
  refine Fintype.sum_equiv σ _ _ (fun w => ?_)
  unfold padContact
  rw [← (RingOfIntegers.mapRingEquiv f).toEquiv.iSup_comp (g := fun x : 𝓞 L => ‖v x - w x‖)]
  rfl

lemma localDiff_map (K : Amb) [NumberField K] (g : AutC) (e : Pad p) :
    localDiff (K.map g.toRingHom.toRatAlgHom) e = localDiff K (g.trans e) :=
  (localDiffAt_equiv (K.equivMap _).toRingEquiv (padRes _ e)).symm

lemma rdLog_equiv {F G : Type} [Field F] [Field G] [NumberField F] [NumberField G]
    (f : F ≃+* G) : rdLog F = rdLog G := by
  let g : F ≃ₐ[ℚ] G := { f with commutes' := by simp }
  rw [rdLog, rdLog, NumberField.discr_eq_discr_of_algEquiv F g, g.toLinearEquiv.finrank_eq]

lemma rdLog_map (K : Amb) [NumberField K] (g : AutC) :
    rdLog (K.map g.toRingHom.toRatAlgHom) = rdLog K :=
  (rdLog_equiv (K.equivMap _).toRingEquiv).symm

lemma localDiff_congr (h : K = L) (e : Pad p) : localDiff K e = localDiff L e := by subst L; rfl

omit [NumberField K] in
lemma map_of_normal [hN : Normal ℚ K] (g : AutC) :
    K.map g.toRingHom.toRatAlgHom = K :=
  (K.fieldRange_val ▸ AlgHom.map_fieldRange K.val _).trans (@AlgHom.fieldRange_of_normal _ _ _ _ _ _ hN _)

lemma localDiff_galois (K : Amb) [NumberField K] [IsGalois ℚ K] (e : Pad p) :
    localDiff K e = diffLog K p := by
  rw [diffLog_avg, ← Fintype.expect_const (ι := FinEmb K p) (localDiff K e)]
  refine Finset.expect_congr rfl (fun w _ => ?_)
  obtain ⟨e',rfl⟩ := padRes_surjective K p w
  let g := e'.trans e.symm
  rw [← localDiff_congr (map_of_normal g) e, localDiff_map, show g.trans e = e' from
    RingEquiv.ext (fun _ => e.apply_symm_apply _)]
  rfl

lemma diffLog_avg_up (p : Nat.Primes) (i : K →+* L) :
    diffLog K p = 𝔼 w : FinEmb L p, localDiffAt (w.comp i) :=
  (diffLog_avg ..).trans (expect_embeddings_restrict ..).symm

lemma diffLog_sup (K L : Amb) [NumberField K] [NumberField L] (p : Nat.Primes) :
    diffLog ↥(K ⊔ L) p ≤ diffLog K p + diffLog L p := by
  rw [diffLog_avg, diffLog_avg_up (L := K ⊔ L) p (inclusion le_sup_left).toRingHom,
    diffLog_avg_up (L := K ⊔ L) p (inclusion le_sup_right).toRingHom,
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro w _
  obtain ⟨e,rfl⟩ := padRes_surjective _ _ w
  exact localDiff_sup K L e

lemma diffLog_le {c : ℝ} (h : ∀ e : Pad p, localDiff K e ≤ localDiff L e + c) :
    diffLog K p ≤ diffLog L p + c := by
  rw [diffLog_avg_up (L := K ⊔ L) p (inclusion le_sup_left).toRingHom,
    diffLog_avg_up (L := K ⊔ L) p (inclusion le_sup_right).toRingHom,
    ← Fintype.expect_const (ι := FinEmb ↥(K ⊔ L) p) c, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro w _
  obtain ⟨e,rfl⟩ := padRes_surjective _ _ w
  exact h e

lemma rdLog_sup (K L : Amb) [NumberField K] [NumberField L] :
    rdLog ↥(K ⊔ L) ≤ rdLog K + rdLog L := by
  obtain ⟨s,hs⟩ := out_finset ((cofinite_unram ↥(K ⊔ L)).and
    ((cofinite_unram K).and (cofinite_unram L)))
  rw [rdLog_sum s (fun p hp => (hs p hp).1), rdLog_sum s (fun p hp => (hs p hp).2.1),
    rdLog_sum s (fun p hp => (hs p hp).2.2), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun p _ => diffLog_sup ..)

lemma rdLog_le (S : Finset Nat.Primes) (c : Nat.Primes → ℝ)
    (hin : ∀ p ∈ S, ∀ e : Pad p, localDiff L e ≤ localDiff K e + c p)
    (hout : ∀ p ∉ S, ∀ e : Pad p, localDiff L e ≤ localDiff K e) :
    rdLog L ≤ rdLog K + ∑ p ∈ S, c p := by
  obtain ⟨s,hs⟩ := out_finset ((cofinite_unram L).and (cofinite_unram K))
  classical
  have h (p) (hp : p ∉ s ∪ S) := hs p (fun h => hp (Finset.mem_union_left _ h))
  rw [rdLog_sum _ (fun p hp => (h p hp).1), rdLog_sum _ (fun p hp => (h p hp).2)]
  have hh : ∑ p ∈ s ∪ S, (if p ∈ S then c p else 0) = ∑ p ∈ S, c p := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_right]
  rw [← hh, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun p _ => diffLog_le (fun e => ?_))
  split
  · exact hin p ‹_› e
  · rw [add_zero]; exact hout p ‹_› e

end Ram

theorem pads : Pads where
  uniformizer K _ _ e := by
    obtain ⟨x,hx⟩ := Ram.exists_uniform K e
    exact ⟨x, Ram.rad_pos.trans_eq hx.norm.symm, hx.norm.trans_lt Ram.rad_lt,
      fun y hy => (Ram.le_rad (Ram.le_loc y.property) hy).trans_eq hx.norm.symm⟩
  residue := Ram.residue
  localDiff_nonneg _ _ _ _ := Ram.diff_nonneg ..
  localDiff_le h := Ram.localDiff_mono (fun g => h _ g.property)
  localDiff_eq := Ram.diff_zero_iff
  localDiff_sup _ _ _ _ _ _ := Ram.localDiff_sup ..
  localDiff_extension := Ram.extension
  localDiff_map _ _ _ _ _ := Ram.localDiff_map ..
  localDiff_galois _ _ _ _ _ := Ram.localDiff_galois ..
  unram_iff := Ram.unram_iff
  rdLog_sup := Ram.rdLog_sup
  rdLog_le := Ram.rdLog_le
  rdLog_map := Ram.rdLog_map
end

end Conjectures.Bsd.ShaSeedMainMega
end

theorem Conjectures.Bsd.ClosureShaPadsTheory : (Conjectures.Bsd.ShaSeedMainMega.PadsTheory) := by
  exact ⟨Conjectures.Bsd.ShaSeedMainMega.pads⟩
