import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M01PlaceCore
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.GroupTheory.Index
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Algebra.BigOperators.Expect

/-!
Faithful v4.36.0 port of Green.{Galois, Number, Embeddings}, EC.Extend,
Twist.Fixer, and SAV.Twist.{Basic, Field, Ops, Class, Unbounded, Descent}
reusing ShaAvCoarseV1.{Amb, AutC, alg, Fixes, fixer, Pad, padQ, padRes} and
ShaAvCoarseV1.SAV.{Action, GAction, Twist, GAction.Unbounded} directly.

Sources (openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Green/{Galois, Number, Embeddings}.lean
  OAI/NumberTheory/RankCircuits/EC/Extend.lean
  OAI/NumberTheory/ShaFiniteness/Twist/Fixer.lean
  OAI/NumberTheory/ShaAV/Twist/{Basic, Field, Ops, Class, Unbounded, Descent}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Cardinal IntermediateField Module Polynomial

/-! ## EC.Extend -/

private lemma dense_le_card {X Y : Type} [MetricSpace Y] {f : X → Y}
    (hf : DenseRange f) (h : #X ≤ 𝔠) : #Y ≤ 𝔠 := by
  choose s hs using show ∀ y, ∃ s : ℕ → X, Filter.Tendsto (f ∘ s) Filter.atTop (nhds y) from by
    intro y
    obtain ⟨t, tin, ht⟩ := mem_closure_iff_seq_limit.mp (hf y)
    choose s hs using tin
    exact ⟨s, by rwa [show f ∘ s = t from funext hs]⟩
  have hi : Function.Injective s :=
    fun y z e => tendsto_nhds_unique (hs y) (e.symm ▸ hs z)
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_arrow, lift_id, lift_id, mk_nat]
  exact (power_le_power_right h).trans continuum_power_aleph0.le

lemma mk_Cp (p : Nat.Primes) [Fact p.val.Prime] : #(Cp p) = 𝔠 := by
  refine le_antisymm (dense_le_card (X := PadicAlgCl p.val)
    UniformSpace.Completion.denseRange_coe ?_)
    (continuum_le_cardinal_of_nontriviallyNormedField _)
  exact (Algebra.IsAlgebraic.cardinalMk_le_max (Padic p.val) _).trans (max_le
    (dense_le_card (Padic.denseRange_ratCast p.val)
      (mk_le_aleph0.trans aleph0_lt_continuum.le)) aleph0_lt_continuum.le)

lemma extend_pair_inj {K L M : Type}
    [CommRing K] [Nontrivial K] [Countable K]
    [Field L] [IsAlgClosed L]
    [Field M] [IsAlgClosed M]
    (i : K →+* L) (j : K →+* M)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hL : #L = 𝔠) (hM : #M = 𝔠) :
    ∃ g : L ≃+* M, ∀ x, g (i x) = j x := by
  letI := i.toAlgebra
  letI := j.toAlgebra
  letI := (faithfulSMul_iff_algebraMap_injective K L).mpr hi
  letI := (faithfulSMul_iff_algebraMap_injective K M).mpr hj
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := by
    apply Cardinal.eq.mp
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ hs mk_le_aleph0 (by rw [hL]; exact aleph0_lt_continuum),
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ ht mk_le_aleph0 (by rw [hM]; exact aleph0_lt_continuum), hL, hM]
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv, fun x => ?_⟩
  have c := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap K _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))

lemma extend_pair {K : Type} [Field K] [Countable K] (i j : K →+* ℂ) :
    ∃ g : ℂ ≃+* ℂ, ∀ x, g (i x) = j x :=
  extend_pair_inj i j i.injective j.injective mk_complex mk_complex

lemma extend_pair_Cp {K : Type} [Field K] [Countable K] {p : Nat.Primes} [Fact p.val.Prime]
    (i : K →+* ℂ) (j : K →+* Cp p) :
    ∃ g : ℂ ≃+* Cp p, ∀ x, g (i x) = j x :=
  extend_pair_inj i j i.injective j.injective mk_complex (mk_Cp p)

/-! ## Green.Galois -/

private lemma extendCore {F R L M : Type}
    [Field F] [CommRing R] [Algebra F R] [Nontrivial R]
    [Field L] [IsAlgClosed L] [Algebra F L]
    [Field M] [IsAlgClosed M] [Algebra F M]
    (h : Algebra.trdeg F R < ℵ₀) (h' : Algebra.trdeg F L = Algebra.trdeg F M)
    (i : R →ₐ[F] L) (j : R →ₐ[F] M) (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ g : L ≃+* M, ∀ x, g (i x) = j x := by
  letI := i.toAlgebra
  letI := j.toAlgebra
  letI := (faithfulSMul_iff_algebraMap_injective R L).mpr hi
  letI := (faithfulSMul_iff_algebraMap_injective R M).mpr hj
  haveI : IsScalarTower F R L := .of_algebraMap_eq fun x => (i.commutes x).symm
  haveI : IsScalarTower F R M := .of_algebraMap_eq fun x => (j.commutes x).symm
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.mp (Cardinal.eq_of_add_eq_add_left
    (by rw [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg, trdeg_add_eq, trdeg_add_eq, h']) h)
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv, fun x => ?_⟩
  have c := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap R _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))

lemma extendAlg {K : Amb} {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (i j : L →ₐ[K] ℂ) :
    ∃ g : AutC, Fixes g K ∧ ∀ x, g (i x) = j x := by
  obtain ⟨g, hg⟩ := extendCore (by rw [trdeg_eq_zero]; exact aleph0_pos) rfl i j i.injective j.injective
  refine ⟨g, fun z hz => ?_, hg⟩
  simpa using hg (algebraMap K _ ⟨z, hz⟩)

lemma extendTrans {K : Amb} {z z' : ℂ} (hz : Transcendental K z) (hz' : Transcendental K z') :
    ∃ g : AutC, Fixes g K ∧ g z = z' := by
  obtain ⟨g, hg⟩ := extendCore (by simp) rfl (aeval z) (aeval z')
    (transcendental_iff_injective.mp hz) (transcendental_iff_injective.mp hz')
  refine ⟨g, fun w hw => ?_, by simpa using hg X⟩
  simpa using hg (C ⟨w, hw⟩)

lemma isAlgebraic_of_finite_orbit {K : Amb} {z : ℂ} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ g : AutC, Fixes g K → g z ∈ s) : IsAlgebraic K z := by
  by_contra hz
  apply Set.infinite_range_of_injective (f := fun n : ℕ => z + n) (by intro m n; simp)
  refine hs.subset ?_
  rintro _ ⟨n, rfl⟩
  change z + n ∈ s
  have hn : IsAlgebraic K (n : ℂ) := mem_algebraicClosure_iff.mp ((algebraicClosure K ℂ).natCast_mem n)
  obtain ⟨g, hg, e⟩ := extendTrans hz (z' := z + n) fun he =>
    hz (by simpa using he.sub hn)
  exact e ▸ h _ hg

lemma mem_iff_fixed {K : Amb} {z : ℂ} :
    z ∈ K ↔ ∀ g : AutC, Fixes g K → g z = z := by
  refine ⟨fun hz _ hg => hg _ hz, fun h => ?_⟩
  letI := adjoin.finiteDimensional (isAlgebraic_of_finite_orbit (Set.finite_singleton z) h).isIntegral
  have e : K⟮z⟯ = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff, ← AlgHom.card _ _ ℂ, Fintype.card_eq_one_iff]
    refine ⟨K⟮z⟯.val, fun j => adjoin_algHom_ext _ ?_⟩
    rintro u (rfl : u = z)
    obtain ⟨g, hg, hj⟩ := extendAlg K⟮u⟯.val j
    exact (hj _).symm.trans (h g hg)
  obtain ⟨x, rfl⟩ := (e ▸ mem_adjoin_simple_self _ _ : z ∈ (⊥ : IntermediateField K ℂ))
  exact x.property

def invariants (s : Set AutC) : Amb :=
  { carrier := {x | ∀ g ∈ s, g x = x}
    zero_mem' := fun _ _ => map_zero _
    one_mem' := fun _ _ => map_one _
    mul_mem' := fun hx hy g hg => by rw [map_mul, hx g hg, hy g hg]
    inv_mem' := fun _ hx g hg => by rw [map_inv₀, hx g hg]
    algebraMap_mem' := fun x g _ => by simp, add_mem' := fun hx hy g hg => by rw [map_add, hx g hg, hy g hg] }

lemma mem_invariants {s : Set AutC} {x} :
    x ∈ invariants s ↔ ∀ g ∈ s, g x = x := Iff.rfl

lemma fixes_iff_le {K : Amb} {g : AutC} : Fixes g K ↔ K ≤ invariants {g} := by
  simp [Fixes, SetLike.le_def, mem_invariants]

lemma fixes_bot (g : AutC) : Fixes g ⊥ := fixes_iff_le.mpr bot_le

lemma fixes_sup {K L : Amb} {g : AutC} : Fixes g (K ⊔ L) ↔ Fixes g K ∧ Fixes g L := by
  simp [fixes_iff_le]

lemma fixes_adjoin {g : AutC} {s : Set ℂ} :
    Fixes g (adjoin ℚ s) ↔ ∀ x ∈ s, g x = x := by
  simp [fixes_iff_le, adjoin_le_iff, Set.subset_def, mem_invariants]

lemma Fixes.mono {K L : Amb} {g : AutC} (hg : Fixes g L) (e : K ≤ L) : Fixes g K :=
  fun x hx => hg x (e hx)

lemma Fixes.sup {K L : Amb} {g : AutC} (hg : Fixes g K) (hg' : Fixes g L) : Fixes g (K ⊔ L) :=
  fixes_sup.mpr ⟨hg, hg'⟩

lemma Fixes.one (K : Amb) : Fixes 1 K := fun _ _ => rfl

lemma Fixes.mul {K : Amb} {g h : AutC} (hg : Fixes g K) (hh : Fixes h K) : Fixes (g * h) K :=
  fun x hx => (congrArg g (hh x hx)).trans (hg x hx)

lemma Fixes.inv {K : Amb} {g : AutC} (hg : Fixes g K) : Fixes g⁻¹ K :=
  fun x hx => g.injective ((g.apply_symm_apply x).trans (hg x hx).symm)

lemma map_mem_alg (g : AutC) {x} : g x ∈ alg ↔ x ∈ alg :=
  map_mem_algebraicClosure_iff g.toRingHom.toRatAlgHom

/-! ## Green.Number -/

lemma numberField_bot : NumberField (⊥ : Amb) := NumberField.of_module_finite ℚ _

lemma numberField_sup (K L : Amb) [NumberField K] [NumberField L] : NumberField ↥(K ⊔ L) :=
  NumberField.of_module_finite ℚ _

lemma numberField_map (K : Amb) [NumberField K] (f : ℂ →ₐ[ℚ] ℂ) : NumberField (K.map f) :=
  NumberField.of_module_finite ℚ _

lemma numberField_iSup {ι : Type*} [Finite ι] (K : ι → Amb) [∀ i, NumberField (K i)] :
    NumberField ↥(⨆ i, K i) :=
  NumberField.of_module_finite ℚ _

lemma numberField_mono {K L : Amb} [NumberField L] (h : K ≤ L) : NumberField K :=
  haveI : FiniteDimensional ℚ K :=
    FiniteDimensional.of_injective (inclusion h).toLinearMap (inclusion h).injective
  NumberField.of_module_finite ℚ _

lemma numberField_adjoin {s : Set ℂ} (hs : s.Finite) (h : ∀ x ∈ s, x ∈ alg) :
    NumberField (adjoin ℚ s) :=
  letI : Finite s := hs
  haveI : FiniteDimensional ℚ (adjoin ℚ s) :=
    finiteDimensional_adjoin (fun x hx => (mem_algebraicClosure_iff.mp (h x hx)).isIntegral)
  NumberField.of_module_finite ℚ _

lemma exists_numberField {x} (hx : x ∈ alg) : ∃ K : Amb, NumberField K ∧ x ∈ K :=
  ⟨_, numberField_adjoin (Set.finite_singleton x) (by simpa), mem_adjoin_simple_self _ _⟩

lemma le_alg (K : Amb) [NumberField K] : K ≤ alg :=
  le_algebraicClosure _ _ K

lemma mem_alg_of_finite_orbit {x} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ g : AutC, Fixes g alg → g x ∈ s) : x ∈ alg := by
  have ha := isAlgebraic_of_finite_orbit hs h
  apply mem_algebraicClosure_iff.mpr
  by_contra h'
  exact Transcendental.algebraicClosure h' ha

/-! ## Twist.Fixer -/

lemma index_of_surjective {G X : Type*} [Group G] (H : Subgroup G) (f : G → X)
    (hf : Function.Surjective f) (he : ∀ g h, f g = f h ↔ g⁻¹ * h ∈ H) :
    H.index = Nat.card X := by
  let F : G ⧸ H → X := Quotient.lift f fun g h e =>
    (he g h).mpr (QuotientGroup.eq.mp (Quotient.sound e))
  have bi : Function.Bijective F := by
    constructor
    · intro g h
      induction g, h using Quotient.inductionOn₂ with
      | _ g h => exact fun e => QuotientGroup.eq.mpr ((he g h).mp e)
    · intro x
      obtain ⟨g, rfl⟩ := hf x
      exact ⟨↑g, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective _ bi)

lemma index_range {G X : Type*} [Group G] (H : Subgroup G) (f : G → X)
    (he : ∀ g h, f g = f h ↔ g⁻¹ * h ∈ H) :
    H.index = Nat.card (Set.range f) :=
  index_of_surjective H (Set.rangeFactorization f) Set.rangeFactorization_surjective
    fun g h => Subtype.ext_iff.trans (he g h)

lemma mem_fixer {K : Amb} {g : AutC} : g ∈ fixer K ↔ Fixes g K := Iff.rfl

lemma fixer_le {K L : Amb} : fixer K ≤ fixer L ↔ L ≤ K :=
  ⟨fun h _ hx => mem_iff_fixed.mpr fun g hg => h (show g ∈ fixer K from hg) _ hx,
   fun h _ hg => Fixes.mono hg h⟩

lemma fixer_sup (K L : Amb) : fixer (K ⊔ L) = fixer K ⊓ fixer L :=
  Subgroup.ext fun _ => fixes_sup

lemma mem_fixer_iff {K : Amb} {g h : AutC} : g⁻¹ * h ∈ fixer K ↔ ∀ x ∈ K, g x = h x := by
  change (∀ x ∈ K, g.symm (h x) = x) ↔ _
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [← g.injective.eq_iff, g.apply_symm_apply, eq_comm]

def embC (K : Amb) (g : AutC) : K →ₐ[ℚ] ℂ :=
  g.toRingHom.toRatAlgHom.comp K.val

lemma embC_eq {K : Amb} {g h : AutC} : embC K g = embC K h ↔ g⁻¹ * h ∈ fixer K := by
  rw [mem_fixer_iff, DFunLike.ext_iff]
  simp only [embC, AlgHom.comp_apply, Subtype.forall]
  rfl

theorem countable_alg (F : Type) [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] :
    Countable F :=
  mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ F).trans
    (max_le mk_le_aleph0 le_rfl))

lemma embC_surjective (K : Amb) [Algebra.IsAlgebraic ℚ K] : Function.Surjective (embC K) :=
  fun j => by
    haveI := countable_alg K
    obtain ⟨g, hg⟩ := extend_pair K.val.toRingHom j.toRingHom
    exact ⟨g, DFunLike.ext _ _ hg⟩

lemma index_fixer (K : Amb) [NumberField K] : (fixer K).index = finrank ℚ K := by
  rw [index_of_surjective _ _ (embC_surjective K) (fun _ _ => embC_eq),
    Nat.card_eq_fintype_card, AlgHom.card]

def rootsPoly (S : Finset ℂ) : ℂ[X] := ∏ x ∈ S, (X - C x)

lemma eval_rootsPoly (S : Finset ℂ) (z : ℂ) :
    (rootsPoly S).eval z = ∏ x ∈ S, (z - x) := by
  simp [rootsPoly, eval_prod]

lemma eval_rootsPoly_eq_zero (S : Finset ℂ) (z : ℂ) :
    (rootsPoly S).eval z = 0 ↔ z ∈ S := by
  simp [eval_rootsPoly, Finset.prod_eq_zero_iff, sub_eq_zero]

lemma map_rootsPoly {S T : Finset ℂ} {g : AutC} (h : ∀ z, z ∈ S ↔ g z ∈ T) :
    (rootsPoly S).map g.toRingHom = rootsPoly T := by
  unfold rootsPoly
  rw [Polynomial.map_prod]
  refine Finset.prod_nbij' g g.symm (fun z => (h z).mp)
    (fun z hz => (h _).mpr (by rwa [g.apply_symm_apply]))
    (fun _ _ => g.symm_apply_apply _) (fun _ _ => g.apply_symm_apply _)
    (fun z _ => by simp)

lemma rootsPoly_coeff_mem (H : Subgroup AutC) (S : Finset ℂ)
    (hs : ∀ g ∈ H, ∀ z ∈ S, g z ∈ S) (i : ℕ) :
    (rootsPoly S).coeff i ∈ invariants H := by
  intro g hg
  have e : (rootsPoly S).map g.toRingHom = rootsPoly S := by
    apply map_rootsPoly
    intro z
    refine ⟨hs g hg z, fun hz => ?_⟩
    exact g.symm_apply_apply z ▸ hs g⁻¹ (H.inv_mem hg) _ hz
  simpa [coeff_map] using congrArg (fun P => P.coeff i) e

lemma le_fixer_invariants (H : Subgroup AutC) : H ≤ fixer (invariants H) :=
  fun _ hg _ hz => hz _ hg

lemma invariants_le {K : Amb} {H : Subgroup AutC} (h : fixer K ≤ H) : invariants H ≤ K :=
  fixer_le.mp (h.trans (le_fixer_invariants H))

lemma fixer_invariants (H : Subgroup AutC) (K : Amb) [NumberField K]
    (h : fixer K ≤ H) : fixer (invariants H) = H := by
  classical
  refine le_antisymm (fun g hg => ?_) (le_fixer_invariants H)
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ K
  let x : ℂ := pb.gen
  let s := {y | ∃ τ ∈ H, τ x = y}
  have hs : s.Finite := by
    apply (Set.finite_range (fun f : K →ₐ[ℚ] ℂ => f pb.gen)).subset
    rintro _ ⟨τ, _, rfl⟩
    exact ⟨embC K τ, rfl⟩
  let S := hs.toFinset
  have hc : ∀ τ ∈ H, ∀ z ∈ S, τ z ∈ S := by
    intro τ hτ z hz
    obtain ⟨σ, hσ, rfl⟩ := hs.mem_toFinset.mp hz
    exact hs.mem_toFinset.mpr ⟨τ * σ, H.mul_mem hτ hσ, rfl⟩
  have e : (rootsPoly S).map g.toRingHom = rootsPoly S := by
    ext i
    rw [coeff_map]
    exact hg _ (rootsPoly_coeff_mem H S hc i)
  have hx : g.toRingHom x ∈ S := by
    rw [← eval_rootsPoly_eq_zero, ← e, eval_map_apply, map_eq_zero, eval_rootsPoly_eq_zero]
    exact hs.mem_toFinset.mpr ⟨1, H.one_mem, rfl⟩
  obtain ⟨τ, hτ, eq⟩ := hs.mem_toFinset.mp hx
  have efg : embC K τ = embC K g := pb.algHom_ext eq
  exact (mul_inv_cancel_left τ g) ▸ H.mul_mem hτ (h (embC_eq.mp efg))

lemma padRes_surjective (K : Amb) [Algebra.IsAlgebraic ℚ K] (p : Nat.Primes) :
    Function.Surjective (padRes (p := p) K) :=
  fun v => by
    haveI : Fact p.val.Prime := ⟨p.property⟩
    haveI := countable_alg K
    obtain ⟨e, h⟩ := extend_pair_Cp K.val.toRingHom v
    exact ⟨e, DFunLike.ext _ _ h⟩

/-! ## SAV.Twist.{Basic, Field, Ops, Class, Unbounded, Descent} -/

def incl {F K : Amb} (h : F ≤ K) : fixer K →* fixer F :=
  Subgroup.inclusion (fixer_le.mpr h)

lemma incl_val {F K : Amb} (h : F ≤ K) (g : fixer K) : (incl h g).val = g.val := rfl

section TwistBasic

variable {F K L : Amb} {X Y Z : Type*} {x y : X}

def actionRest (A : Action F X) (h : F ≤ K) : Action K X where
  act g := A.act ⟨g.val, fixer_le.mpr h g.property⟩
  act_one := A.act_one
  act_mul g i := A.act_mul ⟨_, fixer_le.mpr h g.property⟩ ⟨_, fixer_le.mpr h i.property⟩

lemma act_inv_act (A : Action F X) (g : fixer F) (x : X) : A.act g⁻¹ (A.act g x) = x := by
  rw [← A.act_mul, inv_mul_cancel, A.act_one]

lemma act_act_inv (A : Action F X) (g : fixer F) (x : X) : A.act g (A.act g⁻¹ x) = x := by
  rw [← A.act_mul, mul_inv_cancel, A.act_one]

lemma act_injective (A : Action F X) (g : fixer F) : Function.Injective (A.act g) :=
  Function.LeftInverse.injective (act_inv_act A g)

lemma defined_mono {A : Action F X} (hx : A.Defined K x) (h : K ≤ L) : A.Defined L x :=
  fun g hg => hx g (Fixes.mono hg h)

lemma defined_act_congr {A : Action F X} (hx : A.Defined K x) {g g' : fixer F}
    (h : ∀ z ∈ K, g.val z = g'.val z) : A.act g x = A.act g' x := by
  apply act_injective A g⁻¹
  rw [act_inv_act, ← A.act_mul]
  exact (hx (g⁻¹ * g') (mem_fixer_iff.mpr h)).symm

lemma defined_act {A : Action F X} (hx : A.Defined K x) (g : fixer F) :
    A.Defined (K.map g.val.toRingHom.toRatAlgHom) (A.act g x) :=
  fun _ h => by
    rw [← A.act_mul]
    exact defined_act_congr hx fun z hz => h _ ⟨z, hz, rfl⟩

lemma defined_smooth {A : Action F X} [NumberField K] (hx : A.Defined K x) : A.Smooth x :=
  ⟨K, inferInstance, hx⟩

lemma smooth_act {A : Action F X} (hx : A.Smooth x) (g : fixer F) : A.Smooth (A.act g x) := by
  obtain ⟨K, hK, h⟩ := hx
  haveI := hK
  haveI := numberField_map K g.val.toRingHom.toRatAlgHom
  exact defined_smooth (defined_act h g)

lemma smooth_alg {A : Action F X} (hx : A.Smooth x) : A.Defined alg x := by
  obtain ⟨K, hK, h⟩ := hx
  haveI := hK
  exact defined_mono h (le_alg K)

lemma defined_rest {A : Action F X} (hx : A.Defined L x) (h : F ≤ K) :
    (actionRest A h).Defined L x :=
  fun g hg => hx (incl h g) hg

lemma smooth_rest {A : Action F X} (hx : A.Smooth x) (h : F ≤ K) :
    (actionRest A h).Smooth x := by
  obtain ⟨_, hL, h'⟩ := hx
  haveI := hL
  exact defined_smooth (defined_rest h' h)

lemma defined_rest_iff {A : Action F X} (h : F ≤ K) :
    (actionRest A h).Defined L x ↔ A.Defined (K ⊔ L) x :=
  ⟨fun hx g hg => hx ⟨g.val, (fixes_sup.mp hg).1⟩ (fixes_sup.mp hg).2,
   fun hx g hg => hx (incl h g) (fixes_sup.mpr ⟨g.property, hg⟩)⟩

lemma orbit_defined_factor {A : Action F X} (hx : A.Defined L x) :
    ∃ f : (L →ₐ[ℚ] ℂ) → X, (∀ g : fixer F, Fixes g.val K → ∃ j, f j = A.act g x) := by
  haveI : Nonempty X := ⟨x⟩
  have h : Function.FactorsThrough (fun g : fixer F => A.act g x) (fun g => embC L g.val) :=
    fun _ _ he => defined_act_congr hx (mem_fixer_iff.mp (embC_eq.mp he))
  obtain ⟨f, he⟩ := (Function.factorsThrough_iff _).mp h
  exact ⟨f, fun g _ => ⟨_, (congrFun he g).symm⟩⟩

lemma smooth_finite_orbit {A : Action F X} (hx : A.Smooth x) (K : Amb) :
    {y | ∃ g : fixer F, Fixes g.val K ∧ A.act g x = y}.Finite := by
  obtain ⟨L, _, hx⟩ := hx
  obtain ⟨f, hf⟩ := orbit_defined_factor (K := K) hx
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  exact hf g hg

lemma gact_zero [AddCommGroup X] (A : GAction F X) (g : fixer F) : A.act g 0 = 0 :=
  (A.actHom g).map_zero

lemma gact_neg [AddCommGroup X] (A : GAction F X) (g : fixer F) (x : X) :
    A.act g (-x) = -A.act g x := (A.actHom g).map_neg _

lemma gact_sub [AddCommGroup X] (A : GAction F X) (g : fixer F) (x y : X) :
    A.act g (x - y) = A.act g x - A.act g y := (A.actHom g).map_sub _ _

lemma gact_nsmul [AddCommGroup X] (A : GAction F X) (g : fixer F) (n : ℕ) (x : X) :
    A.act g (n • x) = n • A.act g x := map_nsmul (A.actHom g) _ _

lemma gact_zsmul [AddCommGroup X] (A : GAction F X) (g : fixer F) (n : ℤ) (x : X) :
    A.act g (n • x) = n • A.act g x := map_zsmul (A.actHom g) _ _

lemma gact_defined_zero [AddCommGroup X] (A : GAction F X) (K : Amb) : A.Defined K 0 :=
  fun g _ => gact_zero A g

lemma gact_smooth_zero [AddCommGroup X] (A : GAction F X) : A.Smooth 0 :=
  haveI := numberField_bot
  defined_smooth (gact_defined_zero A ⊥)

def gactionRest [AddCommGroup X] (A : GAction F X) (h : F ≤ K) : GAction K X where
  toAction := actionRest A.toAction h
  act_add _ := A.act_add _

lemma twist_act_apply [AddCommGroup X] {A : GAction F X} (T : Twist A) (g : fixer F) (x : X) :
    T.act g x = T.coc g + A.act g x := by
  simpa only [zero_add, Twist.coc] using T.act_add_auto g 0 x

lemma twist_coc_mul [AddCommGroup X] {A : GAction F X} (T : Twist A) (g h : fixer F) :
    T.coc (g * h) = T.coc g + A.act g (T.coc h) :=
  (T.act_mul g h 0).trans (twist_act_apply T g _)

lemma twist_sub_act [AddCommGroup X] {A : GAction F X} (T : Twist A) (g : fixer F) (x y : X) :
    T.act g x - T.act g y = A.act g (x - y) := by
  rw [twist_act_apply, twist_act_apply, gact_sub]; abel

lemma twist_defined_iff [AddCommGroup X] {A : GAction F X} (T : Twist A) (h : T.Defined K 0) :
    T.Defined K x ↔ A.Defined K x :=
  forall_congr' fun g => forall_congr' fun hg => by
    rw [twist_act_apply, show T.coc g = 0 from h g hg, zero_add]

lemma twist_smooth_iff [AddCommGroup X] {A : GAction F X} (T : Twist A) :
    T.Smooth x ↔ A.Smooth x := by
  obtain ⟨K, hK, h⟩ := T.smooth_zero
  haveI := hK
  constructor
  · rintro ⟨L, hL, hx⟩
    haveI := hL
    haveI := numberField_sup K L
    exact defined_smooth ((twist_defined_iff T (defined_mono h le_sup_left)).mp
      (defined_mono hx le_sup_right))
  · rintro ⟨L, hL, hx⟩
    haveI := hL
    haveI := numberField_sup K L
    exact defined_smooth ((twist_defined_iff T (defined_mono h le_sup_left)).mpr
      (defined_mono hx le_sup_right))

lemma twist_coc_smooth [AddCommGroup X] {A : GAction F X} (T : Twist A) (g : fixer F) :
    A.Smooth (T.coc g) :=
  (twist_smooth_iff T).mp (smooth_act T.smooth_zero g)

lemma twist_defined_add_auto [AddCommGroup X] {A : GAction F X} {T : Twist A}
    (hx : T.Defined K x) (hy : A.Defined K y) : T.Defined K (x + y) :=
  fun g hg => by rw [T.act_add_auto, hx g hg, hy g hg]

lemma twist_defined_sub_twist [AddCommGroup X] {A : GAction F X} {T : Twist A}
    (hx : T.Defined K x) (hy : T.Defined K y) : A.Defined K (x - y) :=
  fun g hg => by rw [← twist_sub_act T, hx g hg, hy g hg]

def twistOfCoc [AddCommGroup X] (A : GAction F X)
    (c : fixer F → X)
    (coc : ∀ g h, c (g * h) = c g + A.act g (c h))
    (smooth : ∃ K : Amb, NumberField K ∧ ∀ g : fixer F, Fixes g.val K → c g = 0)
    (ctr : ∀ {p : Nat.Primes}, Pad p → X)
    (cov : ∀ {p : Nat.Primes} (e e' : Pad p) (g : fixer F),
      (letI : Fact p.val.Prime := ⟨p.property⟩; ∀ z, ‖e' (g.val z)‖ = ‖e z‖) →
      c g + A.act g (ctr e) = ctr e')
    (fix : ∀ {p : Nat.Primes} (e : Pad p) (g : fixer F), Fixes g.val (padQ e) →
      c g + A.act g (ctr e) = ctr e) : Twist A where
  act g x := c g + A.act g x
  act_one x := by
    have hc1 : c 1 = 0 := by
      have h := coc 1 1
      rw [one_mul, A.act_one] at h
      exact add_left_cancel (show c 1 + c 1 = c 1 + 0 by rw [← h, add_zero])
    rw [hc1, zero_add, A.act_one]
  act_mul g h x := by rw [coc, A.act_mul, A.act_add, add_assoc]
  act_add_auto g x y := by rw [A.act_add, add_assoc]
  smooth_zero := by
    obtain ⟨K, hK, h⟩ := smooth
    exact ⟨K, hK, fun g hg => by change c g + _ = _; rw [h g hg, gact_zero A, add_zero]⟩
  ctr := ctr
  cov := cov
  defined_ctr := fix

lemma twistOfCoc_coc [AddCommGroup X] (A : GAction F X) (c coc smooth ctr cov fix) :
    (twistOfCoc A c coc smooth ctr cov fix).coc = c :=
  funext fun g => by change c g + _ = _; rw [gact_zero A, add_zero]

def twistMap [AddCommGroup X] [AddCommGroup Y] {A : GAction F X} (T : Twist A)
    (B : GAction F Y) (f : X →+ Y) (hf : ∀ g x, f (A.act g x) = B.act g (f x)) : Twist B :=
  twistOfCoc B (fun g => f (T.coc g))
    (fun g h => by rw [twist_coc_mul T, map_add, hf])
    (by
      obtain ⟨K, hK, h⟩ := T.smooth_zero
      exact ⟨K, hK, fun g hg => by rw [show T.coc g = 0 from h g hg, map_zero]⟩)
    (fun e => f (T.ctr e))
    (fun e e' g h => by rw [← hf, ← map_add, ← twist_act_apply T, T.cov e e' g h])
    (fun e g h => by rw [← hf, ← map_add, ← twist_act_apply T, T.defined_ctr e g h])

lemma twistMap_coc [AddCommGroup X] [AddCommGroup Y] {A : GAction F X} (T : Twist A)
    (B : GAction F Y) (f : X →+ Y) (hf : ∀ g x, f (A.act g x) = B.act g (f x)) (g : fixer F) :
    (twistMap T B f hf).coc g = f (T.coc g) := by
  unfold twistMap; rw [twistOfCoc_coc]

def twistScale [AddCommGroup X] {A : GAction F X} (T : Twist A) (n : ℤ) : Twist A :=
  twistMap T A (n • AddMonoidHom.id X) (fun g x => (gact_zsmul A g n x).symm)

lemma twistScale_coc [AddCommGroup X] {A : GAction F X} (T : Twist A) (n : ℤ) (g : fixer F) :
    (twistScale T n).coc g = n • T.coc g := by
  unfold twistScale; rw [twistMap_coc]; rfl

lemma twistScale_ctr [AddCommGroup X] {A : GAction F X} (T : Twist A) (n : ℤ) {p : Nat.Primes} (e : Pad p) :
    (twistScale T n).ctr e = n • T.ctr e := rfl

lemma twistScale_act [AddCommGroup X] {A : GAction F X} (T : Twist A) (n : ℤ) (g : fixer F) (x : X) :
    (twistScale T n).act g (n • x) = n • T.act g x := by
  rw [twist_act_apply, twistScale_coc, gact_zsmul A, ← smul_add, ← twist_act_apply T]

lemma twistKilled_scale [AddCommGroup X] {A : GAction F X} {T : Twist A} {n : ℕ}
    (k : T.Killed n) (z : ℤ) : (twistScale T z).Killed n :=
  fun g => by rw [twistScale_coc, smul_comm, k g, smul_zero]

def twistRest [AddCommGroup X] {A : GAction F X} (T : Twist A) (h : F ≤ K) : Twist (gactionRest A h) where
  toAction := actionRest T.toAction h
  act_add_auto g := T.act_add_auto (incl h g)
  smooth_zero := smooth_rest T.smooth_zero h
  ctr := T.ctr
  cov e e' g := T.cov e e' (incl h g)
  defined_ctr e := defined_rest (T.defined_ctr e) h

def twistShift [AddCommGroup X] {A : GAction F X} (T : Twist A) (x : X) (hx : A.Smooth x) : Twist A where
  act g y := T.act g (y - x) + x
  act_one y := by rw [T.act_one, sub_add_cancel]
  act_mul g h y := by rw [T.act_mul, add_sub_cancel_right]
  act_add_auto g y z := by rw [add_sub_right_comm, T.act_add_auto, add_right_comm]
  smooth_zero := by
    have hnx : A.Smooth (-x) := by
      obtain ⟨L, hL, hxL⟩ := hx
      haveI := hL
      exact defined_smooth (fun g hg => by rw [gact_neg A, hxL g hg])
    obtain ⟨L, hL, h⟩ := (twist_smooth_iff T).mpr hnx
    exact ⟨L, hL, fun g hg => by
      change T.act g (0 - x) + _ = _
      rw [zero_sub, h g hg, neg_add_cancel]⟩
  ctr e := T.ctr e + x
  cov e e' g h := by rw [add_sub_cancel_right, T.cov e e' g h]
  defined_ctr e g h := by
    change T.act g (_ - _) + _ = _
    rw [add_sub_cancel_right, T.defined_ctr e g h]

lemma twistShift_coc [AddCommGroup X] {A : GAction F X} (T : Twist A) (x : X) (hx : A.Smooth x) :
    (twistShift T x hx).coc = T.coc - A.boundary x :=
  funext fun g => by
    change T.act g (0 - x) + _ = T.coc g - (A.act g x - x)
    rw [zero_sub, twist_act_apply T, gact_neg A]; abel

lemma twist_period_dvd_iff [AddCommGroup X] {A : GAction F X} (T : Twist A) {n : ℕ} :
    T.period ∣ n ↔ ∃ x, ∀ g, n • T.coc g = A.act g x - x := by
  rw [Twist.period, addOrderOf_dvd_iff_nsmul_eq_zero, Twist.toClass, ← map_nsmul,
    GAction.mkClass, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  refine exists_congr fun x => ?_
  rw [eq_comm, funext_iff]; rfl

lemma twist_period_pos [AddCommGroup X] {A : GAction F X} (T : Twist A) : 0 < T.period := by
  have h := smooth_finite_orbit T.smooth_zero F
  let S := h.toFinset
  have hpos : 0 < {y | ∃ g : fixer F, Fixes g.val F ∧ T.act g 0 = y}.ncard :=
    (Set.ncard_pos h).mpr ⟨0, 1, Fixes.one _, T.act_one 0⟩
  have hdvd : T.period ∣ S.card := by
    have mem (g : fixer F) (y) (hy : y ∈ S) : T.act g y ∈ S := by
      obtain ⟨i, _, rfl⟩ := h.mem_toFinset.mp hy
      exact h.mem_toFinset.mpr ⟨g * i, (g * i).property, T.act_mul g i 0⟩
    rw [twist_period_dvd_iff]
    refine ⟨-∑ y ∈ S, y, fun g => ?_⟩
    have e : ∑ y ∈ S, T.act g y = ∑ y ∈ S, y :=
      Finset.sum_bij (fun y _ => T.act g y) (mem g) (fun _ _ _ _ hxy => act_injective T.toAction g hxy)
        (fun y hy => ⟨T.act g⁻¹ y, mem g⁻¹ y hy, act_act_inv T.toAction g y⟩) (fun _ _ => rfl)
    simp only [twist_act_apply T, Finset.sum_add_distrib, Finset.sum_const] at e
    rw [gact_neg A, neg_sub_neg, eq_sub_iff_add_eq]
    change S.card • T.coc g + (A.actHom g) (∑ y ∈ S, y) = ∑ y ∈ S, y
    rw [map_sum]
    simpa [GAction.actHom] using e
  have hcard_pos : 0 < S.card := by
    change 0 < h.toFinset.card
    rwa [← Set.ncard_coe_finset, h.coe_toFinset]
  exact Nat.pos_of_dvd_of_pos hdvd hcard_pos

lemma twist_period_dvd_orbit [AddCommGroup X] {A : GAction F X} (T : Twist A) {x : X}
    (h : {y | ∃ g : fixer F, Fixes g.val F ∧ T.act g x = y}.Finite) :
    T.period ∣ {y | ∃ g : fixer F, Fixes g.val F ∧ T.act g x = y}.ncard := by
  let S := h.toFinset
  have mem (g : fixer F) (y) (hy : y ∈ S) : T.act g y ∈ S := by
    obtain ⟨i, _, rfl⟩ := h.mem_toFinset.mp hy
    exact h.mem_toFinset.mpr ⟨g * i, (g * i).property, T.act_mul g i x⟩
  have hcard : {y | ∃ g : fixer F, Fixes g.val F ∧ T.act g x = y}.ncard = S.card := by
    change _ = h.toFinset.card
    rw [← Set.ncard_coe_finset, h.coe_toFinset]
  rw [hcard, twist_period_dvd_iff]
  refine ⟨-∑ y ∈ S, y, fun g => ?_⟩
  have e : ∑ y ∈ S, T.act g y = ∑ y ∈ S, y :=
    Finset.sum_bij (fun y _ => T.act g y) (mem g) (fun _ _ _ _ hxy => act_injective T.toAction g hxy)
      (fun y hy => ⟨T.act g⁻¹ y, mem g⁻¹ y hy, act_act_inv T.toAction g y⟩) (fun _ _ => rfl)
  simp only [twist_act_apply T, Finset.sum_add_distrib, Finset.sum_const] at e
  rw [gact_neg A, neg_sub_neg, eq_sub_iff_add_eq]
  change S.card • T.coc g + (A.actHom g) (∑ y ∈ S, y) = ∑ y ∈ S, y
  rw [map_sum]
  simpa [GAction.actHom] using e

lemma twist_hard [AddCommGroup X] {A : GAction F X} (T : Twist A) {r : ℝ}
    (h : r ≤ T.period) : T.Hard r := by
  intro x S horb
  have sub : {y | ∃ g : fixer F, Fixes g.val F ∧ T.act g x = y} ⊆ (S : Set X) := by
    rintro _ ⟨g, _, rfl⟩; exact horb g
  have fin := S.finite_toSet.subset sub
  have hpos : 0 < {y | ∃ g : fixer F, Fixes g.val F ∧ T.act g x = y}.ncard :=
    (Set.ncard_pos fin).mpr ⟨x, 1, Fixes.one _, T.act_one x⟩
  apply h.trans
  rw [Nat.cast_le, ← Set.ncard_coe_finset]
  exact (Nat.le_of_dvd hpos (twist_period_dvd_orbit T fin)).trans
    (Set.ncard_le_ncard sub S.finite_toSet)

lemma twist_scale_period [AddCommGroup X] {A : GAction F X} (T : Twist A) (n : ℤ) :
    (twistScale T n).period = T.period / T.period.gcd n.natAbs := by
  have htc : (twistScale T n).toClass = n • T.toClass := by
    have : (twistScale T n).coc = n • T.coc := funext (twistScale_coc T n)
    rw [Twist.toClass, this, map_zsmul, Twist.toClass]
  have ht : IsOfFinAddOrder T.toClass := addOrderOf_pos_iff.mp (twist_period_pos T)
  unfold Twist.period
  rw [htc, ← ht.addOrderOf_nsmul, ← natCast_zsmul T.toClass, Int.natCast_natAbs]
  rcases abs_choice n with h | h
  · rw [h]
  · rw [h, neg_smul, addOrderOf_neg]

lemma twist_period_le_scale [AddCommGroup X] {A : GAction F X} (T : Twist A) {n : ℤ} (hn : n ≠ 0) :
    T.period ≤ n.natAbs * (twistScale T n).period := by
  rw [twist_scale_period]
  have : T.period.gcd n.natAbs ≤ n.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Nat.gcd_dvd_right ..)
  exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left T.period n.natAbs)).symm.le.trans
    (Nat.mul_le_mul_right _ this)

lemma twist_period_le_finrank [AddCommGroup X] {A : GAction F X} (T : Twist A)
    [NumberField K] (h : T.Defined K x) : T.period ≤ finrank ℚ K := by
  obtain ⟨f, hf⟩ := orbit_defined_factor (K := F) h
  have sub : {y | ∃ g : fixer F, Fixes g.val F ∧ T.act g x = y} ⊆ Set.range f := by
    rintro _ ⟨g, hg, rfl⟩; exact hf g hg
  have fin := (Set.finite_range f).subset sub
  have hpos : 0 < {y | ∃ g : fixer F, Fixes g.val F ∧ T.act g x = y}.ncard :=
    (Set.ncard_pos fin).mpr ⟨x, 1, Fixes.one _, T.act_one x⟩
  refine (Nat.le_of_dvd hpos (twist_period_dvd_orbit T fin)).trans ?_
  refine (Set.ncard_le_ncard sub (Set.finite_range f)).trans ?_
  rw [← AlgHom.card ℚ K ℂ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← Set.image_univ]
  exact Set.ncard_image_le Set.finite_univ

lemma twist_period_le_rest [AddCommGroup X] {A : GAction F X} (T : Twist A)
    [NumberField K] (h : F ≤ K) : T.period ≤ (twistRest T h).period * finrank ℚ K := by
  let n := (twistRest T h).period
  have hn : 0 < n := twist_period_pos (twistRest T h)
  obtain ⟨x, hx⟩ := (twist_period_dvd_iff (twistRest T h)).mp (dvd_refl n)
  have hd : (twistScale T n).Defined K (-x) := by
    intro g hg
    have e : n • T.coc g = A.act g x - x := hx ⟨g.val, hg⟩
    rw [twist_act_apply, twistScale_coc, natCast_zsmul, e, gact_neg A]; abel
  have hle := twist_period_le_scale T (n := (n : ℤ)) (by positivity)
  rw [Int.natAbs_natCast] at hle
  exact hle.trans (Nat.mul_le_mul_left _ (twist_period_le_finrank (twistScale T n) hd))

lemma unbounded_extend [AddCommGroup X] {A : GAction F X} [NumberField K]
    (u : A.Unbounded) (h : F ≤ K) : (gactionRest A h).Unbounded := by
  intro n
  obtain ⟨T, hT⟩ := u (n * finrank ℚ K)
  exact ⟨twistRest T h, le_of_mul_le_mul_right (hT.trans (twist_period_le_rest T h)) finrank_pos⟩

structure GActionRegular [AddCommGroup X] (A : GAction F X) : Prop where
  modest : ∀ x, {y | ∃ g : fixer F, Fixes g.val alg ∧ A.act g x = y}.Finite → A.Smooth x
  div (m : ℕ) (pos : 0 < m) (x : X) : ∃ y, m • y = x
  finite (m : ℕ) (pos : 0 < m) : {x : X | m • x = 0}.Finite

lemma twist_exists_normalized [AddCommGroup X] {A : GAction F X} (T : Twist A)
    (r : GActionRegular A) :
    ∃ U : Twist A, U.period = T.period ∧ U.Killed U.period := by
  have hp : 0 < T.period := twist_period_pos T
  obtain ⟨x, hx⟩ := (twist_period_dvd_iff T).mp (dvd_refl T.period)
  have hs : A.Smooth x := by
    obtain ⟨L, hL, hd⟩ := T.smooth_zero
    exact ⟨L, hL, fun g hg => sub_eq_zero.mp (by
      rw [← hx, show T.coc g = 0 from hd g hg, smul_zero])⟩
  obtain ⟨y, rfl⟩ := r.div T.period hp x
  have hy : A.Smooth y := by
    refine r.modest y (((r.finite T.period hp).image (· + y)).subset ?_)
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨A.act g y - y, ?_, sub_add_cancel _ _⟩
    change T.period • (A.act g y - y) = 0
    rw [smul_sub, ← gact_nsmul A, smooth_alg hs g hg, sub_self]
  let U := twistShift T y hy
  have hcl : U.toClass = T.toClass := by
    have hbd : A.mkClass (A.boundary y) = 0 := by
      rw [GAction.mkClass, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact ⟨y, rfl⟩
    rw [Twist.toClass, twistShift_coc, map_sub, hbd, sub_zero, Twist.toClass]
  have he : U.period = T.period := congrArg addOrderOf hcl
  refine ⟨U, he, ?_⟩
  rw [he]
  intro g
  rw [twistShift_coc, Pi.sub_apply, GAction.boundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    smul_sub, hx, smul_sub, gact_nsmul A, sub_self]

end TwistBasic

end Conjectures.Bsd.ShaAvBridgeV1
