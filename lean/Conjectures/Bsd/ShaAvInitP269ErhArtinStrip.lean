import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip

/- SPDX-License-Identifier: Apache-2.0
This proof uses the verified BSD Hecke strip library for the shared
arithmetic definitions and the analytic and character-theoretic results.
The three representation transport arguments below are adapted from
Conjectures.EmberEdisonNumberTheory.OaiErhArtinContinuation.LFunction
(Galois, ArtinScalars, Artin) in CGandGameEngineLearner/goldbach-proofs.
The invariant-rank and order arguments are adapted from OpenAI/math
(25d68c071b4859f800ddbe07a3d51f37830104d2), in particular
Transcendence/Arith/Artin/Rank and ExtendedRiemannHypothesis/LFunction/Orders.
Changes: use the shared BSD field and finite-place types, prove the two
finite-level statements used here and transport all three fields of both
the Euler and continuation records into the requested local interface.
-/
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithCFT
in goldbach-proofs, based on OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1,
Arith/CFT/FieldLocal and Arith/Local/FiniteLevelSpec, FiniteLevel.
Here only the inertia and Frobenius clauses needed for the Artin Euler factors
are retained. The index computation and local lift arguments use the
ShaAvInitP269ErhHeckeStrip API directly.
-/
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith
open Local NumberField
open scoped Pointwise

structure FiniteLevelAt {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (h : K ≤ L) [(GKrel K L).Normal]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) : Prop where
  inertia :
    letI := incAlg h
    (inertiaAt K ι).map (restrictRel h) = (finPlace L ι).asIdeal.inertia Gal(L/K)
  frobenius :
    letI := incAlg h
    letI : IsGalois K L := galoisRel h
    ∀ g : Gal(L/K), (∃ σ, IsGeoFrobK K ι σ⁻¹ ∧ restrictRel h σ = g) ↔
      IsArithFrobAt (𝓞 K) g (finPlace L ι).asIdeal

section
variable (K : Type*) {L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] (w : FinPlace L)

private lemma artin_card_inertia :
    Nat.card (w.asIdeal.inertia Gal(L/K)) = w.relE (algebraMap K L) := by
  let v := w.comap (algebraMap K L)
  have hv : w.asIdeal.LiesOver v.asIdeal := FinPlace.liesOver_iff.mpr rfl
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(L/K)]
  exact rfl
end

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (h : K ≤ L) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

private lemma artin_relIndex_localInertia :
    (localInertia L ι).relIndex (localInertia K ι) = (finPlace L ι).relE (inc h) := by
  have hle : localInertia L ι ≤ localInertia K ι := by
    intro g hg
    exact ⟨hg.1, localGal_antitone ι h hg.2⟩
  have ht := Subgroup.relIndex_mul_relIndex (localInertia L ι) (localInertia K ι)
    (inertia p) hle (by intro g hg; exact hg.1)
  simp only [localInertia, Subgroup.inf_relIndex_left, relIndex_localGal_inertia] at ht
  apply mul_right_cancel₀ (finPlace K ι).e_pos.ne'
  rw [localInertia, localInertia, ht, mul_comm]
  exact FinPlace.e_eq (comap_finPlace ι h)

private lemma artin_relIndex_GKrel_inertiaAt :
    (GKrel K L).relIndex (inertiaAt K ι) = (finPlace L ι).relE (inc h) := by
  rw [inertiaAt, ← Subgroup.relIndex_comap]
  change Subgroup.relIndex ((localGal L ι).comap (localGal K ι).subtype) _ = _
  rw [Subgroup.relIndex_comap, Subgroup.subgroupOf_map_subtype, ← Subgroup.inf_relIndex_left]
  rw [inf_assoc, inf_eq_right.mpr (localGal_antitone ι h)]
  exact artin_relIndex_localInertia h ι

private lemma artin_incl_le (x : 𝓞 L) :
    ‖ι (inclAlg L (x:L))‖ ≤ 1 := by
  have hx := (finPlace L ι).abv_le_one x
  rw [abv_finPlace] at hx
  exact hx

variable [(GKrel K L).Normal]

private lemma artin_map_restrictRel_inertiaAt :
    letI := incAlg h
    (inertiaAt K ι).map (restrictRel h) = (finPlace L ι).asIdeal.inertia Gal(L/K) := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨σ,hσ,rfl⟩ x
    change _ ∈ (finPlace L ι).asIdeal
    rw [← FinPlace.abv_lt_one_iff, abv_finPlace]
    change ‖ι (inclAlg L (restrictRel h σ x - x))‖ < 1
    rw [map_sub (inclAlg L), inclAlg_restrictRel]
    obtain ⟨g, hg, rfl⟩ := hσ
    change (g : GQp p) ∈ inertia p at hg
    rw [map_sub ι, coe_resK, resQ_apply]
    exact mem_inertia_iff_norm.mp hg _ (artin_incl_le ι x)
  · rw [← Subgroup.relIndex_ker, ker_restrictRel, artin_relIndex_GKrel_inertiaAt h,
      artin_card_inertia]
    exact le_rfl

private lemma artin_isArithFrobAt_restrictRel (σ : GK K) (hσ : IsGeoFrobK K ι σ⁻¹) :
    letI := incAlg h
    letI : IsGalois K L := galoisRel h
    IsArithFrobAt (𝓞 K) (restrictRel h σ) (finPlace L ι).asIdeal := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  intro x
  have e : resCard K ι = Nat.card (𝓞 K ⧸ (finPlace L ι).asIdeal.under (𝓞 K)) := by
    rw [resCard_eq_absNorm, ← comap_finPlace ι h, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  rw [← e, ← FinPlace.abv_lt_one_iff, abv_finPlace]
  change ‖ι (inclAlg L (restrictRel h σ x - (x:L) ^ resCard K ι))‖ < 1
  obtain ⟨g,hg,he⟩ := hσ
  change resQ ι g = (σ : GQ)⁻¹ at he
  have hgi : (σ : GQ) = resQ ι g⁻¹ := by rw [map_inv, he, inv_inv]
  rw [map_sub (inclAlg L), map_pow, inclAlg_restrictRel, hgi, map_sub ι,
    resQ_apply, map_pow ι]
  exact hg.2.inv_apply _ (artin_incl_le ι x)

theorem finiteLevelAt : FiniteLevelAt h ι := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  refine ⟨artin_map_restrictRel_inertiaAt h ι, ?_⟩
  intro g
  constructor
  · rintro ⟨σ,hσ,rfl⟩
    exact artin_isArithFrobAt_restrictRel h ι σ hσ
  · intro hg
    let σ := arithFrobAt K ι
    have hσ : IsGeoFrobK K ι σ⁻¹ := arithFrobAt_spec K ι
    have he := IsArithFrobAt.mul_inv_mem_inertia hg (artin_isArithFrobAt_restrictRel h ι σ hσ)
    rw [← artin_map_restrictRel_inertiaAt h ι] at he
    obtain ⟨τ,hτ,e⟩ := he
    refine ⟨τ * σ, ?_, ?_⟩
    · rw [mul_inv_rev]
      exact (hσ.inertiaAt_iff _).mp ((inertiaAt K ι).inv_mem hτ)
    · rw [map_mul, e, inv_mul_cancel_right]

end OAI.NumberTheory.Transcendence.Arith

end

namespace OAI.NumberTheory.Transcendence.Artin
variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A : Artin k G) (H : Subgroup G)
  [IsTopologicalGroup G] [CompactSpace H] [CharZero k]
theorem invariants_rank_baseChange (L : Type) [Field L] [Algebra k L] :
    Module.finrank L ((A.baseChange L).invariants H) = Module.finrank k (A.invariants H) :=
  letI : CharZero L := (RingHom.charZero_iff (algebraMap k L).injective).mp inferInstance
  invariants_baseChange (A.restrict H) L

end OAI.NumberTheory.Transcendence.Artin

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Arith NumberField Artin CFT

def ArtinNonvanishing : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (ρ : Artin qbar (GK K))
    (S : Finset (FinPlace K)) (s : ℂ),
    0 < s.re → s.re < 1 → s.re ≠ 1 / 2 → ρ.complexL S s ≠ 0


/-- The Artin part, by applying Brauer induction to the additive
invariant “order of the L-function”. -/
theorem artinNonvanishing_of_hecke [Thesis.LTheory.{0}] [Reciprocity] [ComplexTheory]
    (h : HeckeNonvanishing) : ArtinNonvanishing := by
  intro K inst ρ S s hlo hhi hoff
  rw [complexL_val_ne_iff]
  apply (isAdditive_ordL S s).twoOfThree.brauer
  intro F inst' e χ
  rw [ordL_ind, ← complexL_val_ne_iff, Euler.complex_char _ χ.match_hecke]
  exact h _ _ _ _ hlo hhi hoff

end OAI.NumberTheory.ExtendedRiemannHypothesis

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/LFunction/Galois.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField
open OAI.NumberTheory.Transcendence.Arith

variable (k l K L : Type) [Field k] [Field l] [Field K] [Field L]
  [Algebra k l] [Algebra K L]

 
structure Square where
  bot : k ≃+* K
  top : l ≃+* L
  comm : (algebraMap K L).comp bot.toRingHom = top.toRingHom.comp (algebraMap k l)

namespace Square

variable {k l K L} (e : Square k l K L)

 
def gal : Gal(l/k) ≃* Gal(L/K) :=
  letI : Algebra k K := e.bot.toRingHom.toAlgebra
  letI : Algebra k L := ((algebraMap K L).comp e.bot.toRingHom).toAlgebra
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : l ≃ₐ[k] L := { e.top with commutes' := DFunLike.congr_fun e.comm.symm }
  f.autCongr.trans (AlgEquiv.extendScalarsHomOfSurjective e.bot.surjective)

theorem gal_apply_top (g : Gal(l/k)) (x : l) :
    e.gal g (e.top x) = e.top (g x) := by
  change e.top (g (e.top.symm (e.top x))) = _
  rw [RingEquiv.symm_apply_apply]

variable [NumberField k] [NumberField l] [NumberField K] [NumberField L]

theorem below (w : FinPlace L) :
    (finPlaceEquiv e.top w).comap (algebraMap k l) =
      finPlaceEquiv e.bot (w.comap (algebraMap K L)) := by
  apply Place.fin.inj
  have h₁ := (Place.fin w).comap_comp e.top.toRingHom (algebraMap k l)
  have h₂ := (Place.fin w).comap_comp (algebraMap K L) e.bot.toRingHom
  exact (h₁.symm.trans
    (congrArg (fun f : k →+* L => (Place.fin w).comap f) e.comm.symm)).trans h₂

open RingOfIntegers

omit [NumberField k] [NumberField K] in
private theorem congruence (w : FinPlace L) (g : Gal(l/k)) (n : ℕ) :
    (∀ x : 𝓞 l, g • x - x ^ n ∈ (finPlaceEquiv e.top w).asIdeal) ↔
    (∀ x : 𝓞 L, e.gal g • x - x ^ n ∈ w.asIdeal) := by
  let f := mapRingEquiv e.top
  rw [f.surjective.forall]
  refine forall_congr' fun x => ?_
  change f (g • x - x ^ n) ∈ w.asIdeal ↔ _
  rw [map_sub, map_pow, show e.gal g • f x = f (g • x) from Subtype.ext (gal_apply_top ..)]

theorem frob [IsGalois k l] [IsGalois K L] (w : FinPlace L) (g : Gal(l/k)) :
    IsArithFrobAt (𝓞 k) g (finPlaceEquiv e.top w).asIdeal ↔
    IsArithFrobAt (𝓞 K) (e.gal g) w.asIdeal := by
  let w' := finPlaceEquiv e.top w
  have hleft : w'.asIdeal.under (𝓞 k) = (w'.comap (algebraMap k l)).asIdeal :=
    ((FinPlace.liesOver_iff.mpr rfl :
      w'.asIdeal.LiesOver (w'.comap (algebraMap k l)).asIdeal).1).symm
  have hright : w.asIdeal.under (𝓞 K) = (w.comap (algebraMap K L)).asIdeal :=
    ((FinPlace.liesOver_iff.mpr rfl :
      w.asIdeal.LiesOver (w.comap (algebraMap K L)).asIdeal).1).symm
  change (∀ x : 𝓞 l, g • x - x ^ Nat.card (𝓞 k ⧸ w'.asIdeal.under (𝓞 k)) ∈ w'.asIdeal) ↔
    (∀ x : 𝓞 L, e.gal g • x - x ^ Nat.card (𝓞 K ⧸ w.asIdeal.under (𝓞 K)) ∈ w.asIdeal)
  simp only [hleft, hright, ← Ideal.absNorm_eq_natCard, w', e.below, absNorm_finPlaceEquiv]
  exact e.congruence w g _


omit [NumberField k] [NumberField K] in
theorem inertia (w : FinPlace L) :
    ((finPlaceEquiv e.top w).asIdeal.inertia Gal(l/k)).map e.gal.toMonoidHom =
      w.asIdeal.inertia Gal(L/K) := by
  ext g
  obtain ⟨g, rfl⟩ := e.gal.surjective g
  change e.gal.toMonoidHom g ∈ _ ↔ _
  rw [Subgroup.mem_map_iff_mem e.gal.injective]
  simpa only [pow_one] using! (e.congruence w g 1)

end Square

open OAI.NumberTheory.Transcendence

 
theorem exists_square [NumberField K] [NumberField L] [IsGalois K L] :
    ∃ (k l : IntermediateField ℚ ℂ) (h : k ≤ l),
      NumberField k ∧ NumberField l ∧
      letI := incAlg h
      IsGalois k l ∧ Nonempty (Square k l K L) := by
  let f : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let g := f.comp (IsScalarTower.toAlgHom ℚ K L)
  let k := g.fieldRange
  let l := f.fieldRange
  have h : k ≤ l := by
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap K L x, rfl⟩
  let a : K ≃+* k := g.equivFieldRange.toRingEquiv
  let b : L ≃+* l := f.equivFieldRange.toRingEquiv
  let := incAlg h
  refine ⟨k, l, h, of_ringEquiv _ _ a, of_ringEquiv _ _ b, ?_, ⟨a.symm, b.symm, ?_⟩⟩
  · exact IsGalois.of_equiv_equiv (f := a) (g := b) rfl
  · ext x
    apply b.injective
    change algebraMap k l (a (a.symm _)) = b (b.symm _)
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/LFunction/ArtinScalars.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Artin
open Polynomial

variable {k K G : Type} [Field k] [Field K] [Algebra k K]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CharZero k] [CharZero K]

variable (k) in
 
theorem exists_character_model [CompactSpace G] [IsAlgClosed k] (B : Artin K G) :
    ∃ A : Artin k G, (A.baseChange K).character = B.character := by
  induction B using Artin.induction_on with
  | zero => exact ⟨.null _ _, (isAdditive_baseChange k G K).base.trans character_null.symm⟩
  | irred B hB =>
    obtain ⟨i, h⟩ := Irr.baseChange_surjective (k := k) K (Irr.ofRep _ hB)
    exact ⟨i.rep, congrArg Irr.character h⟩
  | prod B C hB hC =>
    obtain ⟨A, e⟩ := hB
    obtain ⟨D, e'⟩ := hC
    refine ⟨A.prod D, ((isAdditive_baseChange k G K).prod A D).trans ?_⟩
    rw [e, e', character_prod]
  | iso B C i hB =>
    obtain ⟨A, e⟩ := hB
    exact ⟨A, e.trans (character_iso _ _ i)⟩

variable [CompactSpace G] {A : Artin k G} {B : Artin K G}

open scoped TensorProduct in

 
theorem map_eulerWith
    (h : (A.baseChange K).character = B.character)
    (H : Subgroup G) [CompactSpace H] (g : G) (hg : g ∈ Subgroup.normalizer H) :
    (A.eulerWith H g hg).map (algebraMap k K) = B.eulerWith H g hg := by
  obtain ⟨e⟩ := (iso_iff _ _).mpr h
  let i := (A.invariants H).subtype
  let F : K ⊗[k] (A.invariants H) →ₗ[K] B.V :=
    e.toLinearMap ∘ₗ i.baseChange K
  have equivariant (a : G) :
      B.ρ a ∘ₗ F = e.toLinearMap ∘ₗ (A.ρ a ∘ₗ i).baseChange K := by
    rw [LinearMap.baseChange_comp]
    unfold F
    rw [← LinearMap.comp_assoc, ← e.isIntertwining' a, LinearMap.comp_assoc]
    rfl
  have hF (x) : F x ∈ B.invariants H := by
    rw [mem_invariants]
    intro a ha
    have hid : A.ρ a ∘ₗ i = i :=
      LinearMap.ext fun y => (A.mem_invariants _).mp y.prop a ha
    rw [← LinearMap.comp_apply, equivariant a, hid]
  let f := F.codRestrict _ hF
  have inj : Function.Injective f := by
    have : Function.Injective F :=
      e.toLinearEquiv.injective.comp
        (Module.Flat.lTensor_preserves_injective_linearMap i Subtype.val_injective)
    exact fun _ _ he => this (congrArg Subtype.val he)
  have surj : Function.Surjective f := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj
    rw [Module.finrank_baseChange, ← A.invariants_rank_baseChange H K]
    exact (isAdditive_invariants H).congr h
  let t := LinearEquiv.ofBijective f ⟨inj, surj⟩
  have hc :
      B.onInvariants H g hg = t.conj ((A.onInvariants H g hg).baseChange K) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := t.surjective y
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      t.symm_apply_apply]
    apply Subtype.ext
    change (B.ρ g ∘ₗ F) x = _
    rw [equivariant g, show A.ρ g ∘ₗ i = i ∘ₗ A.onInvariants H g hg from rfl,
      LinearMap.baseChange_comp]
    rfl
  rw [eulerWith, eulerWith, hc, t.charpoly_conj, LinearMap.charpoly_baseChange]
  ext
  rw [coeff_map, coeff_reverse, coeff_reverse, natDegree_map, coeff_map]

end OAI.NumberTheory.ExtendedRiemannHypothesis

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/LFunction/Artin.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Artin OAI.NumberTheory.Transcendence.Arith Local

open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L]

private lemma eulerWith_comp {G H : Type} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (V : Artin qbar H)
    (f : G →* H) (hf : Continuous f)
    (U : Subgroup G) (I : Subgroup H) (h : U.map f = I)
    (g : G) (hg : g ∈ Subgroup.normalizer U) :
    ∃ h', (V.comp f hf).eulerWith U g hg = V.eulerWith I (f g) h' := by
  subst I
  refine ⟨Subgroup.le_normalizer_map f ⟨_, hg, rfl⟩, ?_⟩
  have he : (V.comp f hf).invariants U = V.invariants (U.map f) := by
    ext
    rw [mem_invariants, mem_invariants]
    exact ⟨fun h _ ⟨x, hx, e⟩ => e ▸ h x hx, fun h x hx => h _ ⟨x, hx, rfl⟩⟩
  unfold eulerWith onInvariants
  rw [← (LinearEquiv.ofEq _ _ he).charpoly_conj]
  rfl

 
private theorem exists_abs [ComplexTheory] (A : Artin qbar Gal(L/K)) :
    ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k) (B : Artin qbar (GK k))
        (t : FinPlace K ≃ FinPlace k),
      (∀ v, (t v).asIdeal.absNorm = v.asIdeal.absNorm) ∧
      ∀ (v : FinPlace K) (w : FinPlace L), w.asIdeal.LiesOver v.asIdeal →
        ∀ g : Gal(L/K), IsArithFrobAt (𝓞 K) g w.asIdeal →
          ∃ hg, B.localPoly (t v) = A.eulerWith (w.asIdeal.inertia Gal(L/K)) g hg := by
  obtain ⟨k, l, h, _, _, he⟩ := exists_square K L
  let := incAlg h
  obtain ⟨hgal, ⟨e⟩⟩ := he
  have := (normal_GKrel_iff h).mpr hgal
  let f := e.gal.toMonoidHom.comp (restrictRel h)
  have hf : Continuous f :=
    (continuous_of_discreteTopology : Continuous e.gal).comp (continuous_restrictRel h)
  refine ⟨k, inferInstance, A.comp f hf, finPlaceEquiv e.bot, absNorm_finPlaceEquiv _, ?_⟩
  intro v w hw g hg
  
  obtain ⟨p, hp, ι, hl⟩ : ∃ (p : ℕ) (_ : Fact p.Prime) (ι : qbar →+* Qpbar p),
      finPlace l ι = finPlaceEquiv e.top w := ⟨_, _, exists_finPlace _ _⟩
  have hk : finPlaceEquiv e.bot v = finPlace k ι := by
    rw [← FinPlace.liesOver_iff.mp hw, ← e.below, ← hl]
    exact comap_finPlace ι h
  
  have hi : (inertiaAt k ι).map f = w.asIdeal.inertia Gal(L/K) := by
    unfold f
    rw [← Subgroup.map_map, (finiteLevelAt h ι).inertia, hl, e.inertia]
  obtain ⟨g', rfl⟩ := e.gal.surjective g
  rw [← e.frob, ← hl, ← (finiteLevelAt h ι).frobenius] at hg
  obtain ⟨σ, hσ, rfl⟩ := hg
  
  obtain ⟨hn, heq⟩ := (ComplexTheory.atField k).poly (A.comp f hf) ι σ hσ
  rw [hk, heq]
  exact eulerWith_comp A f hf _ _ hi σ hn

open Polynomial in
private theorem eval_reverse_charpoly {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) (z : ℂ) :
    T.charpoly.reverse.eval z = LinearMap.det (1 - z • T) := by
  let b := Module.Free.chooseBasis ℂ V
  rw [← LinearMap.det_toMatrix b, ← T.charpoly_toMatrix b,
    Matrix.reverse_charpoly, Matrix.charpolyRev, ← coe_evalRingHom,
    RingHom.map_det, map_sub, map_one]
  congr 1
  ext i j
  simp
  exact mul_comm _ _

theorem match_euler [ComplexTheory] (V : Artin ℂ Gal(L/K)) :
    ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k) (B : Artin qbar (GK k))
        (t : FinPlace K ≃ FinPlace k),
      HasArtinEulerFactors V.ρ (fun v => B.eulerDen (t v)) := by
  obtain ⟨A, h⟩ := exists_character_model qbar V
  obtain ⟨k, _, B, t, hn, hp⟩ := exists_abs A
  refine ⟨k, inferInstance, B, t, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨w, hw⟩ := FinPlace.comap_surjective (algebraMap K L) v
    exact ⟨w, FinPlace.liesOver_iff.mpr hw⟩
  · intro w
    have := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
    exact IsArithFrobAt.exists_of_isInvariant _ _ _
  intro v w hw g hg
  obtain ⟨hg', he⟩ := hp v w hw g hg
  let T := V.onInvariants _ g hg'
  
  refine ⟨fun x hx => (T ⟨x, hx⟩).prop, fun s => ?_⟩
  change ((B.localPoly (t v)).eval₂ (algebraMap qbar ℂ)
      (((t v).asIdeal.absNorm : ℂ) ^ (-s))) = _
  rw [hn, he, ← Polynomial.eval_map, map_eulerWith h, eulerWith, eval_reverse_charpoly]
  rfl

 
theorem artinCriticalStrip_of_nonvanishing [ComplexTheory]
    (h : ArtinNonvanishing) : ArtinCriticalStrip := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ
  let A : Artin ℂ Gal(L/K) :=
    { V := V
      ρ := ρ
      isOpen_ker := isOpen_discrete _ }
  obtain ⟨k, _, B, t, hB⟩ := match_euler A
  refine ⟨_, hB, fun S => ?_⟩
  let S' := S.map t.toEmbedding
  have hs := ((ComplexTheory.atField k).spec B S' _).mpr rfl
  refine ⟨_, ⟨hs.nf, ?_, (ComplexTheory.atField k).ne B S'⟩, ?_⟩
  · intro s h1
    simpa [Function.comp_def, S'] using (t.hasProd_iff).mpr (hs.euler s h1)
  · intro s h0 h1 hoff
    have hn := h k B S' s h0 h1 hoff
    have hf := hs.nf (Set.mem_univ s)
    exact ⟨hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
        (hf.meromorphicOrderAt_eq_zero_iff.mpr hn).ge, hn⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence
private theorem artinStripByOrders (h : CriticalLine) : ArtinCriticalStrip := by
  letI : Arith.Thesis.LTheory.{0} := Arith.Thesis.assemblyStepLTheory
  letI := classFieldTheory
  letI := Artin.Euler.theory
  apply artinCriticalStrip_of_nonvanishing
  apply artinNonvanishing_of_hecke
  apply heckeNonvanishing_of_trivial
  intro F _ s hlo hhi hoff
  obtain ⟨g, hg, h1, heq, hz⟩ := h F
  have hc : IsContinuation F g := ⟨hg,h1,heq⟩
  have hs : s ≠ 1 := ne_of_apply_ne Complex.re hhi.ne
  rw [← hc.meromorphicZeta_eq_L, Ne, meromorphicZeta_zero_iff hs]
  exact fun he => hoff (hz s hlo hhi he)

theorem Conjectures.Bsd.ShaAvInitP269ErhArtinStrip : (Conjectures.Bsd.ShaAvInitialBaseV1.BlockErhArtinStrip) := by
  intro h K F _ _ _ _ _ _ V _ _ _ ρ
  obtain ⟨D, hd, hL⟩ := artinStripByOrders h K F V ρ
  refine ⟨D, ⟨hd.exists_prime, hd.exists_frobenius, hd.formula⟩, ?_⟩
  intro S
  obtain ⟨L, hl, hreg⟩ := hL S
  exact ⟨L, ⟨hl.nf, hl.euler, hl.ne⟩, hreg⟩
