import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Minimal Galois fixed-field lemma (Green.Galois.mem_iff_fixed) and le_alg.

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open Cardinal IntermediateField Polynomial

namespace MarkGal

private lemma extendCore {F R L M : Type}
    [Field F] [CommRing R] [Algebra F R] [Nontrivial R]
    [Field L] [IsAlgClosed L] [Algebra F L]
    [Field M] [IsAlgClosed M] [Algebra F M]
    (h : Algebra.trdeg F R < ℵ₀) (h' : Algebra.trdeg F L = Algebra.trdeg F M)
    (i : R →ₐ[F] L) (j : R →ₐ[F] M) (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ g : L ≃+* M, ∀ x, g (i x) = j x := by
  letI := i.toRingHom.toAlgebra
  letI := j.toRingHom.toAlgebra
  haveI := (faithfulSMul_iff_algebraMap_injective R L).mpr hi
  haveI := (faithfulSMul_iff_algebraMap_injective R M).mpr hj
  haveI : IsScalarTower F R L := .of_algebraMap_eq fun x => (i.commutes x).symm
  haveI : IsScalarTower F R M := .of_algebraMap_eq fun x => (j.commutes x).symm
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.mp (Cardinal.eq_of_add_eq_add_left
    (by rw [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg, trdeg_add_eq, trdeg_add_eq, h']) h)
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv, fun x => ?_⟩
  have c := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap R _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))

private lemma extendAlg {K : Amb} {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (i j : L →ₐ[K] ℂ) : ∃ g : AutC, Fixes g K ∧ ∀ x, g (i x) = j x := by
  obtain ⟨g, hg⟩ := extendCore (by rw [trdeg_eq_zero]; exact aleph0_pos) rfl i j i.injective j.injective
  refine ⟨g, fun z hz => ?_, hg⟩
  simpa using hg (algebraMap K _ ⟨z, hz⟩)

private lemma extendTrans {K : Amb} {z z' : ℂ} (hz : Transcendental K z) (hz' : Transcendental K z') :
    ∃ g : AutC, Fixes g K ∧ g z = z' := by
  obtain ⟨g, hg⟩ := extendCore (by simp) rfl (aeval z) (aeval z')
    (transcendental_iff_injective.mp hz) (transcendental_iff_injective.mp hz')
  refine ⟨g, fun w hw => ?_, by simpa using hg X⟩
  simpa using hg (C ⟨w, hw⟩)

private lemma isAlgebraic_of_finite_orbit {K : Amb} {z : ℂ} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ g : AutC, Fixes g K → g z ∈ s) : IsAlgebraic K z := by
  by_contra hz
  apply Set.infinite_range_of_injective (f := fun n : ℕ => z + n) (by intro m n; simp)
  refine hs.subset ?_
  rintro _ ⟨n, rfl⟩
  change z + n ∈ s
  have hn : IsAlgebraic K (n : ℂ) := mem_algebraicClosure_iff.mp ((algebraicClosure K ℂ).natCast_mem n)
  obtain ⟨g, hg, e⟩ := extendTrans hz (z' := z + n) fun he => hz (by simpa using he.sub hn)
  exact e ▸ h _ hg

lemma mem_iff_fixed {K : Amb} {z : ℂ} : z ∈ K ↔ ∀ g : AutC, Fixes g K → g z = z := by
  refine ⟨fun hz _ hg => hg _ hz, fun h => ?_⟩
  haveI := adjoin.finiteDimensional (isAlgebraic_of_finite_orbit (Set.finite_singleton z) h).isIntegral
  have e : K⟮z⟯ = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff, ← AlgHom.card _ _ ℂ, Fintype.card_eq_one_iff]
    refine ⟨K⟮z⟯.val, fun j => adjoin_algHom_ext _ ?_⟩
    rintro u (rfl : u = z)
    obtain ⟨g, hg, hj⟩ := extendAlg K⟮u⟯.val j
    exact (hj _).symm.trans (h g hg)
  obtain ⟨x, rfl⟩ := (e ▸ mem_adjoin_simple_self _ _ : z ∈ (⊥ : IntermediateField K ℂ))
  exact x.property

lemma le_alg (K : Amb) [NumberField K] : K ≤ alg := fun z hz =>
  mem_algebraicClosure_iff.mpr ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨z, hz⟩ : K)).map K.val).isAlgebraic

lemma rat_act {X : SAV.PV} {K : Amb} {x : X.pts} (hx : X.Rat K x) {g : AutC}
    (hg : X.Stable g) (hfix : Fixes g K) : X.act g x = x :=
  X.coord_injective (funext fun i => (hg.coord_act x i).trans (hfix _ (hx i)))

lemma natCast_mem (K : Amb) (n : ℕ) : (n : ℂ) ∈ K := K.natCast_mem n

lemma inf_ext {X : SAV.PV} {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
    {p q : Inf X R} (h : ∀ i, p.coord i = q.coord i) : p = q := by
  have hb : p.base = q.base := X.coord_injective (funext fun i => by
    rw [← p.reduce i, ← q.reduce i, h i])
  cases p; cases q; simp only at hb h
  subst hb; congr; exact funext h

lemma stable_inv {X : SAV.PV} {g : AutC} (hg : X.Stable g) : X.Stable g⁻¹ :=
  ⟨hg.coord_act_inv, by simpa using hg.coord_act⟩

lemma act_act_inv {X : SAV.PV} {g : AutC} (hg : X.Stable g) (x : X.pts) :
    X.act g (X.act g⁻¹ x) = x :=
  X.coord_injective (funext fun i => by
    rw [hg.coord_act, hg.coord_act_inv]; exact g.apply_symm_apply _)

lemma act_inv_act {X : SAV.PV} {g : AutC} (hg : X.Stable g) (x : X.pts) :
    X.act g⁻¹ (X.act g x) = x :=
  X.coord_injective (funext fun i => by
    rw [hg.coord_act_inv, hg.coord_act]; exact g.symm_apply_apply _)

lemma act_zero {X : SAV.AV} {g : AutC} (hg : X.Stable g) :
    letI := X.add; X.toPV.act g 0 = 0 := by
  letI := X.add
  have h := hg.act_add 0 0
  rw [add_zero] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm)).symm |> fun he => by
    have := congrArg (· - X.toPV.act g 0) h
    simp only [add_sub_cancel_left, sub_self] at this
    exact this.symm

lemma act_sub {X : SAV.AV} {g : AutC} (hg : X.Stable g) (x y : X.pts) :
    letI := X.add; X.toPV.act g (x - y) = X.toPV.act g x - X.toPV.act g y := by
  letI := X.add
  have h := hg.act_add (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

end MarkGal
end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
