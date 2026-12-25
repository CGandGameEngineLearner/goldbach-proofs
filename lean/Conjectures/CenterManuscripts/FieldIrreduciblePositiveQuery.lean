import Mathlib
import Conjectures.CenterManuscripts.FieldGeometricFactorTest
import Conjectures.CenterManuscripts.IntegralGeometricRationality
import Conjectures.CenterManuscripts.FieldConicNormDecision
import Conjectures.CenterManuscripts.FieldSingularPointDecision
import Conjectures.CenterManuscripts.FieldPositiveFibreDeletion
import Conjectures.CenterManuscripts.FieldSmoothRationalInfinite
import Conjectures.CenterManuscripts.FieldWholePlaneTest
import Conjectures.CenterManuscripts.HighMaskIrreducible
import Conjectures.CenterManuscripts.FieldAnisotropicMerge

-- Adapted to characteristic zero fields from the accepted Goldbach module
-- Conjectures.CenterManuscripts.HilbertConjugateSingularity, Apache-2.0.
-- Original proof by @cokefishf, goldbach-proofs commit 076d1444019c386fc769222b4c6593df014644ba.

namespace Query24Galois

variable {F : Type} [Field F] [CharZero F]

private noncomputable def mvFinOneEquiv (R : Type*) [CommRing R] :
    MvPolynomial (Fin 1) R ≃+* Polynomial R where
  toFun := MvPolynomial.eval₂Hom (Polynomial.C : R →+* Polynomial R) (fun _ : Fin 1 => Polynomial.X)
  invFun := Polynomial.eval₂RingHom (MvPolynomial.C : R →+* MvPolynomial (Fin 1) R) (MvPolynomial.X (0 : Fin 1))
  left_inv f := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [map_mul, map_mul, hp]
      simp
  right_inv f := by
    induction f using Polynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n a _ => simp
  map_mul' := map_mul _
  map_add' := map_add _

private lemma isUnit_mv_iff_eq_C {R : Type*} [Field R] {u : MvPolynomial (Fin 2) R}
    (hu : IsUnit u) : ∃ c : R, c ≠ 0 ∧ u = MvPolynomial.C c := by
  let e := MvPolynomial.finSuccEquiv R 1
  have hu1 : IsUnit (e u) := hu.map e.toRingHom
  rcases Polynomial.isUnit_iff.mp hu1 with ⟨v, hv, heq1⟩
  have hv2 : IsUnit (mvFinOneEquiv R v) := hv.map (mvFinOneEquiv R).toRingHom
  rcases Polynomial.isUnit_iff.mp hv2 with ⟨c, hc, heq2⟩
  have hv_eq : v = MvPolynomial.C c := by
    apply (mvFinOneEquiv R).injective
    rw [← heq2]
    change Polynomial.C c = MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin 1 => Polynomial.X) (MvPolynomial.C c)
    rw [MvPolynomial.eval₂Hom_C]
  have hu_eq : u = MvPolynomial.C c := by
    apply e.injective
    rw [← heq1, hv_eq]
    exact (e.commutes c).symm
  exact ⟨c, hc.ne_zero, hu_eq⟩

private lemma eval_map_comp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : Fin 2 → R) (q : MvPolynomial (Fin 2) R) :
    MvPolynomial.eval (fun j => φ (v j)) (MvPolynomial.map φ q) = φ (MvPolynomial.eval v q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f j hf => simp [hf]

set_option maxHeartbeats 1600000 in
private lemma fixed_by_galois_mem_range (a : (AlgebraicClosure F))
    (hfix : ∀ σ : (AlgebraicClosure F) ≃ₐ[F] (AlgebraicClosure F), σ a = a) :
    ∃ x : F, algebraMap F (AlgebraicClosure F) x = a := by
  classical
  have ha : IsIntegral F a := Algebra.IsIntegral.isIntegral a
  let f : Polynomial F := minpoly F a
  have hf_irr : Irreducible f := minpoly.irreducible ha
  have hf_sep : f.Separable := hf_irr.separable
  let g : Polynomial (AlgebraicClosure F) := f.map (algebraMap F (AlgebraicClosure F))
  have hg_ne : g ≠ 0 := by
    intro h0
    have hf0 : f = 0 := Polynomial.map_injective (algebraMap F (AlgebraicClosure F)) (algebraMap F (AlgebraicClosure F)).injective (by simpa [g] using h0)
    exact minpoly.ne_zero ha hf0
  have hroots_eq : ∀ b ∈ g.roots, b = a := by
    intro b hb
    have hroot : g.IsRoot b := (Polynomial.mem_roots hg_ne).mp hb
    have haeval : Polynomial.aeval b f = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact hroot
    let pb := IntermediateField.adjoin.powerBasis ha
    have hgen : (pb.gen : (AlgebraicClosure F)) = a := congrArg Subtype.val (IntermediateField.adjoin.powerBasis_gen ha)
    have hmin : minpoly F pb.gen = f := by
      symm
      apply minpoly.unique F pb.gen (minpoly.monic ha)
      · apply (IntermediateField.adjoin F ({a} : Set (AlgebraicClosure F))).val.injective
        rw [map_zero]
        change (IntermediateField.adjoin F ({a} : Set (AlgebraicClosure F))).val (Polynomial.aeval pb.gen f) = 0
        rw [← Polynomial.aeval_algHom_apply]
        change Polynomial.aeval (pb.gen : (AlgebraicClosure F)) f = 0
        rw [hgen]
        exact minpoly.aeval F a
      · intro q hq_monic hq_eval
        have hqa : Polynomial.aeval a q = 0 := by
          have hq' := congrArg (IntermediateField.adjoin F ({a} : Set (AlgebraicClosure F))).val hq_eval
          rw [map_zero] at hq'
          change (IntermediateField.adjoin F ({a} : Set (AlgebraicClosure F))).val (Polynomial.aeval pb.gen q) = 0 at hq'
          rw [← Polynomial.aeval_algHom_apply] at hq'
          change Polynomial.aeval (pb.gen : (AlgebraicClosure F)) q = 0 at hq'
          rw [hgen] at hq'
          exact hq'
        exact Polynomial.degree_le_of_dvd (minpoly.dvd F a hqa) hq_monic.ne_zero
    let φ : IntermediateField.adjoin F ({a} : Set (AlgebraicClosure F)) →ₐ[F] (AlgebraicClosure F) :=
      pb.lift b (by rw [hmin]; exact haeval)
    let ψ : (AlgebraicClosure F) →ₐ[F] (AlgebraicClosure F) := φ.liftNormal (AlgebraicClosure F)
    let σ : (AlgebraicClosure F) ≃ₐ[F] (AlgebraicClosure F) := AlgEquiv.ofBijective ψ (AlgHom.normal_bijective F (AlgebraicClosure F) (AlgebraicClosure F) ψ)
    have hσa : σ a = b := by
      have hcomm := AlgHom.liftNormal_commutes φ (AlgebraicClosure F) pb.gen
      have hlift : φ pb.gen = b := pb.lift_gen b (by rw [hmin]; exact haeval)
      change ψ a = b
      rw [← hgen]
      simpa [ψ, hlift] using hcomm
    rw [← hσa, hfix σ]
  have hnodup : g.roots.Nodup := Polynomial.nodup_roots (hf_sep.map)
  have hcard_le : g.roots.card ≤ 1 := by
    rw [← Multiset.toFinset_card_of_nodup hnodup]
    have hsub : g.roots.toFinset ⊆ ({a} : Finset (AlgebraicClosure F)) := by
      intro b hb
      rw [Finset.mem_singleton]
      exact hroots_eq b (Multiset.mem_toFinset.mp hb)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hsplits : g.Splits := IsAlgClosed.splits g
  have hdeg_eq : g.natDegree = g.roots.card := hsplits.natDegree_eq_card_roots
  have hf_deg_eq : f.natDegree = g.natDegree := (Polynomial.natDegree_map (algebraMap F (AlgebraicClosure F))).symm
  have hf_deg_pos : 0 < f.natDegree := minpoly.natDegree_pos ha
  have hf_deg_one : f.natDegree = 1 := by omega
  have hmonic : f.Monic := minpoly.monic ha
  have hcoeff1 : f.coeff 1 = 1 := by
    rw [← hf_deg_one]
    exact hmonic.leadingCoeff
  have hf_form : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
  rw [hcoeff1, map_one, one_mul] at hf_form
  have h0 : Polynomial.aeval a f = 0 := minpoly.aeval F a
  rw [hf_form, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h0
  refine ⟨-(f.coeff 0), ?_⟩
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_left h0).symm

private lemma exists_preimage_map_of_galois_fixed (f : MvPolynomial (Fin 2) (AlgebraicClosure F))
    (hfix : ∀ σ : (AlgebraicClosure F) ≃ₐ[F] (AlgebraicClosure F), MvPolynomial.map σ.toRingHom f = f) :
    ∃ f₀ : MvPolynomial (Fin 2) F, MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f₀ = f := by
  have hcoeff : ∀ m : Fin 2 →₀ ℕ, ∃ x : F, algebraMap F (AlgebraicClosure F) x = f.coeff m := by
    intro m
    apply fixed_by_galois_mem_range
    intro σ
    have h := congrArg (fun q : MvPolynomial (Fin 2) (AlgebraicClosure F) => q.coeff m) (hfix σ)
    simpa [MvPolynomial.coeff_map] using h
  let f₀ : MvPolynomial (Fin 2) F :=
    ∑ m ∈ f.support, MvPolynomial.monomial m (Classical.choose (hcoeff m))
  refine ⟨f₀, ?_⟩
  dsimp [f₀]
  rw [map_sum]
  have hterm : ∀ m ∈ f.support,
      MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (MvPolynomial.monomial m (Classical.choose (hcoeff m))) =
        MvPolynomial.monomial m (f.coeff m) := by
    intro m _
    rw [MvPolynomial.map_monomial, Classical.choose_spec (hcoeff m)]
  rw [Finset.sum_congr rfl hterm]
  exact (MvPolynomial.as_sum f).symm

private lemma map_galois_rat_poly (σ : (AlgebraicClosure F) ≃ₐ[F] (AlgebraicClosure F)) (p : MvPolynomial (Fin 2) F) :
    MvPolynomial.map σ.toRingHom (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p) =
      MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p := by
  rw [MvPolynomial.map_map]
  have hring : σ.toRingHom.comp (algebraMap F (AlgebraicClosure F)) = algebraMap F (AlgebraicClosure F) := by
    ext x
    exact σ.commutes x
  rw [hring]

private lemma eval_map_galois_rat (σ : (AlgebraicClosure F) ≃ₐ[F] (AlgebraicClosure F)) (u : Fin 2 → F) (q : MvPolynomial (Fin 2) (AlgebraicClosure F)) :
    MvPolynomial.eval (fun j => algebraMap F (AlgebraicClosure F) (u j)) (MvPolynomial.map σ.toRingHom q) =
      σ (MvPolynomial.eval (fun j => algebraMap F (AlgebraicClosure F) (u j)) q) := by
  have h1 : (fun j => algebraMap F (AlgebraicClosure F) (u j)) = (fun j => σ.toRingHom (algebraMap F (AlgebraicClosure F) (u j))) := by
    funext j
    exact (σ.commutes (u j)).symm
  conv_lhs => rw [h1]
  exact eval_map_comp σ.toRingHom (fun j => algebraMap F (AlgebraicClosure F) (u j)) q

private lemma prime_map_galois (σ : (AlgebraicClosure F) ≃ₐ[F] (AlgebraicClosure F)) {q : MvPolynomial (Fin 2) (AlgebraicClosure F)} (hq : Prime q) :
    Prime (MvPolynomial.map σ.toRingHom q) := by
  let e : MvPolynomial (Fin 2) (AlgebraicClosure F) ≃+* MvPolynomial (Fin 2) (AlgebraicClosure F) :=
    MvPolynomial.mapEquiv (Fin 2) σ.toRingEquiv
  exact (MulEquiv.prime_iff e.toMulEquiv).mpr hq

end Query24Galois

set_option maxHeartbeats 3400000 in
private theorem noSmooth24 {F : Type} [Field F] [CharZero F] (p : MvPolynomial (Fin 2) F) : Irreducible p → ¬ Irreducible (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p) → ∀ u : Fin 2 → F, MvPolynomial.eval u p = 0 → ∀ i : Fin 2, MvPolynomial.eval u (MvPolynomial.pderiv i p) = 0 := by
  classical
  intro hp hred u hu i
  let ι : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  let P : MvPolynomial (Fin 2) (AlgebraicClosure F) := MvPolynomial.map ι p
  have hP0 : P ≠ 0 := by
    intro h0
    have hp0 : p = 0 := MvPolynomial.map_injective ι ι.injective (by simpa [P] using h0)
    exact hp.ne_zero hp0
  have hPu : MvPolynomial.eval (fun j => ι (u j)) P = 0 := by
    rw [Query24Galois.eval_map_comp ι u p, hu, map_zero]
  obtain ⟨s, hs_prime, hs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors P hP0
  rcases hs_assoc with ⟨w, hw⟩
  have hw_eval : MvPolynomial.eval (fun j => ι (u j)) (w : MvPolynomial (Fin 2) (AlgebraicClosure F)) ≠ 0 := by
    obtain ⟨c, hc0, hwc⟩ := Query24Galois.isUnit_mv_iff_eq_C w.isUnit
    rw [hwc, MvPolynomial.eval_C]
    exact hc0
  have hs_eval : MvPolynomial.eval (fun j => ι (u j)) s.prod = 0 := by
    have hprod : MvPolynomial.eval (fun j => ι (u j)) s.prod *
        MvPolynomial.eval (fun j => ι (u j)) (w : MvPolynomial (Fin 2) (AlgebraicClosure F)) = 0 := by
      rw [← map_mul, hw]
      exact hPu
    exact (mul_eq_zero.mp hprod).resolve_right hw_eval
  have hex_q : ∃ q ∈ s, MvPolynomial.eval (fun j => ι (u j)) q = 0 := by
    have hmap : (s.map (MvPolynomial.eval (fun j => ι (u j)))).prod = 0 := by
      rw [← map_multiset_prod]
      exact hs_eval
    rcases Multiset.prod_eq_zero_iff.mp hmap with hmem
    rcases Multiset.mem_map.mp hmem with ⟨q, hqs, hq0⟩
    exact ⟨q, hqs, hq0⟩
  rcases hex_q with ⟨q, hqs, hqu⟩
  have hq_prime : Prime q := hs_prime q hqs
  have hq_dvd_P : q ∣ P := by
    rw [← hw]
    exact dvd_mul_of_dvd_left (Multiset.dvd_prod hqs) _
  rcases hq_dvd_P with ⟨r, hr⟩
  have hq0 : q ≠ 0 := hq_prime.ne_zero
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hq0
  let c : AlgebraicClosure F := q.coeff m₀
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
  let q' : MvPolynomial (Fin 2) (AlgebraicClosure F) := MvPolynomial.C c⁻¹ * q
  let r' : MvPolynomial (Fin 2) (AlgebraicClosure F) := MvPolynomial.C c * r
  have hPr' : P = q' * r' := by
    dsimp [q', r']
    calc P = q * r := hr
      _ = (MvPolynomial.C c⁻¹ * MvPolynomial.C c) * (q * r) := by
            rw [← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
      _ = (MvPolynomial.C c⁻¹ * q) * (MvPolynomial.C c * r) := by ring
  have hCu : IsUnit (MvPolynomial.C c⁻¹ : MvPolynomial (Fin 2) (AlgebraicClosure F)) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hc0)).map MvPolynomial.C
  have hq'_prime : Prime q' := by
    have hassoc : Associated q q' := ⟨hCu.unit, by dsimp [q']; rw [mul_comm]⟩
    exact hassoc.prime hq_prime
  have hq'_irr : Irreducible q' := hq'_prime.irreducible
  have hr'_nu : ¬ IsUnit r' := by
    intro hru
    apply hred
    change Irreducible P
    rw [hPr']
    exact (associated_mul_unit_right q' r' hru).irreducible hq'_irr
  have hq'_coeff : q'.coeff m₀ = 1 := by
    dsimp [q']
    rw [MvPolynomial.coeff_C_mul]
    exact inv_mul_cancel₀ hc0
  have hq'_u : MvPolynomial.eval (fun j => ι (u j)) q' = 0 := by
    dsimp [q']
    rw [map_mul, hqu, mul_zero]
  have hr'_u : MvPolynomial.eval (fun j => ι (u j)) r' = 0 := by
    by_cases hgal : ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        MvPolynomial.map σ.toRingHom q' ≠ q'
    · rcases hgal with ⟨σ, hσne⟩
      let σq' := MvPolynomial.map σ.toRingHom q'
      have hσq'_prime : Prime σq' := Query24Galois.prime_map_galois σ hq'_prime
      have hσq'_dvd : σq' ∣ q' * r' := by
        refine ⟨MvPolynomial.map σ.toRingHom r', ?_⟩
        rw [← hPr', ← map_mul, ← hPr']
        exact (Query24Galois.map_galois_rat_poly σ p).symm
      rcases hσq'_prime.dvd_or_dvd hσq'_dvd with hdvd_q | hdvd_r
      · rcases hdvd_q with ⟨v, hv⟩
        rcases hq'_irr.isUnit_or_isUnit hv with huσ | huv
        · exact (hσq'_prime.not_isUnit huσ).elim
        · obtain ⟨d, hd0, hvd⟩ := Query24Galois.isUnit_mv_iff_eq_C huv
          have hcoeff_σ : σq'.coeff m₀ = 1 := by
            dsimp [σq']
            rw [MvPolynomial.coeff_map, hq'_coeff, map_one]
          have hcd : (1 : AlgebraicClosure F) = d := by
            have h := congrArg (fun f : MvPolynomial (Fin 2) (AlgebraicClosure F) => f.coeff m₀) hv
            rw [hq'_coeff, hvd, mul_comm, MvPolynomial.coeff_C_mul, hcoeff_σ, mul_one] at h
            exact h
          have hv1 : v = 1 := by
            rw [hvd, ← hcd, map_one]
          rw [hv1, mul_one] at hv
          exact (hσne hv.symm).elim
      · rcases hdvd_r with ⟨t, ht⟩
        rw [ht, map_mul]
        have hσq'_u : MvPolynomial.eval (fun j => ι (u j)) σq' = 0 := by
          change MvPolynomial.eval (fun j => algebraMap F (AlgebraicClosure F) (u j))
            (MvPolynomial.map σ.toRingHom q') = 0
          rw [Query24Galois.eval_map_galois_rat σ u q', hq'_u, map_zero]
        rw [hσq'_u, zero_mul]
    · push Not at hgal
      have hfix_r : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
          MvPolynomial.map σ.toRingHom r' = r' := by
        intro σ
        have hmul : q' * MvPolynomial.map σ.toRingHom r' = q' * r' := by
          calc q' * MvPolynomial.map σ.toRingHom r'
              = MvPolynomial.map σ.toRingHom q' * MvPolynomial.map σ.toRingHom r' := by rw [hgal σ]
            _ = MvPolynomial.map σ.toRingHom (q' * r') := (map_mul _ _ _).symm
            _ = MvPolynomial.map σ.toRingHom P := by rw [← hPr']
            _ = P := Query24Galois.map_galois_rat_poly σ p
            _ = q' * r' := hPr'
        exact mul_left_cancel₀ hq'_prime.ne_zero hmul
      obtain ⟨q₀, hq₀⟩ := Query24Galois.exists_preimage_map_of_galois_fixed q' hgal
      obtain ⟨r₀, hr₀⟩ := Query24Galois.exists_preimage_map_of_galois_fixed r' hfix_r
      have hp_fac : p = q₀ * r₀ := by
        apply MvPolynomial.map_injective ι ι.injective
        change P = MvPolynomial.map ι (q₀ * r₀)
        rw [map_mul, hq₀, hr₀, hPr']
      rcases hp.isUnit_or_isUnit hp_fac with huq₀ | hur₀
      · have huq' : IsUnit q' := by
          rw [← hq₀]
          exact huq₀.map (MvPolynomial.map ι)
        exact (hq'_irr.not_isUnit huq').elim
      · have hur' : IsUnit r' := by
          rw [← hr₀]
          exact hur₀.map (MvPolynomial.map ι)
        exact (hr'_nu hur').elim
  have hderivP : MvPolynomial.pderiv i P =
      q' * MvPolynomial.pderiv i r' + r' * MvPolynomial.pderiv i q' := by
    rw [hPr', Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hderiv_eval : MvPolynomial.eval (fun j => ι (u j)) (MvPolynomial.pderiv i P) = 0 := by
    let ev := MvPolynomial.eval (fun j => ι (u j))
    change ev (MvPolynomial.pderiv i P) = 0
    rw [hderivP, map_add, map_mul ev q' _, map_mul ev r' _]
    have hq0' : ev q' = 0 := hq'_u
    have hr0' : ev r' = 0 := hr'_u
    rw [hq0', hr0']
    ring
  have hderiv_rat : ι (MvPolynomial.eval u (MvPolynomial.pderiv i p)) = 0 := by
    rw [← Query24Galois.eval_map_comp ι u (MvPolynomial.pderiv i p),
      ← MvPolynomial.pderiv_map]
    exact hderiv_eval
  exact ι.injective (by rw [hderiv_rat, map_zero])


/- SPDX-License-Identifier: Apache-2.0
   Compatibility section adapted from verified modules in 
   CGandGameEngineLearner/goldbach-proofs, lean/Conjectures/CenterManuscripts.
   The witness and verification modules duplicate common declarations.
   Here we use the verified common definitions from FieldSystemVerification,
   transport just the two surjectivity lemmas and restrict the smooth
   reduction code to lemmas needed by the conic search. Source SHA-256:
   FieldSystemWitness e4ef31888fa36ca7896186099786a909340bc6e1e2ee1106795130935e70bc8e
   FieldSmoothReduction 4c8d046634c0932c7138506a52ad2f6bfc6012d354dc2c2ba3703f89a6495b0f
   FieldSmoothPointFromConic c06b6c244687f87f1ba127cd9288daf2caebc3d1598c681fbf136532247f4ea9
-/
namespace Query24Compat
open FieldSysCommon Computable Polynomial
noncomputable section
variable {K : Type} [Field K] [NumberField K] (a : K)
lemma pol_onto (p : Polynomial ℚ) : ∃ v, pol v = p := by
  by_cases h : p = 0
  · exact ⟨[], by simp [pol, h]⟩
  obtain ⟨v, hv⟩ := pol_onto p.divX
  exact ⟨p.coeff 0 :: v, by rw [pol_cons, hv, add_comm, Polynomial.divX_mul_X_add]⟩
termination_by p.degree
decreasing_by exact Polynomial.degree_divX_lt h

lemma val_onto (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) :
    Function.Surjective (val a) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at ha
  intro x
  obtain ⟨p, rfl⟩ := ha x
  obtain ⟨v, rfl⟩ := pol_onto p
  exact ⟨v, rfl⟩

end
end Query24Compat
/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
Finitely Generated Subrings, §4 (53bd725dcc), FieldSmoothReduction.
We adapt our earlier HighSingularMask proof of finiteness and avoidance
over the algebraic closure. The mask now has coefficients in the number
field itself. Two uses of the Nullstellensatz yield certificates there. -/

namespace SmoothCertificateQ24

open MvPolynomial
open scoped ENat

variable {K : Type} [Field K] [CharZero K]

-- Choose a monomial of positive degree in some variable. Its derivative is
-- nonzero and has strictly smaller degree in that variable.
private theorem select_partial (p : MvPolynomial (Fin 2) K) (hp : Irreducible p) :
    ∃ i : Fin 2, ¬ p ∣ pderiv i p := by
  classical
  have hex : ∃ m ∈ p.support, ∃ i, m i ≠ 0 := by
    by_contra! h
    have hc : p = C (p.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · subst m
        simp
      · rw [coeff_C_of_ne_zero hm]
        by_contra hne
        exact hm (Finsupp.ext fun i => h m (mem_support_iff.mpr hne) i)
    have hn : p.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hc
      exact hp.ne_zero hc
    exact hp.not_isUnit (isUnit_iff_eq_C_of_isReduced.mpr ⟨_, isUnit_iff_ne_zero.mpr hn, hc⟩)
  obtain ⟨m, hm, i, hi⟩ := hex
  have hd : pderiv i p ≠ 0 := by
    let n := m - Finsupp.single i 1
    have hne : (pderiv i p).coeff n ≠ 0 := by
      rw [coeff_pderiv, show n + Finsupp.single i 1 = m from
        Finsupp.sub_add_single_one_cancel hi]
      exact mul_ne_zero (mem_support_iff.mp hm) (by exact_mod_cast Nat.succ_ne_zero (n i))
    intro he
    simp [he] at hne
  have deg : (pderiv i p).degreeOf i < p.degreeOf i := by
    apply (degreeOf_lt_iff ((Nat.pos_of_ne_zero hi).trans_le
      (le_degreeOf_of_mem_support i hm))).mpr
    intro n hn
    have hmn : n + Finsupp.single i 1 ∈ p.support := by
      rw [mem_support_iff, coeff_pderiv] at hn
      exact mem_support_iff.mpr (left_ne_zero_of_mul hn)
    simpa using le_degreeOf_of_mem_support i hmn
  refine ⟨i, ?_⟩
  rintro ⟨q, hq⟩
  have hn : q ≠ 0 := by
    intro h
    exact hd (by rw [hq, h, mul_zero])
  rw [hq, degreeOf_mul_eq hp.ne_zero hn] at deg
  exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) deg

-- In the affine plane a prime strictly above (p) is already maximal.
omit [CharZero K] in
private theorem minimal_at (p d : MvPolynomial (Fin 2) K) (hp : Irreducible p)
    (hd : ¬ p ∣ d) (M : Ideal (MvPolynomial (Fin 2) K)) [M.IsPrime]
    (hle : Ideal.span ({p, d} : Set (MvPolynomial (Fin 2) K)) ≤ M) :
    M ∈ (Ideal.span ({p, d} : Set (MvPolynomial (Fin 2) K))).minimalPrimes := by
  refine ⟨⟨inferInstance, hle⟩, ?_⟩
  intro Q hQ hQM
  have : Q.IsPrime := hQ.1
  let P := Ideal.span ({p} : Set (MvPolynomial (Fin 2) K))
  have : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have bP : ⊥ < P := bot_lt_iff_ne_bot.mpr (by simpa [P] using hp.ne_zero)
  have pq : P < Q := by
    refine lt_of_le_not_ge (Q.span_singleton_le_iff_mem.mpr
      (hQ.2 (Ideal.subset_span (by simp)))) ?_
    intro h
    exact hd (Ideal.mem_span_singleton.mp (h (hQ.2 (Ideal.subset_span (by simp)))))
  by_contra h
  have qm := lt_of_le_not_ge hQM h
  have one : 1 ≤ P.height := by
    exact (le_add_self).trans (Ideal.height_add_one_le_of_lt_of_isPrime bP)
  have two : 2 ≤ Q.height :=
    (show (2 : ℕ∞) ≤ P.height + 1 by rw [show (2 : ℕ∞) = 1 + 1 by norm_num]; exact add_le_add one le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime pq)
  have three : 3 ≤ M.height :=
    (show (3 : ℕ∞) ≤ Q.height + 1 by rw [show (3 : ℕ∞) = 2 + 1 by norm_num]; exact add_le_add two le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime qm)
  have ub : (M.height : WithBot ℕ∞) ≤ 2 := by
    simpa [ringKrullDim_eq_zero_of_field] using M.height_le_ringKrullDim_of_isPrime
  have bad : (3 : WithBot ℕ∞) ≤ 2 :=
    (show (3 : WithBot ℕ∞) ≤ M.height by
      rw [show (3 : WithBot ℕ∞) = ↑(3 : ℕ∞) by rfl]
      exact WithBot.coe_le_coe.mpr three).trans ub
  norm_num at bad

private theorem singular (p : MvPolynomial (Fin 2) K) (hp : Irreducible p) :
    {x : Fin 2 → K | aeval x p = 0 ∧ ∀ i, aeval x (pderiv i p) = 0}.Finite := by
  obtain ⟨i, hi⟩ := select_partial p hp
  let I := Ideal.span ({p, pderiv i p} : Set (MvPolynomial (Fin 2) K))
  refine Set.Finite.of_injOn (f := fun x => vanishingIdeal K {x}) ?_ ?_
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I)
  · intro x hx
    apply minimal_at p (pderiv i p) hp hi
    rw [Ideal.span_le]
    intro r hr
    apply (mem_vanishingIdeal_singleton_iff x r).mpr
    rcases Set.mem_insert_iff.mp hr with h | h
    · exact h.symm ▸ hx.1
    · exact (Set.mem_singleton_iff.mp h).symm ▸ hx.2 i
  · intro x _ y _ he
    change vanishingIdeal K {x} = vanishingIdeal K {y} at he
    funext j
    have h : X j - C (x j) ∈ vanishingIdeal K {x} := by
      rw [mem_vanishingIdeal_singleton_iff]
      simp
    rw [he, mem_vanishingIdeal_singleton_iff] at h
    simpa [sub_eq_zero, eq_comm] using h

private noncomputable def line {K : Type} [Field K] (x : K) :
    MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  aeval ![Polynomial.C x, Polynomial.X]

private lemma line_sub {K : Type} [Field K] (x : K) (P : MvPolynomial (Fin 2) K) :
    (X 0 - C x) ∣ P - Polynomial.aeval (X 1) (line x P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [line]
  | add P Q hP hQ =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hP hQ
  | mul_X P i hP =>
    have hX : (X 0 - C x : MvPolynomial (Fin 2) K) ∣
        X i - Polynomial.aeval (X 1) (line x (X i)) := by
      fin_cases i <;> simp [line]
    rw [map_mul, map_mul]
    rw [show P * X i - Polynomial.aeval (X 1) (line x P) *
        Polynomial.aeval (X 1) (line x (X i)) =
        (P - Polynomial.aeval (X 1) (line x P)) * X i +
        Polynomial.aeval (X 1) (line x P) *
          (X i - Polynomial.aeval (X 1) (line x (X i))) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hP _) (dvd_mul_of_dvd_right hX _)

private lemma line_ne_zero {K : Type} [Field K] (P : MvPolynomial (Fin 2) K)
    (hP : Irreducible P) (u : Fin 2 → K)
    (hu : ∀ i : Fin 2, aeval u (pderiv i P) = 0) (x : K) : line x P ≠ 0 := by
  intro hz
  have hd := line_sub x P
  rw [hz, map_zero, sub_zero] at hd
  obtain ⟨Q,hQ⟩ := hd
  have hnu : ¬ IsUnit (X 0 - C x : MvPolynomial (Fin 2) K) := by
    intro he
    have hn := (he.map (aeval ![x,x])).ne_zero
    simp at hn
  have hunit := (hP.isUnit_or_isUnit hQ).resolve_left hnu
  obtain ⟨a,ha,rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hunit
  have he := hu 0
  rw [hQ, pderiv_mul, map_sub, pderiv_X_self, pderiv_C, pderiv_C] at he
  apply ha.ne_zero
  simpa using he

private theorem safe {K : Type} [Field K] [CharZero K] (P : MvPolynomial (Fin 2) K)
    (hP : Irreducible P) (u : Fin 2 → K)
    (hu : ∀ i : Fin 2, aeval u (pderiv i P) = 0) (s : Set K) (hs : s.Finite) :
    ∃ c : ℤ, ∀ x ∈ s, aeval ![x,(c : K)] P ≠ 0 := by
  have hf : (⋃ x ∈ s, (line x P).rootSet K).Finite :=
    hs.biUnion fun x _ => (line x P).rootSet_finite K
  have hb : ((fun c : ℤ => (c : K)) ⁻¹' (⋃ x ∈ s, (line x P).rootSet K)).Finite :=
    hf.preimage Int.cast_injective.injOn
  obtain ⟨c,hc⟩ := hb.exists_notMem
  refine ⟨c, fun x hx hxy => hc ?_⟩
  refine Set.mem_iUnion₂.mpr ⟨x, hx, Polynomial.mem_rootSet.mpr ⟨line_ne_zero P hP u hu x, ?_⟩⟩
  change Polynomial.aeval (c : K) (aeval ![Polynomial.C x, Polynomial.X] P) = 0
  have e : (fun i => Polynomial.aeval (c : K) (![Polynomial.C x, Polynomial.X] i)) =
      ![x,(c : K)] := by
    funext i
    fin_cases i <;> simp
  rw [MvPolynomial.comp_aeval_apply, e]
  exact hxy

private lemma mask (p : MvPolynomial (Fin 2) K)
    (hp : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p)) :
    ∃ (h : Polynomial K) (c : K), h ≠ 0 ∧
      (∀ z : Fin 2 → AlgebraicClosure K, aeval z p = 0 →
        (∀ i, aeval z (pderiv i p) = 0) → Polynomial.aeval (z 0) h = 0) ∧
      (∀ x : AlgebraicClosure K, Polynomial.aeval x h = 0 →
        aeval ![x,algebraMap K (AlgebraicClosure K) c] p ≠ 0) := by
  classical
  let L := AlgebraicClosure K
  let P := MvPolynomial.map (algebraMap K L) p
  let S := {z : Fin 2 → L | aeval z P = 0 ∧ ∀ i, aeval z (pderiv i P) = 0}
  have lift (z : Fin 2 → L) (q : MvPolynomial (Fin 2) K) :
      aeval z (MvPolynomial.map (algebraMap K L) q) = aeval z q :=
    eval_map (algebraMap K L) z q
  have mem (z : Fin 2 → L) (hz : aeval z p = 0)
      (hd : ∀ i, aeval z (pderiv i p) = 0) : z ∈ S := by
    refine ⟨(lift z p).trans hz, fun i => ?_⟩
    unfold P
    rw [pderiv_map, lift, hd]
  by_cases hS : S.Nonempty
  · obtain ⟨u, hu⟩ := hS
    have hs : S.Finite := singular P hp
    have alg (x : L) : ∃ q : Polynomial K, q ≠ 0 ∧ Polynomial.aeval x q = 0 :=
      Algebra.IsAlgebraic.isAlgebraic x
    choose q hq eq using alg
    let h := ∏ z ∈ hs.toFinset, q (z 0)
    have hh : h ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ => hq _
    obtain ⟨c,hc⟩ := safe P hp u hu.2 (h.rootSet L) (h.rootSet_finite L)
    refine ⟨h,(c : K),hh,?_,?_⟩
    · intro z hz hd
      unfold h
      rw [map_prod]
      exact Finset.prod_eq_zero (hs.mem_toFinset.mpr (mem z hz hd)) (eq _)
    · intro x hx he
      apply hc x (Polynomial.mem_rootSet.mpr ⟨hh,hx⟩)
      rw [map_intCast] at he
      exact (lift _ p).trans he
  · exact ⟨1,0,one_ne_zero,fun z hz hd => (hS ⟨z, mem z hz hd⟩).elim,
      fun _ h => (one_ne_zero (by simpa only [map_one] using h :
        (1 : AlgebraicClosure K) = 0)).elim⟩

omit [CharZero K] in
private lemma power_in (I : Ideal (MvPolynomial (Fin 2) K)) (g : MvPolynomial (Fin 2) K)
    (hg : ∀ z ∈ zeroLocus (AlgebraicClosure K) I, aeval z g = 0) :
    ∃ n : ℕ, g ^ n ∈ I := by
  apply Ideal.mem_radical_iff.mp
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K)]
  exact mem_vanishingIdeal_iff.mpr hg

theorem certificate {K : Type} [Field K] [NumberField K] (p : MvPolynomial (Fin 2) K)
    (hp : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p)) :
    ∃ (h : MvPolynomial (Fin 2) K) (c : K)
      (u v w b d : MvPolynomial (Fin 2) K), h ≠ 0 ∧
      h = aeval ![X 0,(0 : MvPolynomial (Fin 2) K)] h ∧
      h = u*p + v*pderiv 0 p + w*pderiv 1 p ∧
      (1 : MvPolynomial (Fin 2) K) = b*h + d*aeval ![X 0,C c] p := by
  obtain ⟨f, c, hf, kill, avoid⟩ := mask p hp
  let L := AlgebraicClosure K
  let g := Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) f
  have hg : g ≠ 0 := fun e => MvPolynomial.transcendental_X K (0 : Fin 2) ⟨f, hf, e⟩
  have eg (z : Fin 2 → L) : aeval z g = Polynomial.aeval (z 0) f := by
    unfold g
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
  let I := Ideal.span ({p,pderiv 0 p,pderiv 1 p} : Set (MvPolynomial (Fin 2) K))
  have van (z : Fin 2 → L) (hz : z ∈ zeroLocus L I) : aeval z g = 0 := by
    rw [eg]
    apply kill z (hz p (Ideal.subset_span (by simp)))
    intro i
    apply hz
    apply Ideal.subset_span
    fin_cases i <;> simp
  obtain ⟨n,hn⟩ := power_in I g van
  obtain ⟨u,t,ht,eq⟩ := Ideal.mem_span_insert.mp hn
  obtain ⟨v,w,hvw⟩ := Ideal.mem_span_pair.mp ht
  let r : MvPolynomial (Fin 2) K := aeval ![X 0,C c] p
  let J := Ideal.span ({g^n,r} : Set (MvPolynomial (Fin 2) K))
  have empty (z : Fin 2 → L) (hz : z ∈ zeroLocus L J) :
      aeval z (1 : MvPolynomial (Fin 2) K) = 0 := by
    have e := hz (g^n) (Ideal.subset_span (by simp))
    rw [map_pow, eg] at e
    have e' := hz r (Ideal.subset_span (by simp))
    have sub : (fun i => aeval z (![X 0,C c] i : MvPolynomial (Fin 2) K)) =
        ![z 0,algebraMap K L c] := by
      funext i
      fin_cases i <;> simp
    unfold r at e'
    rw [MvPolynomial.comp_aeval_apply, sub] at e'
    exact (avoid (z 0) (Classical.byContradiction fun h => pow_ne_zero n h e) e').elim
  obtain ⟨m,hm⟩ := power_in J 1 empty
  rw [one_pow] at hm
  obtain ⟨b,d,hbd⟩ := Ideal.mem_span_pair.mp hm
  refine ⟨g^n,c,u,v,w,b,d,pow_ne_zero n hg,?_,?_,hbd.symm⟩
  · unfold g
    rw [map_pow, ← Polynomial.aeval_algHom_apply, aeval_X] <;> rfl
  · rw [eq, ← hvw, add_assoc]

end SmoothCertificateQ24

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
   Finitely Generated Subrings, §§2–4, 53bd725dcc, paper/sections/classification.tex.
   We use MaskPrime.preserve and MaskPrime.shear_eval by @carl-joseph-lee,
   HighMaskIrreducible, sub_4fdc7d689a392ff850d34f43857d61d9.
   The chain rule and fibre specializations generalize our local drafts for HighMaskSmooth
   and SingleGenusOneBranch. The certificate supplies a Bézout
   identity ensuring that each deleted vertical fibre is finite. -/

namespace SmoothCertificateQ24

open MvPolynomial
variable {K : Type} [Field K]

def locus (p : MvPolynomial (Fin 2) K) : Set (K × K) :=
  {z | aeval ![z.1,z.2] p = 0}

private abbrev Plane (K : Type) [Field K] := MvPolynomial (Fin 2) K

private lemma fixed_eval {h : Plane K} (fixed : h = aeval ![X 0,(0 : Plane K)] h)
    {L : Type} [Field L] [Algebra K L] (x y : L) :
    aeval ![x,y] h = aeval ![x,(0 : L)] h := by
  calc
    _ = aeval ![x,y] (aeval ![X 0,(0 : Plane K)] h) := congrArg (aeval ![x,y]) fixed
    _ = _ := by
      rw [MvPolynomial.comp_aeval_apply]
      have ha : (fun i => aeval ![x,y] (![X 0,(0 : Plane K)] i)) = ![x,(0 : L)] := by
        funext i
        fin_cases i <;> simp
      rw [ha]

private lemma safeAt {p h b d : Plane K} {c : K}
    (avoid : (1 : Plane K) = b*h + d*aeval ![X 0,C c] p)
    {L : Type} [Field L] [Algebra K L] (x : L)
    (hx : aeval ![x,(0 : L)] h = 0) : aeval ![x,algebraMap K L c] p ≠ 0 := by
  intro e
  have hc : (fun i => aeval ![x,(0 : L)] (![X 0,C c] i : Plane K)) =
      ![x,algebraMap K L c] := by
    funext i
    fin_cases i <;> simp
  have u := congrArg (aeval ![x,(0 : L)]) avoid
  rw [map_one, map_add, map_mul, map_mul, MvPolynomial.comp_aeval_apply, hc, hx,
    e, mul_zero, mul_zero, zero_add] at u
  exact one_ne_zero u

private lemma prime [NumberField K] {p h b d : Plane K} {c : K}
    (hp : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p))
    (hn : h ≠ 0) (fixed : h = aeval ![X 0,(0 : Plane K)] h)
    (avoid : (1 : Plane K) = b*h + d*aeval ![X 0,C c] p) :
    Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K))
      (aeval ![X 0,C c+h*X 1] p)) := by
  let L := AlgebraicClosure K
  let j := algebraMap K L
  have cast (r : Plane K) (x y : L) :
      aeval ![x,y] (MvPolynomial.map j r) = aeval ![x,y] r := by
    rw [aeval_eq_eval, eval_map, aeval_def]
  have nz : MvPolynomial.map j h ≠ 0 := by
    intro eq
    exact hn (map_injective j j.injective (eq.trans (map_zero _).symm))
  change Irreducible (MvPolynomial.map j (bind₁ ![X 0,C c+h*X 1] p))
  have g : (fun i => MvPolynomial.map j (![X 0,C c+h*X 1] i)) =
      ![X 0,C (j c) + MvPolynomial.map j h * X 1] := by
    funext i
    fin_cases i <;> simp
  rw [map_bind₁, g]
  refine MaskPrime.preserve (j c) (fun x : L => aeval ![x,(0 : L)] h)
    (fun x y => (cast h x y).trans (fixed_eval fixed x y)) nz hp ?_
  intro x hx
  rw [cast]
  exact safeAt avoid x hx

private lemma chain (g : Fin 2 → Plane K) (i : Fin 2) (p : Plane K) :
    pderiv i (bind₁ g p) =
      bind₁ g (pderiv 0 p) * pderiv i (g 0) +
      bind₁ g (pderiv 1 p) * pderiv i (g 1) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp => fin_cases j <;> simp [hp, pderiv_X] <;> ring

private lemma regular {p h u v w : Plane K} {c : K}
    (fixed : h = aeval ![X 0,(0 : Plane K)] h)
    (sing : h = u*p + v*pderiv 0 p + w*pderiv 1 p) (x y : K)
    (hx : aeval ![x,(0 : K)] h ≠ 0)
    (hz : aeval ![x,c + aeval ![x,(0 : K)] h * y] p = 0) :
    ∃ i : Fin 2, aeval ![x,y] (pderiv i (aeval ![X 0,C c+h*X 1] p)) ≠ 0 := by
  let g : Fin 2 → Plane K := ![X 0,C c+h*X 1]
  let t := c + aeval ![x,(0 : K)] h * y
  have dh : pderiv 1 h = 0 := by
    calc
      _ = pderiv 1 (bind₁ ![X 0,(0 : Plane K)] h) := congrArg (pderiv 1) fixed
      _ = 0 := by rw [chain]; simp [pderiv_X]
  have ev (r : Plane K) : aeval ![x,y] (bind₁ g r) = aeval ![x,t] r := by
    exact (MaskPrime.shear_eval h c x y r).trans (by rw [fixed_eval fixed x y])
  by_contra bad
  have vanish (i : Fin 2) : aeval ![x,y] (pderiv i (bind₁ g p)) = 0 := by
    by_contra hi
    exact bad ⟨i, hi⟩
  have vy := vanish 1
  rw [chain, map_add, map_mul, map_mul, ev, ev] at vy
  have py : aeval ![x,t] (pderiv 1 p) = 0 := by
    apply (mul_eq_zero.mp (_ : aeval ![x,t] (pderiv 1 p) * aeval ![x,(0 : K)] h = 0)).resolve_right hx
    simpa [g, pderiv_mul, pderiv_X, dh, fixed_eval fixed x y] using vy
  have vx := vanish 0
  rw [chain, map_add, map_mul, map_mul, ev, ev, py, zero_mul, add_zero] at vx
  have px : aeval ![x,t] (pderiv 0 p) = 0 := by simpa [g] using vx
  have mask := congrArg (aeval ![x,t]) sing
  change aeval ![x,t] p = 0 at hz
  rw [fixed_eval fixed x t, map_add, map_add, map_mul, map_mul, map_mul, px, py, hz,
    mul_zero, mul_zero, mul_zero, zero_add, zero_add] at mask
  exact hx mask

private lemma deleted {p h : Plane K} {c : K}
    (hn : h ≠ 0) (fixed : h = aeval ![X 0,(0 : Plane K)] h)
    (avoid : ∀ x : K, aeval ![x,(0 : K)] h = 0 → aeval ![x,c] p ≠ 0) :
    {z ∈ locus p | aeval ![z.1,(0 : K)] h = 0}.Finite := by
  let H : Polynomial K := aeval ![Polynomial.X,(0 : Polynomial K)] h
  have hH {B : Type} [CommSemiring B] [Algebra K B] (x : B) :
      Polynomial.aeval x H = aeval ![x,(0 : B)] h := by
    unfold H
    rw [MvPolynomial.comp_aeval_apply]
    have hc : (fun i => Polynomial.aeval x (![Polynomial.X,(0 : Polynomial K)] i)) =
        ![x,(0 : B)] := by
      funext i
      fin_cases i <;> simp
    rw [hc]
  have nH : H ≠ 0 := by
    intro he
    apply hn
    exact fixed.trans ((hH (X 0 : Plane K)).symm.trans (by rw [he, map_zero]))
  let fibre (x : K) : Polynomial K := aeval ![Polynomial.C x,Polynomial.X] p
  have spec (x y : K) : Polynomial.aeval y (fibre x) = aeval ![x,y] p := by
    unfold fibre
    rw [MvPolynomial.comp_aeval_apply]
    have hc : (fun i => Polynomial.aeval y (![Polynomial.C x,Polynomial.X] i)) = ![x,y] := by
      funext i
      fin_cases i <;> simp
    rw [hc]
  have hf : (⋃ x ∈ H.rootSet K, Prod.mk x '' (fibre x).rootSet K).Finite :=
    (H.rootSet_finite K).biUnion fun x _ =>
      ((fibre x).rootSet_finite K).image (Prod.mk x)
  refine hf.subset ?_
  rintro ⟨x,y⟩ ⟨hp,hx⟩
  have nz : fibre x ≠ 0 := by
    intro he
    exact avoid x hx ((spec x c).symm.trans (by rw [he, map_zero]))
  exact Set.mem_iUnion₂.mpr ⟨x, Polynomial.mem_rootSet.mpr ⟨nH,(hH x).trans hx⟩, y,
    Polynomial.mem_rootSet.mpr ⟨nz,(spec x y).trans hp⟩, rfl⟩

theorem sound [NumberField K] (p h : MvPolynomial (Fin 2) K) (c : K)
    (u v w b d : MvPolynomial (Fin 2) K)
    (hp : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p))
    (hn : h ≠ 0) (fixed : h = aeval ![X 0,(0 : MvPolynomial (Fin 2) K)] h)
    (sing : h = u*p + v*pderiv 0 p + w*pderiv 1 p)
    (avoid : (1 : MvPolynomial (Fin 2) K) = b*h + d*aeval ![X 0,C c] p) :
    let q := aeval ![X 0,C c+h*X 1] p
    Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) q) ∧
      (∀ z ∈ locus q, ∃ i : Fin 2, aeval ![z.1,z.2] (pderiv i q) ≠ 0) ∧
      ((locus p).Infinite ↔ (locus q).Infinite) := by
  intro q
  let m (x : K) := aeval ![x,(0 : K)] h
  have ha (x : K) (hx : m x = 0) : aeval ![x,c] p ≠ 0 := by
    simpa using safeAt avoid x hx
  have eq (x y : K) : aeval ![x,y] q = aeval ![x,c + m x * y] p :=
    (MaskPrime.shear_eval h c x y p).trans (by rw [fixed_eval fixed x y])
  have nz (x y : K) (hz : (x,y) ∈ locus q) : m x ≠ 0 := by
    intro hx
    change aeval ![x,y] q = 0 at hz
    rw [eq, hx, zero_mul, add_zero] at hz
    exact ha x hx hz
  refine ⟨prime hp hn fixed avoid, ?_, ?_⟩
  · rintro ⟨x,y⟩ hz
    exact regular fixed sing x y (nz x y hz) ((eq x y).symm.trans hz)
  constructor
  · intro inf fin
    apply inf
    refine ((fin.image (fun z => (z.1,c + m z.1 * z.2))).union (deleted hn fixed ha)).subset ?_
    rintro ⟨x,y⟩ hxy
    by_cases hx : m x = 0
    · exact Or.inr ⟨hxy,hx⟩
    have recov : c + m x * ((y-c)/m x) = y := by rw [mul_div_cancel₀ _ hx, add_sub_cancel]
    refine Or.inl ⟨(x,(y-c)/m x), ?_, Prod.ext rfl recov⟩
    change aeval ![x,(y-c)/m x] q = 0
    rw [eq, recov]
    exact hxy
  · intro inf fin
    apply inf
    refine (fin.image (fun z => (z.1,(z.2-c)/m z.1))).subset ?_
    rintro ⟨x,y⟩ hxy
    refine ⟨(x,c + m x * y), (eq x y).symm.trans hxy, Prod.ext rfl ?_⟩
    change (c + m x * y - c) / m x = y
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (nz x y hxy)]

end SmoothCertificateQ24

/- Source: Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number
   Fields and Finitely Generated Subrings, §4 (53bd725dcc).
   Verified goldbach.tech modules in lean/Conjectures/CenterManuscripts:
   FieldAnisotropicMerge.lean, sparse multiplication, scaling and their
   evaluation and computability laws (SHA-256
   bf5092a4412d561869c663cfcdc0dd94bd3d7fde521dc9536547719345f58f6d).
   FieldPowerCanonical.lean, FieldPowerCanonicalAux.foldC (SHA-256
   206afded3fb7327b113f1539a13fafb932600807d4b65eb4751bcdf83b34e1b7).
   We represent differentiation by repeating the decremented monomial. -/

namespace SmoothCertificateQ24
open MvPolynomial
open FieldAnisotropicMergeAux (times scale scaleA)

abbrev A := List ℚ
abbrev P := List (A × ℕ × ℕ)

noncomputable def pol (v : A) : Polynomial ℚ :=
  (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 :
    ℚ × ℕ → Polynomial ℚ)).sum

noncomputable def val {K : Type} [Field K] [NumberField K] (a : K) (v : A) : K :=
  Polynomial.aeval a (pol v)

noncomputable def H {K : Type} [Field K] [NumberField K] (a : K) (p : P) :
    MvPolynomial (Fin 2) K :=
  (p.map (fun t => C (val a t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2)).sum

def dx (p : P) : P :=
  p.flatMap fun t => List.replicate t.2.1 (t.1, t.2.1 - 1, t.2.2)

def dy (p : P) : P :=
  p.flatMap fun t => List.replicate t.2.2 (t.1, t.2.1, t.2.2 - 1)

section Programs
open Primrec

private theorem copiesP : Primrec₂ (fun t : A × ℕ × ℕ => fun n : ℕ => List.replicate n t) := by
  have h := Primrec.nat_rec (g := fun t : A × ℕ × ℕ => fun u : ℕ × P => t :: u.2)
    (const []) (list_cons.comp fst (snd.comp snd)).to₂
  refine h.of_eq ?_
  intro t n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact congrArg (List.cons t) ih

theorem dxC : Computable dx := by
  have term : Primrec (fun t : A × ℕ × ℕ =>
      List.replicate t.2.1 (t.1, t.2.1 - 1, t.2.2)) :=
    copiesP.comp (fst.pair ((nat_sub.comp (fst.comp snd) (const 1)).pair (snd.comp snd)))
      (fst.comp snd)
  exact (list_flatMap Primrec.id (term.comp snd).to₂).to_comp

theorem dyC : Computable dy := by
  have term : Primrec (fun t : A × ℕ × ℕ =>
      List.replicate t.2.2 (t.1, t.2.1, t.2.2 - 1)) :=
    copiesP.comp (fst.pair ((fst.comp snd).pair (nat_sub.comp (snd.comp snd) (const 1))))
      (snd.comp snd)
  exact (list_flatMap Primrec.id (term.comp snd).to₂).to_comp

end Programs
variable {K : Type} [Field K] [NumberField K] (a : K)

theorem eval_H (p : P) (x : Fin 2 → K) :
    eval x (H a p) = FieldAnisotropicMergeAux.evalP a p (x 0) (x 1) := by
  simp [H, FieldAnisotropicMergeAux.evalP, map_list_sum, Function.comp_def, val, pol,
    FieldAnisotropicMergeAux.val, FieldAnisotropicMergeAux.pol]

theorem H_times (p q : P) : H a (times p q) = H a p * H a q := by
  apply MvPolynomial.funext
  intro x
  rw [map_mul, eval_H, eval_H, eval_H, FieldAnisotropicMergeAux.eval_times]

theorem H_append (p q : P) : H a (p ++ q) = H a p + H a q := by
  simp [H]

theorem H_scale (p : P) : H a (scale (-1) p) = -H a p := by
  apply MvPolynomial.funext
  intro x
  rw [map_neg, eval_H, eval_H, FieldAnisotropicMergeAux.eval_scale, map_neg, map_one, neg_one_mul]

theorem H_scaleA (c : A) (p : P) : H a (scaleA c p) = C (val a c) * H a p := by
  apply MvPolynomial.funext
  intro x
  rw [map_mul, eval_H, eval_H, eval_C, FieldAnisotropicMergeAux.eval_scaleA]
  rfl

private theorem H_cons (t : A × ℕ × ℕ) (p : P) :
    H a (t :: p) = C (val a t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2 + H a p := by
  simp [H]

private theorem H_copies (n : ℕ) (t : A × ℕ × ℕ) :
    H a (List.replicate n t) =
      (n : MvPolynomial (Fin 2) K) * (C (val a t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2) := by
  simp [H, List.sum_replicate, nsmul_eq_mul]

theorem H_dx (p : P) : H a (dx p) = pderiv 0 (H a p) := by
  induction p with
  | nil => simp [dx,H]
  | cons t p ih =>
    change H a (List.replicate t.2.1 (t.1,t.2.1-1,t.2.2) ++ dx p) = _
    rw [H_append, H_copies, ih, H_cons, map_add, pderiv_mul, pderiv_mul, pderiv_pow,
      pderiv_pow, pderiv_C, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring

theorem H_dy (p : P) : H a (dy p) = pderiv 1 (H a p) := by
  induction p with
  | nil => simp [dy,H]
  | cons t p ih =>
    change H a (List.replicate t.2.2 (t.1,t.2.1,t.2.2-1) ++ dy p) = _
    rw [H_append, H_copies, ih, H_cons, map_add, pderiv_mul, pderiv_mul, pderiv_pow,
      pderiv_pow, pderiv_C, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    ring

end SmoothCertificateQ24

/- For coded field elements we use the verified Query24Compat.val_onto
   from FieldSystemWitness. FieldWholePlaneTest tests identities by
   evaluation at all pairs over the (infinite) field. Both modules are in
   CGandGameEngineLearner/goldbach-proofs, lean/Conjectures/CenterManuscripts. -/
namespace SmoothCertificateQ24
open MvPolynomial
noncomputable section

variable {K : Type} [Field K] [NumberField K]
theorem Hval (a : K) (p : P) (u : K × K) :
    aeval ![u.1,u.2] (H a p) =
    (p.map (fun t => val a t.1 * u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum := by
  simp [H,map_list_sum,List.map_map,Function.comp_def]

theorem identTest :
    ∃ z : A × P → Bool, Computable z ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤ →
      ∀ p, z (l,p) = true ↔ H a p = 0 := by
  classical
  obtain ⟨f,cf,sf⟩ := Conjectures.CenterManuscripts.FieldWholePlaneTest
  refine ⟨fun t => f (t.1,[t.2]),cf.comp (Computable.fst.pair
    (Computable.list_cons.comp Computable.snd (Computable.const []))),?_⟩
  intro K _ _ a l hl p
  refine Iff.trans (sf K a l hl [p]) ?_
  simp only [Set.eq_univ_iff_forall,Set.mem_setOf_eq,List.mem_singleton,forall_eq]
  constructor
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    have hx : x = ![x 0,x 1] := by funext i; fin_cases i <;> rfl
    rw [hx]
    exact (Hval a p (x 0,x 1)).trans (h (x 0,x 1))
  · intro he u
    exact (Hval a p u).symm.trans (by rw [he,map_zero])

theorem ontoH (a : K) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) :
    Function.Surjective (H a) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C x =>
    obtain ⟨v,hv⟩ := Query24Compat.val_onto a ha x
    change val a v = x at hv
    exact ⟨[(v,0,0)],by simp [H,hv]⟩
  | add p q hp hq =>
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    exact ⟨u ++ v,by simp [H]⟩
  | mul_X p i hp =>
    obtain ⟨u,rfl⟩ := hp
    fin_cases i
    · change ∃ v, H a v = H a u * X 0
      refine ⟨u.map (fun t => (t.1,t.2.1+1,t.2.2)),?_⟩
      induction u with
      | nil => simp [H]
      | cons t u ih =>
        unfold H at *
        simp only [List.map_cons,List.sum_cons,add_mul,ih,pow_succ]
        ring
    · change ∃ v, H a v = H a u * X 1
      refine ⟨u.map (fun t => (t.1,t.2.1,t.2.2+1)),?_⟩
      induction u with
      | nil => simp [H]
      | cons t u ih =>
        unfold H at *
        simp only [List.map_cons,List.sum_cons,add_mul,ih,pow_succ]
        ring
end
end SmoothCertificateQ24

namespace SmoothCertificateQ24
open FieldAnisotropicMergeAux (times scale timesC scaleC)
open Computable MvPolynomial
noncomputable section
def difference (f g : P) : P := f ++ scale (-1) g
end
end SmoothCertificateQ24

/- SPDX-License-Identifier: Apache-2.0 -/
/-
Smooth base-field point search and anisotropic conic obstruction certification
for geometrically integral, geometrically rational affine plane curves over
number fields, assuming a diagonal conic solubility oracle.
Reuses verified modules FieldPlaceAffineModel, FieldSmoothRationalInfinite,
FieldSmoothReduction, FieldSystemWitness, and FieldAnisotropicMerge.
-/

namespace FieldSmoothConicQ24

open MvPolynomial
open scoped nonZeroDivisors

noncomputable section

private lemma irred_of_map {K : Type} [Field K] (p : MvPolynomial (Fin 2) K)
    (hi : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p)) :
    Irreducible p := by
  let f := algebraMap K (AlgebraicClosure K)
  have reflect (q : MvPolynomial (Fin 2) K) (hq : IsUnit (MvPolynomial.map f q)) : IsUnit q := by
    obtain ⟨h₁, h₂⟩ := isUnit_iff_totalDegree_of_isReduced.mp hq
    rw [coeff_map, isUnit_iff_ne_zero, map_ne_zero_iff _ f.injective] at h₁
    rw [totalDegree_eq_zero_iff_eq_C, coeff_map, ← map_C] at h₂
    exact isUnit_iff_eq_C_of_isReduced.mpr
      ⟨_, isUnit_iff_ne_zero.mpr h₁, map_injective f f.injective h₂⟩
  refine ⟨fun hu => hi.not_isUnit (hu.map _), fun a b he => ?_⟩
  rw [he, map_mul] at hi
  exact (hi.isUnit_or_isUnit rfl).imp (reflect a) (reflect b)

private lemma plane_kernel {K L : Type} [Field K] [Field L] [Algebra K L]
    (p : MvPolynomial (Fin 2) K) (v : Fin 2 → L)
    (hi : Irreducible p) (hp : aeval v p = 0) (hv : ∃ i, Transcendental K (v i))
    (q : MvPolynomial (Fin 2) K) (hq : aeval v q = 0) : p ∣ q := by
  let R := MvPolynomial (Fin 2) K
  let I := Ideal.span ({p} : Set R)
  have : I.IsPrime := (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
  let π := Ideal.Quotient.mk I
  let f : (R ⧸ I) →ₐ[K] L := Ideal.Quotient.liftₐ I (aeval v) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, hp, zero_mul])
  have eq (a : R) : f (π a) = aeval v a := rfl
  by_contra h
  have hq0 : π q ≠ 0 := fun hh => h (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hh))
  let J := Ideal.span ({π q} : Set (R ⧸ I))
  have small : Module.Finite K ((R ⧸ I) ⧸ J) := by
    apply (Module.finite_iff_krullDimLE_zero (R := K) (A := ((R ⧸ I) ⧸ J))).mpr
    rw [Ring.krullDimLE_iff, Nat.cast_zero]
    have a := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hi.ne_zero)
    have b := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hq0)
    have hd : ringKrullDim R = 2 := by
      unfold R
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDimZero_iff_ringKrullDim_eq_zero.mp (inferInstance : Ring.KrullDimLE 0 K)]
      norm_num [Nat.card_eq_fintype_card]
    have cancel : ∀ x y : WithBot ℕ∞, x + 1 ≤ y + 1 → x ≤ y :=
      fun _ _ => (WithBot.add_le_add_iff_right' (c := 1)
        (show (1 : WithBot ℕ∞) ≠ ⊥ from @WithBot.coe_ne_bot ℕ∞ 1)
        (fun e => ENat.one_ne_top (WithBot.coe_injective e))).mp
    apply cancel
    apply cancel
    exact (add_le_add b le_rfl).trans (a.trans (by rw [hd]; norm_num))
  let g : ((R ⧸ I) ⧸ J) →ₐ[K] L := Ideal.Quotient.liftₐ J f (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, eq, hq, zero_mul])
  obtain ⟨i, hi'⟩ := hv
  have halg : IsAlgebraic K (Ideal.Quotient.mk J (π (X i))) :=
    isAlgebraic_iff_isIntegral.mpr (Algebra.IsIntegral.isIntegral _)
  apply hi'
  rw [← aeval_X (R := K) v i]
  exact halg.algHom g

private lemma anisotropic_of_no_affine_sol {K : Type} [Field K] [CharZero K]
    {r s : K} (hr : r ≠ 0) (hno : ¬ ∃ x y : K, x ^ 2 - r * y ^ 2 = s) :
    ∀ x y z : K, -x ^ 2 + r * y ^ 2 + s * z ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  intro x y z h
  by_cases hz : z = 0
  · subst hz
    have hxy : x ^ 2 = r * y ^ 2 := by linear_combination -h
    by_cases hy : y = 0
    · subst hy
      have hx : x = 0 := by simpa using hxy
      exact ⟨hx, rfl, rfl⟩
    · exfalso
      apply hno
      let t : K := x / y
      have ht2 : t ^ 2 = r := by
        dsimp [t]
        field_simp [hy]
        linear_combination hxy
      have ht : t ≠ 0 := fun h0 => hr (by rw [← ht2, h0]; norm_num)
      refine ⟨(s + 1) / 2, (s - 1) / (2 * t), ?_⟩
      rw [← ht2]
      field_simp [ht]
      ring
  · exfalso
    apply hno
    refine ⟨x / z, y / z, ?_⟩
    field_simp [hz]
    linear_combination -h

private lemma degreeOf_eq_zero_iff_pderiv_eq_zero {K : Type} [Field K] [CharZero K]
    (i : Fin 2) (p : MvPolynomial (Fin 2) K) :
    p.degreeOf i = 0 ↔ pderiv i p = 0 := by
  classical
  constructor
  · intro hdeg
    ext n
    rw [coeff_pderiv]
    have hcoeff : p.coeff (n + Finsupp.single i 1) = 0 := by
      by_contra hc
      have hle := le_degreeOf_of_mem_support i (mem_support_iff.mpr hc)
      rw [hdeg] at hle
      simp at hle
    simp [hcoeff]
  · intro hpd
    rw [degreeOf_eq_sup]
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro m hm
    by_contra hne
    have hmi : m i ≠ 0 := by omega
    let n := m - Finsupp.single i 1
    have hsum : n + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hmi
    have hzero : (pderiv i p).coeff n = 0 := by simp [hpd]
    rw [coeff_pderiv, hsum] at hzero
    have hnz : p.coeff m ≠ 0 := mem_support_iff.mp hm
    have hsucc : ((n i : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n i)
    exact mul_ne_zero hnz hsucc hzero

private lemma not_dvd_of_bezout_pderiv {K : Type} [Field K] [CharZero K]
    {f D A_c B_c E : MvPolynomial (Fin 2) K} {j : Fin 2}
    (hE_ne : E ≠ 0) (hbez : A_c * D + B_c * f = E)
    (hE_pd : pderiv j E = 0) (hf_pd : pderiv j f ≠ 0) :
    ¬ f ∣ D := by
  rintro ⟨q, rfl⟩
  have hE_eq : E = f * (A_c * q + B_c) := by rw [← hbez]; ring
  have hf_ne : f ≠ 0 := fun h0 => hE_ne (by rw [hE_eq, h0, zero_mul])
  have hq_ne : A_c * q + B_c ≠ 0 := fun h0 => hE_ne (by rw [hE_eq, h0, mul_zero])
  have hdegE : E.degreeOf j = 0 := (degreeOf_eq_zero_iff_pderiv_eq_zero j E).mpr hE_pd
  have hdegf : f.degreeOf j ≠ 0 := fun h0 => hf_pd ((degreeOf_eq_zero_iff_pderiv_eq_zero j f).mp h0)
  rw [hE_eq, degreeOf_mul_eq hf_ne hq_ne] at hdegE
  omega

private def toPP (K : Type) [Field K] : MvPolynomial (Fin 2) K →+* Polynomial (Polynomial K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X, Polynomial.X]

private def fromPP (K : Type) [Field K] : Polynomial (Polynomial K) →+* MvPolynomial (Fin 2) K :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

private lemma toPP_eval₂_X0 {K : Type} [Field K] (r : Polynomial K) :
    toPP K (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) r) = Polynomial.C r := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    simp only [map_mul, map_pow, toPP, eval₂Hom_C, eval₂Hom_X', RingHom.comp_apply,
      Matrix.cons_val_zero]
    rw [← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]

private lemma toPP_fromPP {K : Type} [Field K] (q : Polynomial (Polynomial K)) :
    toPP K (fromPP K q) = q := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr => simp only [map_add, hp, hr]
  | monomial n r =>
    rw [fromPP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow,
      toPP_eval₂_X0]
    have hX1 : toPP K (X 1) = Polynomial.X := by simp [toPP]
    rw [hX1, Polynomial.C_mul_X_pow_eq_monomial]

private lemma fromPP_toPP {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) :
    fromPP K (toPP K p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [toPP, fromPP]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    fin_cases i <;> simp [toPP, fromPP]

private def mvEquivPolyPoly (K : Type) [Field K] :
    MvPolynomial (Fin 2) K ≃+* Polynomial (Polynomial K) where
  toFun := toPP K
  invFun := fromPP K
  left_inv := fromPP_toPP
  right_inv := toPP_fromPP
  map_mul' := (toPP K).map_mul
  map_add' := (toPP K).map_add

private lemma irred_map_ringEquiv {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) {a : R} (ha : Irreducible a) : Irreducible (e a) := by
  refine ⟨fun hu => ha.not_isUnit (by simpa using hu.map e.symm), fun x y hxy => ?_⟩
  have h : a = e.symm x * e.symm y := by
    have := congrArg e.symm hxy
    simpa using this
  exact (ha.isUnit_or_isUnit h).imp
    (fun hx => by simpa using hx.map e) (fun hy => by simpa using hy.map e)

private lemma pderiv_one_fromPP_C {K : Type} [Field K] (r : Polynomial K) :
    pderiv 1 (fromPP K (Polynomial.C r)) = 0 := by
  rw [fromPP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    simp only [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_pow,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero]

private lemma clear_denom_poly {K : Type} [Field K] (h : Polynomial (RatFunc K)) :
    ∃ (d : Polynomial K) (hR : Polynomial (Polynomial K)),
      d ≠ 0 ∧
      Polynomial.C (algebraMap (Polynomial K) (RatFunc K) d) * h =
        hR.map (algebraMap (Polynomial K) (RatFunc K)) := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, pR, hd₁, hpR⟩ := hp
    obtain ⟨d₂, qR, hd₂, hqR⟩ := hq
    refine ⟨d₁ * d₂, Polynomial.C d₂ * pR + Polynomial.C d₁ * qR, mul_ne_zero hd₁ hd₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul]
    linear_combination
      Polynomial.C (algebraMap (Polynomial K) (RatFunc K) d₂) * hpR +
      Polynomial.C (algebraMap (Polynomial K) (RatFunc K) d₁) * hqR
  | monomial n x =>
    refine ⟨x.denom, Polynomial.monomial n x.num, RatFunc.denom_ne_zero x, ?_⟩
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
    congr 1
    have hd : algebraMap (Polynomial K) (RatFunc K) x.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr
        (RatFunc.denom_ne_zero x)
    calc
      algebraMap (Polynomial K) (RatFunc K) x.denom * x =
          algebraMap (Polynomial K) (RatFunc K) x.denom *
            (algebraMap (Polynomial K) (RatFunc K) x.num /
              algebraMap (Polynomial K) (RatFunc K) x.denom) := by
        rw [RatFunc.num_div_denom]
      _ = algebraMap (Polynomial K) (RatFunc K) x.num := mul_div_cancel₀ _ hd

private lemma exists_bezout_of_not_dvd_y {K : Type} [Field K] [CharZero K]
    {f D : MvPolynomial (Fin 2) K} (hf : Irreducible f) (hf1 : pderiv 1 f ≠ 0)
    (hndvd : ¬ f ∣ D) :
    ∃ A_c B_c E : MvPolynomial (Fin 2) K,
      E ≠ 0 ∧ pderiv 1 E = 0 ∧ A_c * D + B_c * f = E := by
  classical
  let e := mvEquivPolyPoly K
  let fR : Polynomial (Polynomial K) := e f
  let dR : Polynomial (Polynomial K) := e D
  have hfR : Irreducible fR := irred_map_ringEquiv e hf
  have hdeg_pos : fR.natDegree ≠ 0 := by
    intro h0
    have hC : fR = Polynomial.C (fR.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hf_eq : f = fromPP K (Polynomial.C (fR.coeff 0)) := by
      have := congrArg e.symm hC
      simpa [e, fR, mvEquivPolyPoly, fromPP_toPP] using this
    exact hf1 (hf_eq.symm ▸ pderiv_one_fromPP_C (fR.coeff 0))
  have hprim : fR.IsPrimitive := by
    intro r hr
    obtain ⟨q, hq⟩ := hr
    rcases hfR.isUnit_or_isUnit hq with hCr | hqu
    · exact Polynomial.isUnit_C.mp hCr
    · exfalso
      have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
      have hle : fR.natDegree ≤ (Polynomial.C r).natDegree + q.natDegree := by
        rw [hq]; exact Polynomial.natDegree_mul_le
      rw [Polynomial.natDegree_C, hq0, add_zero] at hle
      exact hdeg_pos (Nat.eq_zero_of_le_zero hle)
  let ι : Polynomial (Polynomial K) →+* Polynomial (RatFunc K) :=
    Polynomial.mapRingHom (algebraMap (Polynomial K) (RatFunc K))
  have hι_inj : Function.Injective ι :=
    Polynomial.map_injective _ (IsFractionRing.injective (Polynomial K) (RatFunc K))
  have hfL : Irreducible (ι fR) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp hfR
  have hndvdL : ¬ ι fR ∣ ι dR := by
    rintro ⟨h, hh⟩
    obtain ⟨c, hR, hc, hch⟩ := clear_denom_poly h
    have heq : ι (Polynomial.C c * dR) = ι (fR * hR) := by
      change (Polynomial.C c * dR).map (algebraMap (Polynomial K) (RatFunc K)) =
        (fR * hR).map (algebraMap (Polynomial K) (RatFunc K))
      simp only [Polynomial.map_mul, Polynomial.map_C]
      change Polynomial.C (algebraMap (Polynomial K) (RatFunc K) c) * ι dR =
        ι fR * hR.map (algebraMap (Polynomial K) (RatFunc K))
      rw [hh, ← hch]
      ring
    have hdvdR : fR ∣ Polynomial.C c * dR := ⟨hR, hι_inj heq⟩
    have hprime : Prime fR := UniqueFactorizationMonoid.irreducible_iff_prime.mp hfR
    rcases hprime.dvd_or_dvd hdvdR with hdvdC | hdvdD
    · obtain ⟨u, hu⟩ := hdvdC
      have hCc_ne : (Polynomial.C c : Polynomial (Polynomial K)) ≠ 0 :=
        Polynomial.C_ne_zero.mpr hc
      have hu_ne : u ≠ 0 := fun h0 => hCc_ne (by rw [hu, h0, mul_zero])
      have hdeg := congrArg Polynomial.natDegree hu
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hfR.ne_zero hu_ne] at hdeg
      omega
    · obtain ⟨u, hu⟩ := hdvdD
      apply hndvd
      refine ⟨e.symm u, ?_⟩
      have := congrArg e.symm hu
      simpa [dR, fR] using this
  have hcop : IsCoprime (ι fR) (ι dR) := by
    let g := EuclideanDomain.gcd (ι fR) (ι dR)
    have hgf : g ∣ ι fR := EuclideanDomain.gcd_dvd_left (ι fR) (ι dR)
    have hgd : g ∣ ι dR := EuclideanDomain.gcd_dvd_right (ι fR) (ι dR)
    obtain ⟨q, hq⟩ := hgf
    have hgu : IsUnit g := by
      rcases hfL.isUnit_or_isUnit hq with h1 | h2
      · exact h1
      · exfalso
        apply hndvdL
        obtain ⟨u, hu⟩ := h2.exists_right_inv
        have hfg : ι fR ∣ g := ⟨u, by rw [hq, mul_assoc, hu, mul_one]⟩
        exact dvd_trans hfg hgd
    obtain ⟨invg, hinvg⟩ := hgu.exists_right_inv
    refine ⟨EuclideanDomain.gcdA (ι fR) (ι dR) * invg,
      EuclideanDomain.gcdB (ι fR) (ι dR) * invg, ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab (ι fR) (ι dR)
    linear_combination -invg * hab + hinvg
  obtain ⟨vL, uL, huv⟩ := hcop
  obtain ⟨c₁, uR, hc₁, huR⟩ := clear_denom_poly uL
  obtain ⟨c₂, vR, hc₂, hvR⟩ := clear_denom_poly vL
  have hbezL : ι (Polynomial.C c₂ * uR * dR + Polynomial.C c₁ * vR * fR) =
      ι (Polynomial.C (c₁ * c₂)) := by
    have hmap (q : Polynomial (Polynomial K)) :
        ι q = q.map (algebraMap (Polynomial K) (RatFunc K)) := rfl
    rw [hmap, hmap]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul]
    rw [← hmap dR, ← hmap fR, ← huR, ← hvR]
    linear_combination
      Polynomial.C (algebraMap (Polynomial K) (RatFunc K) c₁) *
      Polynomial.C (algebraMap (Polynomial K) (RatFunc K) c₂) * huv
  have hbezR : (Polynomial.C c₂ * uR) * dR + (Polynomial.C c₁ * vR) * fR =
      Polynomial.C (c₁ * c₂) := hι_inj hbezL
  refine ⟨e.symm (Polynomial.C c₂ * uR), e.symm (Polynomial.C c₁ * vR),
    e.symm (Polynomial.C (c₁ * c₂)), ?_, ?_, ?_⟩
  · intro h0
    have hC0 : (Polynomial.C (c₁ * c₂) : Polynomial (Polynomial K)) = 0 := by
      have := congrArg e h0
      simpa using this
    exact mul_ne_zero hc₁ hc₂ (Polynomial.C_eq_zero.mp hC0)
  · exact pderiv_one_fromPP_C (c₁ * c₂)
  · have := congrArg e.symm hbezR
    simpa [dR, fR] using this

private lemma pderiv_rename_swap {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) :
    pderiv 1 (rename (Equiv.swap (0 : Fin 2) 1) p) =
      rename (Equiv.swap (0 : Fin 2) 1) (pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · simp [hp]
    · simp [pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), hp]

private lemma exists_bezout_of_not_dvd {K : Type} [Field K] [CharZero K]
    {f D : MvPolynomial (Fin 2) K} (hf : Irreducible f) (hndvd : ¬ f ∣ D) :
    ∃ (axis : Bool) (A_c B_c E : MvPolynomial (Fin 2) K),
      E ≠ 0 ∧ A_c * D + B_c * f = E ∧
      (if axis then pderiv 0 E = 0 ∧ pderiv 0 f ≠ 0
       else pderiv 1 E = 0 ∧ pderiv 1 f ≠ 0) := by
  by_cases hf1 : pderiv 1 f ≠ 0
  · obtain ⟨A_c, B_c, E, hE, hE1, hbez⟩ := exists_bezout_of_not_dvd_y hf hf1 hndvd
    exact ⟨false, A_c, B_c, E, hE, hbez, by simp [hE1, hf1]⟩
  · push Not at hf1
    have hf0 : pderiv 0 f ≠ 0 := by
      intro hf0
      have hd0 := (degreeOf_eq_zero_iff_pderiv_eq_zero 0 f).mpr hf0
      have hd1 := (degreeOf_eq_zero_iff_pderiv_eq_zero 1 f).mpr hf1
      have hvars : f.vars = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        apply mem_vars_iff_degreeOf_ne_zero.mp hi
        fin_cases i
        · exact hd0
        · exact hd1
      have hC := vars_eq_empty_iff_eq_C.mp hvars
      have hnz : f.coeff 0 ≠ 0 := fun h0 => hf.ne_zero (by rw [hC, h0, map_zero])
      exact hf.not_isUnit (isUnit_iff_eq_C_of_isReduced.mpr ⟨_, isUnit_iff_ne_zero.mpr hnz, hC⟩)
    let sw := renameEquiv K (Equiv.swap (0 : Fin 2) 1)
    have hsw_inv : ∀ q : MvPolynomial (Fin 2) K, sw (sw q) = q := by
      intro q
      change rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) q) = q
      rw [rename_rename]
      have hcomp : (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = id := by
        funext i; exact Equiv.swap_apply_self _ _ _
      rw [hcomp, rename_id]
      rfl
    have hswf : Irreducible (sw f) := irred_map_ringEquiv sw.toRingEquiv hf
    have hswf1 : pderiv 1 (sw f) ≠ 0 := by
      intro h0
      rw [show sw f = rename (Equiv.swap (0 : Fin 2) 1) f from rfl, pderiv_rename_swap] at h0
      exact hf0 (sw.injective (h0.trans (map_zero _).symm))
    have hswndvd : ¬ sw f ∣ sw D := by
      rintro ⟨q, hq⟩
      apply hndvd
      refine ⟨sw q, ?_⟩
      have := congrArg sw hq
      rw [map_mul, hsw_inv, hsw_inv] at this
      exact this
    obtain ⟨A_c, B_c, E, hE, hE1, hbez⟩ := exists_bezout_of_not_dvd_y hswf hswf1 hswndvd
    refine ⟨true, sw A_c, sw B_c, sw E, ?_, ?_, ?_⟩
    · intro h0
      exact hE (sw.injective (h0.trans (map_zero _).symm))
    · have := congrArg sw hbez
      rw [map_add, map_mul, map_mul, hsw_inv, hsw_inv] at this
      exact this
    · refine ⟨?_, hf0⟩
      apply sw.injective
      rw [map_zero]
      change rename (Equiv.swap (0 : Fin 2) 1) (pderiv 0 (sw E)) = 0
      rw [← pderiv_rename_swap]
      change pderiv 1 (sw (sw E)) = 0
      rw [hsw_inv, hE1]

private lemma smooth_nonempty_of_infinite {K : Type} [Field K] [NumberField K]
    (f : MvPolynomial (Fin 2) K)
    (hf : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f))
    (hinf : {u : K × K | aeval ![u.1, u.2] f = 0}.Infinite) :
    ∃ u : K × K, aeval ![u.1, u.2] f = 0 ∧ ∃ i : Fin 2, aeval ![u.1, u.2] (pderiv i f) ≠ 0 := by
  obtain ⟨h, c, u, v, w, b, d, hn, hfix, hsing, havoid⟩ := SmoothCertificateQ24.certificate f hf
  have hsound := SmoothCertificateQ24.sound f h c u v w b d hf hn hfix hsing havoid
  let q := aeval ![X 0, C c + h * X 1] f
  have hqinf : (SmoothCertificateQ24.locus q).Infinite := hsound.2.2.mp hinf
  obtain ⟨⟨x, y⟩, hxy⟩ := hqinf.nonempty
  have hfeval (a b' : K) : aeval ![a, b'] h = aeval ![a, (0 : K)] h := by
    conv_lhs => rw [hfix]
    rw [comp_aeval_apply]
    have hc : (fun i => aeval ![a, b'] (![X 0, (0 : MvPolynomial (Fin 2) K)] i)) = ![a, (0 : K)] := by
      funext i; fin_cases i <;> simp
    rw [hc]
  let m : K := aeval ![x, (0 : K)] h
  let t : K := c + m * y
  have hqt : aeval ![x, y] q = aeval ![x, t] f := by
    dsimp only [q]
    rw [comp_aeval_apply]
    have hc : (fun i => aeval ![x, y] (![X 0, C c + h * X 1] i)) = ![x, t] := by
      funext i
      fin_cases i
      · simp
      · change aeval ![x, y] (C c + h * X 1) = t
        rw [map_add, map_mul, aeval_C, aeval_X, hfeval x y]
        rfl
    rw [hc]
  have hft : aeval ![x, t] f = 0 := hqt.symm.trans hxy
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hfc : aeval ![x, c] f = 0 := by
      have ht_eq : t = c := by simp [t, hm0]
      rwa [ht_eq] at hft
    have h1 := congrArg (aeval ![x, (0 : K)]) havoid
    have hc : (fun i => aeval ![x, (0 : K)] (![X 0, C c] i : MvPolynomial (Fin 2) K)) = ![x, c] := by
      funext i; fin_cases i <;> simp
    rw [map_one, map_add, map_mul, map_mul, comp_aeval_apply, hc, hfc, mul_zero, add_zero] at h1
    change (1 : K) = aeval ![x, (0 : K)] b * m at h1
    rw [hm0, mul_zero] at h1
    exact one_ne_zero h1
  refine ⟨(x, t), hft, ?_⟩
  by_contra hall
  push Not at hall
  have h0 := congrArg (aeval ![x, t]) hsing
  rw [hfeval x t, map_add, map_add, map_mul, map_mul, map_mul, hft, hall 0, hall 1,
    mul_zero, mul_zero, mul_zero, add_zero, add_zero] at h0
  exact hm_ne h0

private lemma no_smooth_point_of_obstructs {K : Type} [Field K] [CharZero K]
    (f : MvPolynomial (Fin 2) K)
    (hf : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f))
    (v : FieldSmoothRatInf.Chart K) (hv : aeval v f = 0)
    (ht : ∃ i, Transcendental (FieldSmoothRatInf.AC K) (v i))
    (hob : FieldSmoothRatInf.obstructs (FieldSmoothRatInf.coords v))
    (u : K × K) (hu : aeval ![u.1, u.2] f = 0)
    (hsm : ∃ i : Fin 2, aeval ![u.1, u.2] (pderiv i f) ≠ 0) : False := by
  have hfirr : Irreducible f := irred_of_map f hf
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {f}
  have : I.IsPrime := (Ideal.span_singleton_prime hfirr.ne_zero).mpr hfirr.prime
  let R := MvPolynomial (Fin 2) K ⧸ I
  let q : MvPolynomial (Fin 2) K →ₐ[K] R := Ideal.Quotient.mkₐ K I
  let x : Fin 2 → R := fun i => q (X i)
  have gen : Algebra.adjoin K (Set.range x) = ⊤ := by
    change Algebra.adjoin K (Set.range (q ∘ X)) = ⊤
    rw [Set.range_comp, ← AlgHom.map_adjoin, adjoin_range_X]
    apply top_unique
    intro a _
    obtain ⟨r, hr⟩ := Ideal.Quotient.mkₐ_surjective K I a
    exact ⟨r, Algebra.mem_top, hr⟩
  let fv : R →ₐ[K] FieldSmoothRatInf.Geo K := Ideal.Quotient.liftₐ I (aeval v) (fun r hr => by
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [map_mul, hv, zero_mul])
  have hfv (i : Fin 2) : fv (x i) = v i := by
    change aeval v (X i : MvPolynomial (Fin 2) K) = v i
    exact aeval_X _ _
  have tr : ¬ (IsAlgebraic K (x 0) ∧ IsAlgebraic K (x 1)) := by
    rintro ⟨h0, h1⟩
    obtain ⟨i, hti⟩ := ht
    have hxi : IsAlgebraic K (x i) := by fin_cases i <;> assumption
    have hviK : IsAlgebraic K (v i) := by
      rw [← hfv i]
      exact hxi.algHom fv
    exact hti (hviK.ringHom_of_comp_eq (algebraMap K (FieldSmoothRatInf.AC K))
      (RingHom.id (FieldSmoothRatInf.Geo K)) (algebraMap K (FieldSmoothRatInf.AC K)).injective
      (RingHom.ext fun c => by
        change algebraMap (FieldSmoothRatInf.AC K) (FieldSmoothRatInf.Geo K)
            (algebraMap K (FieldSmoothRatInf.AC K) c) =
          algebraMap K (FieldSmoothRatInf.Geo K) c
        rw [← IsScalarTower.algebraMap_apply K (FieldSmoothRatInf.AC K) (FieldSmoothRatInf.Geo K)]))
  have ep : aeval x f = 0 := by
    change aeval (fun i => q (X i)) f = 0
    rw [← comp_aeval_apply, aeval_X_left_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
  let F := FractionRing R
  let j := IsScalarTower.toAlgHom K R F
  let y : Fin 2 → F := fun i => j (x i)
  have yp : aeval ![y 0, y 1] f = 0 := by
    have eq : ![y 0, y 1] = fun i => j (x i) := by funext i; fin_cases i <;> rfl
    rw [eq, ← comp_aeval_apply, ep, map_zero]
  have down (i : Fin 2) (h : IsAlgebraic K (y i)) : IsAlgebraic K (x i) := by
    obtain ⟨r, hr, er⟩ := h
    refine ⟨r, hr, IsFractionRing.injective R F ?_⟩
    change j (Polynomial.aeval (x i) r) = j 0
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    exact er
  have yt : ¬ (IsAlgebraic K (y 0) ∧ IsAlgebraic K (y 1)) :=
    fun h => tr ⟨down 0 h.1, down 1 h.2⟩
  let z : Fin 2 → K := ![u.1, u.2]
  have van : ∀ r ∈ I, aeval z r = 0 := by
    intro r hr
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [map_mul, hu, zero_mul]
  let e : R →ₐ[K] K := Ideal.Quotient.liftₐ I (aeval z) van
  have ex : e ∘ x = z := by
    funext i
    change aeval z (X i : MvPolynomial (Fin 2) K) = _
    exact aeval_X _ _
  have reg : ∃ i : Fin 2, aeval (e ∘ x) (pderiv i f) ≠ 0 := by
    rw [ex]
    exact hsm
  obtain ⟨t, ht0, he0, hdiv⟩ := FAff.localParam x gen tr e f ep reg
  obtain ⟨w, hw, hval, ρ, _⟩ := FAff.liftPlace (F := F) e t ht0 he0 hdiv
  exact FieldSmoothRatInf.place_excludes_obstructs f hf v hv ht (y 0) (y 1) yp yt ⟨w, hw, hval⟩ ρ hob

section SearchEngine

open Computable

abbrev A := List ℚ
abbrev P := List (A × ℕ × ℕ)
abbrev TriA := A × A × A
abbrev ObsWitness := (A × A) × (List P × Bool × ℕ)
abbrev Trial := Bool × (A × A) × ObsWitness

def encTriA (x : TriA) : ℕ :=
  @Encodable.encode TriA (inferInstance : Primcodable TriA).toEncodable x

def encBool (b : Bool) : ℕ :=
  @Encodable.encode Bool (inferInstance : Primcodable Bool).toEncodable b

private lemma exists_conic_code {f : TriA →. Bool} (hf : Partrec f) :
    ∃ code : Nat.Partrec.Code,
      ∀ (x : TriA) (b : Bool),
        b ∈ f x ↔ ∃ k : ℕ, code.evaln k (encTriA x) = some (encBool b) := by
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp hf
  refine ⟨code, fun x b => ?_⟩
  have heval : code.eval (encTriA x) = (f x).map encBool := by
    rw [hcode]
    change Part.bind (@Encodable.decode TriA (inferInstance : Primcodable TriA).toEncodable
      (encTriA x)) (fun a => (f a).map encBool) = (f x).map encBool
    rw [encTriA, @Encodable.encodek TriA (inferInstance : Primcodable TriA).toEncodable x]
    simp
  constructor
  · intro hb
    have hm : encBool b ∈ code.eval (encTriA x) := by
      rw [heval]
      exact Part.mem_map encBool hb
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hm
    exact ⟨k, Option.mem_def.mp hk⟩
  · rintro ⟨k, hk⟩
    have hm : encBool b ∈ code.eval (encTriA x) :=
      Nat.Partrec.Code.evaln_complete.mpr ⟨k, Option.mem_def.mpr hk⟩
    rw [heval] at hm
    obtain ⟨b', hb', hbe⟩ := (Part.mem_map_iff encBool).mp hm
    have heq : b' = b :=
      @Encodable.encode_injective Bool (inferInstance : Primcodable Bool).toEncodable _ _ hbe
    exact heq ▸ hb'

def smoothTest (l : A) (p : P) (u : A × A) : Bool :=
  FieldSysCommon.evalZero l p u.1 u.2 &&
  !(FieldSysCommon.evalZero l (SmoothCertificateQ24.dx p) u.1 u.2 &&
    FieldSysCommon.evalZero l (SmoothCertificateQ24.dy p) u.1 u.2)

def obsTest (code : Nat.Partrec.Code) (z : A × P → Bool)
    (inp : A × P) (w : ObsWitness) : Bool :=
  let l := inp.1
  let p := inp.2
  let b := w.1.1
  let c := w.1.2
  let ps := w.2.1
  let D := ps.getD 0 []
  let Nx := ps.getD 1 []
  let Ny := ps.getD 2 []
  let Qdiv := ps.getD 3 []
  let Acof := ps.getD 4 []
  let Bcof := ps.getD 5 []
  let Epol := ps.getD 6 []
  let axis := w.2.2.1
  let steps := w.2.2.2
  let conicLHS :=
    FieldAnisotropicMergeAux.times Nx Nx ++
    FieldAnisotropicMergeAux.scale (-1)
      (FieldAnisotropicMergeAux.scaleA b (FieldAnisotropicMergeAux.times Ny Ny)) ++
    FieldAnisotropicMergeAux.scale (-1)
      (FieldAnisotropicMergeAux.scaleA c (FieldAnisotropicMergeAux.times D D))
  let conicRHS := FieldAnisotropicMergeAux.times Qdiv p
  let bezLHS :=
    FieldAnisotropicMergeAux.times Acof D ++ FieldAnisotropicMergeAux.times Bcof p
  (!FieldSysCommon.isZeroA l b) &&
  (!FieldSysCommon.isZeroA l c) &&
  z (l, SmoothCertificateQ24.difference conicLHS conicRHS) &&
  (!z (l, Epol)) &&
  z (l, SmoothCertificateQ24.difference bezLHS Epol) &&
  (cond axis
    (z (l, SmoothCertificateQ24.dx Epol) && !z (l, SmoothCertificateQ24.dx p))
    (z (l, SmoothCertificateQ24.dy Epol) && !z (l, SmoothCertificateQ24.dy p))) &&
  decide (code.evaln steps (encTriA (l, b, c)) = some (encBool false))

def trialTest (code : Nat.Partrec.Code) (z : A × P → Bool)
    (inp : A × P) (t : Trial) : Bool :=
  cond t.1 (smoothTest inp.1 inp.2 t.2.1) (obsTest code z inp t.2.2)

def extract (t : Trial) : Option (A × A) :=
  cond t.1 (some t.2.1) none

private lemma extractC : Computable extract :=
  Computable.cond fst (Primrec.option_some.to_comp.comp (fst.comp snd)) (const none)

private lemma smoothTestC : Computable (fun t : (A × P) × (A × A) => smoothTest t.1.1 t.1.2 t.2) := by
  let T := (A × P) × (A × A)
  have hl : Computable (fun t : T => t.1.1) := fst.comp fst
  have hp : Computable (fun t : T => t.1.2) := snd.comp fst
  have hu : Computable (fun t : T => t.2) := snd
  have hev0 := FieldSysCommon.evalZeroC.comp (hl.pair (hp.pair hu))
  have hevx := FieldSysCommon.evalZeroC.comp (hl.pair ((SmoothCertificateQ24.dxC.comp hp).pair hu))
  have hevy := FieldSysCommon.evalZeroC.comp (hl.pair ((SmoothCertificateQ24.dyC.comp hp).pair hu))
  have hcomb := Primrec.and.to_comp.comp hev0
    (Primrec.not.to_comp.comp (Primrec.and.to_comp.comp hevx hevy))
  exact hcomb.of_eq fun _ => rfl

private lemma obsTestC (code : Nat.Partrec.Code) {z : A × P → Bool} (cz : Computable z) :
    Computable (fun t : (A × P) × ObsWitness => obsTest code z t.1 t.2) := by
  let T := (A × P) × ObsWitness
  have hl : Computable (fun t : T => t.1.1) := fst.comp fst
  have hp : Computable (fun t : T => t.1.2) := snd.comp fst
  have hb : Computable (fun t : T => t.2.1.1) := fst.comp (fst.comp snd)
  have hc : Computable (fun t : T => t.2.1.2) := snd.comp (fst.comp snd)
  have hps : Computable (fun t : T => t.2.2.1) := fst.comp (snd.comp snd)
  have hpick (i : ℕ) : Computable (fun t : T => t.2.2.1.getD i []) :=
    (Primrec.list_getD ([] : P)).to_comp.comp hps (const i)
  have hD := hpick 0
  have hNx := hpick 1
  have hNy := hpick 2
  have hQdiv := hpick 3
  have hAcof := hpick 4
  have hBcof := hpick 5
  have hEpol := hpick 6
  have haxis : Computable (fun t : T => t.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hsteps : Computable (fun t : T => t.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have hdiff {f g : T → P} (hf : Computable f) (hg : Computable g) :
      Computable (fun t : T => SmoothCertificateQ24.difference (f t) (g t)) :=
    list_append.comp hf (FieldAnisotropicMergeAux.scaleC.comp (const (-1)) hg)
  have hconicLHS : Computable (fun t : T =>
      FieldAnisotropicMergeAux.times (t.2.2.1.getD 1 []) (t.2.2.1.getD 1 []) ++
      FieldAnisotropicMergeAux.scale (-1)
        (FieldAnisotropicMergeAux.scaleA t.2.1.1
          (FieldAnisotropicMergeAux.times (t.2.2.1.getD 2 []) (t.2.2.1.getD 2 []))) ++
      FieldAnisotropicMergeAux.scale (-1)
        (FieldAnisotropicMergeAux.scaleA t.2.1.2
          (FieldAnisotropicMergeAux.times (t.2.2.1.getD 0 []) (t.2.2.1.getD 0 [])))) :=
    list_append.comp
      (list_append.comp
        (FieldAnisotropicMergeAux.timesC.comp hNx hNx)
        (FieldAnisotropicMergeAux.scaleC.comp (const (-1))
          (FieldAnisotropicMergeAux.scaleAC.comp hb
            (FieldAnisotropicMergeAux.timesC.comp hNy hNy))))
      (FieldAnisotropicMergeAux.scaleC.comp (const (-1))
        (FieldAnisotropicMergeAux.scaleAC.comp hc
          (FieldAnisotropicMergeAux.timesC.comp hD hD)))
  have hconicRHS : Computable (fun t : T =>
      FieldAnisotropicMergeAux.times (t.2.2.1.getD 3 []) t.1.2) :=
    FieldAnisotropicMergeAux.timesC.comp hQdiv hp
  have hbezLHS : Computable (fun t : T =>
      FieldAnisotropicMergeAux.times (t.2.2.1.getD 4 []) (t.2.2.1.getD 0 []) ++
      FieldAnisotropicMergeAux.times (t.2.2.1.getD 5 []) t.1.2) :=
    list_append.comp
      (FieldAnisotropicMergeAux.timesC.comp hAcof hD)
      (FieldAnisotropicMergeAux.timesC.comp hBcof hp)
  have hb_nz := Primrec.not.to_comp.comp (FieldSysCommon.isZeroAC.comp hl hb)
  have hc_nz := Primrec.not.to_comp.comp (FieldSysCommon.isZeroAC.comp hl hc)
  have hconic_ok := cz.comp (hl.pair (hdiff hconicLHS hconicRHS))
  have hE_nz := Primrec.not.to_comp.comp (cz.comp (hl.pair hEpol))
  have hbez_ok := cz.comp (hl.pair (hdiff hbezLHS hEpol))
  have haxis_ok := Computable.cond haxis
    (Primrec.and.to_comp.comp
      (cz.comp (hl.pair (SmoothCertificateQ24.dxC.comp hEpol)))
      (Primrec.not.to_comp.comp (cz.comp (hl.pair (SmoothCertificateQ24.dxC.comp hp)))))
    (Primrec.and.to_comp.comp
      (cz.comp (hl.pair (SmoothCertificateQ24.dyC.comp hEpol)))
      (Primrec.not.to_comp.comp (cz.comp (hl.pair (SmoothCertificateQ24.dyC.comp hp)))))
  have henc : Computable (fun t : T => encTriA (t.1.1, t.2.1.1, t.2.1.2)) :=
    (Primrec.encode (α := TriA)).to_comp.comp (hl.pair (hb.pair hc))
  have hevaln_raw : Primrec (fun p : ℕ × ℕ => code.evaln p.1 p.2) :=
    Nat.Partrec.Code.primrec_evaln.comp ((Primrec.fst.pair (Primrec.const code)).pair Primrec.snd)
  have hevaln : Computable (fun t : T =>
      decide (code.evaln t.2.2.2.2 (encTriA (t.1.1, t.2.1.1, t.2.1.2)) = some (encBool false))) :=
    Primrec.eq.decide.to_comp.comp
      (hevaln_raw.to_comp.comp (hsteps.pair henc))
      (const (some (encBool false)))
  have hcomb :=
    Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp
        (Primrec.and.to_comp.comp
          (Primrec.and.to_comp.comp
            (Primrec.and.to_comp.comp
              (Primrec.and.to_comp.comp hb_nz hc_nz)
              hconic_ok)
            hE_nz)
          hbez_ok)
        haxis_ok)
      hevaln
  exact hcomb.of_eq fun _ => rfl

private lemma trialTestC (code : Nat.Partrec.Code) {z : A × P → Bool} (cz : Computable z) :
    Computable₂ (trialTest code z) :=
  ((Computable.cond (fst.comp snd)
    (smoothTestC.comp (fst.pair (fst.comp (snd.comp snd))))
    ((obsTestC code cz).comp (fst.pair (snd.comp (snd.comp snd))))).of_eq fun _ => rfl).to₂

private lemma smoothTest_iff {K : Type} [Field K] [NumberField K] (a : K) {l : A}
    (hmin : minpoly ℚ a = FieldSysCommon.pol l) (p : P) (u : A × A) :
    smoothTest l p u = true ↔
      aeval ![FieldSysCommon.val a u.1, FieldSysCommon.val a u.2] (SmoothCertificateQ24.H a p) = 0 ∧
      ∃ i : Fin 2,
        aeval ![FieldSysCommon.val a u.1, FieldSysCommon.val a u.2]
          (pderiv i (SmoothCertificateQ24.H a p)) ≠ 0 := by
  have hev (q : P) : FieldSysCommon.evalZero l q u.1 u.2 = true ↔
      aeval ![FieldSysCommon.val a u.1, FieldSysCommon.val a u.2] (SmoothCertificateQ24.H a q) = 0 := by
    rw [FieldSysCommon.evalZero_iff a hmin q u.1 u.2,
      SmoothCertificateQ24.Hval a q (FieldSysCommon.val a u.1, FieldSysCommon.val a u.2)]
    rfl
  simp only [smoothTest, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, hev, SmoothCertificateQ24.H_dx, SmoothCertificateQ24.H_dy]
  constructor
  · rintro ⟨h0, hna⟩
    refine ⟨h0, ?_⟩
    by_contra hall
    push Not at hall
    exact hna ⟨hall 0, hall 1⟩
  · rintro ⟨h0, ⟨i, hi⟩⟩
    refine ⟨h0, fun ⟨h1, h2⟩ => ?_⟩
    fin_cases i
    · exact hi h1
    · exact hi h2

private lemma obsTest_spec {K : Type} [Field K] [NumberField K] (a : K) {l : A}
    (hmin : minpoly ℚ a = FieldSysCommon.pol l)
    (code : Nat.Partrec.Code) (z : A × P → Bool)
    (hz : ∀ q : P, z (l, q) = true ↔ SmoothCertificateQ24.H a q = 0)
    (p : P) (w : ObsWitness) :
    obsTest code z (l, p) w = true ↔
      let b := w.1.1
      let c := w.1.2
      let ps := w.2.1
      let D := ps.getD 0 []
      let Nx := ps.getD 1 []
      let Ny := ps.getD 2 []
      let Qdiv := ps.getD 3 []
      let Acof := ps.getD 4 []
      let Bcof := ps.getD 5 []
      let Epol := ps.getD 6 []
      let axis := w.2.2.1
      let steps := w.2.2.2
      FieldSysCommon.val a b ≠ 0 ∧
      FieldSysCommon.val a c ≠ 0 ∧
      SmoothCertificateQ24.H a Nx ^ 2 -
        C (FieldSysCommon.val a b) * SmoothCertificateQ24.H a Ny ^ 2 -
        C (FieldSysCommon.val a c) * SmoothCertificateQ24.H a D ^ 2 =
        SmoothCertificateQ24.H a Qdiv * SmoothCertificateQ24.H a p ∧
      SmoothCertificateQ24.H a Epol ≠ 0 ∧
      SmoothCertificateQ24.H a Acof * SmoothCertificateQ24.H a D +
        SmoothCertificateQ24.H a Bcof * SmoothCertificateQ24.H a p = SmoothCertificateQ24.H a Epol ∧
      (if axis then
        pderiv 0 (SmoothCertificateQ24.H a Epol) = 0 ∧ pderiv 0 (SmoothCertificateQ24.H a p) ≠ 0
       else
        pderiv 1 (SmoothCertificateQ24.H a Epol) = 0 ∧ pderiv 1 (SmoothCertificateQ24.H a p) ≠ 0) ∧
      code.evaln steps (encTriA (l, b, c)) = some (encBool false) := by
  have hdiff (r s : P) :
      z (l, SmoothCertificateQ24.difference r s) = true ↔
        SmoothCertificateQ24.H a r = SmoothCertificateQ24.H a s := by
    rw [hz, SmoothCertificateQ24.difference, SmoothCertificateQ24.H_append, SmoothCertificateQ24.H_scale,
      ← sub_eq_add_neg, sub_eq_zero]
  have hnzP (q : P) : (!z (l, q)) = true ↔ SmoothCertificateQ24.H a q ≠ 0 := by
    simpa using not_congr (hz q)
  have hnzA (v : A) : (!FieldSysCommon.isZeroA l v) = true ↔ FieldSysCommon.val a v ≠ 0 := by
    simpa using not_congr (FieldSysCommon.isZeroA_iff a hmin v)
  have hval_eq (v : A) : SmoothCertificateQ24.val a v = FieldSysCommon.val a v := rfl
  have hcond : ∀ (axis : Bool) (Epol : P),
      (cond axis
        (z (l, SmoothCertificateQ24.dx Epol) && !z (l, SmoothCertificateQ24.dx p))
        (z (l, SmoothCertificateQ24.dy Epol) && !z (l, SmoothCertificateQ24.dy p))) = true ↔
      (if axis then
        pderiv 0 (SmoothCertificateQ24.H a Epol) = 0 ∧ pderiv 0 (SmoothCertificateQ24.H a p) ≠ 0
       else
        pderiv 1 (SmoothCertificateQ24.H a Epol) = 0 ∧ pderiv 1 (SmoothCertificateQ24.H a p) ≠ 0) := by
    intro axis Epol
    cases axis <;> simp [hz, hnzP, SmoothCertificateQ24.H_dx, SmoothCertificateQ24.H_dy]
  dsimp only [obsTest]
  simp only [Bool.and_eq_true, hnzA, hdiff, hnzP, hcond, decide_eq_true_eq,
    SmoothCertificateQ24.H_append, SmoothCertificateQ24.H_scale, SmoothCertificateQ24.H_scaleA,
    SmoothCertificateQ24.H_times, hval_eq, ← sq, ← sub_eq_add_neg]
  tauto

end SearchEngine

end

end FieldSmoothConicQ24

set_option maxHeartbeats 800000 in
private theorem smoothConicQ24 : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H :=  fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); (∃ f : A × A × A →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ b c : A, val a b ≠ 0 → val a c ≠ 0 → ∃ r ∈ f (l,b,c), (r = true ↔ ∃ x y : K, x^2 - val a b * y^2 = val a c)) → (∃ f : A × P →. Option (A × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Par a p → ∃ r ∈ f (l,p), let Y := {u ∈ Z a p | ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0}; (r = none ↔ Y = ∅) ∧ ∀ t ∈ r, (val a t.1,val a t.2) ∈ Y)) := by
  classical
  intro A P pol valid val Z H Abs Par hConicEx
  obtain ⟨hConic, hConicRec, hConicSpec⟩ := hConicEx
  obtain ⟨code, hcode⟩ := FieldSmoothConicQ24.exists_conic_code hConicRec
  obtain ⟨z, cz, sz⟩ := SmoothCertificateQ24.identTest
  obtain ⟨seek, hseek_rec, hseek_spec⟩ :=
    FieldSysCommon.search (FieldSmoothConicQ24.trialTestC code cz)
  refine ⟨fun inp => (seek inp).map FieldSmoothConicQ24.extract,
    hseek_rec.map (FieldSmoothConicQ24.extractC.comp Computable.snd).to₂, ?_⟩
  intro K _ _ a l hvalid p hAbs hPar
  let Y := {u ∈ Z a p | ∃ i : Fin 2, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0}
  have hZ_eq : ∀ u : K × K, u ∈ Z a p ↔ MvPolynomial.aeval ![u.1, u.2] (H a p) = 0 := by
    intro u
    change _ ↔ MvPolynomial.aeval ![u.1, u.2] (SmoothCertificateQ24.H a p) = 0
    rw [SmoothCertificateQ24.Hval]
    rfl
  have hY_eq : ∀ u : K × K, u ∈ Y ↔
      MvPolynomial.aeval ![u.1, u.2] (SmoothCertificateQ24.H a p) = 0 ∧
      ∃ i : Fin 2, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv i (SmoothCertificateQ24.H a p)) ≠ 0 := by
    intro u
    exact and_congr (hZ_eq u) Iff.rfl
  have hobs_sound : ∀ w : FieldSmoothConicQ24.ObsWitness,
      FieldSmoothConicQ24.obsTest code z (l, p) w = true → Y = ∅ := by
    intro w hw
    have hsp := (FieldSmoothConicQ24.obsTest_spec a hvalid.1 code z (sz K a l hvalid) p w).mp hw
    obtain ⟨hb_ne, hc_ne, hconic_id, hE_ne, hbez_id, haxis_pd, hevaln⟩ := hsp
    let r : K := val a w.1.1
    let s : K := val a w.1.2
    have hf_false : false ∈ hConic (l, w.1.1, w.1.2) :=
      (hcode (l, w.1.1, w.1.2) false).mpr ⟨w.2.2.2, hevaln⟩
    obtain ⟨res, hres_mem, hres_iff⟩ := hConicSpec K a l hvalid w.1.1 w.1.2 hb_ne hc_ne
    have hres_false : res = false := Part.mem_unique hres_mem hf_false
    have hno_sol : ¬ ∃ x y : K, x ^ 2 - r * y ^ 2 = s := by
      intro hex
      have htrue := hres_iff.mpr hex
      rw [hres_false] at htrue
      exact Bool.false_ne_true htrue
    have haniso := FieldSmoothConicQ24.anisotropic_of_no_affine_sol hb_ne hno_sol
    have hndvd : ¬ SmoothCertificateQ24.H a p ∣ SmoothCertificateQ24.H a (w.2.1.getD 0 []) := by
      cases hax : w.2.2.1
      · rw [hax] at haxis_pd
        exact FieldSmoothConicQ24.not_dvd_of_bezout_pderiv hE_ne hbez_id haxis_pd.1 haxis_pd.2
      · rw [hax] at haxis_pd
        exact FieldSmoothConicQ24.not_dvd_of_bezout_pderiv hE_ne hbez_id haxis_pd.1 haxis_pd.2
    obtain ⟨v, hv, -, ht⟩ := FieldSmoothRatInf.normalize (H a p) hPar
    have hfirr : Irreducible (H a p) := FieldSmoothConicQ24.irred_of_map (H a p) hAbs
    have htK : ∃ i, Transcendental K (v i) := by
      obtain ⟨i, hti⟩ := ht
      refine ⟨i, fun ha => hti (ha.ringHom_of_comp_eq (algebraMap K (FieldSmoothRatInf.AC K))
        (RingHom.id (FieldSmoothRatInf.Geo K)) (algebraMap K (FieldSmoothRatInf.AC K)).injective
        (RingHom.ext fun c => by
          change algebraMap (FieldSmoothRatInf.AC K) (FieldSmoothRatInf.Geo K)
              (algebraMap K (FieldSmoothRatInf.AC K) c) =
            algebraMap K (FieldSmoothRatInf.Geo K) c
          rw [← IsScalarTower.algebraMap_apply K (FieldSmoothRatInf.AC K) (FieldSmoothRatInf.Geo K)]))⟩
    have hD_ne : MvPolynomial.aeval v (SmoothCertificateQ24.H a (w.2.1.getD 0 [])) ≠ 0 :=
      fun h0 => hndvd (FieldSmoothConicQ24.plane_kernel (H a p) v hfirr hv htK _ h0)
    let Xg : FieldSmoothRatInf.Geo K :=
      MvPolynomial.aeval v (SmoothCertificateQ24.H a (w.2.1.getD 1 [])) /
      MvPolynomial.aeval v (SmoothCertificateQ24.H a (w.2.1.getD 0 []))
    let Yg : FieldSmoothRatInf.Geo K :=
      MvPolynomial.aeval v (SmoothCertificateQ24.H a (w.2.1.getD 2 [])) /
      MvPolynomial.aeval v (SmoothCertificateQ24.H a (w.2.1.getD 0 []))
    have hXg_mem : Xg ∈ FieldSmoothRatInf.coords v :=
      (IntermediateField.mem_adjoin_range_iff K v Xg).mpr
        ⟨SmoothCertificateQ24.H a (w.2.1.getD 1 []), SmoothCertificateQ24.H a (w.2.1.getD 0 []), rfl⟩
    have hYg_mem : Yg ∈ FieldSmoothRatInf.coords v :=
      (IntermediateField.mem_adjoin_range_iff K v Yg).mpr
        ⟨SmoothCertificateQ24.H a (w.2.1.getD 2 []), SmoothCertificateQ24.H a (w.2.1.getD 0 []), rfl⟩
    have hconic_geo :
        -Xg ^ 2 + algebraMap K (FieldSmoothRatInf.Geo K) r * Yg ^ 2 +
          algebraMap K (FieldSmoothRatInf.Geo K) s = 0 := by
      have hev := congrArg (MvPolynomial.aeval v) hconic_id
      simp only [map_sub, map_pow, map_mul, MvPolynomial.aeval_C] at hev
      change (MvPolynomial.aeval v (SmoothCertificateQ24.H a (w.2.1.getD 1 []))) ^ 2 -
          algebraMap K (FieldSmoothRatInf.Geo K) r *
            (MvPolynomial.aeval v (SmoothCertificateQ24.H a (w.2.1.getD 2 []))) ^ 2 -
          algebraMap K (FieldSmoothRatInf.Geo K) s *
            (MvPolynomial.aeval v (SmoothCertificateQ24.H a (w.2.1.getD 0 []))) ^ 2 =
          MvPolynomial.aeval v (SmoothCertificateQ24.H a (w.2.1.getD 3 [])) *
            MvPolynomial.aeval v (H a p) at hev
      rw [hv, mul_zero] at hev
      dsimp only [Xg, Yg]
      field_simp [hD_ne]
      linear_combination -hev
    have hob : FieldSmoothRatInf.obstructs (FieldSmoothRatInf.coords v) :=
      ⟨r, s, Xg, Yg, hXg_mem, hYg_mem, haniso, hconic_geo⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hu0, husm⟩ := (hY_eq u).mp hu
    exact FieldSmoothConicQ24.no_smooth_point_of_obstructs (H a p) hAbs v hv ht hob u hu0 husm
  have hex_trial : ∃ t : FieldSmoothConicQ24.Trial,
      FieldSmoothConicQ24.trialTest code z (l, p) t = true := by
    by_cases hY : Y = ∅
    · obtain ⟨v, hv, hfull, ht⟩ := FieldSmoothRatInf.normalize (H a p) hPar
      have hconst := FieldSmoothRatInf.constants_eq (H a p) hAbs hv ht
      have hns : ¬ FieldSmoothRatInf.splits (FieldSmoothRatInf.coords v) := by
        intro hsp
        obtain ⟨w₀, w₁, hw, htr⟩ := FieldSmoothRatInf.split_to_ratFunc (H a p) hv ht hsp
        have hinf := FieldSmoothRatInf.ratFunc_to_infinite
          (p.map fun t => (val a t.1, t.2.1, t.2.2)) w₀ w₁
          (by
            have hmap : ((p.map fun t => (val a t.1, t.2.1, t.2.2)).map fun t : K × ℕ × ℕ =>
                MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2).sum =
                H a p := by
              simp [H, List.map_map, Function.comp_def]
            rw [hmap]
            exact hw) htr
        have hinf' : {u : K × K | MvPolynomial.aeval ![u.1, u.2] (H a p) = 0}.Infinite := by
          have heq : {u : K × K | MvPolynomial.aeval ![u.1, u.2] (H a p) = 0} =
              {u : K × K | ((p.map fun t => (val a t.1, t.2.1, t.2.2)).map fun t : K × ℕ × ℕ =>
                t.1 * u.1 ^ t.2.1 * u.2 ^ t.2.2).sum = 0} := by
            ext u
            simp only [Set.mem_ofPred_eq]
            rw [← hZ_eq u]
            simp [Z, List.map_map, Function.comp_def]
          rwa [heq]
        obtain ⟨u, hu0, husm⟩ := FieldSmoothConicQ24.smooth_nonempty_of_infinite (H a p) hAbs hinf'
        have huY : u ∈ Y := (hY_eq u).mpr ⟨hu0, husm⟩
        rw [hY] at huY
        exact huY
      obtain ⟨r, s, Xg, Yg, hXg, hYg, haniso, hconic_geo⟩ :=
        FieldSmoothRatInf.obstruction hfull hconst hns
      have hr_ne : r ≠ 0 := fun hr0 =>
        one_ne_zero (haniso 0 1 0 (by simp [hr0])).2.1
      have hs_ne : s ≠ 0 := fun hs0 =>
        one_ne_zero (haniso 0 0 1 (by simp [hs0])).2.2
      have hno_sol : ¬ ∃ x y : K, x ^ 2 - r * y ^ 2 = s := by
        rintro ⟨x, y, hxy⟩
        exact one_ne_zero (haniso x y 1 (by linear_combination -hxy)).2.2
      obtain ⟨b, hb⟩ := Query24Compat.val_onto a hvalid.2 r
      obtain ⟨c, hc⟩ := Query24Compat.val_onto a hvalid.2 s
      have hb_ne : val a b ≠ 0 := by
        change FieldSysCommon.val a b ≠ 0
        rw [hb]
        exact hr_ne
      have hc_ne : val a c ≠ 0 := by
        change FieldSysCommon.val a c ≠ 0
        rw [hc]
        exact hs_ne
      obtain ⟨res, hres_mem, hres_iff⟩ := hConicSpec K a l hvalid b c hb_ne hc_ne
      have hres_false : res = false := by
        cases res with
        | false => rfl
        | true =>
          exfalso
          apply hno_sol
          have hex := hres_iff.mp rfl
          rwa [show val a b = r from hb, show val a c = s from hc] at hex
      have hf_false : false ∈ hConic (l, b, c) := hres_false ▸ hres_mem
      obtain ⟨steps, hsteps⟩ := (hcode (l, b, c) false).mp hf_false
      have rep (g : FieldSmoothRatInf.Geo K) (hg : g ∈ FieldSmoothRatInf.coords v) :
          ∃ n d : MvPolynomial (Fin 2) K,
            MvPolynomial.aeval v d ≠ 0 ∧ MvPolynomial.aeval v n / MvPolynomial.aeval v d = g := by
        obtain ⟨n, d, hnd⟩ := (IntermediateField.mem_adjoin_range_iff K v g).mp hg
        by_cases hd0 : MvPolynomial.aeval v d = 0
        · refine ⟨0, 1, by simp, ?_⟩
          rw [hnd, hd0, div_zero, map_zero, zero_div]
        · exact ⟨n, d, hd0, hnd.symm⟩
      obtain ⟨n₁, d₁, hd₁, hnd₁⟩ := rep Xg hXg
      obtain ⟨n₂, d₂, hd₂, hnd₂⟩ := rep Yg hYg
      let D_mv : MvPolynomial (Fin 2) K := d₁ * d₂
      let Nx_mv : MvPolynomial (Fin 2) K := n₁ * d₂
      let Ny_mv : MvPolynomial (Fin 2) K := n₂ * d₁
      have hD_mv_ne : MvPolynomial.aeval v D_mv ≠ 0 := by
        simp only [D_mv, map_mul]
        exact mul_ne_zero hd₁ hd₂
      have hdiff_zero :
          MvPolynomial.aeval v
            (Nx_mv ^ 2 - MvPolynomial.C r * Ny_mv ^ 2 - MvPolynomial.C s * D_mv ^ 2) = 0 := by
        simp only [Nx_mv, Ny_mv, D_mv, map_sub, map_pow, map_mul, MvPolynomial.aeval_C]
        have hn₁ : MvPolynomial.aeval v n₁ = Xg * MvPolynomial.aeval v d₁ :=
          ((eq_div_iff hd₁).mp hnd₁.symm).symm
        have hn₂ : MvPolynomial.aeval v n₂ = Yg * MvPolynomial.aeval v d₂ :=
          ((eq_div_iff hd₂).mp hnd₂.symm).symm
        rw [hn₁, hn₂]
        linear_combination
          -(MvPolynomial.aeval v d₁) ^ 2 * (MvPolynomial.aeval v d₂) ^ 2 * hconic_geo
      have hfirr : Irreducible (H a p) := FieldSmoothConicQ24.irred_of_map (H a p) hAbs
      have htK : ∃ i, Transcendental K (v i) := by
        obtain ⟨i, hti⟩ := ht
        refine ⟨i, fun ha => hti (ha.ringHom_of_comp_eq (algebraMap K (FieldSmoothRatInf.AC K))
          (RingHom.id (FieldSmoothRatInf.Geo K)) (algebraMap K (FieldSmoothRatInf.AC K)).injective
          (RingHom.ext fun x => by
            change algebraMap (FieldSmoothRatInf.AC K) (FieldSmoothRatInf.Geo K)
                (algebraMap K (FieldSmoothRatInf.AC K) x) =
              algebraMap K (FieldSmoothRatInf.Geo K) x
            rw [← IsScalarTower.algebraMap_apply K (FieldSmoothRatInf.AC K) (FieldSmoothRatInf.Geo K)]))⟩
      obtain ⟨Q_mv, hQ_mv⟩ := FieldSmoothConicQ24.plane_kernel (H a p) v hfirr hv htK _ hdiff_zero
      have hndvd : ¬ H a p ∣ D_mv := by
        rintro ⟨q, hq⟩
        apply hD_mv_ne
        rw [hq, map_mul, hv, zero_mul]
      obtain ⟨axis, A_mv, B_mv, E_mv, hE_mv, hbez_mv, haxis_mv⟩ :=
        FieldSmoothConicQ24.exists_bezout_of_not_dvd hfirr hndvd
      have cover := SmoothCertificateQ24.ontoH a hvalid.2
      obtain ⟨D_p, hD_p⟩ := cover D_mv
      obtain ⟨Nx_p, hNx_p⟩ := cover Nx_mv
      obtain ⟨Ny_p, hNy_p⟩ := cover Ny_mv
      obtain ⟨Q_p, hQ_p⟩ := cover Q_mv
      obtain ⟨A_p, hA_p⟩ := cover A_mv
      obtain ⟨B_p, hB_p⟩ := cover B_mv
      obtain ⟨E_p, hE_p⟩ := cover E_mv
      let w : FieldSmoothConicQ24.ObsWitness :=
        ((b, c), ([D_p, Nx_p, Ny_p, Q_p, A_p, B_p, E_p], axis, steps))
      refine ⟨(false, ([], []), w), ?_⟩
      change FieldSmoothConicQ24.obsTest code z (l, p) w = true
      rw [FieldSmoothConicQ24.obsTest_spec a hvalid.1 code z (sz K a l hvalid) p w]
      simp only [w, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [hb, hc, hD_p, hNx_p, hNy_p, hQ_p, hA_p, hB_p, hE_p]
      refine ⟨hr_ne, hs_ne, ?_, hE_mv, hbez_mv, haxis_mv, hsteps⟩
      rw [hQ_mv, mul_comm]
      rfl
    · have hne : Y.Nonempty := Set.nonempty_iff_ne_empty.mpr hY
      obtain ⟨⟨x₀, y₀⟩, huY⟩ := hne
      obtain ⟨u₁, hu₁⟩ := Query24Compat.val_onto a hvalid.2 x₀
      obtain ⟨u₂, hu₂⟩ := Query24Compat.val_onto a hvalid.2 y₀
      refine ⟨(true, (u₁, u₂), default), ?_⟩
      change FieldSmoothConicQ24.smoothTest l p (u₁, u₂) = true
      rw [FieldSmoothConicQ24.smoothTest_iff a hvalid.1 p (u₁, u₂)]
      rw [hu₁, hu₂]
      exact (hY_eq (x₀, y₀)).mp huY
  obtain ⟨t, ht_mem, ht_ok⟩ := hseek_spec (l, p) hex_trial
  refine ⟨FieldSmoothConicQ24.extract t, Part.mem_map FieldSmoothConicQ24.extract ht_mem, ?_⟩
  rcases t with ⟨flag, u, w⟩
  cases flag with
  | true =>
    change (some u = none ↔ Y = ∅) ∧ ∀ s ∈ some u, (val a s.1, val a s.2) ∈ Y
    have hsm : FieldSmoothConicQ24.smoothTest l p u = true := ht_ok
    have huY : (val a u.1, val a u.2) ∈ Y :=
      (hY_eq (val a u.1, val a u.2)).mpr
        ((FieldSmoothConicQ24.smoothTest_iff a hvalid.1 p u).mp hsm)
    refine ⟨?_, fun s hs => ?_⟩
    · constructor
      · intro h; cases h
      · intro h0
        rw [h0] at huY
        exact huY.elim
    · cases hs
      exact huY
  | false =>
    change (none = none ↔ Y = ∅) ∧ ∀ s ∈ (none : Option (A × A)), (val a s.1, val a s.2) ∈ Y
    have hY0 : Y = ∅ := hobs_sound w ht_ok
    exact ⟨⟨fun _ => hY0, fun _ => rfl⟩, fun _ hs => by cases hs⟩


set_option maxHeartbeats 8000000 in
theorem Conjectures.CenterManuscripts.FieldIrreduciblePositiveQuery : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let legal := fun {K : Type} [Field K] [NumberField K] (a : K) (q : P) => Abs a q ∧ ¬ Par a q ∧ Sm a q ∧ ∀ u : Fin 2 → AlgebraicClosure K, MvPolynomial.aeval u (H a q) = 0 → ∃ i : Fin 2, MvPolynomial.aeval u (MvPolynomial.pderiv i (H a q)) ≠ 0; ∃ f : A × P →. Bool × List P, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Irreducible (H a p) → ∃ r ∈ f (l,p), r.2.length ≤ 1 ∧ (∀ q ∈ r.2, legal a q) ∧ ((Z a p).Nonempty ↔ r.1 = true ∨ ∃ q ∈ r.2, (Z a q).Nonempty)) := by
  classical
  intro A P pol valid val Z H Abs Sm Par legal
  obtain ⟨S,cS,hS⟩ := Conjectures.CenterManuscripts.FieldSingularPointDecision
  obtain ⟨G,cG,hG⟩ := Conjectures.CenterManuscripts.FieldGeometricFactorTest
  obtain ⟨R,cR,hR⟩ := Conjectures.CenterManuscripts.IntegralGeometricRationality
  obtain ⟨C,cC,hC⟩ := smoothConicQ24
    Conjectures.CenterManuscripts.FieldConicNormDecision
  obtain ⟨cut,cCut,hcut⟩ := Conjectures.CenterManuscripts.FieldPositiveFibreDeletion
  let retC := fun r : Option (A × A) =>
    (cond (decide (r = none)) false true, ([] : List P))
  have crC : Computable retC :=
    (Computable.cond (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const none))
      (Computable.const false) (Computable.const true)).pair (Computable.const [])
  let goC := fun u : A × P => (C u).map retC
  have cc : Partrec goC := cC.map (crC.comp Computable.snd).to₂
  let retCut := fun t : P × List A × A × List (A × A) =>
    (decide (0 < t.2.2.2.length), [t.1])
  have crCut : Computable retCut :=
    (Primrec.nat_lt.decide.to_comp.comp (Computable.const 0)
      (Computable.list_length.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))).pair
      (Computable.list_cons.comp Computable.fst (Computable.const []))
  let inp := fun u : A × P => (u.1, u.2, ([] : List A))
  have ci : Computable inp :=
    Computable.fst.pair (Computable.snd.pair (Computable.const []))
  let goCut := fun u : A × P => (cut (inp u)).map retCut
  have ck : Partrec goCut := (cCut.comp ci).map (crCut.comp Computable.snd).to₂
  let selectR := fun (u : A × P) (b : Bool) => cond b (goC u) (goCut u)
  have selR : Partrec₂ selectR :=
    Partrec.cond Computable.snd (cc.comp Computable.fst) (ck.comp Computable.fst)
  let doR := fun u : A × P => (R u).bind (selectR u)
  have recR : Partrec doR := Partrec.bind cR selR
  let selectG := fun (u : A × P) (b : Bool) =>
    cond b (doR u) (Part.some (false, ([] : List P)))
  have selG : Partrec₂ selectG :=
    Partrec.cond Computable.snd (recR.comp Computable.fst)
      (Computable.const (false, ([] : List P))).partrec
  let doG := fun u : A × P => (G u).bind (selectG u)
  have recG : Partrec doG := Partrec.bind cG selG
  let selectS := fun (u : A × P) (b : Bool) =>
    cond b (Part.some (true, ([] : List P))) (doG u)
  have selS : Partrec₂ selectS :=
    Partrec.cond Computable.snd (Computable.const (true, ([] : List P))).partrec
      (recG.comp Computable.fst)
  refine ⟨fun u => (S u).bind (selectS u), Partrec.bind cS selS, ?_⟩
  intro K inst nf a l hl p hp
  obtain ⟨s,hs,es⟩ := hS K a l hl p hp
  cases s with
  | true =>
    refine ⟨(true, []), Part.mem_bind hs (Part.mem_some _), by simp, by simp, ?_⟩
    refine iff_of_true ?_ (.inl rfl)
    by_contra he
    exact es.mp rfl (fun u hu => (he ⟨u,hu⟩).elim)
  | false =>
    have sm : Sm a p := by
      by_contra h
      exact Bool.false_ne_true (es.mpr h)
    obtain ⟨g,hg,eg⟩ := hG K a l hl p hp
    cases g with
    | false =>
      refine ⟨(false, []), Part.mem_bind hs (Part.mem_bind hg (Part.mem_some _)),
        by simp, by simp, ?_⟩
      have hn : ¬ Abs a p := fun h => Bool.false_ne_true (eg.mpr h)
      have hem : ¬ (Z a p).Nonempty := by
        rintro ⟨u,hu⟩
        obtain ⟨i,hi⟩ := sm u hu
        have hz : MvPolynomial.eval ![u.1,u.2] (H a p) = 0 := by
          change (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0 at hu
          simpa [H, map_list_sum, List.map_map, Function.comp_def] using hu
        rw [MvPolynomial.aeval_eq_eval] at hi
        exact hi (noSmooth24 (H a p) hp hn _ hz i)
      simp [hem]
    | true =>
      have ha : Abs a p := eg.mp rfl
      obtain ⟨b,hb,eb⟩ := hR K a l hl p ha
      cases b with
      | true =>
        obtain ⟨r,hr,hew,hw⟩ := hC K a l hl p ha (eb.mp rfl)
        refine ⟨retC r, Part.mem_bind hs (Part.mem_bind hg (Part.mem_bind hb
          (Part.mem_map retC hr))), by simp [retC], by simp [retC], ?_⟩
        cases r with
        | none =>
          have h0 := hew.mp rfl
          have hem : ¬ (Z a p).Nonempty := by
            rintro ⟨u,hu⟩
            exact (Set.eq_empty_iff_forall_notMem.mp h0 u) ⟨hu, sm u hu⟩
          simp [hem, retC]
        | some t =>
          have hz : (Z a p).Nonempty := ⟨_, (hw t rfl).1⟩
          simp [hz, retC]
      | false =>
        have hn : ¬ Par a p := fun h => Bool.false_ne_true (eb.mpr h)
        obtain ⟨t,ht,hlaw,_,_,_,hw,hbij,_⟩ := hcut K a l hl p ha (.inr hn) []
        refine ⟨retCut t, Part.mem_bind hs (Part.mem_bind hg (Part.mem_bind hb
          (Part.mem_map retCut ht))), by simp [retCut], ?_, ?_⟩
        · intro q hq
          have h : q = t.1 := List.mem_singleton.mp hq
          exact h.symm ▸ (show legal a t.1 from hlaw)
        change (Z a p).Nonempty ↔ decide (0 < t.2.2.2.length) = true ∨
          ∃ q ∈ [t.1], (Z a q).Nonempty
        rw [decide_eq_true_eq]
        constructor
        · rintro ⟨u, hu⟩
          by_cases h : u ∈ t.2.2.2.map (fun v => (val a v.1, val a v.2))
          · exact .inl (by simpa only [List.length_map] using List.length_pos_of_mem h)
          · have surj := hbij.surjOn
            obtain ⟨v,hv,_⟩ := @surj u
              ⟨hu, fun h0 => h ((hw u).mpr ⟨hu,h0⟩)⟩
            exact .inr ⟨_, List.mem_singleton_self _, v, hv⟩
        · rintro (h|⟨q,hq,u,hu⟩)
          · have hz := (hw _).mp (List.mem_map_of_mem
              (f := fun v : A × A => (val a v.1, val a v.2)) (List.get_mem t.2.2.2 ⟨0,h⟩))
            exact ⟨_, hz.1⟩
          · obtain rfl := List.mem_singleton.mp hq
            exact ⟨_, (hbij.mapsTo hu).1⟩

