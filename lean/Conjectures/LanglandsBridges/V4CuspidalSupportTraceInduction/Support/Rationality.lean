import Mathlib
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.Picard
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Roots
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Equations
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.LocalCenter
import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Degree

-- From wgyhm, Goldbach 5ab07982a0, Apache-2.0. Relocated support module for this proof.
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv3.
   The root and tangent-space arguments here use the common SatakeData interface. -/

noncomputable section
namespace ICCDL
open MvPolynomial
open scoped Matrix

section PrimeBaseChange

/-- If `I0 ⊆ L[σ]` extends to a prime ideal over an algebraically closed field `B` containing `L`,
then it extends to a prime ideal over any field `K` extending `B`. -/
lemma prime_baseChange_algClosed {L B K σ : Type*} [Field L] [Field B] [Field K]
    [IsAlgClosed B] [Algebra L B] [Algebra L K] [Algebra B K] [IsScalarTower L B K]
    (I0 : Ideal (MvPolynomial σ L))
    (hprime : (I0.map (MvPolynomial.map (algebraMap L B))).IsPrime) :
    (I0.map (MvPolynomial.map (algebraMap L K))).IsPrime := by
  classical
  let JB : Ideal (MvPolynomial σ B) := I0.map (MvPolynomial.map (algebraMap L B))
  let JK : Ideal (MvPolynomial σ K) := I0.map (MvPolynomial.map (algebraMap L K))
  haveI : JB.IsPrime := hprime
  refine ⟨?_, fun {f h} hfh => ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial σ K) ∈ JK := by
      show (1 : MvPolynomial σ K) ∈ Ideal.map (MvPolynomial.map (algebraMap L K)) I0
      rw [htop]; exact Submodule.mem_top
    have h1B : (1 : MvPolynomial σ B) ∈ JB :=
      retract_ideal_map (L := B) (B := K) (by
        have hmap : JK = JB.map (MvPolynomial.map (algebraMap B K)) := by
          dsimp [JK, JB]; rw [Ideal.map_map]
          have : (MvPolynomial.map (algebraMap B K)).comp (MvPolynomial.map (algebraMap L B)) =
              (MvPolynomial.map (algebraMap L K) : MvPolynomial σ L →+* MvPolynomial σ K) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [IsScalarTower.algebraMap_apply L B K]
            · intro x; simp
          rw [this]
        simpa [hmap] using h1)
    exact hprime.ne_top (Ideal.eq_top_of_isUnit_mem JB h1B isUnit_one)
  · by_contra hnot
    push Not at hnot
    obtain ⟨hf_not, hh_not⟩ := hnot
    -- Express f, h in a B-basis of K, and expand f*h ∈ JK as a finite K-linear combination of I0.
    let eB := Module.Basis.ofVectorSpace B K
    let idx := Module.Basis.ofVectorSpaceIndex B K
    have hexpand : ∀ p : MvPolynomial σ K,
        ∃ (s : Finset idx) (c : idx → MvPolynomial σ B),
          p = ∑ i ∈ s, C (eB i) * MvPolynomial.map (algebraMap B K) (c i) := fun p => by
      let S_idx : Finset idx := p.support.biUnion fun α => (eB.repr (p.coeff α)).support
      refine ⟨S_idx, fun i => ∑ α ∈ p.support, monomial α (eB.repr (p.coeff α) i), ?_⟩
      conv_lhs => rw [p.as_sum]
      have : ∑ i ∈ S_idx, C (eB i) * MvPolynomial.map (algebraMap B K)
          (∑ α ∈ p.support, monomial α (eB.repr (p.coeff α) i)) =
          ∑ α ∈ p.support, ∑ i ∈ S_idx,
            C (eB i) * monomial α (algebraMap B K (eB.repr (p.coeff α) i)) := by
        simp_rw [map_sum, map_monomial, Finset.mul_sum]; exact Finset.sum_comm
      rw [this]
      refine Finset.sum_congr rfl fun α hα => ?_
      have hrepr : p.coeff α = ∑ i ∈ S_idx, eB.repr (p.coeff α) i • eB i := by
        have hsub : (eB.repr (p.coeff α)).support ⊆ S_idx := fun i hi =>
          Finset.mem_biUnion.mpr ⟨α, hα, hi⟩
        have h1 := (eB.linearCombination_repr (p.coeff α)).symm
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
        exact h1.trans (Finset.sum_subset hsub fun i _ hi => by
          rw [Finsupp.notMem_support_iff.mp hi, zero_smul])
      conv_lhs => rw [hrepr]
      rw [show monomial α (∑ i ∈ S_idx, eB.repr (p.coeff α) i • eB i) =
          C (∑ i ∈ S_idx, eB.repr (p.coeff α) i • eB i) * monomial α 1 by
        rw [C_mul_monomial, mul_one], map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, ← map_mul, C_mul_monomial, mul_one, C_mul_monomial, mul_comm]
    obtain ⟨sf, cf, hf_eq⟩ := hexpand f
    obtain ⟨sh, ch, hh_eq⟩ := hexpand h
    have hex_f0 : ∃ i0 ∈ sf, cf i0 ∉ JB := by
      by_contra! hall; apply hf_not
      rw [hf_eq]
      refine JK.sum_mem fun i hi => JK.mul_mem_left _ ?_
      have hm := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap B K)) (hall i hi)
      have hmap : JK = JB.map (MvPolynomial.map (algebraMap B K)) := by
        dsimp [JK, JB]; rw [Ideal.map_map]
        congr 1; apply MvPolynomial.ringHom_ext
        · intro c; simp [IsScalarTower.algebraMap_apply L B K]
        · intro x; simp
      rwa [← hmap] at hm
    have hex_h0 : ∃ j0 ∈ sh, ch j0 ∉ JB := by
      by_contra! hall; apply hh_not
      rw [hh_eq]
      refine JK.sum_mem fun j hj => JK.mul_mem_left _ ?_
      have hm := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap B K)) (hall j hj)
      have hmap : JK = JB.map (MvPolynomial.map (algebraMap B K)) := by
        dsimp [JK, JB]; rw [Ideal.map_map]
        congr 1; apply MvPolynomial.ringHom_ext
        · intro c; simp [IsScalarTower.algebraMap_apply L B K]
        · intro x; simp
      rwa [← hmap] at hm
    obtain ⟨i0, hi0, hfi0⟩ := hex_f0
    obtain ⟨j0, hj0, hhj0⟩ := hex_h0
    -- Express f*h = ∑ r_l * q_l with q_l ∈ I0, r_l ∈ K[σ].
    have hfh_sum : ∃ (sr : Finset (MvPolynomial σ L)) (r : MvPolynomial σ L → MvPolynomial σ K),
        (∀ q ∈ sr, q ∈ I0) ∧ f * h = ∑ q ∈ sr, r q * MvPolynomial.map (algebraMap L K) q := by
      refine Submodule.span_induction ?_ ⟨∅, fun _ => 0, by simp, by simp⟩
        (fun a b _ _ ⟨sa, ra, hsa, ha⟩ ⟨sb, rb, hsb, hb⟩ => by
          refine ⟨sa ∪ sb, fun q => (if q ∈ sa then ra q else 0) + (if q ∈ sb then rb q else 0),
            fun q hq => (Finset.mem_union.mp hq).elim (hsa q) (hsb q), ?_⟩
          rw [ha, hb]
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_subset Finset.subset_union_left]
            · exact Finset.sum_congr rfl fun q hq => by simp [hq]
            · intro q _ hq; simp [hq]
          · rw [← Finset.sum_subset Finset.subset_union_right]
            · exact Finset.sum_congr rfl fun q hq => by simp [hq]
            · intro q _ hq; simp [hq])
        (fun c a _ ⟨sa, ra, hsa, ha⟩ =>
          ⟨sa, fun q => c * ra q, hsa, by
            rw [smul_eq_mul, ha, Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ => by ring⟩) hfh
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨{q}, fun _ => 1, fun x hx => (Finset.mem_singleton.mp hx) ▸ hq, by simp⟩
    obtain ⟨sr, r, hsr, hfh_eq⟩ := hfh_sum
    -- Collect finitely many basis elements of K spanning f, h, and all coefficients of r q.
    let T_r : Finset idx := sr.biUnion fun q => (r q).support.biUnion fun α => (eB.repr ((r q).coeff α)).support
    let S_all : Finset idx := sf ∪ sh ∪ T_r
    let d := S_all.card
    let eqv : Fin d ≃ S_all := S_all.equivFin.symm
    let φ : MvPolynomial (Fin d) B →ₐ[B] K := aeval fun t : Fin d => eB (eqv t).val
    let P : Ideal (MvPolynomial (Fin d) B) := RingHom.ker φ.toRingHom
    have hP_prime : P.IsPrime := RingHom.ker_isPrime φ.toRingHom
    -- Lift any element of span_B (eB '' S_all) to MvPolynomial (Fin d) B.
    have hlift_span : ∀ x : K, (eB.repr x).support ⊆ S_all →
        ∃ px : MvPolynomial (Fin d) B, φ px = x := fun x hx => by
      refine ⟨∑ t : Fin d, C (eB.repr x (eqv t).val) * X t, ?_⟩
      simp only [φ, map_sum, map_mul, aeval_C, aeval_X]
      have h1 := (eB.linearCombination_repr x).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
      have h2 : ∑ t : Fin d, algebraMap B K (eB.repr x (eqv t).val) * eB (eqv t).val =
          ∑ i ∈ S_all, eB.repr x i • eB i := by
        rw [← Finset.sum_attach S_all]
        exact Fintype.sum_equiv eqv _ _ fun t => by rw [Algebra.smul_def]
      rw [h2, ← Finset.sum_subset hx fun i _ hi => by
        rw [Finsupp.notMem_support_iff.mp hi, zero_smul]]
      exact h1.symm
    -- Pick linear functionals on D := B[σ] / JB detecting cf i0 and ch j0.
    let D := MvPolynomial σ B ⧸ JB
    let bD := Module.Basis.ofVectorSpace B D
    let mkD : MvPolynomial σ B → D := Ideal.Quotient.mk JB
    have hf0_ne : mkD (cf i0) ≠ 0 := fun h0 => hfi0 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hh0_ne : mkD (ch j0) ≠ 0 := fun h0 => hhj0 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    obtain ⟨κ1, hκ1⟩ : ∃ κ, bD.repr (mkD (cf i0)) κ ≠ 0 := by
      by_contra! hall; exact hf0_ne (bD.repr.injective (by ext κ; simp [hall]))
    obtain ⟨κ2, hκ2⟩ : ∃ κ, bD.repr (mkD (ch j0)) κ ≠ 0 := by
      by_contra! hall; exact hh0_ne (bD.repr.injective (by ext κ; simp [hall]))
    let u1 : MvPolynomial (Fin d) B :=
      ∑ t : Fin d, if (eqv t).val ∈ sf then C (bD.repr (mkD (cf (eqv t).val)) κ1) * X t else 0
    let u2 : MvPolynomial (Fin d) B :=
      ∑ t : Fin d, if (eqv t).val ∈ sh then C (bD.repr (mkD (ch (eqv t).val)) κ2) * X t else 0
    have hφ_u1_ne : φ u1 ≠ 0 := by
      have heq : φ u1 = ∑ i ∈ sf, bD.repr (mkD (cf i)) κ1 • eB i := by
        simp only [u1, φ, map_sum, apply_ite, map_mul, aeval_C, aeval_X, map_zero]
        have hsum_eq : ∑ t : Fin d,
            (if (eqv t).val ∈ sf then algebraMap B K (bD.repr (mkD (cf (eqv t).val)) κ1) * eB (eqv t).val else 0) =
            ∑ i ∈ S_all, if i ∈ sf then bD.repr (mkD (cf i)) κ1 • eB i else 0 := by
          rw [← Finset.sum_attach S_all]
          exact Fintype.sum_equiv eqv _ _ fun t => by split_ifs <;> simp [Algebra.smul_def]
        rw [hsum_eq, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext i; simp; intro hi; exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)) fun _ _ => rfl
      intro h0
      rw [heq] at h0
      have hli := Fintype.linearIndependent_iff.mp
        (eB.linearIndependent.comp (fun i : sf => i.val) Subtype.val_injective)
        (fun i : sf => bD.repr (mkD (cf i.val)) κ1)
        (by change ∑ i ∈ sf.attach, bD.repr (mkD (cf i.val)) κ1 • eB i.val = 0
            rw [Finset.sum_attach sf (fun i => bD.repr (mkD (cf i)) κ1 • eB i)]; exact h0) ⟨i0, hi0⟩
      exact hκ1 hli
    have hφ_u2_ne : φ u2 ≠ 0 := by
      have heq : φ u2 = ∑ j ∈ sh, bD.repr (mkD (ch j)) κ2 • eB j := by
        simp only [u2, φ, map_sum, apply_ite, map_mul, aeval_C, aeval_X, map_zero]
        have hsum_eq : ∑ t : Fin d,
            (if (eqv t).val ∈ sh then algebraMap B K (bD.repr (mkD (ch (eqv t).val)) κ2) * eB (eqv t).val else 0) =
            ∑ i ∈ S_all, if i ∈ sh then bD.repr (mkD (ch i)) κ2 • eB i else 0 := by
          rw [← Finset.sum_attach S_all]
          exact Fintype.sum_equiv eqv _ _ fun t => by split_ifs <;> simp [Algebra.smul_def]
        rw [hsum_eq, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext i; simp; intro hi; exact Finset.mem_union_left _ (Finset.mem_union_right _ hi)) fun _ _ => rfl
      intro h0
      rw [heq] at h0
      have hli := Fintype.linearIndependent_iff.mp
        (eB.linearIndependent.comp (fun j : sh => j.val) Subtype.val_injective)
        (fun j : sh => bD.repr (mkD (ch j.val)) κ2)
        (by change ∑ j ∈ sh.attach, bD.repr (mkD (ch j.val)) κ2 • eB j.val = 0
            rw [Finset.sum_attach sh (fun j => bD.repr (mkD (ch j)) κ2 • eB j)]; exact h0) ⟨j0, hj0⟩
      exact hκ2 hli
    have hu_not_P : u1 * u2 ∉ P := fun hmem => by
      have h0 : φ (u1 * u2) = 0 := hmem
      rw [map_mul] at h0
      exact (mul_eq_zero.mp h0).elim hφ_u1_ne hφ_u2_ne
    -- By Hilbert's Nullstellensatz over B, pick z ∈ zeroLocus B P with (u1 * u2)(z) ≠ 0!
    have hex_z : ∃ z : Fin d → B, (∀ p ∈ P, eval z p = 0) ∧ eval z u1 ≠ 0 ∧ eval z u2 ≠ 0 := by
      by_contra! hall
      have hvan : u1 * u2 ∈ MvPolynomial.vanishingIdeal B (MvPolynomial.zeroLocus B P) := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro z hz
        rw [aeval_eq_eval, map_mul]
        by_cases h1 : eval z u1 = 0
        · simp [h1]
        · have h2 := hall z (fun p hp => by simpa [aeval_eq_eval] using hz p hp) h1
          simp [h2]
      rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hP_prime.radical] at hvan
      exact hu_not_P hvan
    obtain ⟨z, hzP, hzu1, hzu2⟩ := hex_z
    -- Lift each coefficient of r q to MvPolynomial (Fin d) B, then specialize at z!
    have hlift_r : ∀ q ∈ sr, ∃ rq : MvPolynomial σ (MvPolynomial (Fin d) B),
        MvPolynomial.map φ.toRingHom rq = r q := fun q hq => by
      choose lc hlc using fun α : {α // α ∈ (r q).support} =>
        hlift_span ((r q).coeff α.val) fun i hi =>
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq,
            Finset.mem_biUnion.mpr ⟨α.val, α.property, hi⟩⟩)
      refine ⟨∑ α ∈ (r q).support.attach, monomial α.val (lc α), ?_⟩
      rw [map_sum]; conv_rhs => rw [(r q).as_sum, ← Finset.sum_attach (r q).support]
      exact Finset.sum_congr rfl fun α _ => by rw [map_monomial]; exact congrArg (monomial α.val) (hlc α)
    choose rq hrq using fun q : sr => hlift_r q.val q.property
    let f_lift : MvPolynomial σ (MvPolynomial (Fin d) B) :=
      ∑ i ∈ sf.attach, C (X (eqv.symm ⟨i.val, Finset.mem_union_left _ (Finset.mem_union_left _ i.property)⟩)) *
        MvPolynomial.map (MvPolynomial.C : B →+* MvPolynomial (Fin d) B) (cf i.val)
    let h_lift : MvPolynomial σ (MvPolynomial (Fin d) B) :=
      ∑ j ∈ sh.attach, C (X (eqv.symm ⟨j.val, Finset.mem_union_left _ (Finset.mem_union_right _ j.property)⟩)) *
        MvPolynomial.map (MvPolynomial.C : B →+* MvPolynomial (Fin d) B) (ch j.val)
    let diff : MvPolynomial σ (MvPolynomial (Fin d) B) :=
      f_lift * h_lift - ∑ q ∈ sr.attach, rq q *
        MvPolynomial.map ((MvPolynomial.C : B →+* MvPolynomial (Fin d) B).comp (algebraMap L B)) q.val
    have hdiff_P : ∀ α : σ →₀ ℕ, diff.coeff α ∈ P := fun α => by
      change φ.toRingHom (diff.coeff α) = 0
      rw [← coeff_map φ.toRingHom]
      have hmap_f : MvPolynomial.map (φ : MvPolynomial (Fin d) B →+* K) f_lift = f := by
        rw [hf_eq, ← Finset.sum_attach sf]
        dsimp [f_lift]; simp_rw [map_sum, map_mul, map_C, map_map]
        exact Finset.sum_congr rfl fun i _ => by
          have hx : (φ : MvPolynomial (Fin d) B →+* K)
              (X (eqv.symm ⟨i.val, Finset.mem_union_left _ (Finset.mem_union_left _ i.property)⟩)) = eB i.val := by
            simp [φ]
          rw [hx]
          congr 1; apply congrArg (fun g => MvPolynomial.map g (cf i.val))
          ext b; simp [φ]
      have hmap_h : MvPolynomial.map (φ : MvPolynomial (Fin d) B →+* K) h_lift = h := by
        rw [hh_eq, ← Finset.sum_attach sh]
        dsimp [h_lift]; simp_rw [map_sum, map_mul, map_C, map_map]
        exact Finset.sum_congr rfl fun j _ => by
          have hx : (φ : MvPolynomial (Fin d) B →+* K)
              (X (eqv.symm ⟨j.val, Finset.mem_union_left _ (Finset.mem_union_right _ j.property)⟩)) = eB j.val := by
            simp [φ]
          rw [hx]
          congr 1; apply congrArg (fun g => MvPolynomial.map g (ch j.val))
          ext b; simp [φ]
      have hmap_diff : MvPolynomial.map (φ : MvPolynomial (Fin d) B →+* K) diff = 0 := by
        dsimp [diff]; rw [map_sub, map_mul, hmap_f, hmap_h, map_sum, hfh_eq, ← Finset.sum_attach sr]
        apply sub_eq_zero.mpr
        exact Finset.sum_congr rfl fun q _ => by
          rw [map_mul, show MvPolynomial.map (φ : MvPolynomial (Fin d) B →+* K) (rq q) = r q from hrq q, map_map]
          congr 1; apply congrArg (fun g => MvPolynomial.map g q.val)
          ext c; simp [φ, IsScalarTower.algebraMap_apply L B K]
      change (MvPolynomial.map (φ : MvPolynomial (Fin d) B →+* K) diff).coeff α = 0
      rw [hmap_diff]; simp
    -- Specialize diff at z to obtain f_z * h_z ∈ JB!
    let evz : MvPolynomial (Fin d) B →+* B := eval z
    let fz : MvPolynomial σ B := MvPolynomial.map evz f_lift
    let hz : MvPolynomial σ B := MvPolynomial.map evz h_lift
    have hdiff_z : MvPolynomial.map evz diff = 0 := by
      ext α; rw [coeff_map]; exact hzP _ (hdiff_P α)
    have hfzhz : fz * hz ∈ JB := by
      have h1 : fz * hz = ∑ q ∈ sr.attach,
          MvPolynomial.map evz (rq q) * MvPolynomial.map (algebraMap L B) q.val := by
        apply sub_eq_zero.mp
        have hsub0 : MvPolynomial.map evz f_lift * MvPolynomial.map evz h_lift -
            ∑ q ∈ sr.attach, MvPolynomial.map evz (rq q) *
              MvPolynomial.map (evz.comp ((MvPolynomial.C : B →+* MvPolynomial (Fin d) B).comp (algebraMap L B))) q.val = 0 := by
          simpa [diff, map_sub, map_mul, map_sum, MvPolynomial.map_map] using hdiff_z
        refine (Eq.trans ?_ hsub0)
        dsimp [fz, hz]; congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        congr 1; apply congrArg (fun g => MvPolynomial.map g q.val)
        ext c; simp [evz]
      rw [h1]
      exact JB.sum_mem fun q _ => JB.mul_mem_left _ (Ideal.mem_map_of_mem _ (hsr q.val q.property))
    have hfz_eq : fz = ∑ i ∈ sf.attach,
        C (z (eqv.symm ⟨i.val, Finset.mem_union_left _ (Finset.mem_union_left _ i.property)⟩)) * cf i.val := by
      dsimp [fz, f_lift]; simp_rw [map_sum, map_mul, map_C, map_map]
      exact Finset.sum_congr rfl fun i _ => by
        have hcomp : evz.comp (MvPolynomial.C : B →+* MvPolynomial (Fin d) B) = RingHom.id B := by
          ext b; simp [evz]
        rw [hcomp, MvPolynomial.map_id]; simp [evz]
    have hhz_eq : hz = ∑ j ∈ sh.attach,
        C (z (eqv.symm ⟨j.val, Finset.mem_union_left _ (Finset.mem_union_right _ j.property)⟩)) * ch j.val := by
      dsimp [hz, h_lift]; simp_rw [map_sum, map_mul, map_C, map_map]
      exact Finset.sum_congr rfl fun j _ => by
        have hcomp : evz.comp (MvPolynomial.C : B →+* MvPolynomial (Fin d) B) = RingHom.id B := by
          ext b; simp [evz]
        rw [hcomp, MvPolynomial.map_id]; simp [evz]
    have hcoord_not : ∀ (s : Finset idx) (hs : s ⊆ S_all) (c : idx → MvPolynomial σ B)
        (κ : Module.Basis.ofVectorSpaceIndex B D),
        eval z (∑ t : Fin d, if (eqv t).val ∈ s then C (bD.repr (mkD (c (eqv t).val)) κ) * X t else 0) ≠ 0 →
        (∑ i ∈ s.attach, C (z (eqv.symm ⟨i.val, hs i.property⟩)) * c i.val) ∉ JB :=
      fun s hs c κ hzu hmem => hzu (by
        have h0 : bD.coord κ (mkD (∑ i ∈ s.attach, C (z (eqv.symm ⟨i.val, hs i.property⟩)) * c i.val)) = 0 := by
          rw [show mkD _ = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
        have hrhs : bD.coord κ (mkD (∑ i ∈ s.attach, C (z (eqv.symm ⟨i.val, hs i.property⟩)) * c i.val)) =
            ∑ i ∈ s.attach, bD.repr (mkD (c i.val)) κ * z (eqv.symm ⟨i.val, hs i.property⟩) := by
          change bD.coord κ (Ideal.Quotient.mk JB _) = _
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hmul : Ideal.Quotient.mk JB (C (z (eqv.symm ⟨i.val, hs i.property⟩)) * c i.val) =
              z (eqv.symm ⟨i.val, hs i.property⟩) • mkD (c i.val) := by
            rw [← MvPolynomial.smul_eq_C_mul]
            exact map_smul (Ideal.Quotient.mkₐ B JB) _ _
          rw [hmul, map_smul, smul_eq_mul, Module.Basis.coord_apply, mul_comm]
        have hsum : eval z (∑ t : Fin d,
              if (eqv t).val ∈ s then C (bD.repr (mkD (c (eqv t).val)) κ) * X t else 0) =
            ∑ i ∈ s.attach, bD.repr (mkD (c i.val)) κ * z (eqv.symm ⟨i.val, hs i.property⟩) := by
          rw [map_sum]
          have h1 : ∑ t : Fin d, eval z
              (if (eqv t).val ∈ s then C (bD.repr (mkD (c (eqv t).val)) κ) * X t else 0) =
              ∑ i ∈ S_all.attach, if i.val ∈ s then bD.repr (mkD (c i.val)) κ * z (eqv.symm i) else 0 :=
            Fintype.sum_equiv eqv _ _ fun t => by split_ifs <;> simp
          rw [h1, ← Finset.sum_filter]
          refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_attach _ _)
            (fun a _ b _ h => Subtype.ext (congrArg (fun x : s => x.val) h))
            (fun i _ => ⟨⟨i.val, hs i.property⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, i.property⟩, rfl⟩)
            fun _ _ => rfl
        exact hsum.trans (hrhs.symm.trans h0))
    have hfz_not : fz ∉ JB := hfz_eq ▸ hcoord_not sf
      (fun _ hi => Finset.mem_union_left _ (Finset.mem_union_left _ hi)) cf κ1 hzu1
    have hhz_not : hz ∉ JB := hhz_eq ▸ hcoord_not sh
      (fun _ hi => Finset.mem_union_left _ (Finset.mem_union_right _ hi)) ch κ2 hzu2
    exact (hprime.mem_or_mem hfzhz).elim hfz_not hhz_not

end PrimeBaseChange

end ICCDL
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv4.
   The root and tangent-space arguments here use the common SatakeData interface. -/

noncomputable section
namespace ICCDL
open MvPolynomial
open scoped Matrix

section CentralEqs

/-- Characterization of `g₀ ∈ G(E)` commuting with a `ZMod p`-basis `b` of `span(G(K₀))`:
it is diagonal, constant on `w`-fibers, equal to `TcV.T w t₀` for some `t₀ : Fin r → Eˣ`,
and satisfies `TcV.ev t₀ d.1 = 1` for every `d ∈ D`. -/
lemma central_of_comm_G_eqs (p n r : ℕ) [Fact p.Prime]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {B : Type} [Field B] [CharP B p] [IsAlgClosed B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    {m : ℕ} (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p))
    {K₁ : Type} [Field K₁] [Fintype K₁] [Algebra (ZMod p) K₁]
    (hb_K1 : ∀ k, (b k).map (algebraMap (ZMod p) K₁) ∈
      Submodule.span K₁ {M : Matrix (Fin n) (Fin n) K₁ |
        ∃ g : (Matrix (Fin n) (Fin n) K₁)ˣ,
          (∀ q ∈ S, eval₂ (Int.castRingHom K₁) (cdMat g.val g.inv) q = 0) ∧ g.val = M})
    (hb_span_all : ∀ (E : Type) [Field E] [CharP E p] (g : (Matrix (Fin n) (Fin n) E)ˣ),
      (∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat g.val g.inv) q = 0) →
      g.val ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)) ∧
      g.inv ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)))
    {E : Type} [Field E] [CharP E p]
    {g0 : (Matrix (Fin n) (Fin n) E)ˣ}
    (hg0 : ∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat g0.val g0.inv) q = 0)
    (hcomm : ∀ k : Fin m, Commute g0.val ((b k).map (ZMod.castHom (dvd_refl p) E))) :
    ∃ t0 : Fin r → Eˣ, g0.val = TcV.T w t0 ∧ ∀ d ∈ D, TcV.ev t0 d.1 = 1 := by
  classical
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  let liftZ : ZMod p → ℤ := fun c => (c.val : ℤ)
  have hlift_cast : ∀ (R : Type) [Field R] [CharP R p] (c : ZMod p),
      Int.castRingHom R (liftZ c) = ZMod.castHom (dvd_refl p) R c := fun R _ _ c => by
    have h1 : Int.castRingHom R (c.val : ℤ) = (c.val : R) := by simp
    have h2 : ZMod.castHom (dvd_refl p) R c = (c.val : R) := by
      have hc : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
      rw [← hc, map_natCast, ZMod.natCast_zmod_val]
    exact h1.trans h2.symm
  let commEq : Fin m → Fin n → Fin n → MvPolynomial (Bool × Fin n × Fin n) ℤ := fun k i j =>
    (∑ l : Fin n, X (true, i, l) * C (liftZ (b k l j))) -
    (∑ l : Fin n, C (liftZ (b k i l)) * X (true, l, j))
  let SZ : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ) :=
    S ∪ {q | ∃ k i j, commEq k i j = q}
  have hcomm_ev : ∀ (R : Type) [Field R] [CharP R p] (g : (Matrix (Fin n) (Fin n) R)ˣ)
      (k : Fin m) (i j : Fin n),
      eval₂ (Int.castRingHom R) (cdMat g.val g.inv) (commEq k i j) =
      (g.val * (b k).map (ZMod.castHom (dvd_refl p) R) -
       (b k).map (ZMod.castHom (dvd_refl p) R) * g.val) i j := fun R _ _ g k i j => by
    have hevC : ∀ z : ZMod p, eval₂ (Int.castRingHom R) (cdMat g.val g.inv) (C (liftZ z)) =
        ZMod.castHom (dvd_refl p) R z := fun z => (eval₂_C _ _ _).trans (hlift_cast R z)
    simp only [commEq, eval₂_sub, eval₂_sum, eval₂_mul, eval₂_X, hevC, cdMat, ite_true,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply]
  let ZG : Subgroup (Matrix (Fin n) (Fin n) B)ˣ := Subgroup.center G |>.map G.subtype
  have hSZ : ∀ g, g ∈ ZG ↔ ∀ q ∈ SZ, eval₂ (Int.castRingHom B) (cdMat g.val g.inv) q = 0 := by
    intro g
    constructor
    · rintro ⟨⟨g', hg'⟩, hcent, rfl⟩ q (hqS | ⟨k, i, j, rfl⟩)
      · exact (hS g').mp hg' q hqS
      · change eval₂ (Int.castRingHom B) (cdMat g'.val g'.inv) (commEq k i j) = 0
        rw [hcomm_ev B g' k i j]
        -- b k lies in span_B G(B) via K₁ → B.
        let ιK1 : K₁ →ₐ[ZMod p] B :=
          IsAlgClosed.lift (R := ZMod p) (S := K₁) (M := B)
        have hmem_spanG : ∀ M ∈ Submodule.span K₁ {M : Matrix (Fin n) (Fin n) K₁ |
            ∃ u : (Matrix (Fin n) (Fin n) K₁)ˣ,
              (∀ q ∈ S, eval₂ (Int.castRingHom K₁) (cdMat u.val u.inv) q = 0) ∧ u.val = M},
            Commute g'.val (M.map ιK1.toRingHom) := fun M hM => by
          refine Submodule.span_induction ?_ (by simp [Commute, SemiconjBy])
            (fun a c _ _ ha hc => by
              rw [show (a + c).map ιK1.toRingHom = a.map ιK1.toRingHom + c.map ιK1.toRingHom by ext x y; simp]
              exact ha.add_right hc)
            (fun c a _ ha => by
              rw [show (c • a).map ιK1.toRingHom = ιK1 c • a.map ιK1.toRingHom by ext x y; simp]
              exact ha.smul_right _) hM
          rintro _ ⟨u, hu, rfl⟩
          let uB : (Matrix (Fin n) (Fin n) B)ˣ :=
            ⟨u.val.map ιK1.toRingHom, u.inv.map ιK1.toRingHom,
              by ext x y
                 have h := congrArg (fun M : Matrix (Fin n) (Fin n) K₁ => ιK1 (M x y)) u.val_inv
                 simp only [Matrix.mul_apply, map_sum, map_mul] at h
                 by_cases hxy : x = y <;> simpa [Matrix.mul_apply, Matrix.one_apply, hxy] using h,
              by ext x y
                 have h := congrArg (fun M : Matrix (Fin n) (Fin n) K₁ => ιK1 (M x y)) u.inv_val
                 simp only [Matrix.mul_apply, map_sum, map_mul] at h
                 by_cases hxy : x = y <;> simpa [Matrix.mul_apply, Matrix.one_apply, hxy] using h⟩
          have huB : uB ∈ G := (hS uB).mpr fun q hq => by
            have h0 : ιK1.toRingHom (eval₂ (Int.castRingHom K₁) (cdMat u.val u.inv) q) = 0 := by
              change ιK1 _ = 0; rw [hu q hq, map_zero]
            rw [hom_eval₂] at h0
            have hcomp : ιK1.toRingHom.comp (Int.castRingHom K₁) = Int.castRingHom B := RingHom.ext_int _ _
            have hcd : (fun z => ιK1.toRingHom (cdMat u.val u.inv z)) = cdMat uB.val uB.inv :=
              funext fun ⟨bl, x, y⟩ => by cases bl <;> rfl
            rw [hcomp, hcd] at h0; exact h0
          have hc := congrArg (fun u : G => u.val.val) (Subgroup.mem_center_iff.mp hcent ⟨uB, huB⟩)
          exact hc.symm
        have heq_b : ((b k).map (algebraMap (ZMod p) K₁)).map ιK1.toRingHom =
            (b k).map (ZMod.castHom (dvd_refl p) B) := by
          ext x y; simp only [Matrix.map_apply]
          exact congrFun (congrArg DFunLike.coe (RingHom.ext_zmod
            (ιK1.toRingHom.comp (algebraMap (ZMod p) K₁)) (ZMod.castHom (dvd_refl p) B))) _
        have hck := hmem_spanG _ (hb_K1 k)
        rw [heq_b] at hck
        have := sub_eq_zero.mpr hck.eq
        exact congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) this
    · intro hq
      have hgG : g ∈ G := (hS g).mpr fun q hqS => hq q (Or.inl hqS)
      refine ⟨⟨g, hgG⟩, Subgroup.mem_center_iff.mpr fun ⟨h, hh⟩ => Subtype.ext (Units.ext ?_), rfl⟩
      have hspan := (hb_span_all B h ((hS h).mp hh)).1
      have hc_mat : Commute h.val g.val := by
        refine Submodule.span_induction ?_ (by simp [Commute, SemiconjBy])
          (fun a c _ _ ha hc => ha.add_left hc)
          (fun c a _ ha => ha.smul_left c) hspan
        rintro _ ⟨k, rfl⟩
        symm
        apply Matrix.ext; intro i j
        have h0 := hq _ (Or.inr ⟨k, i, j, rfl⟩)
        rw [hcomm_ev B g k i j] at h0
        exact sub_eq_zero.mp h0
      exact hc_mat.eq
  have hg0_SZ : ∀ q ∈ SZ, eval₂ (Int.castRingHom E) (cdMat g0.val g0.inv) q = 0 := by
    rintro q (hqS | ⟨k, i, j, rfl⟩)
    · exact hg0 q hqS
    · rw [hcomm_ev E g0 k i j, sub_eq_zero.mpr (hcomm k).eq]; rfl
  have hZ_torus : ∀ g ∈ ZG, ∃ t : Fin r → Bˣ, g.val = TcV.T w t ∧ ∀ d ∈ D, TcV.ev t d.1 = 1 := by
    rintro _ ⟨g, hg, rfl⟩
    exact (center_iff_torus hmd g).mp hg
  -- 1. g0 is diagonal.
  have hdiag : ∀ i j : Fin n, i ≠ j → g0.val i j = 0 := fun i j hij => by
    have hvan : ∀ g ∈ ZG, eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat g.val g.inv)
        (X (true, i, j) : MvPolynomial (Bool × Fin n × Fin n) (ZMod p)) = 0 := fun g hg => by
      obtain ⟨t, ht, _⟩ := hZ_torus g hg
      simp [cdMat, ht, TcV.T, Matrix.diagonal_apply_ne _ hij]
    simpa [cdMat] using int_eqs_van p n hSZ hvan hg0_SZ
  -- 2. g0 has equal diagonal entries on each w-fiber.
  have hfib : ∀ i j : Fin n, w i = w j → g0.val i i = g0.val j j := fun i j hw => by
    have hvan : ∀ g ∈ ZG, eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat g.val g.inv)
        (X (true, i, i) - X (true, j, j) : MvPolynomial (Bool × Fin n × Fin n) (ZMod p)) = 0 := fun g hg => by
      obtain ⟨t, ht, _⟩ := hZ_torus g hg
      simp [cdMat, ht, TcV.T, hw]
    exact sub_eq_zero.mp (by simpa [cdMat] using int_eqs_van p n hSZ hvan hg0_SZ)
  -- 3. Diagonal entries of g0 are invertible.
  have hu_ne : ∀ i : Fin n, g0.val i i ≠ 0 := fun i h0 => by
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i i) g0.val_inv
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hdiag i j hj.symm, zero_mul]) (by simp), h0, zero_mul] at h1
    exact zero_ne_one h1
  let u : Fin n → Eˣ := fun i => Units.mk0 (g0.val i i) (hu_ne i)
  -- 4. Laurent monomial transfer lemma on ZG!
  have hlaurent : ∀ c : Fin n → ℤ,
      (∀ t : Fin r → Bˣ, (∀ d ∈ D, TcV.ev t d.1 = 1) → ∏ i : Fin n, TcV.ev t (w i) ^ c i = 1) →
      ∏ i : Fin n, u i ^ c i = 1 := fun c hc => by
    let cPos : Fin n → ℕ := fun i => (c i).toNat
    let cNeg : Fin n → ℕ := fun i => (-c i).toNat
    let f : MvPolynomial (Bool × Fin n × Fin n) (ZMod p) :=
      (∏ i : Fin n, X (true, i, i) ^ cPos i) - (∏ i : Fin n, X (true, i, i) ^ cNeg i)
    have hsplit : ∀ (R : Type) [Field R] (v : Fin n → Rˣ),
        (∏ i : Fin n, v i ^ c i = 1) ↔
        (∏ i : Fin n, (v i).val ^ cPos i) = (∏ i : Fin n, (v i).val ^ cNeg i) := fun R _ v => by
      have hterm : ∀ i : Fin n, v i ^ c i = v i ^ cPos i * (v i ^ cNeg i)⁻¹ := fun i => by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
        congr 1; dsimp [cPos, cNeg]; omega
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      rw [mul_inv_eq_one, Units.ext_iff]
      simp [Units.val_pow_eq_pow_val]
    have hvan : ∀ g ∈ ZG, eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat g.val g.inv) f = 0 := fun g hg => by
      obtain ⟨t, ht, hdt⟩ := hZ_torus g hg
      have heq := (hsplit B (fun i => TcV.ev t (w i))).mp (hc t hdt)
      have hv : ∀ i : Fin n, g.val i i = (TcV.ev t (w i)).val := fun i => by simp [ht, TcV.T]
      simpa [f, cdMat, map_sub, map_prod, map_pow, hv] using sub_eq_zero.mpr heq
    have hE := int_eqs_van p n hSZ hvan hg0_SZ
    have hEq : (∏ i : Fin n, (u i).val ^ cPos i) = (∏ i : Fin n, (u i).val ^ cNeg i) :=
      sub_eq_zero.mp (by simpa [f, cdMat, u, map_sub, map_prod, map_pow] using hE)
    exact (hsplit E u).mpr hEq
  -- 5. Construct t0 using hmd.2.2.2.1 (X is spanned by w i over ℤ).
  choose e_w he_w using fun k : Fin r => hmd.2.2.2.1 (Pi.single k 1)
  let t0 : Fin r → Eˣ := fun k => ∏ i : Fin n, u i ^ e_w k i
  have hprod_zpow_E : ∀ {α : Type} (s : Finset α) (x : Eˣ) (f : α → ℤ),
      ∏ a ∈ s, x ^ f a = x ^ ∑ a ∈ s, f a := fun s x f => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
  have hprod_zpow_B : ∀ {α : Type} (s : Finset α) (x : Bˣ) (f : α → ℤ),
      ∏ a ∈ s, x ^ f a = x ^ ∑ a ∈ s, f a := fun s x f => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
  have hpz_E : ∀ {α : Type} (s : Finset α) (f : α → Eˣ) (m : ℤ),
      (∏ a ∈ s, f a) ^ m = ∏ a ∈ s, f a ^ m := fun s f m => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih]
  have hpz_B : ∀ {α : Type} (s : Finset α) (f : α → Bˣ) (m : ℤ),
      (∏ a ∈ s, f a) ^ m = ∏ a ∈ s, f a ^ m := fun s f m => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih]
  have hev_t0 : ∀ x : TcV.X r, TcV.ev t0 x = ∏ i : Fin n, u i ^ (∑ k : Fin r, e_w k i * x k) := fun x => by
    unfold TcV.ev
    simp_rw [t0, hpz_E, ← zpow_mul]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun i _ => hprod_zpow_E _ _ _
  have ht0_eq : ∀ i0 : Fin n, TcV.ev t0 (w i0) = u i0 := fun i0 => by
    rw [hev_t0]
    let c : Fin n → ℤ := fun i => (∑ k : Fin r, e_w k i * w i0 k) - if i = i0 then 1 else 0
    have hc : ∏ i : Fin n, u i ^ c i = 1 := hlaurent c fun t _ => by
      have h1 : ∏ i : Fin n, TcV.ev t (w i) ^ (∑ k : Fin r, e_w k i * w i0 k) = TcV.ev t (w i0) := by
        unfold TcV.ev
        simp_rw [hpz_B, ← zpow_mul]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [hprod_zpow_B]
        congr 1
        have hsum : ∑ i : Fin n, w i k * ∑ l : Fin r, e_w l i * w i0 l =
            ∑ l : Fin r, (∑ i : Fin n, e_w l i * w i k) * w i0 l := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
        rw [hsum, Finset.sum_eq_single k]
        · have := (he_w k k).symm; simp [Pi.single_apply] at this; rw [this, one_mul]
        · intro l _ hlk; have := (he_w l k).symm; simp [Pi.single_apply, hlk.symm] at this; rw [this, zero_mul]
        · intro h; exact absurd (Finset.mem_univ k) h
      have h2 : ∏ i : Fin n, TcV.ev t (w i) ^ c i =
          (∏ i : Fin n, TcV.ev t (w i) ^ (∑ k : Fin r, e_w k i * w i0 k)) * (TcV.ev t (w i0))⁻¹ := by
        have hsp : ∀ i : Fin n, TcV.ev t (w i) ^ c i =
            TcV.ev t (w i) ^ (∑ k : Fin r, e_w k i * w i0 k) *
            (TcV.ev t (w i) ^ (if i = i0 then (1 : ℤ) else 0))⁻¹ := fun i => by
          dsimp [c]; rw [zpow_sub]
        simp_rw [hsp, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
        congr 1; congr 1
        rw [Finset.prod_eq_single i0 (fun i _ hi => by simp [hi]) (by simp)]; simp
      rw [h2, h1, mul_inv_cancel]
    have hsplit : ∏ i : Fin n, u i ^ c i =
        (∏ i : Fin n, u i ^ (∑ k : Fin r, e_w k i * w i0 k)) * (u i0)⁻¹ := by
      have hsp : ∀ i : Fin n, u i ^ c i =
          u i ^ (∑ k : Fin r, e_w k i * w i0 k) * (u i ^ (if i = i0 then (1 : ℤ) else 0))⁻¹ := fun i => by
        dsimp [c]; rw [zpow_sub]
      simp_rw [hsp, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      congr 1; congr 1
      rw [Finset.prod_eq_single i0 (fun i _ hi => by simp [hi]) (by simp)]; simp
    exact mul_inv_eq_one.mp (hsplit.symm.trans hc)
  have ht0_D : ∀ d ∈ D, TcV.ev t0 d.1 = 1 := fun d hd => by
    rw [hev_t0]
    refine hlaurent (fun i => ∑ k : Fin r, e_w k i * d.1 k) fun t hdt => ?_
    have h1 : ∏ i : Fin n, TcV.ev t (w i) ^ (∑ k : Fin r, e_w k i * d.1 k) = TcV.ev t d.1 := by
      unfold TcV.ev
      simp_rw [hpz_B, ← zpow_mul]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hprod_zpow_B]
      congr 1
      have hsum : ∑ i : Fin n, w i k * ∑ l : Fin r, e_w l i * d.1 l =
          ∑ l : Fin r, (∑ i : Fin n, e_w l i * w i k) * d.1 l := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, Finset.sum_eq_single k]
      · have := (he_w k k).symm; simp [Pi.single_apply] at this; rw [this, one_mul]
      · intro l _ hlk; have := (he_w l k).symm; simp [Pi.single_apply, hlk.symm] at this; rw [this, zero_mul]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [h1]; exact hdt d hd
  refine ⟨t0, ?_, ht0_D⟩
  ext i j
  by_cases hij : i = j
  · subst hij; simp [TcV.T, ht0_eq i, u]
  · simp [TcV.T, Matrix.diagonal_apply_ne _ hij, hdiag i j hij]

end CentralEqs

end ICCDL
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv5.
   The root and tangent-space arguments here use the common SatakeData interface. -/

noncomputable section
namespace ICCDL
open MvPolynomial
open scoped Matrix

section CoordinateChart

/-- Any polynomial over a field whose constant term and all first `pderiv`s at `0`
vanish lies in `m_0^2`, where `m_0 = Ideal.span (Set.range X)`. -/
private lemma mem_span_X_sq_of_eval_pderiv_zero {F σ : Type*} [Field F] [Fintype σ]
    (q : MvPolynomial σ F)
    (h0 : eval 0 q = 0)
    (hd : ∀ j : σ, eval 0 (pderiv j q) = 0) :
    q ∈ (Ideal.span (Set.range (X : σ → MvPolynomial σ F))) ^ 2 := by
  classical
  let m0 : Ideal (MvPolynomial σ F) := Ideal.span (Set.range X)
  have hsum : q = ∑ α ∈ q.support, monomial α (q.coeff α) := q.as_sum
  rw [hsum]
  refine Ideal.sum_mem _ fun α hα => ?_
  have hdeg : 2 ≤ α.sum (fun _ e => e) := by
    by_contra hlt; push_neg at hlt
    have hc_ne : q.coeff α ≠ 0 := mem_support_iff.mp hα
    by_cases hzero : α = 0
    · subst hzero
      have hconst : eval 0 q = q.coeff 0 := by
        rw [eval_eq', Finset.sum_eq_single 0]
        · simp
        · intro β _ hβ
          obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hβ
          have : ∏ i : σ, (0 : F) ^ β i = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
          have h0_eq : (0 : σ → F) = fun _ => 0 := rfl
          rw [h0_eq, this, mul_zero]
        · intro h; simp [notMem_support_iff.mp h]
      exact hc_ne (hconst.symm.trans h0)
    · have hsum1 : α.sum (fun _ e => e) = 1 := by
        have hpos : 0 < α.sum (fun _ e => e) := by
          obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hzero
          have hj_ne : α j ≠ 0 := hj
          have : α j ≤ α.sum (fun _ e => e) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj_ne)
          omega
        omega
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hzero
      have hj_ne : α j ≠ 0 := hj
      have hα_eq : α = Finsupp.single j 1 := by
        have hj_le : α j ≤ 1 := by
          have : α j ≤ α.sum (fun _ e => e) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj_ne)
          omega
        have hj1 : α j = 1 := by omega
        ext i
        by_cases hij : i = j
        · subst hij; simp [hj1]
        · simp only [Finsupp.single_apply, ite_eq_right (Ne.symm hij)]
          by_contra hi
          have hpair : α j + α i ≤ α.sum (fun _ e => e) :=
            Finset.add_le_sum (f := fun k => α k) (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hj_ne) (Finsupp.mem_support_iff.mpr hi) (Ne.symm hij)
          omega
      subst hα_eq
      have hpd : eval 0 (pderiv j q) = q.coeff (Finsupp.single j 1) := by
        rw [show pderiv j q = ∑ β ∈ q.support, pderiv j (monomial β (q.coeff β)) by
          conv_lhs => rw [q.as_sum]
          exact map_sum (pderiv j) _ _, map_sum]
        rw [Finset.sum_eq_single (Finsupp.single j 1)]
        · rw [pderiv_monomial]; simp
        · intro β _ hβ
          rw [pderiv_monomial]
          by_cases hbj : β j = 0
          · simp [hbj]
          · have hsub_ne : β - Finsupp.single j 1 ≠ 0 := by
              intro hz; apply hβ; ext i
              have hi := congrFun (congrArg DFunLike.coe hz) i
              by_cases hij : i = j
              · subst hij
                have hi0 : β i - 1 = 0 := by
                  have := congrFun (congrArg DFunLike.coe hz) i
                  simpa [Finsupp.single_eq_same] using this
                rw [Finsupp.single_eq_same]
                have hbj_pos : 0 < β i := Nat.pos_of_ne_zero hbj
                omega
              · have hsub_i : (β - Finsupp.single j 1 : σ →₀ ℕ) i = β i := by
                  simp [Finsupp.single_eq_of_ne hij]
                rw [hsub_i] at hi
                rw [Finsupp.single_eq_of_ne hij]; exact hi
            obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hsub_ne
            have hi_ne : (β - Finsupp.single j 1 : σ →₀ ℕ) i ≠ 0 := hi
            rw [eval_monomial]
            have : (β - Finsupp.single j 1 : σ →₀ ℕ).prod (fun n e => (0 : σ → F) n ^ e) = 0 := by
              unfold Finsupp.prod
              exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi_ne) (zero_pow hi_ne)
            rw [this, mul_zero]
        · intro h; simp [notMem_support_iff.mp h]
      exact hc_ne (hpd.symm.trans (hd j))
  -- Any monomial of total degree ≥ 2 lies in m0^2.
  rw [monomial_eq]
  refine Ideal.mul_mem_left _ _ ?_
  have hprod_mem : ∀ (β : σ →₀ ℕ) (k : ℕ), k ≤ β.sum (fun _ e => e) →
      β.prod (fun i e => X i ^ e) ∈ m0 ^ k := by
    intro β
    induction β using Finsupp.induction with
    | zero =>
      intro k hk; simp only [Finsupp.sum_zero_index, Nat.le_zero] at hk
      subst hk; simp [pow_zero]
    | @single_add i e β hi he ih =>
      intro k hk
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hk
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      rw [show (Finsupp.single i e).prod (fun i e => (X i : MvPolynomial σ F) ^ e) = X i ^ e from
        Finsupp.prod_single_index (pow_zero _)]
      have hX_pow : ∀ a : ℕ, (X i : MvPolynomial σ F) ^ a ∈ m0 ^ a := fun a =>
        Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) a
      have hle : k ≤ e + β.sum (fun _ d => d) := hk
      let k1 := min e k
      let k2 := k - k1
      have hsum_k : k1 + k2 = k := by omega
      have h1 : (X i : MvPolynomial σ F) ^ e ∈ m0 ^ k1 :=
        Ideal.pow_le_pow_right (min_le_left e k) (hX_pow e)
      have h2 : β.prod (fun j d => X j ^ d) ∈ m0 ^ k2 :=
        ih k2 (by omega)
      rw [← hsum_k, pow_add]
      exact Ideal.mul_mem_mul h1 h2
  exact hprod_mem α 2 hdeg

private lemma qL_map_eq_QB {n m p : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [CharP (AlgebraicClosure F) p]
    {L : IntermediateField F (AlgebraicClosure F)}
    (e : Fin m → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (he_L : ∀ k i j, e k i j ∈ L)
    (J0 : Ideal (MvPolynomial (Bool × Fin n × Fin n) (ZMod p)))
    (J_G : Ideal (MvPolynomial (Bool × Fin n × Fin n) (AlgebraicClosure F)))
    (hJ0_eq : J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) (AlgebraicClosure F))) = J_G)
    (φB : (Bool × Fin n × Fin n) → MvPolynomial (Fin m ⊕ Fin m) (AlgebraicClosure F))
    (hφB : ∀ (bl : Bool) (i j : Fin n),
      φB (bl, i, j) = if bl then
        C ((1 : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) i j) + ∑ k : Fin m, C (e k i j) * X (Sum.inl k)
      else
        C ((1 : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) i j) + ∑ k : Fin m, C (e k i j) * X (Sum.inr k)) :
    let B := AlgebraicClosure F
    let ΦB : MvPolynomial (Bool × Fin n × Fin n) B →+* MvPolynomial (Fin m ⊕ Fin m) B := eval₂Hom C φB
    let Q_B : Ideal (MvPolynomial (Fin m ⊕ Fin m) B) := J_G.map ΦB
    let Q_L : Ideal (MvPolynomial (Fin m ⊕ Fin m) L) := Q_B.comap (MvPolynomial.map (algebraMap L B))
    Q_L.map (MvPolynomial.map (algebraMap L B)) = Q_B := by
  intro B ΦB Q_B Q_L
  let Z := Bool × Fin n × Fin n
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  haveI : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  letI : Algebra (ZMod p) L := ZMod.algebra L p
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  let eL : Fin m → Matrix (Fin n) (Fin n) L := fun k i j => ⟨e k i j, he_L k i j⟩
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl)
  let φL : Z → MvPolynomial (Fin m ⊕ Fin m) L := fun z =>
    match z.1 with
    | true => C (if z.2.1 = z.2.2 then (1 : L) else 0) +
        ∑ k : Fin m, C (eL k z.2.1 z.2.2) * X (Sum.inl k)
    | false => C (if z.2.1 = z.2.2 then (1 : L) else 0) +
        ∑ k : Fin m, C (eL k z.2.1 z.2.2) * X (Sum.inr k)
  let ΦL : MvPolynomial Z L →+* MvPolynomial (Fin m ⊕ Fin m) L := eval₂Hom C φL
  have hcomm : (MvPolynomial.map (algebraMap L B)).comp ΦL =
      ΦB.comp (MvPolynomial.map (algebraMap L B)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.map (algebraMap L B) (eval₂Hom C φL (C c)) =
        eval₂Hom C φB (MvPolynomial.map (algebraMap L B) (C c))
      rw [eval₂Hom_C, map_C, map_C, eval₂Hom_C]
    · rintro ⟨bl, i, j⟩
      rw [RingHom.comp_apply, RingHom.comp_apply, eval₂Hom_X', map_X, eval₂Hom_X']
      cases bl
      · change MvPolynomial.map (algebraMap L B)
          (C (if i = j then (1 : L) else 0) + ∑ k : Fin m, C (eL k i j) * X (Sum.inr k)) =
          φB (false, i, j)
        rw [hφB false i j]; simp only [Bool.false_eq_true, ite_false, map_add, map_C, map_sum]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ => ?_)
        · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        · rw [map_mul, map_C, map_X]; exact congrArg (· * X (Sum.inr k)) (congrArg C rfl)
      · change MvPolynomial.map (algebraMap L B)
          (C (if i = j then (1 : L) else 0) + ∑ k : Fin m, C (eL k i j) * X (Sum.inl k)) =
          φB (true, i, j)
        rw [hφB true i j]; simp only [ite_true, map_add, map_C, map_sum]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ => ?_)
        · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        · rw [map_mul, map_C, map_X]; exact congrArg (· * X (Sum.inl k)) (congrArg C rfl)
  have hJ_eq_L : J_G = (J0.map (MvPolynomial.map (algebraMap (ZMod p) L))).map
      (MvPolynomial.map (algebraMap L B)) := by
    rw [← hJ0_eq, Ideal.map_map]; congr 1
    refine RingHom.ext fun q => ?_
    change MvPolynomial.map (ZMod.castHom (dvd_refl p) B) q =
      MvPolynomial.map (algebraMap L B) (MvPolynomial.map (algebraMap (ZMod p) L) q)
    rw [MvPolynomial.map_map]; exact congrArg (fun φ => MvPolynomial.map φ q) (RingHom.ext_zmod _ _)
  calc Q_B = J_G.map ΦB := rfl
    _ = ((J0.map (MvPolynomial.map (algebraMap (ZMod p) L))).map
          (MvPolynomial.map (algebraMap L B))).map ΦB := by rw [hJ_eq_L]
    _ = ((J0.map (MvPolynomial.map (algebraMap (ZMod p) L))).map ΦL).map
          (MvPolynomial.map (algebraMap L B)) := by
        rw [Ideal.map_map, ← hcomm, ← Ideal.map_map]
    _ ≤ Q_L.map (MvPolynomial.map (algebraMap L B)) :=
        Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr fun r hr => by
          change MvPolynomial.map (algebraMap L B) (ΦL r) ∈ Q_B
          rw [show MvPolynomial.map (algebraMap L B) (ΦL r) =
            ΦB (MvPolynomial.map (algebraMap L B) r) from RingHom.congr_fun hcomm r]
          exact Ideal.mem_map_of_mem ΦB (by rw [hJ_eq_L]; exact Ideal.mem_map_of_mem _ hr))

private lemma formallySmooth_of_bij {R A C : Type*} [CommRing R] [CommRing A] [CommRing C]
    [Algebra R A] [Algebra R C] (hA : Algebra.FormallySmooth R A)
    (f : A → C) (g : C → A)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y)
    (hmul : ∀ x y, f (x * y) = f x * f y)
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hcomm : ∀ r : R, f (algebraMap R A r) = algebraMap R C r) :
    Algebra.FormallySmooth R C := by
  haveI := hA
  exact Algebra.FormallySmooth.of_equiv
    { toFun := f, invFun := g, left_inv := hfg, right_inv := hgf,
      map_mul' := hmul, map_add' := hadd, commutes' := hcomm }

private lemma loc_quot_right_inv {B R : Type*} [Field B] [CommRing R] [Algebra B R]
    (m0_B Q_B : Ideal R) [m0_B.IsPrime]
    (S_B : Type*) [CommRing S_B] [Algebra R S_B] [Algebra B S_B] [IsScalarTower B R S_B]
    [IsLocalization.AtPrime S_B m0_B]
    (I_S : Ideal S_B) (I' : Ideal (S_B ⧸ I_S))
    (pQ : Ideal (R ⧸ Q_B)) [pQ.IsPrime]
    (L_Q : Type*) [CommRing L_Q] [Algebra (R ⧸ Q_B) L_Q] [Algebra B L_Q]
    [IsScalarTower B (R ⧸ Q_B) L_Q] [IsLocalization.AtPrime L_Q pQ]
    (baseToLQ : S_B →ₐ[B] L_Q)
    (hbase_eq : ∀ r : R, baseToLQ (algebraMap R S_B r) = algebraMap (R ⧸ Q_B) L_Q (Ideal.Quotient.mk Q_B r))
    (toQ : (S_B ⧸ I_S) ⧸ I' →ₐ[B] L_Q)
    (hto_eq : ∀ x : S_B, toQ (Ideal.Quotient.mk I' (Ideal.Quotient.mk I_S x)) = baseToLQ x)
    (fromQ : L_Q →ₐ[B] (S_B ⧸ I_S) ⧸ I')
    (hfrom_eq : ∀ r : R, fromQ (algebraMap (R ⧸ Q_B) L_Q (Ideal.Quotient.mk Q_B r)) =
      Ideal.Quotient.mk I' (Ideal.Quotient.mk I_S (algebraMap R S_B r))) :
    ∀ z : (S_B ⧸ I_S) ⧸ I', fromQ (toQ z) = z := fun z => by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective m0_B.primeCompl x
  have ht : fromQ (algebraMap _ L_Q (Ideal.Quotient.mk Q_B t.val)) *
      fromQ (toQ (Ideal.Quotient.mk I' (Ideal.Quotient.mk I_S (IsLocalization.mk' S_B r t)))) =
      fromQ (algebraMap _ L_Q (Ideal.Quotient.mk Q_B r)) := by
    rw [← map_mul]; congr 1
    rw [hto_eq, ← hbase_eq t.val, ← map_mul, IsLocalization.mk'_spec' S_B r t, hbase_eq r]
  have hu : IsUnit (Ideal.Quotient.mk I' (Ideal.Quotient.mk I_S (algebraMap R S_B t.val))) :=
    (IsLocalization.map_units S_B t).map ((Ideal.Quotient.mk I').comp (Ideal.Quotient.mk I_S))
  apply hu.mul_left_cancel
  rw [← hfrom_eq t.val, ht, hfrom_eq r, hfrom_eq t.val, ← map_mul, ← map_mul]
  congr 2; exact (IsLocalization.mk'_spec' S_B r t).symm

private lemma loc_quot_left_inv {B R : Type*} [Field B] [CommRing R] [Algebra B R]
    (Q_B : Ideal R)
    (S_B : Type*) [CommRing S_B] [Algebra R S_B] [Algebra B S_B] [IsScalarTower B R S_B]
    (I_S : Ideal S_B) (I' : Ideal (S_B ⧸ I_S))
    (pQ : Ideal (R ⧸ Q_B)) [pQ.IsPrime]
    (L_Q : Type*) [CommRing L_Q] [Algebra (R ⧸ Q_B) L_Q] [Algebra B L_Q]
    [IsScalarTower B (R ⧸ Q_B) L_Q] [IsLocalization.AtPrime L_Q pQ]
    (baseToLQ : S_B →ₐ[B] L_Q)
    (hbase_eq : ∀ r : R, baseToLQ (algebraMap R S_B r) = algebraMap (R ⧸ Q_B) L_Q (Ideal.Quotient.mk Q_B r))
    (toQ : (S_B ⧸ I_S) ⧸ I' →ₐ[B] L_Q)
    (hto_eq : ∀ x : S_B, toQ (Ideal.Quotient.mk I' (Ideal.Quotient.mk I_S x)) = baseToLQ x)
    (fromQ : L_Q →ₐ[B] (S_B ⧸ I_S) ⧸ I')
    (hfrom_eq : ∀ r : R, fromQ (algebraMap (R ⧸ Q_B) L_Q (Ideal.Quotient.mk Q_B r)) =
      Ideal.Quotient.mk I' (Ideal.Quotient.mk I_S (algebraMap R S_B r))) :
    ∀ z : L_Q, toQ (fromQ z) = z := fun z => by
  obtain ⟨⟨y, t⟩, rfl⟩ := IsLocalization.mk'_surjective pQ.primeCompl z
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective t.val
  let tu : pQ.primeCompl := ⟨Ideal.Quotient.mk Q_B u, hu ▸ t.property⟩
  have htu : IsLocalization.mk' L_Q (Ideal.Quotient.mk Q_B r) t =
      IsLocalization.mk' L_Q (Ideal.Quotient.mk Q_B r) tu := by
    congr 1; exact Subtype.ext hu.symm
  have hu_unit : IsUnit (algebraMap (R ⧸ Q_B) L_Q tu.val) :=
    IsLocalization.map_units L_Q tu
  apply hu_unit.mul_left_cancel
  have h1 : toQ (fromQ (algebraMap (R ⧸ Q_B) L_Q tu.val)) = algebraMap (R ⧸ Q_B) L_Q tu.val := by
    change toQ (fromQ (algebraMap (R ⧸ Q_B) L_Q (Ideal.Quotient.mk Q_B u))) = _
    rw [hfrom_eq u, hto_eq, hbase_eq u]
  have h2 : toQ (fromQ (algebraMap (R ⧸ Q_B) L_Q (Ideal.Quotient.mk Q_B r))) =
      algebraMap (R ⧸ Q_B) L_Q (Ideal.Quotient.mk Q_B r) := by
    rw [hfrom_eq r, hto_eq, hbase_eq r]
  calc algebraMap (R ⧸ Q_B) L_Q tu.val *
        toQ (fromQ (IsLocalization.mk' L_Q (Ideal.Quotient.mk Q_B r) t))
      = toQ (fromQ (algebraMap _ L_Q tu.val)) *
        toQ (fromQ (IsLocalization.mk' L_Q (Ideal.Quotient.mk Q_B r) tu)) := by rw [h1, htu]
    _ = toQ (fromQ (algebraMap _ L_Q tu.val *
        IsLocalization.mk' L_Q (Ideal.Quotient.mk Q_B r) tu)) := by rw [← map_mul, ← map_mul]
    _ = toQ (fromQ (algebraMap _ L_Q (Ideal.Quotient.mk Q_B r))) := by
        rw [IsLocalization.mk'_spec' L_Q (Ideal.Quotient.mk Q_B r) tu]
    _ = algebraMap _ L_Q (Ideal.Quotient.mk Q_B r) := h2
    _ = algebraMap _ L_Q tu.val *
        IsLocalization.mk' L_Q (Ideal.Quotient.mk Q_B r) t := by
        rw [htu, IsLocalization.mk'_spec' L_Q (Ideal.Quotient.mk Q_B r) tu]

private lemma formallySmooth_quot_of_iso {B R : Type*} [Field B] [CommRing R] [Algebra B R]
    (m0_B Q_B I_B : Ideal R) [m0_B.IsPrime]
    (hQ_le_m0 : Q_B ≤ m0_B) (hIB_le : I_B ≤ Q_B)
    (hsm_QB : Algebra.FormallySmooth B (R ⧸ Q_B))
    (S_B : Type*) [CommRing S_B] [Algebra R S_B]
    [Algebra B S_B] [IsScalarTower B R S_B]
    [IsLocalization.AtPrime S_B m0_B]
    (I_S Q_S : Ideal S_B)
    (hI_S : I_S = I_B.map (algebraMap R S_B))
    (hQ_S : Q_S = Q_B.map (algebraMap R S_B))
    (I' : Ideal (S_B ⧸ I_S))
    (hI' : I' = Q_S.map (Ideal.Quotient.mk I_S)) :
    Algebra.FormallySmooth B ((S_B ⧸ I_S) ⧸ I') := by
  haveI := hsm_QB
  subst hI_S; subst hQ_S; subst hI'
  let I_S : Ideal S_B := I_B.map (algebraMap R S_B)
  let Q_S : Ideal S_B := Q_B.map (algebraMap R S_B)
  let S' := S_B ⧸ I_S
  let I' : Ideal S' := Q_S.map (Ideal.Quotient.mk I_S)
  let pQ : Ideal (R ⧸ Q_B) := m0_B.map (Ideal.Quotient.mk Q_B)
  haveI hpQ_prime : pQ.IsPrime :=
    Ideal.map_isPrime_of_surjective (Ideal.Quotient.mk_surjective (I := Q_B)) (by rwa [Ideal.mk_ker])
  let L_Q := Localization.AtPrime pQ
  haveI : Algebra.FormallySmooth B L_Q :=
    Algebra.FormallySmooth.comp B (R ⧸ Q_B) L_Q
  let baseToLQ : S_B →ₐ[B] L_Q :=
    IsLocalization.liftAlgHom (S := S_B) (M := m0_B.primeCompl)
      (f := (IsScalarTower.toAlgHom B (R ⧸ Q_B) L_Q).comp (Ideal.Quotient.mkₐ B Q_B))
      (fun y => by
        have hy : Ideal.Quotient.mk Q_B y.val ∈ pQ.primeCompl := fun hm => by
          obtain ⟨x, hx, hxy⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hm
          have hdiff : y.val - x ∈ Q_B := Ideal.Quotient.eq.mp hxy.symm
          exact y.property (by simpa [sub_add_cancel] using m0_B.add_mem (hQ_le_m0 hdiff) hx)
        exact IsLocalization.map_units L_Q ⟨Ideal.Quotient.mk Q_B y.val, hy⟩)
  have hbase_eq : ∀ r : R,
      baseToLQ (algebraMap R S_B r) = algebraMap (R ⧸ Q_B) L_Q (Ideal.Quotient.mk Q_B r) :=
    fun r => IsLocalization.lift_eq _ r
  have hIS_ker : ∀ x ∈ I_S, baseToLQ x = 0 := by
    have hsub : I_S ≤ RingHom.ker baseToLQ.toRingHom :=
      Ideal.map_le_iff_le_comap.mpr fun r hr => by
        change baseToLQ (algebraMap R S_B r) = 0
        rw [hbase_eq r, Ideal.Quotient.eq_zero_iff_mem.mpr (hIB_le hr), map_zero]
    exact fun x hx => hsub hx
  have hQS_ker : ∀ x ∈ Q_S, baseToLQ x = 0 := by
    have hsub : Q_S ≤ RingHom.ker baseToLQ.toRingHom :=
      Ideal.map_le_iff_le_comap.mpr fun r hr => by
        change baseToLQ (algebraMap R S_B r) = 0
        rw [hbase_eq r, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
    exact fun x hx => hsub hx
  let toQ : S' ⧸ I' →ₐ[B] L_Q :=
    Ideal.Quotient.liftₐ I' (Ideal.Quotient.liftₐ I_S baseToLQ hIS_ker)
      (fun y hy => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hx : x ∈ Q_S := by
          obtain ⟨z, hz, hzx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hy
          have hd : x - z ∈ I_S := Ideal.Quotient.eq.mp hzx.symm
          simpa [sub_add_cancel] using Q_S.add_mem (Ideal.map_mono hIB_le hd) hz
        exact hQS_ker x hx)
  let fromQ : L_Q →ₐ[B] S' ⧸ I' :=
    IsLocalization.liftAlgHom (S := L_Q) (M := pQ.primeCompl)
      (f := Ideal.Quotient.liftₐ Q_B
        (((Ideal.Quotient.mkₐ B I').comp (Ideal.Quotient.mkₐ B I_S)).comp
          (IsScalarTower.toAlgHom B R S_B))
        (fun r hr => by
          change Ideal.Quotient.mk I' (Ideal.Quotient.mk I_S (algebraMap R S_B r)) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hr))))
      (fun y => by
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective y.val
        have hr_not : r ∈ m0_B.primeCompl := fun hm => y.property (hr ▸ Ideal.mem_map_of_mem _ hm)
        rw [← hr]
        exact (IsLocalization.map_units S_B ⟨r, hr_not⟩).map ((Ideal.Quotient.mk I').comp (Ideal.Quotient.mk I_S)))
  have hfrom_eq : ∀ r : R,
      fromQ (algebraMap (R ⧸ Q_B) L_Q (Ideal.Quotient.mk Q_B r)) =
      Ideal.Quotient.mk I' (Ideal.Quotient.mk I_S (algebraMap R S_B r)) :=
    fun r => IsLocalization.lift_eq _ _
  have hrl := loc_quot_right_inv m0_B Q_B S_B I_S I' pQ L_Q baseToLQ hbase_eq toQ (fun _ => rfl) fromQ hfrom_eq
  have hlr := loc_quot_left_inv Q_B S_B I_S I' pQ L_Q baseToLQ hbase_eq toQ (fun _ => rfl) fromQ hfrom_eq
  exact formallySmooth_of_bij inferInstance fromQ toQ hlr hrl
    (fun x y => map_mul fromQ x y) (fun x y => map_add fromQ x y)
    (fun r => fromQ.commutes r)

private lemma jacobian_clear_denominators {p n m : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [CharP (AlgebraicClosure F) p]
    {B : Type} [Field B] [Algebra F B] [IsAlgClosed B]
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hvn_prime : ∀ f h : MvPolynomial (Bool × Fin n × Fin n) B,
      (∀ g ∈ G, eval (cdMat g.val g.inv) (f * h) = 0) →
      (∀ g ∈ G, eval (cdMat g.val g.inv) f = 0) ∨ (∀ g ∈ G, eval (cdMat g.val g.inv) h = 0))
    (hvn_closed : ∀ g : (Matrix (Fin n) (Fin n) B)ˣ,
      (∀ f : MvPolynomial (Bool × Fin n × Fin n) B,
        (∀ x ∈ G, eval (cdMat x.val x.inv) f = 0) → eval (cdMat g.val g.inv) f = 0) → g ∈ G)
    (J_G : Ideal (MvPolynomial (Bool × Fin n × Fin n) B))
    (hJ_eq_vn : ∀ q : MvPolynomial (Bool × Fin n × Fin n) B, q ∈ J_G ↔ ∀ g ∈ G, eval (cdMat g.val g.inv) q = 0)
    (ΦB : MvPolynomial (Bool × Fin n × Fin n) B →+* MvPolynomial (Fin m ⊕ Fin m) B)
    (hΦB_C : ∀ b : B, ΦB (C b) = C b)
    (Ψhom : MvPolynomial (Fin m ⊕ Fin m) B →+* MvPolynomial (Bool × Fin n × Fin n) B)
    (hΨhom_C : ∀ b : B, Ψhom (C b) = C b)
    (hcomp_id : ΦB.comp Ψhom = RingHom.id _)
    (hΨΦ_mem : ∀ q : MvPolynomial (Bool × Fin n × Fin n) B, Ψhom (ΦB q) - q ∈ J_G)
    (Q_B : Ideal (MvPolynomial (Fin m ⊕ Fin m) B))
    (hQ_B_def : Q_B = J_G.map ΦB)
    (hQ_B_iff : ∀ h : MvPolynomial (Fin m ⊕ Fin m) B, h ∈ Q_B ↔ Ψhom h ∈ J_G)
    (Q_F : Ideal (MvPolynomial (Fin m ⊕ Fin m) F))
    (hQF_B : Q_F.map (MvPolynomial.map (algebraMap F B)) = Q_B)
    (hQF_ev0 : ∀ q ∈ Q_F, eval 0 q = 0)
    (Ggen : Finset (MvPolynomial (Fin m ⊕ Fin m) F))
    (hGgen : Ideal.span (Ggen : Set (MvPolynomial (Fin m ⊕ Fin m) F)) = Q_F)
    (s : ℕ) (f : Fin s → MvPolynomial (Fin m ⊕ Fin m) F)
    (hf_mem : ∀ k, f k ∈ Q_F)
    (W : Submodule F (Fin m ⊕ Fin m → F))
    (d0 : MvPolynomial (Fin m ⊕ Fin m) F →ₗ[F] (Fin m ⊕ Fin m → F))
    (hd0_eq : ∀ q j, d0 q j = eval 0 (pderiv j q))
    (hW_eq : W = Submodule.map d0 (Q_F.restrictScalars F))
    (bW : Module.Basis (Fin s) F W)
    (hf_d0 : ∀ k, d0 (f k) = (bW k).val) :
    ∀ h ∈ Ggen, ∃ δ : MvPolynomial (Fin m ⊕ Fin m) B, eval 0 δ ≠ 0 ∧
      δ * MvPolynomial.map (algebraMap F B) h ∈
        Ideal.span (Set.range fun k => MvPolynomial.map (algebraMap F B) (f k)) := by
  let Z := Bool × Fin n × Fin n
  let m0_B : Ideal (MvPolynomial (Fin m ⊕ Fin m) B) := Ideal.span (Set.range X)
  have hm0_prime : m0_B.IsPrime := by
    have hker : m0_B = RingHom.ker (eval (0 : Fin m ⊕ Fin m → B)) := by
      apply le_antisymm
      · refine Ideal.span_le.mpr ?_; rintro _ ⟨j, rfl⟩; simp
      · intro q hq
        rw [show q = C (eval 0 q) + (q - C (eval 0 q)) by ring, hq, map_zero, zero_add]
        have hev0 : ∀ r : MvPolynomial (Fin m ⊕ Fin m) B, r - C (eval 0 r) ∈ m0_B := fun r => by
          induction r using MvPolynomial.induction_on with
          | C c => simp
          | add a b ha hb =>
            have : (a + b) - C (eval 0 (a + b)) = (a - C (eval 0 a)) + (b - C (eval 0 b)) := by
              simp [map_add]; ring
            rw [this]; exact m0_B.add_mem ha hb
          | mul_X a j _ =>
            have : a * X j - C (eval 0 (a * X j)) = a * X j := by simp
            rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
        have := hev0 q
        rw [show eval 0 q = 0 from hq, map_zero, sub_zero] at this
        rw [sub_zero]; exact this
    rw [hker]; exact RingHom.ker_isPrime _
  have hQ_le_m0 : Q_B ≤ m0_B := by
    rw [← hQF_B]
    refine Ideal.map_le_iff_le_comap.mpr fun q hq => ?_
    change MvPolynomial.map (algebraMap F B) q ∈ m0_B
    have h0 : eval 0 (MvPolynomial.map (algebraMap F B) q) = 0 := by
      rw [eval_map]
      simpa [hom_eval₂, show (algebraMap F B).comp (RingHom.id F) = algebraMap F B from rfl] using
        congrArg (algebraMap F B) (hQF_ev0 q hq)
    have hr' : MvPolynomial.map (algebraMap F B) q - C (eval 0 (MvPolynomial.map (algebraMap F B) q)) ∈ m0_B := by
      induction (MvPolynomial.map (algebraMap F B) q) using MvPolynomial.induction_on with
      | C c => simp
      | add u v hu hv =>
        rw [show (u + v) - C (eval 0 (u + v)) = (u - C (eval 0 u)) + (v - C (eval 0 v)) by
          simp [map_add]; ring]; exact m0_B.add_mem hu hv
      | mul_X u j _ =>
        rw [map_mul, eval_X, Pi.zero_apply, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))
    rw [h0, map_zero, sub_zero] at hr'
    exact hr'
  letI : Algebra.FormallySmooth B (MvPolynomial Z B ⧸ J_G) := by
    have hJ_van : J_G = MvPolynomial.vanishingIdeal B (Set.range fun g : G => cdMat g.val.val g.val.inv) := by
      ext q; rw [hJ_eq_vn, MvPolynomial.mem_vanishingIdeal_iff]
      constructor
      · rintro h _ ⟨⟨g, hg⟩, rfl⟩; simpa [aeval_eq_eval] using h g hg
      · intro h g hg; simpa [aeval_eq_eval] using h _ ⟨⟨g, hg⟩, rfl⟩
    rw [hJ_van]
    exact group_formallySmooth_closed G hvn_closed hvn_prime
  let eQ : (MvPolynomial (Fin m ⊕ Fin m) B ⧸ Q_B) ≃ₐ[B] (MvPolynomial Z B ⧸ J_G) :=
    AlgEquiv.ofAlgHom
      (Ideal.Quotient.liftₐ Q_B ((Ideal.Quotient.mkₐ B J_G).comp
        ⟨Ψhom, hΨhom_C⟩) fun h hh => by
        change Ideal.Quotient.mk J_G (Ψhom h) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hQ_B_iff h).mp hh))
      (Ideal.Quotient.liftₐ J_G ((Ideal.Quotient.mkₐ B Q_B).comp
        ⟨ΦB, hΦB_C⟩) fun q hq => by
        change Ideal.Quotient.mk Q_B (ΦB q) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hQ_B_def ▸ Ideal.mem_map_of_mem ΦB hq))
      (AlgHom.ext fun x => by
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk J_G (Ψhom (ΦB q)) = Ideal.Quotient.mk J_G q
        exact Ideal.Quotient.eq.mpr (hΨΦ_mem q))
      (AlgHom.ext fun x => by
        obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk Q_B (ΦB (Ψhom h)) = Ideal.Quotient.mk Q_B h
        rw [show ΦB (Ψhom h) = h from RingHom.congr_fun hcomp_id h])
  haveI : Algebra.FormallySmooth B (MvPolynomial (Fin m ⊕ Fin m) B ⧸ Q_B) :=
    Algebra.FormallySmooth.of_equiv eQ.symm
  letI : m0_B.IsPrime := hm0_prime
  let S_B := Localization.AtPrime m0_B
  let I_B : Ideal (MvPolynomial (Fin m ⊕ Fin m) B) :=
    Ideal.span (Set.range fun k => MvPolynomial.map (algebraMap F B) (f k))
  have hIB_le : I_B ≤ Q_B := by
    rw [← hQF_B]; refine Ideal.span_le.mpr ?_; rintro _ ⟨k, rfl⟩
    exact Ideal.mem_map_of_mem _ (hf_mem k)
  let I_S : Ideal S_B := I_B.map (algebraMap _ S_B)
  let Q_S : Ideal S_B := Q_B.map (algebraMap _ S_B)
  let S' := S_B ⧸ I_S
  letI : CommRing S' := Ideal.Quotient.commRing I_S
  have hIS_lt : I_S ≠ ⊤ := fun htop => by
    have hle : I_S ≤ IsLocalRing.maximalIdeal S_B := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m0_B S_B]
      exact Ideal.map_mono (hIB_le.trans hQ_le_m0)
    exact (IsLocalRing.maximalIdeal.isMaximal S_B).ne_top (eq_top_iff.mpr (htop ▸ hle))
  haveI : Nontrivial S' := Ideal.Quotient.nontrivial_iff.mpr hIS_lt
  haveI : IsLocalRing S' := IsLocalRing.of_surjective' (Ideal.Quotient.mk I_S) Ideal.Quotient.mk_surjective
  haveI : IsNoetherianRing S' := isNoetherianRing_of_surjective _ _ (Ideal.Quotient.mk I_S) Ideal.Quotient.mk_surjective
  let I' : Ideal S' := Q_S.map (Ideal.Quotient.mk I_S)
  have hI'_le : I' ≤ IsLocalRing.maximalIdeal S' ^ 2 := by
    have hmap_max : (IsLocalRing.maximalIdeal S_B).map (Ideal.Quotient.mk I_S) =
        IsLocalRing.maximalIdeal S' := by
      have hmS : IsLocalRing.maximalIdeal S_B = m0_B.map (algebraMap _ S_B) :=
        (IsLocalization.AtPrime.map_eq_maximalIdeal m0_B S_B).symm
      apply le_antisymm
      · refine IsLocalRing.le_maximalIdeal (fun htop => ?_)
        have hmem1 : (1 : S') ∈ (IsLocalRing.maximalIdeal S_B).map (Ideal.Quotient.mk I_S) :=
          htop.symm ▸ Submodule.mem_top
        obtain ⟨x, hx, hx1⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmem1
        have h1 : 1 - x ∈ I_S := Ideal.Quotient.eq.mp hx1.symm
        have : (1 : S_B) ∈ IsLocalRing.maximalIdeal S_B := by
          have hIS_le : I_S ≤ IsLocalRing.maximalIdeal S_B := by
            rw [hmS]; exact Ideal.map_mono (hIB_le.trans hQ_le_m0)
          simpa [sub_add_cancel] using (IsLocalRing.maximalIdeal S_B).add_mem (hIS_le h1) hx
        exact (IsLocalRing.maximalIdeal.isMaximal S_B).ne_top (Ideal.eq_top_of_isUnit_mem _ this isUnit_one)
      · intro y hy
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hx : x ∈ IsLocalRing.maximalIdeal S_B := by
          by_contra hn
          exact (IsLocalRing.maximalIdeal.isMaximal S').ne_top
            (Ideal.eq_top_of_isUnit_mem _ hy ((IsLocalRing.notMem_maximalIdeal.mp hn).map _))
        exact Ideal.mem_map_of_mem _ hx
    have hpow : (Ideal.map (Ideal.Quotient.mk I_S) (IsLocalRing.maximalIdeal S_B)) ^ 2 =
        Ideal.map (Ideal.Quotient.mk I_S) (IsLocalRing.maximalIdeal S_B ^ 2) :=
      (Ideal.map_pow (Ideal.Quotient.mk I_S) (IsLocalRing.maximalIdeal S_B) 2).symm
    rw [← hmap_max, hpow]
    change (Q_B.map (algebraMap _ S_B)).map (Ideal.Quotient.mk I_S) ≤ _
    rw [Ideal.map_map]
    refine Ideal.map_le_iff_le_comap.mpr ?_
    rw [← hQF_B]
    refine Ideal.map_le_iff_le_comap.mpr fun q hq => ?_
    change Ideal.Quotient.mk I_S (algebraMap _ S_B (MvPolynomial.map (algebraMap F B) q)) ∈
      (IsLocalRing.maximalIdeal S_B ^ 2).map (Ideal.Quotient.mk I_S)
    have hqW : d0 q ∈ W := by rw [hW_eq]; exact ⟨q, hq, rfl⟩
    let c : Fin s → F := bW.repr ⟨d0 q, hqW⟩
    have hc_eq : d0 (q - ∑ k : Fin s, c k • f k) = 0 := by
      rw [map_sub, map_sum]; simp_rw [map_smul]
      have h1 : ∑ k : Fin s, c k • d0 (f k) = d0 q := by
        simp_rw [hf_d0]
        calc ∑ k : Fin s, c k • (bW k).val = (∑ k : Fin s, c k • bW k).val :=
              (Submodule.coe_sum W (fun k => c k • bW k) Finset.univ).symm
          _ = d0 q := congrArg Subtype.val (bW.sum_repr ⟨d0 q, hqW⟩)
      rw [h1, sub_self]
    have hmem2 : q - ∑ k : Fin s, c k • f k ∈ (Ideal.span (Set.range (X : Fin m ⊕ Fin m → MvPolynomial (Fin m ⊕ Fin m) F))) ^ 2 :=
      mem_span_X_sq_of_eval_pderiv_zero _ (by
        rw [map_sub, map_sum, hQF_ev0 q hq, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun k _ => by
          rw [Algebra.smul_def, map_mul, hQF_ev0 (f k) (hf_mem k), mul_zero])
        (fun j => by rw [← hd0_eq]; exact congrFun hc_eq j)
    have hmem2B : MvPolynomial.map (algebraMap F B) (q - ∑ k : Fin s, c k • f k) ∈ m0_B ^ 2 := by
      have h1 := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap F B)) hmem2
      rw [Ideal.map_pow] at h1
      have hle : Ideal.map (MvPolynomial.map (algebraMap F B))
          (Ideal.span (Set.range (X : Fin m ⊕ Fin m → MvPolynomial (Fin m ⊕ Fin m) F))) ≤ m0_B := by
        rw [Ideal.map_span]; refine Ideal.span_le.mpr ?_; rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        exact Ideal.subset_span ⟨j, by simp⟩
      exact Ideal.pow_right_mono hle 2 h1
    have hsum_in : MvPolynomial.map (algebraMap F B) (∑ k : Fin s, c k • f k) ∈ I_B := by
      rw [map_sum]; refine I_B.sum_mem fun k _ => ?_
      rw [Algebra.smul_def, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
    have hq_split : MvPolynomial.map (algebraMap F B) q =
        MvPolynomial.map (algebraMap F B) (q - ∑ k : Fin s, c k • f k) +
        MvPolynomial.map (algebraMap F B) (∑ k : Fin s, c k • f k) := by
      rw [← map_add, sub_add_cancel]
    rw [hq_split, map_add, map_add,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hsum_in), add_zero]
    refine Ideal.mem_map_of_mem _ ?_
    have hmS : m0_B.map (algebraMap _ S_B) = IsLocalRing.maximalIdeal S_B :=
      IsLocalization.AtPrime.map_eq_maximalIdeal m0_B S_B
    rw [← hmS, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hmem2B
  have hsm_I' : Algebra.FormallySmooth B (S' ⧸ I') :=
    formallySmooth_quot_of_iso m0_B Q_B I_B hQ_le_m0 hIB_le inferInstance
      S_B I_S Q_S rfl rfl I' rfl
  have hI'_bot : I' = ⊥ := smooth_eq_of_cotangent I' hI'_le hsm_I'
  have hQS_le_IS : Q_S ≤ I_S := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp (hI'_bot ▸ Ideal.mem_map_of_mem _ hx))
  intro h hh
  have hhQ : MvPolynomial.map (algebraMap F B) h ∈ Q_B := by
    rw [← hQF_B]; exact Ideal.mem_map_of_mem _ (hGgen ▸ Ideal.subset_span hh)
  have hhIS : algebraMap (MvPolynomial (Fin m ⊕ Fin m) B) S_B (MvPolynomial.map (algebraMap F B) h) ∈ I_S :=
    hQS_le_IS (Ideal.mem_map_of_mem _ hhQ)
  rw [IsLocalization.mem_map_algebraMap_iff m0_B.primeCompl S_B] at hhIS
  obtain ⟨⟨⟨gI, hgI⟩, δ⟩, heq⟩ := hhIS
  simp only [map_mul] at heq
  have heq' : algebraMap _ S_B (δ.val * MvPolynomial.map (algebraMap F B) h) = algebraMap _ S_B gI := by
    rw [mul_comm, map_mul]; exact heq
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists m0_B.primeCompl S_B).mp heq'
  refine ⟨t.val * δ.val, fun h0 => ?_, by
    rw [mul_assoc, ht]; exact Ideal.mul_mem_left _ _ hgI⟩
  have hm : t.val * δ.val ∈ m0_B := by
    have hker : m0_B = RingHom.ker (eval (0 : Fin m ⊕ Fin m → B)) := by
      apply le_antisymm
      · refine Ideal.span_le.mpr ?_; rintro _ ⟨j, rfl⟩; simp
      · intro q hq
        have hr' : ∀ r : MvPolynomial (Fin m ⊕ Fin m) B, r - C (eval 0 r) ∈ m0_B := fun r => by
          induction r using MvPolynomial.induction_on with
          | C c => simp
          | add u v hu hv =>
            rw [show (u + v) - C (eval 0 (u + v)) = (u - C (eval 0 u)) + (v - C (eval 0 v)) by
              simp [map_add]; ring]; exact m0_B.add_mem hu hv
          | mul_X u j _ =>
            simp only [map_mul, eval_X, Pi.zero_apply, mul_zero, map_zero, sub_zero]
            exact Ideal.mul_mem_left m0_B u (Ideal.subset_span (Set.mem_range_self j))
        have hq0 : eval 0 q = 0 := hq
        have h := hr' q
        rwa [hq0, map_zero, sub_zero] at h
    exact (SetLike.ext_iff.mp hker _).mpr h0
  exact (m0_B.primeCompl.mul_mem t.property δ.property) hm

private lemma radical_ideal_eq_vn (p n : ℕ) [Fact p.Prime]
    {B : Type} [Field B] [CharP B p] [IsAlgClosed B]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (cdMat g.val g.inv) q = 0)
    (hvn_prime : ∀ f h : MvPolynomial (Bool × Fin n × Fin n) B,
      (∀ g ∈ G, eval (cdMat g.val g.inv) (f * h) = 0) →
      (∀ g ∈ G, eval (cdMat g.val g.inv) f = 0) ∨ (∀ g ∈ G, eval (cdMat g.val g.inv) h = 0)) :
    let Z := Bool × Fin n × Fin n
    let I0 : Ideal (MvPolynomial Z (ZMod p)) :=
      Ideal.span (MvPolynomial.map (Int.castRingHom (ZMod p)) '' S ∪ matrixUnitEqs (ZMod p) n)
    let J_G : Ideal (MvPolynomial Z B) :=
      (I0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B))).radical
    letI : Algebra (ZMod p) B := ZMod.algebra B p
    let J0 : Ideal (MvPolynomial Z (ZMod p)) :=
      J_G.comap (MvPolynomial.map (algebraMap (ZMod p) B))
    (∀ q : MvPolynomial Z B, q ∈ J_G ↔ ∀ g ∈ G, eval (cdMat g.val g.inv) q = 0) ∧
    J_G.IsPrime ∧
    J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)) = J_G ∧
    (∀ q ∈ J0, ∀ g ∈ G, eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat g.val g.inv) q = 0) := by
  intro Z I0 J_G J0
  have hJ_eq_vn : ∀ q : MvPolynomial Z B, q ∈ J_G ↔ ∀ g ∈ G, eval (cdMat g.val g.inv) q = 0 := by
    intro q; constructor
    · rintro ⟨k, hk⟩ g hg
      have hvan_I0 : ∀ r ∈ I0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)),
          eval (cdMat g.val g.inv) r = 0 := fun r hr => by
        rw [Ideal.map_span] at hr
        refine Submodule.span_induction ?_ (map_zero _)
          (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
          (fun c x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hr
        rintro _ ⟨_, hgen, rfl⟩
        rcases hgen with ⟨s0, hs0, rfl⟩ | hmat
        · rw [eval_map, eval₂_map,
            show (ZMod.castHom (dvd_refl p) B).comp (Int.castRingHom (ZMod p)) =
              Int.castRingHom B from RingHom.ext_int _ _]
          exact (hS g).mp hg s0 hs0
        · rcases hmat with ⟨i, j, rfl | rfl⟩
          · exact eval_matrixUnitEqs g ⟨i, j, Or.inl (by by_cases hij : i = j <;> simp [map_sub, map_sum, map_mul, hij])⟩
          · exact eval_matrixUnitEqs g ⟨i, j, Or.inr (by by_cases hij : i = j <;> simp [map_sub, map_sum, map_mul, hij])⟩
      have hpow0 : (eval (cdMat g.val g.inv) q) ^ k = 0 := by rw [← map_pow]; exact hvan_I0 _ hk
      have hk_ne : k ≠ 0 := by
        intro h0; rw [h0, pow_zero] at hk
        have h1 : eval (cdMat g.val g.inv) 1 = 0 := hvan_I0 1 hk
        rw [map_one] at h1; exact one_ne_zero h1
      exact (pow_eq_zero_iff hk_ne).mp hpow0
    · intro hvan
      have hmem_v : q ∈ MvPolynomial.vanishingIdeal B
          (MvPolynomial.zeroLocus B (I0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)))) := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro a ha
        have hmat : ∀ r ∈ matrixUnitEqs B n, eval a r = 0 := fun r hr => by
          rcases hr with ⟨i, j, rfl | rfl⟩
          · have hm0 : ((∑ k : Fin n, X (true, i, k) * X (false, k, j)) - (if i = j then 1 else 0) :
                MvPolynomial Z (ZMod p)) ∈ I0 :=
              Ideal.subset_span (Set.mem_union_right _ ⟨i, j, Or.inl rfl⟩)
            have hm : ((∑ k : Fin n, X (true, i, k) * X (false, k, j)) - (if i = j then 1 else 0) :
                MvPolynomial Z B) ∈ I0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)) := by
              have h0 := Ideal.mem_map_of_mem (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)) hm0
              by_cases hij : i = j <;> simpa [map_sub, map_sum, map_mul, hij] using h0
            simpa [aeval_eq_eval] using ha _ hm
          · have hm0 : ((∑ k : Fin n, X (false, i, k) * X (true, k, j)) - (if i = j then 1 else 0) :
                MvPolynomial Z (ZMod p)) ∈ I0 :=
              Ideal.subset_span (Set.mem_union_right _ ⟨i, j, Or.inr rfl⟩)
            have hm : ((∑ k : Fin n, X (false, i, k) * X (true, k, j)) - (if i = j then 1 else 0) :
                MvPolynomial Z B) ∈ I0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)) := by
              have h0 := Ideal.mem_map_of_mem (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)) hm0
              by_cases hij : i = j <;> simpa [map_sub, map_sum, map_mul, hij] using h0
            simpa [aeval_eq_eval] using ha _ hm
        obtain ⟨g, rfl⟩ := mem_zeroLocus_matrixUnitEqs hmat
        have hgG : g ∈ G := (hS g).mpr fun s0 hs0 => by
          have hm0 : MvPolynomial.map (Int.castRingHom (ZMod p)) s0 ∈ I0 :=
            Ideal.subset_span (Set.mem_union_left _ ⟨s0, hs0, rfl⟩)
          have hm : MvPolynomial.map (Int.castRingHom B) s0 ∈
              I0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)) := by
            have h0 := Ideal.mem_map_of_mem (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)) hm0
            rw [MvPolynomial.map_map] at h0
            rwa [show (ZMod.castHom (dvd_refl p) B).comp (Int.castRingHom (ZMod p)) =
              Int.castRingHom B from RingHom.ext_int _ _] at h0
          simpa [aeval_eq_eval, eval_map] using ha _ hm
        simpa [aeval_eq_eval] using hvan g hgG
      rwa [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmem_v
  have hJG_prime : J_G.IsPrime := by
    refine ⟨fun htop => ?_, fun {x y} hxy => ?_⟩
    · have h0 := (hJ_eq_vn 1).mp (htop ▸ Submodule.mem_top) 1 G.one_mem; simp at h0
    · exact (hvn_prime x y ((hJ_eq_vn (x * y)).mp hxy)).imp (hJ_eq_vn x).mpr (hJ_eq_vn y).mpr
  have hJ0_eq : J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)) = J_G :=
    radical_descent_zmod I0 J_G rfl
  have hJ0_van : ∀ q ∈ J0, ∀ g ∈ G, eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat g.val g.inv) q = 0 := by
    intro q hq g hg
    have hmem : MvPolynomial.map (ZMod.castHom (dvd_refl p) B) q ∈ J_G := by
      rw [← hJ0_eq]; exact Ideal.mem_map_of_mem _ hq
    simpa [eval_map] using (hJ_eq_vn _).mp hmem g hg
  exact ⟨hJ_eq_vn, hJG_prime, hJ0_eq, hJ0_van⟩

private lemma eval_cdMat_one_comp_psi (n m : ℕ) {B : Type*} [CommRing B]
    (coeffL : Fin m → Matrix (Fin n) (Fin n) B)
    (Ψhom : MvPolynomial (Fin m ⊕ Fin m) B →+* MvPolynomial (Bool × Fin n × Fin n) B)
    (hC : ∀ b : B, Ψhom (C b) = C b)
    (hX_inl : ∀ k : Fin m, Ψhom (X (Sum.inl k)) =
      ∑ i : Fin n, ∑ j : Fin n, C (coeffL k i j) *
        (X (true, i, j) - C ((1 : Matrix (Fin n) (Fin n) B) i j)))
    (hX_inr : ∀ k : Fin m, Ψhom (X (Sum.inr k)) =
      ∑ i : Fin n, ∑ j : Fin n, C (coeffL k i j) *
        (X (false, i, j) - C ((1 : Matrix (Fin n) (Fin n) B) i j))) :
    (eval (cdMat (1 : Matrix (Fin n) (Fin n) B) 1)).comp Ψhom = eval 0 := by
  have hsum_zero : ∀ (t : Bool) (k : Fin m),
      eval (cdMat (1 : Matrix (Fin n) (Fin n) B) 1)
        (∑ i : Fin n, ∑ j : Fin n, C (coeffL k i j) *
          (X (t, i, j) - C ((1 : Matrix (Fin n) (Fin n) B) i j))) = 0 := fun t k => by
    rw [map_sum]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]; refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_mul, map_sub, eval_X, eval_C]
    cases t <;> simp [cdMat]
  apply MvPolynomial.ringHom_ext
  · intro c; rw [RingHom.comp_apply, hC, eval_C, eval_C]
  · intro w
    rw [RingHom.comp_apply, eval_X, Pi.zero_apply]
    cases w with
    | inl k => rw [hX_inl k]; exact hsum_zero true k
    | inr k => rw [hX_inr k]; exact hsum_zero false k

private lemma eval_zero_of_mem_QF {n m : ℕ} {F B : Type*} [Field F] [Field B] [Algebra F B]
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (J_G : Ideal (MvPolynomial (Bool × Fin n × Fin n) B))
    (hJ_eq_vn : ∀ q, q ∈ J_G ↔ ∀ g ∈ G, eval (cdMat g.val g.inv) q = 0)
    (ΦB : MvPolynomial (Bool × Fin n × Fin n) B →+* MvPolynomial (Fin m ⊕ Fin m) B)
    (Ψhom : MvPolynomial (Fin m ⊕ Fin m) B →+* MvPolynomial (Bool × Fin n × Fin n) B)
    (Q_B : Ideal (MvPolynomial (Fin m ⊕ Fin m) B))
    (hQ_B_iff : ∀ h, h ∈ Q_B ↔ Ψhom h ∈ J_G)
    (Q_F : Ideal (MvPolynomial (Fin m ⊕ Fin m) F))
    (hQF_B : Q_F.map (MvPolynomial.map (algebraMap F B)) = Q_B)
    (hcomp : (eval (cdMat (1 : Matrix (Fin n) (Fin n) B) 1)).comp Ψhom = eval 0) :
    ∀ q ∈ Q_F, eval 0 q = 0 := fun q hq => by
  have hqB : MvPolynomial.map (algebraMap F B) q ∈ Q_B := by
    rw [← hQF_B]; exact Ideal.mem_map_of_mem _ hq
  have h0 := (hJ_eq_vn _).mp ((hQ_B_iff _).mp hqB) 1 G.one_mem
  have h1 : eval 0 (MvPolynomial.map (algebraMap F B) q) = 0 :=
    (congrFun (congrArg DFunLike.coe hcomp) _).symm.trans h0
  have hev_map : (eval (0 : Fin m ⊕ Fin m → B)).comp (MvPolynomial.map (algebraMap F B)) =
      (algebraMap F B).comp (eval (0 : Fin m ⊕ Fin m → F)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C, eval_C, eval_C]
    · intro w; rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X, eval_X, eval_X,
        Pi.zero_apply, Pi.zero_apply, map_zero]
  exact (map_eq_zero (algebraMap F B)).mp ((congrFun (congrArg DFunLike.coe hev_map) q).symm.trans h1)

private lemma select_jacobian_QF {p n m : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [CharP (AlgebraicClosure F) p]
    {B : Type} [Field B] [Algebra F B] [IsAlgClosed B]
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hvn_prime : ∀ f h : MvPolynomial (Bool × Fin n × Fin n) B,
      (∀ g ∈ G, eval (cdMat g.val g.inv) (f * h) = 0) →
      (∀ g ∈ G, eval (cdMat g.val g.inv) f = 0) ∨ (∀ g ∈ G, eval (cdMat g.val g.inv) h = 0))
    (hvn_closed : ∀ g : (Matrix (Fin n) (Fin n) B)ˣ,
      (∀ f : MvPolynomial (Bool × Fin n × Fin n) B,
        (∀ x ∈ G, eval (cdMat x.val x.inv) f = 0) → eval (cdMat g.val g.inv) f = 0) → g ∈ G)
    (J_G : Ideal (MvPolynomial (Bool × Fin n × Fin n) B))
    (hJ_eq_vn : ∀ q, q ∈ J_G ↔ ∀ g ∈ G, eval (cdMat g.val g.inv) q = 0)
    (ΦB : MvPolynomial (Bool × Fin n × Fin n) B →+* MvPolynomial (Fin m ⊕ Fin m) B)
    (hΦB_C : ∀ b : B, ΦB (C b) = C b)
    (Ψhom : MvPolynomial (Fin m ⊕ Fin m) B →+* MvPolynomial (Bool × Fin n × Fin n) B)
    (hΨhom_C : ∀ b : B, Ψhom (C b) = C b)
    (hcomp_id : ΦB.comp Ψhom = RingHom.id _)
    (hΨΦ_mem : ∀ q, Ψhom (ΦB q) - q ∈ J_G)
    (Q_B : Ideal (MvPolynomial (Fin m ⊕ Fin m) B))
    (hQ_B_def : Q_B = Ideal.map ΦB J_G)
    (hQ_B_iff : ∀ h, h ∈ Q_B ↔ Ψhom h ∈ J_G)
    (Q_F : Ideal (MvPolynomial (Fin m ⊕ Fin m) F))
    (hQF_B : Q_F.map (MvPolynomial.map (algebraMap F B)) = Q_B)
    (hQF_ev0 : ∀ q ∈ Q_F, eval 0 q = 0) :
    ∃ (s : ℕ) (f : Fin s → MvPolynomial (Fin m ⊕ Fin m) F)
      (Ggen : Finset (MvPolynomial (Fin m ⊕ Fin m) F)),
      (∀ k, f k ∈ Q_F) ∧
      LinearIndependent F (fun k : Fin s => fun j : Fin m ⊕ Fin m => eval 0 (pderiv j (f k))) ∧
      Q_F = Ideal.span (Ggen : Set (MvPolynomial (Fin m ⊕ Fin m) F)) ∧
      (∀ h ∈ Ggen, ∃ δ : MvPolynomial (Fin m ⊕ Fin m) B, eval 0 δ ≠ 0 ∧
        δ * MvPolynomial.map (algebraMap F B) h ∈
          Ideal.span (Set.range fun k => MvPolynomial.map (algebraMap F B) (f k))) := by
  obtain ⟨Ggen, hGgen⟩ := IsNoetherian.noetherian Q_F
  let d0 : MvPolynomial (Fin m ⊕ Fin m) F →ₗ[F] (Fin m ⊕ Fin m → F) :=
    { toFun := fun q j => eval 0 (pderiv j q)
      map_add' := fun x y => funext fun j => by simp [map_add]
      map_smul' := fun c x => funext fun j => by simp [Algebra.smul_def, map_mul] }
  let W : Submodule F (Fin m ⊕ Fin m → F) := Submodule.map d0 (Q_F.restrictScalars F)
  let s : ℕ := Module.finrank F W
  let bW : Module.Basis (Fin s) F W := Module.finBasis F W
  have hlift : ∀ k : Fin s, ∃ fk : MvPolynomial (Fin m ⊕ Fin m) F, fk ∈ Q_F ∧ d0 fk = (bW k).val :=
    fun k => (bW k).property
  choose f hf_mem hf_d0 using hlift
  have hf_li : LinearIndependent F (fun k : Fin s => fun j : Fin m ⊕ Fin m => eval 0 (pderiv j (f k))) := by
    have heq : (fun k : Fin s => fun j : Fin m ⊕ Fin m => eval 0 (pderiv j (f k))) =
        (fun k : Fin s => (bW k).val) := funext fun k => hf_d0 k
    rw [heq]; exact bW.linearIndependent.map' W.subtype W.ker_subtype
  exact ⟨s, f, Ggen, hf_mem, hf_li, hGgen.symm,
    jacobian_clear_denominators G hvn_prime hvn_closed J_G hJ_eq_vn ΦB hΦB_C Ψhom hΨhom_C
      hcomp_id hΨΦ_mem Q_B hQ_B_def hQ_B_iff Q_F hQF_B hQF_ev0 Ggen hGgen s f hf_mem W d0
      (fun _ _ => rfl) rfl bW hf_d0⟩

private lemma qL_gal_invariant {n m : ℕ} {F : Type} [Field F]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (hσ_G : ∀ g (x : (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ), x ∈ G →
      ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (tw : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →
      Matrix (Fin n) (Fin n) (AlgebraicClosure F) → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (htw_def : ∀ g M, tw g M = (d g).val.val * (Matrix.of fun i j => g (M (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv)
    (htw_sub : ∀ g M N, tw g (M - N) = tw g M - tw g N)
    (htw_one : ∀ g, tw g 1 = 1)
    (e : Fin m → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (hspan_eq : Submodule.span (AlgebraicClosure F) (Set.range e) =
      Submodule.span (AlgebraicClosure F) (Set.range fun _ : Unit => (0 : Matrix (Fin n) (Fin n) (AlgebraicClosure F))) ∨ True)
    (hG_mem_span : ∀ x ∈ G,
      x.val ∈ Submodule.span (AlgebraicClosure F) (Set.range e) ∧
      x.inv ∈ Submodule.span (AlgebraicClosure F) (Set.range e))
    (h1_mem : (1 : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) ∈ Submodule.span (AlgebraicClosure F) (Set.range e))
    (coordB : Fin m → Matrix (Fin n) (Fin n) (AlgebraicClosure F) → AlgebraicClosure F)
    (hcoord_tw : ∀ g M, M ∈ Submodule.span (AlgebraicClosure F) (Set.range e) →
      ∀ k : Fin m, coordB k (tw g M) = g (coordB k M))
    (J_G : Ideal (MvPolynomial (Bool × Fin n × Fin n) (AlgebraicClosure F)))
    (hJ_eq_vn : ∀ q, q ∈ J_G ↔ ∀ g ∈ G, eval (cdMat g.val g.inv) q = 0)
    (ΨB : Fin m ⊕ Fin m → MvPolynomial (Bool × Fin n × Fin n) (AlgebraicClosure F))
    (Ψhom : MvPolynomial (Fin m ⊕ Fin m) (AlgebraicClosure F) →+* MvPolynomial (Bool × Fin n × Fin n) (AlgebraicClosure F))
    (hΨ_eq : Ψhom = eval₂Hom C ΨB)
    (hΨ_eval : ∀ (g : (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ) (k : Fin m),
      eval (cdMat g.val g.inv) (ΨB (Sum.inl k)) = coordB k (g.val - 1) ∧
      eval (cdMat g.val g.inv) (ΨB (Sum.inr k)) = coordB k (g.inv - 1))
    (Q_B : Ideal (MvPolynomial (Fin m ⊕ Fin m) (AlgebraicClosure F)))
    (hQ_B_iff : ∀ h, h ∈ Q_B ↔ Ψhom h ∈ J_G)
    (Q_L : Ideal (MvPolynomial (Fin m ⊕ Fin m) L))
    (hQ_L_def : Q_L = Q_B.comap (MvPolynomial.map (algebraMap L (AlgebraicClosure F)))) :
    ∀ (gL : L ≃ₐ[F] L), ∀ h ∈ Q_L, MvPolynomial.map gL.toRingHom h ∈ Q_L := by
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  intro gL h hh
  let g : Γ := AlgEquiv.liftNormal gL B
  have hmap_eq : MvPolynomial.map (algebraMap L B) (MvPolynomial.map gL.toRingHom h) =
      MvPolynomial.map g.toRingHom (MvPolynomial.map (algebraMap L B) h) := by
    rw [MvPolynomial.map_map, MvPolynomial.map_map]
    exact congrArg (fun φ => MvPolynomial.map φ h) (RingHom.ext fun x => (AlgEquiv.liftNormal_commutes gL B x).symm)
  rw [hQ_L_def]
  change MvPolynomial.map (algebraMap L B) (MvPolynomial.map gL.toRingHom h) ∈ Q_B
  rw [hmap_eq, hQ_B_iff, hJ_eq_vn]
  intro x hx
  let x' : (Matrix (Fin n) (Fin n) B)ˣ :=
    ⟨x.val.map g⁻¹.toRingHom, x.inv.map g⁻¹.toRingHom,
      by ext i j; have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => g⁻¹ (M i j)) x.val_inv
         simp only [Matrix.mul_apply, map_sum, map_mul] at h1
         by_cases hij : i = j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using h1,
      by ext i j; have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => g⁻¹ (M i j)) x.inv_val
         simp only [Matrix.mul_apply, map_sum, map_mul] at h1
         by_cases hij : i = j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using h1⟩
  have hx'G : x' ∈ G := (hS x').mpr fun q hq => by
    have h0 : g⁻¹.toRingHom (eval₂ (Int.castRingHom B) (cdMat x.val x.inv) q) = 0 := by
      change g⁻¹ _ = 0; rw [(hS x).mp hx q hq, map_zero]
    rw [hom_eval₂] at h0
    have hc : g⁻¹.toRingHom.comp (Int.castRingHom B) = Int.castRingHom B := RingHom.ext_int _ _
    have hcd : (fun i => g⁻¹.toRingHom (cdMat x.val x.inv i)) = cdMat x'.val x'.inv :=
      funext fun ⟨bl, i, j⟩ => by cases bl <;> rfl
    rw [hc, hcd] at h0; exact h0
  obtain ⟨z, hzG, hz_eq⟩ := hσ_G g⁻¹ x' hx'G
  have hz_val : z.val = Matrix.of fun i j => g⁻¹ (x.val (σ g i) (σ g j)) := by
    ext i j; have := hz_eq (σ g i) (σ g j)
    simpa [x', show σ g⁻¹ (σ g i) = i by simp, show σ g⁻¹ (σ g j) = j by simp] using this
  have hz_inv : z.inv = Matrix.of fun i j => g⁻¹ (x.inv (σ g i) (σ g j)) := by
    have hmul : z.val * (Matrix.of fun i j => g⁻¹ (x.inv (σ g i) (σ g j))) = 1 := by
      ext i j; rw [hz_val, Matrix.mul_apply]
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => g⁻¹ (M (σ g i) (σ g j))) x.val_inv
      simp only [Matrix.mul_apply, map_sum, map_mul] at h1
      have hperm : ∑ k : Fin n, g⁻¹ (x.val (σ g i) (σ g k)) * g⁻¹ (x.inv (σ g k) (σ g j)) =
          ∑ k : Fin n, g⁻¹ (x.val (σ g i) k) * g⁻¹ (x.inv k (σ g j)) :=
        Equiv.sum_comp (σ g) (fun k => g⁻¹ (x.val (σ g i) k) * g⁻¹ (x.inv k (σ g j)))
      simp only [Matrix.of_apply]
      rw [hperm]
      have heq : σ g i = σ g j ↔ i = j := (σ g).injective.eq_iff
      by_cases hij : i = j <;> simpa [Matrix.one_apply, heq, hij] using h1
    calc z.inv = z.inv * (z.val * (Matrix.of fun i j => g⁻¹ (x.inv (σ g i) (σ g j)))) := by
            rw [hmul, Matrix.mul_one]
      _ = (z.inv * z.val) * (Matrix.of fun i j => g⁻¹ (x.inv (σ g i) (σ g j))) :=
            (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [z.inv_val, Matrix.one_mul]
  let y : (Matrix (Fin n) (Fin n) B)ˣ := (d g⁻¹).val * z * (d g⁻¹).val⁻¹
  have hyG : y ∈ G := G.mul_mem (G.mul_mem (d g⁻¹).property hzG) (G.inv_mem (d g⁻¹).property)
  have hy_val : y.val = tw g⁻¹ x.val := by
    rw [htw_def]; change (d g⁻¹).val.val * z.val * (d g⁻¹).val.inv = _
    rw [hz_val, inv_inv]
  have hy_inv : y.inv = tw g⁻¹ x.inv := by
    have h1 : y.inv = (d g⁻¹).val.val * z.inv * (d g⁻¹).val.inv := by
      change ((d g⁻¹).val * z * (d g⁻¹).val⁻¹).inv = _
      have : ((d g⁻¹).val * z * (d g⁻¹).val⁻¹)⁻¹ = (d g⁻¹).val * z⁻¹ * (d g⁻¹).val⁻¹ := by group
      exact congrArg Units.val this
    rw [h1, htw_def, hz_inv, inv_inv]
  have hcomp_ev : (eval (cdMat x.val x.inv)).comp (Ψhom.comp (MvPolynomial.map g.toRingHom)) =
      g.toRingHom.comp ((eval (cdMat y.val y.inv)).comp Ψhom) := by
    rw [hΨ_eq]
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro w
      rw [RingHom.comp_apply, RingHom.comp_apply, map_X, eval₂Hom_X',
        RingHom.comp_apply, RingHom.comp_apply, eval₂Hom_X']
      cases w with
      | inl k =>
        change eval (cdMat x.val x.inv) (ΨB (Sum.inl k)) = g (eval (cdMat y.val y.inv) (ΨB (Sum.inl k)))
        rw [(hΨ_eval x k).1, (hΨ_eval y k).1, hy_val]
        have hmem : x.val - 1 ∈ Submodule.span B (Set.range e) :=
          Submodule.sub_mem _ (hG_mem_span x hx).1 h1_mem
        have hsub_tw : tw g⁻¹ x.val - 1 = tw g⁻¹ (x.val - 1) := by rw [htw_sub g⁻¹, htw_one g⁻¹]
        rw [hsub_tw, hcoord_tw g⁻¹ (x.val - 1) hmem k]
        exact (g.apply_symm_apply _).symm
      | inr k =>
        change eval (cdMat x.val x.inv) (ΨB (Sum.inr k)) = g (eval (cdMat y.val y.inv) (ΨB (Sum.inr k)))
        rw [(hΨ_eval x k).2, (hΨ_eval y k).2, hy_inv]
        have hmem : x.inv - 1 ∈ Submodule.span B (Set.range e) :=
          Submodule.sub_mem _ (hG_mem_span x hx).2 h1_mem
        have hsub_tw : tw g⁻¹ x.inv - 1 = tw g⁻¹ (x.inv - 1) := by rw [htw_sub g⁻¹, htw_one g⁻¹]
        rw [hsub_tw, hcoord_tw g⁻¹ (x.inv - 1) hmem k]
        exact (g.apply_symm_apply _).symm
  have heq := congrFun (congrArg DFunLike.coe hcomp_ev) (MvPolynomial.map (algebraMap L B) h)
  have hy0 := (hJ_eq_vn _).mp ((hQ_B_iff _).mp (hQ_L_def ▸ hh)) y hyG
  change eval (cdMat x.val x.inv) (Ψhom (MvPolynomial.map g.toRingHom (MvPolynomial.map (algebraMap L B) h))) = 0
  refine heq.trans ?_
  change g (eval (cdMat y.val y.inv) (Ψhom (MvPolynomial.map (algebraMap L B) h))) = 0
  rw [hy0, map_zero]

/-- Given a finite Galois extension `L / F` inside `B = AlgebraicClosure F`, a `ZMod p`-basis `b`
of `span G`, and a `tw`-invariant `L`-basis `e` of `span_L b`, construct the affine coordinate
chart ideal `Q_F ⊆ F[Fin m ⊕ Fin m]` around `1 ∈ G` with formal smoothness and Jacobian selection. -/
lemma coord_chart_at_one (p n : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
    [CharP F p] [CharP (AlgebraicClosure F) p]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (hvn_prime : ∀ f h : MvPolynomial (Bool × Fin n × Fin n) (AlgebraicClosure F),
      (∀ g ∈ G, eval (cdMat g.val g.inv) (f * h) = 0) →
      (∀ g ∈ G, eval (cdMat g.val g.inv) f = 0) ∨
      (∀ g ∈ G, eval (cdMat g.val g.inv) h = 0))
    (hvn_closed : ∀ g : (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ,
      (∀ f : MvPolynomial (Bool × Fin n × Fin n) (AlgebraicClosure F),
        (∀ x ∈ G, eval (cdMat x.val x.inv) f = 0) → eval (cdMat g.val g.inv) f = 0) → g ∈ G)
    (hσ_G : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (m : ℕ) (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p))
    (hb_li : LinearIndependent (ZMod p) b)
    (hb_span_all : ∀ (E : Type) [Field E] [CharP E p] (g : (Matrix (Fin n) (Fin n) E)ˣ),
      (∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat g.val g.inv) q = 0) →
      g.val ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)) ∧
      g.inv ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)))
    (L : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F L] [IsGalois F L]
    (e : Fin m → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (he_L : ∀ k i j, e k i j ∈ L)
    (he_fix : ∀ (k : Fin m) (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
      (d g).val.val * (Matrix.of fun i j => g (e k (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv = e k)
    (Cmat : (Matrix (Fin m) (Fin m) L)ˣ)
    (he_eq : ∀ k, e k = ∑ l : Fin m, (Cmat.val k l).val • (b l).map (ZMod.castHom (dvd_refl p) (AlgebraicClosure F))) :
    let B := AlgebraicClosure F
    let Z := Bool × Fin n × Fin n
    let φB : Z → MvPolynomial (Fin m ⊕ Fin m) B := fun z =>
      if z.1 then C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
          ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inl k)
      else C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
          ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inr k)
    let ΦB : MvPolynomial Z B →+* MvPolynomial (Fin m ⊕ Fin m) B := eval₂Hom C φB
    ∃ (J0 : Ideal (MvPolynomial Z (ZMod p)))
      (aF : Fin m → F)
      (Q_F : Ideal (MvPolynomial (Fin m ⊕ Fin m) F))
      (s : ℕ) (f : Fin s → MvPolynomial (Fin m ⊕ Fin m) F)
      (Ggen : Finset (MvPolynomial (Fin m ⊕ Fin m) F))
      (ΨB : (Fin m ⊕ Fin m) → MvPolynomial Z B),
      letI : Algebra (ZMod p) B := ZMod.algebra B p
      (J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B))).IsPrime ∧
      (∀ q : MvPolynomial Z B,
        q ∈ J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)) ↔
        ∀ g ∈ G, eval (cdMat g.val g.inv) q = 0) ∧
      (∀ q ∈ J0, ∀ g ∈ G, eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat g.val g.inv) q = 0) ∧
      ((1 : Matrix (Fin n) (Fin n) B) = ∑ k : Fin m, algebraMap F B (aF k) • e k) ∧
      (∀ q ∈ S, ΦB (MvPolynomial.map (Int.castRingHom B) q) ∈
        Q_F.map (MvPolynomial.map (algebraMap F B))) ∧
      (∀ q ∈ matrixUnitEqs B n, ΦB q ∈ Q_F.map (MvPolynomial.map (algebraMap F B))) ∧
      (∀ q ∈ Q_F, eval 0 q = 0) ∧
      (∀ k, f k ∈ Q_F) ∧
      LinearIndependent F (fun k : Fin s => fun j : Fin m ⊕ Fin m => eval 0 (pderiv j (f k))) ∧
      (Q_F = Ideal.span (Ggen : Set (MvPolynomial (Fin m ⊕ Fin m) F))) ∧
      (∀ h ∈ Ggen, ∃ δ : MvPolynomial (Fin m ⊕ Fin m) B, eval 0 δ ≠ 0 ∧
        δ * MvPolynomial.map (algebraMap F B) h ∈
          Ideal.span (Set.range fun k => MvPolynomial.map (algebraMap F B) (f k))) ∧
      (∀ x : Fin m ⊕ Fin m, ΦB (ΨB x) = X x) ∧
      (∀ h ∈ Q_F.map (MvPolynomial.map (algebraMap F B)),
        eval₂ C ΨB h ∈ J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B))) ∧
      (∀ z : Z, eval₂ C ΨB (φB z) - X z ∈ J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B))) ∧
      (∀ z : Z, ∀ g ∈ G, eval (cdMat g.val g.inv) (eval₂ C ΨB (φB z) - X z) = 0) ∧
      (∀ x : Fin m ⊕ Fin m,
        eval (cdMat (1 : Matrix (Fin n) (Fin n) B) 1) (ΨB x) = 0) := by
  classical
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let Z := Bool × Fin n × Fin n
  letI : Algebra (ZMod p) F :=
    ((algebraMap (RatFunc (ZMod p)) F).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  let tw : Γ → Matrix (Fin n) (Fin n) B → Matrix (Fin n) (Fin n) B := fun g x =>
    (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
  let bB : Fin m → Matrix (Fin n) (Fin n) B := fun k => (b k).map (ZMod.castHom (dvd_refl p) B)
  let eL : Fin m → Matrix (Fin n) (Fin n) L := fun k i j => ⟨e k i j, he_L k i j⟩
  let φB : Z → MvPolynomial (Fin m ⊕ Fin m) B := fun z =>
    if z.1 then C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
        ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inl k)
    else C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
        ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inr k)
  let ΦB : MvPolynomial Z B →+* MvPolynomial (Fin m ⊕ Fin m) B := eval₂Hom C φB
  have htw_zero : ∀ g, tw g 0 = 0 := fun g => by
    change (d g).val.val * (Matrix.of fun _ _ => g 0) * (d g).val.inv = 0
    have h0 : (Matrix.of fun _ _ => g 0 : Matrix (Fin n) (Fin n) B) = 0 := by
      ext i j; exact map_zero g
    rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have htw_add : ∀ g x y, tw g (x + y) = tw g x + tw g y := fun g x y => by
    have hm : (Matrix.of fun i j => g ((x + y) (σ g⁻¹ i) (σ g⁻¹ j))) =
        (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) +
        (Matrix.of fun i j => g (y (σ g⁻¹ i) (σ g⁻¹ j))) := by
      ext i j; exact map_add g _ _
    simp only [tw, hm, Matrix.mul_add, Matrix.add_mul]
  have htw_sub : ∀ g x y, tw g (x - y) = tw g x - tw g y := fun g x y => by
    have hm : (Matrix.of fun i j => g ((x - y) (σ g⁻¹ i) (σ g⁻¹ j))) =
        (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) -
        (Matrix.of fun i j => g (y (σ g⁻¹ i) (σ g⁻¹ j))) := by
      ext i j; exact map_sub g _ _
    simp only [tw, hm, Matrix.mul_sub, Matrix.sub_mul]
  have htw_smul : ∀ g (c : B) M, tw g (c • M) = g c • tw g M := fun g c M => by
    have hm : (Matrix.of fun i j => g ((c • M) (σ g⁻¹ i) (σ g⁻¹ j))) =
        g c • (Matrix.of fun i j => g (M (σ g⁻¹ i) (σ g⁻¹ j))) := by
      ext i j; exact map_mul g c _
    change (d g).val.val * (Matrix.of fun i j => g ((c • M) (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv =
      g c • ((d g).val.val * (Matrix.of fun i j => g (M (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv)
    rw [hm, Matrix.mul_smul, Matrix.smul_mul]
  have htw_sum : ∀ g (t : Finset (Fin m)) (fn : Fin m → Matrix (Fin n) (Fin n) B),
      tw g (∑ l ∈ t, fn l) = ∑ l ∈ t, tw g (fn l) := fun g t fn => by
    induction t using Finset.induction_on with
    | empty => simpa using htw_zero g
    | @insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, htw_add, ih]
  have htw_one : ∀ g, tw g 1 = 1 := fun g => by
    have hM : (Matrix.of fun i j => g ((1 : Matrix (Fin n) (Fin n) B) (σ g⁻¹ i) (σ g⁻¹ j))) = 1 := by
      ext i j
      have heq : σ g⁻¹ i = σ g⁻¹ j ↔ i = j := (σ g⁻¹).injective.eq_iff
      by_cases hij : i = j <;> simp [Matrix.one_apply, heq, hij]
    change (d g).val.val * (Matrix.of fun i j => g ((1 : Matrix (Fin n) (Fin n) B) (σ g⁻¹ i) (σ g⁻¹ j))) *
      (d g).val.inv = 1
    rw [hM, Matrix.mul_one, (d g).val.val_inv]
  -- Step 1: dual functionals to b and e.
  have hproj_b : ∀ r : Fin m, ∃ ℓ : Matrix (Fin n) (Fin n) (ZMod p) →ₗ[ZMod p] ZMod p,
      ∀ l : Fin m, ℓ (b l) = if l = r then 1 else 0 := fun r => by
    obtain ⟨W1, hcompl⟩ := Submodule.exists_isCompl (Submodule.span (ZMod p) (Set.range b))
    let p0 := Submodule.linearProjOfIsCompl (Submodule.span (ZMod p) (Set.range b)) W1 hcompl
    let b0 := Module.Basis.span hb_li
    refine ⟨(b0.coord r).comp p0, fun l => ?_⟩
    have hmem : b l ∈ Submodule.span (ZMod p) (Set.range b) := Submodule.subset_span ⟨l, rfl⟩
    have hp0 : p0 (b l) = ⟨b l, hmem⟩ := Submodule.linearProjOfIsCompl_apply_left hcompl ⟨b l, hmem⟩
    change (b0.coord r) (p0 (b l)) = _
    rw [hp0, show (⟨b l, hmem⟩ : _) = b0 l from Subtype.ext (by
      change b l = (Module.Basis.span hb_li l).val; rw [Module.Basis.span_apply]),
      Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases hlr : l = r <;> simp [hlr]
  choose ℓb hℓb using hproj_b
  let coeffL : Fin m → Fin n → Fin n → L := fun k i j =>
    ∑ r : Fin m, Cmat.inv r k *
      algebraMap F L (ZMod.castHom (dvd_refl p) F (ℓb r (Matrix.single i j 1)))
  have hcast_eq : ∀ z : ZMod p,
      ZMod.castHom (dvd_refl p) B z = algebraMap F B (ZMod.castHom (dvd_refl p) F z) := fun z =>
    congrFun (congrArg DFunLike.coe (RingHom.ext_zmod
      (ZMod.castHom (dvd_refl p) B)
      ((algebraMap F B).comp (ZMod.castHom (dvd_refl p) F)))) z
  have hdual_b : ∀ (r l : Fin m),
      ∑ i : Fin n, ∑ j : Fin n,
        ZMod.castHom (dvd_refl p) B (ℓb r (Matrix.single i j 1)) * bB l i j =
        if l = r then 1 else 0 := fun r l => by
    have hbl : b l = ∑ i : Fin n, ∑ j : Fin n, (b l i j) • Matrix.single i j (1 : ZMod p) := by
      ext a c; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ c) h
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
      · intro h; exact absurd (Finset.mem_univ a) h
    have h1 := congrArg (ZMod.castHom (dvd_refl p) B) (hℓb r l)
    rw [hbl, map_sum] at h1
    simp only [map_sum, map_smul, smul_eq_mul, map_mul] at h1
    by_cases hlr : l = r <;> simpa [bB, hlr, mul_comm] using h1
  have hdual_e : ∀ (k l : Fin m),
      ∑ i : Fin n, ∑ j : Fin n, (coeffL k i j).val * e l i j = if l = k then 1 else 0 := fun k l => by
    have hcoeffL_val : ∀ i j, (coeffL k i j).val =
        ∑ r : Fin m, (Cmat.inv r k).val * ZMod.castHom (dvd_refl p) B (ℓb r (Matrix.single i j 1)) :=
      fun i j => by
        dsimp only [coeffL]
        change L.val (∑ r : Fin m, Cmat.inv r k * algebraMap F L (ZMod.castHom (dvd_refl p) F (ℓb r (Matrix.single i j 1)))) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_mul]
        congr 1
        exact (hcast_eq (ℓb r (Matrix.single i j 1))).symm
    simp_rw [hcoeffL_val]
    rw [he_eq l]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hswap : ∑ i : Fin n, ∑ j : Fin n,
        (∑ r : Fin m, (Cmat.inv r k).val * ZMod.castHom (dvd_refl p) B (ℓb r (Matrix.single i j 1))) *
        (∑ s : Fin m, (Cmat.val l s).val * bB s i j) =
        ∑ r : Fin m, ∑ s : Fin m, (Cmat.val l s).val * (Cmat.inv r k).val *
          (∑ i : Fin n, ∑ j : Fin n,
            ZMod.castHom (dvd_refl p) B (ℓb r (Matrix.single i j 1)) * bB s i j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin m, ∑ s : Fin m,
            (Cmat.inv r k).val * ZMod.castHom (dvd_refl p) B (ℓb r (Matrix.single i j 1)) *
              ((Cmat.val l s).val * bB s i j)
          = ∑ i : Fin n, ∑ r : Fin m, ∑ j : Fin n, ∑ s : Fin m,
            (Cmat.inv r k).val * ZMod.castHom (dvd_refl p) B (ℓb r (Matrix.single i j 1)) *
              ((Cmat.val l s).val * bB s i j) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin m,
            (Cmat.inv r k).val * ZMod.castHom (dvd_refl p) B (ℓb r (Matrix.single i j 1)) *
              ((Cmat.val l s).val * bB s i j) := Finset.sum_comm
        _ = ∑ r : Fin m, ∑ i : Fin n, ∑ s : Fin m, ∑ j : Fin n,
            (Cmat.inv r k).val * ZMod.castHom (dvd_refl p) B (ℓb r (Matrix.single i j 1)) *
              ((Cmat.val l s).val * bB s i j) := Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : Fin m, ∑ s : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            (Cmat.inv r k).val * ZMod.castHom (dvd_refl p) B (ℓb r (Matrix.single i j 1)) *
              ((Cmat.val l s).val * bB s i j) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hswap]
    have h1 : ∀ r : Fin m, ∑ s : Fin m, (Cmat.val l s).val * (Cmat.inv r k).val *
        (∑ i : Fin n, ∑ j : Fin n,
          ZMod.castHom (dvd_refl p) B (ℓb r (Matrix.single i j 1)) * bB s i j) =
        (Cmat.val l r).val * (Cmat.inv r k).val := fun r => by
      simp_rw [hdual_b r]; simp
    simp_rw [h1]
    have hmul : (L.val (∑ r : Fin m, Cmat.val l r * Cmat.inv r k)) = L.val ((1 : Matrix (Fin m) (Fin m) L) l k) := by
      have hm := congrArg (fun M : Matrix (Fin m) (Fin m) L => M l k) Cmat.val_inv
      exact congrArg L.val hm
    rw [map_sum] at hmul
    by_cases hlk : l = k <;> simpa [hlk, Matrix.one_apply, map_mul] using hmul
  have hb_eq_e : ∀ r : Fin m, bB r = ∑ k : Fin m, (Cmat.inv r k).val • e k := fun r => by
    simp_rw [he_eq, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have h1 : ∀ l : Fin m, (∑ k : Fin m, (Cmat.inv r k).val * (Cmat.val k l).val) =
        if r = l then 1 else 0 := fun l => by
      have hm : (L.val (∑ k : Fin m, Cmat.inv r k * Cmat.val k l)) = L.val ((1 : Matrix (Fin m) (Fin m) L) r l) :=
        congrArg (fun M : Matrix (Fin m) (Fin m) L => L.val (M r l)) Cmat.inv_val
      rw [map_sum] at hm
      by_cases hrl : r = l <;> simpa [hrl, Matrix.one_apply, map_mul] using hm
    conv_rhs =>
      arg 2; ext l
      rw [← Finset.sum_smul, h1 l]
    rw [Finset.sum_eq_single r (fun l _ hl => by simp [Ne.symm hl]) (by simp)]
    simp [bB]; rfl
  have hspan_eq : Submodule.span B (Set.range e) = Submodule.span B (Set.range bB) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_; rintro _ ⟨k, rfl⟩
      rw [he_eq k]; exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · refine Submodule.span_le.mpr ?_; rintro _ ⟨r, rfl⟩
      rw [hb_eq_e r]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let coordB : Fin m → Matrix (Fin n) (Fin n) B → B := fun k M =>
    ∑ i : Fin n, ∑ j : Fin n, (coeffL k i j).val * M i j
  have hcoord_sum : ∀ (k : Fin m) (c : Fin m → B),
      coordB k (∑ l : Fin m, c l • e l) = c k := fun k c => by
    dsimp [coordB]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin m, (coeffL k i j).val * (c l * e l i j)
        = ∑ i : Fin n, ∑ l : Fin m, ∑ j : Fin n, (coeffL k i j).val * (c l * e l i j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l : Fin m, ∑ i : Fin n, ∑ j : Fin n, (coeffL k i j).val * (c l * e l i j) :=
          Finset.sum_comm
      _ = ∑ l : Fin m, c l * (∑ i : Fin n, ∑ j : Fin n, (coeffL k i j).val * e l i j) :=
          Finset.sum_congr rfl fun _ _ => by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = c k := by simp_rw [hdual_e k]; simp
  have hreconstruct : ∀ M ∈ Submodule.span B (Set.range e),
      M = ∑ k : Fin m, coordB k M • e k := fun M hM => by
    have hex : ∃ c : Fin m → B, M = ∑ l : Fin m, c l • e l := by
      refine Submodule.span_induction ?_ ⟨0, by simp⟩
        (fun x y _ _ ⟨cx, hx⟩ ⟨cy, hy⟩ => ⟨cx + cy, by simp [hx, hy, add_smul, Finset.sum_add_distrib]⟩)
        (fun r x _ ⟨cx, hx⟩ => ⟨fun l => r * cx l, by simp [hx, Finset.smul_sum, smul_smul]⟩) hM
      rintro _ ⟨l, rfl⟩; exact ⟨Pi.single l 1, by simp [Pi.single_apply]⟩
    obtain ⟨c, rfl⟩ := hex
    exact Finset.sum_congr rfl fun k _ => by rw [hcoord_sum k c]
  have hcoord_tw : ∀ (g : Γ) (M : Matrix (Fin n) (Fin n) B),
      M ∈ Submodule.span B (Set.range e) →
      ∀ k : Fin m, coordB k (tw g M) = g (coordB k M) := fun g M hM k => by
    have hrec := hreconstruct M hM
    conv_lhs => rw [hrec, htw_sum]
    rw [show ∑ l : Fin m, tw g (coordB l M • e l) = ∑ l : Fin m, g (coordB l M) • e l from
      Finset.sum_congr rfl fun l _ => by
        rw [htw_smul]; exact congrArg (g (coordB l M) • ·) (he_fix l g)]
    exact hcoord_sum k (fun l => g (coordB l M))
  -- Step 2: 1 = ∑ k, algebraMap F B (aF k) • e k.
  have h1_mem : (1 : Matrix (Fin n) (Fin n) B) ∈ Submodule.span B (Set.range e) := by
    rw [hspan_eq]; exact (hb_span_all B 1 ((hS 1).mp G.one_mem)).1
  let aB : Fin m → B := fun k => coordB k 1
  have h1_eq : (1 : Matrix (Fin n) (Fin n) B) = ∑ k : Fin m, aB k • e k := hreconstruct 1 h1_mem
  have haB_L : ∀ k : Fin m, aB k ∈ L := fun k =>
    L.sum_mem fun i _ => L.sum_mem fun j _ =>
      L.mul_mem (coeffL k i j).property (by
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij, L.one_mem, L.zero_mem])
  have haB_F : ∀ k : Fin m, ∃ c : F, algebraMap F B c = aB k := fun k => by
    have hmem : (⟨aB k, haB_L k⟩ : L) ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[F] L)) := by
      intro ⟨gL, _⟩
      let g : Γ := AlgEquiv.liftNormal gL B
      have hgx : g (aB k) = aB k := by
        calc g (aB k) = coordB k (tw g 1) := (hcoord_tw g 1 h1_mem k).symm
          _ = coordB k 1 := by rw [htw_one g]
      exact Subtype.ext ((AlgEquiv.liftNormal_commutes gL B ⟨aB k, haB_L k⟩).symm.trans hgx)
    rw [IsGalois.fixedField_top] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, congrArg Subtype.val hc⟩
  choose aF haF using haB_F
  have h1_eqF : (1 : Matrix (Fin n) (Fin n) B) = ∑ k : Fin m, algebraMap F B (aF k) • e k := by
    convert h1_eq using 1; exact Finset.sum_congr rfl fun k _ => by rw [haF k]
  -- Step 3: J0 ⊆ (ZMod p)[Z] via radical_descent_zmod, and prime J_G = J0 · B[Z].
  let I0 : Ideal (MvPolynomial Z (ZMod p)) :=
    Ideal.span (MvPolynomial.map (Int.castRingHom (ZMod p)) '' S ∪ matrixUnitEqs (ZMod p) n)
  let J_G : Ideal (MvPolynomial Z B) :=
    (I0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B))).radical
  let J0 : Ideal (MvPolynomial Z (ZMod p)) :=
    J_G.comap (MvPolynomial.map (algebraMap (ZMod p) B))
  obtain ⟨hJ_eq_vn, hJG_prime, hJ0_eq, hJ0_van⟩ := radical_ideal_eq_vn p n S G hS hvn_prime
  have hJ0_prime : (J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B))).IsPrime :=
    hJ0_eq ▸ hJG_prime
  -- Step 4: Dual polynomial map ΨB and equivalence B[Fin m ⊕ Fin m]/Q_B ≃ B[Z]/J_G.
  let ΨB : (Fin m ⊕ Fin m) → MvPolynomial Z B := fun x =>
    match x with
    | Sum.inl k => ∑ i : Fin n, ∑ j : Fin n, C (coeffL k i j).val *
        (X (true, i, j) - C ((1 : Matrix (Fin n) (Fin n) B) i j))
    | Sum.inr k => ∑ i : Fin n, ∑ j : Fin n, C (coeffL k i j).val *
        (X (false, i, j) - C ((1 : Matrix (Fin n) (Fin n) B) i j))
  let Ψhom : MvPolynomial (Fin m ⊕ Fin m) B →+* MvPolynomial Z B := eval₂Hom C ΨB
  have hΨ_eval : ∀ (g : (Matrix (Fin n) (Fin n) B)ˣ) (k : Fin m),
      eval (cdMat g.val g.inv) (ΨB (Sum.inl k)) = coordB k (g.val - 1) ∧
      eval (cdMat g.val g.inv) (ΨB (Sum.inr k)) = coordB k (g.inv - 1) := fun g k =>
    ⟨by simp [ΨB, coordB, cdMat, Matrix.sub_apply], by simp [ΨB, coordB, cdMat, Matrix.sub_apply]⟩
  have hΦΨ : ∀ x : Fin m ⊕ Fin m, ΦB (ΨB x) = X x := fun x => by
    cases x with
    | inl k =>
      have hφ_t : ∀ i j : Fin n, φB (true, i, j) - C ((1 : Matrix (Fin n) (Fin n) B) i j) =
          ∑ l : Fin m, C (e l i j) * X (Sum.inl l) :=
        fun i j => by
          change (C ((1 : Matrix (Fin n) (Fin n) B) i j) + ∑ l : Fin m, C (e l i j) * X (Sum.inl l)) -
            C ((1 : Matrix (Fin n) (Fin n) B) i j) = _
          ring
      have hstep : ∀ i j : Fin n,
          C (coeffL k i j).val * (ΦB (X (true, i, j)) - C ((1 : Matrix (Fin n) (Fin n) B) i j)) =
          ∑ l : Fin m, C (coeffL k i j).val * (C (e l i j) * X (Sum.inl l)) := fun i j => by
        rw [show ΦB (X (true, i, j)) = φB (true, i, j) from eval₂Hom_X' _ _ _, hφ_t i j, Finset.mul_sum]
      calc ΦB (ΨB (Sum.inl k))
          = ∑ i : Fin n, ∑ j : Fin n,
              C (coeffL k i j).val * (ΦB (X (true, i, j)) - C ((1 : Matrix (Fin n) (Fin n) B) i j)) := by
            simp only [ΨB, map_sum, map_mul, map_sub, ΦB, eval₂Hom_C]
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin m, C (coeffL k i j).val * (C (e l i j) * X (Sum.inl l)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hstep i j
        _ = ∑ i : Fin n, ∑ l : Fin m, ∑ j : Fin n, C (coeffL k i j).val * (C (e l i j) * X (Sum.inl l)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ l : Fin m, ∑ i : Fin n, ∑ j : Fin n, C (coeffL k i j).val * (C (e l i j) * X (Sum.inl l)) :=
            Finset.sum_comm
        _ = ∑ l : Fin m, C (∑ i : Fin n, ∑ j : Fin n, (coeffL k i j).val * e l i j) * X (Sum.inl l) :=
            Finset.sum_congr rfl fun _ _ => by
              simp_rw [map_sum, map_mul, Finset.sum_mul, mul_assoc]
        _ = X (Sum.inl k) := by simp_rw [hdual_e k]; simp
    | inr k =>
      have hφ_f : ∀ i j : Fin n, φB (false, i, j) - C ((1 : Matrix (Fin n) (Fin n) B) i j) =
          ∑ l : Fin m, C (e l i j) * X (Sum.inr l) :=
        fun i j => by
          change (C ((1 : Matrix (Fin n) (Fin n) B) i j) + ∑ l : Fin m, C (e l i j) * X (Sum.inr l)) -
            C ((1 : Matrix (Fin n) (Fin n) B) i j) = _
          ring
      have hstep : ∀ i j : Fin n,
          C (coeffL k i j).val * (ΦB (X (false, i, j)) - C ((1 : Matrix (Fin n) (Fin n) B) i j)) =
          ∑ l : Fin m, C (coeffL k i j).val * (C (e l i j) * X (Sum.inr l)) := fun i j => by
        rw [show ΦB (X (false, i, j)) = φB (false, i, j) from eval₂Hom_X' _ _ _, hφ_f i j, Finset.mul_sum]
      calc ΦB (ΨB (Sum.inr k))
          = ∑ i : Fin n, ∑ j : Fin n,
              C (coeffL k i j).val * (ΦB (X (false, i, j)) - C ((1 : Matrix (Fin n) (Fin n) B) i j)) := by
            simp only [ΨB, map_sum, map_mul, map_sub, ΦB, eval₂Hom_C]
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin m, C (coeffL k i j).val * (C (e l i j) * X (Sum.inr l)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hstep i j
        _ = ∑ i : Fin n, ∑ l : Fin m, ∑ j : Fin n, C (coeffL k i j).val * (C (e l i j) * X (Sum.inr l)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ l : Fin m, ∑ i : Fin n, ∑ j : Fin n, C (coeffL k i j).val * (C (e l i j) * X (Sum.inr l)) :=
            Finset.sum_comm
        _ = ∑ l : Fin m, C (∑ i : Fin n, ∑ j : Fin n, (coeffL k i j).val * e l i j) * X (Sum.inr l) :=
            Finset.sum_congr rfl fun _ _ => by
              simp_rw [map_sum, map_mul, Finset.sum_mul, mul_assoc]
        _ = X (Sum.inr k) := by simp_rw [hdual_e k]; simp
  have hcomp_id : ΦB.comp Ψhom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun b => by simp [ΦB, Ψhom]) (fun x => by simpa [Ψhom] using hΦΨ x)
  have hΨΦ_van : ∀ z : Z, ∀ g ∈ G, eval (cdMat g.val g.inv) (Ψhom (φB z) - X z) = 0 := by
    rintro ⟨bl, i, j⟩ g hg
    cases bl
    · have hdiff : g.inv - 1 ∈ Submodule.span B (Set.range e) :=
        Submodule.sub_mem _ (by rw [hspan_eq]; exact (hb_span_all B g ((hS g).mp hg)).2) h1_mem
      have hrec := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) (hreconstruct _ hdiff)
      simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hrec
      simp only [Ψhom, φB, Bool.false_eq_true, ite_false, map_sub, map_add, map_sum, map_mul,
        eval₂Hom_C, eval₂Hom_X', eval_sub, eval_add, eval_C, eval_sum, eval_mul, eval_X, cdMat,
        (hΨ_eval g _).2]
      change (1 : Matrix (Fin n) (Fin n) B) i j +
        (∑ l : Fin m, e l i j * coordB l (g.inv - 1)) - g.inv i j = 0
      simp_rw [mul_comm (e _ i j)]
      rw [← hrec]; ring
    · have hdiff : g.val - 1 ∈ Submodule.span B (Set.range e) :=
        Submodule.sub_mem _ (by rw [hspan_eq]; exact (hb_span_all B g ((hS g).mp hg)).1) h1_mem
      have hrec := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) (hreconstruct _ hdiff)
      simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hrec
      simp only [Ψhom, φB, ite_true, map_sub, map_add, map_sum, map_mul,
        eval₂Hom_C, eval₂Hom_X', eval_sub, eval_add, eval_C, eval_sum, eval_mul, eval_X, cdMat,
        (hΨ_eval g _).1]
      change (1 : Matrix (Fin n) (Fin n) B) i j +
        (∑ l : Fin m, e l i j * coordB l (g.val - 1)) - g.val i j = 0
      simp_rw [mul_comm (e _ i j)]
      rw [← hrec]; ring
  have hΨΦ_mem : ∀ q : MvPolynomial Z B, Ψhom (ΦB q) - q ∈ J_G := fun q => by
    rw [hJ_eq_vn]; intro g hg
    have h1 : (eval (cdMat g.val g.inv)).comp (Ψhom.comp ΦB) = eval (cdMat g.val g.inv) := by
      apply MvPolynomial.ringHom_ext
      · intro b; simp [ΦB, Ψhom]
      · intro z
        have hz : eval (cdMat g.val g.inv) (Ψhom (φB z) - X z) = 0 := hΨΦ_van z g hg
        rw [map_sub, eval_X] at hz
        simpa [ΦB, eval₂Hom_X', eval_X] using sub_eq_zero.mp hz
    rw [map_sub, show eval (cdMat g.val g.inv) (Ψhom (ΦB q)) = eval (cdMat g.val g.inv) q from
      RingHom.congr_fun h1 q, sub_self]
  let Q_B : Ideal (MvPolynomial (Fin m ⊕ Fin m) B) := J_G.map ΦB
  have hQ_B_iff : ∀ h : MvPolynomial (Fin m ⊕ Fin m) B, h ∈ Q_B ↔ Ψhom h ∈ J_G := fun h => by
    constructor
    · intro hh
      have hle : J_G.map ΦB ≤ J_G.comap Ψhom :=
        Ideal.map_le_iff_le_comap.mpr fun q hq => by
          change Ψhom (ΦB q) ∈ J_G
          simpa [sub_add_cancel] using J_G.add_mem (hΨΦ_mem q) hq
      exact hle hh
    · intro hh
      rw [← show ΦB (Ψhom h) = h from congrFun (congrArg DFunLike.coe hcomp_id) h]
      exact Ideal.mem_map_of_mem ΦB hh
  -- Step 5: Q_L := Q_B ∩ L[Fin m ⊕ Fin m] is Gal(L/F)-invariant, descend to Q_F!
  let Q_L : Ideal (MvPolynomial (Fin m ⊕ Fin m) L) :=
    Q_B.comap (MvPolynomial.map (algebraMap L B))
  have hQ_L_map : Q_L.map (MvPolynomial.map (algebraMap L B)) = Q_B :=
    qL_map_eq_QB e he_L J0 J_G hJ0_eq φB (fun bl i j => by cases bl <;> rfl)
  have hQ_L_gal : ∀ (gL : L ≃ₐ[F] L), ∀ h ∈ Q_L, MvPolynomial.map gL.toRingHom h ∈ Q_L :=
    qL_gal_invariant L S G d σ hS hσ_G tw (fun _ _ => rfl) htw_sub htw_one e (Or.inr trivial)
      (fun x hx => by rw [hspan_eq]; exact hb_span_all B x ((hS x).mp hx))
      h1_mem coordB hcoord_tw J_G hJ_eq_vn ΨB Ψhom rfl hΨ_eval Q_B hQ_B_iff Q_L rfl
  let Q_F : Ideal (MvPolynomial (Fin m ⊕ Fin m) F) :=
    Q_L.comap (MvPolynomial.map (algebraMap F L))
  have hQF_L : Q_F.map (MvPolynomial.map (algebraMap F L)) = Q_L :=
    galois_descent_ideal Q_L hQ_L_gal
  have hQF_B : Q_F.map (MvPolynomial.map (algebraMap F B)) = Q_B := by
    rw [← hQ_L_map, ← hQF_L, Ideal.map_map]; congr 1
    refine RingHom.ext fun q => ?_
    change MvPolynomial.map (algebraMap F B) q =
      MvPolynomial.map (algebraMap L B) (MvPolynomial.map (algebraMap F L) q)
    rw [MvPolynomial.map_map]; congr 1
  -- Step 6: Properties of Q_F and Jacobian selection + smooth_eq_of_cotangent!
  have hQF_ev0 : ∀ q ∈ Q_F, eval 0 q = 0 :=
    eval_zero_of_mem_QF G J_G hJ_eq_vn ΦB Ψhom Q_B hQ_B_iff Q_F hQF_B
      (eval_cdMat_one_comp_psi n m (fun k i j => (coeffL k i j).val) Ψhom
        (fun b => eval₂Hom_C C ΨB b)
        (fun k => eval₂Hom_X' C ΨB (Sum.inl k))
        (fun k => eval₂Hom_X' C ΨB (Sum.inr k)))
  have hS_in : ∀ q ∈ S, ΦB (MvPolynomial.map (Int.castRingHom B) q) ∈ Q_F.map (MvPolynomial.map (algebraMap F B)) := by
    intro q hq; rw [hQF_B]
    refine Ideal.mem_map_of_mem ΦB ((hJ_eq_vn _).mpr fun g hg => ?_)
    rw [eval_map]; exact (hS g).mp hg q hq
  have hmat_in : ∀ q ∈ matrixUnitEqs B n, ΦB q ∈ Q_F.map (MvPolynomial.map (algebraMap F B)) := by
    intro q hq; rw [hQF_B]
    exact Ideal.mem_map_of_mem ΦB ((hJ_eq_vn _).mpr fun g _ => eval_matrixUnitEqs g hq)
  obtain ⟨s, f, Ggen, hf_mem, hf_li, hGgen_symm, hGgen_clear⟩ :=
    select_jacobian_QF G hvn_prime hvn_closed J_G hJ_eq_vn ΦB (fun b => eval₂Hom_C C φB b)
      Ψhom (fun b => eval₂Hom_C C ΨB b) hcomp_id hΨΦ_mem Q_B rfl hQ_B_iff Q_F hQF_B hQF_ev0
  exact ⟨J0, aF, Q_F, s, f, Ggen, ΨB, hJ0_prime, fun q => hJ0_eq ▸ hJ_eq_vn q, hJ0_van, h1_eqF, hS_in, hmat_in,
    hQF_ev0, hf_mem, hf_li, hGgen_symm, hGgen_clear, hΦΨ,
    fun h hh => (hQ_B_iff h).mp (hQF_B ▸ hh) |> fun hJ => hJ0_eq ▸ hJ,
    fun z => hJ0_eq ▸ (hJ_eq_vn _).mpr (hΨΦ_van z),
    hΨΦ_van, fun x => by cases x <;> simp [ΨB, cdMat]⟩

end CoordinateChart

end ICCDL
end
end
