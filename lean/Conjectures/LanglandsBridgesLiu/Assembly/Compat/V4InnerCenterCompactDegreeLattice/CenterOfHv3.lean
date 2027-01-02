-- Adapted from community proof Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv3.
-- Source revision 53c4652e341906435b0aae45885bd5a229d2afa3, original SHA256 07c660a89ae34a621c485654ab1d0212ba454c526152249ecc33796a6586f6e5.
-- Adjusted import paths for the LiuV4 assembly.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Picard
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Center
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart2
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart3
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart4
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.EqsGroup
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterOfHv
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterOfHv2
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree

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
