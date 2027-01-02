-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.ResidueLift.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 4b7eb422c17f496c79b5fbe6a7a9c3fdf93fa9178ddc9e166f40f4f0aec19ff3.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.ConstFieldBridge

namespace V4UMPA
noncomputable section
open IsLocalRing

private def alg_lift_res {κ K k : Type} [Field κ] [Field K] [Algebra κ K]
    [Algebra.IsAlgebraic κ K] [Field k] [Algebra κ k] [IsAlgClosed k] : K →ₐ[κ] k :=
  IsAlgClosed.lift

private lemma isAlgClosed_residueField_val {E Γ₀ : Type} [Field E] [IsAlgClosed E]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀) :
    IsAlgClosed (ResidueField v.valuationSubring) := by
  let OE := v.valuationSubring
  have hpoly_coeff_sum : ∀ {R ι : Type} [Semiring R] (s : Finset ι) (g : ι → Polynomial R) (d : ℕ),
      (∑ x ∈ s, g x).coeff d = ∑ x ∈ s, (g x).coeff d := fun s g d => map_sum (Polynomial.lcoeff _ d) g s
  have hcoeff_mon_ne : ∀ {R : Type} [Semiring R] {a b : ℕ} (c : R), a ≠ b →
      (Polynomial.monomial a c).coeff b = 0 := fun c h => by simp [Polynomial.coeff_monomial, h]
  have hcoeff_mon_same : ∀ {R : Type} [Semiring R] (a : ℕ) (c : R),
      (Polynomial.monomial a c).coeff a = c := fun _ _ => by simp [Polynomial.coeff_monomial]
  refine IsAlgClosed.of_exists_root (ResidueField OE) fun P hP_mon hP_irr => ?_
  let liftCoeff : ResidueField OE → OE := fun a => Classical.choose (Ideal.Quotient.mk_surjective a)
  have hlc : ∀ a, residue OE (liftCoeff a) = a := fun a => Classical.choose_spec (Ideal.Quotient.mk_surjective a)
  let Q_OE : Polynomial OE := Polynomial.X ^ P.natDegree +
    ∑ i ∈ Finset.range P.natDegree, Polynomial.monomial i (liftCoeff (P.coeff i))
  have hQ_map : Q_OE.map (residue OE) = P := by
    ext i
    rw [Polynomial.coeff_map]
    simp only [Q_OE, Polynomial.coeff_add, Polynomial.coeff_X_pow, hpoly_coeff_sum]
    by_cases hi : i < P.natDegree
    · rw [ite_eq_right hi.ne, zero_add,
        Finset.sum_eq_single i (fun j _ hj => hcoeff_mon_ne _ hj)
          (fun h => (h (Finset.mem_range.mpr hi)).elim),
        hcoeff_mon_same, hlc]
    · rw [Finset.sum_eq_zero fun j hj =>
          hcoeff_mon_ne _ (show j ≠ i from by have := Finset.mem_range.mp hj; omega), add_zero]
      by_cases heq : i = P.natDegree
      · subst heq; rw [ite_eq_left rfl, map_one, hP_mon.coeff_natDegree]
      · rw [ite_eq_right heq, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hQ_deg : (Q_OE.map OE.subtype).degree ≠ 0 := by
    have hnat : (Q_OE.map OE.subtype).natDegree = P.natDegree := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
        rw [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right hm.ne', zero_add,
          hpoly_coeff_sum, Finset.sum_eq_zero fun j hj =>
            hcoeff_mon_ne _ (show j ≠ m from by have := Finset.mem_range.mp hj; omega),
          map_zero]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_left rfl,
          hpoly_coeff_sum, Finset.sum_eq_zero fun j hj =>
            hcoeff_mon_ne _ (show j ≠ P.natDegree from (Finset.mem_range.mp hj).ne), add_zero, map_one]; exact one_ne_zero
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    rw [hnat] at this
    exact hP_irr.natDegree_pos.ne' this
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Q_OE.map OE.subtype) hQ_deg
  have hr_le : r ∈ OE := by
    change v r ≤ 1; by_contra hgt; push Not at hgt
    have h0 : r ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, (liftCoeff (P.coeff i)).val * r ^ i = 0 := by
      have hr' : Polynomial.eval₂ OE.subtype r Q_OE = 0 := by
        simpa [Polynomial.IsRoot.def, Polynomial.eval_map] using hr
      have hsum_ev : Polynomial.eval₂ OE.subtype r
          (∑ i ∈ Finset.range P.natDegree, Polynomial.monomial i (liftCoeff (P.coeff i))) =
          ∑ i ∈ Finset.range P.natDegree, (liftCoeff (P.coeff i)).val * r ^ i := by
        change (Polynomial.eval₂RingHom OE.subtype r) _ = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [Polynomial.eval₂_monomial]
      rw [show Q_OE = Polynomial.X ^ P.natDegree +
        ∑ i ∈ Finset.range P.natDegree, Polynomial.monomial i (liftCoeff (P.coeff i)) from rfl,
        Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, hsum_ev] at hr'
      exact hr'
    have heq_neg : r ^ P.natDegree = -(∑ i ∈ Finset.range P.natDegree, (liftCoeff (P.coeff i)).val * r ^ i) :=
      eq_neg_of_add_eq_zero_left h0
    have hsum_lt : ∀ (s : Finset ℕ),
        (∀ i ∈ s, i < P.natDegree) →
        v (∑ i ∈ s, (liftCoeff (P.coeff i)).val * r ^ i) < v (r ^ P.natDegree) := fun s => by
      induction s using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.sum_empty, map_zero, map_pow]
        exact pow_pos (lt_trans zero_lt_one hgt) P.natDegree
      | insert a s ha ih =>
        intro hlt_s
        rw [Finset.sum_insert ha]
        refine (v.map_add_le_max' _ _).trans_lt (max_lt ?_ (ih fun i hi => hlt_s i (Finset.mem_insert_of_mem hi)))
        change v ((liftCoeff (P.coeff a)).val * r ^ a) < v (r ^ P.natDegree)
        rw [map_mul, map_pow, map_pow]
        calc v (liftCoeff (P.coeff a)).val * v r ^ a
            ≤ 1 * v r ^ a := mul_le_mul' (liftCoeff (P.coeff a)).2 le_rfl
          _ = v r ^ a := one_mul _
          _ < v r ^ P.natDegree := pow_lt_pow_right₀ hgt (hlt_s a (Finset.mem_insert_self a s))
    have hlt_sum := hsum_lt (Finset.range P.natDegree) (fun i hi => Finset.mem_range.mp hi)
    rw [← Valuation.map_neg v, ← heq_neg] at hlt_sum
    exact lt_irrefl _ hlt_sum
  refine ⟨residue OE ⟨r, hr_le⟩, ?_⟩
  rw [← hQ_map, Polynomial.eval_map]
  have h1 := Polynomial.hom_eval₂ Q_OE (RingHom.id OE) (residue OE) ⟨r, hr_le⟩
  rw [RingHom.comp_id] at h1
  rw [← h1]
  have h2 : Polynomial.eval ⟨r, hr_le⟩ Q_OE = 0 := Subtype.ext (by
    have h3 := Polynomial.hom_eval₂ Q_OE (RingHom.id OE) OE.subtype ⟨r, hr_le⟩
    rw [RingHom.comp_id] at h3
    change OE.subtype (Polynomial.eval₂ (RingHom.id OE) ⟨r, hr_le⟩ Q_OE) = 0
    rw [h3, ← Polynomial.eval_map]
    exact hr)
  change residue OE (Polynomial.eval ⟨r, hr_le⟩ Q_OE) = 0
  rw [h2, map_zero]

private lemma surj_algHom_of_isAlgClosed {κ K k : Type} [Field κ] [Field K] [Field k]
    [Algebra κ K] [Algebra κ k] [IsAlgClosed K] [Algebra.IsAlgebraic κ k]
    (f : K →ₐ[κ] k) : Function.Surjective f := fun y => by
  let S_img : Subfield k := f.toRingHom.fieldRange
  have hS_alg : IsAlgClosed S_img := by
    let e_img : K ≃+* S_img :=
      RingEquiv.ofBijective f.toRingHom.rangeRestrict
        ⟨fun a b h => f.toRingHom.injective (congrArg Subtype.val h),
         fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
    exact IsAlgClosed.of_exists_root S_img fun P _ hPi => by
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (P.map e_img.symm.toRingHom) (by
        rw [Polynomial.degree_map]; exact hPi.degree_pos.ne')
      refine ⟨e_img r, ?_⟩
      change (P.eval (e_img r)) = 0
      have hcomp : P = (P.map e_img.symm.toRingHom).map e_img.toRingHom := by
        rw [Polynomial.map_map,
          show e_img.toRingHom.comp e_img.symm.toRingHom = RingHom.id S_img from
            RingHom.ext fun z => e_img.apply_symm_apply z,
          Polynomial.map_id]
      rw [hcomp, Polynomial.eval_map]
      have h1 := Polynomial.hom_eval₂ (P.map e_img.symm.toRingHom) (RingHom.id K) e_img.toRingHom r
      rw [RingHom.comp_id] at h1
      change Polynomial.eval₂ e_img.toRingHom (e_img.toRingHom r) (P.map e_img.symm.toRingHom) = 0
      rw [← h1]
      change e_img (Polynomial.eval r (P.map e_img.symm.toRingHom)) = 0
      rw [hr, map_zero]
  have hy_alg : IsAlgebraic κ y := Algebra.IsAlgebraic.isAlgebraic y
  let P_S : Polynomial S_img := (minpoly κ y).map ((algebraMap κ k).codRestrict S_img fun c => ⟨algebraMap κ K c, f.commutes c⟩)
  have hPS_splits : P_S.Splits := by
    haveI : IsAlgClosed S_img := hS_alg; exact IsAlgClosed.splits P_S
  have hprod : (P_S.map S_img.subtype) = (minpoly κ y).map (algebraMap κ k) := by
    rw [Polynomial.map_map]; rfl
  have hroot : ((minpoly κ y).map (algebraMap κ k)).eval y = 0 := by
    rw [Polynomial.eval_map]; exact minpoly.aeval κ y
  have hPS_mon : P_S.Monic := (minpoly.monic hy_alg.isIntegral).map _
  have hmap_prod : P_S.map S_img.subtype =
      (P_S.roots.map fun a => (Polynomial.X - Polynomial.C a).map S_img.subtype).prod := by
    have hsplit : P_S = (P_S.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
      simpa [hPS_mon.leadingCoeff] using hPS_splits.eq_prod_roots
    rw [hsplit]
    have h := map_multiset_prod (Polynomial.mapRingHom S_img.subtype)
      (P_S.roots.map fun a => Polynomial.X - Polynomial.C a)
    simpa [Multiset.map_map, Function.comp_def] using h
  rw [← hprod, hmap_prod, Polynomial.eval_multiset_prod] at hroot
  have hprod' : (P_S.roots.map fun r => y - r.1).prod = 0 := by
    simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Multiset.map_map, Function.comp_def] using hroot
  obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod')
  obtain ⟨z, hz⟩ := r.2
  exact ⟨z, hz.trans (sub_eq_zero.mp hr).symm⟩

private lemma eK0_surj_of_red
    {p t : ℕ} [Fact p.Prime] (ht : 0 < t)
    {E κ k : Type} [Field E] [CharP E p] [IsAlgClosed E]
    [Field κ] [Field k] [Algebra κ k] [IsAlgClosure κ k]
    (e_k₁_κ : finSubfieldA E p t ≃+* κ)
    (e_K0_hom : constClosure E p t →+* k) :
    Function.Surjective e_K0_hom := fun y => by
  classical
  haveI : CharP k p := by
    have hcp_k1 : CharP (finSubfieldA E p t) p := ⟨fun n => by
      have he : ((n : finSubfieldA E p t) = 0) ↔ ((n : finSubfieldA E p t).1 = 0) :=
        ⟨fun h => congrArg (fun z : finSubfieldA E p t => z.1) h,
         fun h => (Subtype.ext h : (n : finSubfieldA E p t) = ⟨0, (finSubfieldA E p t).zero_mem⟩)⟩
      rw [he, show (n : finSubfieldA E p t).1 = (n : E) from map_natCast (finSubfieldA E p t).subtype n]
      exact CharP.cast_eq_zero_iff E p n⟩
    have hcp_κ : CharP κ p := ⟨fun n => by
      rw [show ((n : κ) = 0) ↔ ((e_k₁_κ.symm (n : κ)) = 0) from
        ⟨fun h => by rw [h, map_zero], fun h => e_k₁_κ.symm.injective (by rwa [map_zero])⟩,
        map_natCast]
      exact @CharP.cast_eq_zero_iff _ _ p hcp_k1 n⟩
    exact ⟨fun n => by
      rw [← map_natCast (algebraMap κ k), map_eq_zero_iff _ (algebraMap κ k).injective]
      exact @CharP.cast_eq_zero_iff _ _ p hcp_κ n⟩
  have hκ_fin : Finite κ := by
    haveI : Finite (finSubfieldA E p t) := Nat.finite_of_card_ne_zero (by
      rw [card_finSubfieldA E p t ht]; exact pow_ne_zero t (Fact.out : p.Prime).ne_zero)
    exact Finite.of_equiv _ e_k₁_κ.toEquiv
  obtain ⟨d, hd, -, hpow⟩ := exists_mult_d_pow_eqA hκ_fin 1 one_pos {y}
    (fun z _ => Algebra.IsAlgebraic.isAlgebraic z)
  have hcard : Nat.card κ = p ^ t := by
    rw [← Nat.card_congr e_k₁_κ.toEquiv, card_finSubfieldA E p t ht]
  have hy_pow : y ^ (p ^ (t * d)) = y := by
    have h1 := hpow y (Finset.mem_singleton_self y)
    rwa [hcard, ← pow_mul] at h1
  have hgt1 : 1 < p ^ (t * d) := one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.mul_pos ht hd).ne'
  have hP_sep : (Polynomial.X ^ (p ^ (t * d)) - Polynomial.X : Polynomial E).Separable := by
    have hd_p : (Polynomial.X ^ (p ^ (t * d)) - Polynomial.X : Polynomial E).derivative = -1 := by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
      have h0 : ((p ^ (t * d) : ℕ) : E) = 0 :=
        (CharP.cast_eq_zero_iff E p _).mpr (dvd_pow_self p (Nat.mul_pos ht hd).ne')
      simp [h0]
    exact ⟨0, -1, by rw [hd_p]; ring⟩
  have hP_ne : (Polynomial.X ^ (p ^ (t * d)) - Polynomial.X : Polynomial E) ≠ 0 := fun h0 => by
    have := congrArg (fun f : Polynomial E => f.coeff 1) h0
    simp [Polynomial.coeff_X_pow, show (1 : ℕ) ≠ p ^ (t * d) by omega] at this
  let roots_fs : Finset E := (Polynomial.X ^ (p ^ (t * d)) - Polynomial.X : Polynomial E).roots.toFinset
  have hmem_K0 : ∀ r ∈ roots_fs, r ∈ constClosure E p t := fun r hr =>
    ⟨d, hd, sub_eq_zero.mp (by
      have := (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp hr)
      simpa [Polynomial.IsRoot.def] using this)⟩
  let img_fs : Finset k := roots_fs.attach.image fun r => e_K0_hom ⟨r.1, hmem_K0 r.1 r.2⟩
  have hcard_img : img_fs.card = p ^ (t * d) := by
    have hinj_r : Function.Injective (fun r : {x // x ∈ roots_fs} => e_K0_hom ⟨r.1, hmem_K0 r.1 r.2⟩) :=
      fun a b h => Subtype.ext (congrArg (fun z : constClosure E p t => z.1) (e_K0_hom.injective h))
    rw [show img_fs = roots_fs.attach.image (fun r => e_K0_hom ⟨r.1, hmem_K0 r.1 r.2⟩) from rfl,
      Finset.card_image_of_injective _ hinj_r,
      Finset.card_attach, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hP_sep),
      Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)]
    have h2 : (Polynomial.X : Polynomial E).natDegree < (Polynomial.X ^ (p ^ (t * d)) : Polynomial E).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hgt1
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, Polynomial.natDegree_X_pow]
  let target_fs : Finset k := (Polynomial.X ^ (p ^ (t * d)) - Polynomial.X : Polynomial k).roots.toFinset
  have hsub : img_fs ⊆ target_fs := fun w hw => by
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hw
    have hr : r.1 ^ (p ^ (t * d)) = r.1 := sub_eq_zero.mp (by
      have := (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp r.2)
      simpa [Polynomial.IsRoot.def] using this)
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots fun h0 => by
      have := congrArg (fun f : Polynomial k => f.coeff 1) h0
      simp [Polynomial.coeff_X_pow, show (1 : ℕ) ≠ p ^ (t * d) by omega] at this).mpr ?_)
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    rw [← map_pow]
    exact congrArg e_K0_hom (Subtype.ext hr)
  have hcard_target : target_fs.card ≤ p ^ (t * d) :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by
      have h2 : (Polynomial.X : Polynomial k).natDegree < (Polynomial.X ^ (p ^ (t * d)) : Polynomial k).natDegree := by
        rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hgt1
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, Polynomial.natDegree_X_pow]))
  have heq_fs : img_fs = target_fs := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hy_mem : y ∈ img_fs := by
    rw [heq_fs]
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots fun h0 => by
      have := congrArg (fun f : Polynomial k => f.coeff 1) h0
      simp [Polynomial.coeff_X_pow, show (1 : ℕ) ≠ p ^ (t * d) by omega] at this).mpr
      (by simp [Polynomial.IsRoot.def, hy_pow]))
  obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hy_mem
  exact ⟨⟨r.1, hmem_K0 r.1 r.2⟩, hr⟩

private lemma isAlgebraic_res_OE
    {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharP F p]
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (V : ValuationSubring (AlgebraicClosure F))
    [CharP V.valuation.Completion p]
    (hv : V.comap (algebraMap F (AlgebraicClosure F)) = v.val) :
    let B := AlgebraicClosure F
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    let D := Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F B x)))
    let O := OE.comap D.subtype
    let κ := ResidueField O
    ∀ (O_to_OE : O →+* OE) (_ : IsLocalHom O_to_OE),
      letI : Algebra κ (ResidueField OE) := (ResidueField.map O_to_OE).toAlgebra
      (∀ x : O, (O_to_OE x).val = x.val.val) →
      (∀ x : OE, x ∈ maximalIdeal OE ↔ Valued.v (R := E) x.val < 1) →
      Algebra.IsAlgebraic κ (ResidueField OE) := by
  classical
  intro B E OE D O κ O_to_OE hloc hO_val hmax_OE_iff
  haveI : CharP B p := charP_of_injective_ringHom (algebraMap F B).injective p
  haveI : CharP E p := charP_of_injective_ringHom (IAN.inc V).injective p
  have hmem_OE : ∀ x : E, x ∈ OE ↔ Valued.v (R := E) x ≤ 1 := fun _ => Iff.rfl
  have hpoly_coeff_sum : ∀ {R ι : Type} [Semiring R] (s : Finset ι) (g : ι → Polynomial R) (d : ℕ),
      (∑ x ∈ s, g x).coeff d = ∑ x ∈ s, (g x).coeff d := fun s g d => map_sum (Polynomial.lcoeff _ d) g s
  have hcoeff_mon_ne : ∀ {R : Type} [Semiring R] {a b : ℕ} (c : R), a ≠ b →
      (Polynomial.monomial a c).coeff b = 0 := fun c h => by simp [Polynomial.coeff_monomial, h]
  have hcoeff_mon_same : ∀ {R : Type} [Semiring R] (a : ℕ) (c : R),
      (Polynomial.monomial a c).coeff a = c := fun _ _ => by simp [Polynomial.coeff_monomial]
  letI : Algebra κ (ResidueField OE) := (ResidueField.map O_to_OE).toAlgebra
  -- Step 2: `ResidueField OE` is algebraic over `κ`.
  refine ⟨fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    -- Approximate `x ∈ OE` by `inc b` with `b ∈ B` and `v(x - inc b) < 1`.
    have hdense := UniformSpace.Completion.denseRange_coe (α := WithVal V.valuation)
    have hopen : IsOpen {z : E | Valued.v (R := E) (z - x.val) < 1} := by
      have h : IsOpen {w : E | Valued.v.restrict w < 1} := Valued.isOpen_ball E 1
      have h' : IsOpen {w : E | Valued.v (R := E) w < 1} := by
        convert h using 1; ext w
        have h1 : (Valued.v (R := E)).restrict 1 = 1 := map_one _
        have h2 : Valued.v (R := E) 1 = 1 := map_one _
        rw [← h1, ← h2]
        exact (Valuation.restrict_lt_iff (Valued.v (R := E))).symm
      exact h'.preimage (continuous_id.sub continuous_const)
    obtain ⟨_, hb_ball, b₀, rfl⟩ := mem_closure_iff.mp (hdense x.val) _ hopen (by change Valued.v (R := E) (x.val - x.val) < 1; rw [sub_self, map_zero]; exact zero_lt_one)
    let b : B := WithVal.ofVal b₀
    have hb_eq : IAN.inc V b = (b₀ : E) := rfl
    have hsub_lt : Valued.v (R := E) (x.val - IAN.inc V b) < 1 := by
      rw [hb_eq, show x.val - (b₀ : E) = -((b₀ : E) - x.val) by ring, Valuation.map_neg]
      exact hb_ball
    have hb_le_E : Valued.v (R := E) (IAN.inc V b) ≤ 1 := by
      have h1 : IAN.inc V b = x.val + -(x.val - IAN.inc V b) := by ring
      rw [h1]
      exact ((Valued.v (R := E)).map_add_le_max' _ _).trans (max_le x.2 (by
        change Valued.v (R := E) (-(x.val - IAN.inc V b)) ≤ 1
        rw [Valuation.map_neg]; exact hsub_lt.le))
    have hb_V : b ∈ V := by
      have hval : Valued.v (R := E) (IAN.inc V b) = V.valuation b := Valued.valuedCompletion_apply b₀
      rw [hval] at hb_le_E
      exact (V.valuation_le_one_iff b).mp hb_le_E
    have hres_eq : residue OE x = residue OE ⟨IAN.inc V b, hb_le_E⟩ := by
      have hmem : x - ⟨IAN.inc V b, hb_le_E⟩ ∈ maximalIdeal OE :=
        (hmax_OE_iff _).mpr hsub_lt
      exact sub_eq_zero.mp (by change residue OE (x - _) = 0; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    change IsAlgebraic κ (residue OE x)
    rw [hres_eq]
    -- Show `b` is a root of a polynomial over `v.val` with at least one unit coefficient!
    let P : Polynomial F := minpoly F b
    have hP_ne : P ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := F) b)
    have hP_sup : P.support.Nonempty := Polynomial.support_nonempty.mpr hP_ne
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image P.support (fun i => v.val.valuation (P.coeff i)) hP_sup
    have hc0_ne : P.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀_mem
    let Q : Polynomial F := Polynomial.C (P.coeff i₀)⁻¹ * P
    have hQ_le : ∀ i, Q.coeff i ∈ v.val := fun i => by
      rw [Polynomial.coeff_C_mul]
      by_cases hi : i ∈ P.support
      · rw [← v.val.valuation_le_one_iff, map_mul, map_inv₀]
        have hpos : v.val.valuation (P.coeff i₀) ≠ 0 := (v.val.valuation.ne_zero_iff).mpr hc0_ne
        exact (mul_le_mul' le_rfl (hi₀_max i hi)).trans_eq (inv_mul_cancel₀ hpos)
      · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]; exact v.val.zero_mem
    let Q_v : Polynomial v.val := ∑ i ∈ Q.support, Polynomial.monomial i ⟨Q.coeff i, hQ_le i⟩
    have hQv_map : Q_v.map v.val.subtype = Q := by
      ext i
      rw [Polynomial.coeff_map, hpoly_coeff_sum]
      by_cases hi : i ∈ Q.support
      · rw [Finset.sum_eq_single i (fun j _ hj => hcoeff_mon_ne _ hj) (fun h => (h hi).elim),
          hcoeff_mon_same i _]
        rfl
      · rw [Finset.sum_eq_zero fun j hj => hcoeff_mon_ne _ (fun h : j = i => hi (h ▸ hj)),
          map_zero, Polynomial.notMem_support_iff.mp hi]
    let v_to_O : v.val →+* O :=
      { toFun := fun c => ⟨⟨IAN.inc V (algebraMap F B c.1),
          Subfield.subset_closure (subset_closure ⟨c.1, rfl⟩)⟩, by
            change IAN.inc V (algebraMap F B c.1) ∈ OE
            rw [hmem_OE]
            have hval : Valued.v (R := E) (IAN.inc V (algebraMap F B c.1)) = V.valuation (algebraMap F B c.1) :=
              Valued.valuedCompletion_apply (WithVal.toVal V.valuation (algebraMap F B c.1))
            rw [hval]
            have hcv : algebraMap F B c.1 ∈ V := by
              change c.1 ∈ V.comap (algebraMap F B); rw [hv]; exact c.2
            exact (V.valuation_le_one_iff _).mpr hcv⟩
        map_one' := Subtype.ext (Subtype.ext (by simp))
        map_mul' := fun _ _ => Subtype.ext (Subtype.ext (by simp))
        map_zero' := Subtype.ext (Subtype.ext (by simp))
        map_add' := fun _ _ => Subtype.ext (Subtype.ext (by simp)) }
    have hv_local : IsLocalHom v_to_O := ⟨fun c hc => by
      have hc1 : Valued.v (R := E) (IAN.inc V (algebraMap F B c.1)) = 1 := by
        by_contra hne
        have hlt : Valued.v (R := E) (IAN.inc V (algebraMap F B c.1)) < 1 := lt_of_le_of_ne (v_to_O c).2 hne
        have hmem : v_to_O c ∈ maximalIdeal O := by
          by_contra hn
          have hu := IsLocalRing.notMem_maximalIdeal.mp hn
          obtain ⟨u, hu⟩ := hu
          have h1 := congrArg (fun z : O => Valued.v (R := E) z.val.val) (show v_to_O c * u.inv = 1 by
            have := u.mul_inv; rwa [hu] at this)
          rw [show (v_to_O c * u.inv).val.val = (v_to_O c).val.val * u.inv.val.val from rfl, map_mul,
            show (1 : O).val.val = 1 from rfl, map_one] at h1
          have hle : Valued.v (R := E) u.inv.val.val ≤ 1 := u.inv.2
          have : Valued.v (R := E) (IAN.inc V (algebraMap F B c.1)) * Valued.v (R := E) u.inv.val.val < 1 :=
            (mul_le_mul' le_rfl hle).trans_lt (by simpa using hlt)
          exact ne_of_lt this h1
        exact (IsLocalRing.notMem_maximalIdeal.mpr hc) hmem
      have hne0 : c.1 ≠ 0 := fun h0 => by simp [h0] at hc1
      have hc_inv : c.1⁻¹ ∈ v.val := by
        have hv_mem : c.1⁻¹ ∈ V.comap (algebraMap F B) := by
          change algebraMap F B c.1⁻¹ ∈ V
          rw [← V.valuation_le_one_iff, map_inv₀, map_inv₀]
          have hval : Valued.v (R := E) (IAN.inc V (algebraMap F B c.1)) = V.valuation (algebraMap F B c.1) :=
            Valued.valuedCompletion_apply (WithVal.toVal V.valuation (algebraMap F B c.1))
          rw [← hval, hc1, inv_one]
        rwa [hv] at hv_mem
      exact isUnit_iff_exists_inv.mpr ⟨⟨c.1⁻¹, hc_inv⟩, Subtype.ext (mul_inv_cancel₀ hne0)⟩⟩
    haveI : IsLocalHom v_to_O := hv_local
    let Q_κ : Polynomial κ := Q_v.map ((residue O).comp v_to_O)
    refine ⟨Q_κ, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun f : Polynomial κ => f.coeff i₀) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hc
      have hq_i0 : Q.coeff i₀ = 1 := by
        simp [Q, Polynomial.coeff_C_mul, inv_mul_cancel₀ hc0_ne]
      have hqv_i0 : Q_v.coeff i₀ = 1 := Subtype.ext (by
        have := congrArg (fun f : Polynomial F => f.coeff i₀) hQv_map
        rw [Polynomial.coeff_map] at this; exact this.trans hq_i0)
      rw [hqv_i0, map_one] at hc; exact one_ne_zero hc
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have heq_hom : (algebraMap κ (ResidueField OE)).comp ((residue O).comp v_to_O) =
          (residue OE).comp (O_to_OE.comp v_to_O) := RingHom.ext fun c => rfl
      rw [heq_hom, ← Polynomial.hom_eval₂]
      have hev0 : Polynomial.eval₂ (O_to_OE.comp v_to_O) (⟨IAN.inc V b, hb_le_E⟩ : OE) Q_v = 0 := by
        apply Subtype.ext
        have h1 := Polynomial.hom_eval₂ Q_v (O_to_OE.comp v_to_O) OE.subtype ⟨IAN.inc V b, hb_le_E⟩
        change OE.subtype (Polynomial.eval₂ (O_to_OE.comp v_to_O) ⟨IAN.inc V b, hb_le_E⟩ Q_v) = 0
        rw [h1]
        have hcomp : OE.subtype.comp (O_to_OE.comp v_to_O) = ((IAN.inc V).comp (algebraMap F B)).comp v.val.subtype :=
          RingHom.ext fun c => hO_val (v_to_O c)
        rw [hcomp, ← Polynomial.eval₂_map, hQv_map]
        have h2 := Polynomial.hom_eval₂ Q (algebraMap F B) (IAN.inc V) b
        change Polynomial.eval₂ ((IAN.inc V).comp (algebraMap F B)) (IAN.inc V b) Q = 0
        rw [← h2, show Polynomial.eval₂ (algebraMap F B) b Q = Polynomial.aeval b Q from rfl,
          show Q = Polynomial.C (P.coeff i₀)⁻¹ * P from rfl, map_mul, minpoly.aeval F b, mul_zero, map_zero]
      rw [hev0, map_zero]⟩

private lemma restrict_red_to_K0
    {p t : ℕ} [Fact p.Prime] (ht : 0 < t)
    {E κ k : Type} [Field E] [CharP E p] [IsAlgClosed E]
    [Field κ] [Field k] [Algebra κ k] [IsClosure_dummy : IsAlgClosure κ k]
    {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
    (e_k₁_κ : finSubfieldA E p t ≃+* κ)
    (red_OE : v.valuationSubring →+* k)
    (hred_k1 : ∀ (z : finSubfieldA E p t) (hz : z.1 ∈ v.valuationSubring),
      red_OE ⟨z.1, hz⟩ = algebraMap κ k (e_k₁_κ z)) :
    ∃ e_K0 : constClosure E p t ≃+* k,
      (∀ z : finSubfieldA E p t,
        e_K0 ⟨z.1, ⟨1, one_pos, by rw [mul_one]; exact z.2⟩⟩ = algebraMap κ k (e_k₁_κ z)) ∧
      (∀ (x : constClosure E p t) (hx : x.1 ∈ v.valuationSubring), red_OE ⟨x.1, hx⟩ = e_K0 x) ∧
      (∀ (d : ℕ) (_hd : 0 < d) (y : k),
        y ^ (p ^ (t * d)) = y → (e_K0.symm y).1 ^ (p ^ (t * d)) = (e_K0.symm y).1) ∧
      (∀ (d : ℕ) (_hd : 0 < d) (x : constClosure E p t),
        x.1 ^ (p ^ (t * d)) = x.1 → (e_K0 x) ^ (p ^ (t * d)) = e_K0 x) := by
  let K₀ := constClosure E p t
  have hK0_OE : ∀ x : K₀, x.1 ∈ v.valuationSubring := fun x => by
    change v x.1 ≤ 1
    obtain ⟨d, hd, hx⟩ := x.2
    by_contra hgt; push Not at hgt
    have h1 : v x.1 ^ (p ^ (t * d)) = v x.1 := by rw [← map_pow, hx]
    have h2 : v x.1 < v x.1 ^ (p ^ (t * d)) :=
      lt_self_pow₀ hgt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.mul_pos ht hd).ne')
    rw [h1] at h2; exact lt_irrefl _ h2
  let e_K0_hom : K₀ →+* k :=
    { toFun := fun x => red_OE ⟨x.1, hK0_OE x⟩
      map_one' := map_one red_OE
      map_mul' := fun a b => map_mul red_OE ⟨a.1, hK0_OE a⟩ ⟨b.1, hK0_OE b⟩
      map_zero' := map_zero red_OE
      map_add' := fun a b => map_add red_OE ⟨a.1, hK0_OE a⟩ ⟨b.1, hK0_OE b⟩ }
  have he_K0_surj : Function.Surjective e_K0_hom := eK0_surj_of_red ht e_k₁_κ e_K0_hom
  let e_K0 : K₀ ≃+* k := RingEquiv.ofBijective e_K0_hom ⟨e_K0_hom.injective, he_K0_surj⟩
  refine ⟨e_K0, fun z => hred_k1 z _, fun _ _ => rfl,
    fun d _ y hy => ?_, fun d _ x hx => ?_⟩
  · have h := congrArg (fun z : K₀ => z.1) (show e_K0.symm y ^ (p ^ (t * d)) = e_K0.symm y by
      rw [← map_pow, hy])
    simpa using h
  · have h := congrArg e_K0 (show x ^ (p ^ (t * d)) = x from Subtype.ext hx)
    rwa [map_pow] at h

/-- Given a valuation subring `V` of `B = AlgebraicClosure F` lying over `v : ValuationSubring F`,
construct a residue map `red_OE : OE →+* k` extending `redO : O →+* k` (with `ker = m_OE` and
`Surjective red_OE`) AND a compatible ring isomorphism `e_K0 : constClosure E p t ≃+* k`
such that `red_OE x = e_K0 x` on all of `constClosure E p t`! -/
theorem exists_red_OE_and_eK0
    {p t : ℕ} [Fact p.Prime] (ht : 0 < t)
    {F : Type} [Field F] [CharP F p]
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (V : ValuationSubring (AlgebraicClosure F))
    [CharP V.valuation.Completion p]
    (hv : V.comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (k₁_to_O : finSubfieldA V.valuation.Completion p t →+*
      ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
        (Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F (AlgebraicClosure F) x)))).subtype))
    (e_k₁_κ : finSubfieldA V.valuation.Completion p t ≃+*
      ResidueField ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
        (Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F (AlgebraicClosure F) x)))).subtype))
    (hk₁_val : ∀ z, (k₁_to_O z).val.val = z.1)
    (he_k₁_κ : ∀ z, e_k₁_κ z = residue _ (k₁_to_O z)) :
    let B := AlgebraicClosure F
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    let D := Subfield.closure (closure (Set.range fun x : F => IAN.inc V (algebraMap F B x)))
    let O := OE.comap D.subtype
    let κ := ResidueField O
    let k := AlgebraicClosure κ
    let redO := (algebraMap κ k).comp (residue O)
    ∃ (red_OE : OE →+* k) (e_K0 : constClosure E p t ≃+* k),
      (∀ x : OE, red_OE x = 0 ↔ Valued.v (R := E) x.val < 1) ∧
      Function.Surjective red_OE ∧
      (∀ x : O, red_OE ⟨x.val.val, x.2⟩ = redO x) ∧
      (∀ z : finSubfieldA E p t,
        e_K0 ⟨z.1, ⟨1, one_pos, by rw [mul_one]; exact z.2⟩⟩ = algebraMap κ k (e_k₁_κ z)) ∧
      (∀ (x : constClosure E p t) (hx : x.1 ∈ OE), red_OE ⟨x.1, hx⟩ = e_K0 x) ∧
      (∀ (d : ℕ) (_hd : 0 < d) (y : k),
        y ^ (p ^ (t * d)) = y → (e_K0.symm y).1 ^ (p ^ (t * d)) = (e_K0.symm y).1) ∧
      (∀ (d : ℕ) (_hd : 0 < d) (x : constClosure E p t),
        x.1 ^ (p ^ (t * d)) = x.1 → (e_K0 x) ^ (p ^ (t * d)) = e_K0 x) := by
  classical
  intro B E OE D O κ k redO
  have : CharP B p := charP_of_injective_ringHom (algebraMap F B).injective p
  have : CharP E p := charP_of_injective_ringHom (IAN.inc V).injective p
  have : IsAlgClosed E := IAN.closed_inc V
  have hmem_OE : ∀ x : E, x ∈ OE ↔ Valued.v (R := E) x ≤ 1 := fun _ => Iff.rfl
  have hmax_OE_iff : ∀ x : OE, x ∈ maximalIdeal OE ↔ Valued.v (R := E) x.val < 1 := fun x => by
    constructor
    · intro hm
      by_contra hge; push Not at hge
      have h1 : Valued.v (R := E) x.val = 1 := le_antisymm x.2 hge
      have hne0 : x.val ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1
      have hinv : x.val⁻¹ ∈ OE := by rw [hmem_OE, map_inv₀, h1, inv_one]
      have hu : IsUnit x := isUnit_iff_exists_inv.mpr ⟨⟨x.val⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne0)⟩
      exact (IsLocalRing.notMem_maximalIdeal.mpr hu) hm
    · intro hlt
      by_contra hn
      obtain ⟨u, hu⟩ := (IsLocalRing.notMem_maximalIdeal.mp hn)
      have h1 := congrArg (fun z : OE => Valued.v (R := E) z.val) (show x * u.inv = 1 by
        have := u.mul_inv; rwa [hu] at this)
      rw [show (x * u.inv).val = x.val * u.inv.val from rfl, map_mul, show (1 : OE).val = 1 from rfl, map_one] at h1
      have hlt1 : Valued.v (R := E) x.val * Valued.v (R := E) u.inv.val < 1 :=
        (mul_le_mul' le_rfl u.inv.2).trans_lt (by simpa using hlt)
      exact ne_of_lt hlt1 h1
  have hpoly_coeff_sum : ∀ {R ι : Type} [Semiring R] (s : Finset ι) (g : ι → Polynomial R) (d : ℕ),
      (∑ x ∈ s, g x).coeff d = ∑ x ∈ s, (g x).coeff d := fun s g d => map_sum (Polynomial.lcoeff _ d) g s
  have hcoeff_mon_ne : ∀ {R : Type} [Semiring R] {a b : ℕ} (c : R), a ≠ b →
      (Polynomial.monomial a c).coeff b = 0 := fun c h => by simp [Polynomial.coeff_monomial, h]
  have hcoeff_mon_same : ∀ {R : Type} [Semiring R] (a : ℕ) (c : R),
      (Polynomial.monomial a c).coeff a = c := fun _ _ => by simp [Polynomial.coeff_monomial]
  -- Step 1: Embed `O →+* OE` as a local ring homomorphism, giving `Algebra κ (ResidueField OE)`.
  let O_to_OE : O →+* OE :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  have hO_local : IsLocalHom O_to_OE := ⟨fun x hx => by
    have hv1 : Valued.v (R := E) x.1.1 = 1 := by
      have hle : Valued.v (R := E) x.1.1 ≤ 1 := x.2
      by_contra hne
      have hlt : Valued.v (R := E) x.1.1 < 1 := lt_of_le_of_ne hle hne
      exact (IsLocalRing.notMem_maximalIdeal.mpr hx) ((hmax_OE_iff (O_to_OE x)).mpr hlt)
    have hne0 : x.1.1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hv1; exact zero_ne_one hv1
    have hinv_mem : x.1.1⁻¹ ∈ OE := by
      rw [hmem_OE, map_inv₀, hv1, inv_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨⟨x.1.1⁻¹, D.inv_mem x.1.2⟩, hinv_mem⟩,
      Subtype.ext (Subtype.ext (mul_inv_cancel₀ hne0))⟩⟩
  letI : Algebra κ (ResidueField OE) := (ResidueField.map O_to_OE).toAlgebra
  have hres_alg : Algebra.IsAlgebraic κ (ResidueField OE) :=
    isAlgebraic_res_OE v V hv O_to_OE hO_local (fun _ => rfl) hmax_OE_iff
  -- Step 3: Lift `ResidueField OE →ₐ[κ] k` via `IsAlgClosed.lift`, and prove `red_OE` is surjective!
  haveI : Algebra.IsAlgebraic κ (ResidueField OE) := hres_alg
  let lift_res : ResidueField OE →ₐ[κ] k := alg_lift_res
  let red_OE : OE →+* k := lift_res.toRingHom.comp (residue OE)
  have hred_ker : ∀ x : OE, red_OE x = 0 ↔ Valued.v (R := E) x.val < 1 := fun x => by
    change lift_res (residue OE x) = 0 ↔ _
    rw [map_eq_zero_iff lift_res lift_res.toRingHom.injective]
    exact (Ideal.Quotient.eq_zero_iff_mem).trans (hmax_OE_iff x)
  have hresOE_algClosed : IsAlgClosed (ResidueField OE) := isAlgClosed_residueField_val (Valued.v (R := E))
  have hred_surj : Function.Surjective red_OE := fun y => by
    obtain ⟨z, hz⟩ := @surj_algHom_of_isAlgClosed κ (ResidueField OE) k _ _ _ _ _ hresOE_algClosed _ lift_res y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨x, (congrArg lift_res hx).trans hz⟩
  have hred_O : ∀ x : O, red_OE ⟨x.val.val, x.2⟩ = redO x := fun x => by
    change lift_res (algebraMap κ (ResidueField OE) (residue O x)) = algebraMap κ k (residue O x)
    exact lift_res.commutes _
  -- Step 4: Restrict `red_OE` to `K₀ = constClosure E p t` and prove it is a `RingEquiv`!
  obtain ⟨e_K0, he_K0_k1, he_K0_eq, he_K0_symm, he_K0_fwd⟩ :=
    restrict_red_to_K0 ht (Valued.v (R := E)) e_k₁_κ red_OE (fun z hz => by
      have h1 := hred_O (k₁_to_O z)
      rw [show (⟨(k₁_to_O z).val.val, (k₁_to_O z).2⟩ : OE) = ⟨z.1, hz⟩ from Subtype.ext (hk₁_val z)] at h1
      rw [h1]; change algebraMap κ k (residue O (k₁_to_O z)) = algebraMap κ k (e_k₁_κ z)
      rw [he_k₁_κ z])
  exact ⟨red_OE, e_K0, hred_ker, hred_surj, hred_O, he_K0_k1, he_K0_eq, he_K0_symm, he_K0_fwd⟩

end
end V4UMPA
