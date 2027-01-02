-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedDominantReduction.
-- Source revision 578e535535c53c13b13acd41c6a8bd1bfa124c2b, original SHA256 97eb06614621e1a4e5832c1147df5b13c6bf8bcdb600e6c85959f342fca86d72.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.LocalBaseA
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.ResidueLift

namespace V4UDR
noncomputable section
open MvPolynomial IsLocalRing V4UMPA

/-- Given a field algebra `K → k`, construct a `K`-linear retraction `r : k →ₗ[K] K`. -/
private lemma exists_field_retraction {K k : Type} [Field K] [Field k] [Algebra K k] :
    ∃ r : k →ₗ[K] K, ∀ x : K, r (algebraMap K k x) = x := by
  have h1 : (1 : k) ≠ 0 := one_ne_zero
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span K ({(1 : k)} : Set k))
  let p : k →ₗ[K] Submodule.span K ({(1 : k)} : Set k) :=
    Submodule.projectionOnto (Submodule.span K ({(1 : k)} : Set k)) W hW
  let e : Submodule.span K ({(1 : k)} : Set k) ≃ₗ[K] K :=
    LinearEquiv.ofBijective
      { toFun := fun v => Classical.choose (Submodule.mem_span_singleton.mp v.2)
        map_add' := fun u v => by
          have hu := Classical.choose_spec (Submodule.mem_span_singleton.mp u.2)
          have hv := Classical.choose_spec (Submodule.mem_span_singleton.mp v.2)
          have huv := Classical.choose_spec (Submodule.mem_span_singleton.mp (u + v).2)
          have : (Classical.choose (Submodule.mem_span_singleton.mp u.2) +
              Classical.choose (Submodule.mem_span_singleton.mp v.2)) • (1 : k) =
              Classical.choose (Submodule.mem_span_singleton.mp (u + v).2) • (1 : k) := by
            rw [add_smul, hu, hv, huv]; rfl
          exact (smul_left_injective K h1 this).symm
        map_smul' := fun c u => by
          have hu := Classical.choose_spec (Submodule.mem_span_singleton.mp u.2)
          have hcu := Classical.choose_spec (Submodule.mem_span_singleton.mp (c • u).2)
          have : (c * Classical.choose (Submodule.mem_span_singleton.mp u.2)) • (1 : k) =
              Classical.choose (Submodule.mem_span_singleton.mp (c • u).2) • (1 : k) := by
            rw [mul_smul, hu, hcu]; rfl
          exact (smul_left_injective K h1 this).symm }
      ⟨fun u v h => Subtype.ext (by
          have hu := Classical.choose_spec (Submodule.mem_span_singleton.mp u.2)
          have hv := Classical.choose_spec (Submodule.mem_span_singleton.mp v.2)
          rw [← hu, ← hv]; exact congrArg (· • (1 : k)) h),
       fun c => ⟨⟨c • (1 : k), Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩, by
          have h := Classical.choose_spec (Submodule.mem_span_singleton.mp
            (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩ : c • (1 : k) ∈ Submodule.span K ({(1 : k)} : Set k)))
          exact smul_left_injective K h1 h⟩⟩
  refine ⟨e.toLinearMap.comp p, fun x => ?_⟩
  have hmem : algebraMap K k x ∈ Submodule.span K ({(1 : k)} : Set k) :=
    Submodule.mem_span_singleton.mpr ⟨x, by rw [Algebra.smul_def, mul_one]⟩
  have hp : p (algebraMap K k x) = ⟨algebraMap K k x, hmem⟩ := Submodule.projectionOnto_apply_left hW ⟨algebraMap K k x, hmem⟩
  change e (p (algebraMap K k x)) = x; rw [hp]
  have hs := Classical.choose_spec (Submodule.mem_span_singleton.mp hmem)
  exact smul_left_injective K h1 (by
    change (Classical.choose (Submodule.mem_span_singleton.mp hmem)) • (1 : k) = x • (1 : k)
    rw [hs, Algebra.smul_def, mul_one])

/-- Descent of ideal membership along a field extension `ι : K →+* k`. -/
private lemma mem_ideal_of_map_mem_map {K k σ : Type} [Field K] [Field k]
    (ι : K →+* k) (I : Ideal (MvPolynomial σ K)) (q : MvPolynomial σ K)
    (hq : MvPolynomial.map ι q ∈ Ideal.map (MvPolynomial.map ι) I) :
    q ∈ I := by
  classical
  letI : Algebra K k := ι.toAlgebra
  obtain ⟨r, hr⟩ := exists_field_retraction (K := K) (k := k)
  let mapR (f : MvPolynomial σ k) : MvPolynomial σ K :=
    ∑ μ ∈ f.support, monomial μ (r (f.coeff μ))
  have hcoeff : ∀ (f : MvPolynomial σ k) μ, (mapR f).coeff μ = r (f.coeff μ) := fun f μ => by
    dsimp only [mapR]; rw [coeff_sum]
    by_cases hμ : μ ∈ f.support
    · rw [Finset.sum_eq_single μ (fun ν _ hne => by simp [coeff_monomial, hne])
        (fun hm => (hm hμ).elim), coeff_monomial, ite_eq_left rfl]
    · rw [Finset.sum_eq_zero fun ν hν => by simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)],
        notMem_support_iff.mp hμ, map_zero]
  have hzero : mapR 0 = 0 := by ext μ; simp [hcoeff]
  have hadd : ∀ a b, mapR (a + b) = mapR a + mapR b := fun a b => by
    ext μ
    change (mapR (a + b)).coeff μ = (mapR a).coeff μ + (mapR b).coeff μ
    rw [hcoeff, show (a + b).coeff μ = a.coeff μ + b.coeff μ from Finsupp.add_apply _ _ _,
      map_add, hcoeff, hcoeff]
  have hincl : ∀ p : MvPolynomial σ K, mapR (MvPolynomial.map ι p) = p := fun p => by
    ext μ; rw [hcoeff, coeff_map]; exact hr (p.coeff μ)
  have hmul_mon : ∀ (a : MvPolynomial σ k) (ν : σ →₀ ℕ) (c : K),
      mapR (a * monomial ν (ι c)) = mapR a * monomial ν c := fun a ν c => by
    ext μ; rw [hcoeff]
    have hL : (a * monomial ν (ι c)).coeff μ =
        if ν ≤ μ then a.coeff (μ - ν) * ι c else 0 := by
      rw [mul_comm, coeff_monomial_mul']; split_ifs <;> simp [mul_comm]
    have hR : (mapR a * monomial ν c).coeff μ =
        if ν ≤ μ then (mapR a).coeff (μ - ν) * c else 0 := by
      rw [mul_comm, coeff_monomial_mul']; split_ifs <;> simp [mul_comm]
    rw [hL, hR]; split_ifs
    · rw [show a.coeff (μ - ν) * ι c = c • a.coeff (μ - ν) from by rw [Algebra.smul_def, mul_comm]; rfl,
        map_smul, hcoeff, smul_eq_mul, mul_comm]
    · simp [map_zero]
  have hmul_map : ∀ (a : MvPolynomial σ k) (p : MvPolynomial σ K),
      mapR (a * MvPolynomial.map ι p) = mapR a * p := fun a p =>
    MvPolynomial.induction_on' p (fun ν c => by rw [map_monomial]; exact hmul_mon a ν c)
      (fun p₁ p₂ h₁ h₂ => by rw [map_add, mul_add, hadd, h₁, h₂, mul_add])
  have hsub : ∀ f ∈ Ideal.map (MvPolynomial.map ι) I, ∀ a : MvPolynomial σ k,
      mapR (a * f) ∈ I := fun f hf =>
    Submodule.span_induction (fun x hx a => by
      rcases hx with ⟨p, hp, rfl⟩
      rw [hmul_map]; exact I.mul_mem_left _ hp)
      (fun a => by rw [mul_zero, hzero]; exact I.zero_mem)
      (fun x y _ _ hx hy a => by rw [mul_add, hadd]; exact I.add_mem (hx a) (hy a))
      (fun b x _ hx a => by rw [smul_eq_mul, ← mul_assoc]; exact hx (a * b)) hf
  have h := hsub _ hq 1
  rwa [one_mul, hincl] at h

/-- If `Q : MvPolynomial σ OL` vanishes on `emb x` for all `x : H`, then `Q ∈ Ideal.map (map j) J`. -/
private lemma mem_map_J_of_vanish_OL {E D L : Type} [Field E] [Field D] [Field L]
    (i_D_L : D →+* L) (i_L_E : L →+* E) (hi_L_E : Function.Injective i_L_E)
    (OE : ValuationSubring E)
    (O : Subring D) (hO_eq : ∀ x : D, x ∈ O ↔ i_L_E (i_D_L x) ∈ OE)
    (OL : Subring L) (hOL_eq : ∀ x : L, x ∈ OL ↔ i_L_E x ∈ OE)
    (j : O →+* OL) (hj_val : ∀ r : O, (j r).1 = i_D_L r.1)
    {ι_b : Type} [Fintype ι_b] (b_OL : ι_b → OL)
    (hb_coord : ∀ x : L, ∃ c : ι_b → D, i_L_E x = ∑ i : ι_b, i_L_E (i_D_L (c i)) * i_L_E (b_OL i).1 ∧
      (i_L_E x ∈ OE ↔ ∀ i : ι_b, i_L_E (i_D_L (c i)) ∈ OE))
    (hb_li : ∀ c : ι_b → D, ∑ i : ι_b, i_L_E (i_D_L (c i)) * i_L_E (b_OL i).1 = 0 → ∀ i, c i = 0)
    {H σ : Type} (embD : H → σ → D)
    (J : Ideal (MvPolynomial σ O))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ O.subtype (embD x) f = 0)
    (Q : MvPolynomial σ OL)
    (hQ : ∀ x : H, eval₂ (i_L_E.comp OL.subtype) (fun i => i_L_E (i_D_L (embD x i))) Q = 0) :
    Q ∈ Ideal.map (MvPolynomial.map j) J := by
  classical
  have hcf_ex : ∀ a : OL, ∃ c : ι_b → O, a = ∑ i : ι_b, j (c i) * b_OL i := fun a => by
    obtain ⟨c, hc_eq, hc_int⟩ := hb_coord a.1
    have hci : ∀ i, c i ∈ O := fun i => (hO_eq (c i)).mpr ((hc_int.mp ((hOL_eq a.1).mp a.2)) i)
    refine ⟨fun i => ⟨c i, hci i⟩, Subtype.ext (hi_L_E ?_)⟩
    rw [hc_eq, show (∑ i : ι_b, j ⟨c i, hci i⟩ * b_OL i).1 = ∑ i : ι_b, (j ⟨c i, hci i⟩).1 * (b_OL i).1 from
      map_sum OL.subtype _ _, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hj_val]
  choose cf hcf using hcf_ex
  let P_i : ι_b → MvPolynomial σ O := fun i => ∑ μ ∈ Q.support, monomial μ (cf (Q.coeff μ) i)
  have hQ_eq : Q = ∑ i : ι_b, C (b_OL i) * MvPolynomial.map j (P_i i) := by
    ext μ
    rw [coeff_sum]
    have hRHS : ∑ i : ι_b, (C (b_OL i) * MvPolynomial.map j (P_i i)).coeff μ =
        ∑ i : ι_b, j (cf (Q.coeff μ) i) * b_OL i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_C_mul, coeff_map]
      have hc : (P_i i).coeff μ = cf (Q.coeff μ) i := by
        dsimp only [P_i]; rw [coeff_sum]
        by_cases hμ : μ ∈ Q.support
        · rw [Finset.sum_eq_single μ (fun ν _ hne => by simp [coeff_monomial, hne])
            (fun hm => (hm hμ).elim), coeff_monomial, ite_eq_left rfl]
        · rw [Finset.sum_eq_zero fun ν hν => by simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]]
          have h0 : Q.coeff μ = 0 := notMem_support_iff.mp hμ
          rw [h0]
          have hsum0 := congrArg (fun u : OL => i_L_E u.1) (hcf 0).symm
          rw [show (0 : OL).1 = 0 from rfl, map_zero,
            show (∑ k : ι_b, j (cf 0 k) * b_OL k).1 = ∑ k : ι_b, (j (cf 0 k)).1 * (b_OL k).1 from
              map_sum OL.subtype _ _, map_sum] at hsum0
          have hsum0' : ∑ k : ι_b, i_L_E (i_D_L (cf 0 k).1) * i_L_E (b_OL k).1 = 0 :=
            (Finset.sum_congr rfl fun k _ => by rw [map_mul, hj_val]).symm.trans hsum0
          exact (Subtype.ext (hb_li (fun k => (cf 0 k).1) hsum0' i)).symm
      rw [hc, mul_comm]
    rw [hRHS, ← hcf (Q.coeff μ)]
  have hP_mem : ∀ i : ι_b, P_i i ∈ J := fun i => (hJ_iff _).mpr fun x => by
    have h0 := hQ x
    rw [hQ_eq, eval₂_sum] at h0
    have hsum : ∑ k : ι_b, i_L_E (i_D_L (eval₂ O.subtype (embD x) (P_i k))) * i_L_E (b_OL k).1 = 0 := by
      refine (Finset.sum_congr rfl fun k _ => ?_).trans h0
      rw [eval₂_mul, eval₂_C, eval₂_map, mul_comm]
      congr 1
      have hm : (i_L_E.comp OL.subtype).comp j = (i_L_E.comp i_D_L).comp O.subtype :=
        RingHom.ext fun a => by change i_L_E (j a).1 = _; rw [hj_val]; rfl
      rw [hm]; exact MvPolynomial.hom_eval₂ (P_i k) O.subtype (i_L_E.comp i_D_L) (embD x)
    exact hb_li (fun k => eval₂ O.subtype (embD x) (P_i k)) hsum i
  rw [hQ_eq]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hP_mem i))

/-- Factor `ξ : OL →+* k` through `red_OL : OL →+* kd`, descend `map ξ q ∈ fiber` to `J_kd`,
lift to `q₀ ∈ Ideal.map (map j) J`, and divide `q - q₀` by `π`. -/
private lemma d5_descend_mod_pi
    {E : Type} [Field E] [IsAlgClosed E]
    (OE : ValuationSubring E) (D L : Subfield E) (hDL : D ≤ L)
    (O : Subring D) (OL : Subring L) (j : O →+* OL) (hj_val : ∀ r : O, (j r).1 = Subfield.inclusion hDL r.1)
    {k : Type} [Field k] [IsAlgClosed k] (red : O →+* k) (ξ : OL →+* k) (hξ_j : ξ.comp j = red)
    (π : OL) (hξ_π : ξ π = 0)
    (kd : Subfield E) (e_ps : PowerSeries kd ≃+* OL) (he_X : e_ps PowerSeries.X = π)
    (ι_kd_k : kd →+* k)
    (hξ_fact : ξ = ι_kd_k.comp ((PowerSeries.constantCoeff (R := kd)).comp e_ps.symm.toRingHom))
    {σ : Type} [Finite σ] (J : Ideal (MvPolynomial σ O)) (hfib_prime : (Ideal.map (MvPolynomial.map red) J).IsPrime)
    (q_m : MvPolynomial σ OL)
    (hq_loc : ∀ z : σ → k, z ∈ MvPolynomial.zeroLocus k (Ideal.map (MvPolynomial.map red) J) →
      aeval z (MvPolynomial.map ξ q_m) = 0) :
    ∃ q₀ ∈ Ideal.map (MvPolynomial.map j) J, ∃ r : MvPolynomial σ OL, q_m = q₀ + C π * r := by
  classical
  let fiber : Ideal (MvPolynomial σ k) := Ideal.map (MvPolynomial.map red) J
  let red_OL : OL →+* kd := (PowerSeries.constantCoeff (R := kd)).comp e_ps.symm.toRingHom
  have hker_redOL : ∀ a : OL, red_OL a = 0 → π ∣ a := fun a ha => by
    let s := e_ps.symm a
    let s' : PowerSeries kd := PowerSeries.mk fun m0 => s.coeff (m0 + 1)
    have hs : s = PowerSeries.X * s' := by
      ext m0; cases m0 with
      | zero => simp [s, PowerSeries.coeff_zero_eq_constantCoeff]; exact ha
      | succ m0 => simp [s', PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    refine ⟨e_ps s', ?_⟩
    have := congrArg e_ps hs
    simpa only [s, RingEquiv.apply_symm_apply, map_mul, he_X] using this
  have hsurj_redOL : Function.Surjective red_OL := fun c =>
    ⟨e_ps (PowerSeries.C c), by
      change PowerSeries.constantCoeff (e_ps.symm (e_ps (PowerSeries.C c))) = c
      rw [RingEquiv.symm_apply_apply, PowerSeries.constantCoeff_C]⟩
  have hrad : MvPolynomial.map ξ q_m ∈ fiber := by
    dsimp only [fiber]
    rw [← hfib_prime.radical, ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k) _]
    exact hq_loc
  let J_kd : Ideal (MvPolynomial σ kd) := Ideal.map (MvPolynomial.map (red_OL.comp j)) J
  have hfib_eq : fiber = Ideal.map (MvPolynomial.map ι_kd_k) J_kd := by
    dsimp only [fiber, J_kd]
    rw [Ideal.map_map, show (MvPolynomial.map ι_kd_k).comp (MvPolynomial.map (red_OL.comp j)) =
      MvPolynomial.map red from RingHom.ext fun p => by
        change MvPolynomial.map ι_kd_k (MvPolynomial.map (red_OL.comp j) p) = MvPolynomial.map red p
        rw [MvPolynomial.map_map, show ι_kd_k.comp (red_OL.comp j) = red from by
          rw [← RingHom.comp_assoc, ← hξ_fact, hξ_j]]]
  have hq_kd : MvPolynomial.map red_OL q_m ∈ J_kd := by
    refine mem_ideal_of_map_mem_map ι_kd_k J_kd (MvPolynomial.map red_OL q_m) ?_
    rw [← hfib_eq, show MvPolynomial.map ι_kd_k (MvPolynomial.map red_OL q_m) = MvPolynomial.map ξ q_m by
      rw [MvPolynomial.map_map, ← hξ_fact]]
    exact hrad
  have hgen : ∀ w ∈ J_kd, ∃ q₀ ∈ Ideal.map (MvPolynomial.map j) J, MvPolynomial.map red_OL q₀ = w := fun w hw =>
    Submodule.span_induction (fun r hr => by
      rcases hr with ⟨r0, hr0, rfl⟩
      exact ⟨MvPolynomial.map j r0, Ideal.mem_map_of_mem _ hr0, MvPolynomial.map_map _ _ _⟩)
      ⟨0, Ideal.zero_mem _, map_zero _⟩
      (fun a b _ _ ⟨a₀, ha₀, ha⟩ ⟨b₀, hb₀, hb⟩ =>
        ⟨a₀ + b₀, Ideal.add_mem _ ha₀ hb₀, by rw [map_add, ha, hb]⟩)
      (fun c a _ ⟨a₀, ha₀, ha⟩ => by
        obtain ⟨c₀, hc₀⟩ := MvPolynomial.map_surjective red_OL hsurj_redOL c
        exact ⟨c₀ * a₀, Ideal.mul_mem_left _ _ ha₀, by rw [map_mul, hc₀, ha, smul_eq_mul]⟩) hw
  obtain ⟨q₀, hq₀_mem, hmap⟩ := hgen _ hq_kd
  have hq₀_zero : MvPolynomial.map red_OL (q_m - q₀) = 0 := by rw [map_sub, hmap, sub_self]
  have hdiv_coeff : ∀ μ, ∃ c : OL, (q_m - q₀).coeff μ = π * c := fun μ =>
    hker_redOL _ (by simpa [coeff_map] using congrArg (fun p => p.coeff μ) hq₀_zero)
  choose c_μ hc_μ using hdiv_coeff
  let r : MvPolynomial σ OL := ∑ μ ∈ (q_m - q₀).support, monomial μ (c_μ μ)
  have hdecomp : q_m = q₀ + C π * r := by
    have : q_m - q₀ = C π * r := by
      ext μ; rw [coeff_C_mul]
      dsimp only [r]; rw [coeff_sum]
      by_cases hμ : μ ∈ (q_m - q₀).support
      · rw [Finset.sum_eq_single μ (fun ν _ hne => by simp [coeff_monomial, hne])
          (fun hm => (hm hμ).elim), coeff_monomial, ite_eq_left rfl, ← hc_μ μ]
      · rw [Finset.sum_eq_zero fun ν hν => by simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)],
          mul_zero, notMem_support_iff.mp hμ]
    linear_combination this
  exact ⟨q₀, hq₀_mem, r, hdecomp⟩

/-- Build `q_m = bind₁ f g`, check vanishing on `zeroLocus k fiber`, descend mod `π`, and conclude. -/
private lemma d5_eval_step
    {E : Type} [Field E] [IsAlgClosed E]
    (OE : ValuationSubring E) (D L : Subfield E) (hDL : D ≤ L)
    (O : Subring D) (OL : Subring L) (hO_eq : ∀ x : D, x ∈ O ↔ x.val ∈ OE)
    (hOL_eq : ∀ x : L, x ∈ OL ↔ x.val ∈ OE)
    (j : O →+* OL) (hj_val : ∀ r : O, (j r).1 = Subfield.inclusion hDL r.1)
    {ι_b : Type} [Fintype ι_b] (b_OL : ι_b → OL)
    (hb_coord : ∀ x : L, ∃ c : ι_b → D, x.val = ∑ i : ι_b, (c i).val * (b_OL i).val.val ∧
      (x.val ∈ OE ↔ ∀ i : ι_b, (c i).val ∈ OE))
    (hb_li : ∀ c : ι_b → D, ∑ i : ι_b, (c i).val * (b_OL i).val.val = 0 → ∀ i, c i = 0)
    {k : Type} [Field k] [IsAlgClosed k] (red : O →+* k) (ξ : OL →+* k) (hξ_j : ξ.comp j = red)
    (π : OL) (hξ_π : ξ π = 0)
    (kd : Subfield E) (e_ps : PowerSeries kd ≃+* OL) (he_X : e_ps PowerSeries.X = π)
    (ι_kd_k : kd →+* k)
    (hξ_fact : ξ = ι_kd_k.comp ((PowerSeries.constantCoeff (R := kd)).comp e_ps.symm.toRingHom))
    {H : Type} [Monoid H] {n m : ℕ} (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (hJ_iff : ∀ q, q ∈ J ↔ ∀ x : H, eval₂ O.subtype (matPt (ρ x)) q = 0)
    (hfib_prime : (Ideal.map (MvPolynomial.map red) J).IsPrime)
    (y : H → Bool × Fin n × Fin n → E)
    (f : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) OL)
    (h : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) OL)
    (hfg : ∀ x : H,
      (∀ i, y x i = eval₂ (L.subtype.comp OL.subtype) (fun j0 => D.subtype (matPt (ρ x) j0)) (f i)) ∧
      (∀ i, D.subtype (matPt (ρ x) i) = eval₂ (L.subtype.comp OL.subtype) (y x) (h i)))
    (g : MvPolynomial (Bool × Fin n × Fin n) OL)
    (hg : ∀ z : Bool × Fin m × Fin m → k,
      (∀ q0 : MvPolynomial (Bool × Fin m × Fin m) OL,
        (∀ x : H, eval₂ (L.subtype.comp OL.subtype) (fun j0 => D.subtype (matPt (ρ x) j0)) q0 = 0) →
        eval₂ ξ z q0 = 0) →
      eval₂ ξ (fun i => eval₂ ξ z (f i)) g = 0) :
    ∃ h0 : MvPolynomial (Bool × Fin n × Fin n) OL, ∀ x : H,
      eval₂ (L.subtype.comp OL.subtype) (y x) g =
        (L.subtype.comp OL.subtype) π * eval₂ (L.subtype.comp OL.subtype) (y x) h0 := by
  let inclL : OL →+* E := L.subtype.comp OL.subtype
  let emb : H → Bool × Fin m × Fin m → E := fun x i => D.subtype (matPt (ρ x) i)
  let fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k) := Ideal.map (MvPolynomial.map red) J
  let q_m : MvPolynomial (Bool × Fin m × Fin m) OL := bind₁ f g
  have hq_loc : ∀ z : Bool × Fin m × Fin m → k, z ∈ MvPolynomial.zeroLocus k fiber →
      aeval z (MvPolynomial.map ξ q_m) = 0 := fun z hz => by
    have hz' : ∀ q0 : MvPolynomial (Bool × Fin m × Fin m) OL,
        (∀ x : H, eval₂ inclL (emb x) q0 = 0) → eval₂ ξ z q0 = 0 := fun q0 hq0 => by
      have hmem := mem_map_J_of_vanish_OL (Subfield.inclusion hDL) L.subtype L.subtype_injective
        OE O hO_eq OL hOL_eq j hj_val
        b_OL hb_coord hb_li (fun x => matPt (ρ x)) J hJ_iff q0 hq0
      refine Submodule.span_induction (fun r hr => ?_) (eval₂_zero _ _)
        (fun a b _ _ ha hb => by rw [eval₂_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [smul_eq_mul, eval₂_mul, ha, mul_zero]) hmem
      rcases hr with ⟨r0, hr0, rfl⟩
      rw [eval₂_map, hξ_j]
      have h0 := hz _ (Ideal.mem_map_of_mem _ hr0)
      simpa [aeval_def, eval₂_id, eval_map] using h0
    have h1 := hg z hz'
    have hbind : eval₂ ξ z (bind₁ f g) = eval₂ ξ (fun i => eval₂ ξ z (f i)) g := by
      change eval₂Hom ξ z (bind₁ f g) = eval₂Hom ξ (fun i => eval₂Hom ξ z (f i)) g
      exact MvPolynomial.eval₂Hom_bind₁ _ _ _ _
    rw [show aeval z (MvPolynomial.map ξ q_m) = eval₂ ξ z q_m by
      simp [aeval_def, eval₂_id, eval_map]]
    exact hbind.trans h1
  obtain ⟨q₀, hq₀_mem, r, hdecomp⟩ :=
    d5_descend_mod_pi OE D L hDL O OL j hj_val
      red ξ hξ_j π hξ_π kd e_ps he_X ι_kd_k hξ_fact J hfib_prime q_m hq_loc
  refine ⟨bind₁ h r, fun x => ?_⟩
  have hbindL : ∀ {σ τ : Type} (s : τ → MvPolynomial σ OL) (u : MvPolynomial τ OL) (pt0 : σ → E),
      eval₂ inclL pt0 (bind₁ s u) = eval₂ inclL (fun i => eval₂ inclL pt0 (s i)) u := fun s u pt0 => by
    change eval₂Hom inclL pt0 (bind₁ s u) = eval₂Hom inclL (fun i => eval₂Hom inclL pt0 (s i)) u
    exact MvPolynomial.eval₂Hom_bind₁ _ _ _ _
  have hq₀_x : eval₂ inclL (emb x) q₀ = 0 :=
    Submodule.span_induction (fun u hu => by
      rcases hu with ⟨u0, hu0, rfl⟩
      rw [eval₂_map, show inclL.comp j = D.subtype.comp O.subtype from RingHom.ext fun a => by
          change (j a).1.1 = a.1.1; rw [hj_val]; rfl,
        ← MvPolynomial.hom_eval₂ u0 O.subtype D.subtype (matPt (ρ x)), (hJ_iff u0).mp hu0 x, map_zero])
      (eval₂_zero _ _) (fun a b _ _ ha hb => by rw [eval₂_add, ha, hb, add_zero])
      (fun c a _ ha => by rw [smul_eq_mul, eval₂_mul, ha, mul_zero]) hq₀_mem
  have h1 : eval₂ inclL (y x) g = eval₂ inclL (emb x) q_m := by
    dsimp only [q_m]; rw [hbindL]
    congr 1; funext i; exact (hfg x).1 i
  rw [h1, hdecomp, eval₂_add, hq₀_x, zero_add, eval₂_mul, eval₂_C]
  congr 1
  rw [hbindL]; congr 1; funext i; exact (hfg x).2 i

private lemma d5_factor_xi
    {p t' : ℕ} [Fact p.Prime] {E : Type} [Field E] [CharP E p]
    (OE : ValuationSubring E) (L : Subfield E) (OL : Subring L)
    (hOL_eq : ∀ x : L, x ∈ OL ↔ x.val ∈ OE)
    {k : Type} [Field k] (red_OE : OE →+* k)
    (e_K0 : constClosure E p t' ≃+* k)
    (hred_OE_K0 : ∀ (x : constClosure E p t') (hx : x.1 ∈ OE), red_OE ⟨x.1, hx⟩ = e_K0 x)
    (ξ : OL →+* k) (hξ_def : ∀ x : OL, ξ x = red_OE ⟨x.1.1, (hOL_eq x.1).mp x.2⟩)
    (π : OL) (hξ_π : ξ π = 0)
    (kd : Subfield E) (hkd_le : kd ≤ constClosure E p t')
    (e_ps : PowerSeries kd ≃+* OL)
    (he_C : ∀ z : kd, (e_ps (PowerSeries.C z)).val.val = z.1)
    (he_X : e_ps PowerSeries.X = π) :
    ξ = (e_K0.toRingHom.comp (Subfield.inclusion hkd_le)).comp
      ((PowerSeries.constantCoeff (R := kd)).comp e_ps.symm.toRingHom) := RingHom.ext fun x => by
  let ι_kd_k : kd →+* k := e_K0.toRingHom.comp (Subfield.inclusion hkd_le)
  let s := e_ps.symm x
  let s' : PowerSeries kd := PowerSeries.mk fun m0 => s.coeff (m0 + 1)
  have hs : s = PowerSeries.C (PowerSeries.constantCoeff s) + PowerSeries.X * s' := by
    ext m0; cases m0 with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ m0 => simp [s', PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  have hx : x = e_ps (PowerSeries.C (PowerSeries.constantCoeff s)) + π * e_ps s' := by
    have := congrArg e_ps hs
    simp only [RingEquiv.apply_symm_apply, map_add, map_mul, he_X] at this
    exact (e_ps.apply_symm_apply x).symm.trans this
  rw [hx, map_add, map_mul, hξ_π, zero_mul, add_zero]
  have hc_mem : (PowerSeries.constantCoeff s).1 ∈ OE := by
    have hmem := (hOL_eq _).mp (e_ps (PowerSeries.C (PowerSeries.constantCoeff s))).2
    rwa [he_C (PowerSeries.constantCoeff s)] at hmem
  have hL : ξ (e_ps (PowerSeries.C (PowerSeries.constantCoeff s))) =
      red_OE ⟨(PowerSeries.constantCoeff s).1, hc_mem⟩ := by
    rw [hξ_def]; exact congrArg red_OE (Subtype.ext (he_C _))
  rw [hL, hred_OE_K0 ⟨(PowerSeries.constantCoeff s).1, hkd_le (PowerSeries.constantCoeff s).2⟩ hc_mem]
  change _ = ι_kd_k (PowerSeries.constantCoeff (e_ps.symm (e_ps (PowerSeries.C (PowerSeries.constantCoeff s)) +
    π * e_ps s')))
  rw [map_add, map_mul, RingEquiv.symm_apply_apply, show e_ps.symm π = PowerSeries.X from by
    rw [← he_X, RingEquiv.symm_apply_apply], map_add, map_mul, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, zero_mul, add_zero]
  rfl

/-- Final assembly step for Domino 5 factored out so the main theorem stays far below 200k hb. -/
private lemma d5_finish
    {p t' n m d : ℕ} [Fact p.Prime] (hd : 0 < d)
    {E : Type} [Field E] [IsAlgClosed E] [CharP E p]
    (OE : ValuationSubring E) (D L : Subfield E) (hDL : D ≤ L)
    (O : Subring D) (hO_eq : ∀ x : D, x ∈ O ↔ x.val ∈ OE)
    (OL : Subring L) (hOL_eq : ∀ x : L, x ∈ OL ↔ x.val ∈ OE)
    (j : O →+* OL) (hj_val : ∀ r : O, (j r).1 = Subfield.inclusion hDL r.1)
    {κ k : Type} [Field κ] [Field k] [IsAlgClosed k] [Algebra κ k]
    (resO : O →+* κ) (hkerO : ∀ x : O, resO x = 0 ↔ ¬IsUnit x)
    (red_OE : OE →+* k)
    (hred_OE_O : ∀ x : O, red_OE ⟨x.1.1, (hO_eq x.1).mp x.2⟩ = algebraMap κ k (resO x))
    (e_K0 : constClosure E p t' ≃+* k)
    (hred_OE_K0 : ∀ (x : constClosure E p t') (hx : x.1 ∈ OE), red_OE ⟨x.1, hx⟩ = e_K0 x)
    (π₀ : O) (hπ₀_irr : Irreducible π₀)
    (kd : Subfield E) (e_ps : PowerSeries kd ≃+* OL) (π : OL)
    {ι_b : Type} [Fintype ι_b] (b_OL : ι_b → OL)
    (hkd_eq : (kd : Set E) = {x : E | x ^ (p ^ (t' * d)) = x})
    (hπ_eq : π = j π₀) (hπ_irr : Irreducible π)
    (he_C : ∀ z : kd, (e_ps (PowerSeries.C z)).1.1 = z.1)
    (he_X : e_ps PowerSeries.X = π)
    (hb_coord : ∀ x : L, ∃ c : ι_b → D, x.val = ∑ i : ι_b, (c i).val * (b_OL i).1.1 ∧
      (x.val ∈ OE ↔ ∀ i : ι_b, (c i).val ∈ OE))
    (hb_li : ∀ c : ι_b → D, ∑ i : ι_b, (c i).val * (b_OL i).1.1 = 0 → ∀ i, c i = 0)
    {H : Type} [Monoid H] (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (hJ_iff : ∀ q, q ∈ J ↔ ∀ x : H, eval₂ O.subtype (matPt (ρ x)) q = 0)
    (hfib_prime : (Ideal.map (MvPolynomial.map ((algebraMap κ k).comp resO)) J).IsPrime)
    (y : H → Bool × Fin n × Fin n → E)
    (f : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) OL)
    (h : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) OL)
    (hfg : ∀ x : H,
      (∀ i, y x i = eval₂ (L.subtype.comp OL.subtype) (fun j0 => D.subtype (matPt (ρ x) j0)) (f i)) ∧
      (∀ i, D.subtype (matPt (ρ x) i) = eval₂ (L.subtype.comp OL.subtype) (y x) (h i))) :
    ∃ (π' : OL) (ξ : OL →+* k),
      (L.subtype.comp OL.subtype) π' ≠ 0 ∧ ξ π' = 0 ∧
      (∀ x : H, ∀ i, y x i = eval₂ (L.subtype.comp OL.subtype) (fun j0 => D.subtype (matPt (ρ x) j0)) (f i)) ∧
      (∀ i : Bool × Fin m × Fin m, ∃ (b : ℕ) (g : MvPolynomial (Bool × Fin n × Fin n) OL), ∀ x : H,
        (L.subtype.comp OL.subtype) π' ^ b * D.subtype (matPt (ρ x) i) = eval₂ (L.subtype.comp OL.subtype) (y x) g) ∧
      ∀ g : MvPolynomial (Bool × Fin n × Fin n) OL,
      (∀ z : Bool × Fin m × Fin m → k,
        (∀ q0 : MvPolynomial (Bool × Fin m × Fin m) OL,
          (∀ x : H, eval₂ (L.subtype.comp OL.subtype) (fun j0 => D.subtype (matPt (ρ x) j0)) q0 = 0) →
          eval₂ ξ z q0 = 0) →
        eval₂ ξ (fun i => eval₂ ξ z (f i)) g = 0) →
      ∃ h0 : MvPolynomial (Bool × Fin n × Fin n) OL, ∀ x : H,
        eval₂ (L.subtype.comp OL.subtype) (y x) g =
          (L.subtype.comp OL.subtype) π' * eval₂ (L.subtype.comp OL.subtype) (y x) h0 := by
  let inclL : OL →+* E := L.subtype.comp OL.subtype
  let red : O →+* k := (algebraMap κ k).comp resO
  let ξ : OL →+* k := red_OE.comp (inclL.codRestrict OE (fun r => (hOL_eq r.1).mp r.2))
  have hπ_ne : inclL π ≠ 0 := fun h0 => hπ_irr.ne_zero (Subtype.ext (Subtype.ext h0))
  have hξ_π : ξ π = 0 := by
    change red_OE ⟨π.1.1, (hOL_eq π.1).mp π.2⟩ = 0
    have h1 : π.1.1 = π₀.1.1 := by rw [hπ_eq]; exact congrArg Subtype.val (hj_val π₀)
    rw [show (⟨π.1.1, (hOL_eq π.1).mp π.2⟩ : OE) = ⟨π₀.1.1, (hO_eq π₀.1).mp π₀.2⟩ from Subtype.ext h1, hred_OE_O]
    rw [(hkerO π₀).mpr hπ₀_irr.not_isUnit, map_zero]
  have hkd_le : kd ≤ constClosure E p t' := fun x hx => ⟨d, hd, (Set.ext_iff.mp hkd_eq x).mp hx⟩
  let ι_kd_k : kd →+* k := e_K0.toRingHom.comp (Subfield.inclusion hkd_le)
  have hξ_fact := d5_factor_xi OE L OL hOL_eq red_OE e_K0 hred_OE_K0 ξ (fun _ => rfl) π hξ_π kd hkd_le e_ps he_C he_X
  have hξ_j : ξ.comp j = red := RingHom.ext fun r => by
    change red_OE ⟨(j r).1.1, _⟩ = algebraMap κ k (resO r)
    have h1 : (j r).1.1 = r.1.1 := congrArg Subtype.val (hj_val r)
    exact (congrArg red_OE (Subtype.ext h1)).trans (hred_OE_O r)
  exact ⟨π, ξ, hπ_ne, hξ_π, fun x i => (hfg x).1 i,
    fun i => ⟨0, h i, fun x => by rw [pow_zero, one_mul]; exact (hfg x).2 i⟩,
    fun g hg => d5_eval_step OE D L hDL O OL hO_eq hOL_eq j hj_val b_OL hb_coord hb_li
      red ξ hξ_j π hξ_π kd e_ps he_X ι_kd_k hξ_fact ρ J hJ_iff hfib_prime y f h hfg g hg⟩

end
end V4UDR

theorem Conjectures.LanglandsBridges.V4UnramifiedDominantReduction : (by
  classical
  exact
    ∀ (p n : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let I := Fin n
    let M := fun R : Type => Matrix I I R
    let Z := fun m : ℕ => Bool × Fin m × Fin m
    let pt := fun {R : Type} [Field R] {m : ℕ} (x : (Matrix (Fin m) (Fin m) R)ˣ) (i : Z m) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    ∀ (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
      (V : ValuationSubring B) (S : Set (MvPolynomial (Z n) ℤ))
      (G : Subgroup (M B)ˣ) (σ : Γ →* Equiv.Perm I),
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    let inc := fun x : B => (↑(WithVal.toVal V.valuation x) : E)
    let D := Subfield.closure (closure (Set.range fun x : F => inc (algebraMap F B x)))
    let O := OE.comap D.subtype
    let κ := IsLocalRing.ResidueField O
    let k := AlgebraicClosure κ
    let red := (algebraMap κ k).comp (IsLocalRing.residue O)
    let eqs := fun {R : Type} [Field R] (g : (M R)ˣ) =>
      ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom R) (pt g) f = 0
    let van := fun f : MvPolynomial (Z n) B => ∀ g ∈ G, MvPolynomial.eval (pt g) f = 0
    let desc := fun a : M B => (∀ i j, IsSeparable F (a i j)) ∧
      ∀ g : Γ, ∀ i j, a (σ g i) (σ g j) = g (a i j)
    let loc := closure {a : M E | ∃ b, desc b ∧ ∀ i j, a i j = inc (b i j)}
    0 < n → V.comap (algebraMap F B) = v.val →
    (∀ x, x ∈ G ↔ eqs x) →
    (∀ f h, van (f*h) → van f ∨ van h) →
    (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val - 1)^n = 0) → N = ⊥) →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    (∀ g ∈ V.inertiaSubgroup F, σ g.val = 1) →
    ∀ (H : Subgroup (M E)ˣ),
    (∀ x, x ∈ H ↔ eqs x ∧ x.val ∈ loc) →
    ∀ (m : ℕ) (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
      (J : Ideal (MvPolynomial (Z m) O))
      (R : Subgroup (Matrix (Fin m) (Fin m) k)ˣ),
    let fiber := Ideal.map (MvPolynomial.map red) J
    let emb := fun (x : H) (i : Z m) => D.subtype (pt (ρ x) i)
    0 < m →
    (∀ i : Z m, ∃ f : MvPolynomial (Z n) E,
      ∀ x : H, emb x i = MvPolynomial.eval (pt x.val) f) →
    (∀ i : Z n, ∃ f : MvPolynomial (Z m) E,
      ∀ x : H, pt x.val i = MvPolynomial.eval (emb x) f) →
    (∀ f, f ∈ J ↔ ∀ x : H, MvPolynomial.eval₂ O.subtype (pt (ρ x)) f = 0) →
    fiber.IsPrime →
    (∀ y, y ∈ R ↔ ∀ f ∈ fiber, MvPolynomial.eval (pt y) f = 0) →
    (∀ N : Subgroup R, N.Normal → (∀ x ∈ N, (x.val.val - 1)^m = 0) → N = ⊥) →
    ∃ (P : Subgroup (M E)ˣ) (sub : ∀ x : H, x.val ∈ P) (e : P ≃* P),
    (∀ z, z ∈ P ↔ eqs z) ∧
    (∀ i : Z n, ∃ b : MvPolynomial (Z n) E, ∀ z : P,
      pt (e z).val i = MvPolynomial.eval (pt z.val) b) ∧
    (∀ i : Z n, ∃ b : MvPolynomial (Z n) E, ∀ z : P,
      pt (e.symm z).val i = MvPolynomial.eval (pt z.val) b) ∧
    ∃ d : ℕ,
      let q := Nat.card κ
      let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
      let OL := OE.comap L.subtype
      let inclL := L.subtype.comp OL.subtype
      let y := fun x : H => pt (e ⟨x.val, sub x⟩).val
      0 < d ∧ ∃ (π : OL) (ξ : OL →+* k) (f : Z n → MvPolynomial (Z m) OL),
        inclL π ≠ 0 ∧ ξ π = 0 ∧
        (∀ x : H, ∀ i, y x i = MvPolynomial.eval₂ inclL (emb x) (f i)) ∧
        (∀ i : Z m, ∃ (b : ℕ) (g : MvPolynomial (Z n) OL), ∀ x : H,
          inclL π ^ b * emb x i = MvPolynomial.eval₂ inclL (y x) g) ∧
        ∀ g : MvPolynomial (Z n) OL,
        (∀ z : Z m → k,
          (∀ q : MvPolynomial (Z m) OL, (∀ x : H, MvPolynomial.eval₂ inclL (emb x) q = 0) →
            MvPolynomial.eval₂ ξ z q = 0) →
          MvPolynomial.eval₂ ξ (fun i => MvPolynomial.eval₂ ξ z (f i)) g = 0) →
        ∃ h : MvPolynomial (Z n) OL, ∀ x : H,
          MvPolynomial.eval₂ inclL (y x) g = inclL π * MvPolynomial.eval₂ inclL (y x) h) := by
  classical
  intro p n hp F _ _ _ B Γ I M Z pt v V S G σ E OE inc D O κ k red eqs van desc loc
    hn hv hg hirr hred ho hs hi H hH m ρ J R fiber emb
    hm hf_fwd hf_bwd hJ_iff hfib_prime hR_eq hR_red
  haveI : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  haveI : CharP E p := charP_of_injective_ringHom (IAN.inc V).injective p
  haveI : Finite (IsLocalRing.ResidueField v.val) := LB4.residue_finite F (ZMod p) v
  obtain ⟨P, sub, e, hP, he_poly, hf_poly, d, hd, f, h, hfg⟩ :=
    Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism
      p n F v V S G σ hn hv hg hirr hred ho hs hi H hH m ρ J R
      hm hf_fwd hf_bwd hJ_iff hfib_prime hR_eq hR_red
  obtain ⟨t', π₀, k₁_to_O, e_k₁_κ, ht'_pos, _, hO_dvr, _, hπ₀_irr, hk₁_val, he_k₁_κ, _, hOL_ext⟩ :=
    V4UMPA.complete_dvr_and_ol_ps_ext v V hv
  obtain ⟨red_OE, e_K0, _, _, hred_OE_O, _, hred_OE_K0, _, _⟩ :=
    V4UMPA.exists_red_OE_and_eK0 ht'_pos v V hv k₁_to_O e_k₁_κ hk₁_val he_k₁_κ
  letI : IsDiscreteValuationRing O := hO_dvr
  let q := Nat.card κ
  let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
  let OL := OE.comap L.subtype
  let inclL := L.subtype.comp OL.subtype
  have hDL : D ≤ L := fun _ hx => Subfield.subset_closure (Or.inl ⟨⟨_, hx⟩, rfl⟩)
  let j : O →+* OL := (Subfield.inclusion hDL).comp O.subtype |>.codRestrict OL (fun x => x.2)
  obtain ⟨kd, e_ps, π, ι_b, hι_b_fin, b_OL, hkd_eq, hπ_eq, hπ_irr, _, _, _, he_C, he_X, _, hb_coord, hb_li⟩ :=
    hOL_ext d hd
  letI : Fintype ι_b := hι_b_fin
  letI : IsAlgClosed E := IAN.closed_inc V
  obtain ⟨π, ξ, hπ_ne, hξ_π, hfy, hgb, hdom⟩ :=
    @V4UDR.d5_finish p t' n m d hp hd E _ _ _ OE D L hDL O.toSubring (fun _ => Iff.rfl) OL.toSubring (fun _ => Iff.rfl)
      j (fun _ => rfl) κ k _ _ _ _ (IsLocalRing.residue O)
      (fun x => (IsLocalRing.residue_eq_zero_iff x).trans (IsLocalRing.mem_maximalIdeal _))
      red_OE hred_OE_O e_K0 hred_OE_K0 π₀ hπ₀_irr kd e_ps π ι_b hι_b_fin b_OL
      hkd_eq hπ_eq hπ_irr he_C he_X hb_coord hb_li ↥H _ ρ J hJ_iff hfib_prime
      (fun x => pt (e ⟨x.val, sub x⟩).val) f h hfg
  exact ⟨P, sub, e, hP, he_poly, hf_poly, d, hd, π, ξ, f, hπ_ne, hξ_π, hfy, hgb, hdom⟩
