-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.RootDatumMatchC.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 f75ef29312ed34240d529e23b6d644f5493bf923fd391c4483d9f98ccba7fbb6.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.RootDatumMatchB
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.CellBridgeB

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- Full differential of `f` at the identity matrix `1` across all `2 m²` coordinates `Bool × Fin m × Fin m`. -/
def d1Full {R : Type} [CommRing R] {m : ℕ}
    (f : MvPolynomial (Bool × Fin m × Fin m) R) : (Bool × Fin m × Fin m) → R :=
  fun z => eval (matPt (1 : (Matrix (Fin m) (Fin m) R)ˣ)) (pderiv z f)

lemma d1Full_add {R : Type} [CommRing R] {m : ℕ}
    (f g : MvPolynomial (Bool × Fin m × Fin m) R) :
    d1Full (f + g) = d1Full f + d1Full g := by
  funext z; simp [d1Full, map_add]

lemma d1Full_C_mul {R : Type} [CommRing R] {m : ℕ}
    (c : R) (f : MvPolynomial (Bool × Fin m × Fin m) R) :
    d1Full (C c * f) = c • d1Full f := by
  funext z; simp [d1Full, Derivation.leibniz, pderiv_C, smul_eq_mul, map_mul, eval_C]

lemma d1Full_mul {R : Type} [CommRing R] {m : ℕ}
    (f g : MvPolynomial (Bool × Fin m × Fin m) R) :
    d1Full (f * g) = eval (matPt (1 : (Matrix (Fin m) (Fin m) R)ˣ)) f • d1Full g +
      eval (matPt (1 : (Matrix (Fin m) (Fin m) R)ˣ)) g • d1Full f := by
  funext z
  simp only [d1Full, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Pi.add_apply, Pi.smul_apply]

lemma d1Full_map {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (f : MvPolynomial (Bool × Fin m × Fin m) R) :
    d1Full (MvPolynomial.map φ f) = φ ∘ d1Full f := by
  have hpt : matPt (1 : (Matrix (Fin m) (Fin m) S)ˣ) =
      φ ∘ matPt (1 : (Matrix (Fin m) (Fin m) R)ˣ) :=
    funext fun ⟨bl, i, j⟩ => by cases bl <;> simp [matPt, Matrix.one_apply, apply_ite φ]
  funext z
  simp only [d1Full, Function.comp_apply, pderiv_map, eval_map, hpt]
  have h := MvPolynomial.hom_eval₂ (pderiv z f) (RingHom.id R) φ (matPt 1)
  rw [RingHom.comp_id] at h; exact h.symm

/-- On any matrix group `H ≤ GL_m(K)` over an algebraically closed field `K`,
`A ∈ FL.tangent H ↔ ∀ f ∈ vanIdeal H, ∑ p, A p.1 p.2 * d1Vec f p = 0`. -/
lemma mem_tangent_iff_d1Vec {K : Type} [Field K] [IsAlgClosed K] {m : ℕ}
    (H : Subgroup (Matrix (Fin m) (Fin m) K)ˣ) (A : Matrix (Fin m) (Fin m) K) :
    A ∈ FL.tangent H ↔ ∀ f ∈ vanIdeal H, ∑ p : Fin m × Fin m, A p.1 p.2 * d1Vec f p = 0 := by
  rw [← PinLines.tangent_bridge H A]
  have hjet : ∀ f : MvPolynomial (Bool × Fin m × Fin m) K,
      Orbit4.jet (Orbit4.base K m) (Orbit4.dir A) f =
        ∑ p : Fin m × Fin m, A p.1 p.2 * d1Vec f p := fun f => by
    have hjet_pd : ∀ (u v : Bool × Fin m × Fin m → K) (q : MvPolynomial (Bool × Fin m × Fin m) K),
        Orbit4.jet u v q = ∑ z : Bool × Fin m × Fin m, v z * eval u (pderiv z q) := fun u v q => by
      induction q using MvPolynomial.induction_on with
      | C c =>
        simp [Orbit4.jet]
      | add p₁ p₂ ih₁ ih₂ =>
        let ev : MvPolynomial (Bool × Fin m × Fin m) K →+* Polynomial K :=
          eval₂Hom Polynomial.C (fun j => Polynomial.C (u j) + Polynomial.X * Polynomial.C (v j))
        change (ev (p₁ + p₂)).coeff 1 = _
        rw [map_add, Polynomial.coeff_add]
        have h1 : (ev p₁).coeff 1 = ∑ z, v z * eval u (pderiv z p₁) := ih₁
        have h2 : (ev p₂).coeff 1 = ∑ z, v z * eval u (pderiv z p₂) := ih₂
        rw [h1, h2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by simp [map_add, mul_add]
      | mul_X p₁ w ih =>
        let ev : MvPolynomial (Bool × Fin m × Fin m) K →+* Polynomial K :=
          eval₂Hom Polynomial.C (fun j => Polynomial.C (u j) + Polynomial.X * Polynomial.C (v j))
        have hev0 : ∀ r, (ev r).coeff 0 = eval u r := fun r => by
          rw [Polynomial.coeff_zero_eq_eval_zero]
          have h := MvPolynomial.hom_eval₂ r Polynomial.C (Polynomial.evalRingHom 0)
            (fun j => Polynomial.C (u j) + Polynomial.X * Polynomial.C (v j))
          change Polynomial.evalRingHom 0 (ev r) = eval u r
          dsimp only [ev]; change Polynomial.evalRingHom 0 (eval₂ Polynomial.C _ r) = _
          rw [h, show (Polynomial.evalRingHom 0).comp Polynomial.C = RingHom.id K from RingHom.ext fun c => by simp]
          exact congrArg (fun g => eval g r) (funext fun j => by simp)
        change (ev (p₁ * X w)).coeff 1 = _
        rw [map_mul, show ev (X w) = Polynomial.C (u w) + Polynomial.X * Polynomial.C (v w) from eval₂_X _ _ w,
          mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
          show ev p₁ * (Polynomial.X * Polynomial.C (v w)) = (ev p₁ * Polynomial.C (v w)) * Polynomial.X by ring,
          Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, hev0 p₁,
          show (ev p₁).coeff 1 = ∑ z, v z * eval u (pderiv z p₁) from ih]
        simp only [Derivation.leibniz, pderiv_X, Pi.single_apply, map_add, mul_add,
          Finset.sum_add_distrib, Finset.mem_univ, ite_true]
        rw [Finset.sum_mul, add_comm]
        congr 1
        · rw [Finset.sum_eq_single w (fun z _ hne => by simp [hne.symm]) (fun h => (h (Finset.mem_univ w)).elim)]
          simp [mul_comm]
        · exact Finset.sum_congr rfl fun z _ => by rw [smul_eq_mul, map_mul, eval_X]; ring
    rw [hjet_pd]
    have hbase : Orbit4.base K m = matPt (1 : (Matrix (Fin m) (Fin m) K)ˣ) :=
      funext fun ⟨bl, i, j⟩ => by cases bl <;> rfl
    rw [hbase, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Fintype.sum_prod_type, Orbit4.dir, d1Vec]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change A i j * eval (matPt 1) (pderiv (true, i, j) f) +
      (-A i j) * eval (matPt 1) (pderiv (false, i, j) f) = _
    ring
  constructor
  · intro h f hf; rw [← hjet f]; exact h f hf
  · intro h f hf; rw [hjet f]; exact h f hf

/-- Nakayama's lemma for the differential submodule `I_d = span_OL {d1Vec f | f ∈ J₂_OL}`
at a smooth point `1` (where `eval 1 D_k ≠ 0` and `eval 1 jac_k ≠ 0`):
proves `I_d = span_OL {d1Vec (g_OL i)}`, `I_k = span_k {d1Vec (g_k i)}`, and `I_d` is saturated! -/
lemma nakayama_id_and_sat
    {kd OL k : Type} [Field kd] [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL] [Field k]
    {m c : ℕ} {πL : OL} (hπL : Irreducible πL)
    (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x)
    (ι_kd_OL : kd →+* OL) (ι_kd_k : kd →+* k)
    (hcomm : ∀ z : kd, red (ι_kd_OL z) = ι_kd_k z)
    (hred_surj : ∀ z : OL, ∃ a : kd, red z = ι_kd_k a)
    (J₂_OL : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL))
    (hJ₂_tf : ∀ f, C πL * f ∈ J₂_OL → f ∈ J₂_OL)
    (hunit_J₂ : ∀ q ∈ unitEqs OL m, q ∈ J₂_OL)
    (h1_J₂ : ∀ f ∈ J₂_OL, eval (matPt (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) f = 0)
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k))
    (hfiber_eq : fiber = Ideal.map (MvPolynomial.map red) J₂_OL)
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_OL : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL)
    (D_kd : MvPolynomial (Bool × Fin m × Fin m) kd)
    (hg_mem : ∀ i, g_OL i ∈ J₂_OL)
    (hD_span : ∀ h ∈ fiber, ∃ M : ℕ,
      (MvPolynomial.map ι_kd_k D_kd) ^ M * h ∈
        Ideal.span (Set.range fun i => MvPolynomial.map red (g_OL i)))
    (hD_one : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (MvPolynomial.map ι_kd_k D_kd) ≠ 0)
    (hjac_one : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
      (Matrix.of fun i j : Fin c => pderiv (cols j) (MvPolynomial.map red (g_OL i))).det ≠ 0) :
    let g_k := fun i => MvPolynomial.map red (g_OL i)
    let I_d : Submodule OL (Fin m × Fin m → OL) := Submodule.span OL (d1Vec '' (J₂_OL : Set _))
    let I_k : Submodule k (Fin m × Fin m → k) := Submodule.span k (d1Vec '' (fiber : Set _))
    I_d = Submodule.span OL (Set.range fun i => d1Vec (g_OL i)) ∧
    I_k = Submodule.span k (Set.range fun i => d1Vec (g_k i)) ∧
    (∀ x : Fin m × Fin m → OL, πL • x ∈ I_d → x ∈ I_d) := by
  classical
  intro g_k I_d I_k
  let D_OL := MvPolynomial.map ι_kd_OL D_kd
  let D_k := MvPolynomial.map ι_kd_k D_kd
  have hmap_g : ∀ i, MvPolynomial.map red (g_OL i) = g_k i := fun _ => rfl
  have hmap_D : MvPolynomial.map red D_OL = D_k := by
    dsimp only [D_OL, D_k]; rw [MvPolynomial.map_map, show red.comp ι_kd_OL = ι_kd_k from RingHom.ext hcomm]
  obtain ⟨e_res, he_res, he_res_symm⟩ := residueEquiv_of_red hπL red hred_ker ι_kd_OL ι_kd_k hcomm hred_surj
  let resKd : OL →+* kd := e_res.toRingHom.comp (residue OL)
  have hred_fac : red = ι_kd_k.comp resKd := RingHom.ext fun x => (he_res x).symm
  have hres_comp : resKd.comp ι_kd_OL = RingHom.id kd := RingHom.ext fun z => by
    change e_res (residue OL (ι_kd_OL z)) = z; rw [← he_res_symm z, e_res.apply_symm_apply]
  -- Helper: `eval 1 (map red f) = red (eval 1 f)`.
  have hev1_map : ∀ {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] (φ : R₁ →+* R₂)
      (p : MvPolynomial (Bool × Fin m × Fin m) R₁),
      eval (matPt (1 : (Matrix (Fin m) (Fin m) R₂)ˣ)) (MvPolynomial.map φ p) =
        φ (eval (matPt (1 : (Matrix (Fin m) (Fin m) R₁)ˣ)) p) := by
    intro R₁ R₂ _ _ φ p
    have hpt : matPt (1 : (Matrix (Fin m) (Fin m) R₂)ˣ) =
        φ ∘ matPt (1 : (Matrix (Fin m) (Fin m) R₁)ˣ) :=
      funext fun ⟨bl, i, j⟩ => by cases bl <;> simp [matPt, Matrix.one_apply, apply_ite φ]
    rw [eval_map, hpt]
    have h := MvPolynomial.hom_eval₂ p (RingHom.id R₁) φ (matPt 1)
    rw [RingHom.comp_id] at h; exact h.symm
  -- Step 1: Prove `J_full = S_full` by Nakayama on `J_full ⧸ S_full`!
  let J_full : Submodule OL (Bool × Fin m × Fin m → OL) := Submodule.span OL (d1Full '' (J₂_OL : Set _))
  let S_full : Submodule OL (Bool × Fin m × Fin m → OL) := Submodule.span OL (Set.range fun i => d1Full (g_OL i))
  have hS_le : S_full ≤ J_full := Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨g_OL i, hg_mem i, rfl⟩)
  have hstep : ∀ f ∈ J₂_OL, d1Full f ∈ S_full ⊔ maximalIdeal OL • J_full := fun f hf => by
    have hf_k : MvPolynomial.map red f ∈ fiber := hfiber_eq ▸ Ideal.mem_map_of_mem _ hf
    obtain ⟨M, hM⟩ := hD_span _ hf_k
    -- Contract `D_k^M * map red f ∈ Ideal.span (range g_k)` to `kd`!
    let g_kd : Fin c → MvPolynomial (Bool × Fin m × Fin m) kd := fun i => MvPolynomial.map resKd (g_OL i)
    let I_g_kd : Ideal (MvPolynomial (Bool × Fin m × Fin m) kd) := Ideal.span (Set.range g_kd)
    have hmem_map : MvPolynomial.map ι_kd_k (D_kd ^ M * MvPolynomial.map resKd f) ∈
        Ideal.map (MvPolynomial.map ι_kd_k) I_g_kd := by
      have hLHS : MvPolynomial.map ι_kd_k (D_kd ^ M * MvPolynomial.map resKd f) = D_k ^ M * MvPolynomial.map red f := by
        rw [map_mul, map_pow, MvPolynomial.map_map, ← hred_fac]
      rw [hLHS, Ideal.map_span]
      have hrange : MvPolynomial.map ι_kd_k '' Set.range g_kd = Set.range g_k := by
        ext q; simp only [Set.mem_image, Set.mem_range, g_kd, g_k]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, by rw [MvPolynomial.map_map, ← hred_fac]⟩
        · rintro ⟨i, rfl⟩; exact ⟨MvPolynomial.map resKd (g_OL i), ⟨i, rfl⟩, by rw [MvPolynomial.map_map, ← hred_fac]⟩
      rwa [hrange]
    have hmem_kd : D_kd ^ M * MvPolynomial.map resKd f ∈ I_g_kd :=
      ideal_map_contraction ι_kd_k I_g_kd _ hmem_map
    rw [Ideal.mem_span_range_iff_exists_fun] at hmem_kd
    obtain ⟨a_kd, ha_kd⟩ := hmem_kd
    let a_OL : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL := fun i => MvPolynomial.map ι_kd_OL (a_kd i)
    have hdiff_zero : MvPolynomial.map red (D_OL ^ M * f - ∑ i : Fin c, a_OL i * g_OL i) = 0 := by
      rw [hred_fac, ← MvPolynomial.map_map]
      have hres_eq : MvPolynomial.map resKd (D_OL ^ M * f - ∑ i : Fin c, a_OL i * g_OL i) = 0 := by
        simp only [D_OL, a_OL, map_sub, map_mul, map_pow, map_sum, MvPolynomial.map_map,
          hres_comp, MvPolynomial.map_id]
        exact sub_eq_zero.mpr (by simpa [smul_eq_mul, g_kd] using ha_kd.symm)
      rw [hres_eq, map_zero]
    have hdvd_c : ∀ μ, πL ∣ (D_OL ^ M * f - ∑ i : Fin c, a_OL i * g_OL i).coeff μ := fun μ =>
      (hred_ker _).mp (by
        have h1 := congrArg (fun q => q.coeff μ) hdiff_zero
        rw [coeff_map] at h1; exact h1)
    choose rμ hrμ using hdvd_c
    let r : MvPolynomial (Bool × Fin m × Fin m) OL :=
      ∑ μ ∈ (D_OL ^ M * f - ∑ i : Fin c, a_OL i * g_OL i).support, monomial μ (rμ μ)
    have heq_r : D_OL ^ M * f - ∑ i : Fin c, a_OL i * g_OL i = C πL * r := by
      ext μ; rw [coeff_C_mul]; dsimp only [r]; rw [coeff_sum]
      by_cases hμ : μ ∈ (D_OL ^ M * f - ∑ i : Fin c, a_OL i * g_OL i).support
      · rw [Finset.sum_eq_single μ (fun ν _ hne => by simp [coeff_monomial, hne])
          (fun hm => (hm hμ).elim), coeff_monomial, if_pos rfl]
        exact hrμ μ
      · rw [notMem_support_iff.mp hμ, Finset.sum_eq_zero fun ν hν => by
          simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]]; simp
    have hr_mem : r ∈ J₂_OL := hJ₂_tf r (heq_r ▸ J₂_OL.sub_mem (J₂_OL.mul_mem_left _ hf)
      (Ideal.sum_mem _ fun i _ => J₂_OL.mul_mem_left _ (hg_mem i)))
    have hd_eq : (eval (matPt (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) D_OL) ^ M • d1Full f =
        (∑ i : Fin c, eval (matPt (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) (a_OL i) • d1Full (g_OL i)) +
        πL • d1Full r := by
      have h1 := congrArg d1Full (eq_add_of_sub_eq' heq_r)
      rw [d1Full_mul, h1_J₂ f hf, zero_smul, add_zero, map_pow, d1Full_add, d1Full_C_mul] at h1
      have hsum : d1Full (∑ i : Fin c, a_OL i * g_OL i) =
          ∑ i : Fin c, eval (matPt (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) (a_OL i) • d1Full (g_OL i) := by
        induction (Finset.univ : Finset (Fin c)) using Finset.induction_on with
        | empty => funext z; simp [d1Full]
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, d1Full_add, ih, d1Full_mul, h1_J₂ _ (hg_mem i),
            zero_smul, add_zero]
      rwa [hsum] at h1
    have hu_D : IsUnit (eval (matPt (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) D_OL) := by
      by_contra hnu
      have hmem : eval (matPt 1) D_OL ∈ maximalIdeal OL := (mem_maximalIdeal _).mpr hnu
      rw [hπL.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
      have h0 : red (eval (matPt 1) D_OL) = 0 := (hred_ker _).mpr hmem
      rw [← hev1_map, hmap_D] at h0; exact hD_one h0
    let u : OLˣ := (hu_D.pow M).unit
    have hRHS_mem : (∑ i : Fin c, eval (matPt 1) (a_OL i) • d1Full (g_OL i)) + πL • d1Full r ∈
        S_full ⊔ maximalIdeal OL • J_full :=
      Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
        (Submodule.mem_sup_right (Submodule.smul_mem_smul
          (by rw [hπL.maximalIdeal_eq, Ideal.mem_span_singleton])
          (Submodule.subset_span ⟨r, hr_mem, rfl⟩)))
    have hsmul_mem := Submodule.smul_mem (S_full ⊔ maximalIdeal OL • J_full) (u⁻¹ : OLˣ).val hRHS_mem
    have heq_f : d1Full f = (u⁻¹ : OLˣ).val • ((∑ i : Fin c, eval (matPt 1) (a_OL i) • d1Full (g_OL i)) + πL • d1Full r) := by
      rw [← hd_eq, smul_smul, show (u⁻¹ : OLˣ).val * (eval (matPt 1) D_OL) ^ M = 1 by
        rw [show (eval (matPt 1) D_OL) ^ M = u.val from (hu_D.pow M).unit_spec.symm]
        exact u.inv_mul, one_smul]
    rwa [heq_f]
  have hJ_le_sup : J_full ≤ S_full ⊔ maximalIdeal OL • J_full :=
    Submodule.span_le.mpr (by rintro _ ⟨f, hf, rfl⟩; exact hstep f hf)
  have hJ_eq_S : J_full = S_full := by
    apply le_antisymm _ hS_le
    let N : Submodule OL (J_full ⧸ (S_full.comap J_full.subtype)) := ⊤
    have hN_fg : N.FG := by
      haveI : Module.Finite OL J_full := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian J_full)
      exact IsNoetherian.noetherian N
    have hN_le : N ≤ maximalIdeal OL • N := by
      rintro q _
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp (hJ_le_sup hx)
      have ht_mem : t ∈ maximalIdeal OL • J_full := ht
      have hmk : Submodule.Quotient.mk (p := S_full.comap J_full.subtype) ⟨s + t, hx⟩ =
          Submodule.Quotient.mk ⟨t, Submodule.smul_le_right ht_mem⟩ := by
        rw [Submodule.Quotient.eq]; change s + t - t ∈ S_full; simpa using hs
      have ht_in : ∀ (t : Bool × Fin m × Fin m → OL) (ht : t ∈ maximalIdeal OL • J_full),
          (Submodule.Quotient.mk (p := S_full.comap J_full.subtype) ⟨t, Submodule.smul_le_right ht⟩) ∈
            maximalIdeal OL • N := by
        intro t ht
        refine Submodule.smul_induction_on' ht
          (fun a ha y hy => ?_)
          (fun y₁ hy₁ y₂ hy₂ ih₁ ih₂ => ?_)
        · exact Submodule.smul_mem_smul ha (Submodule.mem_top : Submodule.Quotient.mk (p := S_full.comap J_full.subtype) ⟨y, hy⟩ ∈ N)
        · exact Submodule.add_mem _ ih₁ ih₂
      rw [hmk]; exact ht_in t ht_mem
    have hN_bot : N = ⊥ := by
      obtain ⟨s, hs⟩ := hN_fg
      let e_s : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
      have hgen : ∀ i : Fin s.card, ∃ a : Fin s.card → OL,
          (∀ j, a j ∈ maximalIdeal OL) ∧ (e_s i).1 = ∑ j, a j • (e_s j).1 := fun i => by
        have hi : (e_s i).1 ∈ maximalIdeal OL • N := hN_le (hs ▸ Submodule.subset_span (e_s i).2)
        rw [← hs] at hi
        refine Submodule.smul_induction_on' hi ?_ ?_
        · intro r hr y hy
          have hy' : y ∈ Submodule.span OL (Set.range fun j : Fin s.card => (e_s j).1) := by
            have hset : (s : Set _) = Set.range (fun j : Fin s.card => (e_s j).1) := by
              ext x; constructor
              · intro hx; exact ⟨e_s.symm ⟨x, Finset.mem_coe.mp hx⟩, by simp⟩
              · rintro ⟨j, rfl⟩; exact Finset.mem_coe.mpr (e_s j).2
            rwa [hset] at hy
          rw [Submodule.mem_span_range_iff_exists_fun] at hy'
          obtain ⟨c, rfl⟩ := hy'
          refine ⟨fun j => r * c j, fun j => (maximalIdeal OL).mul_mem_right _ hr, ?_⟩
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by dsimp only; rw [smul_smul]
        · intro y₁ _ y₂ _ ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩
          exact ⟨fun j => a₁ j + a₂ j, fun j => (maximalIdeal OL).add_mem (ha₁ j) (ha₂ j), by
            simp_rw [add_smul, Finset.sum_add_distrib, ← h₁, ← h₂]⟩
      choose a ha_mem ha_eq using hgen
      let A : Matrix (Fin s.card) (Fin s.card) OL := 1 - Matrix.of a
      have hA_res : A.map (residue OL) = 1 := by
        apply Matrix.ext; intro i j
        simp only [A, Matrix.map_apply, Matrix.sub_apply, Matrix.of_apply, map_sub]
        have h0 : residue OL (a i j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (ha_mem i j)
        rw [h0, sub_zero]; by_cases hij : i = j
        · subst hij; simp only [Matrix.one_apply_eq, map_one]
        · simp only [Matrix.one_apply_ne hij, map_zero]
      have hA_unit : IsUnit A.det := by
        by_contra hnu
        have hmem : A.det ∈ maximalIdeal OL := (mem_maximalIdeal _).mpr hnu
        have h0 : residue OL A.det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        have hmapA : (residue OL).mapMatrix A = A.map (residue OL) := rfl
        rw [RingHom.map_det, hmapA, hA_res, Matrix.det_one] at h0; exact one_ne_zero h0
      have heq0 : ∀ i : Fin s.card, (e_s i).1 = 0 := by
        have hmul : ∀ i : Fin s.card, ∑ j, A i j • (e_s j).1 = 0 := fun i => by
          have h1 : (e_s i).1 - ∑ j, a i j • (e_s j).1 = 0 := sub_eq_zero.mpr (ha_eq i)
          rw [← h1]
          simp only [A, Matrix.sub_apply, Matrix.of_apply, sub_smul, Finset.sum_sub_distrib,
            Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        intro i
        have hinv := Matrix.nonsing_inv_mul A hA_unit
        have hsum : ∑ l, A⁻¹ i l • (∑ j, A l j • (e_s j).1) = (e_s i).1 := by
          simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          have : ∀ j, ∑ l, A⁻¹ i l * A l j = (1 : Matrix (Fin s.card) (Fin s.card) OL) i j := fun j =>
            congrArg (fun M : Matrix _ _ OL => M i j) hinv
          simp_rw [← Finset.sum_smul, this, Matrix.one_apply, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [← hsum]; simp [hmul]
      rw [← hs, eq_bot_iff, Submodule.span_le]
      intro x hx; change x = 0; simpa using heq0 (e_s.symm ⟨x, Finset.mem_coe.mp hx⟩)
    intro x hx
    have h0 : Submodule.Quotient.mk (p := S_full.comap J_full.subtype) ⟨x, hx⟩ = 0 := by
      have : Submodule.Quotient.mk (p := S_full.comap J_full.subtype) ⟨x, hx⟩ ∈ (⊥ : Submodule OL _) :=
        hN_bot ▸ Submodule.mem_top
      exact this
    exact (Submodule.Quotient.mk_eq_zero (S_full.comap J_full.subtype)).mp h0
  -- Step 2: Prove `J_full` is saturated via the invertible `c × c` Jacobian minor!
  have hJ_sat : ∀ x : Bool × Fin m × Fin m → OL, πL • x ∈ J_full → x ∈ J_full := by
    intro x hpx
    rw [hJ_eq_S, Submodule.mem_span_range_iff_exists_fun] at hpx
    obtain ⟨a, ha⟩ := hpx
    let M_c : Matrix (Fin c) (Fin c) OL := Matrix.of fun j i => d1Full (g_OL i) (cols j)
    have hMc_unit : IsUnit M_c.det := by
      by_contra hnu
      have hmem : M_c.det ∈ maximalIdeal OL := (mem_maximalIdeal _).mpr hnu
      rw [hπL.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
      have h0 : red M_c.det = 0 := (hred_ker _).mpr hmem
      have hdet : red M_c.det = eval (matPt 1)
          (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det := by
        rw [RingHom.map_det, RingHom.map_det, ← Matrix.det_transpose]
        congr 1; ext i j
        change red (eval (matPt 1) (pderiv (cols j) (g_OL i))) = eval (matPt 1) (pderiv (cols j) (g_k i))
        rw [← hev1_map, ← pderiv_map, hmap_g i]
      rw [hdet] at h0; exact hjac_one h0
    let M_u : (Matrix (Fin c) (Fin c) OL)ˣ := (Matrix.isUnit_iff_isUnit_det M_c).mpr hMc_unit |>.unit
    have hmul_a : M_c.mulVec a = πL • (fun j => x (cols j)) := by
      funext j
      have hj := congrFun ha (cols j)
      simpa [M_c, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hj
    have ha_eq : a = πL • (M_u.inv.mulVec (fun j => x (cols j))) := by
      have := congrArg (M_u.inv.mulVec ·) hmul_a
      rw [Matrix.mulVec_mulVec, show M_u.inv * M_c = 1 from M_u.inv_val, Matrix.one_mulVec, Matrix.mulVec_smul] at this
      exact this
    let b := M_u.inv.mulVec (fun j => x (cols j))
    rw [hJ_eq_S, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨b, funext fun z => ?_⟩
    apply mul_left_cancel₀ hπL.ne_zero
    have hz := congrFun ha z
    rw [ha_eq] at hz
    rw [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_apply] at hz
    change ∑ i, πL * (b i * d1Full (g_OL i) z) = πL * x z
    rw [show πL * x z = (πL • x) z from rfl, ← hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    change πL * (b i * d1Full (g_OL i) z) = (πL * b i) * d1Full (g_OL i) z
    ring
  -- Step 3: Deduce `I_d = span {d1Vec (g_OL i)}`, `I_k = span {d1Vec (g_k i)}`, and `I_d` saturated!
  have hunit_d1 : ∀ p : Fin m × Fin m,
      (fun z : Bool × Fin m × Fin m => if z.2 = p then (1 : OL) else 0) ∈ J_full := fun p => by
    let E_p : MvPolynomial (Bool × Fin m × Fin m) OL :=
      (∑ l : Fin m, X (true, p.1, l) * X (false, l, p.2)) - C (if p.1 = p.2 then 1 else 0)
    have hEp_mem : E_p ∈ unitEqs OL m := by
      unfold unitEqs; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl ⟨p, rfl⟩
    have hEp_d : d1Full E_p = fun z => if z.2 = p then 1 else 0 := by
      have hterm : ∀ (bl : Bool) (u v : Fin m),
          d1Full E_p (bl, u, v) = if (u, v) = p then 1 else 0 := fun bl u v => by
        cases bl
        · have hpd : pderiv (false, u, v) E_p =
              ∑ l : Fin m, X (true, p.1, l) * (if (l, p.2) = (u, v) then 1 else 0) := by
            simp only [E_p, map_sub, pderiv_C, sub_zero, map_sum, Derivation.leibniz, pderiv_X,
              Pi.single_apply, smul_eq_mul, Prod.mk.injEq, Bool.false_eq_true, false_and, true_and,
              ite_false, mul_zero, zero_mul, add_zero, zero_add]
            exact Finset.sum_congr rfl fun l _ => by
              by_cases h : l = u ∧ p.2 = v <;> simp [h, eq_comm]
          rw [d1Full, hpd, map_sum]
          simp only [map_mul, eval_X, matPt, ite_true, Matrix.one_apply, mul_ite, mul_one, mul_zero,
            apply_ite (eval (matPt 1)), map_one, map_zero]
          by_cases h2 : p.2 = v
          · rw [Finset.sum_eq_single u]
            · by_cases h1 : p.1 = u
              · have hp : (u, v) = p := Prod.ext h1.symm h2.symm
                simp [h1, h2, hp]
              · have hp : (u, v) ≠ p := fun he => h1 (congrArg Prod.fst he).symm
                simp [h1, h2, hp]
            · intro l _ hne; simp [hne]
            · intro hm; exact (hm (Finset.mem_univ u)).elim
          · rw [Finset.sum_eq_zero fun l _ => by simp [h2]]
            have hp : (u, v) ≠ p := fun he => h2 (congrArg Prod.snd he).symm
            simp [hp]
        · have hpd : pderiv (true, u, v) E_p =
              ∑ l : Fin m, X (false, l, p.2) * (if (p.1, l) = (u, v) then 1 else 0) := by
            simp only [E_p, map_sub, pderiv_C, sub_zero, map_sum, Derivation.leibniz, pderiv_X,
              Pi.single_apply, smul_eq_mul, Prod.mk.injEq, Bool.true_eq_false, false_and, true_and,
              ite_false, mul_zero, zero_mul, add_zero, zero_add]
            exact Finset.sum_congr rfl fun l _ => by
              by_cases h : p.1 = u ∧ l = v <;> simp [h, eq_comm]
          rw [d1Full, hpd, map_sum]
          simp only [map_mul, eval_X, matPt, Bool.false_eq_true, ite_false, Matrix.one_apply, mul_ite,
            mul_one, mul_zero, apply_ite (eval (matPt 1)), map_one, map_zero]
          by_cases h1 : p.1 = u
          · rw [Finset.sum_eq_single v]
            · by_cases h2 : p.2 = v
              · have hp : (u, v) = p := Prod.ext h1.symm h2.symm
                simp [h1, h2, hp]
              · have hp : (u, v) ≠ p := fun he => h2 (congrArg Prod.snd he).symm
                simp [h1, h2, Ne.symm h2, hp]
            · intro l _ hne; simp [hne]
            · intro hm; exact (hm (Finset.mem_univ v)).elim
          · rw [Finset.sum_eq_zero fun l _ => by simp [h1]]
            have hp : (u, v) ≠ p := fun he => h1 (congrArg Prod.fst he).symm
            simp [hp]
      funext ⟨bl, u, v⟩; exact hterm bl u v
    rw [← hEp_d]; exact Submodule.subset_span ⟨E_p, hunit_J₂ E_p hEp_mem, rfl⟩
  let liftT : (Fin m × Fin m → OL) →ₗ[OL] (Bool × Fin m × Fin m → OL) :=
    { toFun := fun x z => if z.1 then x z.2 else 0
      map_add' := fun x y => by funext ⟨bl, p⟩; cases bl <;> simp
      map_smul' := fun c x => by funext ⟨bl, p⟩; cases bl <;> simp }
  have hmem_Id_iff : ∀ x : Fin m × Fin m → OL, x ∈ I_d ↔ liftT x ∈ J_full := fun x => by
    constructor
    · intro hx
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [map_add]; exact J_full.add_mem ha hb)
        (fun r a _ ha => by rw [map_smul]; exact J_full.smul_mem r ha) hx
      rintro _ ⟨f, hf, rfl⟩
      have heq : liftT (d1Vec f) = d1Full f - ∑ p : Fin m × Fin m,
          d1Full f (false, p.1, p.2) • (fun z : Bool × Fin m × Fin m => if z.2 = p then (1 : OL) else 0) := by
        funext ⟨bl, u, v⟩
        have hsum : (∑ p : Fin m × Fin m,
            d1Full f (false, p.1, p.2) • (fun z : Bool × Fin m × Fin m => if z.2 = p then (1 : OL) else 0)) (bl, u, v) =
            d1Full f (false, u, v) := by
          rw [Finset.sum_apply, Finset.sum_eq_single (u, v)]
          · simp
          · intro p _ hne; simp [Ne.symm hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        change (if bl then d1Vec f (u, v) else 0) = d1Full f (bl, u, v) - _
        rw [hsum]
        cases bl
        · simp
        · simp only [ite_true]; rfl
      rw [heq]
      exact J_full.sub_mem (Submodule.subset_span ⟨f, hf, rfl⟩)
        (Submodule.sum_mem _ fun p _ => J_full.smul_mem _ (hunit_d1 p))
    · intro hx
      have hproj : ∀ v ∈ J_full, (fun p : Fin m × Fin m => v (true, p.1, p.2) - v (false, p.1, p.2)) ∈ I_d := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨f, hf, rfl⟩; exact Submodule.subset_span ⟨f, hf, rfl⟩
        · change (fun _ : Fin m × Fin m => (0 : OL) - 0) ∈ I_d
          simp only [sub_self]; exact I_d.zero_mem
        · intro a b _ _ ha hb
          convert I_d.add_mem ha hb using 1; funext p; simp; ring
        · intro r a _ ha
          convert I_d.smul_mem r ha using 1; funext p; simp [smul_eq_mul]; ring
      convert hproj (liftT x) hx using 1; funext p; simp [liftT]
  have hId_eq : I_d = Submodule.span OL (Set.range fun i => d1Vec (g_OL i)) := by
    apply le_antisymm
    · intro x hx
      have h1 : liftT x ∈ S_full := hJ_eq_S ▸ (hmem_Id_iff x).mp hx
      rw [Submodule.mem_span_range_iff_exists_fun] at h1 ⊢
      obtain ⟨a, ha⟩ := h1
      refine ⟨a, funext fun p => ?_⟩
      have hT := congrFun ha (true, p.1, p.2)
      have hF := congrFun ha (false, p.1, p.2)
      simp only [liftT, LinearMap.coe_mk, AddHom.coe_mk, ite_true, Bool.false_eq_true, ite_false,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hT hF
      have : x p = x p - 0 := (sub_zero _).symm
      rw [this, ← hT, ← hF, ← Finset.sum_sub_distrib, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_sub (a i) _ _
    · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨g_OL i, hg_mem i, rfl⟩)
  have hIk_eq : I_k = Submodule.span k (Set.range fun i => d1Vec (g_k i)) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨M, hM⟩ := hD_span h hh
      rw [Ideal.mem_span_range_iff_exists_fun] at hM
      obtain ⟨a, ha⟩ := hM
      have hh1 : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) h = 0 := by
        rw [hfiber_eq] at hh
        refine Submodule.span_induction ?_ (by simp)
          (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
          (fun r x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hh
        rintro _ ⟨f, hf, rfl⟩; rw [hev1_map, h1_J₂ f hf, map_zero]
      have hg1 : ∀ i, eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (g_k i) = 0 := fun i => by
        rw [← hmap_g i, hev1_map, h1_J₂ _ (hg_mem i), map_zero]
      have hd : (eval (matPt 1) D_k) ^ M • d1Vec h =
          ∑ i : Fin c, eval (matPt 1) (a i) • d1Vec (g_k i) := by
        have h1 := congrArg d1Vec ha.symm
        rw [d1Vec_mul_of_eval_one, hh1, zero_smul, add_zero, map_pow] at h1
        have hsum : d1Vec (∑ i : Fin c, a i • g_k i) =
            ∑ i : Fin c, eval (matPt 1) (a i) • d1Vec (g_k i) := by
          have hsm : (∑ i : Fin c, a i • g_k i) = ∑ i : Fin c, a i * g_k i :=
            Finset.sum_congr rfl fun i _ => smul_eq_mul _ _
          rw [hsm]
          induction (Finset.univ : Finset (Fin c)) using Finset.induction_on with
          | empty => funext p; simp [d1Vec]
          | insert i s hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi, d1Vec_add, ih,
              d1Vec_mul_of_eval_one, hg1 i, zero_smul, add_zero]
        exact h1.trans hsum
      have hne : (eval (matPt 1) D_k) ^ M ≠ 0 := pow_ne_zero M hD_one
      have heq : d1Vec h = ((eval (matPt 1) D_k) ^ M)⁻¹ •
          ∑ i : Fin c, eval (matPt 1) (a i) • d1Vec (g_k i) := by
        rw [← hd, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    · refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨g_k i, hmap_g i ▸ (hfiber_eq ▸ Ideal.mem_map_of_mem _ (hg_mem i)), rfl⟩
  have hId_sat : ∀ x : Fin m × Fin m → OL, πL • x ∈ I_d → x ∈ I_d := fun x hpx =>
    (hmem_Id_iff x).mpr (hJ_sat (liftT x) (by rw [← map_smul]; exact (hmem_Id_iff _).mp hpx))
  exact ⟨hId_eq, hIk_eq, hId_sat⟩

/-- Maschke weight projection on `I_d`: if `I_d ≤ (Fin m × Fin m → OL)` is stable under conjugation
by `torUnit w₂ (fun a => ζ ^ (g a).val)` for all `g : Fin r₂ → ZMod N`, with `N ∈ OLˣ`, `ζ ^ N = 1`,
`ζ` of exact order `N` mod `m_OL`, and `N` separating all distinct matrix entry weights `w₂ i - w₂ j`,
then for every `f ∈ I_d` and every weight `α`, the `α`-weight component of `f` lies in `I_d`! -/
lemma maschke_weight_proj
    {OL : Type} [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    {m r₂ N : ℕ} (hN_pos : 0 < N) (hN_unit : IsUnit (N : OL))
    (ζ : OLˣ) (hζ_pow : ζ ^ N = 1)
    (hζ_res : ∀ s : ℕ, residue OL (ζ.val ^ s) = 1 ↔ N ∣ s)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hw_sep : ∀ (p q : Fin m × Fin m),
      (∀ a : Fin r₂, (N : ℤ) ∣ (w₂ p.1 a - w₂ p.2 a) - (w₂ q.1 a - w₂ q.2 a)) →
      w₂ p.1 - w₂ p.2 = w₂ q.1 - w₂ q.2)
    (I_d : Submodule OL (Fin m × Fin m → OL))
    (hstable : ∀ (g : Fin r₂ → ZMod N), ∀ f ∈ I_d,
      (fun p : Fin m × Fin m =>
        ((∏ a : Fin r₂, ζ ^ (((w₂ p.1 a - w₂ p.2 a) * (g a).val : ℤ)) : OLˣ) : OL) * f p) ∈ I_d)
    (α : Fin r₂ → ℤ) (hα : ∃ q : Fin m × Fin m, w₂ q.1 - w₂ q.2 = α)
    (f : Fin m × Fin m → OL) (hf : f ∈ I_d) :
    (fun p : Fin m × Fin m => if w₂ p.1 - w₂ p.2 = α then f p else 0) ∈ I_d := by
  haveI : NeZero N := ⟨hN_pos.ne'⟩
  -- 1D geometric sum for `ζ ^ d` over `ZMod N`: equals `N` if `N ∣ d`, else `0`!
  have hgeom : ∀ d : ℤ, ∑ c : ZMod N, ((ζ ^ (d * (c.val : ℤ)) : OLˣ) : OL) =
      if (N : ℤ) ∣ d then (N : OL) else 0 := fun d => by
    let x : OL := ((ζ ^ d : OLˣ) : OL)
    have hx_pow : ∀ c : ℕ, x ^ c = ((ζ ^ (d * (c : ℤ)) : OLˣ) : OL) := fun c => by
      change ((ζ ^ d : OLˣ) : OL) ^ c = _
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    have hxN : x ^ N = 1 := by
      rw [hx_pow, mul_comm, zpow_mul, zpow_natCast, hζ_pow, one_zpow, Units.val_one]
    have hsum_eq : ∑ c : ZMod N, ((ζ ^ (d * (c.val : ℤ)) : OLˣ) : OL) = ∑ k ∈ Finset.range N, x ^ k := by
      refine Finset.sum_bij (fun c _ => c.val)
        (fun c _ => Finset.mem_range.mpr c.val_lt)
        (fun c₁ _ c₂ _ h => ZMod.val_injective N h)
        (fun k hk => ⟨(k : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun c _ => (hx_pow c.val).symm)
    rw [hsum_eq]
    by_cases hd : (N : ℤ) ∣ d
    · rw [ite_eq_left hd]
      obtain ⟨k, rfl⟩ := hd
      have hx1 : x = 1 := by
        change ((ζ ^ ((N : ℤ) * k) : OLˣ) : OL) = 1
        rw [zpow_mul, zpow_natCast, hζ_pow, one_zpow, Units.val_one]
      simp [hx1]
    · rw [ite_eq_right hd]
      have hx_ne : x - 1 ≠ 0 := by
        intro h0
        have hx1 : x = 1 := sub_eq_zero.mp h0
        have hunit1 : ζ ^ d = 1 := Units.ext hx1
        have hnat : ζ ^ d.natAbs = 1 := by
          rcases Int.natAbs_eq d with he | he
          · rw [he, zpow_natCast] at hunit1; exact hunit1
          · rw [he, zpow_neg, zpow_natCast, inv_eq_one] at hunit1; exact hunit1
        have hdvd_n : N ∣ d.natAbs := (hζ_res d.natAbs).mp (by
          rw [show (ζ.val ^ d.natAbs : OL) = (ζ ^ d.natAbs).val from (Units.val_pow_eq_pow_val _ _).symm,
            hnat, Units.val_one, map_one])
        exact hd (Int.natCast_dvd.mpr hdvd_n)
      have hmul : (∑ k ∈ Finset.range N, x ^ k) * (x - 1) = 0 := by
        rw [geom_sum_mul, hxN, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_right hx_ne
  -- Sum `χ_α(g)⁻¹ • (g · f)` over all `g : Fin r₂ → ZMod N`!
  let S : Fin m × Fin m → OL :=
    ∑ g : Fin r₂ → ZMod N,
      ((∏ a : Fin r₂, ζ ^ (-(α a) * (g a).val) : OLˣ) : OL) •
      (fun p : Fin m × Fin m =>
        ((∏ a : Fin r₂, ζ ^ (((w₂ p.1 a - w₂ p.2 a) * (g a).val : ℤ)) : OLˣ) : OL) * f p)
  have hS_mem : S ∈ I_d := Submodule.sum_mem I_d fun g _ => I_d.smul_mem _ (hstable g f hf)
  have hS_eq : S = ((N : OL) ^ r₂) • (fun p : Fin m × Fin m => if w₂ p.1 - w₂ p.2 = α then f p else 0) := by
    funext p
    simp only [S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
    have hcoeff : ∑ g : Fin r₂ → ZMod N,
        ((∏ a : Fin r₂, ζ ^ (-(α a) * (g a).val) : OLˣ) : OL) *
        ((∏ a : Fin r₂, ζ ^ (((w₂ p.1 a - w₂ p.2 a) * (g a).val : ℤ)) : OLˣ) : OL) =
        if w₂ p.1 - w₂ p.2 = α then (N : OL) ^ r₂ else 0 := by
      have hcombine : ∀ g : Fin r₂ → ZMod N,
          ((∏ a : Fin r₂, ζ ^ (-(α a) * (g a).val) : OLˣ) : OL) *
          ((∏ a : Fin r₂, ζ ^ (((w₂ p.1 a - w₂ p.2 a) * (g a).val : ℤ)) : OLˣ) : OL) =
          ∏ a : Fin r₂, ((ζ ^ (((w₂ p.1 a - w₂ p.2 a) - α a) * (g a).val) : OLˣ) : OL) := fun g => by
        have hu : (∏ a : Fin r₂, ζ ^ (-(α a) * ((g a).val : ℤ))) *
            (∏ a : Fin r₂, ζ ^ ((w₂ p.1 a - w₂ p.2 a) * ((g a).val : ℤ))) =
            ∏ a : Fin r₂, ζ ^ (((w₂ p.1 a - w₂ p.2 a) - α a) * ((g a).val : ℤ)) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun a _ => by rw [← zpow_add]; congr 1; ring
        rw [← Units.val_mul, hu]
        exact map_prod (Units.coeHom OL) _ _
      simp_rw [hcombine]
      rw [← Fintype.prod_sum fun a (c : ZMod N) => ((ζ ^ (((w₂ p.1 a - w₂ p.2 a) - α a) * (c.val : ℤ)) : OLˣ) : OL)]
      simp_rw [hgeom]
      by_cases hpa : w₂ p.1 - w₂ p.2 = α
      · rw [ite_eq_left hpa]
        have hall : ∀ a : Fin r₂, (N : ℤ) ∣ (w₂ p.1 a - w₂ p.2 a) - α a := fun a => by
          rw [show w₂ p.1 a - w₂ p.2 a - α a = 0 from sub_eq_zero.mpr (congrFun hpa a)]; exact dvd_zero _
        simp [hall]
      · rw [ite_eq_right hpa]
        obtain ⟨q, rfl⟩ := hα
        have hnot : ¬ ∀ a : Fin r₂, (N : ℤ) ∣ (w₂ p.1 a - w₂ p.2 a) - (w₂ q.1 a - w₂ q.2 a) :=
          fun hall => hpa (hw_sep p q hall)
        push Not at hnot
        obtain ⟨a₀, ha₀⟩ := hnot
        exact Finset.prod_eq_zero (Finset.mem_univ a₀) (ite_eq_right ha₀)
    rw [hcoeff]; split_ifs <;> simp
  let uN : OLˣ := (hN_unit.pow r₂).unit
  have hres := I_d.smul_mem ((uN⁻¹ : OLˣ) : OL) hS_mem
  rw [hS_eq, smul_smul, show ((uN⁻¹ : OLˣ) : OL) * (N : OL) ^ r₂ = 1 by
    rw [← (hN_unit.pow r₂).unit_spec]; exact uN.inv_mul, one_smul] at hres
  exact hres

/-- Characteristic-free equality of root sets `Prod.fst '' D₂ = Prod.fst '' R₂_pairs`! -/
theorem same_root_weights
    {kd OL E k : Type} [Field kd] [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [Field E] [IsAlgClosed E] [Field k] [IsAlgClosed k]
    {m r₂ c N : ℕ} {πL : OL} (hπL : Irreducible πL)
    (inclL : OL →+* E) (hinclL : Function.Injective inclL)
    (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x)
    (ι_kd_OL : kd →+* OL) (ι_kd_k : kd →+* k)
    (hcomm : ∀ z : kd, red (ι_kd_OL z) = ι_kd_k z)
    (hred_surj : ∀ z : OL, ∃ a : kd, red z = ι_kd_k a)
    (hN_pos : 0 < N) (hN_unit : IsUnit (N : OL))
    (ζ : OLˣ) (hζ_pow : ζ ^ N = 1)
    (hζ_res : ∀ s : ℕ, residue OL (ζ.val ^ s) = 1 ↔ N ∣ s)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hw_sep : ∀ (p q : Fin m × Fin m),
      (∀ a : Fin r₂, (N : ℤ) ∣ (w₂ p.1 a - w₂ p.2 a) - (w₂ q.1 a - w₂ q.2 a)) →
      w₂ p.1 - w₂ p.2 = w₂ q.1 - w₂ q.2)
    (G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (R₂ : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (D₂ R₂_pairs : Finset ((Fin r₂ → ℤ) × (Fin r₂ → ℤ)))
    (hM_G : PinBundle.Model G₂' w₂ D₂)
    (hM_R : PinBundle.Model R₂ w₂ R₂_pairs)
    (J₂_OL : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL))
    (hJ₂_iff : ∀ f, f ∈ J₂_OL ↔ ∀ g ∈ G₂', eval₂ inclL (matPtL g) f = 0)
    (hJ₂_E : vanIdeal G₂' = Ideal.map (MvPolynomial.map inclL) J₂_OL)
    (hJ₂_tf : ∀ f, C πL * f ∈ J₂_OL → f ∈ J₂_OL)
    (hunit_J₂ : ∀ q ∈ unitEqs OL m, q ∈ J₂_OL)
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k))
    (hfiber_eq : fiber = Ideal.map (MvPolynomial.map red) J₂_OL)
    (hvan_R : vanIdeal R₂ = fiber)
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_OL : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL)
    (D_kd : MvPolynomial (Bool × Fin m × Fin m) kd)
    (hg_mem : ∀ i, g_OL i ∈ J₂_OL)
    (hD_span : ∀ h ∈ fiber, ∃ M : ℕ,
      (MvPolynomial.map ι_kd_k D_kd) ^ M * h ∈
        Ideal.span (Set.range fun i => MvPolynomial.map red (g_OL i)))
    (hD_one : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (MvPolynomial.map ι_kd_k D_kd) ≠ 0)
    (hjac_one : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
      (Matrix.of fun i j : Fin c => pderiv (cols j) (MvPolynomial.map red (g_OL i))).det ≠ 0) :
    D₂.image Prod.fst = R₂_pairs.image Prod.fst := by
  classical
  have h1_J₂ : ∀ f ∈ J₂_OL, eval (matPt (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) f = 0 := fun f hf => by
    apply hinclL; rw [map_zero]
    have h0 := (hJ₂_iff f).mp hf 1 G₂'.one_mem
    have hpt : matPtL (1 : (Matrix (Fin m) (Fin m) E)ˣ) = inclL ∘ matPt (1 : (Matrix (Fin m) (Fin m) OL)ˣ) :=
      funext fun ⟨bl, i, j⟩ => by cases bl <;> simp [matPtL, matPt, Matrix.one_apply, apply_ite inclL]
    rw [hpt] at h0
    have h := MvPolynomial.hom_eval₂ f (RingHom.id OL) inclL (matPt 1)
    rw [RingHom.comp_id] at h; exact h.trans h0
  obtain ⟨hId_eq, hIk_eq, hId_sat⟩ := nakayama_id_and_sat hπL red hred_ker ι_kd_OL ι_kd_k hcomm hred_surj
    J₂_OL hJ₂_tf hunit_J₂ h1_J₂ fiber hfiber_eq cols g_OL D_kd hg_mem hD_span hD_one hjac_one
  let I_d : Submodule OL (Fin m × Fin m → OL) := Submodule.span OL (d1Vec '' (J₂_OL : Set _))
  let I_k : Submodule k (Fin m × Fin m → k) := Submodule.span k (d1Vec '' (fiber : Set _))
  have hmap_g : ∀ i, MvPolynomial.map red (g_OL i) = MvPolynomial.map red (g_OL i) := fun _ => rfl
  -- `I_d` is stable under conjugation by `torUnit w₂ (ζ ^ g)`!
  have hId_stable : ∀ (g : Fin r₂ → ZMod N), ∀ v ∈ I_d,
      (fun p : Fin m × Fin m =>
        ((∏ a : Fin r₂, ζ ^ (((w₂ p.1 a - w₂ p.2 a) * (g a).val : ℤ)) : OLˣ) : OL) * v p) ∈ I_d := by
    intro g
    let t_OL : Fin r₂ → OLˣ := fun a => ζ ^ (g a).val
    let τ : Fin m → OLˣ := fun i => ∏ a : Fin r₂, t_OL a ^ w₂ i a
    let t_E : Fin r₂ → Eˣ := fun a => Units.map inclL.toMonoidHom (t_OL a)
    let act : MvPolynomial (Bool × Fin m × Fin m) OL →+* MvPolynomial (Bool × Fin m × Fin m) OL :=
      eval₂Hom C fun z => C (((τ z.2.1 * (τ z.2.2)⁻¹ : OLˣ) : OL)) * X z
    have hact_mem : ∀ f ∈ J₂_OL, act f ∈ J₂_OL := fun f hf => by
      rw [hJ₂_iff]; intro x hx
      have hx' : torUnit w₂ t_E * x * (torUnit w₂ t_E)⁻¹ ∈ G₂' := by
        obtain ⟨tg, htg, hteq⟩ := hM_G.2.2.2.2.1 t_E
        have heq : tg = torUnit w₂ t_E := Units.ext hteq
        rw [← heq]; exact G₂'.mul_mem (G₂'.mul_mem htg hx) (G₂'.inv_mem htg)
      have h0 := (hJ₂_iff f).mp hf _ hx'
      have h1 := MvPolynomial.hom_eval₂ f C (eval₂Hom inclL (matPtL x))
        (fun z => C (((τ z.2.1 * (τ z.2.2)⁻¹ : OLˣ) : OL)) * X z)
      rw [show (eval₂Hom inclL (matPtL x)).comp C = inclL from RingHom.ext fun c => by simp] at h1
      change eval₂Hom inclL (matPtL x) (act f) = 0
      rw [show act f = eval₂ C _ f from rfl, h1]
      have hpt : (fun z => eval₂Hom inclL (matPtL x) (C (((τ z.2.1 * (τ z.2.2)⁻¹ : OLˣ) : OL)) * X z)) =
          matPtL (torUnit w₂ t_E * x * (torUnit w₂ t_E)⁻¹) := by
        funext ⟨bl, i, j⟩
        have hinv_t : (torUnit w₂ t_E).inv = Matrix.diagonal fun l => ((inclL ((τ l)⁻¹ : OLˣ) : E)) := by
          have hm : (Matrix.diagonal fun l => inclL ((τ l)⁻¹ : OLˣ)) * (torUnit w₂ t_E).val = 1 := by
            change Matrix.diagonal _ * Matrix.diagonal _ = 1
            rw [Matrix.diagonal_mul_diagonal]
            apply Matrix.ext; intro u v; by_cases huv : u = v
            · subst huv; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
              have ht_eq : ((∏ a : Fin r₂, t_E a ^ w₂ u a : Eˣ) : E) = inclL (τ u).val := by
                change ((∏ a : Fin r₂, (Units.map inclL.toMonoidHom (t_OL a)) ^ w₂ u a : Eˣ) : E) =
                  ((Units.map inclL.toMonoidHom (τ u) : Eˣ) : E)
                congr 1; simp [τ, map_prod, map_zpow]
              rw [ht_eq, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
            · simp [Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]
          have hm2 := congrArg (· * (torUnit w₂ t_E).inv) hm
          simpa [Matrix.mul_assoc, (torUnit w₂ t_E).mul_inv] using hm2.symm
        have ht_eq : ∀ l, ((∏ a : Fin r₂, t_E a ^ w₂ l a : Eˣ) : E) = inclL (τ l).val := fun l => by
          change ((∏ a : Fin r₂, (Units.map inclL.toMonoidHom (t_OL a)) ^ w₂ l a : Eˣ) : E) =
            ((Units.map inclL.toMonoidHom (τ l) : Eˣ) : E)
          congr 1; simp [τ, map_prod, map_zpow]
        cases bl
        · simp only [map_mul, coe_eval₂Hom, eval₂_C, eval₂_X, matPtL, Bool.false_eq_true, ite_false]
          have hinv_p : (torUnit w₂ t_E * x * (torUnit w₂ t_E)⁻¹).inv =
              (torUnit w₂ t_E).val * x.inv * (torUnit w₂ t_E).inv := by
            change ((torUnit w₂ t_E * x * (torUnit w₂ t_E)⁻¹)⁻¹).val = _
            rw [show (torUnit w₂ t_E * x * (torUnit w₂ t_E)⁻¹)⁻¹ =
              torUnit w₂ t_E * x⁻¹ * (torUnit w₂ t_E)⁻¹ by group]; rfl
          rw [hinv_p, hinv_t]
          change _ = (Matrix.diagonal (fun l => ((∏ a : Fin r₂, t_E a ^ w₂ l a : Eˣ) : E)) * x.inv *
            Matrix.diagonal (fun l => inclL ((τ l)⁻¹ : OLˣ))) i j
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul, ht_eq i]
          simp only [Units.val_mul, map_mul]; ring
        · simp only [map_mul, coe_eval₂Hom, eval₂_C, eval₂_X, matPtL, ite_true]
          change _ = ((torUnit w₂ t_E).val * x.val * (torUnit w₂ t_E).inv) i j
          rw [hinv_t]
          change _ = (Matrix.diagonal (fun l => ((∏ a : Fin r₂, t_E a ^ w₂ l a : Eˣ) : E)) * x.val *
            Matrix.diagonal (fun l => inclL ((τ l)⁻¹ : OLˣ))) i j
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul, ht_eq i]
          simp only [Units.val_mul, map_mul]; ring
      change eval₂ inclL _ f = 0; rwa [hpt]
    have hact_d1 : ∀ f : MvPolynomial (Bool × Fin m × Fin m) OL,
        d1Vec (act f) = fun p =>
          ((∏ a : Fin r₂, ζ ^ (((w₂ p.1 a - w₂ p.2 a) * (g a).val : ℤ)) : OLˣ) : OL) * d1Vec f p := fun f => by
      have hchi : ∀ i j : Fin m,
          ((τ i * (τ j)⁻¹ : OLˣ) : OL) =
            ((∏ a : Fin r₂, ζ ^ (((w₂ i a - w₂ j a) * (g a).val : ℤ)) : OLˣ) : OL) := fun i j => by
        congr 1; simp only [τ, t_OL, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => ?_
        have h1 : (ζ ^ (g a).val) ^ w₂ i a = ζ ^ (((g a).val : ℤ) * w₂ i a) := by
          rw [← zpow_natCast ζ (g a).val, ← zpow_mul]
        have h2 : ((ζ ^ (g a).val) ^ w₂ j a)⁻¹ = ζ ^ (-(((g a).val : ℤ) * w₂ j a)) := by
          rw [← zpow_natCast ζ (g a).val, ← zpow_mul, ← zpow_neg]
        rw [h1, h2, ← zpow_add]; congr 1; ring
      have hpd : ∀ z w : Bool × Fin m × Fin m,
          eval (matPt (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) (pderiv z (act f)) =
            ((τ z.2.1 * (τ z.2.2)⁻¹ : OLˣ) : OL) *
              eval (matPt (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) (pderiv z f) := fun z _ => by
        induction f using MvPolynomial.induction_on with
        | C a => simp [act, eval₂Hom_C, pderiv_C]
        | add p q hp hq => simp only [map_add, hp, hq, mul_add]
        | mul_X p w hp =>
          have hact1 : ∀ q, eval (matPt (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) (act q) =
              eval (matPt (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) q := fun q => by
            have h := MvPolynomial.hom_eval₂ q C (eval₂Hom (RingHom.id OL) (matPt 1))
              (fun y => C (((τ y.2.1 * (τ y.2.2)⁻¹ : OLˣ) : OL)) * X y)
            rw [show (eval₂Hom (RingHom.id OL) (matPt 1)).comp C = RingHom.id OL from
              RingHom.ext fun c => by simp] at h
            change eval₂Hom (RingHom.id OL) (matPt 1) (act q) = _
            rw [show act q = eval₂ C _ q from rfl, h]
            refine congrArg (fun fn => eval fn q) (funext fun ⟨bl, u, v⟩ => ?_)
            by_cases huv : u = v
            · subst huv; cases bl <;> simp [matPt, Matrix.one_apply]
            · cases bl <;> simp [matPt, Matrix.one_apply_ne huv]
          simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hact1 p, hp]
          have hX : act (X w) = C (((τ w.2.1 * (τ w.2.2)⁻¹ : OLˣ) : OL)) * X w := eval₂Hom_X' _ _ _
          simp only [hX, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero, map_mul, eval_C,
            pderiv_X, Pi.single_apply, eval_X]
          have hX_ev : ((τ w.2.1 * (τ w.2.2)⁻¹ : OLˣ) : OL) *
              matPt (1 : (Matrix (Fin m) (Fin m) OL)ˣ) w =
              matPt (1 : (Matrix (Fin m) (Fin m) OL)ˣ) w := by
            rcases w with ⟨bl, u, v⟩; by_cases huv : u = v
            · subst huv; simp [mul_inv_cancel]
            · cases bl <;> simp [matPt, Matrix.one_apply_ne huv]
          by_cases hwz : w = z
          · subst hwz; simp only [ite_true, map_one, mul_one, eval_X, map_mul, eval_C]
            rw [show ((τ w.2.1 * (τ w.2.2)⁻¹ : OLˣ) : OL) * matPt 1 w *
                (((τ w.2.1 * (τ w.2.2)⁻¹ : OLˣ) : OL) * eval (matPt 1) (pderiv w p)) =
              (((τ w.2.1 * (τ w.2.2)⁻¹ : OLˣ) : OL) * matPt 1 w) *
                (((τ w.2.1 * (τ w.2.2)⁻¹ : OLˣ) : OL) * eval (matPt 1) (pderiv w p)) by ring, hX_ev]
            ring
          · have hzw : z ≠ w := Ne.symm hwz
            simp only [hwz, hzw, ite_false, map_zero, mul_zero, add_zero, zero_add, map_mul, eval_C]
            rw [hX_ev]; ring
      funext ⟨i, j⟩
      simp only [d1Vec, hpd (true, i, j) (true, i, j), hpd (false, i, j) (false, i, j), ← mul_sub, hchi i j]
    intro v hv
    refine Submodule.span_induction ?_ (by
        have h0 : (fun p : Fin m × Fin m =>
            ((∏ a : Fin r₂, ζ ^ (((w₂ p.1 a - w₂ p.2 a) * (g a).val : ℤ)) : OLˣ) : OL) *
              (0 : Fin m × Fin m → OL) p) = 0 := funext fun p => by simp
        rw [h0]; exact I_d.zero_mem)
      (fun a b _ _ ha hb => by
        convert I_d.add_mem ha hb using 1; funext p; simp [mul_add])
      (fun r a _ ha => by
        convert I_d.smul_mem r ha using 1; funext p; simp [smul_eq_mul]; ring) hv
    rintro _ ⟨f, hf, rfl⟩
    rw [← hact_d1 f]; exact Submodule.subset_span ⟨act f, hact_mem f hf, rfl⟩
  -- For any nonzero weight `α`, `∃ A ∈ FL.tangent G₂', A ≠ 0 ∧ weight α A ↔ ∃ B ∈ FL.tangent R₂, B ≠ 0 ∧ weight α B`!
  have hwt_iff_exists : ∀ α : Fin r₂ → ℤ, α ≠ 0 →
      (α ∈ D₂.image Prod.fst ↔ α ∈ R₂_pairs.image Prod.fst) := fun α hα_ne => by
    have hmem_G : α ∈ D₂.image Prod.fst ↔
        ∃ A : Matrix (Fin m) (Fin m) E, A ≠ 0 ∧ A ∈ FL.tangent G₂' ∧
          ∀ i j, A i j ≠ 0 → w₂ i - w₂ j = α := by
      obtain ⟨T, ht⟩ := PinLines.torus hM_G
      have hgr := PinLines.geom hM_G
      constructor
      · intro hα
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hα
        obtain ⟨⟨_, u, hu⟩, _, _⟩ := (hM_G.2.2.2.2.2.2 a b).mp hab
        obtain ⟨hn, hT, hwt⟩ := (PinLines.pin_iff ht).mp hu
        exact ⟨u, hn, hT, (PinMatrix.weight_iff T.t ht a u).mpr hwt⟩
      · rintro ⟨A, hA0, hAT, hAw⟩
        have hpos := PinLines.positive hgr hα_ne ⟨A, hAT, hA0, (PinMatrix.weight_iff T.t ht α A).mp hAw⟩
        obtain ⟨b, hb⟩ := (PinHeight.mem_root hM_G ht).mp hpos
        exact Finset.mem_image.mpr ⟨(α, b), hb, rfl⟩
    have hmem_R : α ∈ R₂_pairs.image Prod.fst ↔
        ∃ B : Matrix (Fin m) (Fin m) k, B ≠ 0 ∧ B ∈ FL.tangent R₂ ∧
          ∀ i j, B i j ≠ 0 → w₂ i - w₂ j = α := by
      obtain ⟨T, ht⟩ := PinLines.torus hM_R
      have hgr := PinLines.geom hM_R
      constructor
      · intro hα
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hα
        obtain ⟨⟨_, u, hu⟩, _, _⟩ := (hM_R.2.2.2.2.2.2 a b).mp hab
        obtain ⟨hn, hT, hwt⟩ := (PinLines.pin_iff ht).mp hu
        exact ⟨u, hn, hT, (PinMatrix.weight_iff T.t ht a u).mpr hwt⟩
      · rintro ⟨B, hB0, hBT, hBw⟩
        have hpos := PinLines.positive hgr hα_ne ⟨B, hBT, hB0, (PinMatrix.weight_iff T.t ht α B).mp hBw⟩
        obtain ⟨b, hb⟩ := (PinHeight.mem_root hM_R ht).mp hpos
        exact Finset.mem_image.mpr ⟨(α, b), hb, rfl⟩
    rw [hmem_G, hmem_R]
    by_cases hex_α : ∃ q : Fin m × Fin m, w₂ q.1 - w₂ q.2 = α
    · let ι := {p : Fin m × Fin m // w₂ p.1 - w₂ p.2 = α}
      let projα : (Fin m × Fin m → OL) →ₗ[OL] (ι → OL) :=
        { toFun := fun v p => v p.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let K_α : Submodule OL (ι → OL) := I_d.map projα
      have hK_sat : ∀ x : ι → OL, πL • x ∈ K_α → x ∈ K_α := by
        intro x ⟨v, hv, hvx⟩
        let v_α : Fin m × Fin m → OL := fun p => if w₂ p.1 - w₂ p.2 = α then v p else 0
        have hvα_mem : v_α ∈ I_d := maschke_weight_proj hN_pos hN_unit ζ hζ_pow hζ_res w₂ hw_sep
          I_d hId_stable α hex_α v hv
        let x_ext : Fin m × Fin m → OL := fun p => if h : w₂ p.1 - w₂ p.2 = α then x ⟨p, h⟩ else 0
        have heq_ext : πL • x_ext = v_α := by
          funext p; by_cases hp : w₂ p.1 - w₂ p.2 = α
          · have := congrFun hvx ⟨p, hp⟩
            simp [x_ext, v_α, projα, hp] at this ⊢; exact this.symm
          · simp [x_ext, v_α, hp]
        exact ⟨x_ext, hId_sat x_ext (heq_ext ▸ hvα_mem), funext fun ⟨p, hp⟩ => by simp [projα, x_ext, hp]⟩
      have hG_equiv : (∃ A : Matrix (Fin m) (Fin m) E, A ≠ 0 ∧ A ∈ FL.tangent G₂' ∧
            ∀ i j, A i j ≠ 0 → w₂ i - w₂ j = α) ↔
          (∃ A : ι → E, A ≠ 0 ∧ ∀ f ∈ K_α, ∑ p : ι, A p * inclL (f p) = 0) := by
        constructor
        · rintro ⟨A, hA0, hAT, hAw⟩
          refine ⟨fun p => A p.1.1 p.1.2, fun h0 => hA0 (Matrix.ext fun i j => ?_), ?_⟩
          · by_cases hij : w₂ i - w₂ j = α
            · exact congrFun h0 ⟨(i, j), hij⟩
            · exact Classical.byContradiction fun hne => hij (hAw i j hne)
          · rintro _ ⟨v, hv, rfl⟩
            have hv_sum : ∀ w ∈ I_d, ∑ p : Fin m × Fin m, A p.1 p.2 * inclL (w p) = 0 := fun w hw => by
              refine Submodule.span_induction ?_ (by simp)
                (fun a b _ _ ha hb => by simpa [map_add, mul_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) ha hb)
                (fun r a _ ha => by simpa [smul_eq_mul, map_mul, mul_left_comm, Finset.mul_sum] using congrArg (inclL r * ·) ha) hw
              rintro _ ⟨f, hf, rfl⟩
              have h0 := (mem_tangent_iff_d1Vec G₂' A).mp hAT (MvPolynomial.map inclL f)
                (hJ₂_E ▸ Ideal.mem_map_of_mem _ hf)
              rw [d1Vec_map] at h0; simpa only [Function.comp_apply] using h0
            have := hv_sum v hv
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin m × Fin m => w₂ p.1 - w₂ p.2 = α)] at this
            have h0_out : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => ¬ w₂ p.1 - w₂ p.2 = α),
                A p.1 p.2 * inclL (v p) = 0 := Finset.sum_eq_zero fun p hp => by
              have hne := (Finset.mem_filter.mp hp).2
              have hAp0 : A p.1 p.2 = 0 := Classical.byContradiction fun h => hne (hAw p.1 p.2 h)
              simp [hAp0]
            rw [h0_out, add_zero, Finset.sum_subtype (Finset.univ.filter fun p : Fin m × Fin m => w₂ p.1 - w₂ p.2 = α)
              (p := fun p : Fin m × Fin m => w₂ p.1 - w₂ p.2 = α) (fun p => by simp)] at this
            exact this
        · rintro ⟨A, hA0, hann⟩
          let A_mat : Matrix (Fin m) (Fin m) E := Matrix.of fun i j =>
            if h : w₂ i - w₂ j = α then A ⟨(i, j), h⟩ else 0
          refine ⟨A_mat, fun h0 => hA0 (funext fun ⟨⟨i, j⟩, hij⟩ => ?_), ?_, fun i j hne => ?_⟩
          · have := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) h0
            simpa [A_mat, hij] using this
          · rw [mem_tangent_iff_d1Vec]; intro f hf
            rw [hJ₂_E] at hf
            have hsub : ∀ q ∈ Ideal.map (MvPolynomial.map inclL) J₂_OL,
                eval (matPt (1 : (Matrix (Fin m) (Fin m) E)ˣ)) q = 0 ∧
                ∑ p : Fin m × Fin m, A_mat p.1 p.2 * d1Vec q p = 0 := by
              intro q hq
              refine Submodule.span_induction ?_ ⟨by simp, by simp [d1Vec]⟩
                (fun a b _ _ ha hb => ⟨by rw [map_add, ha.1, hb.1, add_zero], by
                  rw [d1Vec_add]; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha.2, hb.2, add_zero]⟩)
                (fun r a _ ha => ⟨by rw [smul_eq_mul, map_mul, ha.1, mul_zero], by
                  rw [smul_eq_mul, d1Vec_mul_of_eval_one, ha.1, zero_smul, add_zero]
                  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, ha.2, mul_zero]⟩) hq
              rintro _ ⟨g, hg, rfl⟩
              refine ⟨by rw [eval_map]; exact (hJ₂_iff g).mp hg 1 G₂'.one_mem, ?_⟩
              have h0 := hann (projα (d1Vec g)) ⟨d1Vec g, Submodule.subset_span ⟨g, hg, rfl⟩, rfl⟩
              rw [d1Vec_map]; simp only [Function.comp_apply]
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin m × Fin m => w₂ p.1 - w₂ p.2 = α)]
              have h0_out : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => ¬ w₂ p.1 - w₂ p.2 = α),
                  A_mat p.1 p.2 * inclL (d1Vec g p) = 0 :=
                Finset.sum_eq_zero fun p hp => by simp [A_mat, (Finset.mem_filter.mp hp).2]
              rw [h0_out, add_zero]
              rw [Finset.sum_subtype (Finset.univ.filter fun p : Fin m × Fin m => w₂ p.1 - w₂ p.2 = α)
                (p := fun p : Fin m × Fin m => w₂ p.1 - w₂ p.2 = α) (fun p => by simp)]
              exact (Finset.sum_congr rfl fun ⟨p, hp⟩ _ => by simp [A_mat, projα, hp]).trans h0
            exact (hsub f hf).2
          · by_contra hne_w; simp [A_mat, hne_w] at hne
      have hR_equiv : (∃ B : Matrix (Fin m) (Fin m) k, B ≠ 0 ∧ B ∈ FL.tangent R₂ ∧
            ∀ i j, B i j ≠ 0 → w₂ i - w₂ j = α) ↔
          (∃ B : ι → k, B ≠ 0 ∧ ∀ f ∈ K_α, ∑ p : ι, B p * red (f p) = 0) := by
        constructor
        · rintro ⟨B, hB0, hBT, hBw⟩
          refine ⟨fun p => B p.1.1 p.1.2, fun h0 => hB0 (Matrix.ext fun i j => ?_), ?_⟩
          · by_cases hij : w₂ i - w₂ j = α
            · exact congrFun h0 ⟨(i, j), hij⟩
            · exact Classical.byContradiction fun hne => hij (hBw i j hne)
          · rintro _ ⟨v, hv, rfl⟩
            have hv_sum : ∀ w ∈ I_d, ∑ p : Fin m × Fin m, B p.1 p.2 * red (w p) = 0 := fun w hw => by
              refine Submodule.span_induction ?_ (by simp)
                (fun a b _ _ ha hb => by simpa [map_add, mul_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) ha hb)
                (fun r a _ ha => by simpa [smul_eq_mul, map_mul, mul_left_comm, Finset.mul_sum] using congrArg (red r * ·) ha) hw
              rintro _ ⟨f, hf, rfl⟩
              have h0 := (mem_tangent_iff_d1Vec R₂ B).mp hBT (MvPolynomial.map red f)
                (hvan_R.symm ▸ (hfiber_eq ▸ Ideal.mem_map_of_mem _ hf))
              rw [d1Vec_map] at h0; simpa only [Function.comp_apply] using h0
            have := hv_sum v hv
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin m × Fin m => w₂ p.1 - w₂ p.2 = α)] at this
            have h0_out : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => ¬ w₂ p.1 - w₂ p.2 = α),
                B p.1 p.2 * red (v p) = 0 := Finset.sum_eq_zero fun p hp => by
              have hne := (Finset.mem_filter.mp hp).2
              have hBp0 : B p.1 p.2 = 0 := Classical.byContradiction fun h => hne (hBw p.1 p.2 h)
              simp [hBp0]
            rw [h0_out, add_zero, Finset.sum_subtype (Finset.univ.filter fun p : Fin m × Fin m => w₂ p.1 - w₂ p.2 = α)
              (p := fun p : Fin m × Fin m => w₂ p.1 - w₂ p.2 = α) (fun p => by simp)] at this
            exact this
        · rintro ⟨B, hB0, hann⟩
          let B_mat : Matrix (Fin m) (Fin m) k := Matrix.of fun i j =>
            if h : w₂ i - w₂ j = α then B ⟨(i, j), h⟩ else 0
          refine ⟨B_mat, fun h0 => hB0 (funext fun ⟨⟨i, j⟩, hij⟩ => ?_), ?_, fun i j hne => ?_⟩
          · have := congrArg (fun M : Matrix (Fin m) (Fin m) k => M i j) h0
            simpa [B_mat, hij] using this
          · rw [mem_tangent_iff_d1Vec]; intro f hf
            have hd_mem : d1Vec f ∈ Submodule.span k (d1Vec '' (fiber : Set _)) :=
              Submodule.subset_span ⟨f, hvan_R ▸ hf, rfl⟩
            rw [hIk_eq] at hd_mem
            refine Submodule.span_induction ?_ (by simp)
              (fun a b _ _ ha hb => by simpa [mul_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) ha hb)
              (fun r a _ ha => by simpa [smul_eq_mul, mul_left_comm, Finset.mul_sum] using congrArg (r * ·) ha) hd_mem
            rintro _ ⟨i, rfl⟩
            have hgi_mem : d1Vec (g_OL i) ∈ I_d :=
              Submodule.subset_span ⟨_, hg_mem i, rfl⟩
            have hgi_α := maschke_weight_proj hN_pos hN_unit ζ hζ_pow hζ_res w₂ hw_sep
              I_d hId_stable α hex_α _ hgi_mem
            have h0 := hann (projα _) ⟨_, hgi_α, rfl⟩
            have hsum_eq : ∑ p : Fin m × Fin m, B_mat p.1 p.2 * d1Vec (MvPolynomial.map red (g_OL i)) p =
                ∑ p : ι, B p * red (projα (fun q => if w₂ q.1 - w₂ q.2 = α then
                  d1Vec (g_OL i) q else 0) p) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin m × Fin m => w₂ p.1 - w₂ p.2 = α)]
              have h0_out : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => ¬ w₂ p.1 - w₂ p.2 = α),
                  B_mat p.1 p.2 * d1Vec (MvPolynomial.map red (g_OL i)) p = 0 :=
                Finset.sum_eq_zero fun p hp => by simp [B_mat, (Finset.mem_filter.mp hp).2]
              rw [h0_out, add_zero, d1Vec_map]
              rw [Finset.sum_subtype (Finset.univ.filter fun p : Fin m × Fin m => w₂ p.1 - w₂ p.2 = α)
                (p := fun p : Fin m × Fin m => w₂ p.1 - w₂ p.2 = α) (fun p => by simp)]
              refine Finset.sum_congr rfl fun ⟨p, hp⟩ _ => ?_
              simp [B_mat, projα, hp]
            rw [hsum_eq]; exact h0
          · by_contra hne_w; simp [B_mat, hne_w] at hne
      rw [hG_equiv, hR_equiv]
      exact sat_submodule_annih_iff hπL inclL hinclL red hred_ker K_α hK_sat
    · push Not at hex_α
      constructor
      · rintro ⟨A, hA0, _, hAw⟩; exact (hA0 (Matrix.ext fun i j =>
          Classical.byContradiction fun hne => hex_α (i, j) (hAw i j hne))).elim
      · rintro ⟨B, hB0, _, hBw⟩; exact (hB0 (Matrix.ext fun i j =>
          Classical.byContradiction fun hne => hex_α (i, j) (hBw i j hne))).elim
  ext α
  by_cases hα0 : α = 0
  · subst hα0
    constructor
    · intro h; obtain ⟨⟨a, b⟩, hab, ha⟩ := Finset.mem_image.mp h
      exact (((hM_G.2.2.2.2.2.2 a b).mp hab).1.1 ha).elim
    · intro h; obtain ⟨⟨a, b⟩, hab, ha⟩ := Finset.mem_image.mp h
      exact (((hM_R.2.2.2.2.2.2 a b).mp hab).1.1 ha).elim
  · exact hwt_iff_exists α hα0

end
end V4UMPA
