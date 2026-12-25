import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.GenericPolyNodes

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open Classical
open MvPolynomial IntermediateField Module Curve WithZero LaurentSeries

/-- Clean subring of `L'⸨X⸩` with `orderTop ≥ 0` and its constant-term ring homomorphism. -/
def laurentRegSubring (L' : Type) [Field L'] : Subring L'⸨X⸩ :=
  { carrier := {f | 0 ≤ f.orderTop}
    mul_mem' := fun {a b} ha hb => by
      change 0 ≤ (a * b).orderTop; rw [HahnSeries.orderTop_mul]; exact add_nonneg ha hb
    one_mem' := by change 0 ≤ (1 : L'⸨X⸩).orderTop; simp
    zero_mem' := by change 0 ≤ (0 : L'⸨X⸩).orderTop; simp
    neg_mem' := fun {a} ha => by change 0 ≤ (-a).orderTop; simpa using ha, add_mem' := fun {a b} ha hb => by
      change 0 ≤ (a + b).orderTop; exact le_trans (le_min ha hb) HahnSeries.min_orderTop_le_orderTop_add }

lemma lsingle_inv {L' : Type} [Field L'] (m : ℤ) :
    (HahnSeries.single m (1 : L'))⁻¹ = HahnSeries.single (-m) 1 :=
  inv_eq_of_mul_eq_one_right (by rw [HahnSeries.single_mul_single, one_mul, add_neg_cancel, HahnSeries.single_zero_one])

def laurentEvalZero (L' : Type) [Field L'] : laurentRegSubring L' →+* L' where
  toFun f := f.val.coeff 0
  map_one' := by simp
  map_zero' := by simp
  map_add' f g := by change (f.val + g.val).coeff 0 = _; simp
  map_mul' f g := by
    change (f.val * g.val).coeff 0 = f.val.coeff 0 * g.val.coeff 0
    have hps (x : laurentRegSubring L') :
        x.val = HahnSeries.ofPowerSeries ℤ L' (PowerSeries.mk fun n => x.val.coeff (n : ℤ)) := by
      ext i; by_cases hi : i < 0
      · rw [le_orderTop_iff.mp x.property i hi, HahnSeries.ofPowerSeries_apply,
          HahnSeries.embDomain_of_notMem_range]
        rintro ⟨n, hn⟩; simp at hn; omega
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
    conv_lhs => rw [hps f, hps g]
    rw [← map_mul, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, Int.ofNat_zero]

lemma div_pos_apply {L' E_L : Type} [Field L'] [Field E_L] [Algebra L' E_L] [IsFunctionField L' E_L]
    (f : E_L) (P : Place L' E_L) : (div L' f)⁺ P = max (P.ord f) 0 := by
  change max ((div L' f) P) 0 = max (P.ord f) 0; rw [Curve.div_apply]

lemma coeff_swap_mv {L' : Type} [CommRing L'] (p : MvPolynomial (Fin 2) L') (s : Fin 2 →₀ ℕ) :
    (aeval ![X 1, X 0] p).coeff s = p.coeff (Finsupp.equivFunOnFinite.symm (fun i => s (Equiv.swap 0 1 i))) := by
  let s' : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => s (Equiv.swap 0 1 i))
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum, coeff_sum]
  rw [Finset.sum_eq_single s'
    (fun m _ hne => by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hmeq : algebraMap L' (MvPolynomial (Fin 2) L') (p.coeff m) * (X 1 ^ m 0 * X 0 ^ m 1) =
          monomial (Finsupp.equivFunOnFinite.symm ![m 1, m 0]) (p.coeff m) := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        change C (p.coeff m) * (X 1 ^ m 0 * X 0 ^ m 1) = C (p.coeff m) * (X 0 ^ m 1 * X 1 ^ m 0)
        ring
      rw [hmeq, coeff_monomial, if_neg]
      intro he; apply hne; apply Finsupp.ext; intro i; fin_cases i
      · have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) he; simpa [s'] using this
      · have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) he; simpa [s'] using this)
    (fun hn => by simp [notMem_support_iff.mp hn])]
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hmeq : algebraMap L' (MvPolynomial (Fin 2) L') (p.coeff s') * (X 1 ^ s' 0 * X 0 ^ s' 1) =
      monomial s (p.coeff s') := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    have h0 : s' 0 = s 1 := by simp [s']
    have h1 : s' 1 = s 0 := by simp [s']
    rw [h0, h1]
    change C (p.coeff s') * (X 1 ^ s 1 * X 0 ^ s 0) = C (p.coeff s') * (X 0 ^ s 0 * X 1 ^ s 1)
    ring
  rw [hmeq, coeff_monomial, if_pos rfl]

lemma lorder_prod {L' ι : Type} [Field L'] (s : Finset ι) (f : ι → L'⸨X⸩)
    (hf : ∀ i ∈ s, f i ≠ 0) : (∏ i ∈ s, f i).order = ∑ i ∈ s, (f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HahnSeries.order_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      HahnSeries.order_mul (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma pval_mul {L' E_L : Type} [Field L'] [IsAlgClosed L'] [Field E_L] [Algebra L' E_L]
    [IsFunctionField L' E_L] (P : Place L' E_L) {x y : E_L} (hx : P.1 x ≤ 1) (hy : P.1 y ≤ 1) :
    P.value (x * y) = P.value x * P.value y := by
  have hxy : P.1 (x * y) ≤ 1 := by rw [P.1.map_mul]; exact mul_le_one₀ hx (WithZero.zero_le _) hy
  have hlt1 : P.1 ((x - algebraMap L' E_L (P.value x)) * y) < 1 := by
    rw [P.1.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy (WithZero.zero_le _))
      (by simpa using mem_fibre.mp (P.mem_fibre_value P.deg_eq_one hx))
  have hlt2 : P.1 (algebraMap L' E_L (P.value x) * (y - algebraMap L' E_L (P.value y))) < 1 := by
    rw [P.1.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (P.algebraMap_mem_ring _) (WithZero.zero_le _))
      (by simpa using mem_fibre.mp (P.mem_fibre_value P.deg_eq_one hy))
  have hlt : P.1 (x * y - algebraMap L' E_L (P.value x * P.value y)) < 1 := by
    rw [show x * y - algebraMap L' E_L (P.value x * P.value y) =
      (x - algebraMap L' E_L (P.value x)) * y + algebraMap L' E_L (P.value x) * (y - algebraMap L' E_L (P.value y))
      by rw [map_mul]; ring]
    exact (P.1.map_add _ _).trans_lt (max_lt hlt1 hlt2)
  have hsub : P.1 (algebraMap L' E_L (P.value (x * y) - P.value x * P.value y)) < 1 := by
    rw [map_sub, show algebraMap L' E_L (P.value (x * y)) - algebraMap L' E_L (P.value x * P.value y) =
      (x * y - algebraMap L' E_L (P.value x * P.value y)) - (x * y - algebraMap L' E_L (P.value (x * y))) by ring]
    exact (P.1.map_sub _ _).trans_lt (max_lt hlt (mem_fibre.mp (P.mem_fibre_value P.deg_eq_one hxy)))
  by_contra hne
  have := P.2.2 _ (sub_ne_zero.mpr hne)
  rw [this] at hsub; exact lt_irrefl _ hsub

lemma value_aeval_mv {L' E_L : Type} [Field L'] [IsAlgClosed L'] [Field E_L] [Algebra L' E_L]
    [IsFunctionField L' E_L] (P : Place L' E_L) {x y : E_L} (hx : P.1 x ≤ 1) (hy : P.1 y ≤ 1)
    (p : MvPolynomial (Fin 2) L') :
    P.1 (aeval ![x, y] p) ≤ 1 ∧ P.value (aeval ![x, y] p) = aeval ![P.value x, P.value y] p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨by rw [aeval_C]; exact P.algebraMap_mem_ring c, ?_⟩
    rw [aeval_C, aeval_C, P.value_algebraMap]; rfl
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact (P.1.map_add _ _).trans (max_le hp.1 hq.1), ?_⟩
    rw [map_add (aeval ![x, y]), map_add (aeval ![P.value x, P.value y]), map_add P.value, hp.2, hq.2]
  | mul_X p i hp =>
    have hxi : P.1 (aeval ![x, y] (X i : MvPolynomial (Fin 2) L')) ≤ 1 ∧ P.value (aeval ![x, y] (X i : MvPolynomial (Fin 2) L')) = aeval ![P.value x, P.value y] (X i : MvPolynomial (Fin 2) L') := by
      fin_cases i
      · exact ⟨by simpa using hx, by simp⟩
      · exact ⟨by simpa using hy, by simp⟩
    refine ⟨by rw [map_mul, P.1.map_mul]; exact mul_le_one₀ hp.1 (WithZero.zero_le _) hxi.1, ?_⟩
    rw [map_mul (aeval ![x, y]), pval_mul P hp.1 hxi.1, hp.2, hxi.2, map_mul (aeval ![P.value x, P.value y])]


lemma mu_card {L' : Type} [Field L'] [IsAlgClosed L'] [CharZero L'] (m : ℕ) (hm : 1 ≤ m) :
    (((Polynomial.X ^ m - 1 : Polynomial L').roots).toFinset).card = m := by
  have hsep : (Polynomial.X ^ m - 1 : Polynomial L').Separable :=
    Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr (by omega)) one_ne_zero
  have hdeg : (Polynomial.X ^ m - 1 : Polynomial L').natDegree = m := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one]; omega),
      Polynomial.natDegree_X_pow]
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    IsAlgClosed.card_roots_eq_natDegree, hdeg]

lemma mu_mem {L' : Type} [Field L'] [IsAlgClosed L'] [CharZero L'] (m : ℕ) (hm : 1 ≤ m) (ζ : L') :
    ζ ∈ ((Polynomial.X ^ m - 1 : Polynomial L').roots).toFinset ↔ ζ ^ m = 1 := by
  have hne : (Polynomial.X ^ m - 1 : Polynomial L') ≠ 0 := fun h0 => by
    have := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one]; omega),
      Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at this; omega
  simp [Polynomial.mem_roots hne, sub_eq_zero]
-- General finite-fiber univariate factorization (works for both (s₁, s₂, g_L) and (s₂, s₁, sw g_L))!

lemma fac_fin_gen {L' E_L : Type} [Field L'] [IsAlgClosed L'] [CharZero L']
    [Field E_L] [Algebra L' E_L] [IsFunctionField L' E_L]
    {n : ℕ} (hn4 : 4 ≤ n) {D_L : Divisor L' E_L} (hDL_deg : D_L.deg = n)
    (t₁ t₂ : E_L) (g : MvPolynomial (Fin 2) L')
    (hpt1 : poles L' t₁ = D_L) (hpt2 : poles L' t₂ = D_L) (hbir_t : L'⟮t₁, t₂⟯ = ⊤)
    (hgt_tot : ∀ s ∈ g.support, s 0 + s 1 ≤ n)
    (hgt_lead : g.coeff (Finsupp.single (1 : Fin 2) n) = 1)
    (hgt_ev : aeval ![t₁, t₂] g = 0) (c : L') :
    (mvToPolyX1 g).map (Polynomial.evalRingHom c) =
      ∏ P ∈ (div L' (t₁ - algebraMap L' E_L c))⁺.support,
        (Polynomial.X - Polynomial.C (P.value t₂)) ^ (P.ord (t₁ - algebraMap L' E_L c)).toNat := by
  have hμ_card := mu_card (L' := L')
  have hμ_mem := mu_mem (L' := L')
  have ht1_tr : Transcendental L' t₁ := fun ha => by
    have hD_ne : D_L.support.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have := hDL_deg; rw [Finsupp.support_eq_empty.mp he, map_zero] at this; omega
    obtain ⟨P, hP⟩ := hD_ne
    have := P.ord_eq_zero_of_isAlgebraic ha
    have hpo := congrArg (fun D : Divisor L' E_L => D P) hpt1
    simp [poles_apply, this] at hpo; exact Finsupp.mem_support_iff.mp hP hpo.symm
  have hfin_t1 : Module.finrank L'⟮t₁⟯ E_L = n := by
    have h := Curve.deg_poles_eq_finrank (k := L') (t := t₁)
    rw [hpt1, hDL_deg] at h; exact_mod_cast h.symm
  let z : E_L := t₁ - algebraMap L' E_L c
  have hz_ne : z ≠ 0 := sub_algebraMap_ne_zero_of_transcendental ht1_tr c
  have hz_tr : Transcendental L' z := fun ha =>
    ht1_tr (by rw [show t₁ = z + algebraMap L' E_L c by simp [z]]; exact ha.add (isAlgebraic_algebraMap c))
  have hfield_eq : L'⟮z⟯ = L'⟮t₁⟯ := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr; intro w hw; rw [Set.mem_singleton_iff.mp hw]
      exact L'⟮t₁⟯.sub_mem (IntermediateField.mem_adjoin_simple_self L' t₁) (IntermediateField.algebraMap_mem _ _)
    · apply adjoin_le_iff.mpr; intro w hw; rw [Set.mem_singleton_iff.mp hw]
      rw [show t₁ = z + algebraMap L' E_L c by simp [z]]
      exact L'⟮z⟯.add_mem (IntermediateField.mem_adjoin_simple_self L' z) (IntermediateField.algebraMap_mem _ _)
  have hfin_z : Module.finrank L'⟮z⟯ E_L = n := by rw [hfield_eq]; exact hfin_t1
  let S := (div L' z)⁺.support
  let e : Place L' E_L → ℕ := fun P => (P.ord z).toNat
  let M : ℕ := S.lcm e
  let μ (m : ℕ) : Finset L' := ((Polynomial.X ^ m - 1 : Polynomial L').roots).toFinset
  let fM : L'⸨X⸩ := HahnSeries.C c + HahnSeries.single (M : ℤ) 1
  let g_z : Polynomial L'⸨X⸩ := (mvToPolyX1 g).map (Polynomial.aeval fM).toRingHom
  have hcn_z : g_z.coeff n = 1 := by
    dsimp only [g_z, mvToPolyX1]; rw [Polynomial.coeff_map, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single (Finsupp.single (1 : Fin 2) n)
      (fun m hm hne => by
        have hle := hgt_tot m hm
        have h1ne : m 1 ≠ n := fun he => hne (Finsupp.ext fun i => by
          fin_cases i
          · change m 0 = (Finsupp.single (1 : Fin 2) n) 0
            rw [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]; omega
          · change m 1 = (Finsupp.single (1 : Fin 2) n) 1
            rw [Finsupp.single_eq_same]; exact he)
        rw [Polynomial.coeff_C_mul_X_pow, if_neg h1ne.symm])
      (fun hn => (hn (MvPolynomial.mem_support_iff.mpr (by rw [hgt_lead]; exact one_ne_zero))).elim)]
    simp [Polynomial.coeff_C_mul_X_pow, hgt_lead]
  have hle_z : g_z.natDegree ≤ n := by
    dsimp only [g_z, mvToPolyX1]
    refine (Polynomial.natDegree_map_le).trans ((Polynomial.natDegree_sum_le _ _).trans ?_)
    refine Finset.sup_le fun m hm => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hgt_tot m hm; omega)
  have hg_deg : g_z.natDegree = n :=
    le_antisymm hle_z (Polynomial.le_natDegree_of_ne_zero (by rw [hcn_z]; exact one_ne_zero))
  have hg_mon : g_z.Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg, hcn_z]
  obtain ⟨σ, hσ_spec, hgz_fac⟩ := laurent_factor_at_zero hz_ne hz_tr hfin_z hbir_t
    (by rw [hfield_eq]; exact IntermediateField.mem_adjoin_simple_self L' t₁) g_z hg_mon hg_deg
    (fun φ hφz => by
      have hφ_t1 : φ t₁ = fM := by
        rw [show t₁ = algebraMap L' E_L c + z by simp [z], map_add, φ.commutes, hφz, LaurentSeries.algebraMap_apply]
      have := congrArg φ hgt_ev
      rw [map_zero, ← eval_mvToPolyX1 g] at this
      have hpoly_ev : ∀ p : Polynomial (Polynomial L'),
          φ (p.eval₂ (Polynomial.aeval t₁).toRingHom t₂) =
            (p.map (Polynomial.aeval fM).toRingHom).eval (φ t₂) := by
        intro p; rw [Polynomial.eval_map, show φ (p.eval₂ (Polynomial.aeval t₁).toRingHom t₂) = φ.toRingHom (p.eval₂ (Polynomial.aeval t₁).toRingHom t₂) from rfl, Polynomial.hom_eval₂]
        congr 1; apply Polynomial.ringHom_ext
        · intro r; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]; exact φ.commutes r
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
          exact hφ_t1
      rw [hpoly_ev] at this; exact this)
  have hM_ne : M ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun Q hQ => by
    have hne : (div L' z)⁺ Q ≠ 0 := Finsupp.mem_support_iff.mp hQ
    have h1 : (div L' z)⁺ Q = max (Q.ord z) 0 := div_pos_apply _ _
    have hpos : 0 < Q.ord z := by
      by_contra hle; push Not at hle; exact hne (by rw [h1, max_eq_right hle])
    change (Q.ord z).toNat ≠ 0; omega
  have hreg_root (P : Place L' E_L) (hP : P ∈ S) (ζ : L') (hζ : ζ ∈ μ (e P)) :
      ∃ r : laurentRegSubring L', r.val = σ P ζ t₂ ∧ laurentEvalZero L' r = P.value t₂ := by
    have hP_pos : 0 < P.ord z := by
      have hne : (div L' z)⁺ P ≠ 0 := Finsupp.mem_support_iff.mp hP
      have h1 : (div L' z)⁺ P = max (P.ord z) 0 := by exact div_pos_apply _ _
      omega
    have hP_t1 : P.1 t₁ ≤ 1 := by
      rw [show t₁ = z + algebraMap L' E_L c by simp [z]]
      exact (P.1.map_add _ _).trans (max_le (P.valuation_le_one_iff.mpr hP_pos.le) (P.algebraMap_mem_ring c))
    have hP_t2 : P.1 t₂ ≤ 1 := by
      have h0 : (poles L' t₁) P = 0 := by simp [poles_apply, P.valuation_le_one_iff.mp hP_t1]
      rw [hpt1, ← hpt2] at h0; simp [poles_apply] at h0
      exact P.valuation_le_one_iff.mpr h0
    have hsp := hσ_spec P hP ζ hζ
    have hnn : 0 ≤ (σ P ζ t₂).orderTop := by
      by_cases h0 : σ P ζ t₂ = 0
      · simp [h0]
      · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0, hsp.2.1 t₂]
        exact_mod_cast mul_nonneg (Nat.cast_nonneg _) (P.valuation_le_one_iff.mp hP_t2)
    refine ⟨⟨σ P ζ t₂, hnn⟩, rfl, ?_⟩
    have hlt : P.1 (t₂ - algebraMap L' E_L (P.value t₂)) < 1 := mem_fibre.mp (P.mem_fibre_value P.deg_eq_one hP_t2)
    by_cases hdiff0 : t₂ - algebraMap L' E_L (P.value t₂) = 0
    · have : σ P ζ t₂ = HahnSeries.C (P.value t₂) := by
        have := congrArg (σ P ζ) (sub_eq_zero.mp hdiff0)
        rwa [(σ P ζ).commutes, LaurentSeries.algebraMap_apply] at this
      change (σ P ζ t₂).coeff 0 = P.value t₂; rw [this]; simp
    · have hord_pos : 0 < P.ord (t₂ - algebraMap L' E_L (P.value t₂)) := (P.valuation_lt_one_iff hdiff0).mp hlt
      have hkP_pos : 1 ≤ M / e P := by
        have hm : (M / e P) * e P = M := Nat.div_mul_cancel (Finset.dvd_lcm hP)
        by_contra h0
        rw [Nat.lt_one_iff.mp (not_le.mp h0), zero_mul] at hm; exact hM_ne hm.symm
      have hpos_ord : (0 : ℤ) < (σ P ζ (t₂ - algebraMap L' E_L (P.value t₂))).order := by
        rw [hsp.2.1]; exact mul_pos (by exact_mod_cast hkP_pos) hord_pos
      have h0c : (σ P ζ (t₂ - algebraMap L' E_L (P.value t₂))).coeff 0 = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order hpos_ord
      rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero] at h0c
      change (σ P ζ t₂).coeff 0 = P.value t₂
      rw [h0c]; rw [congrArg (fun s : L'⸨X⸩ => s.coeff 0) ((σ P ζ).commutes (P.value t₂))]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_same]
  choose regR hregR_val hregR_ev using fun P : S => fun ζ : μ (e P.val) =>
    hreg_root P.val P.property ζ.val ζ.property
  have hfM_reg : fM ∈ laurentRegSubring L' :=
    (laurentRegSubring L').add_mem
      (by change (0 : WithTop ℤ) ≤ (HahnSeries.C c).orderTop; by_cases hc : c = 0 <;> simp [hc, HahnSeries.C_apply, HahnSeries.orderTop_single])
      (by change (0 : WithTop ℤ) ≤ (HahnSeries.single (M : ℤ) 1).orderTop; rw [HahnSeries.orderTop_single one_ne_zero]; exact_mod_cast (Nat.pos_of_ne_zero hM_ne).le)
  let Creg : L' →+* laurentRegSubring L' :=
    { toFun := fun r => ⟨HahnSeries.C r, by change (0 : WithTop ℤ) ≤ (HahnSeries.C r).orderTop; by_cases hr : r = 0 <;> simp [hr, HahnSeries.C_apply, HahnSeries.orderTop_single]⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  let evReg : Polynomial L' →+* laurentRegSubring L' := Polynomial.eval₂RingHom Creg ⟨fM, hfM_reg⟩
  let g_reg : Polynomial (laurentRegSubring L') := (mvToPolyX1 g).map evReg
  have hreg_eq : g_reg = ∏ P : S, ∏ ζ : μ (e P.val), (Polynomial.X - Polynomial.C (regR P ζ)) := by
    apply Polynomial.map_injective (laurentRegSubring L').subtype Subtype.val_injective
    rw [Polynomial.map_map, show (laurentRegSubring L').subtype.comp evReg =
      (Polynomial.aeval fM).toRingHom by
        apply Polynomial.ringHom_ext
        · intro r; simp [evReg, Creg, LaurentSeries.algebraMap_apply]
        · simp [evReg]]
    change g_z = _
    rw [hgz_fac, Polynomial.map_prod, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [Polynomial.map_prod, ← Finset.prod_coe_sort (μ (e P.val))]
    refine Finset.prod_congr rfl fun ζ _ => by simp [hregR_val]
  have hmap0 := congrArg (Polynomial.map (laurentEvalZero L')) hreg_eq
  have hfM_c0 : laurentEvalZero L' ⟨fM, hfM_reg⟩ = c := by
    change (HahnSeries.C c + HahnSeries.single (M : ℤ) 1).coeff 0 = c
    simp [HahnSeries.coeff_single_of_ne (by omega : (0 : ℤ) ≠ (M : ℤ))]
  have hlhs : g_reg.map (laurentEvalZero L') = (mvToPolyX1 g).map (Polynomial.evalRingHom c) := by
    dsimp only [g_reg]; rw [Polynomial.map_map]; congr 1
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply]
      change laurentEvalZero L' (Polynomial.eval₂ Creg ⟨fM, hfM_reg⟩ (Polynomial.C r)) =
        Polynomial.eval c (Polynomial.C r)
      rw [Polynomial.eval₂_C, Polynomial.eval_C]
      change (HahnSeries.C r).coeff 0 = r
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_same]
    · rw [RingHom.comp_apply]
      change laurentEvalZero L' (Polynomial.eval₂ Creg ⟨fM, hfM_reg⟩ Polynomial.X) =
        Polynomial.eval c Polynomial.X
      rw [Polynomial.eval₂_X, Polynomial.eval_X]
      exact hfM_c0
  rw [hlhs, Polynomial.map_prod] at hmap0
  rw [hmap0, ← Finset.prod_coe_sort S]
  refine Finset.prod_congr rfl fun P _ => ?_
  have heP : 1 ≤ e P.val := by
    have hne : (div L' z)⁺ P.val ≠ 0 := Finsupp.mem_support_iff.mp P.property
    have h1 : (div L' z)⁺ P.val = max (P.val.ord z) 0 := div_pos_apply _ _
    have hpos : 0 < P.val.ord z := by
      by_contra hle; push Not at hle; exact hne (by rw [h1, max_eq_right hle])
    change 1 ≤ (P.val.ord z).toNat; omega
  rw [Polynomial.map_prod]; simp_rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hregR_ev]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hμ_card (e P.val) heP]

lemma inf_facts_aux {L' E_L : Type} [Field L'] [IsAlgClosed L'] [CharZero L']
    [Field E_L] [Algebra L' E_L] [IsFunctionField L' E_L]
    {n : ℕ} (hn4 : 4 ≤ n) {D_L : Divisor L' E_L} (hDL_deg : D_L.deg = n)
    {s₁ s₂ : E_L} (hp1 : poles L' s₁ = D_L) (hp2 : poles L' s₂ = D_L)
    (hdist_ratios : ∀ P ∈ D_L.support, ∀ Q ∈ D_L.support, P ≠ Q → P.value (s₂ / s₁) ≠ Q.value (s₂ / s₁))
    (hsub_ord : ∀ P ∈ D_L.support, P.ord (s₂ - algebraMap L' E_L (P.value (s₂ / s₁)) * s₁) = -(D_L P - 1))
    (hbir : L'⟮s₁, s₂⟯ = ⊤) (g_L : MvPolynomial (Fin 2) L')
    (hg_lead : g_L.coeff (Finsupp.single (1 : Fin 2) n) ≠ 0)
    (hs1_ne : s₁ ≠ 0) (hs1_tr : Transcendental L' s₁) (hfin1 : Module.finrank L'⟮s₁⟯ E_L = n)
    (hDL_pos : ∀ P ∈ D_L.support, 1 ≤ D_L P)
    (hDL_ord1 : ∀ P ∈ D_L.support, P.ord s₁ = -D_L P)
    (hDL_ord2 : ∀ P ∈ D_L.support, P.ord s₂ = -D_L P)
    (hDL_r_ne : ∀ P ∈ D_L.support, P.value (s₂ / s₁) ≠ 0)
    (hgm_tot : ∀ s ∈ (C (g_L.coeff (Finsupp.single (1 : Fin 2) n))⁻¹ * g_L).support, s 0 + s 1 ≤ n)
    (hgm_ev : aeval ![s₁, s₂] (C (g_L.coeff (Finsupp.single (1 : Fin 2) n))⁻¹ * g_L) = 0)
    (hpoly_mon_deg : ∀ f : L'⸨X⸩,
      let q : Polynomial L'⸨X⸩ := (mvToPolyX1 (C (g_L.coeff (Finsupp.single (1 : Fin 2) n))⁻¹ * g_L)).map (Polynomial.aeval f).toRingHom
      q.Monic ∧ q.natDegree = n) :
    g_L.coeff (Finsupp.single (0 : Fin 2) n) ≠ 0 ∧
      ∀ Q ∈ D_L.support, Q.ord (aeval ![s₁, s₂] (pderiv 1 g_L)) = -(n - 2 : ℤ) * D_L Q - 1 := by
  let d₀ : L' := g_L.coeff (Finsupp.single (1 : Fin 2) n)
  let g_mon : MvPolynomial (Fin 2) L' := C d₀⁻¹ * g_L
  have hμ_card := mu_card (L' := L')
  have hμ_mem := mu_mem (L' := L')
  let z : E_L := s₁⁻¹
  have hz_ne : z ≠ 0 := inv_ne_zero hs1_ne
  have hz_tr : Transcendental L' z := fun ha =>
    hs1_tr (by rw [show s₁ = z⁻¹ by simp [z]]; exact ha.inv)
  have hfield_eq : L'⟮z⟯ = L'⟮s₁⟯ := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr; intro w hw; rw [Set.mem_singleton_iff.mp hw]
      exact L'⟮s₁⟯.inv_mem (IntermediateField.mem_adjoin_simple_self L' s₁)
    · apply adjoin_le_iff.mpr; intro w hw; rw [Set.mem_singleton_iff.mp hw]
      rw [show s₁ = z⁻¹ by simp [z]]; exact L'⟮z⟯.inv_mem (IntermediateField.mem_adjoin_simple_self L' z)
  have hfin_z : Module.finrank L'⟮z⟯ E_L = n := by rw [hfield_eq]; exact hfin1
  have hdiv_z : (div L' z)⁺ = D_L := by
    ext P; have h1 : (div L' z)⁺ P = max (P.ord z) 0 := by exact div_pos_apply _ _
    have h2 : P.ord z = -P.ord s₁ := by change P.1.ord s₁⁻¹ = _; rw [P.1.ord_inv]
    have h3 : (poles L' s₁) P = max (-P.ord s₁) 0 := by simp [poles_apply]
    rw [h1, h2, ← h3, hp1]
  let S := (div L' z)⁺.support
  let e : Place L' E_L → ℕ := fun P => (P.ord z).toNat
  let M : ℕ := S.lcm e
  let μ (m : ℕ) : Finset L' := ((Polynomial.X ^ m - 1 : Polynomial L').roots).toFinset
  let fInf : L'⸨X⸩ := HahnSeries.single (-(M : ℤ)) 1
  let g_z : Polynomial L'⸨X⸩ := (mvToPolyX1 g_mon).map (Polynomial.aeval fInf).toRingHom
  have ⟨hg_mon, hg_deg⟩ := hpoly_mon_deg fInf
  obtain ⟨σ, hσ_spec, hgz_fac⟩ := laurent_factor_at_zero hz_ne hz_tr hfin_z hbir
    (by rw [hfield_eq]; exact IntermediateField.mem_adjoin_simple_self L' s₁) g_z hg_mon hg_deg
    (fun φ hφz => by
      have hφ_s1 : φ s₁ = fInf := by
        rw [show s₁ = z⁻¹ by simp [z], map_inv₀, hφz, lsingle_inv]
      have := congrArg φ hgm_ev
      rw [map_zero, ← eval_mvToPolyX1 g_mon] at this
      have hpoly_ev : ∀ p : Polynomial (Polynomial L'),
          φ (p.eval₂ (Polynomial.aeval s₁).toRingHom s₂) =
            (p.map (Polynomial.aeval fInf).toRingHom).eval (φ s₂) := by
        intro p; rw [Polynomial.eval_map, show φ (p.eval₂ (Polynomial.aeval s₁).toRingHom s₂) = φ.toRingHom (p.eval₂ (Polynomial.aeval s₁).toRingHom s₂) from rfl, Polynomial.hom_eval₂]
        congr 1; apply Polynomial.ringHom_ext
        · intro r; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]; exact φ.commutes r
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
          exact hφ_s1
      rw [hpoly_ev] at this; exact this)
  have hS_eq : S = D_L.support := by dsimp only [S]; rw [hdiv_z]
  have he_eq (P : Place L' E_L) (hP : P ∈ D_L.support) : (e P : ℤ) = D_L P := by
    have ho : P.ord z = D_L P := by
      change P.1.ord s₁⁻¹ = _; rw [P.1.ord_inv]; change -P.ord s₁ = _; rw [hDL_ord1 P hP]; ring
    dsimp only [e]; rw [ho]; exact Int.toNat_of_nonneg (by have := hDL_pos P hP; omega)
  have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun Q hQ => by
    have hQD : Q ∈ D_L.support := hS_eq ▸ hQ
    have := hDL_pos Q hQD; have := he_eq Q hQD; omega)
  have hk_eq (P : Place L' E_L) (hP : P ∈ D_L.support) : (M / e P) * e P = M :=
    Nat.div_mul_cancel (Finset.dvd_lcm (hS_eq.symm ▸ hP))
  -- Leading term of σ Q ζ (s₂ / s₁) is r_Q, and leading term of σ Q ζ (s₂ - r_Q s₁) is c_Q * ζ^{-(m_Q - 1)}!
  have hσ_s1 (Q : Place L' E_L) (hQ : Q ∈ D_L.support) (ζ : L') (hζ : ζ ∈ μ (e Q)) :
      σ Q ζ s₁ = HahnSeries.single (-(M : ℤ)) 1 := by
    rw [show s₁ = z⁻¹ by simp [z], map_inv₀,
      (hσ_spec Q (by change Q ∈ S; rw [hS_eq]; exact hQ) ζ hζ).1, lsingle_inv]
  have hσ_r (Q : Place L' E_L) (hQ : Q ∈ D_L.support) (ζ : L') (hζ : ζ ∈ μ (e Q)) :
      (HahnSeries.single (M : ℤ) 1 * σ Q ζ s₂) ∈ laurentRegSubring L' ∧
      laurentEvalZero L' ⟨HahnSeries.single (M : ℤ) 1 * σ Q ζ s₂, by
        have : HahnSeries.single (M : ℤ) 1 * σ Q ζ s₂ = σ Q ζ (s₂ / s₁) := by
          rw [map_div₀, hσ_s1 Q hQ ζ hζ, div_eq_mul_inv, lsingle_inv, neg_neg, mul_comm]
        change (0 : WithTop ℤ) ≤ _
        rw [this]; by_cases h0 : σ Q ζ (s₂ / s₁) = 0
        · simp [h0]
        · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0,
            (hσ_spec Q (by change Q ∈ S; rw [hS_eq]; exact hQ) ζ hζ).2.1]
          have hreg : Q.1 (s₂ / s₁) ≤ 1 := by
            rw [Q.valuation_le_one_iff]; change 0 ≤ Q.1.ord (s₂ / s₁)
            have hs2_ne : s₂ ≠ 0 := fun h0' => by have := hDL_ord2 Q hQ; simp [h0'] at this; have := hDL_pos Q hQ; omega
            rw [Q.1.ord_div hs2_ne hs1_ne]; change 0 ≤ Q.ord s₂ - Q.ord s₁; rw [hDL_ord2 Q hQ, hDL_ord1 Q hQ]; simp
          exact_mod_cast mul_nonneg (Nat.cast_nonneg _) (Q.valuation_le_one_iff.mp hreg)⟩ = Q.value (s₂ / s₁) := by
    have heq_div : HahnSeries.single (M : ℤ) 1 * σ Q ζ s₂ = σ Q ζ (s₂ / s₁) := by
      rw [map_div₀, hσ_s1 Q hQ ζ hζ, div_eq_mul_inv, lsingle_inv, neg_neg, mul_comm]
    have hreg : Q.1 (s₂ / s₁) ≤ 1 := by
      rw [Q.valuation_le_one_iff]; change 0 ≤ Q.1.ord (s₂ / s₁)
      have hs2_ne : s₂ ≠ 0 := fun h0' => by have := hDL_ord2 Q hQ; simp [h0'] at this; have := hDL_pos Q hQ; omega
      rw [Q.1.ord_div hs2_ne hs1_ne]; change 0 ≤ Q.ord s₂ - Q.ord s₁; rw [hDL_ord2 Q hQ, hDL_ord1 Q hQ]; simp
    have hsp := hσ_spec Q (by change Q ∈ S; rw [hS_eq]; exact hQ) ζ hζ
    refine ⟨by
      change (0 : WithTop ℤ) ≤ _
      rw [heq_div]; by_cases h0 : σ Q ζ (s₂ / s₁) = 0
      · simp [h0]
      · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0, hsp.2.1]; exact_mod_cast mul_nonneg (Nat.cast_nonneg _) (Q.valuation_le_one_iff.mp hreg), ?_⟩
    change (HahnSeries.single (M : ℤ) 1 * σ Q ζ s₂).coeff 0 = Q.value (s₂ / s₁)
    rw [heq_div]
    have hlt := mem_fibre.mp (Q.mem_fibre_value Q.deg_eq_one hreg)
    by_cases h0 : s₂ / s₁ - algebraMap L' E_L (Q.value (s₂ / s₁)) = 0
    · have := congrArg (σ Q ζ) (sub_eq_zero.mp h0)
      rw [this, (σ Q ζ).commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_same]
    · have hpos : 0 < Q.ord (s₂ / s₁ - algebraMap L' E_L (Q.value (s₂ / s₁))) := (Q.valuation_lt_one_iff h0).mp hlt
      have hkpos : 1 ≤ M / e Q := by
        have := hk_eq Q hQ; by_contra h0'
        rw [Nat.lt_one_iff.mp (not_le.mp h0'), zero_mul] at this; omega
      have h0c : (σ Q ζ (s₂ / s₁ - algebraMap L' E_L (Q.value (s₂ / s₁)))).coeff 0 = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (by rw [hsp.2.1]; exact mul_pos (by exact_mod_cast hkpos) hpos)
      rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero] at h0c
      rw [h0c, congrArg (fun s : L'⸨X⸩ => s.coeff 0) ((σ Q ζ).commutes _),
        LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_same]
  constructor
  · -- Part 1: g_L.coeff (single 0 n) ≠ 0 by evaluating H_n(1, 0) = ∏ (-r_Q)^{m_Q}!
    let H_n : Polynomial L' := ∑ m ∈ g_mon.support.filter (fun m => m 0 + m 1 = n),
      Polynomial.C (g_mon.coeff m) * Polynomial.X ^ m 1
    have htot_card : (S.sigma (fun P => μ (e P))).card = n := by
      rw [Finset.card_sigma, show ∑ P ∈ S, (μ (e P)).card = ∑ P ∈ D_L.support, e P by
        rw [hS_eq]; exact Finset.sum_congr rfl fun P hP =>
          hμ_card (e P) (by have := hDL_pos P hP; have := he_eq P hP; omega)]
      have h1 : (∑ P ∈ D_L.support, (e P : ℤ)) = (n : ℤ) := by
        rw [← hDL_deg]
        change (∑ P ∈ D_L.support, (e P : ℤ)) = D_L.support.sum (fun P => D_L P • (P.deg : ℤ))
        exact Finset.sum_congr rfl fun P hP => by rw [P.deg_eq_one, he_eq P hP]; simp
      exact_mod_cast h1
    have hHn_eq : H_n = ∏ Q ∈ D_L.support, (Polynomial.X - Polynomial.C (Q.value (s₂ / s₁))) ^ (e Q) := by
      let regInf (p : Σ P : Place L' E_L, L') : laurentRegSubring L' :=
        if hp : p ∈ S.sigma (fun P => μ (e P)) then
          ⟨HahnSeries.single (M : ℤ) 1 * σ p.1 p.2 s₂,
            (hσ_r p.1 (hS_eq ▸ (Finset.mem_sigma.mp hp).1) p.2 (Finset.mem_sigma.mp hp).2).1⟩
        else 0
      let H_reg : Polynomial (laurentRegSubring L') :=
        ∑ m ∈ g_mon.support,
          Polynomial.C (⟨HahnSeries.single (((n - m 0 - m 1) * M : ℕ) : ℤ) (g_mon.coeff m), by
            change (0 : WithTop ℤ) ≤ (HahnSeries.single _ _).orderTop
            by_cases hc : g_mon.coeff m = 0
            · simp [hc]
            · rw [HahnSeries.orderTop_single hc]; exact_mod_cast Nat.zero_le _⟩ : laurentRegSubring L') *
            Polynomial.X ^ m 1
      have hreg_eq : H_reg = ∏ p ∈ S.sigma (fun P => μ (e P)), (Polynomial.X - Polynomial.C (regInf p)) := by
        apply Polynomial.map_injective (laurentRegSubring L').subtype Subtype.val_injective
        have hcomp : Polynomial.C (HahnSeries.single ((n * M : ℕ) : ℤ) (1 : L')) *
            g_z.comp (Polynomial.C (HahnSeries.single (-(M : ℤ)) 1) * Polynomial.X) =
            ∏ p ∈ S.sigma (fun P => μ (e P)), (Polynomial.X - Polynomial.C (HahnSeries.single (M : ℤ) 1 * σ p.1 p.2 s₂)) := by
          rw [hgz_fac, show (∏ P ∈ S, ∏ ζ ∈ μ (e P), (Polynomial.X - Polynomial.C (σ P ζ s₂))) =
              ∏ p ∈ S.sigma (fun P => μ (e P)), (Polynomial.X - Polynomial.C (σ p.1 p.2 s₂)) from
            (Finset.prod_sigma S (fun P => μ (e P)) (fun p => Polynomial.X - Polynomial.C (σ p.1 p.2 s₂))).symm,
            Polynomial.prod_comp,
            show (HahnSeries.single ((n * M : ℕ) : ℤ) (1 : L')) = (HahnSeries.single (M : ℤ) 1) ^ n by
              rw [HahnSeries.single_pow, nsmul_eq_mul, one_pow, Nat.cast_mul, mul_comm],
            ← htot_card, ← Finset.prod_const, map_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub,
            ← mul_assoc, ← Polynomial.C_mul, HahnSeries.single_mul_single, add_neg_cancel,
            mul_one, HahnSeries.single_zero_one, Polynomial.C_1, one_mul, ← Polynomial.C_mul]
        have hlhs_sc : H_reg.map (laurentRegSubring L').subtype =
            Polynomial.C (HahnSeries.single ((n * M : ℕ) : ℤ) (1 : L')) *
              g_z.comp (Polynomial.C (HahnSeries.single (-(M : ℤ)) 1) * Polynomial.X) := by
          dsimp only [H_reg, g_z, mvToPolyX1]
          rw [Polynomial.map_sum, Polynomial.map_sum, Polynomial.sum_comp, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hle := hgm_tot m hm
          simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
            mul_pow, ← Polynomial.C_pow]
          change Polynomial.C (HahnSeries.single (((n - m 0 - m 1) * M : ℕ) : ℤ) (g_mon.coeff m)) *
            Polynomial.X ^ m 1 = _
          have hf_eq : Polynomial.aeval fInf (Polynomial.C (g_mon.coeff m) * Polynomial.X ^ m 0) =
              HahnSeries.single (-(m 0 * M : ℤ)) (g_mon.coeff m) := by
            simp only [fInf, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
              HahnSeries.single_pow, nsmul_eq_mul, one_pow, mul_neg, LaurentSeries.algebraMap_apply,
              HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
          rw [show ((Polynomial.aeval fInf).toRingHom) (Polynomial.C (g_mon.coeff m) * Polynomial.X ^ m 0) =
            HahnSeries.single (-(m 0 * M : ℤ)) (g_mon.coeff m) from hf_eq,
            HahnSeries.single_pow, nsmul_eq_mul, one_pow, mul_neg]
          rw [show Polynomial.C (HahnSeries.single ((n * M : ℕ) : ℤ) (1 : L')) *
            (Polynomial.C (HahnSeries.single (-(m 0 * M : ℤ)) (g_mon.coeff m)) *
              (Polynomial.C (HahnSeries.single (-(m 1 * M : ℤ)) (1 : L')) * Polynomial.X ^ m 1)) =
            Polynomial.C (HahnSeries.single ((n * M : ℕ) : ℤ) 1 *
              HahnSeries.single (-(m 0 * M : ℤ)) (g_mon.coeff m) *
              HahnSeries.single (-(m 1 * M : ℤ)) 1) * Polynomial.X ^ m 1 by
            simp only [Polynomial.C_mul]; ring]
          congr 2; rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, mul_one]
          congr 1; push_cast [Nat.cast_sub (by omega : m 0 ≤ n), Nat.cast_sub (by omega : m 1 ≤ n - m 0)]; ring
        rw [hlhs_sc, hcomp, Polynomial.map_prod]
        refine Finset.prod_congr rfl fun p hp => ?_
        simp only [regInf, dif_pos hp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        rfl
      have hmap0 := congrArg (Polynomial.map (laurentEvalZero L')) hreg_eq
      have hlhs0 : H_reg.map (laurentEvalZero L') = H_n := by
        dsimp only [H_reg, H_n]; rw [Polynomial.map_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hle := hgm_tot m hm
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
        change Polynomial.C ((HahnSeries.single (((n - m 0 - m 1) * M : ℕ) : ℤ) (g_mon.coeff m)).coeff 0) *
          Polynomial.X ^ m 1 = _
        by_cases heq : m 0 + m 1 = n
        · have h0 : (((n - m 0 - m 1) * M : ℕ) : ℤ) = 0 := by
            rw [show n - m 0 - m 1 = 0 by omega, zero_mul]; rfl
          simp [heq, h0]
        · have hne0 : (0 : ℤ) ≠ (((n - m 0 - m 1) * M : ℕ) : ℤ) := by
            have hlt_n : m 0 + m 1 < n := lt_of_le_of_ne (hgm_tot m hm) heq
            have : 0 < (n - m 0 - m 1) * M := Nat.mul_pos (by omega) hM_pos; omega
          rw [if_neg heq, HahnSeries.coeff_single_of_ne hne0, map_zero, zero_mul]
      rw [hlhs0, Polynomial.map_prod, Finset.prod_sigma, hS_eq] at hmap0
      rw [hmap0]
      refine Finset.prod_congr rfl fun Q hQ => ?_
      have heQ : 1 ≤ e Q := by have := hDL_pos Q hQ; have := he_eq Q hQ; omega
      have hev_Q : ∀ ζ ∈ μ (e Q),
          (Polynomial.X - Polynomial.C (regInf ⟨Q, ζ⟩)).map (laurentEvalZero L') =
            Polynomial.X - Polynomial.C (Q.value (s₂ / s₁)) := fun ζ hζ => by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        congr 2; have hm : (⟨Q, ζ⟩ : Σ P : Place L' E_L, L') ∈ S.sigma (fun P => μ (e P)) :=
          Finset.mem_sigma.mpr ⟨hS_eq.symm ▸ hQ, hζ⟩
        simp only [regInf, dite_eq_left hm]
        exact (hσ_r Q hQ ζ hζ).2
      rw [Finset.prod_congr rfl hev_Q, Finset.prod_const, hμ_card (e Q) heQ]
    have h0_ev : H_n.eval 0 = g_mon.coeff (Finsupp.single (0 : Fin 2) n) := by
      dsimp only [H_n]; rw [← Polynomial.coe_evalRingHom 0, map_sum,
        Finset.sum_eq_single (Finsupp.single (0 : Fin 2) n)
          (fun m hm hne => by
            have hdeg := (Finset.mem_filter.mp hm).2
            have h1 : m 1 ≠ 0 := fun h0 => hne (Finsupp.ext fun i => by fin_cases i <;> simp [h0] <;> omega)
            simp [zero_pow h1])
          (fun hn => by
            by_contra hnz
            exact hn (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr (by
              simpa using hnz), by simp⟩))]
      simp
    have h0_ne : H_n.eval 0 ≠ 0 := by
      rw [hHn_eq, ← Polynomial.coe_evalRingHom 0, map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun Q hQ => ?_
      rw [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, zero_sub]
      exact pow_ne_zero _ (neg_ne_zero.mpr (hDL_r_ne Q hQ))
    rw [h0_ev] at h0_ne
    intro h0; apply h0_ne; simp [g_mon, coeff_C_mul, h0]
  · -- Part 2: Q.ord (g_Y(s₁, s₂)) = -(n - 2) * m_Q - 1 for every Q ∈ D_L.support!
    intro Q hQ
    have h1_mem : (1 : L') ∈ μ (e Q) := by
      have hpos : 1 ≤ e Q := by have := hDL_pos Q hQ; have := he_eq Q hQ; omega
      have hne : (Polynomial.X ^ e Q - 1 : Polynomial L') ≠ 0 := fun h0 => by
        have := congrArg Polynomial.natDegree h0
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one]; omega),
          Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at this; omega
      simp [μ, Polynomial.mem_roots hne]
    have hder := congrArg Polynomial.derivative hgz_fac
    have hev := congrArg (Polynomial.eval (σ Q 1 s₂)) hder
    have hderiv_lhs : g_z.derivative.eval (σ Q 1 s₂) =
        σ Q 1 (aeval ![s₁, s₂] (pderiv 1 g_mon)) := by
      dsimp only [g_z]
      rw [Polynomial.derivative_map, derivative_mvToPolyX1_clean, Polynomial.eval_map]
      have h1 : (mvToPolyX1 (pderiv 1 g_mon)).eval₂ (Polynomial.aeval (R := L') fInf).toRingHom (σ Q 1 s₂) =
          (σ Q 1).toRingHom ((mvToPolyX1 (pderiv 1 g_mon)).eval₂ (Polynomial.aeval (R := L') s₁).toRingHom s₂) := by
        have hcomp : (Polynomial.aeval (R := L') fInf).toRingHom =
            (σ Q 1).toRingHom.comp (Polynomial.aeval (R := L') s₁).toRingHom := by
          apply Polynomial.ringHom_ext
          · intro r; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]; exact ((σ Q 1).commutes r).symm
          · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
            exact (hσ_s1 Q hQ 1 h1_mem).symm
        rw [hcomp, Polynomial.hom_eval₂]; rfl
      rw [h1, eval_mvToPolyX1]; rfl
    have hderiv_rhs : (∏ P ∈ S, ∏ ζ ∈ μ (e P), (Polynomial.X - Polynomial.C (σ P ζ s₂))).derivative.eval (σ Q 1 s₂) =
        ∏ p ∈ (S.sigma (fun P => μ (e P))).erase ⟨Q, 1⟩, (σ Q 1 s₂ - σ p.1 p.2 s₂) := by
      have hprod_eq : (∏ P ∈ S, ∏ ζ ∈ μ (e P), (Polynomial.X - Polynomial.C (σ P ζ s₂))) =
          ∏ p ∈ S.sigma (fun P => μ (e P)), (Polynomial.X - Polynomial.C (σ p.1 p.2 s₂)) :=
        (Finset.prod_sigma S (fun P => μ (e P)) (fun p => Polynomial.X - Polynomial.C (σ p.1 p.2 s₂))).symm
      have hmem_Q : (⟨Q, 1⟩ : Σ P : Place L' E_L, L') ∈ S.sigma (fun P => μ (e P)) :=
        Finset.mem_sigma.mpr ⟨by change Q ∈ S; rw [hS_eq]; exact hQ, h1_mem⟩
      rw [hprod_eq, ← Finset.mul_prod_erase (S.sigma (fun P => μ (e P))) _ hmem_Q,
        Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
      simp [Polynomial.derivative_X_sub_C, Polynomial.eval_prod]
    rw [hderiv_lhs, hderiv_rhs] at hev
    -- Compute order of each factor σ Q 1 s₂ - σ P ζ s₂!
    have hfac_ord : ∀ p ∈ (S.sigma (fun P => μ (e P))).erase ⟨Q, 1⟩,
        (σ Q 1 s₂ - σ p.1 p.2 s₂) ≠ 0 ∧
        (σ Q 1 s₂ - σ p.1 p.2 s₂).order =
          if p.1 = Q then -((M / e Q : ℕ) : ℤ) * (D_L Q - 1) else -(M : ℤ) := by
      intro ⟨P, ζ⟩ hp
      have hne_pair : (⟨P, ζ⟩ : Σ P : Place L' E_L, L') ≠ ⟨Q, 1⟩ := (Finset.mem_erase.mp hp).1
      have hPS : P ∈ S := (Finset.mem_sigma.mp (Finset.mem_erase.mp hp).2).1
      have hPD : P ∈ D_L.support := hS_eq ▸ hPS
      have hζ : ζ ∈ μ (e P) := (Finset.mem_sigma.mp (Finset.mem_erase.mp hp).2).2
      by_cases hPQ : P = Q
      · subst hPQ
        have hζ_ne1 : ζ ≠ 1 := fun he => hne_pair (by rw [he])
        have hζ_pow : ζ ^ e P = 1 := by
          have hne : (Polynomial.X ^ e P - 1 : Polynomial L') ≠ 0 := fun h0 => by
            have hpos : 1 ≤ e P := by have := hDL_pos P hPD; have := he_eq P hPD; omega
            have := congrArg Polynomial.natDegree h0
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one]; omega),
              Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at this; omega
          exact sub_eq_zero.mp (by simpa [μ, Polynomial.mem_roots hne] using hζ)
        let w := s₂ - algebraMap L' E_L (P.value (s₂ / s₁)) * s₁
        have hw_ord : P.ord w = -(D_L P - 1) := hsub_ord P hPD
        have hw_ne : w ≠ 0 := fun h0 => by
          have hs2_eq : s₂ = algebraMap L' E_L (P.value (s₂ / s₁)) * s₁ := sub_eq_zero.mp h0
          have htop : L'⟮s₁⟯ = ⊤ := eq_top_iff.mpr <| by
            rw [← hbir, adjoin_le_iff]; rintro w' (hw' | hw')
            · rw [hw']; exact IntermediateField.mem_adjoin_simple_self L' s₁
            · rw [hw', hs2_eq]; exact L'⟮s₁⟯.mul_mem (IntermediateField.algebraMap_mem _ _)
                (IntermediateField.mem_adjoin_simple_self L' s₁)
          have : Module.finrank L'⟮s₁⟯ E_L = 1 := by rw [htop, IntermediateField.finrank_top]
          omega
        have hdiff_w : σ P 1 s₂ - σ P ζ s₂ = σ P 1 w - σ P ζ w := by
          simp [w, map_sub, map_mul, hσ_s1 P hPD 1 h1_mem, hσ_s1 P hPD ζ hζ]
        obtain ⟨cw, hcw_ne, hcw_eq⟩ := (hσ_spec P hPS 1 h1_mem).2.2 w hw_ne
        have hord1 : (σ P 1 w).order = ((M / e P : ℕ) : ℤ) * (-(D_L P - 1)) := by
          rw [(hσ_spec P hPS 1 h1_mem).2.1 w, hw_ord]
        have hord2 : (σ P ζ w).order = ((M / e P : ℕ) : ℤ) * (-(D_L P - 1)) := by
          rw [(hσ_spec P hPS ζ hζ).2.1 w, hw_ord]
        have hζ_sub_ne : (1 : L') - ζ ^ (-(D_L P - 1)) ≠ 0 := by
          intro h0; apply hζ_ne1
          have hz1 : ζ ^ (D_L P - 1) = 1 := by
            have := sub_eq_zero.mp h0
            rw [zpow_neg, eq_comm, inv_eq_one] at this; exact_mod_cast this
          have hm1 : ζ ^ (D_L P) = 1 := by rw [← he_eq P hPD, zpow_natCast]; exact hζ_pow
          have : ζ ^ (D_L P - 1) * ζ = ζ ^ (D_L P) := by
            have hpos := hDL_pos P hPD
            have hζ_ne0 : ζ ≠ 0 := fun hz0 => by
              have := hDL_pos P hPD; have := he_eq P hPD
              rw [hz0, zero_pow (by omega)] at hζ_pow; exact zero_ne_one hζ_pow
            rw [← zpow_add_one₀ hζ_ne0]; congr 1; ring
          rw [hz1, one_mul, hm1] at this; exact this
        have hlead_val : (σ P 1 w - σ P ζ w).coeff (((M / e P : ℕ) : ℤ) * (-(D_L P - 1))) =
            cw * (1 - ζ ^ (-(D_L P - 1))) := by
          rw [HahnSeries.coeff_sub, ← hw_ord, hcw_eq 1 h1_mem, hcw_eq ζ hζ, one_zpow, mul_one]; ring
        have hlead_ne : (σ P 1 w - σ P ζ w).coeff (((M / e P : ℕ) : ℤ) * (-(D_L P - 1))) ≠ 0 := by
          rw [hlead_val]; exact mul_ne_zero hcw_ne hζ_sub_ne
        have hge_ord : (((M / e P : ℕ) : ℤ) * (-(D_L P - 1)) : WithTop ℤ) ≤ (σ P 1 w - σ P ζ w).orderTop :=
          le_trans (le_min
            (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero ((map_ne_zero_iff (σ P 1) (σ P 1).injective).mpr hw_ne)]; exact_mod_cast hord1.ge)
            (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero ((map_ne_zero_iff (σ P ζ) (σ P ζ).injective).mpr hw_ne)]; exact_mod_cast hord2.ge))
            HahnSeries.min_orderTop_le_orderTop_sub
        have hsw : lStartsWith (σ P 1 w - σ P ζ w) (((M / e P : ℕ) : ℤ) * (-(D_L P - 1)))
            (cw * (1 - ζ ^ (-(D_L P - 1)))) := ⟨hge_ord, hlead_val⟩
        rw [hdiff_w]
        exact ⟨lStartsWith_ne_zero hsw (mul_ne_zero hcw_ne hζ_sub_ne), by
          rw [lStartsWith_order_eq hsw (mul_ne_zero hcw_ne hζ_sub_ne), ite_eq_left rfl]; ring⟩
      · have hr_ne : Q.value (s₂ / s₁) - P.value (s₂ / s₁) ≠ 0 :=
          sub_ne_zero.mpr (hdist_ratios Q hQ P hPD (Ne.symm hPQ))
        have h1r := hσ_r Q hQ 1 h1_mem
        have h2r := hσ_r P hPD ζ hζ
        have hc0 : (HahnSeries.single (M : ℤ) 1 * (σ Q 1 s₂ - σ P ζ s₂)).coeff 0 =
            Q.value (s₂ / s₁) - P.value (s₂ / s₁) := by
          rw [mul_sub, HahnSeries.coeff_sub]
          exact congrArg₂ Sub.sub h1r.2 h2r.2
        have hge0 : (0 : WithTop ℤ) ≤ (HahnSeries.single (M : ℤ) 1 * (σ Q 1 s₂ - σ P ζ s₂)).orderTop := by
          rw [mul_sub]; exact (laurentRegSubring L').sub_mem h1r.1 h2r.1
        have hsw : lStartsWith (HahnSeries.single (M : ℤ) 1 * (σ Q 1 s₂ - σ P ζ s₂)) 0
            (Q.value (s₂ / s₁) - P.value (s₂ / s₁)) := ⟨hge0, hc0⟩
        have hne_mul : HahnSeries.single (M : ℤ) 1 * (σ Q 1 s₂ - σ P ζ s₂) ≠ 0 := lStartsWith_ne_zero hsw hr_ne
        have hne_sub : σ Q 1 s₂ - σ P ζ s₂ ≠ 0 := fun h0 => hne_mul (by simp [h0])
        refine ⟨hne_sub, ?_⟩
        have ho := lStartsWith_order_eq hsw hr_ne
        rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) hne_sub,
          HahnSeries.order_single one_ne_zero] at ho
        dsimp only at *; rw [ite_eq_right hPQ]; omega
    -- Sum orders!
    have hprod_ord := congrArg HahnSeries.order hev
    rw [(hσ_spec Q (by change Q ∈ S; rw [hS_eq]; exact hQ) 1 h1_mem).2.1,
      lorder_prod _ _ (fun p hp => (hfac_ord p hp).1)] at hprod_ord
    have hsum_ord : ∑ p ∈ (S.sigma (fun P => μ (e P))).erase ⟨Q, 1⟩, (σ Q 1 s₂ - σ p.1 p.2 s₂).order =
        ((M / e Q : ℕ) : ℤ) * (-(n - 2 : ℤ) * D_L Q - 1) := by
      rw [Finset.sum_congr rfl fun p hp => (hfac_ord p hp).2]
      rw [Finset.sum_ite]
      have hc1 : ((S.sigma (fun P => μ (e P))).erase ⟨Q, 1⟩).filter (fun p => p.1 = Q) =
          ((μ (e Q)).erase 1).image (fun ζ => (⟨Q, ζ⟩ : Σ P : Place L' E_L, L')) := by
        ext ⟨P, ζ⟩
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sigma, Finset.mem_image]
        constructor
        · rintro ⟨⟨hne, _, hζ⟩, rfl⟩
          exact ⟨ζ, ⟨fun h1 => hne (by rw [h1]), hζ⟩, rfl⟩
        · rintro ⟨ζ', ⟨hζne, hζm⟩, heq⟩
          cases heq
          exact ⟨⟨fun h1 => hζne (by injection h1), hS_eq.symm ▸ hQ, hζm⟩, rfl⟩
      have hμ_card := mu_card (L' := L')
      have htot_card : (S.sigma (fun P => μ (e P))).card = n := by
        rw [Finset.card_sigma, show ∑ P ∈ S, (μ (e P)).card = ∑ P ∈ D_L.support, e P by
          rw [hS_eq]; refine Finset.sum_congr rfl fun P hP => hμ_card (e P) (by have := hDL_pos P hP; have := he_eq P hP; omega)]
        have h1 : (∑ P ∈ D_L.support, (e P : ℤ)) = (n : ℤ) := by
          rw [← hDL_deg]
          change (∑ P ∈ D_L.support, (e P : ℤ)) = D_L.support.sum (fun P => D_L P • (P.deg : ℤ))
          exact Finset.sum_congr rfl fun P hP => by rw [P.deg_eq_one, he_eq P hP]; simp
        exact_mod_cast h1
      have hcard1 : (((S.sigma (fun P => μ (e P))).erase ⟨Q, 1⟩).filter (fun p => p.1 = Q)).card = e Q - 1 := by
        rw [hc1, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
          Finset.card_erase_of_mem h1_mem, hμ_card (e Q) (by have := hDL_pos Q hQ; have := he_eq Q hQ; omega)]
      have hcard2 : (((S.sigma (fun P => μ (e P))).erase ⟨Q, 1⟩).filter (fun p => ¬ p.1 = Q)).card = n - e Q := by
        have hs := Finset.card_filter_add_card_filter_not (s := (S.sigma (fun P => μ (e P))).erase ⟨Q, 1⟩) (p := fun p => p.1 = Q)
        rw [Finset.card_erase_of_mem (Finset.mem_sigma.mpr ⟨hS_eq.symm ▸ hQ, h1_mem⟩), htot_card, hcard1] at hs
        have hpos : 1 ≤ e Q := by have := hDL_pos Q hQ; have := he_eq Q hQ; omega
        have hle : e Q ≤ n := by
          have := Finset.single_le_sum (f := e) (fun P _ => Nat.zero_le _) hQ
          have h1 : (∑ P ∈ D_L.support, (e P : ℤ)) = (n : ℤ) := by
            rw [← hDL_deg]
            change (∑ P ∈ D_L.support, (e P : ℤ)) = D_L.support.sum (fun P => D_L P • (P.deg : ℤ))
            exact Finset.sum_congr rfl fun P hP => by rw [P.deg_eq_one, he_eq P hP]; simp
          have : ∑ P ∈ D_L.support, e P = n := by exact_mod_cast h1
          omega
        omega
      simp only [Finset.sum_const, nsmul_eq_mul, hcard1, hcard2]
      have hMe : (M : ℤ) = ((M / e Q : ℕ) : ℤ) * D_L Q := by
        rw [← he_eq Q hQ]; exact_mod_cast (hk_eq Q hQ).symm
      have heZ : ((e Q - 1 : ℕ) : ℤ) = D_L Q - 1 := by
        have hpos : 1 ≤ e Q := by have := hDL_pos Q hQ; have := he_eq Q hQ; omega
        have := he_eq Q hQ; omega
      have hnZ : ((n - e Q : ℕ) : ℤ) = (n : ℤ) - D_L Q := by
        have hle : e Q ≤ n := by
          have := Finset.single_le_sum (f := e) (fun P _ => Nat.zero_le _) hQ
          have h1 : (∑ P ∈ D_L.support, (e P : ℤ)) = (n : ℤ) := by
            rw [← hDL_deg]
            change (∑ P ∈ D_L.support, (e P : ℤ)) = D_L.support.sum (fun P => D_L P • (P.deg : ℤ))
            exact Finset.sum_congr rfl fun P hP => by rw [P.deg_eq_one, he_eq P hP]; simp
          have : ∑ P ∈ D_L.support, e P = n := by exact_mod_cast h1
          omega
        have := he_eq Q hQ; omega
      rw [hMe, heZ, hnZ]; ring
    rw [hsum_ord] at hprod_ord
    have hk_ne : ((M / e Q : ℕ) : ℤ) ≠ 0 := by
      have hk := hk_eq Q hQ; intro h0; have h0' : M / e Q = 0 := by exact_mod_cast h0
      rw [h0', zero_mul] at hk; omega
    have hord_gm : Q.ord (aeval ![s₁, s₂] (pderiv 1 g_mon)) = -(n - 2 : ℤ) * D_L Q - 1 :=
      mul_left_cancel₀ hk_ne hprod_ord
    have hpd_eq : pderiv 1 g_mon = C d₀⁻¹ * pderiv 1 g_L := by
      simp [g_mon, Derivation.leibniz, pderiv_C]
    rw [hpd_eq, map_mul, aeval_C] at hord_gm
    have hinv_ne : algebraMap L' E_L d₀⁻¹ ≠ 0 := (map_ne_zero_iff _ (algebraMap L' E_L).injective).mpr (inv_ne_zero hg_lead)
    by_cases hgy0 : aeval ![s₁, s₂] (pderiv 1 g_L) = 0
    · simp [hgy0] at hord_gm; have := hDL_pos Q hQ; nlinarith
    · change Q.1.ord (algebraMap L' E_L d₀⁻¹ * aeval ![s₁, s₂] (pderiv 1 g_L)) = _ at hord_gm
      rw [Q.1.ord_mul hinv_ne hgy0, show Q.1.ord (algebraMap L' E_L d₀⁻¹) = 0 from
        Q.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap _), zero_add] at hord_gm
      exact hord_gm

end Conjectures.CenterManuscripts.NodeAlg
