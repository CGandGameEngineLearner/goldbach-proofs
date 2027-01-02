-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.EntryBridgeA.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 a2f391d98935daf92205f14cd5aadb9aec4d42f0181ddc8354bb2014ca507a02.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.ModelExtend
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.LocalBaseA
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.RationalDenseB
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.IsoExtend
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.CellBridgeB
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.TorusLiftG
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.ResidueLift
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.RootDatumMatchB
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.RootDatumMatchC
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.RootDatumMatchD
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.SliceAtOne
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.EntryHelpers
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4EquivariantRootModelIsomorphism.AcrossIso
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.ModelTurns
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.Stage2

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- Expand a polynomial `Q` over `OL` into `Ideal.map (map j) J` whenever `Q` vanishes on `ρ(H)`,
using the `O`-basis `(ι_b, b)` of `OL` from `complete_dvr_and_ol_ps_ext`. -/
lemma mem_map_J_of_vanish_OL
    {D L E : Type} [Field D] [Field L] [Field E]
    (i_D_L : D →+* L) (i_L_E : L →+* E) (hi_L_E : Function.Injective i_L_E)
    (OE : ValuationSubring E)
    (O : Subring D) (hO_eq : ∀ x : D, x ∈ O ↔ i_L_E (i_D_L x) ∈ OE)
    (OL : Subring L) (hOL_eq : ∀ x : L, x ∈ OL ↔ i_L_E x ∈ OE)
    (j : O →+* OL) (hj_val : ∀ x : O, (j x).1 = i_D_L x.1)
    {ι_b : Type} [Fintype ι_b] (b : ι_b → OL)
    (hcoord : ∀ x : L, ∃ c : ι_b → D,
      i_L_E x = ∑ i : ι_b, i_L_E (i_D_L (c i)) * i_L_E (b i).1 ∧
      (i_L_E x ∈ OE ↔ ∀ i : ι_b, i_L_E (i_D_L (c i)) ∈ OE))
    (hli : ∀ c : ι_b → D, ∑ i : ι_b, i_L_E (i_D_L (c i)) * i_L_E (b i).1 = 0 → ∀ i, c i = 0)
    {m : ℕ} {H : Type} (embD : H → Bool × Fin m × Fin m → D)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ O.subtype (embD x) f = 0)
    (Q : MvPolynomial (Bool × Fin m × Fin m) OL)
    (hQ : ∀ x : H, eval₂ (i_L_E.comp OL.subtype) (fun z => i_L_E (i_D_L (embD x z))) Q = 0) :
    Q ∈ Ideal.map (MvPolynomial.map j) J := by
  classical
  have hOL_coord : ∀ a : OL, ∃ c : ι_b → O,
      a = ∑ i : ι_b, j (c i) * b i := fun a => by
    obtain ⟨c, hc_eq, hc_mem⟩ := hcoord a.1
    have hmem : ∀ i, c i ∈ O := fun i => (hO_eq (c i)).mpr ((hc_mem.mp ((hOL_eq a.1).mp a.2)) i)
    refine ⟨fun i => ⟨c i, hmem i⟩, Subtype.ext (hi_L_E ?_)⟩
    rw [hc_eq, show (∑ i : ι_b, j ⟨c i, hmem i⟩ * b i).1 = ∑ i : ι_b, (j ⟨c i, hmem i⟩).1 * (b i).1 from
      map_sum OL.subtype _ _, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hj_val]
  choose cf hcf using hOL_coord
  let Q_i : ι_b → MvPolynomial (Bool × Fin m × Fin m) O := fun i =>
    ∑ μ ∈ Q.support, monomial μ (cf (Q.coeff μ) i)
  have hQ_eq : Q = ∑ i : ι_b, C (b i) * MvPolynomial.map j (Q_i i) := by
    ext μ
    rw [coeff_sum]
    have hRHS : ∑ i : ι_b, (C (b i) * MvPolynomial.map j (Q_i i)).coeff μ =
        ∑ i : ι_b, j (cf (Q.coeff μ) i) * b i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_C_mul, coeff_map]
      have hc : (Q_i i).coeff μ = cf (Q.coeff μ) i := by
        dsimp only [Q_i]; rw [coeff_sum]
        by_cases hμ : μ ∈ Q.support
        · rw [Finset.sum_eq_single μ (fun ν _ hne => by simp [coeff_monomial, hne])
            (fun hm => (hm hμ).elim), coeff_monomial, ite_eq_left rfl]
        · rw [Finset.sum_eq_zero fun ν hν => by
            simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]]
          have h0 : Q.coeff μ = 0 := notMem_support_iff.mp hμ
          rw [h0]
          have hsum0 := hcf 0
          have hli0 := hli (fun k => (cf 0 k).1) (by
            have h1 := congrArg (fun x : OL => i_L_E x.1) hsum0.symm
            rw [show (0 : OL).1 = 0 from rfl, map_zero] at h1
            have h2 : i_L_E (∑ k : ι_b, j (cf 0 k) * b k).1 =
                ∑ k : ι_b, i_L_E (i_D_L (cf 0 k).1) * i_L_E (b k).1 := by
              rw [show (∑ k : ι_b, j (cf 0 k) * b k).1 = ∑ k : ι_b, (j (cf 0 k)).1 * (b k).1 from
                map_sum OL.subtype _ _, map_sum]
              refine Finset.sum_congr rfl fun k _ => by rw [map_mul, hj_val]
            exact h2.symm.trans h1)
          exact (Subtype.ext (hli0 i)).symm
      rw [hc, mul_comm]
    rw [hRHS, ← hcf (Q.coeff μ)]
  have hQi_mem : ∀ i : ι_b, Q_i i ∈ J := fun i => (hJ_iff (Q_i i)).mpr fun x => by
    have hsum0 : ∑ k : ι_b, i_L_E (i_D_L (eval₂ O.subtype (embD x) (Q_i k))) * i_L_E (b k).1 = 0 := by
      have hx := hQ x
      rw [hQ_eq, eval₂_sum] at hx
      refine Eq.trans ?_ hx
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval₂_mul, eval₂_C, mul_comm]; congr 1
      change i_L_E (i_D_L (eval₂ O.subtype (embD x) (Q_i k))) =
        eval₂ (i_L_E.comp OL.subtype) (fun z => i_L_E (i_D_L (embD x z))) (MvPolynomial.map j (Q_i k))
      rw [eval₂_map]
      have hhom := MvPolynomial.hom_eval₂ (Q_i k) O.subtype (i_L_E.comp i_D_L) (embD x)
      rw [show (i_L_E.comp i_D_L).comp O.subtype = (i_L_E.comp OL.subtype).comp j from
        RingHom.ext fun r => by change i_L_E (i_D_L r.1) = i_L_E (j r).1; rw [hj_val]] at hhom
      exact hhom
    exact hli (fun k => eval₂ O.subtype (embD x) (Q_i k)) hsum0 i
  rw [hQ_eq]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hQi_mem i))

/-- Expand a polynomial `f` over `E` into `Ideal.map (map (D.subtype.comp O.subtype)) J`
whenever `f` vanishes on `ρ(H)`, using a `D`-basis of `E` and clearing `π`-denominators. -/
lemma mem_map_J_of_vanish_E
    {D E : Type} [Field D] [Field E]
    (i_D_E : D →+* E)
    (O : Subring D) (π : O) (hπ_ne : π.1 ≠ 0)
    (hval_D : ∀ x : D, x ≠ 0 → ∃ k : ℕ, π.1 ^ k * x ∈ O)
    {m : ℕ} {H : Type} (embD : H → Bool × Fin m × Fin m → D)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ O.subtype (embD x) f = 0)
    (f : MvPolynomial (Bool × Fin m × Fin m) E)
    (hf : ∀ x : H, eval (fun z => i_D_E (embD x z)) f = 0) :
    f ∈ Ideal.map (MvPolynomial.map (i_D_E.comp O.subtype)) J := by
  classical
  letI : Algebra D E := i_D_E.toAlgebra
  let b := Module.Basis.ofVectorSpace D E
  let S_idx := f.support.biUnion fun μ => (b.repr (f.coeff μ)).support
  let f_i := fun i => mapCoeff (b.coord i).toAddMonoidHom f
  have hf_eq : f = ∑ i ∈ S_idx, C (b i) * MvPolynomial.map i_D_E (f_i i) := by
    ext μ; rw [coeff_sum]
    have hRHS : ∑ i ∈ S_idx, (C (b i) * MvPolynomial.map i_D_E (f_i i)).coeff μ =
        ∑ i ∈ S_idx, (b.repr (f.coeff μ) i) • b i :=
      Finset.sum_congr rfl fun i _ => by
        rw [coeff_C_mul, coeff_map, show (f_i i).coeff μ = b.repr (f.coeff μ) i by
          dsimp only [f_i]; rw [coeff_mapCoeff]; rfl, Algebra.smul_def, mul_comm]; rfl
    rw [hRHS]
    by_cases hμ : μ ∈ f.support
    · rw [← Finset.sum_subset (fun i hi => Finset.mem_biUnion.mpr ⟨μ, hμ, hi⟩)
        (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])]
      exact (b.linearCombination_repr (f.coeff μ)).symm
    · simp [notMem_support_iff.mp hμ]
  have hfi_van : ∀ i ∈ S_idx, ∀ x : H, eval (embD x) (f_i i) = 0 := fun i _ x => by
    have h0 : ∑ k ∈ S_idx, (eval (embD x) (f_i k)) • b k = 0 := by
      have hx := hf x; rw [hf_eq, map_sum] at hx
      refine Eq.trans ?_ hx
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, eval_C, mul_comm, Algebra.smul_def]; congr 1
      change i_D_E (eval (embD x) (f_i k)) = eval (fun z => i_D_E (embD x z)) (MvPolynomial.map i_D_E (f_i k))
      rw [eval_map]
      have h := MvPolynomial.hom_eval₂ (f_i k) (RingHom.id D) i_D_E (embD x)
      rw [RingHom.comp_id] at h; exact h
    have hli := Fintype.linearIndependent_iff.mp (b.linearIndependent.comp (fun k : S_idx => k.1) Subtype.val_injective)
      (fun k : S_idx => eval (embD x) (f_i k.1))
      (by
        change ∑ k : S_idx, eval (embD x) (f_i k.1) • b k.1 = 0
        rw [Finset.sum_coe_sort S_idx (fun k => eval (embD x) (f_i k) • b k)]
        exact h0)
    exact hli ⟨i, ‹_›⟩
  rw [hf_eq]
  refine Ideal.sum_mem _ fun i hi => ?_
  have hclear : ∀ μ ∈ (f_i i).support, ∃ k : ℕ, π.1 ^ k * (f_i i).coeff μ ∈ O := fun μ hμ =>
    hval_D _ (mem_support_iff.mp hμ)
  choose kμ hkμ using fun μ : (f_i i).support => hclear μ.1 μ.2
  let M : ℕ := (f_i i).support.attach.sup kμ
  have hmem_O : ∀ μ, π.1 ^ M * (f_i i).coeff μ ∈ O := fun μ => by
    by_cases hμ : μ ∈ (f_i i).support
    · have hle : kμ ⟨μ, hμ⟩ ≤ M := Finset.le_sup (f := kμ) (Finset.mem_attach _ ⟨μ, hμ⟩)
      rw [show π.1 ^ M * (f_i i).coeff μ = π.1 ^ (M - kμ ⟨μ, hμ⟩) * (π.1 ^ kμ ⟨μ, hμ⟩ * (f_i i).coeff μ) by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]]
      exact O.mul_mem (O.pow_mem π.2 _) (hkμ ⟨μ, hμ⟩)
    · rw [notMem_support_iff.mp hμ, mul_zero]; exact O.zero_mem
  let g_O : MvPolynomial (Bool × Fin m × Fin m) O :=
    ∑ μ ∈ (f_i i).support, monomial μ ⟨π.1 ^ M * (f_i i).coeff μ, hmem_O μ⟩
  have hg_eq : MvPolynomial.map O.subtype g_O = C (π.1 ^ M) * f_i i := by
    ext μ; rw [coeff_map, coeff_C_mul]; dsimp only [g_O]; rw [coeff_sum]
    by_cases hμ : μ ∈ (f_i i).support
    · rw [Finset.sum_eq_single μ (fun ν _ hne => by simp [coeff_monomial, hne])
        (fun hm => (hm hμ).elim), coeff_monomial, ite_eq_left rfl]; rfl
    · rw [Finset.sum_eq_zero fun ν hν => by
        simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]]
      simp [notMem_support_iff.mp hμ]
  have hg_J : g_O ∈ J := (hJ_iff g_O).mpr fun x => by
    have h1 := MvPolynomial.hom_eval₂ g_O O.subtype (RingHom.id D) (embD x)
    rw [RingHom.id_comp] at h1
    change eval₂ O.subtype (embD x) g_O = 0
    have h2 : eval (embD x) (MvPolynomial.map O.subtype g_O) = 0 := by
      rw [hg_eq, map_mul, hfi_van i hi x, mul_zero]
    rw [eval_map] at h2; exact h2
  have hrew : C (b i) * MvPolynomial.map i_D_E (f_i i) =
      C (b i * (i_D_E (π.1 ^ M))⁻¹) * MvPolynomial.map (i_D_E.comp O.subtype) g_O := by
    rw [← MvPolynomial.map_map, hg_eq, map_mul (MvPolynomial.map i_D_E), MvPolynomial.map_C, ← mul_assoc, ← C_mul,
      mul_assoc, inv_mul_cancel₀ (map_ne_zero_of_mem_nonZeroDivisors i_D_E i_D_E.injective
        (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero M hπ_ne))), mul_one]
  rw [hrew]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hg_J)

private def liftPolyList {p t d₁ m : ℕ} [Fact p.Prime] (hd₁ : 0 < d₁)
    {E O OL k : Type} [Field E] [CharP E p] [CommRing O] [CommRing OL] [Field k]
    (e_K0 : constClosure E p t ≃+* k)
    (he_K0_symm : ∀ (d' : ℕ) (_hd' : 0 < d') (y : k),
      y ^ (p ^ (t * d')) = y → (e_K0.symm y).1 ^ (p ^ (t * d')) = (e_K0.symm y).1)
    (ι_kd_OL : finSubfieldA E p (t * d₁) →+* OL)
    (j : O →+* OL) :
    ∀ (L : List (MvPolynomial (Bool × Fin m × Fin m) k × MvPolynomial (Bool × Fin m × Fin m) O)),
      (∀ pr ∈ L, ∀ μ, (pr.1.coeff μ) ^ (p ^ (t * d₁)) = pr.1.coeff μ) →
      MvPolynomial (Bool × Fin m × Fin m) OL
  | [], _ => 0
  | pr :: rest, h =>
      MvPolynomial.map ι_kd_OL
        (∑ μ ∈ pr.1.support, monomial μ ⟨(e_K0.symm (pr.1.coeff μ)).1, he_K0_symm d₁ hd₁ _ (h pr (by simp) μ)⟩) *
        MvPolynomial.map j pr.2 +
      liftPolyList hd₁ e_K0 he_K0_symm ι_kd_OL j rest (fun q hq => h q (by simp [hq]))

/-- Given a smooth Jacobian slice `(cols, g_k, D_k)` of `fiber = Ideal.map (map redO) J` over `k`
and a list representation `g_rep` from `ideal_map_list_rep redO J`, lift `g_k` to `g_OL` in
`Ideal.map (map j) J` and descend `D_k` to `D_kd` over `kd = finSubfieldA E p (t * d₁)`. -/
lemma lift_slice_to_OL
    {p t d₁ m c : ℕ} [Fact p.Prime] (hd₁ : 0 < d₁)
    {E O OL k : Type} [Field E] [CharP E p] [CommRing O] [CommRing OL] [Field k]
    (e_K0 : constClosure E p t ≃+* k)
    (he_K0_symm : ∀ (d' : ℕ) (_hd' : 0 < d') (y : k),
      y ^ (p ^ (t * d')) = y → (e_K0.symm y).1 ^ (p ^ (t * d')) = (e_K0.symm y).1)
    (ι_kd_OL : finSubfieldA E p (t * d₁) →+* OL)
    (j : O →+* OL) (redO : O →+* k) (red : OL →+* k)
    (hred_kd : ∀ z : finSubfieldA E p (t * d₁), red (ι_kd_OL z) = e_K0 ⟨z.1, ⟨d₁, hd₁, z.2⟩⟩)
    (hred_j : ∀ x : O, red (j x) = redO x)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (g_k : Fin c → MvPolynomial (Bool × Fin m × Fin m) k)
    (D_k : MvPolynomial (Bool × Fin m × Fin m) k)
    (g_rep : Fin c → List (MvPolynomial (Bool × Fin m × Fin m) k × MvPolynomial (Bool × Fin m × Fin m) O))
    (hg_rep_mem : ∀ i, ∀ pr ∈ g_rep i, pr.2 ∈ J)
    (hg_rep_eq : ∀ i, g_k i = ((g_rep i).map fun pr => pr.1 * MvPolynomial.map redO pr.2).sum)
    (hD_pow : ∀ μ, (D_k.coeff μ) ^ (p ^ (t * d₁)) = D_k.coeff μ)
    (hg_pow : ∀ i, ∀ pr ∈ g_rep i, ∀ μ, (pr.1.coeff μ) ^ (p ^ (t * d₁)) = pr.1.coeff μ) :
    let ι_kd_k : finSubfieldA E p (t * d₁) →+* k := red.comp ι_kd_OL
    ∃ (g_OL : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL)
      (D_kd : MvPolynomial (Bool × Fin m × Fin m) (finSubfieldA E p (t * d₁))),
      (∀ i, g_OL i ∈ Ideal.map (MvPolynomial.map j) J) ∧
      (∀ i, MvPolynomial.map red (g_OL i) = g_k i) ∧
      MvPolynomial.map ι_kd_k D_kd = D_k := by
  classical
  intro ι_kd_k
  let lift_kd : ∀ (f : MvPolynomial (Bool × Fin m × Fin m) k),
      (∀ μ, (f.coeff μ) ^ (p ^ (t * d₁)) = f.coeff μ) →
      MvPolynomial (Bool × Fin m × Fin m) (finSubfieldA E p (t * d₁)) := fun f hf =>
    ∑ μ ∈ f.support, monomial μ ⟨(e_K0.symm (f.coeff μ)).1, he_K0_symm d₁ hd₁ _ (hf μ)⟩
  have hlift_eq : ∀ (f : MvPolynomial (Bool × Fin m × Fin m) k)
      (hf : ∀ μ, (f.coeff μ) ^ (p ^ (t * d₁)) = f.coeff μ),
      MvPolynomial.map ι_kd_k (lift_kd f hf) = f := fun f hf => by
    ext μ; rw [coeff_map]; dsimp only [lift_kd]; rw [coeff_sum]
    by_cases hμ : μ ∈ f.support
    · rw [Finset.sum_eq_single μ (fun ν _ hne => by simp [coeff_monomial, hne])
        (fun hm => (hm hμ).elim), coeff_monomial, ite_eq_left rfl]
      change red (ι_kd_OL ⟨(e_K0.symm (f.coeff μ)).1, he_K0_symm d₁ hd₁ _ (hf μ)⟩) = f.coeff μ
      rw [hred_kd]; exact e_K0.apply_symm_apply _
    · rw [Finset.sum_eq_zero fun ν hν => by
        simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]]
      rw [map_zero, notMem_support_iff.mp hμ]
  let D_kd := lift_kd D_k hD_pow
  let lift_list := liftPolyList (m := m) hd₁ e_K0 he_K0_symm ι_kd_OL j
  have hlist_mem : ∀ (L : List (MvPolynomial (Bool × Fin m × Fin m) k × MvPolynomial (Bool × Fin m × Fin m) O))
      (h : ∀ pr ∈ L, ∀ μ, (pr.1.coeff μ) ^ (p ^ (t * d₁)) = pr.1.coeff μ),
      (∀ pr ∈ L, pr.2 ∈ J) →
      lift_list L h ∈ Ideal.map (MvPolynomial.map j) J := by
    intro L; induction L with
    | nil => intro _ _; exact (Ideal.map _ J).zero_mem
    | cons pr rest ih =>
      intro h hm
      exact (Ideal.map _ J).add_mem
        ((Ideal.map _ J).mul_mem_left _ (Ideal.mem_map_of_mem _ (hm pr (by simp))))
        (ih _ fun q hq => hm q (by simp [hq]))
  have hlist_red : ∀ (L : List (MvPolynomial (Bool × Fin m × Fin m) k × MvPolynomial (Bool × Fin m × Fin m) O))
      (h : ∀ pr ∈ L, ∀ μ, (pr.1.coeff μ) ^ (p ^ (t * d₁)) = pr.1.coeff μ),
      MvPolynomial.map red (lift_list L h) =
        (L.map fun pr => pr.1 * MvPolynomial.map redO pr.2).sum := by
    intro L; induction L with
    | nil => intro _; simp [lift_list, liftPolyList]
    | cons pr rest ih =>
      intro h; simp only [lift_list, liftPolyList, List.map_cons, List.sum_cons, map_add, map_mul,
        MvPolynomial.map_map]
      congr 1
      · congr 1
        · exact hlift_eq pr.1 (h pr (by simp))
        · rw [show red.comp j = redO from RingHom.ext hred_j]
      · exact ih _
  refine ⟨fun i => lift_list (g_rep i) (hg_pow i), D_kd,
    fun i => hlist_mem _ _ (hg_rep_mem i),
    fun i => (hlist_red _ _).trans (hg_rep_eq i).symm,
    hlift_eq D_k hD_pow⟩

/-- Helper: construct `G₂'` cut out by `J`, extend `ρ : H →* G₂'` to a bi-polynomial isomorphism
`φ : P ≃* G₂'`, and transport irreducibility and reductivity to `G₂'`. -/
lemma build_G2_and_iso
    {p n m : ℕ} [Fact p.Prime] {E D : Type} [Field E] [CharP E p] [Field D]
    (i_D_E : D →+* E) (O : Subring D) (π : O) (hπ_ne : π.1 ≠ 0)
    (hval_D : ∀ x : D, x ≠ 0 → ∃ k : ℕ, π.1 ^ k * x ∈ O)
    (P H : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (hHP : H ≤ P)
    (hP_cl : ∀ g : (Matrix (Fin n) (Fin n) E)ˣ, (∀ f ∈ vanIdeal P, eval (matPt g) f = 0) → g ∈ P)
    (hP_irr : ∀ f h, f * h ∈ vanIdeal P → f ∈ vanIdeal P ∨ h ∈ vanIdeal P)
    (hP_red : ∀ N : Subgroup P, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ n = 0) → N = ⊥)
    (hdense_P : vanIdeal H = vanIdeal P)
    (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ O.subtype (matPt (ρ x)) f = 0)
    (hf_fwd : ∀ i : Bool × Fin m × Fin m, ∃ f : MvPolynomial (Bool × Fin n × Fin n) E,
      ∀ x : H, i_D_E (matPt (ρ x) i) = eval (matPt x.val) f)
    (hf_bwd : ∀ i : Bool × Fin n × Fin n, ∃ f : MvPolynomial (Bool × Fin m × Fin m) E,
      ∀ x : H, matPt x.val i = eval (fun z => i_D_E (matPt (ρ x) z)) f) :
    ∃ (G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
      (φ : P ≃* G₂')
      (f_E : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) E)
      (h_E : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) E),
      (∀ y, y ∈ G₂' ↔ ∀ q ∈ J, eval₂ (i_D_E.comp O.subtype) (matPt y) q = 0) ∧
      (∀ x : H, (φ ⟨x.val, hHP x.2⟩).val = Units.map i_D_E.mapMatrix.toMonoidHom (ρ x)) ∧
      (∀ x : P, ∀ i, matPt (φ x).val i = eval (matPt x.val) (f_E i)) ∧
      (∀ y : G₂', ∀ i, matPt (φ.symm y).val i = eval (matPt y.val) (h_E i)) ∧
      (∀ f : MvPolynomial (Bool × Fin m × Fin m) E,
        (∀ x : H, eval (fun z => i_D_E (matPt (ρ x) z)) f = 0) → f ∈ vanIdeal G₂') ∧
      (∀ y : (Matrix (Fin m) (Fin m) E)ˣ, (∀ f ∈ vanIdeal G₂', eval (matPt y) f = 0) → y ∈ G₂') ∧
      (∀ a b, a * b ∈ vanIdeal G₂' → a ∈ vanIdeal G₂' ∨ b ∈ vanIdeal G₂') ∧
      (∀ N : Subgroup G₂', N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ m = 0) → N = ⊥) := by
  classical
  let ρE : H →* (Matrix (Fin m) (Fin m) E)ˣ := (Units.map i_D_E.mapMatrix.toMonoidHom).comp ρ
  have hρE_pt : ∀ (x : H) (z : Bool × Fin m × Fin m), matPt (ρE x) z = i_D_E (matPt (ρ x) z) :=
    fun x ⟨bl, i, j⟩ => by cases bl <;> rfl
  have hvan_J : ∀ (q : MvPolynomial (Bool × Fin m × Fin m) O),
      q ∈ J ↔ ∀ x : H, eval₂ (i_D_E.comp O.subtype) (matPt (ρE x)) q = 0 := fun q => by
    rw [hJ_iff]; constructor
    · intro h x
      have hhom := MvPolynomial.hom_eval₂ q O.subtype i_D_E (matPt (ρ x))
      rw [show (fun z => i_D_E (matPt (ρ x) z)) = matPt (ρE x) from funext fun z => (hρE_pt x z).symm] at hhom
      rw [← hhom, h x, map_zero]
    · intro h x; apply i_D_E.injective; rw [map_zero]
      have hhom := MvPolynomial.hom_eval₂ q O.subtype i_D_E (matPt (ρ x))
      rw [show (fun z => i_D_E (matPt (ρ x) z)) = matPt (ρE x) from funext fun z => (hρE_pt x z).symm] at hhom
      rw [hhom]; exact h x
  let G₂_set : Set (Matrix (Fin m) (Fin m) E)ˣ :=
    {y | ∀ q ∈ J, eval₂ (i_D_E.comp O.subtype) (matPt y) q = 0}
  let hmul_sub : ∀ (a : (Matrix (Fin m) (Fin m) E)ˣ),
      Bool × Fin m × Fin m → MvPolynomial (Bool × Fin m × Fin m) E := fun a ⟨bl, i, j⟩ =>
    if bl then ∑ l : Fin m, C (a.val i l) * X (true, l, j)
    else ∑ l : Fin m, X (false, i, l) * C (a.inv l j)
  have hev_mulL : ∀ (a y : (Matrix (Fin m) (Fin m) E)ˣ) (q : MvPolynomial (Bool × Fin m × Fin m) O),
      eval (matPt y) (eval₂ (C.comp (i_D_E.comp O.subtype)) (hmul_sub a) q) =
        eval₂ (i_D_E.comp O.subtype) (matPt (a * y)) q := fun a y q => by
    have h := MvPolynomial.hom_eval₂ q (C.comp (i_D_E.comp O.subtype)) (eval (matPt y)) (hmul_sub a)
    rw [show (eval (matPt y)).comp (C.comp (i_D_E.comp O.subtype)) = i_D_E.comp O.subtype from
      RingHom.ext fun r => by simp] at h
    rw [h]; refine congrArg (fun fn => eval₂ _ fn q) (funext fun ⟨bl, i, j⟩ => ?_)
    cases bl
    · simp [hmul_sub, matPt, Matrix.mul_apply]
    · simp [hmul_sub, matPt, Matrix.mul_apply]
  let hmul_subR : ∀ (a : (Matrix (Fin m) (Fin m) E)ˣ),
      Bool × Fin m × Fin m → MvPolynomial (Bool × Fin m × Fin m) E := fun a ⟨bl, i, j⟩ =>
    if bl then ∑ l : Fin m, X (true, i, l) * C (a.val l j)
    else ∑ l : Fin m, C (a.inv i l) * X (false, l, j)
  have hev_mulR : ∀ (y a : (Matrix (Fin m) (Fin m) E)ˣ) (q : MvPolynomial (Bool × Fin m × Fin m) O),
      eval (matPt y) (eval₂ (C.comp (i_D_E.comp O.subtype)) (hmul_subR a) q) =
        eval₂ (i_D_E.comp O.subtype) (matPt (y * a)) q := fun y a q => by
    have h := MvPolynomial.hom_eval₂ q (C.comp (i_D_E.comp O.subtype)) (eval (matPt y)) (hmul_subR a)
    rw [show (eval (matPt y)).comp (C.comp (i_D_E.comp O.subtype)) = i_D_E.comp O.subtype from
      RingHom.ext fun r => by simp] at h
    rw [h]; refine congrArg (fun fn => eval₂ _ fn q) (funext fun ⟨bl, i, j⟩ => ?_)
    cases bl
    · simp [hmul_subR, matPt, Matrix.mul_apply]
    · simp [hmul_subR, matPt, Matrix.mul_apply]
  have hdense_set : ∀ (f : MvPolynomial (Bool × Fin m × Fin m) E),
      (∀ x : H, eval (matPt (ρE x)) f = 0) → ∀ y ∈ G₂_set, eval (matPt y) f = 0 := fun f hf y hy => by
    have hmem := mem_map_J_of_vanish_E i_D_E O π hπ_ne hval_D (fun x => matPt (ρ x)) J hJ_iff f
      (fun x => by
        rw [show (fun z => i_D_E (matPt (ρ x) z)) = matPt (ρE x) from funext fun z => (hρE_pt x z).symm]
        exact hf x)
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun r a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hmem
    rintro _ ⟨q, hq, rfl⟩
    rw [eval_map]; exact hy q hq
  let G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ :=
    { carrier := G₂_set
      one_mem' := fun q hq => by
        have h := (hvan_J q).mp hq 1; rwa [map_one] at h
      mul_mem' := fun {a b} ha hb q hq => by
        rw [← hev_mulL a b q]
        refine hdense_set _ (fun x => ?_) b hb
        rw [hev_mulL, ← hev_mulR a (ρE x) q]
        exact hdense_set _ (fun y => by
          rw [hev_mulR, ← map_mul ρE]; exact (hvan_J q).mp hq (y * x)) a ha
      inv_mem' := fun {a} ha q hq => by
        let invSub : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin m × Fin m) O :=
          fun ⟨bl, i, j⟩ => X (!bl, i, j)
        have hev_inv : ∀ y : (Matrix (Fin m) (Fin m) E)ˣ,
            eval₂ (i_D_E.comp O.subtype) (matPt y) (eval₂ C invSub q) =
              eval₂ (i_D_E.comp O.subtype) (matPt y⁻¹) q := fun y => by
          have h := MvPolynomial.hom_eval₂ q C (eval₂Hom (i_D_E.comp O.subtype) (matPt y)) invSub
          rw [show (eval₂Hom (i_D_E.comp O.subtype) (matPt y)).comp C = i_D_E.comp O.subtype from
            RingHom.ext fun r => by simp] at h
          change eval₂Hom (i_D_E.comp O.subtype) (matPt y) (eval₂ C invSub q) = _
          rw [h]; refine congrArg (fun fn => eval₂ _ fn q) (funext fun ⟨bl, i, j⟩ => ?_)
          cases bl <;> simp [invSub, matPt]
        rw [← hev_inv a]
        exact ha _ ((hvan_J _).mpr fun x => by
          rw [hev_inv, ← map_inv ρE]; exact (hvan_J q).mp hq x⁻¹) }
  let ρ₂ : H →* G₂' :=
    { toFun := fun x => ⟨ρE x, fun q hq => (hvan_J q).mp hq x⟩
      map_one' := Subtype.ext (map_one ρE)
      map_mul' := fun x y => Subtype.ext (map_mul ρE x y) }
  choose f_E hf_E using hf_fwd
  choose h_E hh_E using hf_bwd
  obtain ⟨φ, hφ_H, hφ_f, hφ_h⟩ := extend_bipoly_iso P H hHP hP_cl (le_of_eq hdense_P)
    G₂' (MvPolynomial.map (i_D_E.comp O.subtype) '' (J : Set _))
    (fun y => by
      constructor
      · rintro hy _ ⟨q, hq, rfl⟩; rw [eval_map]; exact hy q hq
      · intro hy q hq; have := hy _ ⟨q, hq, rfl⟩; rwa [eval_map] at this)
    ρ₂
    (fun f hf y hy => hdense_set f (fun x => by simpa [ρ₂] using hf x) y hy)
    f_E h_E
    (fun x i => by rw [show (ρ₂ x).val = ρE x from rfl, hρE_pt]; exact hf_E i x)
    (fun x i => by rw [show (ρ₂ x).val = ρE x from rfl, show matPt (ρE x) = fun z => i_D_E (matPt (ρ x) z) from funext (hρE_pt x)]; exact hh_E i x)
  have hG₂_cl : ∀ y : (Matrix (Fin m) (Fin m) E)ˣ, (∀ f ∈ vanIdeal G₂', eval (matPt y) f = 0) → y ∈ G₂' :=
    fun y hy q hq => by
      have hm : MvPolynomial.map (i_D_E.comp O.subtype) q ∈ vanIdeal G₂' := fun g hg => by
        rw [eval_map]; exact hg q hq
      have := hy _ hm; rwa [eval_map] at this
  exact ⟨G₂', φ, f_E, h_E, fun _ => Iff.rfl, fun x => congrArg Subtype.val (hφ_H x), hφ_f, hφ_h,
    fun f hf y hy => hdense_set f (fun x => by
      rw [show matPt (ρE x) = fun z => i_D_E (matPt (ρ x) z) from funext (hρE_pt x)]
      exact hf x) y hy,
    hG₂_cl,
    irred_transport_bipoly φ f_E hφ_f hP_irr,
    red_transport_charp φ hP_red⟩

end
end V4UMPA
