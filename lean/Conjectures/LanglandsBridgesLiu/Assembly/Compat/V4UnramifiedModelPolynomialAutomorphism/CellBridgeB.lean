-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.CellBridgeB.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 94b265932ccf6fb961a631fbe64aa278b3b3b170c23c4d504455e5e616d905c9.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.CellBridge

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- If `I₁ ⊆ kd[σ]` over a field `kd` and `ι_kd_OL : kd →+* OL`, `i_OL_E : OL →+* E` (injective),
then `(Ideal.map (map (i_OL_E ∘ ι_kd_OL)) I₁) ∩ OL[σ] = Ideal.map (map ι_kd_OL) I₁`. -/
lemma ideal_map_ol_contraction {kd OL E σ : Type} [Field kd] [CommRing OL] [Field E]
    (ι_kd_OL : kd →+* OL) (i_OL_E : OL →+* E) (hi_OL_E : Function.Injective i_OL_E)
    (I₁ : Ideal (MvPolynomial σ kd)) (p : MvPolynomial σ OL)
    (hp : MvPolynomial.map i_OL_E p ∈ Ideal.map (MvPolynomial.map (i_OL_E.comp ι_kd_OL)) I₁) :
    p ∈ Ideal.map (MvPolynomial.map ι_kd_OL) I₁ := by
  classical
  letI : Algebra kd OL := ι_kd_OL.toAlgebra
  letI : Algebra OL E := i_OL_E.toAlgebra
  letI : Algebra kd E := (i_OL_E.comp ι_kd_OL).toAlgebra
  haveI : IsScalarTower kd OL E := IsScalarTower.of_algebraMap_eq' rfl
  let b_OL := Module.Basis.ofVectorSpace kd OL
  let R_sub : Submodule kd E := LinearMap.range ((Algebra.linearMap OL E).restrictScalars kd)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl R_sub
  let proj : E →ₗ[kd] R_sub := Submodule.linearProjOfIsCompl R_sub W hW
  let e_R : OL ≃ₗ[kd] R_sub := LinearEquiv.ofInjective ((Algebra.linearMap OL E).restrictScalars kd) hi_OL_E
  let f : Module.Basis.ofVectorSpaceIndex kd OL → E →ₗ[kd] kd := fun i =>
    (b_OL.coord i).comp (e_R.symm.toLinearMap.comp proj)
  have hf_apply : ∀ i (x : OL), f i (i_OL_E x) = b_OL.repr x i := fun i x => by
    have hproj : proj (i_OL_E x) = e_R x := by
      change Submodule.linearProjOfIsCompl R_sub W hW (e_R x : E) = e_R x
      exact Submodule.linearProjOfIsCompl_apply_left hW (e_R x)
    change b_OL.coord i (e_R.symm (proj (i_OL_E x))) = b_OL.repr x i
    rw [hproj, e_R.symm_apply_apply]; rfl
  have hf_smul : ∀ i (a : kd) (x : E), f i ((i_OL_E.comp ι_kd_OL) a * x) = a * f i x := fun i a x =>
    (f i).map_smul a x
  -- Decompose `p` in `b_OL`!
  let S_idx : Finset (Module.Basis.ofVectorSpaceIndex kd OL) :=
    p.support.biUnion fun μ => (b_OL.repr (p.coeff μ)).support
  let p_coord : Module.Basis.ofVectorSpaceIndex kd OL → MvPolynomial σ kd :=
    fun i => mapCoeff (f i).toAddMonoidHom (MvPolynomial.map i_OL_E p)
  have hp_mem : ∀ i, p_coord i ∈ I₁ := fun i =>
    coord_proj_mem_ideal_map (i_OL_E.comp ι_kd_OL) I₁ (f i).toAddMonoidHom (hf_smul i) _ hp
  have hp_eq : p = ∑ i ∈ S_idx, C (b_OL i) * MvPolynomial.map ι_kd_OL (p_coord i) := by
    ext μ
    rw [coeff_sum]
    have hRHS : ∑ i ∈ S_idx, (C (b_OL i) * MvPolynomial.map ι_kd_OL (p_coord i)).coeff μ =
        ∑ i ∈ S_idx, (b_OL.repr (p.coeff μ) i) • b_OL i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_C_mul, coeff_map, show (p_coord i).coeff μ = b_OL.repr (p.coeff μ) i by
        dsimp only [p_coord]; rw [coeff_mapCoeff, coeff_map]
        exact hf_apply i (p.coeff μ)]
      rw [Algebra.smul_def, mul_comm]; rfl
    rw [hRHS]
    by_cases hμ : μ ∈ p.support
    · have hsub : (b_OL.repr (p.coeff μ)).support ⊆ S_idx :=
        fun i hi => Finset.mem_biUnion.mpr ⟨μ, hμ, hi⟩
      rw [← Finset.sum_subset hsub (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])]
      exact (b_OL.linearCombination_repr (p.coeff μ)).symm
    · simp [notMem_support_iff.mp hμ]
  rw [hp_eq]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hp_mem i))

/-- Construct `e_res : ResidueField OL ≃+* kd` compatible with `red : OL →+* k`, `ι_kd_OL`, `ι_kd_k`. -/
lemma residueEquiv_of_red {kd OL k : Type} [Field kd] [CommRing OL] [IsDomain OL]
    [IsDiscreteValuationRing OL] [Field k]
    {πL : OL} (hπL : Irreducible πL)
    (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x)
    (ι_kd_OL : kd →+* OL) (ι_kd_k : kd →+* k)
    (hcomm : ∀ z : kd, red (ι_kd_OL z) = ι_kd_k z)
    (hred_surj : ∀ z : OL, ∃ a : kd, red z = ι_kd_k a) :
    ∃ e_res : ResidueField OL ≃+* kd,
      (∀ x : OL, ι_kd_k (e_res (residue OL x)) = red x) ∧
      (∀ z : kd, e_res.symm z = residue OL (ι_kd_OL z)) := by
  let f : kd →+* ResidueField OL := (residue OL).comp ι_kd_OL
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := hred_surj x
    refine ⟨a, ?_⟩
    have h0 : red (x - ι_kd_OL a) = 0 := by rw [map_sub, ha, hcomm a, sub_self]
    have hdvd : πL ∣ x - ι_kd_OL a := (hred_ker _).mp h0
    have hmem : x - ι_kd_OL a ∈ maximalIdeal OL := by
      rw [hπL.maximalIdeal_eq, Ideal.mem_span_singleton]; exact hdvd
    exact (sub_eq_zero.mp (by change residue OL (x - ι_kd_OL a) = 0; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)).symm
  let e_inv : kd ≃+* ResidueField OL := RingEquiv.ofBijective f ⟨f.injective, hsurj⟩
  let e_res : ResidueField OL ≃+* kd := e_inv.symm
  refine ⟨e_res, fun x => ?_, fun z => rfl⟩
  obtain ⟨a, ha⟩ := hred_surj x
  have h0 : red (x - ι_kd_OL a) = 0 := by rw [map_sub, ha, hcomm a, sub_self]
  have hdvd : πL ∣ x - ι_kd_OL a := (hred_ker _).mp h0
  have hmem : x - ι_kd_OL a ∈ maximalIdeal OL := by
    rw [hπL.maximalIdeal_eq, Ideal.mem_span_singleton]; exact hdvd
  have hres : residue OL x = f a :=
    sub_eq_zero.mp (by change residue OL (x - ι_kd_OL a) = 0; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  rw [hres, show e_res (f a) = a from e_inv.symm_apply_apply a, ha]

/-- Main cell-bridge coefficient descent theorem: descends a bi-polynomial isomorphism
`ψ : G₁_E ≃* G₂'` matching `(torUnit, U, V)` to `OL`-polynomials `f, h`, while recording
exact ideal compatibility `eval₂ C h q ∈ I₁_OL` and `eval₂ C f p ∈ J₂_OL` for Domino 3! -/
theorem cell_bridge_descent
    {kd OL L E k : Type} [Field kd] [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [Field L] [Field E] [IsAlgClosed E] [Field k] [IsAlgClosed k]
    (i_OL_L : OL →+* L) (i_L_E : L →+* E)
    (hi_OL_L : Function.Injective i_OL_L) (hi_L_E : Function.Injective i_L_E)
    (hL_frac : ∀ x : L, ∃ a b : OL, b ≠ 0 ∧ x = i_OL_L a / i_OL_L b)
    {πL : OL} (hπL : Irreducible πL)
    (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x)
    (ι_kd_OL : kd →+* OL) (ι_kd_k : kd →+* k)
    (hcomm : ∀ z : kd, red (ι_kd_OL z) = ι_kd_k z)
    (hred_surj : ∀ z : OL, ∃ a : kd, red z = ι_kd_k a)
    {n m r K : ℕ}
    (G₁_E : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (G₁_k : Subgroup (Matrix (Fin n) (Fin n) k)ˣ)
    (I₁_kd : Ideal (MvPolynomial (Bool × Fin n × Fin n) kd))
    (hI₁_E : vanIdeal G₁_E = Ideal.map (MvPolynomial.map ((i_L_E.comp i_OL_L).comp ι_kd_OL)) I₁_kd)
    (hI₁_k : vanIdeal G₁_k = Ideal.map (MvPolynomial.map ι_kd_k) I₁_kd)
    (w₁ : Fin n → Fin r → ℤ)
    (U₁ V₁ : Fin K → (Matrix (Fin n) (Fin n) (Polynomial kd))ˣ)
    (hG₁E_T : ∀ s, torUnit w₁ s ∈ G₁_E)
    (hG₁E_U : ∀ c x, evalPolyUnit ((i_L_E.comp i_OL_L).comp ι_kd_OL) (U₁ c) x ∈ G₁_E)
    (hG₁E_V : ∀ c x, evalPolyUnit ((i_L_E.comp i_OL_L).comp ι_kd_OL) (V₁ c) x ∈ G₁_E)
    (hG₁E_U0 : ∀ c, evalPolyUnit ((i_L_E.comp i_OL_L).comp ι_kd_OL) (U₁ c) 0 = 1)
    (hG₁E_V0 : ∀ c, evalPolyUnit ((i_L_E.comp i_OL_L).comp ι_kd_OL) (V₁ c) 0 = 1)
    (hG₁E_Un : ∀ c x, (evalPolyUnit ((i_L_E.comp i_OL_L).comp ι_kd_OL) (U₁ c) x)⁻¹ =
      evalPolyUnit ((i_L_E.comp i_OL_L).comp ι_kd_OL) (U₁ c) (-x))
    (hG₁E_Vn : ∀ c x, (evalPolyUnit ((i_L_E.comp i_OL_L).comp ι_kd_OL) (V₁ c) x)⁻¹ =
      evalPolyUnit ((i_L_E.comp i_OL_L).comp ι_kd_OL) (V₁ c) (-x))
    (hG₁E_dense : ∀ p : MvPolynomial (Bool × Fin n × Fin n) E,
      (∀ g ∈ Subgroup.closure
        ({g | ∃ s, g = torUnit w₁ s} ∪
         {g | ∃ c x, g = evalPolyUnit ((i_L_E.comp i_OL_L).comp ι_kd_OL) (U₁ c) x ∨
                     g = evalPolyUnit ((i_L_E.comp i_OL_L).comp ι_kd_OL) (V₁ c) x}),
        eval (matPt g) p = 0) → p ∈ vanIdeal G₁_E)
    (hG₁k_T : ∀ s, torUnit w₁ s ∈ G₁_k)
    (hG₁k_U : ∀ c x, evalPolyUnit ι_kd_k (U₁ c) x ∈ G₁_k)
    (hG₁k_V : ∀ c x, evalPolyUnit ι_kd_k (V₁ c) x ∈ G₁_k)
    (hG₁k_U0 : ∀ c, evalPolyUnit ι_kd_k (U₁ c) 0 = 1)
    (hG₁k_V0 : ∀ c, evalPolyUnit ι_kd_k (V₁ c) 0 = 1)
    (hG₁k_Un : ∀ c x, (evalPolyUnit ι_kd_k (U₁ c) x)⁻¹ = evalPolyUnit ι_kd_k (U₁ c) (-x))
    (hG₁k_Vn : ∀ c x, (evalPolyUnit ι_kd_k (V₁ c) x)⁻¹ = evalPolyUnit ι_kd_k (V₁ c) (-x))
    (hG₁k_dense : ∀ p : MvPolynomial (Bool × Fin n × Fin n) k,
      (∀ g ∈ Subgroup.closure
        ({g | ∃ s, g = torUnit w₁ s} ∪
         {g | ∃ c x, g = evalPolyUnit ι_kd_k (U₁ c) x ∨ g = evalPolyUnit ι_kd_k (V₁ c) x}),
        eval (matPt g) p = 0) → p ∈ vanIdeal G₁_k)
    (G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (R₂ : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (J₂_OL : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL))
    (hJ₂_E_iff : ∀ q, q ∈ J₂_OL ↔ ∀ g ∈ G₂', eval₂ (i_L_E.comp i_OL_L) (matPtL g) q = 0)
    (hvan_G₂' : vanIdeal G₂' = Ideal.map (MvPolynomial.map (i_L_E.comp i_OL_L)) J₂_OL)
    (hvan_R₂ : vanIdeal R₂ = Ideal.map (MvPolynomial.map red) J₂_OL)
    (w₂ : Fin m → Fin r → ℤ)
    (U₂ V₂ : Fin K → (Matrix (Fin m) (Fin m) (Polynomial OL))ˣ)
    (hG₂E_T : ∀ s, torUnit w₂ s ∈ G₂')
    (hG₂E_U : ∀ c x, evalPolyUnit (i_L_E.comp i_OL_L) (U₂ c) x ∈ G₂')
    (hG₂E_V : ∀ c x, evalPolyUnit (i_L_E.comp i_OL_L) (V₂ c) x ∈ G₂')
    (hG₂E_U0 : ∀ c, evalPolyUnit (i_L_E.comp i_OL_L) (U₂ c) 0 = 1)
    (hG₂E_V0 : ∀ c, evalPolyUnit (i_L_E.comp i_OL_L) (V₂ c) 0 = 1)
    (hG₂E_Un : ∀ c x, (evalPolyUnit (i_L_E.comp i_OL_L) (U₂ c) x)⁻¹ = evalPolyUnit (i_L_E.comp i_OL_L) (U₂ c) (-x))
    (hG₂E_Vn : ∀ c x, (evalPolyUnit (i_L_E.comp i_OL_L) (V₂ c) x)⁻¹ = evalPolyUnit (i_L_E.comp i_OL_L) (V₂ c) (-x))
    (hG₂E_dense : ∀ p : MvPolynomial (Bool × Fin m × Fin m) E,
      (∀ g ∈ Subgroup.closure
        ({g | ∃ s, g = torUnit w₂ s} ∪
         {g | ∃ c x, g = evalPolyUnit (i_L_E.comp i_OL_L) (U₂ c) x ∨
                     g = evalPolyUnit (i_L_E.comp i_OL_L) (V₂ c) x}),
        eval (matPt g) p = 0) → p ∈ vanIdeal G₂')
    (hR₂_T : ∀ s, torUnit w₂ s ∈ R₂)
    (hR₂_U : ∀ c x, evalPolyUnit red (U₂ c) x ∈ R₂)
    (hR₂_V : ∀ c x, evalPolyUnit red (V₂ c) x ∈ R₂)
    (hR₂_U0 : ∀ c, evalPolyUnit red (U₂ c) 0 = 1)
    (hR₂_V0 : ∀ c, evalPolyUnit red (V₂ c) 0 = 1)
    (hR₂_Un : ∀ c x, (evalPolyUnit red (U₂ c) x)⁻¹ = evalPolyUnit red (U₂ c) (-x))
    (hR₂_Vn : ∀ c x, (evalPolyUnit red (V₂ c) x)⁻¹ = evalPolyUnit red (V₂ c) (-x))
    (hR₂_dense : ∀ p : MvPolynomial (Bool × Fin m × Fin m) k,
      (∀ g ∈ Subgroup.closure
        ({g | ∃ s, g = torUnit w₂ s} ∪
         {g | ∃ c x, g = evalPolyUnit red (U₂ c) x ∨ g = evalPolyUnit red (V₂ c) x}),
        eval (matPt g) p = 0) → p ∈ vanIdeal R₂)
    (ψ : G₁_E ≃* G₂')
    (hψ_poly : ∀ i, ∃ Q : MvPolynomial (Bool × Fin n × Fin n) E,
      ∀ x : G₁_E, matPt (ψ x).val i = eval (matPt x.val) Q)
    (hψ_inv_poly : ∀ i, ∃ P : MvPolynomial (Bool × Fin m × Fin m) E,
      ∀ y : G₂', matPt (ψ.symm y).val i = eval (matPt y.val) P)
    (hψ_T : ∀ s, (ψ ⟨torUnit w₁ s, hG₁E_T s⟩).val = torUnit w₂ s)
    (hψ_U : ∀ c x, (ψ ⟨evalPolyUnit ((i_L_E.comp i_OL_L).comp ι_kd_OL) (U₁ c) x, hG₁E_U c x⟩).val =
      evalPolyUnit (i_L_E.comp i_OL_L) (U₂ c) x)
    (hψ_V : ∀ c x, (ψ ⟨evalPolyUnit ((i_L_E.comp i_OL_L).comp ι_kd_OL) (V₁ c) x, hG₁E_V c x⟩).val =
      evalPolyUnit (i_L_E.comp i_OL_L) (V₂ c) x) :
    let inclL := i_L_E.comp i_OL_L
    ∃ (f : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) OL)
      (h : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) OL),
      (∀ x : G₁_E, ∀ i, matPt (ψ x).val i = eval₂ inclL (matPt x.val) (h i)) ∧
      (∀ y : G₂', ∀ i, matPt (ψ.symm y).val i = eval₂ inclL (matPt y.val) (f i)) ∧
      (∀ q ∈ J₂_OL, eval₂ C h q ∈ Ideal.map (MvPolynomial.map ι_kd_OL) I₁_kd) ∧
      (∀ p ∈ Ideal.map (MvPolynomial.map ι_kd_OL) I₁_kd, eval₂ C f p ∈ J₂_OL) := by
  classical
  intro inclL
  have hinj : Function.Injective inclL := hi_L_E.comp hi_OL_L
  let i_kd_E := inclL.comp ι_kd_OL
  -- Map `U₁, V₁` and `U₂, V₂` to `OL`, `E`, and `k`.
  let mapU := fun {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
      (W : Fin K → (Matrix (Fin n) (Fin n) (Polynomial R))ˣ) c =>
    Units.map ((Polynomial.mapRingHom φ).mapMatrix.toMonoidHom) (W c)
  let mapU₂ := fun {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
      (W : Fin K → (Matrix (Fin m) (Fin m) (Polynomial R))ˣ) c =>
    Units.map ((Polynomial.mapRingHom φ).mapMatrix.toMonoidHom) (W c)
  have hev_map : ∀ {R T : Type} [CommRing R] [Field T] {s : ℕ} (φ : R →+* T)
      (u : (Matrix (Fin s) (Fin s) (Polynomial R))ˣ) (x : T),
      evalPolyUnit (RingHom.id T) (Units.map ((Polynomial.mapRingHom φ).mapMatrix.toMonoidHom) u) x =
        evalPolyUnit φ u x := fun φ u x => by
    apply Units.ext; apply Matrix.ext; intro i j
    change Polynomial.eval₂ (RingHom.id _) x (Polynomial.map φ (u.val i j)) = Polynomial.eval₂ φ x (u.val i j)
    rw [Polynomial.eval₂_map, RingHom.id_comp]
  let U₁_OL := mapU ι_kd_OL U₁; let V₁_OL := mapU ι_kd_OL V₁
  let U₁_E := mapU i_kd_E U₁; let V₁_E := mapU i_kd_E V₁
  let U₁_k := mapU ι_kd_k U₁; let V₁_k := mapU ι_kd_k V₁
  let U₂_E := mapU₂ inclL U₂; let V₂_E := mapU₂ inclL V₂
  let U₂_k := mapU₂ red U₂; let V₂_k := mapU₂ red V₂
  -- Step 1: Pick a single `M` large enough that all 4 word maps stabilize!
  obtain ⟨M₁, -, hM₁⟩ := word_stabilizes_to_vanIdeal G₁_E w₁ U₁_E V₁_E hG₁E_T
    (fun c x => by dsimp only [U₁_E, mapU]; rw [hev_map]; exact hG₁E_U c x)
    (fun c x => by dsimp only [V₁_E, mapU]; rw [hev_map]; exact hG₁E_V c x)
    (fun c => by dsimp only [U₁_E, mapU]; rw [hev_map]; exact hG₁E_U0 c)
    (fun c => by dsimp only [V₁_E, mapU]; rw [hev_map]; exact hG₁E_V0 c)
    (fun c x => by dsimp only [U₁_E, mapU]; rw [hev_map, hev_map]; exact hG₁E_Un c x)
    (fun c x => by dsimp only [V₁_E, mapU]; rw [hev_map, hev_map]; exact hG₁E_Vn c x)
    (fun p hp => hG₁E_dense p fun g hg => hp g (by
      simpa only [U₁_E, V₁_E, mapU, hev_map] using hg))
  obtain ⟨M₂, -, hM₂⟩ := word_stabilizes_to_vanIdeal G₁_k w₁ U₁_k V₁_k hG₁k_T
    (fun c x => by dsimp only [U₁_k, mapU]; rw [hev_map]; exact hG₁k_U c x)
    (fun c x => by dsimp only [V₁_k, mapU]; rw [hev_map]; exact hG₁k_V c x)
    (fun c => by dsimp only [U₁_k, mapU]; rw [hev_map]; exact hG₁k_U0 c)
    (fun c => by dsimp only [V₁_k, mapU]; rw [hev_map]; exact hG₁k_V0 c)
    (fun c x => by dsimp only [U₁_k, mapU]; rw [hev_map, hev_map]; exact hG₁k_Un c x)
    (fun c x => by dsimp only [V₁_k, mapU]; rw [hev_map, hev_map]; exact hG₁k_Vn c x)
    (fun p hp => hG₁k_dense p fun g hg => hp g (by
      simpa only [U₁_k, V₁_k, mapU, hev_map] using hg))
  obtain ⟨M₃, -, hM₃⟩ := word_stabilizes_to_vanIdeal G₂' w₂ U₂_E V₂_E hG₂E_T
    (fun c x => by dsimp only [U₂_E, mapU₂]; rw [hev_map]; exact hG₂E_U c x)
    (fun c x => by dsimp only [V₂_E, mapU₂]; rw [hev_map]; exact hG₂E_V c x)
    (fun c => by dsimp only [U₂_E, mapU₂]; rw [hev_map]; exact hG₂E_U0 c)
    (fun c => by dsimp only [V₂_E, mapU₂]; rw [hev_map]; exact hG₂E_V0 c)
    (fun c x => by dsimp only [U₂_E, mapU₂]; rw [hev_map, hev_map]; exact hG₂E_Un c x)
    (fun c x => by dsimp only [V₂_E, mapU₂]; rw [hev_map, hev_map]; exact hG₂E_Vn c x)
    (fun p hp => hG₂E_dense p fun g hg => hp g (by
      simpa only [U₂_E, V₂_E, mapU₂, hev_map] using hg))
  obtain ⟨M₄, -, hM₄⟩ := word_stabilizes_to_vanIdeal R₂ w₂ U₂_k V₂_k hR₂_T
    (fun c x => by dsimp only [U₂_k, mapU₂]; rw [hev_map]; exact hR₂_U c x)
    (fun c x => by dsimp only [V₂_k, mapU₂]; rw [hev_map]; exact hR₂_V c x)
    (fun c => by dsimp only [U₂_k, mapU₂]; rw [hev_map]; exact hR₂_U0 c)
    (fun c => by dsimp only [V₂_k, mapU₂]; rw [hev_map]; exact hR₂_V0 c)
    (fun c x => by dsimp only [U₂_k, mapU₂]; rw [hev_map, hev_map]; exact hR₂_Un c x)
    (fun c x => by dsimp only [V₂_k, mapU₂]; rw [hev_map, hev_map]; exact hR₂_Vn c x)
    (fun p hp => hR₂_dense p fun g hg => hp g (by
      simpa only [U₂_k, V₂_k, mapU₂, hev_map] using hg))
  let M : ℕ := max (max M₁ M₂) (max M₃ M₄)
  have h1E_eq : vanWord w₁ U₁_E V₁_E M = vanIdeal G₁_E := hM₁ M (le_trans (le_max_left _ _) (le_max_left _ _))
  have h1k_eq : vanWord w₁ U₁_k V₁_k M = vanIdeal G₁_k := hM₂ M (le_trans (le_max_right _ _) (le_max_left _ _))
  have h2E_eq : vanWord w₂ U₂_E V₂_E M = vanIdeal G₂' := hM₃ M (le_trans (le_max_left _ _) (le_max_right _ _))
  have h2k_eq : vanWord w₂ U₂_k V₂_k M = vanIdeal R₂ := hM₄ M (le_trans (le_max_right _ _) (le_max_right _ _))
  -- Step 2: `ψ` sends `wordGroup₁ M t a` to `wordGroup₂ M t a`!
  have hψ_word : ∀ (t : Fin (M * r) → Eˣ) (a : Fin M × Bool × Fin K → E),
      ∃ g₁ : G₁_E, g₁.val = wordGroup (RingHom.id E) w₁ U₁_E V₁_E M t a ∧
        (ψ g₁).val = wordGroup (RingHom.id E) w₂ U₂_E V₂_E M t a := fun t a => by
    have hfold : ∀ {α : Type} (l : List α) (f₁ : α → (Matrix (Fin n) (Fin n) E)ˣ)
        (f₂ : α → (Matrix (Fin m) (Fin m) E)ˣ),
        (∀ x ∈ l, ∃ g : G₁_E, g.val = f₁ x ∧ (ψ g).val = f₂ x) →
        ∃ g : G₁_E, g.val = l.foldl (fun u x => u * f₁ x) 1 ∧ (ψ g).val = l.foldl (fun u x => u * f₂ x) 1 := by
      intro α l f₁ f₂ hf
      suffices ∀ (acc₁ : G₁_E),
          l.foldl (fun u x => u * f₁ x) acc₁.val ∈ G₁_E ∧
          ∀ g : G₁_E, g.val = l.foldl (fun u x => u * f₁ x) acc₁.val →
            (ψ g).val = l.foldl (fun u x => u * f₂ x) (ψ acc₁).val by
        obtain ⟨hm, he⟩ := this 1
        exact ⟨⟨_, hm⟩, rfl, (he ⟨_, hm⟩ rfl).trans (by rw [map_one]; rfl)⟩
      induction l with
      | nil =>
        intro acc₁
        refine ⟨acc₁.2, fun g hg => ?_⟩
        have : g = acc₁ := Subtype.ext hg; rw [this]; rfl
      | cons x l ih =>
        intro acc₁
        obtain ⟨gx, hgx1, hgx2⟩ := hf x (List.mem_cons_self ..)
        obtain ⟨hm, he⟩ := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) (acc₁ * gx)
        simp only [List.foldl_cons]
        refine ⟨by simpa [hgx1] using hm, fun g hg => ?_⟩
        rw [show (ψ acc₁).val * f₂ x = (ψ (acc₁ * gx)).val by
          rw [map_mul]; change (ψ acc₁).val * f₂ x = (ψ acc₁).val * (ψ gx).val; rw [hgx2]]
        exact he g (by simpa [hgx1] using hg)
    refine hfold (List.finRange M) _ _ fun j _ => ?_
    obtain ⟨gu, hgu1, hgu2⟩ := hfold (List.finRange K) _ _ fun c _ =>
      ⟨⟨evalPolyUnit i_kd_E (U₁ c) (a (j, false, c)), hG₁E_U c _⟩,
       (hev_map i_kd_E (U₁ c) _).symm,
       (hψ_U c _).trans (hev_map inclL (U₂ c) _).symm⟩
    obtain ⟨gv, hgv1, hgv2⟩ := hfold (List.finRange K) _ _ fun c _ =>
      ⟨⟨evalPolyUnit i_kd_E (V₁ c) (a (j, true, c)), hG₁E_V c _⟩,
       (hev_map i_kd_E (V₁ c) _).symm,
       (hψ_V c _).trans (hev_map inclL (V₂ c) _).symm⟩
    let tj := fun l => t ((wordFinEquiv r M).symm (j, l))
    refine ⟨⟨torUnit w₁ tj, hG₁E_T tj⟩ * (gu * gv),
      by change torUnit w₁ tj * (gu.val * gv.val) = _; rw [hgu1, hgv1]; rfl,
      by rw [map_mul, map_mul]; change (ψ ⟨torUnit w₁ tj, hG₁E_T tj⟩).val * ((ψ gu).val * (ψ gv).val) = _
         rw [hψ_T tj, hgu2, hgv2]; rfl⟩
  -- Step 3: Build `e_res : ResidueField OL ≃+* kd` and helper for `map_clrWord`.
  obtain ⟨e_res, he_res, he_res_symm⟩ := residueEquiv_of_red hπL red hred_ker ι_kd_OL ι_kd_k hcomm hred_surj
  have hcomp_U1_E : (fun c => Units.map ((Polynomial.mapRingHom inclL).mapMatrix.toMonoidHom) (U₁_OL c)) = U₁_E := by
    funext c; apply Units.ext; apply Matrix.ext; intro i j
    change Polynomial.map inclL (Polynomial.map ι_kd_OL ((U₁ c).val i j)) = Polynomial.map i_kd_E ((U₁ c).val i j)
    rw [Polynomial.map_map]
  have hcomp_V1_E : (fun c => Units.map ((Polynomial.mapRingHom inclL).mapMatrix.toMonoidHom) (V₁_OL c)) = V₁_E := by
    funext c; apply Units.ext; apply Matrix.ext; intro i j
    change Polynomial.map inclL (Polynomial.map ι_kd_OL ((V₁ c).val i j)) = Polynomial.map i_kd_E ((V₁ c).val i j)
    rw [Polynomial.map_map]
  have hcomp_U1_k : (fun c => Units.map ((Polynomial.mapRingHom red).mapMatrix.toMonoidHom) (U₁_OL c)) = U₁_k := by
    funext c; apply Units.ext; apply Matrix.ext; intro i j
    change Polynomial.map red (Polynomial.map ι_kd_OL ((U₁ c).val i j)) = Polynomial.map ι_kd_k ((U₁ c).val i j)
    rw [Polynomial.map_map, show red.comp ι_kd_OL = ι_kd_k from RingHom.ext hcomm]
  have hcomp_V1_k : (fun c => Units.map ((Polynomial.mapRingHom red).mapMatrix.toMonoidHom) (V₁_OL c)) = V₁_k := by
    funext c; apply Units.ext; apply Matrix.ext; intro i j
    change Polynomial.map red (Polynomial.map ι_kd_OL ((V₁ c).val i j)) = Polynomial.map ι_kd_k ((V₁ c).val i j)
    rw [Polynomial.map_map, show red.comp ι_kd_OL = ι_kd_k from RingHom.ext hcomm]
  have hred_eq_res : red = (ι_kd_k.comp e_res.toRingHom).comp (residue OL) :=
    RingHom.ext fun x => (he_res x).symm
  -- Step 4: Descend `h_i : E[Z n] → OL[Z n]` via `descent_to_OL_of_const_ideal`!
  have hh_ex : ∀ i : Bool × Fin m × Fin m,
      ∃ h_i : MvPolynomial (Bool × Fin n × Fin n) OL,
        ∀ x : G₁_E, matPt (ψ x).val i = eval₂ inclL (matPt x.val) h_i := fun i => by
    obtain ⟨Q_E, hQ_E⟩ := hψ_poly i
    let Q_OL : MvPolynomial (WordVar r K M) OL := normTS ((wordPair w₂ U₂ V₂ M).pt i)
    have hPQ : clrWord w₁ U₁_E V₁_E M Q_E = MvPolynomial.map inclL Q_OL := by
      have hR : MvPolynomial.map inclL Q_OL = normTS ((wordPair w₂ U₂_E V₂_E M).pt i) := by
        dsimp only [Q_OL]; rw [map_normTS]; congr 1
        have hwp := map_wordPair inclL w₂ U₂ V₂ M
        rcases i with ⟨bl, u, v⟩; cases bl
        · exact congrArg (fun A : WordPair E m r K M => A.inv u v) hwp
        · exact congrArg (fun A : WordPair E m r K M => A.val u v) hwp
      rw [hR]; unfold clrWord
      have hsub0 : normTS (eval₂ C (wordPair w₁ U₁_E V₁_E M).pt Q_E - (wordPair w₂ U₂_E V₂_E M).pt i) = 0 := by
        rw [normTS_eq_zero_iff_eval]; intro t a
        rw [map_sub]
        obtain ⟨g₁, hg₁, hψg⟩ := hψ_word t a
        have h1 : eval (laurentPt t a) (eval₂ C (wordPair w₁ U₁_E V₁_E M).pt Q_E) = eval (matPt g₁.val) Q_E := by
          have h := MvPolynomial.hom_eval₂ Q_E C (eval₂Hom (RingHom.id E) (laurentPt t a)) (wordPair w₁ U₁_E V₁_E M).pt
          rw [show (eval₂Hom (RingHom.id E) (laurentPt t a)).comp C = RingHom.id E from RingHom.ext fun c => by simp] at h
          change eval₂Hom (RingHom.id E) (laurentPt t a) _ = _
          rw [h, show (fun z => eval₂Hom (RingHom.id E) (laurentPt t a) ((wordPair w₁ U₁_E V₁_E M).pt z)) =
            matPt (wordGroup (RingHom.id E) w₁ U₁_E V₁_E M t a) from funext (eval_wordPair _ _ _ _ _ _ _), ← hg₁]; rfl
        have h2 : eval (laurentPt t a) ((wordPair w₂ U₂_E V₂_E M).pt i) = matPt (ψ g₁).val i := by
          rw [hψg]; exact eval_wordPair (RingHom.id E) w₂ U₂_E V₂_E M t a i
        rw [h1, h2, hQ_E g₁, sub_self]
      have hneg : normTS (-(wordPair w₂ U₂_E V₂_E M).pt i) = -normTS ((wordPair w₂ U₂_E V₂_E M).pt i) := by
        rw [show -(wordPair w₂ U₂_E V₂_E M).pt i = C (-1) * (wordPair w₂ U₂_E V₂_E M).pt i by simp,
          normTS_C_mul]; simp
      rw [sub_eq_add_neg, normTS_add, hneg, ← sub_eq_add_neg] at hsub0
      exact eq_of_sub_eq_zero hsub0
    obtain ⟨h_i, hh_mem⟩ := descent_to_OL_of_const_ideal ι_kd_OL i_OL_L i_L_E hi_OL_L hi_L_E hL_frac I₁_kd
      (clrWord w₁ U₁_OL V₁_OL M) (clrWord_add _ _ _ _) (clrWord_smul _ _ _ _)
      (clrWord w₁ U₁_E V₁_E M) (clrWord_add _ _ _ _) (clrWord_smul _ _ _ _)
      (fun p => by rw [map_clrWord, hcomp_U1_E, hcomp_V1_E])
      (fun p hp => by
        change p ∈ Ideal.map (MvPolynomial.map i_kd_E) I₁_kd at hp
        rw [← hI₁_E, ← h1E_eq] at hp; exact hp)
      (fun p hp => by
        change p ∈ Ideal.map (MvPolynomial.map i_kd_E) I₁_kd
        rw [← hI₁_E, ← h1E_eq]; exact hp)
      (fun p hp => by
        obtain ⟨r, hr⟩ : ∃ r : MvPolynomial (Bool × Fin n × Fin n) OL, MvPolynomial.map (residue OL) r = p := by
          have hc : ∀ μ : (Bool × Fin n × Fin n) →₀ ℕ, ∃ a : OL, residue OL a = p.coeff μ :=
            fun μ => Ideal.Quotient.mk_surjective _
          choose cf hcf using hc
          refine ⟨∑ μ ∈ p.support, monomial μ (cf μ), ?_⟩
          ext μ; rw [coeff_map, coeff_sum]
          by_cases hμ : μ ∈ p.support
          · rw [Finset.sum_eq_single μ (fun ν _ hne => by simp [coeff_monomial, hne])
              (fun hm => (hm hμ).elim)]; simp [coeff_monomial, hcf μ]
          · rw [notMem_support_iff.mp hμ, Finset.sum_eq_zero fun ν hν => by
              simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]]; simp
        have h0 : MvPolynomial.map (residue OL) (clrWord w₁ U₁_OL V₁_OL M r) = 0 := hp r hr
        have h0_k : MvPolynomial.map red (clrWord w₁ U₁_OL V₁_OL M r) = 0 := by
          rw [hred_eq_res, ← MvPolynomial.map_map, h0, map_zero]
        rw [map_clrWord, hcomp_U1_k, hcomp_V1_k] at h0_k
        have hmem_k : MvPolynomial.map red r ∈ Ideal.map (MvPolynomial.map ι_kd_k) I₁_kd := by
          rw [← hI₁_k, ← h1k_eq]; exact h0_k
        have hmap_r : MvPolynomial.map red r = MvPolynomial.map ι_kd_k (MvPolynomial.map e_res.toRingHom p) := by
          rw [hred_eq_res, ← MvPolynomial.map_map, hr, MvPolynomial.map_map]
        rw [hmap_r] at hmem_k
        have hmem_kd : MvPolynomial.map e_res.toRingHom p ∈ I₁_kd :=
          ideal_map_contraction ι_kd_k I₁_kd _ hmem_k
        have hmap_eq : MvPolynomial.map e_res.symm.toRingHom (MvPolynomial.map e_res.toRingHom p) = p := by
          rw [MvPolynomial.map_map, show e_res.symm.toRingHom.comp e_res.toRingHom = RingHom.id _ from
            RingHom.ext fun x => e_res.symm_apply_apply x, MvPolynomial.map_id]
        rw [← hmap_eq]
        rw [show (residue OL).comp ι_kd_OL = e_res.symm.toRingHom from
          RingHom.ext fun z => (he_res_symm z).symm]
        exact Ideal.mem_map_of_mem _ hmem_kd)
      Q_E Q_OL hPQ
    refine ⟨h_i, fun x => ?_⟩
    rw [hQ_E x]
    have h0 : eval (matPt x.val) (Q_E - MvPolynomial.map inclL h_i) = 0 := (hI₁_E ▸ hh_mem) x.1 x.2
    rw [map_sub, sub_eq_zero, eval_map] at h0; exact h0
  -- Step 5: Descend `f_i : E[Z m] → OL[Z m]` via `descent_to_OL_of_OL_ideal`!
  have hf_ex : ∀ i : Bool × Fin n × Fin n,
      ∃ f_i : MvPolynomial (Bool × Fin m × Fin m) OL,
        ∀ y : G₂', matPt (ψ.symm y).val i = eval₂ inclL (matPt y.val) f_i := fun i => by
    obtain ⟨P_E, hP_E⟩ := hψ_inv_poly i
    let R_OL : MvPolynomial (WordVar r K M) OL := normTS ((wordPair w₁ U₁_OL V₁_OL M).pt i)
    have hPR : clrWord w₂ U₂_E V₂_E M P_E = MvPolynomial.map inclL R_OL := by
      have hR : MvPolynomial.map inclL R_OL = normTS ((wordPair w₁ U₁_E V₁_E M).pt i) := by
        dsimp only [R_OL]; rw [map_normTS]; congr 1
        have hwp := map_wordPair inclL w₁ U₁_OL V₁_OL M
        rw [hcomp_U1_E, hcomp_V1_E] at hwp
        rcases i with ⟨bl, u, v⟩; cases bl
        · exact congrArg (fun A : WordPair E n r K M => A.inv u v) hwp
        · exact congrArg (fun A : WordPair E n r K M => A.val u v) hwp
      rw [hR]; unfold clrWord
      have hsub0 : normTS (eval₂ C (wordPair w₂ U₂_E V₂_E M).pt P_E - (wordPair w₁ U₁_E V₁_E M).pt i) = 0 := by
        rw [normTS_eq_zero_iff_eval]; intro t a
        rw [map_sub]
        obtain ⟨g₁, hg₁, hψg⟩ := hψ_word t a
        have h1 : eval (laurentPt t a) (eval₂ C (wordPair w₂ U₂_E V₂_E M).pt P_E) = eval (matPt (ψ g₁).val) P_E := by
          have h := MvPolynomial.hom_eval₂ P_E C (eval₂Hom (RingHom.id E) (laurentPt t a)) (wordPair w₂ U₂_E V₂_E M).pt
          rw [show (eval₂Hom (RingHom.id E) (laurentPt t a)).comp C = RingHom.id E from RingHom.ext fun c => by simp] at h
          change eval₂Hom (RingHom.id E) (laurentPt t a) _ = _
          rw [h, show (fun z => eval₂Hom (RingHom.id E) (laurentPt t a) ((wordPair w₂ U₂_E V₂_E M).pt z)) =
            matPt (wordGroup (RingHom.id E) w₂ U₂_E V₂_E M t a) from funext (eval_wordPair _ _ _ _ _ _ _), ← hψg]; rfl
        have h2 : eval (laurentPt t a) ((wordPair w₁ U₁_E V₁_E M).pt i) = matPt g₁.val i := by
          rw [hg₁]; exact eval_wordPair (RingHom.id E) w₁ U₁_E V₁_E M t a i
        rw [h1, h2, ← hP_E (ψ g₁), MulEquiv.symm_apply_apply, sub_self]
      have hneg : normTS (-(wordPair w₁ U₁_E V₁_E M).pt i) = -normTS ((wordPair w₁ U₁_E V₁_E M).pt i) := by
        rw [show -(wordPair w₁ U₁_E V₁_E M).pt i = C (-1) * (wordPair w₁ U₁_E V₁_E M).pt i by simp,
          normTS_C_mul]; simp
      rw [sub_eq_add_neg, normTS_add, hneg, ← sub_eq_add_neg] at hsub0
      exact eq_of_sub_eq_zero hsub0
    obtain ⟨f_i, hf_mem⟩ := descent_to_OL_of_OL_ideal i_OL_L i_L_E hi_OL_L hi_L_E hL_frac hπL J₂_OL
      (clrWord w₂ U₂ V₂ M) (clrWord_add _ _ _ _) (clrWord_smul _ _ _ _)
      (fun p hp => by
        apply MvPolynomial.map_injective inclL hinj
        rw [map_zero, map_clrWord]
        change clrWord w₂ U₂_E V₂_E M (MvPolynomial.map inclL p) = 0
        have : MvPolynomial.map inclL p ∈ vanIdeal G₂' := hvan_G₂' ▸ Ideal.mem_map_of_mem _ hp
        rwa [← h2E_eq] at this)
      (clrWord w₂ U₂_E V₂_E M) (clrWord_add _ _ _ _) (clrWord_smul _ _ _ _)
      (fun p => (map_clrWord inclL w₂ U₂ V₂ M p).symm)
      (fun p hp => by rw [← hvan_G₂', ← h2E_eq] at hp; exact hp)
      (fun p hp => by rw [← hvan_G₂', ← h2E_eq]; exact hp)
      (fun p hp => by
        have h0_k : MvPolynomial.map red (clrWord w₂ U₂ V₂ M p) = 0 := by
          rw [hred_eq_res, ← MvPolynomial.map_map, hp, map_zero]
        rw [map_clrWord] at h0_k
        have hmem_k : MvPolynomial.map red p ∈ Ideal.map (MvPolynomial.map red) J₂_OL := by
          rw [← hvan_R₂, ← h2k_eq]; exact h0_k
        let resKd : OL →+* kd := e_res.toRingHom.comp (residue OL)
        have hred_fac : red = ι_kd_k.comp resKd := RingHom.ext fun x => (he_res x).symm
        let J₂_kd : Ideal (MvPolynomial (Bool × Fin m × Fin m) kd) :=
          Ideal.map (MvPolynomial.map resKd) J₂_OL
        have hmem_kd : MvPolynomial.map ι_kd_k (MvPolynomial.map resKd p) ∈
            Ideal.map (MvPolynomial.map ι_kd_k) J₂_kd := by
          rw [MvPolynomial.map_map, ← hred_fac]
          rw [Ideal.map_map]
          have hfn : (MvPolynomial.map (σ := Bool × Fin m × Fin m) ι_kd_k).comp
              (MvPolynomial.map (σ := Bool × Fin m × Fin m) resKd) =
              MvPolynomial.map (σ := Bool × Fin m × Fin m) red :=
            MvPolynomial.ringHom_ext (fun z => by
              change MvPolynomial.map (σ := Bool × Fin m × Fin m) ι_kd_k (MvPolynomial.map resKd (C z)) =
                MvPolynomial.map (σ := Bool × Fin m × Fin m) red (C z)
              simp [hred_fac]) (fun z => by
              change MvPolynomial.map (σ := Bool × Fin m × Fin m) ι_kd_k (MvPolynomial.map resKd (X z)) =
                MvPolynomial.map (σ := Bool × Fin m × Fin m) red (X z)
              simp)
          rwa [hfn]
        have hp_kd : MvPolynomial.map resKd p ∈ J₂_kd :=
          ideal_map_contraction ι_kd_k J₂_kd _ hmem_kd
        obtain ⟨L_rep, hL_mem, hL_eq⟩ := ideal_map_list_rep resKd J₂_OL hp_kd
        have hlift_L : ∀ L' : List (MvPolynomial (Bool × Fin m × Fin m) kd × MvPolynomial (Bool × Fin m × Fin m) OL),
            (∀ pr ∈ L', pr.2 ∈ J₂_OL) →
            ∃ q ∈ J₂_OL, MvPolynomial.map resKd q = (L'.map fun pr => pr.1 * MvPolynomial.map resKd pr.2).sum := by
          intro L' hL'; induction L' with
          | nil => exact ⟨0, J₂_OL.zero_mem, by simp⟩
          | cons pr L' ih =>
            obtain ⟨q_rest, hqr_mem, hqr_eq⟩ := ih (fun x hx => hL' x (List.mem_cons_of_mem _ hx))
            refine ⟨MvPolynomial.map ι_kd_OL pr.1 * pr.2 + q_rest,
              J₂_OL.add_mem (J₂_OL.mul_mem_left _ (hL' pr (List.mem_cons_self ..))) hqr_mem, ?_⟩
            rw [List.map_cons, List.sum_cons, map_add, map_mul, hqr_eq, MvPolynomial.map_map,
              show resKd.comp ι_kd_OL = RingHom.id kd from RingHom.ext fun z => by
                change e_res (residue OL (ι_kd_OL z)) = z
                rw [← he_res_symm z, e_res.apply_symm_apply],
              MvPolynomial.map_id]
        obtain ⟨q, hq_mem, hq_eq⟩ := hlift_L L_rep hL_mem
        have hdvd_coeff : ∀ μ, πL ∣ (p - q).coeff μ := fun μ =>
          (hred_ker _).mp (by
            rw [hred_fac]; change ι_kd_k (resKd ((p - q).coeff μ)) = 0
            rw [← coeff_map, map_sub, hq_eq, ← hL_eq, sub_self]; simp)
        choose rμ hrμ using hdvd_coeff
        let r : MvPolynomial (Bool × Fin m × Fin m) OL := ∑ μ ∈ (p - q).support, monomial μ (rμ μ)
        refine ⟨r, q, hq_mem, ?_⟩
        ext μ; rw [coeff_C_mul]; dsimp only [r]; rw [coeff_sum]
        by_cases hμ : μ ∈ (p - q).support
        · rw [Finset.sum_eq_single μ (fun ν _ hne => by simp [coeff_monomial, hne])
            (fun hm => (hm hμ).elim)]; simp [coeff_monomial]; exact hrμ μ
        · rw [notMem_support_iff.mp hμ, Finset.sum_eq_zero fun ν hν => by
            simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]]; simp)
      P_E R_OL hPR
    refine ⟨f_i, fun y => ?_⟩
    rw [hP_E y]
    have h0 : eval (matPt y.val) (P_E - MvPolynomial.map inclL f_i) = 0 := (hvan_G₂' ▸ hf_mem) y.1 y.2
    rw [map_sub, sub_eq_zero, eval_map] at h0; exact h0
  choose f hf using hf_ex
  choose h hh using hh_ex
  refine ⟨f, h, fun x i => hh i x, fun y i => hf i y, ?_, ?_⟩
  · intro q hq
    apply ideal_map_ol_contraction ι_kd_OL inclL hinj I₁_kd
    have hvan : MvPolynomial.map inclL (eval₂ C h q) ∈ vanIdeal G₁_E := by
      intro x hx
      have h1 := MvPolynomial.hom_eval₂ q C (MvPolynomial.map inclL) h
      rw [show (MvPolynomial.map inclL).comp C = C.comp inclL from RingHom.ext fun c => map_C inclL c] at h1
      rw [h1]
      have h2 := MvPolynomial.hom_eval₂ q (C.comp inclL) (eval₂Hom (RingHom.id E) (matPt x))
        (fun i => MvPolynomial.map inclL (h i))
      have hc : (eval₂Hom (RingHom.id E) (matPt x)).comp (C.comp inclL) = inclL :=
        RingHom.ext fun c => by simp
      rw [hc] at h2
      change eval₂Hom (RingHom.id E) (matPt x) _ = 0
      rw [h2]
      have hpt : (fun i => eval₂Hom (RingHom.id E) (matPt x) (MvPolynomial.map inclL (h i))) =
          matPtL (ψ ⟨x, hx⟩).val := funext fun i => by
        change eval (matPt x) (MvPolynomial.map inclL (h i)) = matPtL (ψ ⟨x, hx⟩).val i
        rw [eval_map, ← hh i ⟨x, hx⟩]; rfl
      rw [hpt]
      exact (hJ₂_E_iff q).mp hq (ψ ⟨x, hx⟩).val (ψ ⟨x, hx⟩).2
    rwa [hI₁_E] at hvan
  · intro p hp
    rw [hJ₂_E_iff]; intro y hy
    have h1 := MvPolynomial.hom_eval₂ p C (eval₂Hom inclL (matPtL y)) f
    rw [show (eval₂Hom inclL (matPtL y)).comp C = inclL from RingHom.ext fun c => by simp] at h1
    change eval₂Hom inclL (matPtL y) _ = 0
    rw [h1]
    have hpt : (fun i => eval₂Hom inclL (matPtL y) (f i)) = matPt (ψ.symm ⟨y, hy⟩).val :=
      funext fun i => (hf i ⟨y, hy⟩).symm
    rw [hpt]
    have hpE : MvPolynomial.map inclL p ∈ vanIdeal G₁_E := by
      rw [hI₁_E]
      have : Ideal.map (MvPolynomial.map (inclL.comp ι_kd_OL)) I₁_kd =
          Ideal.map (MvPolynomial.map inclL) (Ideal.map (MvPolynomial.map ι_kd_OL) I₁_kd) := by
        rw [Ideal.map_map]
        exact congrArg (fun φ => Ideal.map φ I₁_kd) (RingHom.ext fun q => by
          change MvPolynomial.map (inclL.comp ι_kd_OL) q = MvPolynomial.map inclL (MvPolynomial.map ι_kd_OL q)
          rw [MvPolynomial.map_map])
      rw [this]; exact Ideal.mem_map_of_mem _ hp
    have := hpE (ψ.symm ⟨y, hy⟩).val (ψ.symm ⟨y, hy⟩).2
    rwa [eval_map] at this

end
end V4UMPA
