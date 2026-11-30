import New.Derivatives.Vacuum.MarkedSignedFibrePairing
import New.Reduction.Data.InducedReflexBottom

/-! # The bottom reciprocity pair of the marked stage

When the geometric frame class comes from the bottom field, the frame's
polarized norm descends with it. The resulting bottom pair keeps the chosen
idele and the stage principal correction. -/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety NumberField
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

private theorem principal_descends {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] (b : (𝔸f F)ˣ) (u : Lˣ)
    (h : b.map (finAdeleIncl F L).toMonoidHom = principalIdele u) :
    ∃ π : Fˣ, π.map (algebraMap F L).toMonoidHom = u ∧ principalIdele π = b := by
  have hval : finAdeleIncl F L b.val = algebraMap L (𝔸f L) u.val := congrArg Units.val h
  have fix := (mem_range_finAdeleIncl_iff (K := F) («L» := L)).1 ⟨b.val,hval⟩
  obtain ⟨v,hv⟩ := (IsGalois.mem_range_algebraMap_iff_fixed u.val).2 fun g ↦
    (algebraMap L (𝔸f L)).injective ((adeleMap_algebraMap g.toRingHom u.val).symm.trans (fix g))
  let π := Units.mk0 v (fun hz ↦ u.ne_zero (by rw [← hv,hz,map_zero]))
  refine ⟨π,Units.ext hv,Units.ext (adeleMap_injective (algebraMap F L) ?_)⟩
  exact (adeleMap_algebraMap (algebraMap F L) v).trans ((congrArg (algebraMap L (𝔸f L)) hv).trans hval.symm)

variable {k K : Type} [Field k] [NumberField k] [IsTotallyReal k] [Field K]
    {η : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

/-- A bottom representative of the geometric idele class yields the actual
bottom reciprocity pair, with the same representative and the given principal
correction at the stage. The norm and positivity fields are constructed. -/
theorem exists_bottomCMTransport_of_signedFrame (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    [W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding)]
    [ModuleObj (𝓞 (P.E s)) M.group] (C : GeometricFibreChart η M (P.E s))
    (D : GeometricFibreChart (σ.toRingHom.comp η) M
      (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding))
    (hC : C.IsCMMarked) (hD : D.IsCMMarked) (law : M.line.picClass.ParallelogramLaw)
    (b : (𝔸f P.F)ˣ) (q : (P.E s)ˣ)
    (desc : markedPairFrame (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding (existsUnique_conjugateTorsionUnit σ C D hC hD).choose =
      principalIdele q * b.map (finAdeleIncl P.F (P.E s)).toMonoidHom) :
    ∃ B : BottomCMTransport P σ, B.idele = b ∧
      (show P.E s from @WeilData.j _ _ _ W) * (q.val * star q.val) = (algebraMap P.F (P.E s) B.polarizer.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ := by
  let E := P.E s
  let i := (finAdeleIncl P.F E).toMonoidHom
  let ι := algebraMap P.F E
  let j := Units.mk0 (WeilData.j (E := P.E s)) WeilData.j_ne_zero
  let j' : Eˣ := Units.mk0 (@WeilData.j _ _ _ W) (@WeilData.j_ne_zero _ _ _ W)
  let κ := ((IntrinsicWeil.cyclotomicUnit σ).map (Ô ℚ).subtype.toMonoidHom).map (finAdeleIncl ℚ P.F).toMonoidHom
  let N := (b * star b) / κ
  have norm := signedFrame_mul_star σ C D hC hD law
  change _ * star _ = _ * principalIdele (j/j') at norm
  rw [desc] at norm
  have star_q : star (principalIdele q) = principalIdele (star q) :=
    Units.ext (star_algebraMap_finAdele q.val)
  have star_b : star (b.map i) = (star b).map i :=
    Units.ext (adeleMap_star ι b.val).symm
  have tower : κ.map i = CMType.tateCyclotomicIdele E σ := by
    apply Units.ext
    change adeleMap ι (adeleMap (algebraMap ℚ P.F) _) = adeleMap (algebraMap ℚ E) _
    rw [adeleMap_adeleMap]
    rfl
  have hn : N.map i = principalIdele ((j/j')/(q*star q)) := by
    change (Units.map i) ((b * star b) / κ) = _
    rw [map_div, map_mul, tower, map_div, map_mul]
    rw [star_mul',star_q,star_b] at norm
    apply (div_eq_div_iff_mul_eq_mul).2
    calc
      _ = (principalIdele q * b.map i) * (principalIdele (star q) * (star b).map i) := by ac_rfl
      _ = _ := by simpa only [mul_comm] using norm
  obtain ⟨π,hπ,hN⟩ := principal_descends N _ hn
  have jp : (show P.E s from @WeilData.j _ _ _ W) * (q.val * star q.val) = (ι π.val)⁻¹ * ι P.j₀ := by
    have eq : j' * (q * star q) = (π.map ι.toMonoidHom)⁻¹ * j := by
      rw [hπ]
      simp [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]
    have hj : j.val = ι P.j₀ := Parameters.weilData_j_eq (P := P) (s := s)
    have hj' : j'.val = (show E from @WeilData.j _ _ _ W) := rfl
    rw [← hj, ← hj']
    have he := congrArg Units.val eq
    rw [Units.val_mul,Units.val_mul,Units.coe_star,Units.val_mul,Units.val_inv_eq_inv_val] at he
    exact he
  have norm₀ : b.val * star b.val = finAdeleIncl ℚ P.F (IntrinsicWeil.cyclotomicUnit σ).val.val *
      algebraMap P.F (𝔸f P.F) π.val := by
    have eq : principalIdele π * κ = b * star b := (div_eq_iff_eq_mul.mp hN.symm).symm
    exact (congrArg Units.val (eq.symm.trans (mul_comm ..)))
  refine ⟨⟨π,b,norm₀,?_⟩,rfl,jp⟩
  intro φ hφ
  let : Algebra P.F ℂ := φ.toAlgebra
  let ρ := (IsAlgClosed.lift : P.E s →ₐ[P.F] ℂ)
  have rpos : 0 < (ρ (P.rE s)).im := by
    rw [Parameters.rE, ρ.commutes]
    exact hφ
  have mark := P.embOfPlace_eq_of_mk_eq s (φ := ρ.toRingHom) rfl rpos
  let w := placeEquivOfRingEquiv (P.E s) σ (InfinitePlace.mk ρ.toRingHom)
  let φ' := (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.Φ w
  have compat (x : P.F) : φ' (ι x) = σ (φ x) := by
    rw [show φ' (ι x) = σ (Φ (InfinitePlace.mk ρ.toRingHom) (ι x)) from
      (CMType.conjBy_Phi σ _ _).symm]
    exact congrArg σ ((RingHom.congr_fun mark.symm _).trans (ρ.commutes _))
  rw [← compat, map_mul ι, map_inv₀, ← jp, map_mul, map_mul, map_star_complex]
  have prod : φ' q.val * star (φ' q.val) = (Complex.normSq (φ' q.val) : ℂ) := by
    exact Complex.mul_conj _
  rw [prod, Complex.mul_im]
  have hjpos : 0 < (φ' (show E from @WeilData.j _ _ _ W)).im := @WeilData.im_pos _ _ _ W w
  simpa only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add] using mul_pos hjpos (Complex.normSq_pos.2 ((map_ne_zero φ').2 q.ne_zero))

/-- On the reflex-field subgroup, the marked ray comparison supplies the chosen
bottom idele for the raw endpoint and its one principal correction at the
physical stage. Extension of the selected bottom idele is the full reflex norm. -/
theorem exists_bottomCMTransport_of_reflexRay (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    [W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding)]
    [ModuleObj (𝓞 (P.E s)) M.group] (C : GeometricFibreChart η M (P.E s))
    (D : GeometricFibreChart (σ.toRingHom.comp η) M
      (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding))
    (hC : C.IsCMMarked) (hD : D.IsCMMarked) (law : M.line.picClass.ParallelogramLaw)
    (hσ : ∀ x : CMType.reflexField (P.E s), σ (x.val : ℂ) = (x.val : ℂ))
    (j : P.E s →ₐ[ℚ] galoisClosureC (P.E s)) (a : (𝔸f (CMType.reflexField (P.E s)))ˣ)
    (ha : letI := CMType.tateReflexAlgebra (P.E s)
      artinMap Gal(Ω/(CMType.reflexField (P.E s))) a = CMType.tateRestrictReflex (P.E s) σ hσ)
    (ray : letI := CMType.tateReflexAlgebra (P.E s)
      ∀ (N : ℕ) [NeZero N], QuotientGroup.mk
        (markedPairFrame (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
          (existsUnique_conjugateTorsionUnit σ C D hC hD).choose)⁻¹ =
        CMType.reflexArithmeticClass (P.E s) j N (CMType.tateRestrictReflex (P.E s) σ hσ)) :
    ∃ (B : BottomCMTransport P σ) (q : (P.E s)ˣ),
      B.idele = a.map (P.bottomReflexFiniteNorm s j) ∧
      markedPairFrame (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
        (existsUnique_conjugateTorsionUnit σ C D hC hD).choose =
        principalIdele q * B.idele.map (finAdeleIncl P.F (P.E s)).toMonoidHom ∧
      (show P.E s from @WeilData.j _ _ _ W) * (q.val * star q.val) =
        (algebraMap P.F (P.E s) B.polarizer.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ := by
  let u := (existsUnique_conjugateTorsionUnit σ C D hC hD).choose
  let pe := (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
  obtain ⟨q,hq,_⟩ := CMType.existsUnique_markedPairFrame_reflex j σ hσ a ha pe u ray (by
    intro n hn r
    simpa only [mul_one] using map_markedDivisionPair_on_signedFibres σ C D hC hD law n hn 1
      (algebraMap (𝓞 (P.E s)) (Ô (P.E s)) r))
  rw [← P.map_bottomReflexFiniteNorm s j a] at hq
  obtain ⟨B,hB,hπ⟩ := exists_bottomCMTransport_of_signedFrame P s σ C D hC hD law _ q hq
  exact ⟨B,q,hB,hB.symm ▸ hq,hπ⟩

end ERH.VacuumDescent.CubicalFibreModel
