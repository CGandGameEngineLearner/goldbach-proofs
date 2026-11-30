import Lib.CM.Colmez.CMTransportInvariance
import Lib.CM.Colmez.ChartScalePeriods
import Lib.CM.Colmez.CyclicLatticeTransport
import Lib.CM.Colmez.DegreeBaseChange
import Lib.CM.Colmez.GenericHomTransport
import Lib.CM.Colmez.HodgeDualIsogeny
import Lib.CM.Colmez.HodgeDualTransport
import Lib.CM.Colmez.LieChartInt
import New.Colmez.HodgeDualMember
import New.Derivatives.Vacuum.BottomCMModelConstruction
import New.Derivatives.Vacuum.BottomModelCyclicLie
import New.Derivatives.Vacuum.DualPeriodPairData
import New.Derivatives.Vacuum.DualPeriodPairHom
import New.Derivatives.Vacuum.HodgeDualPeriodTables
import New.Derivatives.Vacuum.MarkedCMScaleConstancy
import New.Derivatives.Vacuum.PrimitiveChartExists
import New.Derivatives.Vacuum.YuanZhangAnalytic
import New.Derivatives.Vacuum.YuanZhangDiscriminant
import New.Derivatives.Vacuum.YuanZhangFaltingsHeight
import New.Derivatives.Vacuum.YuanZhangStageIndex

/-!
# Yuan–Zhang Hodge-Dual Height Bridge (`HodgeDualIsogeny` / `HodgeDualMarked` → `BottomCMModelFamily` & `YuanZhangAveraged`)

Connects `erh-14`'s P1/P2 Hodge-dual height theory (`HodgeDualHeight`, `HodgeDualMarked`,
`HodgeDualIsogeny`, `HodgeDualTypeLattice`, `HodgeDualMember`) directly to `ERH.BottomCMModelFamily`,
`ERH.YuanZhangDiscriminant` (unconditional general-`k` Corollary 2.6 `= (1/4) log |discr k|`), and
`ERH.YuanZhangAveraged` (flagship `hAvg`):

* `New.Arakelov.hodgeMarkedHeight_eq_of_dual_homs_norm_eq`: exact invariance
  `h(B, i) = h(A, i)` along a Hodge-dual pair of homomorphisms when `|N (c' i)| = |N (c i)|`
  (Yuan–Zhang Theorem 2.2 conclusion).
* `New.Arakelov.faltingsHeight_add_eq_of_hodgeDualPair`: lifts `HodgeDualMarked.sum_hodgeMarkedHeight_eq`
  from `faltingsHeightInChart` to the canonical, chart-independent `New.Arakelov.faltingsHeight`.
* `ERH.BottomCMModelFamily.galActCMType_conj_eq_conjType` & `height_conjType_eq_of_gal_invariant`:
  complex conjugation lies in `Gal(galoisClosureC P.F / ℚ)`, so any Galois-invariant bottom height
  satisfies `M.height (ERH.Colmez.conjType P Φ) = M.height Φ`.
* `ERH.BottomCMModelFamily.avg_height_eq_avg_hodgeMarkedHeight_sub_quarter_log_discr`: combines
  `faltingsHeight_add_eq_of_hodgeDualPair`, `height_conjType_eq_of_gal_invariant`, and unconditional
  general-`k` Corollary 2.6 (`avg_cmTypeLocalDiscContribution_general_eq_quarter_log_discr`) to
  express the averaged geometric height `avg_Φ M.height Φ` as
  `avg_Φ (∑ τ, h(A_Φ, τ)) - (1/4) log |discr k|`.
* `ERH.BottomCMModelFamily.yuanZhangAveraged_of_hodgeDual_markedHeight_avg`: direct constructor of
  `ERH.YuanZhangAveraged P M.height` (cancelling `± (1/4) log |discr k|` identically against
  `YuanZhangAnalytic.yuanZhangAveraged_of_completedLogDeriv_zero`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module

namespace New.Arakelov

/-- **Yuan–Zhang Theorem 2.2 invariance:** along a Hodge-dual pair of homomorphisms whose tangent
entries have equal absolute norm `|N (c' i)| = |N (c i)|`, the marked height `h(A, i)` is
unchanged. -/
theorem hodgeMarkedHeight_eq_of_dual_homs_norm_eq {K : Type} [Field K] [NumberField K] {ι : Type}
    (tA tA' tB tB' : (K →+* ℂ) → ι → ℂ) (c c' : ι → K) (i : ι)
    (htA : ∀ σ, tA σ i ≠ 0) (htA' : ∀ σ, tA' σ i ≠ 0) (htB : ∀ σ, tB σ i ≠ 0)
    (htB' : ∀ σ, tB' σ i ≠ 0) (hc : c i ≠ 0) (hc' : c' i ≠ 0)
    (h : ∀ σ : K →+* ℂ,
      ‖tB σ i‖ * ‖tB' σ i‖ * ‖σ (c i)‖ = ‖tA σ i‖ * ‖tA' σ i‖ * ‖σ (c' i)‖)
    (hnorm : |(Algebra.norm ℚ (c' i) : ℝ)| = |(Algebra.norm ℚ (c i) : ℝ)|) :
    hodgeMarkedHeight K tB tB' i = hodgeMarkedHeight K tA tA' i := by
  have hsub := hodgeMarkedHeight_sub_eq_log_norm_of_dual_homs tA tA' tB tB' c c' i
    htA htA' htB htB' hc hc' h
  rw [hnorm, sub_self, zero_div] at hsub
  exact sub_eq_zero.1 hsub

/-- **Canonical-height form of Yuan–Zhang Theorem 2.3 (archimedean half):**
lifts `sum_hodgeMarkedHeight_eq` from `faltingsHeightInChart` to the canonical, chart-independent
`New.Arakelov.faltingsHeight A` and `New.Arakelov.faltingsHeight A'`. -/
theorem faltingsHeight_add_eq_of_hodgeDualPair {K : Type} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {A A' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj A']
    {d d' : ℕ} (hsm : SmoothOfRelativeDimension d A.hom) (hsm' : SmoothOfRelativeDimension d' A'.hom)
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : ℤ → Matrix ι ι (of K)}
    (hz : IsLieChart A (genericBase K) V z m)
    {V' : A'.left.Opens} {z' : ι → Γ(A'.left, V')} {m' : ℤ → Matrix ι ι (of K)}
    (hz' : IsLieChart A' (genericBase K) V' z' m')
    {t t' : (K →+* ℂ) → ι → ℂ} (ht : ∀ σ i, t σ i ≠ 0) (ht' : ∀ σ i, t' σ i ≠ 0)
    {κ κ' : (K →+* ℂ) → ℝ} (hκ : ∀ σ, 0 < κ σ) (hκ' : ∀ σ, 0 < κ' σ)
    (hκκ : ∀ σ, κ σ * κ' σ = 1)
    (hper : ∀ σ : K →+* ℂ, IsPeriodDatum A z σ (Matrix.diagonal (t σ)) (κ σ))
    (hper' : ∀ σ : K →+* ℂ, IsPeriodDatum A' z' σ (Matrix.diagonal (t' σ)) (κ' σ))
    (hint : ∀ i : ι, (Pi.single i 1 : ι → K) ∈ lieLattice A z)
    (hint' : ∀ i : ι, (Pi.single i 1 : ι → K) ∈ lieLattice A' z') :
    (faltingsHeight A + faltingsHeight A') / 2 =
      ∑ i, hodgeMarkedHeight K t t' i -
        (Real.log ((Submodule.span (𝓞 K) (Set.range fun i : ι ↦
            (Pi.single i 1 : ι → K))).toAddSubgroup.relIndex (lieLattice A z).toAddSubgroup : ℝ) +
          Real.log ((Submodule.span (𝓞 K) (Set.range fun i : ι ↦
            (Pi.single i 1 : ι → K))).toAddSubgroup.relIndex (lieLattice A' z').toAddSubgroup : ℝ)) /
          (2 * finrank ℚ K) := by
  have hP (σ : K →+* ℂ) : (Matrix.diagonal (t σ)).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ ht σ i
  have hP' (σ : K →+* ℂ) : (Matrix.diagonal (t' σ)).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ ht' σ i
  have hfh : faltingsHeight A =
      faltingsHeightInChart A z (fun σ ↦ Matrix.diagonal (t σ)) hP κ hκ :=
    faltingsHeight_eq_of_fintype hsm hz ⟨_, hP, κ, hκ, hper, rfl⟩
  have hfh' : faltingsHeight A' =
      faltingsHeightInChart A' z' (fun σ ↦ Matrix.diagonal (t' σ)) hP' κ' hκ' :=
    faltingsHeight_eq_of_fintype hsm' hz' ⟨_, hP', κ', hκ', hper', rfl⟩
  have hsum := sum_hodgeMarkedHeight_eq A z A' z' t t' ht ht' hP hP' κ κ' hκ hκ' hκκ
    (lieLattice_fg hsm hz) hint (lieLattice_fg hsm' hz') hint'
  rw [hfh, hfh']
  linarith

/-- Any group scheme with `HasHeight A` computes `faltingsHeight A` in every `ℤ`-Lie chart `z`
indexed by any finite type `ι`. -/
theorem HasHeight.isFaltingsHeight_chart {K : Type} [Field K] [NumberField K]
    {A : Over (Spec (of (𝓞 K)))} [AddObj A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : ℤ → Matrix ι ι (of K)}
    (hA : HasHeight A) (hz : IsLieChart A (genericBase K) V z m) :
    IsFaltingsHeight A z (faltingsHeight A) := by
  obtain ⟨⟨d, hsm⟩, n, V₀, z₀, m₀, x, hz₀, hx₀⟩ := hA
  have hx_eq : faltingsHeight A = x := faltingsHeight_eq hsm hz₀ hx₀
  rw [hx_eq]
  have hz_fin := hz.reindex (Fintype.equivFin ι).symm
  obtain rfl : n = Fintype.card ι := eq_of_isLieChart hz₀ hz_fin
  exact (hx₀.reindex (lieLattice_fg hsm hz₀) (Fintype.equivFin ι)).of_chart_of_smooth hsm
    (hz₀.reindex (Fintype.equivFin ι)) hz

/-- **Canonical-height Colmez CM-isogeny invariance along a transport of points** (`erh-14`
`CMTransportInvariance.lean` lifted to `faltingsHeight` + `HasHeight`, ZERO integral extension
of the isogeny required!). -/
theorem faltingsHeight_eq_of_cm_transport {K : Type} [Field K] [NumberField K]
    {E : Type} [Field E] [NumberField E]
    {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
    {mA mB : 𝓞 E → Matrix ι ι (of K)}
    {Θ : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ A) →+ (Over.mk (complexBase σ) ⟶ B)}
    {T : (ι → K) →ₗ[K] (ι → K)} (hΘ : IsTangentTransport zA zB Θ T)
    (hA : HasHeight A) (hB : HasHeight B)
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hprimA : ∀ (i : ι) (x : K), (Pi.single i x : ι → K) ∈ lieLattice A zA ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimB : ∀ (i : ι) (x : K), (Pi.single i x : ι → K) ∈ lieLattice B zB ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    {c : ι → K} (hc0 : ∀ i, c i ≠ 0) (hc : LinearMap.toMatrix' T = Matrix.diagonal c)
    {D : ℕ} (hD : D ≠ 0) (hdeg : ∀ σ : K →+* ℂ, Nat.card (Θ σ).ker = D)
    (hnorm : ∀ i, |Algebra.norm ℚ (c i)| ^ finrank ℚ E = (D : ℚ) ^ finrank ℚ K)
    (hidx : (stdLattice K ι).toAddSubgroup.relIndex (lieLattice A zA).toAddSubgroup =
      (stdLattice K ι).toAddSubgroup.relIndex (lieLattice B zB).toAddSubgroup)
    (hidx0 : (stdLattice K ι).toAddSubgroup.relIndex (lieLattice A zA).toAddSubgroup ≠ 0)
    (hcard : 2 * Fintype.card ι = finrank ℚ E) :
    faltingsHeight B = faltingsHeight A := by
  obtain ⟨dA, hsmA⟩ := hA.smooth
  obtain ⟨dB, hsmB⟩ := hB.smooth
  have hzA_int : letI : ModuleObj ℤ A := New.instModuleObjInt
      IsLieChart A (genericBase K) VA zA (fun n : ℤ ↦ mA (n : 𝓞 E)) :=
    letI : ModuleObj ℤ A := New.instModuleObjInt
    ⟨hzA.1, fun _ _ t ht ↦ ⟨(hzA.2 ht).1, fun _ _ _ y hy ↦
      ⟨fun n ↦ by
        rw [show (n • y : Over.mk t ⟶ A) = (n : 𝓞 E) • y from (Int.cast_smul_eq_zsmul (𝓞 E) n y).symm]
        exact ((hzA.2 ht).2 hy).1 (n : 𝓞 E),
      ((hzA.2 ht).2 hy).2⟩⟩⟩
  have hzB_int : letI : ModuleObj ℤ B := New.instModuleObjInt
      IsLieChart B (genericBase K) VB zB (fun n : ℤ ↦ mB (n : 𝓞 E)) :=
    letI : ModuleObj ℤ B := New.instModuleObjInt
    ⟨hzB.1, fun _ _ t ht ↦ ⟨(hzB.2 ht).1, fun _ _ _ y hy ↦
      ⟨fun n ↦ by
        rw [show (n • y : Over.mk t ⟶ B) = (n : 𝓞 E) • y from (Int.cast_smul_eq_zsmul (𝓞 E) n y).symm]
        exact ((hzB.2 ht).2 hy).1 (n : 𝓞 E),
      ((hzB.2 ht).2 hy).2⟩⟩⟩
  exact IsFaltingsHeight.eq_of_cm_transport hΘ hsmA hsmB hzA hzB hprimA hprimB hc0 hc hD hdeg
    hnorm hidx hidx0 hcard
    (hA.isFaltingsHeight_chart hzA_int) (hB.isFaltingsHeight_chart hzB_int)

/-- **Canonical-height Colmez CM-isogeny invariance from a generic-fibre morphism `q : X_A ⟶ B`
additive on points** (`GenHom.isTangentTransport` + `faltingsHeight_eq_of_cm_transport`, ZERO
extension of `q` to the integral models!). -/
theorem faltingsHeight_eq_of_genericFibre_cmHom {K : Type} [Field K] [NumberField K]
    {E : Type} [Field E] [NumberField E]
    {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B] [UniversallyClosed B.hom]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    {X : Over (Spec (of K))} [AddObj X] [ModuleObj (𝓞 E) X]
    {p : (Over.map (genericBase K)).obj X ⟶ A} {q : (Over.map (genericBase K)).obj X ⟶ B}
    (hp : IsGroupBaseChange (R := 𝓞 E) (genericBase K) p) (hq : IsAdditivePush q)
    (hdiv : HasDivisorialPoints A)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
    {mA mB : 𝓞 E → Matrix ι ι (of K)}
    (hA : HasHeight A) (hB : HasHeight B)
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hprimA : ∀ (i : ι) (x : K), (Pi.single i x : ι → K) ∈ lieLattice A zA ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimB : ∀ (i : ι) (x : K), (Pi.single i x : ι → K) ∈ lieLattice B zB ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    {c : ι → K} (hc0 : ∀ i, c i ≠ 0)
    (hc : LinearMap.toMatrix' (GenHom.genTangentMapₗ hp hq zB hzA hzB (genDualBase_eq K)) =
      Matrix.diagonal c)
    {D : ℕ} (hD : D ≠ 0) (hdeg : ∀ σ : K →+* ℂ, Nat.card (GenHom.complexPush hp hq σ).ker = D)
    (hnorm : ∀ i, |Algebra.norm ℚ (c i)| ^ finrank ℚ E = (D : ℚ) ^ finrank ℚ K)
    (hidx : (stdLattice K ι).toAddSubgroup.relIndex (lieLattice A zA).toAddSubgroup =
      (stdLattice K ι).toAddSubgroup.relIndex (lieLattice B zB).toAddSubgroup)
    (hidx0 : (stdLattice K ι).toAddSubgroup.relIndex (lieLattice A zA).toAddSubgroup ≠ 0)
    (hcard : 2 * Fintype.card ι = finrank ℚ E) :
    faltingsHeight B = faltingsHeight A := by
  obtain ⟨dB, hsmB⟩ := hB.smooth
  exact faltingsHeight_eq_of_cm_transport
    (GenHom.isTangentTransport hp hq hdiv hsmB hzA hzB) hA hB hzA hzB hprimA hprimB hc0 hc
    hD hdeg hnorm hidx hidx0 hcard

/-- **Yuan–Zhang Theorem 2.2 invariance along a Hodge-dual pair of transports of points**
(e.g. generic-fibre homomorphisms via `GenHom.isTangentTransport`, ZERO integral extension!). -/
theorem hodgeMarkedHeight_eq_of_dual_transports_norm_eq {K : Type} [Field K] [NumberField K]
    {A B A' B' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B] [AddObj A'] [AddObj B']
    {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B] [ModuleObj O A'] [ModuleObj O B']
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
    {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')}
    {VB' : B'.left.Opens} {zB' : ι → Γ(B'.left, VB')}
    {mB mA' : O → Matrix ι ι (of K)}
    {Θ : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ A) →+ (Over.mk (complexBase σ) ⟶ B)}
    {Θ' : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ B') →+ (Over.mk (complexBase σ) ⟶ A')}
    {T T' : (ι → K) →ₗ[K] (ι → K)}
    (hΘ : IsTangentTransport zA zB Θ T) (hΘ' : IsTangentTransport zB' zA' Θ' T')
    (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hzA' : IsLieChart A' (genericBase K) VA' zA' mA')
    (tA tA' tB tB' : (K →+* ℂ) → ι → ℂ) (c c' : ι → K) (i : ι)
    (htA : ∀ σ, tA σ i ≠ 0) (htA' : ∀ σ, tA' σ i ≠ 0)
    (htB : ∀ σ j, tB σ j ≠ 0) (htB' : ∀ σ, tB' σ i ≠ 0)
    (htA'_all : ∀ σ j, tA' σ j ≠ 0)
    (hc_i : c i ≠ 0) (hc'_i : c' i ≠ 0)
    (hc : LinearMap.toMatrix' T = Matrix.diagonal c)
    (hc' : LinearMap.toMatrix' T' = Matrix.diagonal c')
    (h_per : ∀ σ : K →+* ℂ,
      ∃ (eA : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A))
        (eB : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ B))
        (eA' : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A'))
        (eB' : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ B'))
        (ΛA ΛB ΛA' ΛB' : Submodule ℤ (ι → ℂ)) (κA κB κA' κB' : ℝ)
        (F F' : (ι → ℂ) →L[ℂ] (ι → ℂ)),
        IsPeriodDatumOn A zA σ eA ΛA (Matrix.diagonal (tA σ)) κA ∧
        IsPeriodDatumOn B zB σ eB ΛB (Matrix.diagonal (tB σ)) κB ∧
        IsPeriodDatumOn A' zA' σ eA' ΛA' (Matrix.diagonal (tA' σ)) κA' ∧
        IsPeriodDatumOn B' zB' σ eB' ΛB' (Matrix.diagonal (tB' σ)) κB' ∧
        (∀ v, eB (F v) = Θ σ (eA v)) ∧ (∀ v, eA' (F' v) = Θ' σ (eB' v)) ∧
        ∀ w z, ERH.Colmez.hodgePeriodPairing ι (F' w) z =
          ERH.Colmez.hodgePeriodPairing ι w (F z))
    (hnorm : |(Algebra.norm ℚ (c' i) : ℝ)| = |(Algebra.norm ℚ (c i) : ℝ)|) :
    hodgeMarkedHeight K tB tB' i = hodgeMarkedHeight K tA tA' i := by
  refine hodgeMarkedHeight_eq_of_dual_homs_norm_eq tA tA' tB tB' c c' i htA htA'
    (fun σ ↦ htB σ i) htB' hc_i hc'_i (fun σ ↦ ?_) hnorm
  obtain ⟨eA, eB, eA', eB', ΛA, ΛB, ΛA', ΛB', κA, κB, κA', κB', F, F',
    hA, hB, hA', hB', hF, hF', hadj⟩ := h_per σ
  exact norm_mul_norm_mul_norm_eq_of_dual_transports hΘ hΘ' hzB hzA' hA hB hA' hB'
    (htB σ) (htA'_all σ) F F' hF hF' hadj hc hc' i

/-- **LIVE `erh-14 PKT-q220` (`DualPeriodPairHom.norm_mul_norm_mul_norm_eq_of_dualPeriodPairs_hom`)
Consumer — Yuan–Zhang Theorem 2.2 difference formula along integral homomorphisms of dual period
pairs:** expresses `hodgeMarkedHeight K tB tB' i - hodgeMarkedHeight K tA tA' i` as
`(log |Nm(c' i)| - log |Nm(c i)|) / (2 [K : ℚ])`. -/
theorem hodgeMarkedHeight_sub_eq_log_norm_of_dualPeriodPairs_hom
    {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {σ₀ : K →+* ℂ}
    {A B A' B' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B] [AddObj A'] [AddObj B']
    [ModuleObj ℤ A] [ModuleObj ℤ B] [ModuleObj ℤ A'] [ModuleObj ℤ B']
    {X Y' : Over (Spec (of K))} [AddObj X] [AddObj Y'] [ModuleObj ℤ X] [ModuleObj ℤ Y']
    {pA : (Over.map (genericBase K)).obj X ⟶ A} {pB' : (Over.map (genericBase K)).obj Y' ⟶ B'}
    (hpA : IsGroupBaseChange (R := ℤ) (genericBase K) pA)
    (hpB' : IsGroupBaseChange (R := ℤ) (genericBase K) pB')
    (fAB : A ⟶ B) [IsAdditive fAB] (fB'A' : B' ⟶ A') [IsAdditive fB'A']
    [UniversallyClosed B.hom] [UniversallyClosed A'.hom]
    (hdivA : HasDivisorialPoints A) (hdivB' : HasDivisorialPoints B') {n n' : ℕ}
    (hsmB : SmoothOfRelativeDimension n B.hom) (hsmA' : SmoothOfRelativeDimension n' A'.hom)
    {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
    {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')}
    {VB' : B'.left.Opens} {zB' : ι → Γ(B'.left, VB')}
    {mA mB mA' mB' : ℤ → Matrix ι ι (of K)}
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hzA' : IsLieChart A' (genericBase K) VA' zA' mA')
    (hzB' : IsLieChart B' (genericBase K) VB' zB' mB')
    {A₀ B₀ A₀' B₀' : Over (Spec (of ℂ))} [IsAbelianScheme A₀] [IsAbelianScheme B₀]
    [IsAbelianScheme A₀'] [IsAbelianScheme B₀'] [ModuleObj ℤ A₀] [ModuleObj ℤ B₀]
    [ModuleObj ℤ A₀'] [ModuleObj ℤ B₀']
    {JA JB JA' : Type} [Finite JA] [Finite JA'] {NA : LineBundle A₀.left JA}
    {NB : LineBundle B₀.left JB} {MA' : LineBundle A₀'.left JA'}
    {rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ A} (hrA₀ : IsGroupBaseChange (complexBase σ₀) rA₀)
    {rB₀ : (Over.map (complexBase σ₀)).obj B₀ ⟶ B} (hrB₀ : IsGroupBaseChange (complexBase σ₀) rB₀)
    {rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ A'}
    (hrA₀' : IsGroupBaseChange (complexBase σ₀) rA₀')
    {rB₀' : (Over.map (complexBase σ₀)).obj B₀' ⟶ B'}
    (hrB₀' : IsGroupBaseChange (complexBase σ₀) rB₀')
    {uA : Uniformisation A₀ (ι → ℂ)} {uB : Uniformisation B₀ (ι → ℂ)}
    {uA' : Uniformisation A₀' (ι → ℂ)} {uB' : Uniformisation B₀' (ι → ℂ)}
    (embA : NA.IsProjEmbedding A₀.hom) (parA : NA.picClass.ParallelogramLaw)
    (embA' : MA'.IsProjEmbedding A₀'.hom) (parA' : MA'.picClass.ParallelogramLaw)
    (parB : NB.picClass.ParallelogramLaw)
    (f : A₀ ⟶ B₀) [IsAdditive f] (hf : f.left ≫ rB₀.left = rA₀.left ≫ fAB.left)
    (f' : B₀' ⟶ A₀') [IsAdditive f'] (hf' : f'.left ≫ rA₀'.left = rB₀'.left ≫ fB'A'.left)
    (T T' : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hT : ∀ a, uB.expMap (T a) = uA.expMap a ≫ f)
    (hT' : ∀ w, uA'.expMap (T' w) = uB'.expMap w ≫ f')
    (hadj : ∀ w z, ERH.Colmez.hodgePeriodPairing ι (T' w) z =
      ERH.Colmez.hodgePeriodPairing ι w (T z))
    (g : B₀ ⟶ A₀) [IsAdditive g] {m : ℕ} (hm : m ≠ 0) (hfg : f ≫ g = m • 𝟙 A₀)
    (tA tB tA' tB' : (K →+* ℂ) → ι → ℂ)
    (htA : ∀ σ j, tA σ j ≠ 0) (htB : ∀ σ j, tB σ j ≠ 0)
    (htA' : ∀ σ j, tA' σ j ≠ 0) (htB' : ∀ σ j, tB' σ j ≠ 0)
    (h_dpp : ∀ σ : K →+* ℂ, ∃ s : ℂ ≃+* ℂ, (∀ x, s (σ₀ x) = σ x) ∧
      IsDualPeriodPairAt zA zA' s NA rA₀ rA₀' uA uA' σ (tA σ) (tA' σ) ∧
      IsDualPeriodPairAt zB zB' s NB rB₀ rB₀' uB uB' σ (tB σ) (tB' σ))
    {c c' : ι → K} (hc_i : ∀ i, c i ≠ 0) (hc'_i : ∀ i, c' i ≠ 0)
    (hc : HasTangentMatrix zA zB fAB (Matrix.diagonal c))
    (hc' : HasTangentMatrix zB' zA' fB'A' (Matrix.diagonal c')) (i : ι) :
    hodgeMarkedHeight K tB tB' i - hodgeMarkedHeight K tA tA' i =
      (Real.log |(Algebra.norm ℚ (c' i) : ℝ)| - Real.log |(Algebra.norm ℚ (c i) : ℝ)|) /
        (2 * finrank ℚ K) := by
  refine hodgeMarkedHeight_sub_eq_log_norm_of_dual_homs tA tA' tB tB' c c' i
    (fun σ ↦ htA σ i) (fun σ ↦ htA' σ i) (fun σ ↦ htB σ i) (fun σ ↦ htB' σ i)
    (hc_i i) (hc'_i i) fun σ ↦ ?_
  obtain ⟨s, hs, PA, PB⟩ := h_dpp σ
  exact norm_mul_norm_mul_norm_eq_of_dualPeriodPairs_hom hpA hpB' fAB fB'A' hdivA hdivB'
    hsmB hsmA' hzA hzB hzA' hzB' s hs hrA₀ hrB₀ hrA₀' hrB₀' embA parA embA' parA' parB
    f hf f' hf' T T' hT hT' hadj g hm hfg PA PB (htB σ) (htA' σ) hc hc' i

/-- **Yuan–Zhang Theorem 2.2 invariance along integral homomorphisms of dual period pairs**
(consuming `DualPeriodPairHom.norm_mul_norm_mul_norm_eq_of_dualPeriodPairs_hom` LIVE): when
`|Nm(c' i)| = |Nm(c i)|`, `hodgeMarkedHeight K tB tB' i = hodgeMarkedHeight K tA tA' i`! -/
theorem hodgeMarkedHeight_eq_of_dualPeriodPairs_hom
    {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {σ₀ : K →+* ℂ}
    {A B A' B' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B] [AddObj A'] [AddObj B']
    [ModuleObj ℤ A] [ModuleObj ℤ B] [ModuleObj ℤ A'] [ModuleObj ℤ B']
    {X Y' : Over (Spec (of K))} [AddObj X] [AddObj Y'] [ModuleObj ℤ X] [ModuleObj ℤ Y']
    {pA : (Over.map (genericBase K)).obj X ⟶ A} {pB' : (Over.map (genericBase K)).obj Y' ⟶ B'}
    (hpA : IsGroupBaseChange (R := ℤ) (genericBase K) pA)
    (hpB' : IsGroupBaseChange (R := ℤ) (genericBase K) pB')
    (fAB : A ⟶ B) [IsAdditive fAB] (fB'A' : B' ⟶ A') [IsAdditive fB'A']
    [UniversallyClosed B.hom] [UniversallyClosed A'.hom]
    (hdivA : HasDivisorialPoints A) (hdivB' : HasDivisorialPoints B') {n n' : ℕ}
    (hsmB : SmoothOfRelativeDimension n B.hom) (hsmA' : SmoothOfRelativeDimension n' A'.hom)
    {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
    {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')}
    {VB' : B'.left.Opens} {zB' : ι → Γ(B'.left, VB')}
    {mA mB mA' mB' : ℤ → Matrix ι ι (of K)}
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hzA' : IsLieChart A' (genericBase K) VA' zA' mA')
    (hzB' : IsLieChart B' (genericBase K) VB' zB' mB')
    {A₀ B₀ A₀' B₀' : Over (Spec (of ℂ))} [IsAbelianScheme A₀] [IsAbelianScheme B₀]
    [IsAbelianScheme A₀'] [IsAbelianScheme B₀'] [ModuleObj ℤ A₀] [ModuleObj ℤ B₀]
    [ModuleObj ℤ A₀'] [ModuleObj ℤ B₀']
    {JA JB JA' : Type} [Finite JA] [Finite JA'] {NA : LineBundle A₀.left JA}
    {NB : LineBundle B₀.left JB} {MA' : LineBundle A₀'.left JA'}
    {rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ A} (hrA₀ : IsGroupBaseChange (complexBase σ₀) rA₀)
    {rB₀ : (Over.map (complexBase σ₀)).obj B₀ ⟶ B} (hrB₀ : IsGroupBaseChange (complexBase σ₀) rB₀)
    {rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ A'}
    (hrA₀' : IsGroupBaseChange (complexBase σ₀) rA₀')
    {rB₀' : (Over.map (complexBase σ₀)).obj B₀' ⟶ B'}
    (hrB₀' : IsGroupBaseChange (complexBase σ₀) rB₀')
    {uA : Uniformisation A₀ (ι → ℂ)} {uB : Uniformisation B₀ (ι → ℂ)}
    {uA' : Uniformisation A₀' (ι → ℂ)} {uB' : Uniformisation B₀' (ι → ℂ)}
    (embA : NA.IsProjEmbedding A₀.hom) (parA : NA.picClass.ParallelogramLaw)
    (embA' : MA'.IsProjEmbedding A₀'.hom) (parA' : MA'.picClass.ParallelogramLaw)
    (parB : NB.picClass.ParallelogramLaw)
    (f : A₀ ⟶ B₀) [IsAdditive f] (hf : f.left ≫ rB₀.left = rA₀.left ≫ fAB.left)
    (f' : B₀' ⟶ A₀') [IsAdditive f'] (hf' : f'.left ≫ rA₀'.left = rB₀'.left ≫ fB'A'.left)
    (T T' : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hT : ∀ a, uB.expMap (T a) = uA.expMap a ≫ f)
    (hT' : ∀ w, uA'.expMap (T' w) = uB'.expMap w ≫ f')
    (hadj : ∀ w z, ERH.Colmez.hodgePeriodPairing ι (T' w) z =
      ERH.Colmez.hodgePeriodPairing ι w (T z))
    (g : B₀ ⟶ A₀) [IsAdditive g] {m : ℕ} (hm : m ≠ 0) (hfg : f ≫ g = m • 𝟙 A₀)
    (tA tB tA' tB' : (K →+* ℂ) → ι → ℂ)
    (htA : ∀ σ j, tA σ j ≠ 0) (htB : ∀ σ j, tB σ j ≠ 0)
    (htA' : ∀ σ j, tA' σ j ≠ 0) (htB' : ∀ σ j, tB' σ j ≠ 0)
    (h_dpp : ∀ σ : K →+* ℂ, ∃ s : ℂ ≃+* ℂ, (∀ x, s (σ₀ x) = σ x) ∧
      IsDualPeriodPairAt zA zA' s NA rA₀ rA₀' uA uA' σ (tA σ) (tA' σ) ∧
      IsDualPeriodPairAt zB zB' s NB rB₀ rB₀' uB uB' σ (tB σ) (tB' σ))
    {c c' : ι → K} (hc_i : ∀ i, c i ≠ 0) (hc'_i : ∀ i, c' i ≠ 0)
    (hc : HasTangentMatrix zA zB fAB (Matrix.diagonal c))
    (hc' : HasTangentMatrix zB' zA' fB'A' (Matrix.diagonal c')) (i : ι)
    (hnorm : |(Algebra.norm ℚ (c' i) : ℝ)| = |(Algebra.norm ℚ (c i) : ℝ)|) :
    hodgeMarkedHeight K tB tB' i = hodgeMarkedHeight K tA tA' i := by
  have hsub := hodgeMarkedHeight_sub_eq_log_norm_of_dualPeriodPairs_hom hpA hpB' fAB fB'A'
    hdivA hdivB' hsmB hsmA' hzA hzB hzA' hzB' hrA₀ hrB₀ hrA₀' hrB₀' embA parA embA' parA' parB
    f hf f' hf' T T' hT hT' hadj g hm hfg tA tB tA' tB' htA htB htA' htB' h_dpp hc_i hc'_i
    hc hc' i
  rw [hnorm, sub_self, zero_div] at hsub
  exact sub_eq_zero.1 hsub

private theorem isLieChart_toInt {K : Type} [Field K] [NumberField K] {O : Type} [Ring O]
    {A : Over (Spec (of (𝓞 K)))} [AddObj A] [ModuleObj O A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}
    (hz : IsLieChart A (genericBase K) V z m) :
    letI : ModuleObj ℤ A := New.instModuleObjInt
    IsLieChart A (genericBase K) V z (fun n : ℤ ↦ (n : of K) • (1 : Matrix ι ι (of K))) :=
  let : ModuleObj ℤ A := New.instModuleObjInt
  New.isLieChart_int hz.1 (fun _ _ _ ht ↦ (hz.2 ht).1)
    (fun _ _ _ ht _ _ _ _ _ hy hx ↦ ((hz.2 ht).2 hy).2 _ hx)

/-- **CM-model (`IsDualPeriodPairAtInt`) version of `hodgeMarkedHeight_sub_eq_log_norm_of_dualPeriodPairs_hom`:**
takes group objects carrying ANY ring action `[ModuleObj O _]` (e.g. `O = 𝓞 P.F`) with ZERO
`[ModuleObj ℤ _]` instance conflict! -/
theorem hodgeMarkedHeight_sub_eq_log_norm_of_dualPeriodPairs_hom_int
    {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {O : Type} [Ring O] {σ₀ : K →+* ℂ}
    {A B A' B' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B] [AddObj A'] [AddObj B']
    [ModuleObj O A] [ModuleObj O B] [ModuleObj O A'] [ModuleObj O B']
    {X Y' : Over (Spec (of K))} [AddObj X] [AddObj Y'] [ModuleObj O X] [ModuleObj O Y']
    {pA : (Over.map (genericBase K)).obj X ⟶ A} {pB' : (Over.map (genericBase K)).obj Y' ⟶ B'}
    (hpA : IsGroupBaseChange (R := O) (genericBase K) pA)
    (hpB' : IsGroupBaseChange (R := O) (genericBase K) pB')
    (fAB : A ⟶ B) [IsAdditive fAB] (fB'A' : B' ⟶ A') [IsAdditive fB'A']
    [UniversallyClosed B.hom] [UniversallyClosed A'.hom]
    (hdivA : HasDivisorialPoints A) (hdivB' : HasDivisorialPoints B') {n n' : ℕ}
    (hsmB : SmoothOfRelativeDimension n B.hom) (hsmA' : SmoothOfRelativeDimension n' A'.hom)
    {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
    {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')}
    {VB' : B'.left.Opens} {zB' : ι → Γ(B'.left, VB')}
    {mA mB mA' mB' : O → Matrix ι ι (of K)}
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hzA' : IsLieChart A' (genericBase K) VA' zA' mA')
    (hzB' : IsLieChart B' (genericBase K) VB' zB' mB')
    {A₀ B₀ A₀' B₀' : Over (Spec (of ℂ))} [IsAbelianScheme A₀] [IsAbelianScheme B₀]
    [IsAbelianScheme A₀'] [IsAbelianScheme B₀']
    [ModuleObj O A₀] [ModuleObj O B₀] [ModuleObj O A₀'] [ModuleObj O B₀']
    {JA JB JA' : Type} [Finite JA] [Finite JA'] {NA : LineBundle A₀.left JA}
    {NB : LineBundle B₀.left JB} {MA' : LineBundle A₀'.left JA'}
    {rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ A}
    (hrA₀ : IsGroupBaseChange (R := O) (complexBase σ₀) rA₀)
    {rB₀ : (Over.map (complexBase σ₀)).obj B₀ ⟶ B}
    (hrB₀ : IsGroupBaseChange (R := O) (complexBase σ₀) rB₀)
    {rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ A'}
    (hrA₀' : IsGroupBaseChange (R := O) (complexBase σ₀) rA₀')
    {rB₀' : (Over.map (complexBase σ₀)).obj B₀' ⟶ B'}
    (hrB₀' : IsGroupBaseChange (R := O) (complexBase σ₀) rB₀')
    {uA : Uniformisation A₀ (ι → ℂ)} {uB : Uniformisation B₀ (ι → ℂ)}
    {uA' : Uniformisation A₀' (ι → ℂ)} {uB' : Uniformisation B₀' (ι → ℂ)}
    (embA : NA.IsProjEmbedding A₀.hom) (parA : NA.picClass.ParallelogramLaw)
    (embA' : MA'.IsProjEmbedding A₀'.hom) (parA' : MA'.picClass.ParallelogramLaw)
    (parB : NB.picClass.ParallelogramLaw)
    (f : A₀ ⟶ B₀) [IsAdditive f] (hf : f.left ≫ rB₀.left = rA₀.left ≫ fAB.left)
    (f' : B₀' ⟶ A₀') [IsAdditive f'] (hf' : f'.left ≫ rA₀'.left = rB₀'.left ≫ fB'A'.left)
    (T T' : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hT : ∀ a, uB.expMap (T a) = uA.expMap a ≫ f)
    (hT' : ∀ w, uA'.expMap (T' w) = uB'.expMap w ≫ f')
    (hadj : ∀ w z, ERH.Colmez.hodgePeriodPairing ι (T' w) z =
      ERH.Colmez.hodgePeriodPairing ι w (T z))
    (g : B₀ ⟶ A₀) [IsAdditive g] {m : ℕ} (hm : m ≠ 0) (hfg : f ≫ g = m • 𝟙 A₀)
    (tA tB tA' tB' : (K →+* ℂ) → ι → ℂ)
    (htA : ∀ σ j, tA σ j ≠ 0) (htB : ∀ σ j, tB σ j ≠ 0)
    (htA' : ∀ σ j, tA' σ j ≠ 0) (htB' : ∀ σ j, tB' σ j ≠ 0)
    (h_dpp : ∀ σ : K →+* ℂ, ∃ s : ℂ ≃+* ℂ, (∀ x, s (σ₀ x) = σ x) ∧
      IsDualPeriodPairAtInt zA zA' s NA rA₀ rA₀' uA uA' σ (tA σ) (tA' σ) ∧
      IsDualPeriodPairAtInt zB zB' s NB rB₀ rB₀' uB uB' σ (tB σ) (tB' σ))
    {c c' : ι → K} (hc_i : ∀ i, c i ≠ 0) (hc'_i : ∀ i, c' i ≠ 0)
    (hc : HasTangentMatrix zA zB fAB (Matrix.diagonal c))
    (hc' : HasTangentMatrix zB' zA' fB'A' (Matrix.diagonal c')) (i : ι) :
    hodgeMarkedHeight K tB tB' i - hodgeMarkedHeight K tA tA' i =
      (Real.log |(Algebra.norm ℚ (c' i) : ℝ)| - Real.log |(Algebra.norm ℚ (c i) : ℝ)|) /
        (2 * finrank ℚ K) := by
  have hzA_int := isLieChart_toInt hzA
  have hzB_int := isLieChart_toInt hzB
  have hzA'_int := isLieChart_toInt hzA'
  have hzB'_int := isLieChart_toInt hzB'
  have hpA_int := hpA.toInt
  have hpB'_int := hpB'.toInt
  have hrA₀_int := hrA₀.toInt
  have hrB₀_int := hrB₀.toInt
  have hrA₀'_int := hrA₀'.toInt
  have hrB₀'_int := hrB₀'.toInt
  let : ModuleObj ℤ A := New.instModuleObjInt
  let : ModuleObj ℤ B := New.instModuleObjInt
  let : ModuleObj ℤ A' := New.instModuleObjInt
  let : ModuleObj ℤ B' := New.instModuleObjInt
  let : ModuleObj ℤ X := New.instModuleObjInt
  let : ModuleObj ℤ Y' := New.instModuleObjInt
  let : ModuleObj ℤ A₀ := New.instModuleObjInt
  let : ModuleObj ℤ B₀ := New.instModuleObjInt
  let : ModuleObj ℤ A₀' := New.instModuleObjInt
  let : ModuleObj ℤ B₀' := New.instModuleObjInt
  exact hodgeMarkedHeight_sub_eq_log_norm_of_dualPeriodPairs_hom hpA_int hpB'_int fAB fB'A'
    hdivA hdivB' hsmB hsmA' hzA_int hzB_int hzA'_int hzB'_int
    hrA₀_int hrB₀_int hrA₀'_int hrB₀'_int embA parA embA' parA' parB
    f hf f' hf' T T' hT hT' hadj g hm hfg tA tB tA' tB' htA htB htA' htB' h_dpp hc_i hc'_i
    hc hc' i

/-- **CM-model (`IsDualPeriodPairAtInt`) Yuan–Zhang Theorem 2.2 invariance:** when
`|Nm(c' i)| = |Nm(c i)|`, `hodgeMarkedHeight K tB tB' i = hodgeMarkedHeight K tA tA' i` for ANY
ring action `[ModuleObj O _]` (ZERO `[ModuleObj ℤ _]` instance conflict!). -/
theorem hodgeMarkedHeight_eq_of_dualPeriodPairs_hom_int
    {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {O : Type} [Ring O] {σ₀ : K →+* ℂ}
    {A B A' B' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B] [AddObj A'] [AddObj B']
    [ModuleObj O A] [ModuleObj O B] [ModuleObj O A'] [ModuleObj O B']
    {X Y' : Over (Spec (of K))} [AddObj X] [AddObj Y'] [ModuleObj O X] [ModuleObj O Y']
    {pA : (Over.map (genericBase K)).obj X ⟶ A} {pB' : (Over.map (genericBase K)).obj Y' ⟶ B'}
    (hpA : IsGroupBaseChange (R := O) (genericBase K) pA)
    (hpB' : IsGroupBaseChange (R := O) (genericBase K) pB')
    (fAB : A ⟶ B) [IsAdditive fAB] (fB'A' : B' ⟶ A') [IsAdditive fB'A']
    [UniversallyClosed B.hom] [UniversallyClosed A'.hom]
    (hdivA : HasDivisorialPoints A) (hdivB' : HasDivisorialPoints B') {n n' : ℕ}
    (hsmB : SmoothOfRelativeDimension n B.hom) (hsmA' : SmoothOfRelativeDimension n' A'.hom)
    {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
    {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')}
    {VB' : B'.left.Opens} {zB' : ι → Γ(B'.left, VB')}
    {mA mB mA' mB' : O → Matrix ι ι (of K)}
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hzA' : IsLieChart A' (genericBase K) VA' zA' mA')
    (hzB' : IsLieChart B' (genericBase K) VB' zB' mB')
    {A₀ B₀ A₀' B₀' : Over (Spec (of ℂ))} [IsAbelianScheme A₀] [IsAbelianScheme B₀]
    [IsAbelianScheme A₀'] [IsAbelianScheme B₀']
    [ModuleObj O A₀] [ModuleObj O B₀] [ModuleObj O A₀'] [ModuleObj O B₀']
    {JA JB JA' : Type} [Finite JA] [Finite JA'] {NA : LineBundle A₀.left JA}
    {NB : LineBundle B₀.left JB} {MA' : LineBundle A₀'.left JA'}
    {rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ A}
    (hrA₀ : IsGroupBaseChange (R := O) (complexBase σ₀) rA₀)
    {rB₀ : (Over.map (complexBase σ₀)).obj B₀ ⟶ B}
    (hrB₀ : IsGroupBaseChange (R := O) (complexBase σ₀) rB₀)
    {rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ A'}
    (hrA₀' : IsGroupBaseChange (R := O) (complexBase σ₀) rA₀')
    {rB₀' : (Over.map (complexBase σ₀)).obj B₀' ⟶ B'}
    (hrB₀' : IsGroupBaseChange (R := O) (complexBase σ₀) rB₀')
    {uA : Uniformisation A₀ (ι → ℂ)} {uB : Uniformisation B₀ (ι → ℂ)}
    {uA' : Uniformisation A₀' (ι → ℂ)} {uB' : Uniformisation B₀' (ι → ℂ)}
    (embA : NA.IsProjEmbedding A₀.hom) (parA : NA.picClass.ParallelogramLaw)
    (embA' : MA'.IsProjEmbedding A₀'.hom) (parA' : MA'.picClass.ParallelogramLaw)
    (parB : NB.picClass.ParallelogramLaw)
    (f : A₀ ⟶ B₀) [IsAdditive f] (hf : f.left ≫ rB₀.left = rA₀.left ≫ fAB.left)
    (f' : B₀' ⟶ A₀') [IsAdditive f'] (hf' : f'.left ≫ rA₀'.left = rB₀'.left ≫ fB'A'.left)
    (T T' : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hT : ∀ a, uB.expMap (T a) = uA.expMap a ≫ f)
    (hT' : ∀ w, uA'.expMap (T' w) = uB'.expMap w ≫ f')
    (hadj : ∀ w z, ERH.Colmez.hodgePeriodPairing ι (T' w) z =
      ERH.Colmez.hodgePeriodPairing ι w (T z))
    (g : B₀ ⟶ A₀) [IsAdditive g] {m : ℕ} (hm : m ≠ 0) (hfg : f ≫ g = m • 𝟙 A₀)
    (tA tB tA' tB' : (K →+* ℂ) → ι → ℂ)
    (htA : ∀ σ j, tA σ j ≠ 0) (htB : ∀ σ j, tB σ j ≠ 0)
    (htA' : ∀ σ j, tA' σ j ≠ 0) (htB' : ∀ σ j, tB' σ j ≠ 0)
    (h_dpp : ∀ σ : K →+* ℂ, ∃ s : ℂ ≃+* ℂ, (∀ x, s (σ₀ x) = σ x) ∧
      IsDualPeriodPairAtInt zA zA' s NA rA₀ rA₀' uA uA' σ (tA σ) (tA' σ) ∧
      IsDualPeriodPairAtInt zB zB' s NB rB₀ rB₀' uB uB' σ (tB σ) (tB' σ))
    {c c' : ι → K} (hc_i : ∀ i, c i ≠ 0) (hc'_i : ∀ i, c' i ≠ 0)
    (hc : HasTangentMatrix zA zB fAB (Matrix.diagonal c))
    (hc' : HasTangentMatrix zB' zA' fB'A' (Matrix.diagonal c')) (i : ι)
    (hnorm : |(Algebra.norm ℚ (c' i) : ℝ)| = |(Algebra.norm ℚ (c i) : ℝ)|) :
    hodgeMarkedHeight K tB tB' i = hodgeMarkedHeight K tA tA' i := by
  have hsub := hodgeMarkedHeight_sub_eq_log_norm_of_dualPeriodPairs_hom_int hpA hpB' fAB fB'A'
    hdivA hdivB' hsmB hsmA' hzA hzB hzA' hzB' hrA₀ hrB₀ hrA₀' hrB₀' embA parA embA' parA' parB
    f hf f' hf' T T' hT hT' hadj g hm hfg tA tB tA' tB' htA htB htA' htB' h_dpp hc_i hc'_i
    hc hc' i
  rw [hnorm, sub_self, zero_div] at hsub
  exact sub_eq_zero.1 hsub

end New.Arakelov

namespace ERH.BottomCMModelFamily

open New New.Arakelov
open scoped Classical

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Complex conjugation restricted to `Gal(galoisClosureC P.F / ℚ)` acts on `P.BottomCMType` as
`ERH.Colmez.conjType P`. -/
theorem exists_gal_eq_conjType (P : New.Parameters k) :
    ∃ γ : Gal(New.galoisClosureC P.F / ℚ),
      ∀ Φ : P.BottomCMType, P.galActCMType γ Φ = ERH.Colmez.conjType P Φ := by
  let σ_conj : ℂ ≃+* ℂ := Complex.conjAe.toRingEquiv
  let γ : Gal(New.galoisClosureC P.F / ℚ) :=
    ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal (New.galoisClosureC P.F) σ_conj
  refine ⟨γ, fun Φ ↦ ?_⟩
  apply Subtype.ext
  change Φ.1.image (P.galActEmb γ) = Φ.1.image P.conjEmb
  have hact : P.galActEmb γ = P.conjEmb := by
    funext τ
    apply AlgHom.ext
    intro x
    change (γ (New.toGaloisClosureC P.F τ.toRingHom x) : ℂ) = (starRingEnd ℂ) (τ x)
    rw [ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal_apply]
    rfl
  rw [hact]

/-- Any Galois-invariant function on `P.BottomCMType` (in particular `M.height`) takes the same
value on a bottom CM type `Φ` and its conjugate type `ERH.Colmez.conjType P Φ`. -/
theorem gal_invariant_conjType (P : New.Parameters k) {h_tot : P.BottomCMType → ℝ}
    (h_gal : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      h_tot (P.galActCMType γ Φ) = h_tot Φ) (Φ : P.BottomCMType) :
    h_tot (ERH.Colmez.conjType P Φ) = h_tot Φ := by
  obtain ⟨γ, hγ⟩ := exists_gal_eq_conjType P
  rw [← hγ Φ]
  exact h_gal γ Φ

/-- **Averaged geometric height via Hodge-dual marked heights and Corollary 2.6 (`(1/4) log |D_k|`):**
for any `M : ERH.BottomCMModelFamily P` with Galois-invariant height such that each dual pair
`(M.A Φ, M.A (conjType P Φ))` admits a common model field `L_Φ` with Hodge-dual eigen-charts
`(z_Φ, z'_Φ)` whose combined eigenline index equals `ERH.cmTypeLocalDiscContribution P pl (localDiscWeight k pl) Φ`,
the average geometric Faltings height equals
`avg_Φ (∑ τ, hodgeMarkedHeight (L_Φ Φ) (t_Φ Φ) (t'_Φ Φ) τ) - (1/4) log |discr k|`. -/
theorem avg_height_eq_avg_hodgeMarkedHeight_sub_quarter_log_discr
    {P : New.Parameters k} (M : BottomCMModelFamily P)
    (h_gal : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      M.height (P.galActCMType γ Φ) = M.height Φ)
    (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p)
    (L : P.BottomCMType → Type) [∀ Φ, Field (L Φ)] [∀ Φ, NumberField (L Φ)]
    (t t' : ∀ Φ : P.BottomCMType, (L Φ →+* ℂ) → Φ.1 → ℂ)
    (h_pair : ∀ Φ : P.BottomCMType,
      ∃ (φ₁ : M.K Φ →+* L Φ) (φ₂ : M.K (ERH.Colmez.conjType P Φ) →+* L Φ)
        (B B' : Over (Spec (of (𝓞 (L Φ))))) (_ : AddObj B) (_ : AddObj B')
        (p₁ : (Over.map (intBaseOfRingHom φ₁)).obj B ⟶ M.A Φ)
        (p₂ : (Over.map (intBaseOfRingHom φ₂)).obj B' ⟶ M.A (ERH.Colmez.conjType P Φ))
        (_ : IsGroupBaseChange (intBaseOfRingHom φ₁) (R := ℤ) p₁)
        (_ : IsGroupBaseChange (intBaseOfRingHom φ₂) (R := ℤ) p₂)
        (V : B.left.Opens) (z : Φ.1 → Γ(B.left, V)) (m : ℤ → Matrix Φ.1 Φ.1 (of (L Φ)))
        (_ : IsLieChart B (genericBase (L Φ)) V z m)
        (V' : B'.left.Opens) (z' : Φ.1 → Γ(B'.left, V')) (m' : ℤ → Matrix Φ.1 Φ.1 (of (L Φ)))
        (_ : IsLieChart B' (genericBase (L Φ)) V' z' m')
        (κ κ' : (L Φ →+* ℂ) → ℝ),
        (∀ σ i, t Φ σ i ≠ 0) ∧ (∀ σ i, t' Φ σ i ≠ 0) ∧
        (∀ σ, 0 < κ σ) ∧ (∀ σ, 0 < κ' σ) ∧ (∀ σ, κ σ * κ' σ = 1) ∧
        (∀ σ : L Φ →+* ℂ, IsPeriodDatum B z σ (Matrix.diagonal (t Φ σ)) (κ σ)) ∧
        (∀ σ : L Φ →+* ℂ, IsPeriodDatum B' z' σ (Matrix.diagonal (t' Φ σ)) (κ' σ)) ∧
        (∀ i : Φ.1, (Pi.single i 1 : Φ.1 → L Φ) ∈ lieLattice B z) ∧
        (∀ i : Φ.1, (Pi.single i 1 : Φ.1 → L Φ) ∈ lieLattice B' z') ∧
        (Real.log ((Submodule.span (𝓞 (L Φ)) (Set.range fun i : Φ.1 ↦
            (Pi.single i 1 : Φ.1 → L Φ))).toAddSubgroup.relIndex (lieLattice B z).toAddSubgroup : ℝ) +
          Real.log ((Submodule.span (𝓞 (L Φ)) (Set.range fun i : Φ.1 ↦
            (Pi.single i 1 : Φ.1 → L Φ))).toAddSubgroup.relIndex (lieLattice B' z').toAddSubgroup : ℝ)) /
            (2 * finrank ℚ (L Φ)) =
          ERH.cmTypeLocalDiscContribution P pl (ERH.localDiscWeight k pl) Φ) :
    (∑ Φ : P.BottomCMType, M.height Φ) / (Fintype.card P.BottomCMType : ℝ) =
      (∑ Φ : P.BottomCMType, ∑ i : Φ.1, hodgeMarkedHeight (L Φ) (t Φ) (t' Φ) i) /
        (Fintype.card P.BottomCMType : ℝ) -
      (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) := by
  have hpt (Φ : P.BottomCMType) :
      M.height Φ =
        (∑ i : Φ.1, hodgeMarkedHeight (L Φ) (t Φ) (t' Φ) i) -
          ERH.cmTypeLocalDiscContribution P pl (ERH.localDiscWeight k pl) Φ := by
    obtain ⟨φ₁, φ₂, B, B', _, _, p₁, p₂, hbc₁, hbc₂, V, z, m, hz, V', z', m', hz', κ, κ',
      ht, ht', hκ, hκ', hκκ, hper, hper', hint, hint', hidx⟩ := h_pair Φ
    have hsmB : SmoothOfRelativeDimension (Module.finrank ℚ k) B.hom :=
      MorphismProperty.of_isPullback hbc₁.isPullback (M.smooth Φ)
    have hsmB' : SmoothOfRelativeDimension (Module.finrank ℚ k) B'.hom :=
      MorphismProperty.of_isPullback hbc₂.isPullback (M.smooth (ERH.Colmez.conjType P Φ))
    have hB_eq : faltingsHeight B = M.height Φ :=
      ((M.hasHeight_model Φ).ringHom φ₁ hbc₁).2
    have hB'_eq : faltingsHeight B' = M.height (ERH.Colmez.conjType P Φ) :=
      ((M.hasHeight_model (ERH.Colmez.conjType P Φ)).ringHom φ₂ hbc₂).2
    have hconj : M.height (ERH.Colmez.conjType P Φ) = M.height Φ :=
      gal_invariant_conjType P h_gal Φ
    have hadd := faltingsHeight_add_eq_of_hodgeDualPair hsmB hsmB' hz hz' ht ht' hκ hκ' hκκ
      hper hper' hint hint'
    rw [hB_eq, hB'_eq, hconj, hidx] at hadd
    linarith
  have hsum :
      ∑ Φ : P.BottomCMType, M.height Φ =
        (∑ Φ : P.BottomCMType, ∑ i : Φ.1, hodgeMarkedHeight (L Φ) (t Φ) (t' Φ) i) -
          ∑ Φ : P.BottomCMType, ERH.cmTypeLocalDiscContribution P pl (ERH.localDiscWeight k pl) Φ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun Φ _ ↦ hpt Φ
  rw [hsum, sub_div, ERH.avg_cmTypeLocalDiscContribution_general_eq_quarter_log_discr P pl]

/-- **Direct constructor of flagship `ERH.YuanZhangAveraged P M.height` from `erh-14`'s Hodge-dual
marked heights `hodgeMarkedHeight` + unconditional general-`k` Corollary 2.6 + completed
L-function logarithmic derivative at `s = 0` (`YuanZhangAnalytic`):**
the `± (1/4) log |discr k|` terms cancel identically! -/
theorem yuanZhangAveraged_of_hodgeDual_markedHeight_avg
    {P : New.Parameters k} (M : BottomCMModelFamily P)
    (h_gal : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      M.height (P.galActCMType γ Φ) = M.height Φ)
    (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p)
    (L : P.BottomCMType → Type) [∀ Φ, Field (L Φ)] [∀ Φ, NumberField (L Φ)]
    (t t' : ∀ Φ : P.BottomCMType, (L Φ →+* ℂ) → Φ.1 → ℂ)
    (h_pair : ∀ Φ : P.BottomCMType,
      ∃ (φ₁ : M.K Φ →+* L Φ) (φ₂ : M.K (ERH.Colmez.conjType P Φ) →+* L Φ)
        (B B' : Over (Spec (of (𝓞 (L Φ))))) (_ : AddObj B) (_ : AddObj B')
        (p₁ : (Over.map (intBaseOfRingHom φ₁)).obj B ⟶ M.A Φ)
        (p₂ : (Over.map (intBaseOfRingHom φ₂)).obj B' ⟶ M.A (ERH.Colmez.conjType P Φ))
        (_ : IsGroupBaseChange (intBaseOfRingHom φ₁) (R := ℤ) p₁)
        (_ : IsGroupBaseChange (intBaseOfRingHom φ₂) (R := ℤ) p₂)
        (V : B.left.Opens) (z : Φ.1 → Γ(B.left, V)) (m : ℤ → Matrix Φ.1 Φ.1 (of (L Φ)))
        (_ : IsLieChart B (genericBase (L Φ)) V z m)
        (V' : B'.left.Opens) (z' : Φ.1 → Γ(B'.left, V')) (m' : ℤ → Matrix Φ.1 Φ.1 (of (L Φ)))
        (_ : IsLieChart B' (genericBase (L Φ)) V' z' m')
        (κ κ' : (L Φ →+* ℂ) → ℝ),
        (∀ σ i, t Φ σ i ≠ 0) ∧ (∀ σ i, t' Φ σ i ≠ 0) ∧
        (∀ σ, 0 < κ σ) ∧ (∀ σ, 0 < κ' σ) ∧ (∀ σ, κ σ * κ' σ = 1) ∧
        (∀ σ : L Φ →+* ℂ, IsPeriodDatum B z σ (Matrix.diagonal (t Φ σ)) (κ σ)) ∧
        (∀ σ : L Φ →+* ℂ, IsPeriodDatum B' z' σ (Matrix.diagonal (t' Φ σ)) (κ' σ)) ∧
        (∀ i : Φ.1, (Pi.single i 1 : Φ.1 → L Φ) ∈ lieLattice B z) ∧
        (∀ i : Φ.1, (Pi.single i 1 : Φ.1 → L Φ) ∈ lieLattice B' z') ∧
        (Real.log ((Submodule.span (𝓞 (L Φ)) (Set.range fun i : Φ.1 ↦
            (Pi.single i 1 : Φ.1 → L Φ))).toAddSubgroup.relIndex (lieLattice B z).toAddSubgroup : ℝ) +
          Real.log ((Submodule.span (𝓞 (L Φ)) (Set.range fun i : Φ.1 ↦
            (Pi.single i 1 : Φ.1 → L Φ))).toAddSubgroup.relIndex (lieLattice B' z').toAddSubgroup : ℝ)) /
            (2 * finrank ℚ (L Φ)) =
          ERH.cmTypeLocalDiscContribution P pl (ERH.localDiscWeight k pl) Φ)
    (h_marked_avg :
      (∑ Φ : P.BottomCMType, ∑ i : Φ.1, hodgeMarkedHeight (L Φ) (t Φ) (t' Φ) i) /
          (Fintype.card P.BottomCMType : ℝ) =
        -(1 / 2 : ℝ) * (logDeriv P.completedQuadL 0).re +
          (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) -
          (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi))) :
    ERH.YuanZhangAveraged P M.height := by
  refine ERH.yuanZhangAveraged_of_completedLogDeriv_zero P h_gal ?_
  rw [M.avg_height_eq_avg_hodgeMarkedHeight_sub_quarter_log_discr h_gal pl L t t' h_pair,
    h_marked_avg]
  ring

/-- **The averaged height in terms of marked heights, for any pair of models with the heights of
the family.** `avg_height_eq_avg_hodgeMarkedHeight_sub_quarter_log_discr` with the two base
changes of `h_pair` replaced by what its proof uses of them: smoothness and the equalities
`faltingsHeight B = M.height Φ`, `faltingsHeight B' = M.height (conjType Φ)`. So `B'` may be an
integral model of the Hodge dual member (for the bottom variety, of type `conj Φ` and period ideal
the inverse different), which is in general not a base change of `M.A (conjType Φ)`; its height
equality is Colmez's isogeny invariance. (Added on a patch of erh-14, ORDER-0019.) -/
theorem avg_height_eq_avg_hodgeMarkedHeight_sub_quarter_log_discr_of_height_eq
    {P : New.Parameters k} (M : BottomCMModelFamily P)
    (h_gal : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      M.height (P.galActCMType γ Φ) = M.height Φ)
    (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p)
    (L : P.BottomCMType → Type) [∀ Φ, Field (L Φ)] [∀ Φ, NumberField (L Φ)]
    (t t' : ∀ Φ : P.BottomCMType, (L Φ →+* ℂ) → Φ.1 → ℂ)
    (h_pair : ∀ Φ : P.BottomCMType,
      ∃ (B B' : Over (Spec (of (𝓞 (L Φ))))) (_ : AddObj B) (_ : AddObj B')
        (d d' : ℕ) (_ : SmoothOfRelativeDimension d B.hom)
        (_ : SmoothOfRelativeDimension d' B'.hom)
        (_ : faltingsHeight B = M.height Φ)
        (_ : faltingsHeight B' = M.height (ERH.Colmez.conjType P Φ))
        (V : B.left.Opens) (z : Φ.1 → Γ(B.left, V)) (m : ℤ → Matrix Φ.1 Φ.1 (of (L Φ)))
        (_ : IsLieChart B (genericBase (L Φ)) V z m)
        (V' : B'.left.Opens) (z' : Φ.1 → Γ(B'.left, V')) (m' : ℤ → Matrix Φ.1 Φ.1 (of (L Φ)))
        (_ : IsLieChart B' (genericBase (L Φ)) V' z' m')
        (κ κ' : (L Φ →+* ℂ) → ℝ),
        (∀ σ i, t Φ σ i ≠ 0) ∧ (∀ σ i, t' Φ σ i ≠ 0) ∧
        (∀ σ, 0 < κ σ) ∧ (∀ σ, 0 < κ' σ) ∧ (∀ σ, κ σ * κ' σ = 1) ∧
        (∀ σ : L Φ →+* ℂ, IsPeriodDatum B z σ (Matrix.diagonal (t Φ σ)) (κ σ)) ∧
        (∀ σ : L Φ →+* ℂ, IsPeriodDatum B' z' σ (Matrix.diagonal (t' Φ σ)) (κ' σ)) ∧
        (∀ i : Φ.1, (Pi.single i 1 : Φ.1 → L Φ) ∈ lieLattice B z) ∧
        (∀ i : Φ.1, (Pi.single i 1 : Φ.1 → L Φ) ∈ lieLattice B' z') ∧
        (Real.log ((Submodule.span (𝓞 (L Φ)) (Set.range fun i : Φ.1 ↦
            (Pi.single i 1 : Φ.1 → L Φ))).toAddSubgroup.relIndex (lieLattice B z).toAddSubgroup : ℝ) +
          Real.log ((Submodule.span (𝓞 (L Φ)) (Set.range fun i : Φ.1 ↦
            (Pi.single i 1 : Φ.1 → L Φ))).toAddSubgroup.relIndex (lieLattice B' z').toAddSubgroup : ℝ)) /
            (2 * finrank ℚ (L Φ)) =
          ERH.cmTypeLocalDiscContribution P pl (ERH.localDiscWeight k pl) Φ) :
    (∑ Φ : P.BottomCMType, M.height Φ) / (Fintype.card P.BottomCMType : ℝ) =
      (∑ Φ : P.BottomCMType, ∑ i : Φ.1, hodgeMarkedHeight (L Φ) (t Φ) (t' Φ) i) /
        (Fintype.card P.BottomCMType : ℝ) -
      (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) := by
  have hpt (Φ : P.BottomCMType) :
      M.height Φ =
        (∑ i : Φ.1, hodgeMarkedHeight (L Φ) (t Φ) (t' Φ) i) -
          ERH.cmTypeLocalDiscContribution P pl (ERH.localDiscWeight k pl) Φ := by
    obtain ⟨B, B', _, _, d, d', hsmB, hsmB', hB_eq, hB'_eq, V, z, m, hz, V', z', m', hz', κ, κ',
      ht, ht', hκ, hκ', hκκ, hper, hper', hint, hint', hidx⟩ := h_pair Φ
    have hconj : M.height (ERH.Colmez.conjType P Φ) = M.height Φ :=
      gal_invariant_conjType P h_gal Φ
    have hadd := faltingsHeight_add_eq_of_hodgeDualPair hsmB hsmB' hz hz' ht ht' hκ hκ' hκκ
      hper hper' hint hint'
    rw [hB_eq, hB'_eq, hconj, hidx] at hadd
    linarith
  have hsum :
      ∑ Φ : P.BottomCMType, M.height Φ =
        (∑ Φ : P.BottomCMType, ∑ i : Φ.1, hodgeMarkedHeight (L Φ) (t Φ) (t' Φ) i) -
          ∑ Φ : P.BottomCMType, ERH.cmTypeLocalDiscContribution P pl (ERH.localDiscWeight k pl) Φ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun Φ _ ↦ hpt Φ
  rw [hsum, sub_div, ERH.avg_cmTypeLocalDiscContribution_general_eq_quarter_log_discr P pl]

/-- **`ERH.YuanZhangAveraged P M.height` from marked heights of any pair of models with the heights
of the family** (`yuanZhangAveraged_of_hodgeDual_markedHeight_avg` with `h_pair` as in
`avg_height_eq_avg_hodgeMarkedHeight_sub_quarter_log_discr_of_height_eq`). (Added on a patch of
erh-14, ORDER-0019.) -/
theorem yuanZhangAveraged_of_hodgeDual_markedHeight_avg_of_height_eq
    {P : New.Parameters k} (M : BottomCMModelFamily P)
    (h_gal : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      M.height (P.galActCMType γ Φ) = M.height Φ)
    (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p)
    (L : P.BottomCMType → Type) [∀ Φ, Field (L Φ)] [∀ Φ, NumberField (L Φ)]
    (t t' : ∀ Φ : P.BottomCMType, (L Φ →+* ℂ) → Φ.1 → ℂ)
    (h_pair : ∀ Φ : P.BottomCMType,
      ∃ (B B' : Over (Spec (of (𝓞 (L Φ))))) (_ : AddObj B) (_ : AddObj B')
        (d d' : ℕ) (_ : SmoothOfRelativeDimension d B.hom)
        (_ : SmoothOfRelativeDimension d' B'.hom)
        (_ : faltingsHeight B = M.height Φ)
        (_ : faltingsHeight B' = M.height (ERH.Colmez.conjType P Φ))
        (V : B.left.Opens) (z : Φ.1 → Γ(B.left, V)) (m : ℤ → Matrix Φ.1 Φ.1 (of (L Φ)))
        (_ : IsLieChart B (genericBase (L Φ)) V z m)
        (V' : B'.left.Opens) (z' : Φ.1 → Γ(B'.left, V')) (m' : ℤ → Matrix Φ.1 Φ.1 (of (L Φ)))
        (_ : IsLieChart B' (genericBase (L Φ)) V' z' m')
        (κ κ' : (L Φ →+* ℂ) → ℝ),
        (∀ σ i, t Φ σ i ≠ 0) ∧ (∀ σ i, t' Φ σ i ≠ 0) ∧
        (∀ σ, 0 < κ σ) ∧ (∀ σ, 0 < κ' σ) ∧ (∀ σ, κ σ * κ' σ = 1) ∧
        (∀ σ : L Φ →+* ℂ, IsPeriodDatum B z σ (Matrix.diagonal (t Φ σ)) (κ σ)) ∧
        (∀ σ : L Φ →+* ℂ, IsPeriodDatum B' z' σ (Matrix.diagonal (t' Φ σ)) (κ' σ)) ∧
        (∀ i : Φ.1, (Pi.single i 1 : Φ.1 → L Φ) ∈ lieLattice B z) ∧
        (∀ i : Φ.1, (Pi.single i 1 : Φ.1 → L Φ) ∈ lieLattice B' z') ∧
        (Real.log ((Submodule.span (𝓞 (L Φ)) (Set.range fun i : Φ.1 ↦
            (Pi.single i 1 : Φ.1 → L Φ))).toAddSubgroup.relIndex (lieLattice B z).toAddSubgroup : ℝ) +
          Real.log ((Submodule.span (𝓞 (L Φ)) (Set.range fun i : Φ.1 ↦
            (Pi.single i 1 : Φ.1 → L Φ))).toAddSubgroup.relIndex (lieLattice B' z').toAddSubgroup : ℝ)) /
            (2 * finrank ℚ (L Φ)) =
          ERH.cmTypeLocalDiscContribution P pl (ERH.localDiscWeight k pl) Φ)
    (h_marked_avg :
      (∑ Φ : P.BottomCMType, ∑ i : Φ.1, hodgeMarkedHeight (L Φ) (t Φ) (t' Φ) i) /
          (Fintype.card P.BottomCMType : ℝ) =
        -(1 / 2 : ℝ) * (logDeriv P.completedQuadL 0).re +
          (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) -
          (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi))) :
    ERH.YuanZhangAveraged P M.height := by
  refine ERH.yuanZhangAveraged_of_completedLogDeriv_zero P h_gal ?_
  rw [M.avg_height_eq_avg_hodgeMarkedHeight_sub_quarter_log_discr_of_height_eq h_gal pl L t t' h_pair,
    h_marked_avg]
  ring

end ERH.BottomCMModelFamily

namespace ERH

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module New New.Arakelov
open scoped Classical

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Unconditional Galois invariance of the flagship canonical bottom model family
`ERH.bottomCMModelFamily P` (`C/END-18` closed):** every bottom CM type `Φ` has the exact same
geometric Faltings height `complexFaltingsHeight (bottomCMVariety P)`. -/
theorem bottomCMModelFamily_gal_invariant (P : New.Parameters k)
    (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType) :
    (ERH.bottomCMModelFamily P).height (P.galActCMType γ Φ) =
      (ERH.bottomCMModelFamily P).height Φ := by
  rw [ERH.bottomCMModelFamily_height_eq, ERH.bottomCMModelFamily_height_eq]

/-- **Direct `C/END-19` (`hAvg`) discharge on the flagship unconditional `ERH.bottomCMModelFamily P`
(ZERO `M_bot`, ZERO `h_gal`!):** reduces `ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height`
(`EndpointInputs.lean:353`) directly to the single averaged Colmez identity on
`complexFaltingsHeight (bottomCMVariety P)`. -/
theorem yuanZhangAveraged_bottomCMModelFamily_of_complexFaltingsHeight_eq
    (P : New.Parameters k)
    (h_colmez :
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) =
        -(1 / 2 : ℝ) * (logDeriv P.completedQuadL 0).re -
          (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi))) :
    ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height := by
  refine ERH.yuanZhangAveraged_of_completedLogDeriv_zero P
    (ERH.bottomCMModelFamily_gal_invariant P) ?_
  have hcard : (Fintype.card P.BottomCMType : ℝ) ≠ 0 := by
    rw [P.card_bottomCMType]; positivity
  simp only [ERH.bottomCMModelFamily_height_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hcard, h_colmez]

/-- **Direct `C/END-19` (`hAvg`) discharge on the flagship unconditional `ERH.bottomCMModelFamily P`
from `erh-14`'s Hodge-dual marked heights `hodgeMarkedHeight` + unconditional general-`k`
Corollary 2.6 (ZERO `M_bot`, ZERO `h_gal`!).** -/
theorem yuanZhangAveraged_bottomCMModelFamily_of_hodgeDual_markedHeight_avg
    (P : New.Parameters k)
    (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p)
    (L : P.BottomCMType → Type) [∀ Φ, Field (L Φ)] [∀ Φ, NumberField (L Φ)]
    (t t' : ∀ Φ : P.BottomCMType, (L Φ →+* ℂ) → Φ.1 → ℂ)
    (h_pair : ∀ Φ : P.BottomCMType,
      ∃ (φ₁ : (ERH.bottomCMModelFamily P).K Φ →+* L Φ)
        (φ₂ : (ERH.bottomCMModelFamily P).K (ERH.Colmez.conjType P Φ) →+* L Φ)
        (B B' : Over (Spec (of (𝓞 (L Φ))))) (_ : AddObj B) (_ : AddObj B')
        (p₁ : (Over.map (intBaseOfRingHom φ₁)).obj B ⟶ (ERH.bottomCMModelFamily P).A Φ)
        (p₂ : (Over.map (intBaseOfRingHom φ₂)).obj B' ⟶
          (ERH.bottomCMModelFamily P).A (ERH.Colmez.conjType P Φ))
        (_ : IsGroupBaseChange (intBaseOfRingHom φ₁) (R := ℤ) p₁)
        (_ : IsGroupBaseChange (intBaseOfRingHom φ₂) (R := ℤ) p₂)
        (V : B.left.Opens) (z : Φ.1 → Γ(B.left, V)) (m : ℤ → Matrix Φ.1 Φ.1 (of (L Φ)))
        (_ : IsLieChart B (genericBase (L Φ)) V z m)
        (V' : B'.left.Opens) (z' : Φ.1 → Γ(B'.left, V')) (m' : ℤ → Matrix Φ.1 Φ.1 (of (L Φ)))
        (_ : IsLieChart B' (genericBase (L Φ)) V' z' m')
        (κ κ' : (L Φ →+* ℂ) → ℝ),
        (∀ σ i, t Φ σ i ≠ 0) ∧ (∀ σ i, t' Φ σ i ≠ 0) ∧
        (∀ σ, 0 < κ σ) ∧ (∀ σ, 0 < κ' σ) ∧ (∀ σ, κ σ * κ' σ = 1) ∧
        (∀ σ : L Φ →+* ℂ, IsPeriodDatum B z σ (Matrix.diagonal (t Φ σ)) (κ σ)) ∧
        (∀ σ : L Φ →+* ℂ, IsPeriodDatum B' z' σ (Matrix.diagonal (t' Φ σ)) (κ' σ)) ∧
        (∀ i : Φ.1, (Pi.single i 1 : Φ.1 → L Φ) ∈ lieLattice B z) ∧
        (∀ i : Φ.1, (Pi.single i 1 : Φ.1 → L Φ) ∈ lieLattice B' z') ∧
        (Real.log ((Submodule.span (𝓞 (L Φ)) (Set.range fun i : Φ.1 ↦
            (Pi.single i 1 : Φ.1 → L Φ))).toAddSubgroup.relIndex (lieLattice B z).toAddSubgroup : ℝ) +
          Real.log ((Submodule.span (𝓞 (L Φ)) (Set.range fun i : Φ.1 ↦
            (Pi.single i 1 : Φ.1 → L Φ))).toAddSubgroup.relIndex (lieLattice B' z').toAddSubgroup : ℝ)) /
            (2 * finrank ℚ (L Φ)) =
          ERH.cmTypeLocalDiscContribution P pl (ERH.localDiscWeight k pl) Φ)
    (h_marked_avg :
      (∑ Φ : P.BottomCMType, ∑ i : Φ.1, hodgeMarkedHeight (L Φ) (t Φ) (t' Φ) i) /
          (Fintype.card P.BottomCMType : ℝ) =
        -(1 / 2 : ℝ) * (logDeriv P.completedQuadL 0).re +
          (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) -
          (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi))) :
    ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height :=
  (ERH.bottomCMModelFamily P).yuanZhangAveraged_of_hodgeDual_markedHeight_avg
    (ERH.bottomCMModelFamily_gal_invariant P) pl L t t' h_pair h_marked_avg

/-- **Direct EF-PLAN-002 `E-HEIGHT-DEF` live consumer of `erh-14`'s
`New.Arakelov.exists_hodgeDual_periodTables` on the flagship unconditional
`ERH.bottomCMModelFamily P`:**
discharges ALL seven period-data clauses (`t`, `t'`, `κ`, `κ'`, `κ * κ' = 1`, and per-embedding
diagonal `IsPeriodDatum` for `B` and `B'`) directly via `New.Arakelov.exists_hodgeDual_periodTables`,
then constructs `ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height` via
`ERH.yuanZhangAveraged_bottomCMModelFamily_of_hodgeDual_markedHeight_avg`! -/
theorem yuanZhangAveraged_bottomCMModelFamily_of_hodgeDual_periodTables
    (P : New.Parameters k)
    (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p)
    (L : P.BottomCMType → Type) [∀ Φ, Field (L Φ)] [∀ Φ, NumberField (L Φ)]
    (h_geom : ∀ Φ : P.BottomCMType,
      ∃ (φ₁ : (ERH.bottomCMModelFamily P).K Φ →+* L Φ)
        (φ₂ : (ERH.bottomCMModelFamily P).K (ERH.Colmez.conjType P Φ) →+* L Φ)
        (B B' : Over (Spec (of (𝓞 (L Φ))))) (_ : AddObj B) (_ : AddObj B')
        (p₁ : (Over.map (intBaseOfRingHom φ₁)).obj B ⟶ (ERH.bottomCMModelFamily P).A Φ)
        (p₂ : (Over.map (intBaseOfRingHom φ₂)).obj B' ⟶
          (ERH.bottomCMModelFamily P).A (ERH.Colmez.conjType P Φ))
        (_ : IsGroupBaseChange (intBaseOfRingHom φ₁) (R := ℤ) p₁)
        (_ : IsGroupBaseChange (intBaseOfRingHom φ₂) (R := ℤ) p₂)
        (V : B.left.Opens) (z : Φ.1 → Γ(B.left, V)) (m : ℤ → Matrix Φ.1 Φ.1 (of (L Φ)))
        (hz : IsLieChart B (genericBase (L Φ)) V z m)
        (V' : B'.left.Opens) (z' : Φ.1 → Γ(B'.left, V')) (m' : ℤ → Matrix Φ.1 Φ.1 (of (L Φ)))
        (hz' : IsLieChart B' (genericBase (L Φ)) V' z' m')
        (σ₀ : L Φ →+* ℂ) (A₀ A₀' : Over (Spec (of ℂ)))
        (_ : IsAbelianScheme A₀) (_ : IsAbelianScheme A₀')
        (rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ B)
        (rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ B')
        (_ : IsGroupBaseChange (R := ℤ) (complexBase σ₀) rA₀)
        (_ : IsGroupBaseChange (R := ℤ) (complexBase σ₀) rA₀')
        (uA : Uniformisation A₀ (Φ.1 → ℂ)) (uA' : Uniformisation A₀' (Φ.1 → ℂ))
        (J J' : Type) (_ : Finite J) (_ : Finite J')
        (N : LineBundle A₀.left J) (M : LineBundle A₀'.left J') (d : ℕ),
        uA'.lattice = (ERH.Colmez.hodgePeriodPairing Φ.1).dualSubmodule uA.lattice ∧
        N.IsProjEmbedding A₀.hom ∧ N.picClass.ParallelogramLaw ∧
        M.IsProjEmbedding A₀'.hom ∧ M.picClass.ParallelogramLaw ∧
        SmoothOfRelativeDimension d A₀'.hom ∧
        (∀ σ : L Φ →+* ℂ, ∃ (s : ℂ ≃+* ℂ) (DA DA' : Over (Spec (of ℂ))) (_ : AddObj DA)
          (_ : IsAbelianScheme DA') (_ : ModuleObj ℤ DA) (_ : ModuleObj ℤ DA')
          (rA : (Over.map (complexBase σ)).obj DA ⟶ B)
          (rA' : (Over.map (complexBase σ)).obj DA' ⟶ B')
          (_ : IsGroupBaseChange (complexBase σ) rA) (_ : IsGroupBaseChange (complexBase σ) rA')
          (_ : Uniformisation DA (Φ.1 → ℂ)),
          (∀ x, s (σ₀ x) = σ x) ∧
          ∀ j₁ j₂ : Φ.1, j₁ ≠ j₂ → ∃ (α : B ⟶ B) (_ : IsAdditive α) (α' : B' ⟶ B')
            (_ : IsAdditive α') (α₀ : A₀ ⟶ A₀) (_ : IsAdditive α₀) (α₀' : A₀' ⟶ A₀')
            (_ : IsAdditive α₀') (β₀ : A₀ ⟶ A₀) (_ : IsAdditive β₀) (n : ℕ) (αD : DA ⟶ DA)
            (αD' : DA' ⟶ DA') (τ τ' : Φ.1 → L Φ) (χ : Φ.1 → ℂ),
            α₀.left ≫ rA₀.left = rA₀.left ≫ α.left ∧ α₀'.left ≫ rA₀'.left = rA₀'.left ≫ α'.left ∧
            αD.left ≫ rA.left = rA.left ≫ α.left ∧ αD'.left ≫ rA'.left = rA'.left ≫ α'.left ∧
            n ≠ 0 ∧ α₀ ≫ β₀ = n • 𝟙 A₀ ∧
            LinearMap.toMatrix' (tangentMapₗ α z hz hz (genDualBase_eq (L Φ))) =
              Matrix.diagonal τ ∧
            LinearMap.toMatrix' (tangentMapₗ α' z' hz' hz' (genDualBase_eq (L Φ))) =
              Matrix.diagonal τ' ∧
            (∀ x : Φ.1 → ℂ, uA.expMap (fun i ↦ χ i * x i) = uA.expMap x ≫ α₀) ∧
            (∀ x : Φ.1 → ℂ, uA'.expMap (fun i ↦ (starRingEnd ℂ) (χ i) * x i) = uA'.expMap x ≫ α₀') ∧
            (∀ i, σ (τ' i) = (starRingEnd ℂ) (σ (τ i))) ∧ τ' j₁ ≠ τ' j₂) ∧
        (∀ i : Φ.1, (Pi.single i 1 : Φ.1 → L Φ) ∈ lieLattice B z) ∧
        (∀ i : Φ.1, (Pi.single i 1 : Φ.1 → L Φ) ∈ lieLattice B' z') ∧
        (Real.log ((Submodule.span (𝓞 (L Φ)) (Set.range fun i : Φ.1 ↦
            (Pi.single i 1 : Φ.1 → L Φ))).toAddSubgroup.relIndex (lieLattice B z).toAddSubgroup : ℝ) +
          Real.log ((Submodule.span (𝓞 (L Φ)) (Set.range fun i : Φ.1 ↦
            (Pi.single i 1 : Φ.1 → L Φ))).toAddSubgroup.relIndex (lieLattice B' z').toAddSubgroup : ℝ)) /
            (2 * finrank ℚ (L Φ)) =
          ERH.cmTypeLocalDiscContribution P pl (ERH.localDiscWeight k pl) Φ)
    (h_marked_avg :
      ∀ (t t' : ∀ Φ : P.BottomCMType, (L Φ →+* ℂ) → Φ.1 → ℂ),
        (∀ Φ : P.BottomCMType,
          ∃ (φ₁ : (ERH.bottomCMModelFamily P).K Φ →+* L Φ)
            (φ₂ : (ERH.bottomCMModelFamily P).K (ERH.Colmez.conjType P Φ) →+* L Φ)
            (B B' : Over (Spec (of (𝓞 (L Φ))))) (_ : AddObj B) (_ : AddObj B')
            (p₁ : (Over.map (intBaseOfRingHom φ₁)).obj B ⟶ (ERH.bottomCMModelFamily P).A Φ)
            (p₂ : (Over.map (intBaseOfRingHom φ₂)).obj B' ⟶
              (ERH.bottomCMModelFamily P).A (ERH.Colmez.conjType P Φ))
            (_ : IsGroupBaseChange (intBaseOfRingHom φ₁) (R := ℤ) p₁)
            (_ : IsGroupBaseChange (intBaseOfRingHom φ₂) (R := ℤ) p₂)
            (V : B.left.Opens) (z : Φ.1 → Γ(B.left, V)) (m : ℤ → Matrix Φ.1 Φ.1 (of (L Φ)))
            (_ : IsLieChart B (genericBase (L Φ)) V z m)
            (V' : B'.left.Opens) (z' : Φ.1 → Γ(B'.left, V')) (m' : ℤ → Matrix Φ.1 Φ.1 (of (L Φ)))
            (_ : IsLieChart B' (genericBase (L Φ)) V' z' m')
            (κ κ' : (L Φ →+* ℂ) → ℝ),
            (∀ σ i, t Φ σ i ≠ 0) ∧ (∀ σ i, t' Φ σ i ≠ 0) ∧
            (∀ σ, 0 < κ σ) ∧ (∀ σ, 0 < κ' σ) ∧ (∀ σ, κ σ * κ' σ = 1) ∧
            (∀ σ : L Φ →+* ℂ, IsPeriodDatum B z σ (Matrix.diagonal (t Φ σ)) (κ σ)) ∧
            (∀ σ : L Φ →+* ℂ, IsPeriodDatum B' z' σ (Matrix.diagonal (t' Φ σ)) (κ' σ)) ∧
            (∀ i : Φ.1, (Pi.single i 1 : Φ.1 → L Φ) ∈ lieLattice B z) ∧
            (∀ i : Φ.1, (Pi.single i 1 : Φ.1 → L Φ) ∈ lieLattice B' z') ∧
            (Real.log ((Submodule.span (𝓞 (L Φ)) (Set.range fun i : Φ.1 ↦
                (Pi.single i 1 : Φ.1 → L Φ))).toAddSubgroup.relIndex (lieLattice B z).toAddSubgroup : ℝ) +
              Real.log ((Submodule.span (𝓞 (L Φ)) (Set.range fun i : Φ.1 ↦
                (Pi.single i 1 : Φ.1 → L Φ))).toAddSubgroup.relIndex (lieLattice B' z').toAddSubgroup : ℝ)) /
                (2 * finrank ℚ (L Φ)) =
              ERH.cmTypeLocalDiscContribution P pl (ERH.localDiscWeight k pl) Φ) →
        (∑ Φ : P.BottomCMType, ∑ i : Φ.1, hodgeMarkedHeight (L Φ) (t Φ) (t' Φ) i) /
            (Fintype.card P.BottomCMType : ℝ) =
          -(1 / 2 : ℝ) * (logDeriv P.completedQuadL 0).re +
            (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) -
            (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi))) :
    ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height := by
  have h_ex (Φ : P.BottomCMType) :
      ∃ (t t' : (L Φ →+* ℂ) → Φ.1 → ℂ),
        ∃ (φ₁ : (ERH.bottomCMModelFamily P).K Φ →+* L Φ)
          (φ₂ : (ERH.bottomCMModelFamily P).K (ERH.Colmez.conjType P Φ) →+* L Φ)
          (B B' : Over (Spec (of (𝓞 (L Φ))))) (_ : AddObj B) (_ : AddObj B')
          (p₁ : (Over.map (intBaseOfRingHom φ₁)).obj B ⟶ (ERH.bottomCMModelFamily P).A Φ)
          (p₂ : (Over.map (intBaseOfRingHom φ₂)).obj B' ⟶
            (ERH.bottomCMModelFamily P).A (ERH.Colmez.conjType P Φ))
          (_ : IsGroupBaseChange (intBaseOfRingHom φ₁) (R := ℤ) p₁)
          (_ : IsGroupBaseChange (intBaseOfRingHom φ₂) (R := ℤ) p₂)
          (V : B.left.Opens) (z : Φ.1 → Γ(B.left, V)) (m : ℤ → Matrix Φ.1 Φ.1 (of (L Φ)))
          (_ : IsLieChart B (genericBase (L Φ)) V z m)
          (V' : B'.left.Opens) (z' : Φ.1 → Γ(B'.left, V')) (m' : ℤ → Matrix Φ.1 Φ.1 (of (L Φ)))
          (_ : IsLieChart B' (genericBase (L Φ)) V' z' m')
          (κ κ' : (L Φ →+* ℂ) → ℝ),
          (∀ σ i, t σ i ≠ 0) ∧ (∀ σ i, t' σ i ≠ 0) ∧
          (∀ σ, 0 < κ σ) ∧ (∀ σ, 0 < κ' σ) ∧ (∀ σ, κ σ * κ' σ = 1) ∧
          (∀ σ : L Φ →+* ℂ, IsPeriodDatum B z σ (Matrix.diagonal (t σ)) (κ σ)) ∧
          (∀ σ : L Φ →+* ℂ, IsPeriodDatum B' z' σ (Matrix.diagonal (t' σ)) (κ' σ)) ∧
          (∀ i : Φ.1, (Pi.single i 1 : Φ.1 → L Φ) ∈ lieLattice B z) ∧
          (∀ i : Φ.1, (Pi.single i 1 : Φ.1 → L Φ) ∈ lieLattice B' z') ∧
          (Real.log ((Submodule.span (𝓞 (L Φ)) (Set.range fun i : Φ.1 ↦
              (Pi.single i 1 : Φ.1 → L Φ))).toAddSubgroup.relIndex (lieLattice B z).toAddSubgroup : ℝ) +
            Real.log ((Submodule.span (𝓞 (L Φ)) (Set.range fun i : Φ.1 ↦
              (Pi.single i 1 : Φ.1 → L Φ))).toAddSubgroup.relIndex (lieLattice B' z').toAddSubgroup : ℝ)) /
              (2 * finrank ℚ (L Φ)) =
            ERH.cmTypeLocalDiscContribution P pl (ERH.localDiscWeight k pl) Φ := by
    obtain ⟨φ₁, φ₂, B, B', _, _, p₁, p₂, hbc₁, hbc₂, V, z, m, hz, V', z', m', hz',
      σ₀, A₀, A₀', _, _, rA₀, rA₀', hrA₀, hrA₀', uA, uA', J, J', _, _, N, M, d,
      hu', emb, par, emb', par', hd', fibres, hint, hint', hidx⟩ := h_geom Φ
    have : Nonempty Φ.1 := by
      have hpos : 0 < Fintype.card Φ.1 := by
        rw [Fintype.card_coe, P.card_bottomCMType_val]
        exact Module.finrank_pos
      exact Fintype.card_pos_iff.1 hpos
    obtain ⟨t, t', κ, κ', ht, ht', hκ, hκ', hκκ, hper, hper'⟩ :=
      New.Arakelov.exists_hodgeDual_periodTables hz hz' hrA₀ hrA₀' uA uA' hu' emb par emb' par'
        hd' fibres
    exact ⟨t, t', φ₁, φ₂, B, B', inferInstance, inferInstance, p₁, p₂, hbc₁, hbc₂, V, z, m, hz,
      V', z', m', hz', κ, κ', ht, ht', hκ, hκ', hκκ, hper, hper', hint, hint', hidx⟩
  choose t t' h_pair using h_ex
  exact yuanZhangAveraged_bottomCMModelFamily_of_hodgeDual_markedHeight_avg P pl L t t' h_pair
    (h_marked_avg t t' h_pair)

/-! ## §5. Pointwise Bottom-CM-Type Cyclic Index Theorem (`(1/4) log |discr k|`) & `hidx`-FREE `hAvg` -/

private theorem absNorm_prod_diffIdeal_bottomCMType_sq_eq_of_galoisClosureC_le
    (P : New.Parameters k) (Φ : P.BottomCMType)
    {L : IntermediateField ℚ ℂ} [NumberField L] (hKF_le : New.galoisClosureC P.F ≤ L)
    (emb : Φ.1 → (P.F →+* L))
    (hemb : ∀ (τ : Φ.1) (x : P.F), (emb τ x : ℂ) = τ.1 x) :
    (Ideal.absNorm (∏ τ₁ : Φ.1, ∏ τ₂ ∈ Finset.univ.erase τ₁,
        New.Colmez.diffIdeal (New.Arakelov.ringOfIntegersMap (emb τ₁))
          (New.Arakelov.ringOfIntegersMap (emb τ₂)))) ^ 2 =
      (NumberField.discr k).natAbs ^ Module.finrank ℚ L := by
  let I_bot : Ideal (𝓞 L) :=
    ∏ τ₁ : Φ.1, ∏ τ₂ ∈ Finset.univ.erase τ₁, ERH.MarkedCotangent.diffIdeal (emb τ₁) (emb τ₂)
  change (Ideal.absNorm I_bot) ^ 2 = _
  have h_emb_inj : Function.Injective emb := fun τ₁ τ₂ h ↦ Subtype.ext <| AlgHom.ext fun x ↦ by
    rw [← hemb τ₁ x, ← hemb τ₂ x, h]
  have hI_ne_bot : I_bot ≠ ⊥ := by
    change (∏ τ₁ : Φ.1, ∏ τ₂ ∈ Finset.univ.erase τ₁,
      ERH.MarkedCotangent.diffIdeal (emb τ₁) (emb τ₂)) ≠ 0
    rw [Finset.prod_ne_zero_iff]
    intro τ₁ _
    rw [Finset.prod_ne_zero_iff]
    intro τ₂ hτ₂
    exact ERH.MarkedCotangent.diffIdeal_ne_bot_of_ne
      (fun h ↦ (Finset.mem_erase.1 hτ₂).1 (h_emb_inj h.symm))
  have h_lhs_pos : 0 < (Ideal.absNorm I_bot) ^ 2 :=
    pow_pos (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hI_ne_bot)) 2
  have h_rhs_pos : 0 < (NumberField.discr k).natAbs ^ Module.finrank ℚ L :=
    pow_pos (Int.natAbs_pos.2 (NumberField.discr_ne_zero k)) _
  -- Restrict embeddings `ρ : L →ₐ[ℚ] ℂ` to `Gal(K_F / ℚ)` acting transitively on `P.BottomCMType`.
  let K_F := New.galoisClosureC P.F
  let : Algebra K_F L := (IntermediateField.inclusion hKF_le).toAlgebra
  let inclKF : K_F →ₐ[ℚ] L := IntermediateField.inclusion hKF_le
  have h_img_KF (ρ : L →ₐ[ℚ] ℂ) (x : K_F) : ρ (inclKF x) ∈ K_F := by
    let M : IntermediateField ℚ ℂ :=
      { carrier := { a : ℂ | ∃ ha : a ∈ K_F, ρ (inclKF ⟨a, ha⟩) ∈ K_F }
        add_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          refine ⟨K_F.add_mem ha hb, ?_⟩
          have h1 : (⟨a + b, K_F.add_mem ha hb⟩ : K_F) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
          rw [h1, map_add, map_add]; exact K_F.add_mem ha' hb'
        zero_mem' := ⟨K_F.zero_mem, by
          have h1 : (⟨0, K_F.zero_mem⟩ : K_F) = 0 := rfl
          rw [h1, map_zero, map_zero]; exact K_F.zero_mem⟩
        mul_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          refine ⟨K_F.mul_mem ha hb, ?_⟩
          have h1 : (⟨a * b, K_F.mul_mem ha hb⟩ : K_F) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
          rw [h1, map_mul, map_mul]; exact K_F.mul_mem ha' hb'
        one_mem' := ⟨K_F.one_mem, by
          have h1 : (⟨1, K_F.one_mem⟩ : K_F) = 1 := rfl
          rw [h1, map_one, map_one]; exact K_F.one_mem⟩
        inv_mem' := by
          rintro a ⟨ha, ha'⟩
          refine ⟨K_F.inv_mem ha, ?_⟩
          have h1 : (⟨a⁻¹, K_F.inv_mem ha⟩ : K_F) = (⟨a, ha⟩ : K_F)⁻¹ := rfl
          rw [h1, map_inv₀, map_inv₀]; exact K_F.inv_mem ha'
        algebraMap_mem' := fun q ↦ ⟨K_F.algebraMap_mem q, by
          have h1 : (⟨algebraMap ℚ ℂ q, K_F.algebraMap_mem q⟩ : K_F) = algebraMap ℚ K_F q := rfl
          rw [h1, AlgHom.commutes, AlgHom.commutes]; exact K_F.algebraMap_mem q⟩ }
    have hKF_le_M : K_F ≤ M := by
      rw [show K_F = ⨆ σ : P.F →+* ℂ, σ.toRatAlgHom.fieldRange from
        New.galoisClosureC_eq_iSup_fieldRange P.F]
      refine iSup_le fun σ ↦ ?_
      rintro _ ⟨a, rfl⟩
      refine ⟨New.mem_galoisClosureC P.F σ a, ?_⟩
      let σ' : P.F →+* ℂ :=
        ρ.toRingHom.comp (inclKF.toRingHom.comp (New.toGaloisClosureC P.F σ).toRingHom)
      exact New.mem_galoisClosureC P.F σ' a
    exact (hKF_le_M x.2).2
  let γOf (ρ : L →ₐ[ℚ] ℂ) : Gal(K_F / ℚ) :=
    let hom : K_F →ₐ[ℚ] K_F :=
      { toFun := fun x ↦ ⟨ρ (inclKF x), h_img_KF ρ x⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y ↦ Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y ↦ Subtype.ext (by simp)
        commutes' := fun q ↦ Subtype.ext (by simp) }
    AlgEquiv.ofBijective hom ⟨hom.injective,
      (LinearMap.injective_iff_surjective (f := hom.toLinearMap)).1 hom.injective⟩
  let ΦOf (ρ : L →ₐ[ℚ] ℂ) : P.BottomCMType := P.galActCMType (γOf ρ) Φ
  have h_gamma_fib (γ₀ : Gal(K_F / ℚ)) :
      (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ γOf ρ = γ₀).card = Module.finrank K_F L := by
    have hset : (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ γOf ρ = γ₀) =
        ERH.MarkedCotangent.extEmbs K_F L (K_F.val.comp γ₀.toAlgHom) := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ERH.MarkedCotangent.extEmbs]
      constructor
      · intro hγ; ext x; exact congrArg (fun g : Gal(K_F / ℚ) ↦ (g x : ℂ)) hγ
      · intro hres; apply AlgEquiv.ext; intro x; apply Subtype.ext
        exact AlgHom.congr_fun hres x
    rw [hset, ERH.MarkedCotangent.card_extEmbs K_F L]
  have h_gal_fib (Φ₁ Φ₂ : P.BottomCMType) :
      (Finset.univ.filter fun γ : Gal(K_F / ℚ) ↦ P.galActCMType γ Φ = Φ₁).card =
      (Finset.univ.filter fun γ : Gal(K_F / ℚ) ↦ P.galActCMType γ Φ = Φ₂).card := by
    obtain ⟨g, hg⟩ := P.exists_gal_map_bottomCMType Φ₁ Φ₂
    refine Finset.card_bij (fun γ _ ↦ g * γ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro γ hγ
      have h1 : P.galActCMType γ Φ = Φ₁ := (Finset.mem_filter.1 hγ).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      apply Subtype.ext; ext σ
      change σ ∈ Φ.1.image (P.galActEmb (g * γ)) ↔ _
      rw [← hg]
      change σ ∈ Φ.1.image (P.galActEmb (g * γ)) ↔ σ ∈ Φ₁.1.image (P.galActEmb g)
      rw [← h1]
      change σ ∈ Φ.1.image (P.galActEmb (g * γ)) ↔
        σ ∈ (Φ.1.image (P.galActEmb γ)).image (P.galActEmb g)
      rw [Finset.image_image]
      have hcomp : P.galActEmb (g * γ) = P.galActEmb g ∘ P.galActEmb γ :=
        funext (P.galActEmb_mul g γ)
      rw [hcomp]
    · intro γ hγ
      have h2 : P.galActCMType γ Φ = Φ₂ := (Finset.mem_filter.1 hγ).2
      refine ⟨g⁻¹ * γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left g γ⟩
      have hmul : P.galActCMType (g⁻¹ * γ) Φ = P.galActCMType g⁻¹ (P.galActCMType γ Φ) := by
        apply Subtype.ext; ext σ
        change σ ∈ Φ.1.image (P.galActEmb (g⁻¹ * γ)) ↔
          σ ∈ (Φ.1.image (P.galActEmb γ)).image (P.galActEmb g⁻¹)
        rw [Finset.image_image]
        have hcomp : P.galActEmb (g⁻¹ * γ) = P.galActEmb g⁻¹ ∘ P.galActEmb γ :=
          funext (P.galActEmb_mul g⁻¹ γ)
        rw [hcomp]
      have hinv : P.galActCMType g⁻¹ Φ₂ = Φ₁ := by
        rw [← hg]
        apply Subtype.ext; ext τ
        change τ ∈ (Φ₁.1.image (P.galActEmb g)).image (P.galActEmb g⁻¹) ↔ τ ∈ Φ₁.1
        rw [Finset.image_image]
        have hcomp : P.galActEmb g⁻¹ ∘ P.galActEmb g = id := by
          funext u; change P.galActEmb g⁻¹ (P.galActEmb g u) = u
          rw [← P.galActEmb_mul, inv_mul_cancel, P.galActEmb_one]
        rw [hcomp, Finset.image_id]
      rw [hmul, h2, hinv]
  have h_const_fib (Φ₁ Φ₂ : P.BottomCMType) :
      (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Φ₁).card =
        (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Φ₂).card := by
    have h_decom (Ψ : P.BottomCMType) :
        (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Ψ).card =
          (Finset.univ.filter fun γ : Gal(K_F / ℚ) ↦ P.galActCMType γ Φ = Ψ).card *
            Module.finrank K_F L := by
      have hbiU : (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Ψ) =
          (Finset.univ.filter fun γ : Gal(K_F / ℚ) ↦ P.galActCMType γ Φ = Ψ).biUnion
            (fun γ ↦ Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ γOf ρ = γ) := by
        ext ρ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, ΦOf]
        exact ⟨fun h ↦ ⟨γOf ρ, h, rfl⟩, fun ⟨_, h, hγ⟩ ↦ hγ ▸ h⟩
      have hdisj : Set.PairwiseDisjoint
          ((Finset.univ.filter fun γ : Gal(K_F / ℚ) ↦ P.galActCMType γ Φ = Ψ) : Set (Gal(K_F / ℚ)))
          (fun γ ↦ Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ γOf ρ = γ) := by
        intro γ₁ _ γ₂ _ hne
        exact Finset.disjoint_left.2 fun ρ h1 h2 ↦
          hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      rw [hbiU, Finset.card_biUnion hdisj,
        Finset.sum_congr rfl fun γ _ ↦ h_gamma_fib γ, Finset.sum_const, smul_eq_mul]
    rw [h_decom Φ₁, h_decom Φ₂, h_gal_fib Φ₁ Φ₂]
  have h_fiber_card (Ψ : P.BottomCMType) :
      (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Ψ).card * Fintype.card P.BottomCMType =
        Module.finrank ℚ L := by
    have hsum : ∑ Φ' : P.BottomCMType, (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Φ').card =
        Module.finrank ℚ L := by
      rw [← AlgHom.card ℚ L ℂ, ← Finset.card_univ, ← Finset.card_biUnion]
      · congr 1; ext ρ; simp
      · intro Φ₁ _ Φ₂ _ hne
        exact Finset.disjoint_left.2 fun ρ h1 h2 ↦
          hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [← hsum, Finset.sum_congr rfl fun Φ' _ ↦ h_const_fib Φ' Ψ, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm]
  -- Compare `ℂ_[p]`-norms at every prime `p`!
  have h_norm_eq (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p] :
      ‖(((Ideal.absNorm I_bot) ^ 2 : ℕ) : ℂ_[p])‖ =
        ‖(((NumberField.discr k).natAbs ^ Module.finrank ℚ L : ℕ) : ℂ_[p])‖ := by
    let fEmb (ρ : L →ₐ[ℚ] ℂ) (τ : Φ.1) : P.F →ₐ[ℚ] ℂ :=
      (ρ.toRingHom.comp (emb τ)).toRatAlgHom
    have hfEmb_inj (ρ : L →ₐ[ℚ] ℂ) : Function.Injective (fEmb ρ) := fun τ₁ τ₂ h ↦
      h_emb_inj (RingHom.ext fun x ↦ ρ.injective (AlgHom.congr_fun h x))
    have hS_eq (ρ : L →ₐ[ℚ] ℂ) : Finset.univ.image (fEmb ρ) = (ΦOf ρ).1 := by
      ext σ
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      change (∃ τ : Φ.1, fEmb ρ τ = σ) ↔ σ ∈ Φ.1.image (P.galActEmb (γOf ρ))
      rw [Finset.mem_image]
      constructor
      · rintro ⟨τ, rfl⟩
        refine ⟨τ.1, τ.2, ?_⟩
        ext x
        change (γOf ρ (New.toGaloisClosureC P.F τ.1.toRingHom x) : ℂ) = ρ (emb τ x)
        have hval : (inclKF (New.toGaloisClosureC P.F τ.1.toRingHom x) : ℂ) = (emb τ x : ℂ) := by
          change (New.toGaloisClosureC P.F τ.1.toRingHom x : ℂ) = _; rw [hemb τ]; rfl
        have h_eq_L : inclKF (New.toGaloisClosureC P.F τ.1.toRingHom x) = emb τ x := Subtype.ext hval
        change ρ (inclKF _) = _; rw [h_eq_L]
      · rintro ⟨τ, hτ, rfl⟩
        refine ⟨⟨τ, hτ⟩, ?_⟩
        ext x
        change ρ (emb ⟨τ, hτ⟩ x) = (γOf ρ (New.toGaloisClosureC P.F τ.toRingHom x) : ℂ)
        have hval : (inclKF (New.toGaloisClosureC P.F τ.toRingHom x) : ℂ) =
            (emb ⟨τ, hτ⟩ x : ℂ) := by
          change (New.toGaloisClosureC P.F τ.toRingHom x : ℂ) = _; rw [hemb ⟨τ, hτ⟩]; rfl
        have h_eq_L : inclKF (New.toGaloisClosureC P.F τ.toRingHom x) = emb ⟨τ, hτ⟩ x :=
          Subtype.ext hval
        change _ = ρ (inclKF _); rw [h_eq_L]
    let W (ρ : L →ₐ[ℚ] ℂ) : ℝ :=
      ∏ φ₁ ∈ (ΦOf ρ).1, ∏ φ₂ ∈ (ΦOf ρ).1.erase φ₁, ERH.MarkedCotangent.pairDist P.F p φ₁ φ₂
    have hW_compl (ρ : L →ₐ[ℚ] ℂ) :
        (∏ φ₁ ∈ (ΦOf ρ).1ᶜ, ∏ φ₂ ∈ (ΦOf ρ).1ᶜ.erase φ₁, ERH.MarkedCotangent.pairDist P.F p φ₁ φ₂) =
          W ρ := by
      let : New.CMType P.F := ERH.BottomCMModel.bottomCMTypeInstance P Φ
      have hconj_inj : Function.Injective P.conjEmb :=
        Function.Involutive.injective P.conjEmb_conjEmb
      have hconj_mem (φ : P.F →ₐ[ℚ] ℂ) : P.conjEmb φ ∈ (ΦOf ρ).1 ↔ φ ∈ (ΦOf ρ).1ᶜ := by
        rw [Finset.mem_compl]
        have := (ΦOf ρ).2 (P.conjEmb φ)
        rw [P.conjEmb_conjEmb] at this
        exact this
      refine Finset.prod_bij (fun φ₁ _ ↦ P.conjEmb φ₁)
        (fun φ₁ hφ₁ ↦ (hconj_mem φ₁).2 hφ₁)
        (fun _ _ _ _ h ↦ hconj_inj h)
        (fun φ₁ hφ₁ ↦ ⟨P.conjEmb φ₁, (hconj_mem (P.conjEmb φ₁)).1 (by rwa [P.conjEmb_conjEmb]),
          P.conjEmb_conjEmb φ₁⟩)
        fun φ₁ _ ↦ ?_
      refine Finset.prod_bij (fun φ₂ _ ↦ P.conjEmb φ₂) ?_
        (fun _ _ _ _ h ↦ hconj_inj h) ?_ fun φ₂ _ ↦
        (ERH.MarkedCotangent.pairDist_conj_eq p φ₁ φ₂).symm
      · intro φ₂ hφ₂
        exact Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hφ₂).1 (hconj_inj h),
          (hconj_mem φ₂).2 (Finset.mem_erase.1 hφ₂).2⟩
      · intro φ₂ hφ₂
        refine ⟨P.conjEmb φ₂, Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hφ₂).1
          (by rw [← h, P.conjEmb_conjEmb]),
          (hconj_mem (P.conjEmb φ₂)).1 (by rw [P.conjEmb_conjEmb]; exact (Finset.mem_erase.1 hφ₂).2)⟩,
          P.conjEmb_conjEmb φ₂⟩
    have h_pointwise (ρ : L →ₐ[ℚ] ℂ) :
        W ρ ^ 2 * ERH.MarkedCotangent.crossBottomProd P p (ΦOf ρ) =
          ‖(NumberField.discr P.F : ℂ_[p])‖ := by
      rw [← ERH.MarkedCotangent.prod_pairDist_eq_norm_discr P.F p, sq, ← hW_compl ρ]
      have hunion : (Finset.univ : Finset (P.F →ₐ[ℚ] ℂ)) = (ΦOf ρ).1 ∪ (ΦOf ρ).1ᶜ :=
        (Finset.union_compl (ΦOf ρ).1).symm
      have hsplit_outer :
          (∏ φ₁ : P.F →ₐ[ℚ] ℂ, ∏ φ₂ ∈ Finset.univ.erase φ₁,
              ERH.MarkedCotangent.pairDist P.F p φ₁ φ₂) =
            (∏ φ₁ ∈ (ΦOf ρ).1, ∏ φ₂ ∈ Finset.univ.erase φ₁,
              ERH.MarkedCotangent.pairDist P.F p φ₁ φ₂) *
            (∏ φ₁ ∈ (ΦOf ρ).1ᶜ, ∏ φ₂ ∈ Finset.univ.erase φ₁,
              ERH.MarkedCotangent.pairDist P.F p φ₁ φ₂) := by
        trans (∏ φ₁ ∈ (ΦOf ρ).1 ∪ (ΦOf ρ).1ᶜ,
            ∏ φ₂ ∈ Finset.univ.erase φ₁, ERH.MarkedCotangent.pairDist P.F p φ₁ φ₂)
        · rw [← hunion]
        · exact Finset.prod_union disjoint_compl_right
      have hsplit_in (φ₁ : P.F →ₐ[ℚ] ℂ) (hφ₁ : φ₁ ∈ (ΦOf ρ).1) :
          (∏ φ₂ ∈ (Finset.univ : Finset (P.F →ₐ[ℚ] ℂ)).erase φ₁,
              ERH.MarkedCotangent.pairDist P.F p φ₁ φ₂) =
            (∏ φ₂ ∈ (ΦOf ρ).1.erase φ₁, ERH.MarkedCotangent.pairDist P.F p φ₁ φ₂) *
            (∏ φ₂ ∈ (ΦOf ρ).1ᶜ, ERH.MarkedCotangent.pairDist P.F p φ₁ φ₂) := by
        have hset : (Finset.univ : Finset (P.F →ₐ[ℚ] ℂ)).erase φ₁ =
            (ΦOf ρ).1.erase φ₁ ∪ (ΦOf ρ).1ᶜ := by
          ext φ₂
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_compl]
          by_cases h : φ₂ ∈ (ΦOf ρ).1
          · simp [h]
          · simp [h, show φ₂ ≠ φ₁ from fun heq ↦ h (heq ▸ hφ₁)]
        have hdisj : Disjoint ((ΦOf ρ).1.erase φ₁) (ΦOf ρ).1ᶜ :=
          Finset.disjoint_left.2 fun φ₂ h1 h2 ↦ Finset.mem_compl.1 h2 (Finset.mem_erase.1 h1).2
        rw [hset, Finset.prod_union hdisj]
      have hsplit_out (φ₁ : P.F →ₐ[ℚ] ℂ) (hφ₁ : φ₁ ∈ (ΦOf ρ).1ᶜ) :
          (∏ φ₂ ∈ (Finset.univ : Finset (P.F →ₐ[ℚ] ℂ)).erase φ₁,
              ERH.MarkedCotangent.pairDist P.F p φ₁ φ₂) =
            (∏ φ₂ ∈ (ΦOf ρ).1ᶜ.erase φ₁, ERH.MarkedCotangent.pairDist P.F p φ₁ φ₂) *
            (∏ φ₂ ∈ (ΦOf ρ).1, ERH.MarkedCotangent.pairDist P.F p φ₁ φ₂) := by
        have hset : (Finset.univ : Finset (P.F →ₐ[ℚ] ℂ)).erase φ₁ =
            (ΦOf ρ).1ᶜ.erase φ₁ ∪ (ΦOf ρ).1 := by
          ext φ₂
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_compl]
          by_cases h : φ₂ ∈ (ΦOf ρ).1
          · simp [h, show φ₂ ≠ φ₁ from fun heq ↦ Finset.mem_compl.1 hφ₁ (heq ▸ h)]
          · simp [h]
        have hdisj : Disjoint ((ΦOf ρ).1ᶜ.erase φ₁) (ΦOf ρ).1 :=
          Finset.disjoint_left.2 fun φ₂ h1 h2 ↦ Finset.mem_compl.1 (Finset.mem_erase.1 h1).2 h2
        rw [hset, Finset.prod_union hdisj]
      rw [hsplit_outer, Finset.prod_congr rfl hsplit_in, Finset.prod_congr rfl hsplit_out,
        Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      dsimp only [W, ERH.MarkedCotangent.crossBottomProd]
      rw [hW_compl ρ]
      dsimp only [W]
      ring
    have hW_eq_idealDist (ρ : L →ₐ[ℚ] ℂ) :
        W ρ = ERH.MarkedCotangent.idealDist L p I_bot ρ := by
      let fDist : Ideal (𝓞 L) →* ℝ :=
        { toFun := fun I ↦ ERH.MarkedCotangent.idealDist L p I ρ
          map_one' := by rw [Ideal.one_eq_top]; exact ERH.MarkedCotangent.idealDist_top ρ
          map_mul' := fun I J ↦ ERH.MarkedCotangent.idealDist_mul I J ρ }
      have hI_dist : ERH.MarkedCotangent.idealDist L p I_bot ρ =
          ∏ τ₁ : Φ.1, ∏ τ₂ ∈ Finset.univ.erase τ₁,
            ERH.MarkedCotangent.pairDist P.F p (fEmb ρ τ₁) (fEmb ρ τ₂) := by
        change fDist (∏ τ₁ : Φ.1, ∏ τ₂ ∈ Finset.univ.erase τ₁,
          ERH.MarkedCotangent.diffIdeal (emb τ₁) (emb τ₂)) = _
        rw [map_prod]
        refine Finset.prod_congr rfl fun τ₁ _ ↦ ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun τ₂ _ ↦
          ERH.MarkedCotangent.idealDist_diffIdeal_eq_pairDist (emb τ₁) (emb τ₂) ρ
      rw [hI_dist]
      dsimp only [W]
      rw [← hS_eq ρ]
      symm
      refine Finset.prod_bij (fun τ₁ _ ↦ fEmb ρ τ₁)
        (fun τ₁ _ ↦ Finset.mem_image.2 ⟨τ₁, Finset.mem_univ _, rfl⟩)
        (fun _ _ _ _ h ↦ hfEmb_inj ρ h)
        (fun σ₁ hσ₁ ↦ by
          obtain ⟨τ₁, _, rfl⟩ := Finset.mem_image.1 hσ₁
          exact ⟨τ₁, Finset.mem_univ _, rfl⟩)
        fun τ₁ _ ↦ ?_
      refine Finset.prod_bij (fun τ₂ _ ↦ fEmb ρ τ₂) ?_
        (fun _ _ _ _ h ↦ hfEmb_inj ρ h) ?_ fun _ _ ↦ rfl
      · intro τ₂ hτ₂
        exact Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hτ₂).1 (hfEmb_inj ρ h),
          Finset.mem_image.2 ⟨τ₂, Finset.mem_univ _, rfl⟩⟩
      · intro σ₂ hσ₂
        obtain ⟨τ₂, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hσ₂).2
        exact ⟨τ₂, Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hσ₂).1 (congrArg (fEmb ρ) h),
          Finset.mem_univ _⟩, rfl⟩
    have hprod_W : (∏ ρ : L →ₐ[ℚ] ℂ, W ρ) = ‖((Ideal.absNorm I_bot : ℕ) : ℂ_[p])‖ := by
      rw [Finset.prod_congr rfl fun ρ _ ↦ hW_eq_idealDist ρ,
        ERH.MarkedCotangent.prod_idealDist_eq_norm_absNorm L p I_bot hI_ne_bot]
    have h_mul_all := Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      fun (ρ : L →ₐ[ℚ] ℂ) _ ↦ h_pointwise ρ
    rw [Finset.prod_mul_distrib, Finset.prod_pow, hprod_W, Finset.prod_const,
      Finset.card_univ, AlgHom.card ℚ L ℂ] at h_mul_all
    have h_prod_cross :
        (∏ ρ : L →ₐ[ℚ] ℂ, ERH.MarkedCotangent.crossBottomProd P p (ΦOf ρ)) =
          (‖(NumberField.discr k : ℂ_[p])‖ * ‖(P.d : ℂ_[p])‖) ^ Module.finrank ℚ L := by
      have h_pow_eq :
          (∏ ρ : L →ₐ[ℚ] ℂ, ERH.MarkedCotangent.crossBottomProd P p (ΦOf ρ)) ^
              Fintype.card P.BottomCMType =
            ((‖(NumberField.discr k : ℂ_[p])‖ * ‖(P.d : ℂ_[p])‖) ^ Module.finrank ℚ L) ^
              Fintype.card P.BottomCMType := by
        have hpart : (Finset.univ : Finset (L →ₐ[ℚ] ℂ)) =
            (Finset.univ : Finset P.BottomCMType).biUnion
              (fun Ψ ↦ Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Ψ) := by
          ext ρ; simp
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset P.BottomCMType) : Set P.BottomCMType)
            (fun Ψ ↦ Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Ψ) := by
          intro Φ₁ _ Φ₂ _ hne
          exact Finset.disjoint_left.2 fun ρ h1 h2 ↦
            hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
        conv_lhs => rw [hpart, Finset.prod_biUnion hdisj]
        rw [← Finset.prod_pow]
        have h_each (Ψ : P.BottomCMType) :
            (∏ ρ ∈ Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Ψ,
              ERH.MarkedCotangent.crossBottomProd P p (ΦOf ρ)) ^ Fintype.card P.BottomCMType =
              (ERH.MarkedCotangent.crossBottomProd P p Ψ) ^ Module.finrank ℚ L := by
          rw [Finset.prod_congr rfl fun ρ hρ ↦ by rw [(Finset.mem_filter.1 hρ).2],
            Finset.prod_const, ← pow_mul, h_fiber_card Ψ]
        rw [Finset.prod_congr rfl fun Ψ _ ↦ h_each Ψ, Finset.prod_pow,
          ERH.MarkedCotangent.prod_crossBottomProd_eq P p, ← pow_mul, ← pow_mul,
          mul_comm (Fintype.card P.BottomCMType) _]
      have hcard_pos : 0 < Fintype.card P.BottomCMType :=
        Fintype.card_pos_iff.2 ⟨P.vacuumBottomCMType⟩
      have h_nn1 : 0 ≤ ∏ ρ : L →ₐ[ℚ] ℂ, ERH.MarkedCotangent.crossBottomProd P p (ΦOf ρ) :=
        Finset.prod_nonneg fun _ _ ↦
          mul_nonneg
            (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
              ERH.MarkedCotangent.pairDist_nonneg _ _)
            (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
              ERH.MarkedCotangent.pairDist_nonneg _ _)
      have h_nn2 : 0 ≤ (‖(NumberField.discr k : ℂ_[p])‖ * ‖(P.d : ℂ_[p])‖) ^ Module.finrank ℚ L := by
        positivity
      exact (pow_left_inj₀ h_nn1 h_nn2 hcard_pos.ne').1 h_pow_eq
    have h_discrF : ‖(NumberField.discr P.F : ℂ_[p])‖ =
        ‖(NumberField.discr k : ℂ_[p])‖ ^ 2 * ‖(P.d : ℂ_[p])‖ := by
      have h1 : ‖((NumberField.discr P.F).natAbs : ℂ_[p])‖ = ‖(NumberField.discr P.F : ℂ_[p])‖ := by
        rcases Int.natAbs_eq (NumberField.discr P.F) with h | h
        · conv_rhs => rw [h, Int.cast_natCast]
        · conv_rhs => rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
      have h2 : ‖((NumberField.discr k).natAbs : ℂ_[p])‖ = ‖(NumberField.discr k : ℂ_[p])‖ := by
        rcases Int.natAbs_eq (NumberField.discr k) with h | h
        · conv_rhs => rw [h, Int.cast_natCast]
        · conv_rhs => rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
      rw [← h1, ← h2, P.natAbs_discr_F_eq, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
    have h_factor_ne : (‖(NumberField.discr k : ℂ_[p])‖ * ‖(P.d : ℂ_[p])‖) ^ Module.finrank ℚ L ≠ 0 := by
      refine pow_ne_zero _ (mul_ne_zero (norm_ne_zero_iff.2 ?_) (norm_ne_zero_iff.2 ?_))
      · exact Int.cast_ne_zero.2 (NumberField.discr_ne_zero k)
      · exact Nat.cast_ne_zero.2 P.d_prime.ne_zero
    rw [h_prod_cross, h_discrF] at h_mul_all
    have h_cancel : ‖((Ideal.absNorm I_bot : ℕ) : ℂ_[p])‖ ^ 2 =
        ‖(NumberField.discr k : ℂ_[p])‖ ^ Module.finrank ℚ L := by
      refine mul_right_cancel₀ h_factor_ne ?_
      rw [h_mul_all, ← mul_pow]
      congr 1; ring
    have h2 : ‖((NumberField.discr k).natAbs : ℂ_[p])‖ = ‖(NumberField.discr k : ℂ_[p])‖ := by
      rcases Int.natAbs_eq (NumberField.discr k) with h | h
      · conv_rhs => rw [h, Int.cast_natCast]
      · conv_rhs => rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
    rw [Nat.cast_pow, norm_pow, Nat.cast_pow, norm_pow, h2]
    exact h_cancel
  -- Equal `p`-adic norms at every prime `p` imply equal positive natural numbers!
  refine Nat.eq_of_factorization_eq h_lhs_pos.ne' h_rhs_pos.ne' fun p ↦ ?_
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    let : New.PadicPlace p := ⟨New.complexToCp (New.exists_ringEquiv_extend
      New.mk_complex_eq_mk_padicAlgCl (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl p))
      (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl p)).injective).choose⟩
    have hnorm_fac (n : ℕ) (hn : n ≠ 0) :
        ‖(n : ℂ_[p])‖ = ((p : ℝ)⁻¹) ^ (n.factorization p) := by
      have hdecomp : n = p ^ (n.factorization p) * (n / p ^ (n.factorization p)) :=
        (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
      have hcop : p.Coprime (n / p ^ (n.factorization p)) := by
        rw [hp.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hp hn
      conv_lhs => rw [hdecomp]
      rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, New.norm_p_eq_inv,
        hcop.norm_natCast_eq_one ℂ_[p], mul_one]
    have heq := h_norm_eq p
    rw [hnorm_fac _ h_lhs_pos.ne', hnorm_fac _ h_rhs_pos.ne'] at heq
    have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.pos)
    exact StrictAnti.injective (pow_right_strictAnti₀ hp_inv_pos
      (inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt))) heq
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Unconditional exact bottom-CM-type difference-ideal norm identity for EVERY totally real `k`,
EVERY `P : New.Parameters k`, EVERY bottom CM type `Φ : P.BottomCMType`, and EVERY number field
`L : IntermediateField ℚ ℂ` containing `Φ` (zero monogenicity, all primes incl. `p = 2`!):**
`(absNorm ∏_{τ₁ ≠ τ₂ ∈ Φ.1} 𝔡_L(τ₁, τ₂))² = |NumberField.discr k|^[L : ℚ]`. -/
theorem absNorm_prod_diffIdeal_bottomCMType_sq_eq
    (P : New.Parameters k) (Φ : P.BottomCMType)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : Φ.1 → (P.F →+* L))
    (hemb : ∀ (τ : Φ.1) (x : P.F), (emb τ x : ℂ) = τ.1 x) :
    (Ideal.absNorm (∏ τ₁ : Φ.1, ∏ τ₂ ∈ Finset.univ.erase τ₁,
        New.Colmez.diffIdeal (New.Arakelov.ringOfIntegersMap (emb τ₁))
          (New.Arakelov.ringOfIntegersMap (emb τ₂)))) ^ 2 =
      (NumberField.discr k).natAbs ^ Module.finrank ℚ L := by
  let L' : IntermediateField ℚ ℂ := L ⊔ New.galoisClosureC P.F
  have : NumberField L' :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_sup L (New.galoisClosureC P.F) }
  have hLL' : L ≤ L' := le_sup_left
  have hKF_le : New.galoisClosureC P.F ≤ L' := le_sup_right
  let : Algebra L L' := (IntermediateField.inclusion hLL').toAlgebra
  let inc : L →+* L' := (IntermediateField.inclusion hLL').toRingHom
  let emb' : Φ.1 → (P.F →+* L') := fun τ ↦ inc.comp (emb τ)
  have hemb' (τ : Φ.1) (x : P.F) : (emb' τ x : ℂ) = τ.1 x := hemb τ x
  have hbig := absNorm_prod_diffIdeal_bottomCMType_sq_eq_of_galoisClosureC_le P Φ hKF_le emb' hemb'
  let I : Ideal (𝓞 L) :=
    ∏ τ₁ : Φ.1, ∏ τ₂ ∈ Finset.univ.erase τ₁, ERH.MarkedCotangent.diffIdeal (emb τ₁) (emb τ₂)
  let I' : Ideal (𝓞 L') :=
    ∏ τ₁ : Φ.1, ∏ τ₂ ∈ Finset.univ.erase τ₁, ERH.MarkedCotangent.diffIdeal (emb' τ₁) (emb' τ₂)
  have h_emb_inj : Function.Injective emb := fun τ₁ τ₂ h ↦ Subtype.ext <| AlgHom.ext fun x ↦ by
    rw [← hemb τ₁ x, ← hemb τ₂ x, h]
  have hI_ne : I ≠ ⊥ := by
    change (∏ τ₁ : Φ.1, ∏ τ₂ ∈ Finset.univ.erase τ₁,
      ERH.MarkedCotangent.diffIdeal (emb τ₁) (emb τ₂)) ≠ 0
    rw [Finset.prod_ne_zero_iff]; intro τ₁ _
    rw [Finset.prod_ne_zero_iff]; intro τ₂ hτ₂
    exact ERH.MarkedCotangent.diffIdeal_ne_bot_of_ne
      (fun h ↦ (Finset.mem_erase.1 hτ₂).1 (h_emb_inj h.symm))
  have hI'_ne : I' ≠ ⊥ := by
    change (∏ τ₁ : Φ.1, ∏ τ₂ ∈ Finset.univ.erase τ₁,
      ERH.MarkedCotangent.diffIdeal (emb' τ₁) (emb' τ₂)) ≠ 0
    rw [Finset.prod_ne_zero_iff]; intro τ₁ _
    rw [Finset.prod_ne_zero_iff]; intro τ₂ hτ₂
    exact ERH.MarkedCotangent.diffIdeal_ne_bot_of_ne
      (fun h ↦ (Finset.mem_erase.1 hτ₂).1 (h_emb_inj (RingHom.ext fun x ↦
        (IntermediateField.inclusion hLL').injective (RingHom.congr_fun h.symm x))))
  have habs_map : Ideal.absNorm I' = (Ideal.absNorm I) ^ Module.finrank L L' := by
    have hpos1 : 0 < Ideal.absNorm I' := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hI'_ne)
    have hpos2 : 0 < (Ideal.absNorm I) ^ Module.finrank L L' :=
      pow_pos (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hI_ne)) _
    refine Nat.eq_of_factorization_eq hpos1.ne' hpos2.ne' fun p ↦ ?_
    by_cases hp : p.Prime
    · let : Fact p.Prime := ⟨hp⟩
      let : New.PadicPlace p := ⟨New.complexToCp (New.exists_ringEquiv_extend
        New.mk_complex_eq_mk_padicAlgCl (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl p))
        (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl p)).injective).choose⟩
      have h_id_eq (ρ' : L' →ₐ[ℚ] ℂ) :
          ERH.MarkedCotangent.idealDist L' p I' ρ' =
            ERH.MarkedCotangent.idealDist L p I (ERH.MarkedCotangent.restrictEmb (F := L) ρ') := by
        let fD' : Ideal (𝓞 L') →* ℝ :=
          { toFun := fun J ↦ ERH.MarkedCotangent.idealDist L' p J ρ'
            map_one' := by rw [Ideal.one_eq_top]; exact ERH.MarkedCotangent.idealDist_top ρ'
            map_mul' := fun J₁ J₂ ↦ ERH.MarkedCotangent.idealDist_mul J₁ J₂ ρ' }
        let fD : Ideal (𝓞 L) →* ℝ :=
          { toFun := fun J ↦ ERH.MarkedCotangent.idealDist L p J
              (ERH.MarkedCotangent.restrictEmb (F := L) ρ')
            map_one' := by rw [Ideal.one_eq_top]; exact ERH.MarkedCotangent.idealDist_top _
            map_mul' := fun J₁ J₂ ↦ ERH.MarkedCotangent.idealDist_mul J₁ J₂ _ }
        change fD' I' = fD I
        dsimp only [I', I]
        rw [map_prod, map_prod]
        refine Finset.prod_congr rfl fun τ₁ _ ↦ ?_
        rw [map_prod, map_prod]
        refine Finset.prod_congr rfl fun τ₂ _ ↦ ?_
        change ERH.MarkedCotangent.idealDist L' p (ERH.MarkedCotangent.diffIdeal (emb' τ₁) (emb' τ₂)) ρ' =
          ERH.MarkedCotangent.idealDist L p (ERH.MarkedCotangent.diffIdeal (emb τ₁) (emb τ₂)) _
        rw [ERH.MarkedCotangent.idealDist_diffIdeal_eq_pairDist,
          ERH.MarkedCotangent.idealDist_diffIdeal_eq_pairDist]
        rfl
      have h_norm : ‖((Ideal.absNorm I' : ℕ) : ℂ_[p])‖ =
          ‖(((Ideal.absNorm I) ^ Module.finrank L L' : ℕ) : ℂ_[p])‖ := by
        rw [← ERH.MarkedCotangent.prod_idealDist_eq_norm_absNorm L' p I' hI'_ne,
          Nat.cast_pow, norm_pow,
          ← ERH.MarkedCotangent.prod_idealDist_eq_norm_absNorm L p I hI_ne]
        have hpart : (Finset.univ : Finset (L' →ₐ[ℚ] ℂ)) =
            (Finset.univ : Finset (L →ₐ[ℚ] ℂ)).biUnion (ERH.MarkedCotangent.extEmbs L L') := by
          ext ρ'; simp [ERH.MarkedCotangent.extEmbs]
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (L →ₐ[ℚ] ℂ)) : Set (L →ₐ[ℚ] ℂ))
            (ERH.MarkedCotangent.extEmbs L L') := by
          intro ρ₁ _ ρ₂ _ hne
          exact Finset.disjoint_left.2 fun ρ' h1 h2 ↦
            hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
        rw [hpart, Finset.prod_biUnion hdisj, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun ρ _ ↦ ?_
        rw [Finset.prod_congr rfl fun ρ' hρ' ↦ by
            rw [h_id_eq ρ', (Finset.mem_filter.1 hρ').2],
          Finset.prod_const, ERH.MarkedCotangent.card_extEmbs L L' ρ]
      have hnorm_fac (n : ℕ) (hn : n ≠ 0) :
          ‖(n : ℂ_[p])‖ = ((p : ℝ)⁻¹) ^ (n.factorization p) := by
        have hdecomp : n = p ^ (n.factorization p) * (n / p ^ (n.factorization p)) :=
          (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
        have hcop : p.Coprime (n / p ^ (n.factorization p)) := by
          rw [hp.coprime_iff_not_dvd]; exact Nat.not_dvd_ordCompl hp hn
        conv_lhs => rw [hdecomp]
        rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, New.norm_p_eq_inv,
          hcop.norm_natCast_eq_one ℂ_[p], mul_one]
      rw [hnorm_fac _ hpos1.ne', hnorm_fac _ hpos2.ne'] at h_norm
      have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.pos)
      exact StrictAnti.injective (pow_right_strictAnti₀ hp_inv_pos
        (inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt))) h_norm
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hfin : Module.finrank ℚ L' = Module.finrank ℚ L * Module.finrank L L' :=
    (Module.finrank_mul_finrank ℚ L L').symm
  change (Ideal.absNorm I) ^ 2 = (NumberField.discr k).natAbs ^ Module.finrank ℚ L
  have hpow : ((Ideal.absNorm I) ^ 2) ^ Module.finrank L L' =
      ((NumberField.discr k).natAbs ^ Module.finrank ℚ L) ^ Module.finrank L L' := by
    rw [← pow_mul, mul_comm 2, pow_mul, ← habs_map, ← pow_mul, ← hfin]
    exact hbig
  exact Nat.pow_left_injective (Module.finrank_pos (R := L) (M := L')).ne' hpow

/-- **Pointwise bottom-CM-type cyclic Lie-lattice index theorem (`= (1/4) log |discr k|`):**
combines `erh-15`'s `(L1)` (`relIndex_coordLattice_sq_of_cyclic_numberField`) with
`absNorm_prod_diffIdeal_bottomCMType_sq_eq` to prove unconditionally for EVERY totally real `k`,
EVERY `P : New.Parameters k`, EVERY bottom CM type `Φ : P.BottomCMType`, and EVERY primitive
locally `𝓞 P.F`-cyclic lattice `𝓛 ⊆ (Φ.1 → L)`:
`Real.log [𝓛 : 𝓞_L^{Φ.1}] / [L : ℚ] = (1 / 4) * Real.log |NumberField.discr k|`! -/
theorem relIndex_bottomCMType_of_cyclic_lieLattice
    (P : New.Parameters k) (Φ : P.BottomCMType)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : Φ.1 → (P.F →+* L))
    (hemb : ∀ (τ : Φ.1) (x : P.F), (emb τ x : ℂ) = τ.1 x)
    (𝓛 : Submodule (𝓞 L) (Φ.1 → L)) (h_fg : 𝓛.FG)
    (h_stable : ∀ (a : 𝓞 P.F) (x : Φ.1 → L), x ∈ 𝓛 → (fun τ ↦ emb τ a * x τ) ∈ 𝓛)
    (h_cyc : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ m ∈ 𝓛,
      𝓛 ≤ Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb τ a * m τ) ⊔ Q • 𝓛)
    (h_eig : ∀ (τ : Φ.1) (y : L), Pi.single τ y ∈ 𝓛 ↔ y ∈ (algebraMap (𝓞 L) L).range) :
    Real.log ((Submodule.span (𝓞 L) (Set.range fun τ : Φ.1 ↦
        (Pi.single τ 1 : Φ.1 → L))).toAddSubgroup.relIndex 𝓛.toAddSubgroup : ℝ) /
        (Module.finrank ℚ L : ℝ) =
      (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) := by
  have h_inj : Function.Injective emb := fun τ₁ τ₂ h ↦ Subtype.ext <| AlgHom.ext fun x ↦ by
    rw [← hemb τ₁ x, ← hemb τ₂ x, h]
  have hL1 := ERH.MarkedCotangent.relIndex_coordLattice_sq_of_cyclic_numberField emb h_inj 𝓛
    h_fg h_stable h_cyc h_eig
  have hL2 := absNorm_prod_diffIdeal_bottomCMType_sq_eq P Φ emb hemb
  have hpow4 : ((Submodule.span (𝓞 L) (Set.range fun τ : Φ.1 ↦
      (Pi.single τ 1 : Φ.1 → L))).toAddSubgroup.relIndex 𝓛.toAddSubgroup) ^ 4 =
      (NumberField.discr k).natAbs ^ Module.finrank ℚ L := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hL1, hL2]
  have hpow4R : (((Submodule.span (𝓞 L) (Set.range fun τ : Φ.1 ↦
      (Pi.single τ 1 : Φ.1 → L))).toAddSubgroup.relIndex 𝓛.toAddSubgroup : ℝ)) ^ (4 : ℕ) =
      ((NumberField.discr k).natAbs : ℝ) ^ Module.finrank ℚ L := by
    exact_mod_cast hpow4
  have hlog := congrArg Real.log hpow4R
  rw [Real.log_pow, Real.log_pow] at hlog
  have hfin_ne : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  push_cast at hlog
  field_simp [hfin_ne]
  linarith

private theorem restrictInt_diag {L : IntermediateField ℚ ℂ} [NumberField L]
    {P : New.Parameters k} {Φ : P.BottomCMType}
    {B : Over (Spec (of (𝓞 L)))} [AddObj B] (mB : ModuleObj (𝓞 P.F) B)
    {emb : Φ.1 → (P.F →+* L)} {V : B.left.Opens} {z : Φ.1 → Γ(B.left, V)}
    (hzF : letI := mB
      IsLieChart B (genericBase L) V z (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb τ a)) :
    letI : ModuleObj ℤ B := New.instModuleObjInt
    IsLieChart B (genericBase L) V z (fun n : ℤ ↦ Matrix.diagonal fun τ ↦ emb τ (n : 𝓞 P.F)) :=
  letI := mB
  letI : ModuleObj ℤ B := New.instModuleObjInt
  ⟨hzF.1, fun _ _ t ht ↦ ⟨(hzF.2 ht).1, fun _ _ _ y hy ↦
    ⟨fun n ↦ by
      rw [show (n • y : Over.mk t ⟶ B) = (n : 𝓞 P.F) • y from
        (Int.cast_smul_eq_zsmul (𝓞 P.F) n y).symm]
      exact ((hzF.2 ht).2 hy).1 (n : 𝓞 P.F),
    ((hzF.2 ht).2 hy).2⟩⟩⟩

/-- **Core single-`Φ`, `hidx`-FREE, `pl`-FREE, `localDiscWeight`-FREE Hodge-dual height formula on
`ERH.bottomCMModelFamily P` for ANY given period tables `(t, t', κ, κ')`:**
for ANY single bottom CM type `Φ : P.BottomCMType` and ANY smooth pair `(B, B')` over `𝓞 L` with
`faltingsHeight B = complexFaltingsHeight (bottomCMVariety P)` and
`faltingsHeight B' = complexFaltingsHeight (bottomCMVariety P)` (incl. `B'` of period ideal `𝔡⁻¹`),
primitive locally `𝓞 P.F`-cyclic eigen-charts `(z, z')`, and Hodge-dual diagonal period data
`(t, t', κ, κ')`, proves:
```
complexFaltingsHeight (bottomCMVariety P)
  = (∑ i : Φ.1, hodgeMarkedHeight L t t' i) - (1 / 4) * Real.log |NumberField.discr k|
```
with ZERO `hidx`, ZERO `pl`, ZERO `localDiscWeight`, ZERO `M_bot`, ZERO `h_gal`! -/
theorem complexFaltingsHeight_bottomCMVariety_eq_of_hodgeDual_cyclic
    (P : New.Parameters k) (Φ : P.BottomCMType)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (B B' : Over (Spec (of (𝓞 L)))) [AddObj B] [AddObj B']
    [mB : ModuleObj (𝓞 P.F) B] [mB' : ModuleObj (𝓞 P.F) B']
    {dB dB' : ℕ} (hsmB : SmoothOfRelativeDimension dB B.hom)
    (hsmB' : SmoothOfRelativeDimension dB' B'.hom)
    (hB_eq : faltingsHeight B =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (hB'_eq : faltingsHeight B' =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (emb : Φ.1 → (P.F →+* L)) (hemb : ∀ (τ : Φ.1) (x : P.F), (emb τ x : ℂ) = τ.1 x)
    (emb' : Φ.1 → (P.F →+* L))
    (hemb' : ∀ (τ : Φ.1) (x : P.F), (emb' τ x : ℂ) = (P.conjEmb τ.1) x)
    (V : B.left.Opens) (z : Φ.1 → Γ(B.left, V))
    (hzF : IsLieChart B (genericBase L) V z (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb τ a))
    (V' : B'.left.Opens) (z' : Φ.1 → Γ(B'.left, V'))
    (hzF' : IsLieChart B' (genericBase L) V' z' (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb' τ a))
    (h_cyc : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice B z,
      lieLattice B z ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb τ a * u τ) ⊔
          Q • lieLattice B z)
    (h_cyc' : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice B' z',
      lieLattice B' z' ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb' τ a * u τ) ⊔
          Q • lieLattice B' z')
    (h_eig : ∀ (τ : Φ.1) (y : L), Pi.single τ y ∈ lieLattice B z ↔ y ∈ (algebraMap (𝓞 L) L).range)
    (h_eig' : ∀ (τ : Φ.1) (y : L),
      Pi.single τ y ∈ lieLattice B' z' ↔ y ∈ (algebraMap (𝓞 L) L).range)
    (t t' : (L →+* ℂ) → Φ.1 → ℂ) (κ κ' : (L →+* ℂ) → ℝ)
    (ht : ∀ σ i, t σ i ≠ 0) (ht' : ∀ σ i, t' σ i ≠ 0)
    (hκ : ∀ σ, 0 < κ σ) (hκ' : ∀ σ, 0 < κ' σ) (hκκ : ∀ σ, κ σ * κ' σ = 1)
    (hper : letI : ModuleObj ℤ B := New.instModuleObjInt
      ∀ σ : L →+* ℂ, IsPeriodDatum B z σ (Matrix.diagonal (t σ)) (κ σ))
    (hper' : letI : ModuleObj ℤ B' := New.instModuleObjInt
      ∀ σ : L →+* ℂ, IsPeriodDatum B' z' σ (Matrix.diagonal (t' σ)) (κ' σ)) :
    New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) =
      (∑ i : Φ.1, hodgeMarkedHeight L t t' i) -
        (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) := by
  have h_stable (a : 𝓞 P.F) (x : Φ.1 → L) (hx : x ∈ lieLattice B z) :
      (fun τ ↦ emb τ a * x τ) ∈ lieLattice B z := by
    have h1 := lieLattice_mulVec_mem hzF a hx
    convert h1 using 1; funext τ; rw [Matrix.mulVec_diagonal]
  have h_stable' (a : 𝓞 P.F) (x : Φ.1 → L) (hx : x ∈ lieLattice B' z') :
      (fun τ ↦ emb' τ a * x τ) ∈ lieLattice B' z' := by
    have h1 := lieLattice_mulVec_mem hzF' a hx
    convert h1 using 1; funext τ; rw [Matrix.mulVec_diagonal]
  have hidx_B := relIndex_bottomCMType_of_cyclic_lieLattice P Φ emb hemb (lieLattice B z)
    (lieLattice_fg hsmB hzF) h_stable h_cyc h_eig
  let eConj : Φ.1 ≃ (ERH.Colmez.conjType P Φ).1 :=
    { toFun := fun τ ↦ ⟨P.conjEmb τ.1, Finset.mem_image.2 ⟨τ.1, τ.2, rfl⟩⟩
      invFun := fun σ ↦ ⟨P.conjEmb σ.1, by
        obtain ⟨τ, hτ, hEq⟩ := Finset.mem_image.1 σ.2
        rw [← hEq, P.conjEmb_conjEmb]; exact hτ⟩
      left_inv := fun τ ↦ Subtype.ext (P.conjEmb_conjEmb τ.1)
      right_inv := fun σ ↦ Subtype.ext (P.conjEmb_conjEmb σ.1) }
  let eL : (Φ.1 → L) →ₗ[𝓞 L] ((ERH.Colmez.conjType P Φ).1 → L) :=
    (LinearEquiv.funCongrLeft L L eConj.symm).toLinearMap.restrictScalars (𝓞 L)
  let 𝓛' : Submodule (𝓞 L) ((ERH.Colmez.conjType P Φ).1 → L) := (lieLattice B' z').map eL
  have hmem_𝓛' (x : (ERH.Colmez.conjType P Φ).1 → L) :
      x ∈ 𝓛' ↔ (x ∘ eConj) ∈ lieLattice B' z' := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hcomp : eL y ∘ eConj = y := by funext τ; simp [eL]
      rwa [hcomp]
    · intro hx
      refine ⟨x ∘ eConj, hx, ?_⟩
      funext σ; simp [eL]
  have hidx_B'_eq :
      (Submodule.span (𝓞 L) (Set.range fun τ : Φ.1 ↦ (Pi.single τ 1 : Φ.1 → L))).toAddSubgroup.relIndex
          (lieLattice B' z').toAddSubgroup =
        (Submodule.span (𝓞 L) (Set.range fun σ : (ERH.Colmez.conjType P Φ).1 ↦
          (Pi.single σ 1 : (ERH.Colmez.conjType P Φ).1 → L))).toAddSubgroup.relIndex
            𝓛'.toAddSubgroup := by
    let eAdd : (Φ.1 → L) ≃+ ((ERH.Colmez.conjType P Φ).1 → L) :=
      (LinearEquiv.funCongrLeft L L eConj.symm).toAddEquiv
    have hmap_std :
        (Submodule.span (𝓞 L) (Set.range fun τ : Φ.1 ↦ (Pi.single τ 1 : Φ.1 → L))).toAddSubgroup.map
          eAdd.toAddMonoidHom =
        (Submodule.span (𝓞 L) (Set.range fun σ : (ERH.Colmez.conjType P Φ).1 ↦
          (Pi.single σ 1 : (ERH.Colmez.conjType P Φ).1 → L))).toAddSubgroup := by
      have hsub : Submodule.map eL
          (Submodule.span (𝓞 L) (Set.range fun τ : Φ.1 ↦ (Pi.single τ 1 : Φ.1 → L))) =
          Submodule.span (𝓞 L) (Set.range fun σ : (ERH.Colmez.conjType P Φ).1 ↦
            (Pi.single σ 1 : (ERH.Colmez.conjType P Φ).1 → L)) := by
        rw [Submodule.map_span]
        congr 1; ext v; simp only [Set.mem_image, Set.mem_range]
        constructor
        · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
          refine ⟨eConj τ, ?_⟩
          funext σ
          change (Pi.single (eConj τ) (1 : L) : (ERH.Colmez.conjType P Φ).1 → L) σ =
            (Pi.single τ (1 : L) : Φ.1 → L) (eConj.symm σ)
          by_cases h : σ = eConj τ
          · subst h; simp
          · have hne : eConj.symm σ ≠ τ := fun h' ↦ h (by rw [← h', Equiv.apply_symm_apply])
            simp [h, hne]
        · rintro ⟨σ, rfl⟩
          refine ⟨Pi.single (eConj.symm σ) 1, ⟨eConj.symm σ, rfl⟩, ?_⟩
          funext σ'
          change (Pi.single (eConj.symm σ) (1 : L) : Φ.1 → L) (eConj.symm σ') =
            (Pi.single σ (1 : L) : (ERH.Colmez.conjType P Φ).1 → L) σ'
          by_cases h : σ' = σ
          · subst h; simp
          · simp [h, eConj.symm.injective.ne h]
      exact congrArg Submodule.toAddSubgroup hsub
    have hmap_L : (lieLattice B' z').toAddSubgroup.map eAdd.toAddMonoidHom = 𝓛'.toAddSubgroup := rfl
    rw [← hmap_std, ← hmap_L]
    exact (AddSubgroup.relIndex_map_map_of_injective _ _ eAdd.injective).symm
  have hidx_B' :
      Real.log ((Submodule.span (𝓞 L) (Set.range fun i : Φ.1 ↦
          (Pi.single i 1 : Φ.1 → L))).toAddSubgroup.relIndex (lieLattice B' z').toAddSubgroup : ℝ) /
          (Module.finrank ℚ L : ℝ) =
        (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) := by
    rw [hidx_B'_eq]
    refine relIndex_bottomCMType_of_cyclic_lieLattice P (ERH.Colmez.conjType P Φ)
      (fun σ ↦ emb' (eConj.symm σ)) (fun σ x ↦ ?_) 𝓛'
      ((lieLattice_fg hsmB' hzF').map eL) (fun a x hx ↦ ?_) (fun Q hQ ↦ ?_) (fun σ y ↦ ?_)
    · rw [hemb' (eConj.symm σ) x]; exact congrArg (fun f : P.F →ₐ[ℚ] ℂ ↦ f x) (P.conjEmb_conjEmb σ.1)
    · rw [hmem_𝓛'] at hx ⊢; convert h_stable' a (x ∘ eConj) hx using 1; funext τ; simp
    · obtain ⟨u, hu, hle⟩ := h_cyc' Q hQ
      refine ⟨eL u, ⟨u, hu, rfl⟩, fun x hx ↦ ?_⟩
      have hmem := hle ((hmem_𝓛' x).1 hx)
      rw [Submodule.mem_sup] at hmem ⊢
      obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := hmem
      refine ⟨eL y₁, ?_, eL y₂, ?_, ?_⟩
      · refine Submodule.span_induction
          (p := fun v _ ↦ eL v ∈
            Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦
              fun σ ↦ emb' (eConj.symm σ) a * eL u σ))
          ?_ ?_ ?_ ?_ hy₁
        · rintro _ ⟨a, rfl⟩
          exact Submodule.subset_span ⟨a, by funext σ; rfl⟩
        · simp
        · intro v₁ v₂ _ _ hv₁ hv₂; rw [map_add]; exact Submodule.add_mem _ hv₁ hv₂
        · intro r v _ hv; rw [map_smul]; exact Submodule.smul_mem _ r hv
      · refine Submodule.smul_induction_on hy₂ (fun q hq v hv ↦ ?_) (fun v₁ v₂ hv₁ hv₂ ↦ ?_)
        · rw [map_smul]; exact Submodule.smul_mem_smul hq ⟨v, hv, rfl⟩
        · rw [map_add]; exact Submodule.add_mem _ hv₁ hv₂
      · funext σ
        have h := congrFun hsum (eConj.symm σ)
        simpa [eL] using h
    · rw [hmem_𝓛']
      have hcomp : (Pi.single σ y : (ERH.Colmez.conjType P Φ).1 → L) ∘ eConj =
          Pi.single (eConj.symm σ) y := by
        funext τ
        change (Pi.single σ y : (ERH.Colmez.conjType P Φ).1 → L) (eConj τ) =
          (Pi.single (eConj.symm σ) y : Φ.1 → L) τ
        by_cases h : τ = eConj.symm σ
        · subst h; simp
        · have hne : eConj τ ≠ σ := fun h' ↦ h (by rw [← h', Equiv.symm_apply_apply])
          simp [h, hne]
      rw [hcomp]
      exact h_eig' (eConj.symm σ) y
  let : ModuleObj ℤ B := New.instModuleObjInt
  let : ModuleObj ℤ B' := New.instModuleObjInt
  let hz := restrictInt_diag mB hzF
  let hz' := restrictInt_diag mB' hzF'
  have hadd := faltingsHeight_add_eq_of_hodgeDualPair hsmB hsmB' hz hz' ht ht' hκ hκ' hκκ
    hper hper' (fun i ↦ (h_eig i 1).2 ⟨1, map_one _⟩) (fun i ↦ (h_eig' i 1).2 ⟨1, map_one _⟩)
  rw [hB_eq, hB'_eq] at hadd
  have hsplit :
      (Real.log ((Submodule.span (𝓞 L) (Set.range fun i : Φ.1 ↦
          (Pi.single i 1 : Φ.1 → L))).toAddSubgroup.relIndex (lieLattice B z).toAddSubgroup : ℝ) +
        Real.log ((Submodule.span (𝓞 L) (Set.range fun i : Φ.1 ↦
          (Pi.single i 1 : Φ.1 → L))).toAddSubgroup.relIndex (lieLattice B' z').toAddSubgroup : ℝ)) /
        (2 * finrank ℚ L) =
      (Real.log ((Submodule.span (𝓞 L) (Set.range fun i : Φ.1 ↦
          (Pi.single i 1 : Φ.1 → L))).toAddSubgroup.relIndex (lieLattice B z).toAddSubgroup : ℝ) /
        finrank ℚ L +
       Real.log ((Submodule.span (𝓞 L) (Set.range fun i : Φ.1 ↦
          (Pi.single i 1 : Φ.1 → L))).toAddSubgroup.relIndex (lieLattice B' z').toAddSubgroup : ℝ) /
        finrank ℚ L) / 2 := by ring
  rw [hsplit, hidx_B, hidx_B'] at hadd
  linarith

/-- **LIVE `erh-14 PKT-q220` (`IsDualPeriodPairAtInt.exists_periodData`) Consumer on
`ERH.bottomCMModelFamily P`:**
for ANY single `Φ : P.BottomCMType`, smooth `(B, B')` with actual bottom heights, primitive locally
`𝓞 P.F`-cyclic eigen-charts `(z, z')`, and ANY given tables `(t, t')` with
`IsDualPeriodPairAtInt z z' (s σ) N rA₀ rA₀' uA uA' σ (t σ) (t' σ)` at every `σ : L →+* ℂ`
(matching `erh-14`'s `exists_physicalIdeal_hodgeDualPairs` + `erh-1`'s
`exists_physicalIdeal_adjointFibres`!), proves:
```
complexFaltingsHeight (bottomCMVariety P)
  = (∑ i : Φ.1, hodgeMarkedHeight L t t' i) - (1 / 4) * Real.log |NumberField.discr k|
```
with ZERO `fibres`, ZERO `κ/κ'`, ZERO `IsPeriodDatum`, ZERO `hidx`, ZERO `pl`, ZERO `M_bot`, ZERO `h_gal`! -/
theorem complexFaltingsHeight_bottomCMVariety_eq_of_dualPeriodPairs_cyclic
    (P : New.Parameters k) (Φ : P.BottomCMType)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (B B' : Over (Spec (of (𝓞 L)))) [AddObj B] [AddObj B']
    [mB : ModuleObj (𝓞 P.F) B] [mB' : ModuleObj (𝓞 P.F) B']
    {dB dB' : ℕ} (hsmB : SmoothOfRelativeDimension dB B.hom)
    (hsmB' : SmoothOfRelativeDimension dB' B'.hom)
    (hB_eq : faltingsHeight B =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (hB'_eq : faltingsHeight B' =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (emb : Φ.1 → (P.F →+* L)) (hemb : ∀ (τ : Φ.1) (x : P.F), (emb τ x : ℂ) = τ.1 x)
    (emb' : Φ.1 → (P.F →+* L))
    (hemb' : ∀ (τ : Φ.1) (x : P.F), (emb' τ x : ℂ) = (P.conjEmb τ.1) x)
    (V : B.left.Opens) (z : Φ.1 → Γ(B.left, V))
    (hzF : IsLieChart B (genericBase L) V z (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb τ a))
    (V' : B'.left.Opens) (z' : Φ.1 → Γ(B'.left, V'))
    (hzF' : IsLieChart B' (genericBase L) V' z' (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb' τ a))
    (h_cyc : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice B z,
      lieLattice B z ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb τ a * u τ) ⊔
          Q • lieLattice B z)
    (h_cyc' : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice B' z',
      lieLattice B' z' ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb' τ a * u τ) ⊔
          Q • lieLattice B' z')
    (h_eig : ∀ (τ : Φ.1) (y : L), Pi.single τ y ∈ lieLattice B z ↔ y ∈ (algebraMap (𝓞 L) L).range)
    (h_eig' : ∀ (τ : Φ.1) (y : L),
      Pi.single τ y ∈ lieLattice B' z' ↔ y ∈ (algebraMap (𝓞 L) L).range)
    {σ₀ : L →+* ℂ} {A₀ A₀' : Over (Spec (of ℂ))} [AddObj A₀] [AddObj A₀']
    {J : Type} {N : LineBundle A₀.left J}
    {rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ B}
    {rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ B'}
    {uA : Uniformisation A₀ (Φ.1 → ℂ)} {uA' : Uniformisation A₀' (Φ.1 → ℂ)}
    (t t' : (L →+* ℂ) → Φ.1 → ℂ)
    (ht : ∀ σ i, t σ i ≠ 0) (ht' : ∀ σ i, t' σ i ≠ 0)
    (h_dpp : ∀ σ : L →+* ℂ, ∃ s : ℂ ≃+* ℂ,
      New.Arakelov.IsDualPeriodPairAtInt z z' s N rA₀ rA₀' uA uA' σ (t σ) (t' σ)) :
    New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) =
      (∑ i : Φ.1, hodgeMarkedHeight L t t' i) -
        (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) := by
  have hne : Nonempty Φ.1 := by
    have hpos : 0 < Fintype.card Φ.1 := by
      rw [Fintype.card_coe, P.card_bottomCMType_val]; exact Module.finrank_pos
    exact Fintype.card_pos_iff.1 hpos
  have hex (σ : L →+* ℂ) :
      letI : ModuleObj ℤ B := New.instModuleObjInt
      letI : ModuleObj ℤ B' := New.instModuleObjInt
      ∃ κ κ' : ℝ, 0 < κ ∧ 0 < κ' ∧ κ * κ' = 1 ∧
        IsPeriodDatum B z σ (Matrix.diagonal (t σ)) κ ∧
        IsPeriodDatum B' z' σ (Matrix.diagonal (t' σ)) κ' := by
    obtain ⟨s, hs⟩ := h_dpp σ
    exact New.Arakelov.IsDualPeriodPairAtInt.exists_periodData hs
  choose κ κ' hκ hκ' hκκ hper hper' using hex
  exact complexFaltingsHeight_bottomCMVariety_eq_of_hodgeDual_cyclic P Φ B B' hsmB hsmB'
    hB_eq hB'_eq emb hemb emb' hemb' V z hzF V' z' hzF' h_cyc h_cyc' h_eig h_eig'
    t t' κ κ' ht ht' hκ hκ' hκκ hper hper'

/-- **Flagship `C/END-19` (`hAvg`) producer directly consuming `erh-14 PKT-q220`
(`IsDualPeriodPairAtInt.exists_periodData`) on ANY single `Φ : P.BottomCMType`:**
ZERO `fibres`, ZERO `κ/κ'`, ZERO `IsPeriodDatum`, ZERO `hidx`, ZERO `pl`, ZERO `localDiscWeight`,
ZERO `M_bot`, ZERO `h_gal`! -/
theorem yuanZhangAveraged_bottomCMModelFamily_of_dualPeriodPairs_cyclic
    (P : New.Parameters k) (Φ : P.BottomCMType)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (B B' : Over (Spec (of (𝓞 L)))) [AddObj B] [AddObj B']
    [mB : ModuleObj (𝓞 P.F) B] [mB' : ModuleObj (𝓞 P.F) B']
    {dB dB' : ℕ} (hsmB : SmoothOfRelativeDimension dB B.hom)
    (hsmB' : SmoothOfRelativeDimension dB' B'.hom)
    (hB_eq : faltingsHeight B =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (hB'_eq : faltingsHeight B' =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (emb : Φ.1 → (P.F →+* L)) (hemb : ∀ (τ : Φ.1) (x : P.F), (emb τ x : ℂ) = τ.1 x)
    (emb' : Φ.1 → (P.F →+* L))
    (hemb' : ∀ (τ : Φ.1) (x : P.F), (emb' τ x : ℂ) = (P.conjEmb τ.1) x)
    (V : B.left.Opens) (z : Φ.1 → Γ(B.left, V))
    (hzF : IsLieChart B (genericBase L) V z (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb τ a))
    (V' : B'.left.Opens) (z' : Φ.1 → Γ(B'.left, V'))
    (hzF' : IsLieChart B' (genericBase L) V' z' (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb' τ a))
    (h_cyc : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice B z,
      lieLattice B z ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb τ a * u τ) ⊔
          Q • lieLattice B z)
    (h_cyc' : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice B' z',
      lieLattice B' z' ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb' τ a * u τ) ⊔
          Q • lieLattice B' z')
    (h_eig : ∀ (τ : Φ.1) (y : L), Pi.single τ y ∈ lieLattice B z ↔ y ∈ (algebraMap (𝓞 L) L).range)
    (h_eig' : ∀ (τ : Φ.1) (y : L),
      Pi.single τ y ∈ lieLattice B' z' ↔ y ∈ (algebraMap (𝓞 L) L).range)
    {σ₀ : L →+* ℂ} {A₀ A₀' : Over (Spec (of ℂ))} [AddObj A₀] [AddObj A₀']
    {J : Type} {N : LineBundle A₀.left J}
    {rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ B}
    {rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ B'}
    {uA : Uniformisation A₀ (Φ.1 → ℂ)} {uA' : Uniformisation A₀' (Φ.1 → ℂ)}
    (t t' : (L →+* ℂ) → Φ.1 → ℂ)
    (ht : ∀ σ i, t σ i ≠ 0) (ht' : ∀ σ i, t' σ i ≠ 0)
    (h_dpp : ∀ σ : L →+* ℂ, ∃ s : ℂ ≃+* ℂ,
      New.Arakelov.IsDualPeriodPairAtInt z z' s N rA₀ rA₀' uA uA' σ (t σ) (t' σ))
    (h_marked_sum : (∑ i : Φ.1, hodgeMarkedHeight L t t' i) =
      -(1 / 2 : ℝ) * (logDeriv P.completedQuadL 0).re +
        (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) -
        (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi))) :
    ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height := by
  have hcfh := complexFaltingsHeight_bottomCMVariety_eq_of_dualPeriodPairs_cyclic P Φ B B'
    hsmB hsmB' hB_eq hB'_eq emb hemb emb' hemb' V z hzF V' z' hzF' h_cyc h_cyc' h_eig h_eig'
    t t' ht ht' h_dpp
  refine yuanZhangAveraged_bottomCMModelFamily_of_complexFaltingsHeight_eq P ?_
  rw [hcfh, h_marked_sum]
  ring

/-- **Single-`Φ`, `hidx`-FREE, `pl`-FREE, `localDiscWeight`-FREE Hodge-dual height formula on
`ERH.bottomCMModelFamily P` (consuming `erh-14`'s `New.Arakelov.exists_hodgeDual_periodTables` +
`erh-15`'s `(L1)` + our pointwise bottom-type `(1/4) log |discr k|` theorem!):**
for ANY single bottom CM type `Φ : P.BottomCMType` (e.g. `Φ = P.vacuumBottomCMType`), given ANY
smooth Hodge-dual pair `(B, B')` over `𝓞 L` with `faltingsHeight B = complexFaltingsHeight
(bottomCMVariety P)` and `faltingsHeight B' = complexFaltingsHeight (bottomCMVariety P)` (in
particular `B'` may be an integral model of `(conj Φ, 𝔡⁻¹)` whose height equality comes from
Colmez's isogeny invariance / `erh-1`'s `exists_physicalIdeal_adjointFibres`, NOT necessarily a
base change of `M.A (conjType P Φ)`!), with primitive locally `𝓞 P.F`-cyclic eigen-charts `(z, z')`
and the `exists_hodgeDual_periodTables` fibre data, proves:
```
complexFaltingsHeight (bottomCMVariety P)
  = (∑ i : Φ.1, hodgeMarkedHeight L t t' i) - (1 / 4) * Real.log |NumberField.discr k|
```
with ZERO `hidx`, ZERO `pl`, ZERO `t/t'/κ/κ'`, ZERO `IsPeriodDatum`, ZERO `M_bot`, ZERO `h_gal`! -/
theorem complexFaltingsHeight_bottomCMVariety_eq_of_hodgeDual_cyclic_periodTables
    (P : New.Parameters k) (Φ : P.BottomCMType)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (B B' : Over (Spec (of (𝓞 L)))) [AddObj B] [AddObj B']
    [mB : ModuleObj (𝓞 P.F) B] [mB' : ModuleObj (𝓞 P.F) B']
    {dB dB' : ℕ} (hsmB : SmoothOfRelativeDimension dB B.hom)
    (hsmB' : SmoothOfRelativeDimension dB' B'.hom)
    (hB_eq : faltingsHeight B =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (hB'_eq : faltingsHeight B' =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (emb : Φ.1 → (P.F →+* L)) (hemb : ∀ (τ : Φ.1) (x : P.F), (emb τ x : ℂ) = τ.1 x)
    (emb' : Φ.1 → (P.F →+* L))
    (hemb' : ∀ (τ : Φ.1) (x : P.F), (emb' τ x : ℂ) = (P.conjEmb τ.1) x)
    (V : B.left.Opens) (z : Φ.1 → Γ(B.left, V))
    (hzF : IsLieChart B (genericBase L) V z (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb τ a))
    (V' : B'.left.Opens) (z' : Φ.1 → Γ(B'.left, V'))
    (hzF' : IsLieChart B' (genericBase L) V' z' (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb' τ a))
    (h_cyc : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice B z,
      lieLattice B z ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb τ a * u τ) ⊔
          Q • lieLattice B z)
    (h_cyc' : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice B' z',
      lieLattice B' z' ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb' τ a * u τ) ⊔
          Q • lieLattice B' z')
    (h_eig : ∀ (τ : Φ.1) (y : L), Pi.single τ y ∈ lieLattice B z ↔ y ∈ (algebraMap (𝓞 L) L).range)
    (h_eig' : ∀ (τ : Φ.1) (y : L),
      Pi.single τ y ∈ lieLattice B' z' ↔ y ∈ (algebraMap (𝓞 L) L).range)
    (σ₀ : L →+* ℂ) (A₀ A₀' : Over (Spec (of ℂ))) [IsAbelianScheme A₀] [IsAbelianScheme A₀']
    (rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ B)
    (rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ B')
    (hrA₀ : letI : ModuleObj ℤ B := New.instModuleObjInt
      IsGroupBaseChange (R := ℤ) (complexBase σ₀) rA₀)
    (hrA₀' : letI : ModuleObj ℤ B' := New.instModuleObjInt
      IsGroupBaseChange (R := ℤ) (complexBase σ₀) rA₀')
    (uA : Uniformisation A₀ (Φ.1 → ℂ)) (uA' : Uniformisation A₀' (Φ.1 → ℂ))
    (hu' : uA'.lattice = (ERH.Colmez.hodgePeriodPairing Φ.1).dualSubmodule uA.lattice)
    {J J' : Type} [Finite J] [Finite J'] {N : LineBundle A₀.left J} {M : LineBundle A₀'.left J'}
    (hN : N.IsProjEmbedding A₀.hom) (par : N.picClass.ParallelogramLaw)
    (hM : M.IsProjEmbedding A₀'.hom) (par' : M.picClass.ParallelogramLaw)
    {d : ℕ} (hd' : SmoothOfRelativeDimension d A₀'.hom)
    (fibres : letI : ModuleObj ℤ B := New.instModuleObjInt
      letI : ModuleObj ℤ B' := New.instModuleObjInt
      ∀ σ : L →+* ℂ, ∃ (s : ℂ ≃+* ℂ) (DA DA' : Over (Spec (of ℂ))) (_ : AddObj DA)
      (_ : IsAbelianScheme DA') (_ : ModuleObj ℤ DA) (_ : ModuleObj ℤ DA')
      (rA : (Over.map (complexBase σ)).obj DA ⟶ B) (rA' : (Over.map (complexBase σ)).obj DA' ⟶ B')
      (_ : IsGroupBaseChange (complexBase σ) rA) (_ : IsGroupBaseChange (complexBase σ) rA')
      (_ : Uniformisation DA (Φ.1 → ℂ)),
      (∀ x, s (σ₀ x) = σ x) ∧
      ∀ j₁ j₂ : Φ.1, j₁ ≠ j₂ → ∃ (α : B ⟶ B) (_ : IsAdditive α) (α' : B' ⟶ B')
        (_ : IsAdditive α') (α₀ : A₀ ⟶ A₀) (_ : IsAdditive α₀) (α₀' : A₀' ⟶ A₀')
        (_ : IsAdditive α₀') (β₀ : A₀ ⟶ A₀) (_ : IsAdditive β₀) (n : ℕ) (αD : DA ⟶ DA)
        (αD' : DA' ⟶ DA') (τ τ' : Φ.1 → L) (χ : Φ.1 → ℂ),
        α₀.left ≫ rA₀.left = rA₀.left ≫ α.left ∧ α₀'.left ≫ rA₀'.left = rA₀'.left ≫ α'.left ∧
        αD.left ≫ rA.left = rA.left ≫ α.left ∧ αD'.left ≫ rA'.left = rA'.left ≫ α'.left ∧
        n ≠ 0 ∧ α₀ ≫ β₀ = n • 𝟙 A₀ ∧
        LinearMap.toMatrix' (tangentMapₗ α z (restrictInt_diag mB hzF) (restrictInt_diag mB hzF)
            (genDualBase_eq L)) = Matrix.diagonal τ ∧
        LinearMap.toMatrix' (tangentMapₗ α' z' (restrictInt_diag mB' hzF') (restrictInt_diag mB' hzF')
            (genDualBase_eq L)) = Matrix.diagonal τ' ∧
        (∀ x : Φ.1 → ℂ, uA.expMap (fun i ↦ χ i * x i) = uA.expMap x ≫ α₀) ∧
        (∀ x : Φ.1 → ℂ, uA'.expMap (fun i ↦ (starRingEnd ℂ) (χ i) * x i) = uA'.expMap x ≫ α₀') ∧
        (∀ i, σ (τ' i) = (starRingEnd ℂ) (σ (τ i))) ∧ τ' j₁ ≠ τ' j₂) :
    letI : ModuleObj ℤ B := New.instModuleObjInt
    letI : ModuleObj ℤ B' := New.instModuleObjInt
    ∃ (t t' : (L →+* ℂ) → Φ.1 → ℂ) (κ κ' : (L →+* ℂ) → ℝ),
      (∀ σ i, t σ i ≠ 0) ∧ (∀ σ i, t' σ i ≠ 0) ∧ (∀ σ, 0 < κ σ) ∧ (∀ σ, 0 < κ' σ) ∧
      (∀ σ, κ σ * κ' σ = 1) ∧
      (∀ σ : L →+* ℂ, IsPeriodDatum B z σ (Matrix.diagonal (t σ)) (κ σ)) ∧
      (∀ σ : L →+* ℂ, IsPeriodDatum B' z' σ (Matrix.diagonal (t' σ)) (κ' σ)) ∧
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) =
        (∑ i : Φ.1, hodgeMarkedHeight L t t' i) -
          (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) := by
  have hne : Nonempty Φ.1 := by
    have hpos : 0 < Fintype.card Φ.1 := by
      rw [Fintype.card_coe, P.card_bottomCMType_val]; exact Module.finrank_pos
    exact Fintype.card_pos_iff.1 hpos
  let hz := restrictInt_diag mB hzF
  let hz' := restrictInt_diag mB' hzF'
  obtain ⟨t, t', κ, κ', ht, ht', hκ, hκ', hκκ, hper, hper'⟩ :=
    let : ModuleObj ℤ B := New.instModuleObjInt
    let : ModuleObj ℤ B' := New.instModuleObjInt
    New.Arakelov.exists_hodgeDual_periodTables hz hz' hrA₀ hrA₀' uA uA' hu' hN par hM par'
      hd' fibres
  exact ⟨t, t', κ, κ', ht, ht', hκ, hκ', hκκ, hper, hper',
    complexFaltingsHeight_bottomCMVariety_eq_of_hodgeDual_cyclic P Φ B B' hsmB hsmB'
      hB_eq hB'_eq emb hemb emb' hemb' V z hzF V' z' hzF' h_cyc h_cyc' h_eig h_eig'
      t t' κ κ' ht ht' hκ hκ' hκκ hper hper'⟩

/-- **Flagship `hidx`-FREE, `pl`-FREE, `localDiscWeight`-FREE `C/END-19` (`hAvg`) producer on
`ERH.bottomCMModelFamily P`:**
combines `complexFaltingsHeight_bottomCMVariety_eq_of_hodgeDual_cyclic_periodTables` (consuming
`erh-14`'s `exists_hodgeDual_periodTables`, `erh-15`'s `(L1)`, and our pointwise `(1/4) log |discr k|`
theorem — works for ANY smooth pair `(B, B')` with actual bottom heights, incl. `B'` of period
ideal `𝔡⁻¹`!) with `ERH.yuanZhangAveraged_bottomCMModelFamily_of_complexFaltingsHeight_eq`! -/
theorem yuanZhangAveraged_bottomCMModelFamily_of_hodgeDual_cyclic_periodTables
    (P : New.Parameters k) (Φ : P.BottomCMType)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (B B' : Over (Spec (of (𝓞 L)))) [AddObj B] [AddObj B']
    [mB : ModuleObj (𝓞 P.F) B] [mB' : ModuleObj (𝓞 P.F) B']
    {dB dB' : ℕ} (hsmB : SmoothOfRelativeDimension dB B.hom)
    (hsmB' : SmoothOfRelativeDimension dB' B'.hom)
    (hB_eq : faltingsHeight B =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (hB'_eq : faltingsHeight B' =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (emb : Φ.1 → (P.F →+* L)) (hemb : ∀ (τ : Φ.1) (x : P.F), (emb τ x : ℂ) = τ.1 x)
    (emb' : Φ.1 → (P.F →+* L))
    (hemb' : ∀ (τ : Φ.1) (x : P.F), (emb' τ x : ℂ) = (P.conjEmb τ.1) x)
    (V : B.left.Opens) (z : Φ.1 → Γ(B.left, V))
    (hzF : IsLieChart B (genericBase L) V z (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb τ a))
    (V' : B'.left.Opens) (z' : Φ.1 → Γ(B'.left, V'))
    (hzF' : IsLieChart B' (genericBase L) V' z' (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb' τ a))
    (h_cyc : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice B z,
      lieLattice B z ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb τ a * u τ) ⊔
          Q • lieLattice B z)
    (h_cyc' : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice B' z',
      lieLattice B' z' ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb' τ a * u τ) ⊔
          Q • lieLattice B' z')
    (h_eig : ∀ (τ : Φ.1) (y : L), Pi.single τ y ∈ lieLattice B z ↔ y ∈ (algebraMap (𝓞 L) L).range)
    (h_eig' : ∀ (τ : Φ.1) (y : L),
      Pi.single τ y ∈ lieLattice B' z' ↔ y ∈ (algebraMap (𝓞 L) L).range)
    (σ₀ : L →+* ℂ) (A₀ A₀' : Over (Spec (of ℂ))) [IsAbelianScheme A₀] [IsAbelianScheme A₀']
    (rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ B)
    (rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ B')
    (hrA₀ : letI : ModuleObj ℤ B := New.instModuleObjInt
      IsGroupBaseChange (R := ℤ) (complexBase σ₀) rA₀)
    (hrA₀' : letI : ModuleObj ℤ B' := New.instModuleObjInt
      IsGroupBaseChange (R := ℤ) (complexBase σ₀) rA₀')
    (uA : Uniformisation A₀ (Φ.1 → ℂ)) (uA' : Uniformisation A₀' (Φ.1 → ℂ))
    (hu' : uA'.lattice = (ERH.Colmez.hodgePeriodPairing Φ.1).dualSubmodule uA.lattice)
    {J J' : Type} [Finite J] [Finite J'] {N : LineBundle A₀.left J} {M : LineBundle A₀'.left J'}
    (hN : N.IsProjEmbedding A₀.hom) (par : N.picClass.ParallelogramLaw)
    (hM : M.IsProjEmbedding A₀'.hom) (par' : M.picClass.ParallelogramLaw)
    {d : ℕ} (hd' : SmoothOfRelativeDimension d A₀'.hom)
    (fibres : letI : ModuleObj ℤ B := New.instModuleObjInt
      letI : ModuleObj ℤ B' := New.instModuleObjInt
      ∀ σ : L →+* ℂ, ∃ (s : ℂ ≃+* ℂ) (DA DA' : Over (Spec (of ℂ))) (_ : AddObj DA)
      (_ : IsAbelianScheme DA') (_ : ModuleObj ℤ DA) (_ : ModuleObj ℤ DA')
      (rA : (Over.map (complexBase σ)).obj DA ⟶ B) (rA' : (Over.map (complexBase σ)).obj DA' ⟶ B')
      (_ : IsGroupBaseChange (complexBase σ) rA) (_ : IsGroupBaseChange (complexBase σ) rA')
      (_ : Uniformisation DA (Φ.1 → ℂ)),
      (∀ x, s (σ₀ x) = σ x) ∧
      ∀ j₁ j₂ : Φ.1, j₁ ≠ j₂ → ∃ (α : B ⟶ B) (_ : IsAdditive α) (α' : B' ⟶ B')
        (_ : IsAdditive α') (α₀ : A₀ ⟶ A₀) (_ : IsAdditive α₀) (α₀' : A₀' ⟶ A₀')
        (_ : IsAdditive α₀') (β₀ : A₀ ⟶ A₀) (_ : IsAdditive β₀) (n : ℕ) (αD : DA ⟶ DA)
        (αD' : DA' ⟶ DA') (τ τ' : Φ.1 → L) (χ : Φ.1 → ℂ),
        α₀.left ≫ rA₀.left = rA₀.left ≫ α.left ∧ α₀'.left ≫ rA₀'.left = rA₀'.left ≫ α'.left ∧
        αD.left ≫ rA.left = rA.left ≫ α.left ∧ αD'.left ≫ rA'.left = rA'.left ≫ α'.left ∧
        n ≠ 0 ∧ α₀ ≫ β₀ = n • 𝟙 A₀ ∧
        LinearMap.toMatrix' (tangentMapₗ α z (restrictInt_diag mB hzF) (restrictInt_diag mB hzF)
            (genDualBase_eq L)) = Matrix.diagonal τ ∧
        LinearMap.toMatrix' (tangentMapₗ α' z' (restrictInt_diag mB' hzF') (restrictInt_diag mB' hzF')
            (genDualBase_eq L)) = Matrix.diagonal τ' ∧
        (∀ x : Φ.1 → ℂ, uA.expMap (fun i ↦ χ i * x i) = uA.expMap x ≫ α₀) ∧
        (∀ x : Φ.1 → ℂ, uA'.expMap (fun i ↦ (starRingEnd ℂ) (χ i) * x i) = uA'.expMap x ≫ α₀') ∧
        (∀ i, σ (τ' i) = (starRingEnd ℂ) (σ (τ i))) ∧ τ' j₁ ≠ τ' j₂)
    (h_marked_sum : letI : ModuleObj ℤ B := New.instModuleObjInt
      letI : ModuleObj ℤ B' := New.instModuleObjInt
      ∀ (t t' : (L →+* ℂ) → Φ.1 → ℂ) (κ κ' : (L →+* ℂ) → ℝ),
      (∀ σ i, t σ i ≠ 0) → (∀ σ i, t' σ i ≠ 0) → (∀ σ, 0 < κ σ) → (∀ σ, 0 < κ' σ) →
      (∀ σ, κ σ * κ' σ = 1) →
      (∀ σ : L →+* ℂ, IsPeriodDatum B z σ (Matrix.diagonal (t σ)) (κ σ)) →
      (∀ σ : L →+* ℂ, IsPeriodDatum B' z' σ (Matrix.diagonal (t' σ)) (κ' σ)) →
      (∑ i : Φ.1, hodgeMarkedHeight L t t' i) =
        -(1 / 2 : ℝ) * (logDeriv P.completedQuadL 0).re +
          (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) -
          (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi))) :
    ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height := by
  obtain ⟨t, t', κ, κ', ht, ht', hκ, hκ', hκκ, hper, hper', hcfh⟩ :=
    complexFaltingsHeight_bottomCMVariety_eq_of_hodgeDual_cyclic_periodTables P Φ B B'
      hsmB hsmB' hB_eq hB'_eq emb hemb emb' hemb' V z hzF V' z' hzF' h_cyc h_cyc' h_eig h_eig'
      σ₀ A₀ A₀' rA₀ rA₀' hrA₀ hrA₀' uA uA' hu' hN par hM par' hd' fibres
  refine yuanZhangAveraged_bottomCMModelFamily_of_complexFaltingsHeight_eq P ?_
  rw [hcfh, h_marked_sum t t' κ κ' ht ht' hκ hκ' hκκ hper hper']
  ring

/-! ## §6. Axis-Content Fractional Ideals & `h_eig`-FREE Bottom-CM-Type Cyclic Height Formula -/

open scoped nonZeroDivisors

/-- The `τ`-th coordinate-line fractional ideal `{ y : L | Pi.single τ y ∈ lieLattice B z }` of
any Lie chart `z` on a smooth commutative group scheme `B / Spec (𝓞 L)`. -/
def lieLatticeAxisIdeal {L : IntermediateField ℚ ℂ} [NumberField L]
    {B : Over (Spec (of (𝓞 L)))} [AddObj B] {O : Type} [Ring O] [ModuleObj O B]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : B.left.Opens} {z : ι → Γ(B.left, V)} {m : O → Matrix ι ι (of L)}
    {d : ℕ} (hsm : SmoothOfRelativeDimension d B.hom)
    (hz : IsLieChart B (genericBase L) V z m) (τ : ι) :
    FractionalIdeal (𝓞 L)⁰ L where
  val := (lieLattice B z).comap (LinearMap.single (𝓞 L) (fun _ : ι ↦ L) τ)
  property := by
    obtain ⟨d₀, hd₀_ne, hd₀⟩ :=
      New.exists_denominator_of_fg (lieLattice B z) (New.Arakelov.lieLattice_fg hsm hz)
    refine ⟨d₀, mem_nonZeroDivisors_iff_ne_zero.2 fun h ↦ hd₀_ne (by rw [h, map_zero]), fun y hy ↦ ?_⟩
    obtain ⟨r, hr⟩ := hd₀ (Pi.single τ y) hy τ
    refine ⟨r, ?_⟩
    rw [Pi.single_eq_same] at hr
    simpa [Algebra.smul_def] using hr

@[simp]
lemma mem_lieLatticeAxisIdeal_iff {L : IntermediateField ℚ ℂ} [NumberField L]
    {B : Over (Spec (of (𝓞 L)))} [AddObj B] {O : Type} [Ring O] [ModuleObj O B]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : B.left.Opens} {z : ι → Γ(B.left, V)} {m : O → Matrix ι ι (of L)}
    {d : ℕ} (hsm : SmoothOfRelativeDimension d B.hom)
    (hz : IsLieChart B (genericBase L) V z m) (τ : ι) (y : L) :
    y ∈ lieLatticeAxisIdeal hsm hz τ ↔ Pi.single τ y ∈ lieLattice B z := Iff.rfl

theorem lieLatticeAxisIdeal_ne_zero {L : IntermediateField ℚ ℂ} [NumberField L]
    {B : Over (Spec (of (𝓞 L)))} [AddObj B] {O : Type} [Ring O] [ModuleObj O B]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : B.left.Opens} {z : ι → Γ(B.left, V)} {m : O → Matrix ι ι (of L)}
    {d : ℕ} (hsm : SmoothOfRelativeDimension d B.hom)
    (hz : IsLieChart B (genericBase L) V z m) (τ : ι) :
    lieLatticeAxisIdeal hsm hz τ ≠ 0 := by
  obtain ⟨d₀, hd₀, hd₀_mem⟩ := ERH.exists_single_mem_lieLattice_of_smooth hsm hz
  intro h0
  have hmem : algebraMap (𝓞 L) L d₀ ∈ lieLatticeAxisIdeal hsm hz τ := hd₀_mem τ
  rw [h0, FractionalIdeal.mem_zero_iff (𝓞 L)⁰] at hmem
  exact hd₀ ((map_eq_zero_iff _ RingOfIntegers.coe_injective).1 hmem)

theorem lieLatticeAxisIdeal_eq_one_iff {L : IntermediateField ℚ ℂ} [NumberField L]
    {B : Over (Spec (of (𝓞 L)))} [AddObj B] {O : Type} [Ring O] [ModuleObj O B]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : B.left.Opens} {z : ι → Γ(B.left, V)} {m : O → Matrix ι ι (of L)}
    {d : ℕ} (hsm : SmoothOfRelativeDimension d B.hom)
    (hz : IsLieChart B (genericBase L) V z m) (τ : ι) :
    lieLatticeAxisIdeal hsm hz τ = 1 ↔
      ∀ y : L, Pi.single τ y ∈ lieLattice B z ↔ y ∈ (algebraMap (𝓞 L) L).range := by
  constructor
  · intro h y
    rw [← mem_lieLatticeAxisIdeal_iff hsm hz τ y, h]
    exact FractionalIdeal.mem_one_iff (𝓞 L)⁰
  · intro h
    ext y
    exact (h y).trans (FractionalIdeal.mem_one_iff (𝓞 L)⁰).symm

private theorem log_absNorm_gen_div_finrank_eq_log_fractionalIdeal_absNorm
    {L T : IntermediateField ℚ ℂ} [NumberField L] [NumberField T] (hLT : L ≤ T)
    {I : FractionalIdeal (𝓞 L)⁰ L} (hI : I ≠ 0) {β : T} (hβ : β ≠ 0)
    (hspan : Submodule.span (𝓞 T) ((IntermediateField.inclusion hLT) '' (I : Set L)) =
      Submodule.span (𝓞 T) {β}) :
    Real.log |(Algebra.norm ℚ β : ℝ)| / (Module.finrank ℚ T : ℝ) =
      Real.log (FractionalIdeal.absNorm I : ℝ) / (Module.finrank ℚ L : ℝ) := by
  let : Algebra L T := (IntermediateField.inclusion hLT).toAlgebra
  obtain ⟨d, hd_mem, hd_clear⟩ := I.isFractional
  have hdL0 : algebraMap (𝓞 L) L d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd_mem
  let dI : FractionalIdeal (𝓞 L)⁰ L :=
    FractionalIdeal.spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 L) L d) * I
  have hmem_dI (x : L) : x ∈ dI ↔ ∃ y ∈ I, algebraMap (𝓞 L) L d * y = x := by
    constructor
    · intro hx
      have hy : (algebraMap (𝓞 L) L d)⁻¹ * x ∈ I := by
        have hmul := FractionalIdeal.mul_mem_mul
          (FractionalIdeal.mem_spanSingleton_self (𝓞 L)⁰ (algebraMap (𝓞 L) L d)⁻¹) hx
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdL0, map_one, one_mul] at hmul
        exact hmul
      exact ⟨(algebraMap (𝓞 L) L d)⁻¹ * x, hy, mul_inv_cancel_left₀ hdL0 x⟩
    · rintro ⟨y, hy, rfl⟩
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 L)⁰ _) hy
  let J : Ideal (𝓞 L) :=
    { carrier := { a : 𝓞 L | algebraMap (𝓞 L) L a ∈ dI }
      add_mem' := fun ha hb ↦ by
        change algebraMap (𝓞 L) L (_ + _) ∈ dI; rw [map_add]; exact dI.coeToSubmodule.add_mem ha hb
      zero_mem' := by
        change algebraMap (𝓞 L) L 0 ∈ dI; rw [map_zero]; exact dI.coeToSubmodule.zero_mem
      smul_mem' := fun r a ha ↦ by
        change algebraMap (𝓞 L) L (r * a) ∈ dI
        rw [map_mul]
        exact dI.coeToSubmodule.smul_mem r ha }
  have hJ_coe : (J : FractionalIdeal (𝓞 L)⁰ L) = dI := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx
      obtain ⟨y, hy, rfl⟩ := (hmem_dI x).1 hx
      obtain ⟨a, ha⟩ := hd_clear y hy
      exact ⟨a, by change algebraMap (𝓞 L) L a ∈ dI; rw [ha]; exact hx, ha⟩
  let dT : 𝓞 T := algebraMap (𝓞 L) (𝓞 T) d
  have hdT_coe : (algebraMap (𝓞 T) T dT : T) = algebraMap L T (algebraMap (𝓞 L) L d) := rfl
  have hdT_ne : (algebraMap (𝓞 T) T dT : T) ≠ 0 := by
    rw [hdT_coe]; exact (map_ne_zero (algebraMap L T)).2 hdL0
  have hmap_coe :
      ((J.map (algebraMap (𝓞 L) (𝓞 T)) : Ideal (𝓞 T)) : FractionalIdeal (𝓞 T)⁰ T) =
        FractionalIdeal.spanSingleton (𝓞 T)⁰ (algebraMap (𝓞 T) T dT * β) := by
    apply FractionalIdeal.coeToSubmodule_injective
    have hLHS : ((J.map (algebraMap (𝓞 L) (𝓞 T)) : Ideal (𝓞 T)) : FractionalIdeal (𝓞 T)⁰ T).coeToSubmodule =
        Submodule.span (𝓞 T) ((fun x : L ↦ algebraMap L T x) '' (dI : Set L)) := by
      change Submodule.map (Algebra.linearMap (𝓞 T) T) (J.map (algebraMap (𝓞 L) (𝓞 T))) = _
      rw [Ideal.map, Submodule.map_span]
      congr 1; ext z; simp only [Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨algebraMap (𝓞 L) L a, hJ_coe ▸ ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨a, ha, rfl⟩ := hJ_coe.symm ▸ hx
        exact ⟨algebraMap (𝓞 L) (𝓞 T) a, ⟨a, ha, rfl⟩, rfl⟩
    have hRHS : (FractionalIdeal.spanSingleton (𝓞 T)⁰ (algebraMap (𝓞 T) T dT * β)).coeToSubmodule =
        Submodule.map (LinearMap.mulLeft (𝓞 T) (algebraMap (𝓞 T) T dT))
          (Submodule.span (𝓞 T) {β}) := by
      rw [FractionalIdeal.coeToSubmodule_spanSingleton, Submodule.map_span, Set.image_singleton]
      rfl
    change ((J.map (algebraMap (𝓞 L) (𝓞 T)) : Ideal (𝓞 T)) : FractionalIdeal (𝓞 T)⁰ T).coeToSubmodule =
      (FractionalIdeal.spanSingleton (𝓞 T)⁰ (algebraMap (𝓞 T) T dT * β)).coeToSubmodule
    rw [hLHS, hRHS, ← hspan, Submodule.map_span]
    congr 1; ext z; simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := (hmem_dI x).1 hx
      refine ⟨algebraMap L T y, ⟨y, hy, rfl⟩, ?_⟩
      change algebraMap (𝓞 T) T dT * algebraMap L T y = _
      rw [hdT_coe, ← map_mul]
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨algebraMap (𝓞 L) L d * y, (hmem_dI _).2 ⟨y, hy, rfl⟩, ?_⟩
      change algebraMap L T (algebraMap (𝓞 L) L d * y) = algebraMap (𝓞 T) T dT * algebraMap L T y
      rw [map_mul, hdT_coe]
  have hnorm_L : (J.absNorm : ℝ) =
      |(Algebra.norm ℚ (algebraMap (𝓞 L) L d) : ℝ)| * (FractionalIdeal.absNorm I : ℝ) := by
    have hq := congrArg FractionalIdeal.absNorm hJ_coe
    rw [FractionalIdeal.coeIdeal_absNorm, map_mul, FractionalIdeal.absNorm_span_singleton] at hq
    exact_mod_cast hq
  have hnorm_T : (J.absNorm : ℝ) ^ Module.finrank L T =
      |(Algebra.norm ℚ (algebraMap (𝓞 T) T dT) : ℝ)| * |(Algebra.norm ℚ β : ℝ)| := by
    have hq := congrArg FractionalIdeal.absNorm hmap_coe
    rw [FractionalIdeal.coeIdeal_absNorm, New.Arakelov.absNorm_map_algebraMap J,
      FractionalIdeal.absNorm_span_singleton, map_mul, abs_mul] at hq
    exact_mod_cast hq
  have hI_pos : (0 : ℝ) < (FractionalIdeal.absNorm I : ℝ) := by
    have h0 : FractionalIdeal.absNorm I ≠ 0 :=
      fun h ↦ hI (FractionalIdeal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h0)
  have hnm_dL : |(Algebra.norm ℚ (algebraMap (𝓞 L) L d) : ℝ)| ≠ 0 :=
    abs_ne_zero.2 (Rat.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hdL0))
  have hnm_dT : |(Algebra.norm ℚ (algebraMap (𝓞 T) T dT) : ℝ)| ≠ 0 :=
    abs_ne_zero.2 (Rat.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hdT_ne))
  have hnm_β : |(Algebra.norm ℚ β : ℝ)| ≠ 0 :=
    abs_ne_zero.2 (Rat.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hβ))
  have hlog_L : Real.log (J.absNorm : ℝ) =
      Real.log |(Algebra.norm ℚ (algebraMap (𝓞 L) L d) : ℝ)| +
        Real.log (FractionalIdeal.absNorm I : ℝ) := by
    rw [hnorm_L, Real.log_mul hnm_dL hI_pos.ne']
  have hlog_T : (Module.finrank L T : ℝ) * Real.log (J.absNorm : ℝ) =
      Real.log |(Algebra.norm ℚ (algebraMap (𝓞 T) T dT) : ℝ)| +
        Real.log |(Algebra.norm ℚ β : ℝ)| := by
    have h1 := congrArg Real.log hnorm_T
    rw [Real.log_pow, Real.log_mul hnm_dT hnm_β] at h1
    exact h1
  have h_d_scale :
      Real.log |(Algebra.norm ℚ (algebraMap (𝓞 T) T dT) : ℝ)| / (Module.finrank ℚ T : ℝ) =
        Real.log |(Algebra.norm ℚ (algebraMap (𝓞 L) L d) : ℝ)| / (Module.finrank ℚ L : ℝ) := by
    have h2 :=
      calc (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 T) T dT) : ℝ)|
          = avgOverComplexEmbs T (fun ρ ↦ Real.log (‖ρ (algebraMap (𝓞 T) T dT)‖ ^ 2)) :=
            (ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq hdT_ne).symm
        _ = avgOverComplexEmbs L (fun ρ ↦ Real.log (‖ρ (algebraMap (𝓞 L) L d)‖ ^ 2)) :=
            New.avgOverComplexEmbs_comap hLT (fun ρ ↦ Real.log (‖ρ (algebraMap (𝓞 L) L d)‖ ^ 2))
        _ = (2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 L) L d) : ℝ)| :=
            ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq hdL0
    linarith [show (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 T) T dT) : ℝ)| =
        2 * (Real.log |(Algebra.norm ℚ (algebraMap (𝓞 T) T dT) : ℝ)| / (Module.finrank ℚ T : ℝ)) by ring,
      show (2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ (algebraMap (𝓞 L) L d) : ℝ)| =
        2 * (Real.log |(Algebra.norm ℚ (algebraMap (𝓞 L) L d) : ℝ)| / (Module.finrank ℚ L : ℝ)) by ring]
  have hfin_mul : (Module.finrank ℚ T : ℝ) =
      (Module.finrank ℚ L : ℝ) * (Module.finrank L T : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ L T).symm
  have hfinL_ne : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hfinLT_ne : (Module.finrank L T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hfinT_ne : (Module.finrank ℚ T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hJ_div : Real.log (J.absNorm : ℝ) / (Module.finrank ℚ L : ℝ) =
      ((Module.finrank L T : ℝ) * Real.log (J.absNorm : ℝ)) / (Module.finrank ℚ T : ℝ) := by
    rw [hfin_mul]; field_simp [hfinL_ne, hfinLT_ne]
  have h1 : Real.log |(Algebra.norm ℚ (algebraMap (𝓞 L) L d) : ℝ)| / (Module.finrank ℚ L : ℝ) +
      Real.log (FractionalIdeal.absNorm I : ℝ) / (Module.finrank ℚ L : ℝ) =
      Real.log |(Algebra.norm ℚ (algebraMap (𝓞 T) T dT) : ℝ)| / (Module.finrank ℚ T : ℝ) +
      Real.log |(Algebra.norm ℚ β : ℝ)| / (Module.finrank ℚ T : ℝ) := by
    rw [← add_div, ← hlog_L, hJ_div, hlog_T, add_div]
  linarith

private theorem hodgeMarkedHeight_rescale_baseChange
    {L T : IntermediateField ℚ ℂ} [NumberField L] [NumberField T] (hLT : L ≤ T)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (t t' : (L →+* ℂ) → ι → ℂ) (β β' : ι → T)
    (ht : ∀ σ τ, t σ τ ≠ 0) (ht' : ∀ σ τ, t' σ τ ≠ 0)
    (hβ : ∀ τ, β τ ≠ 0) (hβ' : ∀ τ, β' τ ≠ 0) (τ : ι) :
    hodgeMarkedHeight T
        (fun σ' i ↦ σ' (β i) * t (σ'.comp (IntermediateField.inclusion hLT).toRingHom) i)
        (fun σ' i ↦ σ' (β' i) * t' (σ'.comp (IntermediateField.inclusion hLT).toRingHom) i) τ =
      hodgeMarkedHeight L t t' τ +
        (Real.log |(Algebra.norm ℚ (β τ) : ℝ)| + Real.log |(Algebra.norm ℚ (β' τ) : ℝ)|) /
          (2 * (Module.finrank ℚ T : ℝ)) := by
  let : Algebra L T := (IntermediateField.inclusion hLT).toAlgebra
  have hterm (σ' : T →+* ℂ) :
      Real.log ‖σ' (β τ) * t (σ'.comp (algebraMap L T)) τ‖ +
        Real.log ‖σ' (β' τ) * t' (σ'.comp (algebraMap L T)) τ‖ =
      (Real.log ‖t (σ'.comp (algebraMap L T)) τ‖ +
        Real.log ‖t' (σ'.comp (algebraMap L T)) τ‖) +
      (Real.log ‖σ' (β τ)‖ + Real.log ‖σ' (β' τ)‖) := by
    rw [norm_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.2 ((map_ne_zero σ').2 (hβ τ)))
        (norm_ne_zero_iff.2 (ht _ τ)),
      Real.log_mul (norm_ne_zero_iff.2 ((map_ne_zero σ').2 (hβ' τ)))
        (norm_ne_zero_iff.2 (ht' _ τ))]
    ring
  have hsum_log (x : T) (hx : x ≠ 0) :
      ∑ σ' : T →+* ℂ, Real.log ‖σ' x‖ = Real.log |(Algebra.norm ℚ x : ℝ)| := by
    have havg := ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq hx
    have hfin_ne : (Module.finrank ℚ T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have hsum_alg : ∑ ρ : T →ₐ[ℚ] ℂ, Real.log (‖ρ x‖ ^ 2) =
        2 * Real.log |(Algebra.norm ℚ x : ℝ)| := by
      simp only [avgOverComplexEmbs] at havg
      have hmul := congrArg (· * (Module.finrank ℚ T : ℝ)) havg
      field_simp [hfin_ne] at hmul
      linarith
    have hsum_ring : ∑ σ' : T →+* ℂ, Real.log (‖σ' x‖ ^ 2) =
        ∑ ρ : T →ₐ[ℚ] ℂ, Real.log (‖ρ x‖ ^ 2) :=
      Fintype.sum_equiv (RingHom.equivRatAlgHom T ℂ) _ _ fun _ ↦ rfl
    have h2 : ∑ σ' : T →+* ℂ, Real.log (‖σ' x‖ ^ 2) =
        2 * ∑ σ' : T →+* ℂ, Real.log ‖σ' x‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ' _ ↦ ?_
      rw [Real.log_pow]; push_cast; rfl
    linarith
  have hcomp :
      ∑ σ' : T →+* ℂ, (Real.log ‖t (σ'.comp (algebraMap L T)) τ‖ +
        Real.log ‖t' (σ'.comp (algebraMap L T)) τ‖) =
      (Module.finrank L T : ℝ) *
        ∑ σ : L →+* ℂ, (Real.log ‖t σ τ‖ + Real.log ‖t' σ τ‖) :=
    New.Arakelov.sum_comp_algebraMap (K := L) (K' := T)
      (fun σ ↦ Real.log ‖t σ τ‖ + Real.log ‖t' σ τ‖)
  have hfin_mul : (Module.finrank ℚ T : ℝ) =
      (Module.finrank ℚ L : ℝ) * (Module.finrank L T : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ L T).symm
  have hfinL_ne : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hfinLT_ne : (Module.finrank L T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  simp only [hodgeMarkedHeight]
  calc (∑ σ' : T →+* ℂ,
          (Real.log ‖σ' (β τ) * t (σ'.comp (IntermediateField.inclusion hLT).toRingHom) τ‖ +
           Real.log ‖σ' (β' τ) * t' (σ'.comp (IntermediateField.inclusion hLT).toRingHom) τ‖)) /
        (2 * (Module.finrank ℚ T : ℝ))
      = (∑ σ' : T →+* ℂ,
          ((Real.log ‖t (σ'.comp (algebraMap L T)) τ‖ +
            Real.log ‖t' (σ'.comp (algebraMap L T)) τ‖) +
           (Real.log ‖σ' (β τ)‖ + Real.log ‖σ' (β' τ)‖))) /
        (2 * (Module.finrank ℚ T : ℝ)) := by
          congr 1; exact Finset.sum_congr rfl fun σ' _ ↦ hterm σ'
    _ = ((Module.finrank L T : ℝ) *
          ∑ σ : L →+* ℂ, (Real.log ‖t σ τ‖ + Real.log ‖t' σ τ‖) +
          (Real.log |(Algebra.norm ℚ (β τ) : ℝ)| + Real.log |(Algebra.norm ℚ (β' τ) : ℝ)|)) /
        (2 * (Module.finrank ℚ T : ℝ)) := by
          have hβ_sum : ∑ σ' : T →+* ℂ, (Real.log ‖σ' (β τ)‖ + Real.log ‖σ' (β' τ)‖) =
              Real.log |(Algebra.norm ℚ (β τ) : ℝ)| + Real.log |(Algebra.norm ℚ (β' τ) : ℝ)| := by
            rw [Finset.sum_add_distrib, hsum_log (β τ) (hβ τ), hsum_log (β' τ) (hβ' τ)]
          rw [Finset.sum_add_distrib, hcomp, hβ_sum]
    _ = (∑ σ : L →+* ℂ, (Real.log ‖t σ τ‖ + Real.log ‖t' σ τ‖)) /
          (2 * (Module.finrank ℚ L : ℝ)) +
        (Real.log |(Algebra.norm ℚ (β τ) : ℝ)| + Real.log |(Algebra.norm ℚ (β' τ) : ℝ)|) /
          (2 * (Module.finrank ℚ T : ℝ)) := by
          rw [add_div]; congr 1; rw [hfin_mul]; field_simp [hfinL_ne, hfinLT_ne]

/-- **`h_eig`-FREE Bottom-CM-Type Cyclic Height Formula (`ERH.bottomCMModelFamily P`):**
eliminates `h_eig`, `h_eig'`, AND `Pi.single τ 1 ∈ lieLattice` completely from
`complexFaltingsHeight_bottomCMVariety_eq_of_hodgeDual_cyclic` by principalizing BOTH eigen-charts
over a common finite extension `T ≥ L` (`ERH.exists_primitive_chart` + `IsPeriodDatum.scaleChart_inv`
+ `New.Colmez.exists_generator_of_{baseChange,scale}`)!
For ANY smooth pair `(B, B')` over `Spec (𝓞 L)` with actual bottom heights and ANY locally
`𝓞 P.F`-cyclic eigen-charts `(z, z')` with Hodge-dual diagonal period tables `(t, t', κ, κ')`:
```
complexFaltingsHeight (bottomCMVariety P)
  = (∑ τ : Φ.1, hodgeMarkedHeight L t t' τ)
    + (∑ τ : Φ.1, (log (absNorm (lieLatticeAxisIdeal B z τ))
                 + log (absNorm (lieLatticeAxisIdeal B' z' τ)))) / (2 * [L : ℚ])
    - (1 / 4) * log |NumberField.discr k|
``` -/
theorem complexFaltingsHeight_bottomCMVariety_eq_of_hodgeDual_cyclic_anyChart
    (P : New.Parameters k) (Φ : P.BottomCMType)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (B B' : Over (Spec (of (𝓞 L)))) [AddObj B] [AddObj B']
    [mB : ModuleObj (𝓞 P.F) B] [mB' : ModuleObj (𝓞 P.F) B']
    {dB dB' : ℕ} (hsmB : SmoothOfRelativeDimension dB B.hom)
    (hsmB' : SmoothOfRelativeDimension dB' B'.hom)
    (hB_eq : faltingsHeight B =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (hB'_eq : faltingsHeight B' =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (emb : Φ.1 → (P.F →+* L)) (hemb : ∀ (τ : Φ.1) (x : P.F), (emb τ x : ℂ) = τ.1 x)
    (emb' : Φ.1 → (P.F →+* L))
    (hemb' : ∀ (τ : Φ.1) (x : P.F), (emb' τ x : ℂ) = (P.conjEmb τ.1) x)
    (V : B.left.Opens) (z : Φ.1 → Γ(B.left, V))
    (hzF : IsLieChart B (genericBase L) V z (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb τ a))
    (V' : B'.left.Opens) (z' : Φ.1 → Γ(B'.left, V'))
    (hzF' : IsLieChart B' (genericBase L) V' z' (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb' τ a))
    (h_cyc : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice B z,
      lieLattice B z ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb τ a * u τ) ⊔
          Q • lieLattice B z)
    (h_cyc' : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice B' z',
      lieLattice B' z' ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb' τ a * u τ) ⊔
          Q • lieLattice B' z')
    (t t' : (L →+* ℂ) → Φ.1 → ℂ) (κ κ' : (L →+* ℂ) → ℝ)
    (ht : ∀ σ i, t σ i ≠ 0) (ht' : ∀ σ i, t' σ i ≠ 0)
    (hκ : ∀ σ, 0 < κ σ) (hκ' : ∀ σ, 0 < κ' σ) (hκκ : ∀ σ, κ σ * κ' σ = 1)
    (hper : letI : ModuleObj ℤ B := New.instModuleObjInt
      ∀ σ : L →+* ℂ, IsPeriodDatum B z σ (Matrix.diagonal (t σ)) (κ σ))
    (hper' : letI : ModuleObj ℤ B' := New.instModuleObjInt
      ∀ σ : L →+* ℂ, IsPeriodDatum B' z' σ (Matrix.diagonal (t' σ)) (κ' σ)) :
    New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) =
      (∑ τ : Φ.1, hodgeMarkedHeight L t t' τ) +
        (∑ τ : Φ.1,
          (Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmB hzF τ) : ℝ) +
            Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmB' hzF' τ) : ℝ))) /
          (2 * (Module.finrank ℚ L : ℝ)) -
        (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) := by
  obtain ⟨L₁, hNF₁, hLL₁, hgen₁⟩ := ERH.exists_lieLattice_line_generators hsmB hzF
  obtain ⟨L₂, hNF₂, hLL₂, hgen₂⟩ := ERH.exists_lieLattice_line_generators hsmB' hzF'
  let T : IntermediateField ℚ ℂ := L₁ ⊔ L₂
  have hNFT : NumberField T := { to_finiteDimensional := IntermediateField.finiteDimensional_sup L₁ L₂ }
  have hL₁T : L₁ ≤ T := le_sup_left
  have hL₂T : L₂ ≤ T := le_sup_right
  have hLT : L ≤ T := hLL₁.trans hL₁T
  let : Algebra L T := (IntermediateField.inclusion hLT).toAlgebra
  let inc : L →+* T := (IntermediateField.inclusion hLT).toRingHom
  obtain ⟨β, hβ0, hβ_span⟩ := hgen₁ T hL₁T
  obtain ⟨β', hβ'0, hβ'_span⟩ := hgen₂ T hL₂T
  let B_T := (Over.pullback (intBase L T)).obj B
  let B'_T := (Over.pullback (intBase L T)).obj B'
  let p : (Over.map (intBase L T)).obj B_T ⟶ B :=
    (Over.mapPullbackAdj (intBase L T)).counit.app B
  let p' : (Over.map (intBase L T)).obj B'_T ⟶ B' :=
    (Over.mapPullbackAdj (intBase L T)).counit.app B'
  have hbc : IsGroupBaseChange (R := 𝓞 P.F) (intBase L T) p :=
    New.Variety.isGroupBaseChange_counit (O := 𝓞 P.F) (intBase L T) (A := B)
  have hbc' : IsGroupBaseChange (R := 𝓞 P.F) (intBase L T) p' :=
    New.Variety.isGroupBaseChange_counit (O := 𝓞 P.F) (intBase L T) (A := B')
  have hsmBT : SmoothOfRelativeDimension dB B_T.hom :=
    MorphismProperty.of_isPullback hbc.isPullback hsmB
  have hsmB'T : SmoothOfRelativeDimension dB' B'_T.hom :=
    MorphismProperty.of_isPullback hbc'.isPullback hsmB'
  obtain ⟨Vp, hVp, u, hu, hc, h0, hval, hchart, hlat, hprim⟩ :=
    New.Arakelov.exists_primitive_chart_of_generators hbc hsmB hzF β hβ0 hβ_span
  obtain ⟨Vp', hVp', u', hu', hc', h0', hval', hchart', hlat', hprim'⟩ :=
    New.Arakelov.exists_primitive_chart_of_generators hbc' hsmB' hzF' β' hβ'0 hβ'_span
  let zp : Φ.1 → Γ(B_T.left, Vp) := New.scaleChart hVp u (New.pullChart p z)
  let zp' : Φ.1 → Γ(B'_T.left, Vp') := New.scaleChart hVp' u' (New.pullChart p' z')
  let embT : Φ.1 → (P.F →+* T) := fun τ ↦ inc.comp (emb τ)
  let embT' : Φ.1 → (P.F →+* T) := fun τ ↦ inc.comp (emb' τ)
  have hzTp : IsLieChart B_T (genericBase T) Vp zp
      (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ embT τ a) :=
    hchart _ fun a ↦ by
      rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1; funext τ; exact mul_comm _ _
  have hzTp' : IsLieChart B'_T (genericBase T) Vp' zp'
      (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ embT' τ a) :=
    hchart' _ fun a ↦ by
      rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1; funext τ; exact mul_comm _ _
  have h_eig_T (τ : Φ.1) (y : T) :
      Pi.single τ y ∈ lieLattice B_T zp ↔ y ∈ (algebraMap (𝓞 T) T).range := by
    have h1 := hprim τ y
    have h2 : y • (Pi.single τ 1 : Φ.1 → T) = Pi.single τ y := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h2] at h1
    rw [h1]
    exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ RingOfIntegers.isIntegral_coe r⟩
  have h_eig_T' (τ : Φ.1) (y : T) :
      Pi.single τ y ∈ lieLattice B'_T zp' ↔ y ∈ (algebraMap (𝓞 T) T).range := by
    have h1 := hprim' τ y
    have h2 : y • (Pi.single τ 1 : Φ.1 → T) = Pi.single τ y := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h2] at h1
    rw [h1]
    exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ RingOfIntegers.isIntegral_coe r⟩
  have h_cyc_T (Q' : Ideal (𝓞 T)) (hQ' : Q'.IsMaximal) :
      ∃ v ∈ lieLattice B_T zp, lieLattice B_T zp ≤
        Submodule.span (𝓞 T) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ embT τ a * v τ) ⊔
          Q' • lieLattice B_T zp := by
    have hQ : (Ideal.comap (algebraMap (𝓞 L) (𝓞 T)) Q').IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap (𝓞 L) (𝓞 T))
        (fun x ↦ (RingOfIntegers.isIntegral x).tower_top) Q'
    have h1 := New.Colmez.exists_generator_of_baseChange (O := 𝓞 L) (O' := 𝓞 T)
      (algebraMap L T) (fun _ ↦ rfl) (fun (a : 𝓞 P.F) (τ : Φ.1) ↦ (emb τ a : L))
      (lieLattice B z) (lieLattice B_T (New.pullChart p z))
      (New.Arakelov.lieLattice_baseChange hbc hsmB hzF) Q' (h_cyc _ hQ)
    exact New.Colmez.exists_generator_of_scale (fun (a : 𝓞 P.F) (τ : Φ.1) ↦ (embT τ a : T))
      (lieLattice B_T (New.pullChart p z)) (lieLattice B_T zp) β hβ0 hlat Q' h1
  have h_cyc_T' (Q' : Ideal (𝓞 T)) (hQ' : Q'.IsMaximal) :
      ∃ v ∈ lieLattice B'_T zp', lieLattice B'_T zp' ≤
        Submodule.span (𝓞 T) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ embT' τ a * v τ) ⊔
          Q' • lieLattice B'_T zp' := by
    have hQ : (Ideal.comap (algebraMap (𝓞 L) (𝓞 T)) Q').IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap (𝓞 L) (𝓞 T))
        (fun x ↦ (RingOfIntegers.isIntegral x).tower_top) Q'
    have h1 := New.Colmez.exists_generator_of_baseChange (O := 𝓞 L) (O' := 𝓞 T)
      (algebraMap L T) (fun _ ↦ rfl) (fun (a : 𝓞 P.F) (τ : Φ.1) ↦ (emb' τ a : L))
      (lieLattice B' z') (lieLattice B'_T (New.pullChart p' z'))
      (New.Arakelov.lieLattice_baseChange hbc' hsmB' hzF') Q' (h_cyc' _ hQ)
    exact New.Colmez.exists_generator_of_scale (fun (a : 𝓞 P.F) (τ : Φ.1) ↦ (embT' τ a : T))
      (lieLattice B'_T (New.pullChart p' z')) (lieLattice B'_T zp') β' hβ'0 hlat' Q' h1
  have hP_det (σ : L →+* ℂ) : (Matrix.diagonal (t σ)).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ ↦ ht σ i
  have hP'_det (σ : L →+* ℂ) : (Matrix.diagonal (t' σ)).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ ↦ ht' σ i
  have hBT_eq : faltingsHeight B_T =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) := by
    rw [← hB_eq]
    let : ModuleObj ℤ B := New.instModuleObjInt
    let : ModuleObj ℤ B_T := New.instModuleObjInt
    have hz_int := restrictInt_diag mB hzF
    have hxB : IsFaltingsHeight B z (faltingsHeight B) := by
      have hfh := faltingsHeight_eq_of_fintype hsmB hz_int
        ⟨fun σ ↦ Matrix.diagonal (t σ), hP_det, κ, hκ, hper, rfl⟩
      rw [hfh]
      exact ⟨fun σ ↦ Matrix.diagonal (t σ), hP_det, κ, hκ, hper, rfl⟩
    have hxBT : IsFaltingsHeight B_T (New.pullChart p z) (faltingsHeight B) :=
      hxB.baseChange hbc.toInt hsmB hz_int
    exact faltingsHeight_eq_of_fintype hsmBT (New.Arakelov.isLieChart_pullChart hbc.toInt hz_int) hxBT
  have hB'T_eq : faltingsHeight B'_T =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) := by
    rw [← hB'_eq]
    let : ModuleObj ℤ B' := New.instModuleObjInt
    let : ModuleObj ℤ B'_T := New.instModuleObjInt
    have hz'_int := restrictInt_diag mB' hzF'
    have hxB' : IsFaltingsHeight B' z' (faltingsHeight B') := by
      have hfh := faltingsHeight_eq_of_fintype hsmB' hz'_int
        ⟨fun σ ↦ Matrix.diagonal (t' σ), hP'_det, κ', hκ', hper', rfl⟩
      rw [hfh]
      exact ⟨fun σ ↦ Matrix.diagonal (t' σ), hP'_det, κ', hκ', hper', rfl⟩
    have hxB'T : IsFaltingsHeight B'_T (New.pullChart p' z') (faltingsHeight B') :=
      hxB'.baseChange hbc'.toInt hsmB' hz'_int
    exact faltingsHeight_eq_of_fintype hsmB'T
      (New.Arakelov.isLieChart_pullChart hbc'.toInt hz'_int) hxB'T
  let tT : (T →+* ℂ) → Φ.1 → ℂ := fun σ' τ ↦ σ' (β τ) * t (σ'.comp inc) τ
  let tT' : (T →+* ℂ) → Φ.1 → ℂ := fun σ' τ ↦ σ' (β' τ) * t' (σ'.comp inc) τ
  have hper_T : letI : ModuleObj ℤ B_T := New.instModuleObjInt
      ∀ σ' : T →+* ℂ, IsPeriodDatum B_T zp σ' (Matrix.diagonal (tT σ')) (κ (σ'.comp inc)) := by
    let : ModuleObj ℤ B := New.instModuleObjInt
    let : ModuleObj ℤ B_T := New.instModuleObjInt
    intro σ'
    have h1 := (hper (σ'.comp inc)).baseChange hbc.toInt
    have h2 := New.Arakelov.IsPeriodDatum.scaleChart_inv hVp
      (New.Arakelov.isLieChart_pullChart hbc.toInt (restrictInt_diag mB hzF))
      hu hc h0 hval (restrictInt_diag _ hzTp) h1
    have hdiag : Matrix.diagonal (t (σ'.comp inc)) * Matrix.diagonal (fun τ ↦ σ' (β τ)) =
        Matrix.diagonal (tT σ') := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext τ; exact mul_comm _ _
    rwa [hdiag] at h2
  have hper_T' : letI : ModuleObj ℤ B'_T := New.instModuleObjInt
      ∀ σ' : T →+* ℂ, IsPeriodDatum B'_T zp' σ' (Matrix.diagonal (tT' σ')) (κ' (σ'.comp inc)) := by
    let : ModuleObj ℤ B' := New.instModuleObjInt
    let : ModuleObj ℤ B'_T := New.instModuleObjInt
    intro σ'
    have h1 := (hper' (σ'.comp inc)).baseChange hbc'.toInt
    have h2 := New.Arakelov.IsPeriodDatum.scaleChart_inv hVp'
      (New.Arakelov.isLieChart_pullChart hbc'.toInt (restrictInt_diag mB' hzF'))
      hu' hc' h0' hval' (restrictInt_diag _ hzTp') h1
    have hdiag : Matrix.diagonal (t' (σ'.comp inc)) * Matrix.diagonal (fun τ ↦ σ' (β' τ)) =
        Matrix.diagonal (tT' σ') := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext τ; exact mul_comm _ _
    rwa [hdiag] at h2
  have hmain := complexFaltingsHeight_bottomCMVariety_eq_of_hodgeDual_cyclic P Φ B_T B'_T
    hsmBT hsmB'T hBT_eq hB'T_eq embT hemb embT' hemb' Vp zp hzTp Vp' zp' hzTp'
    h_cyc_T h_cyc_T' h_eig_T h_eig_T' tT tT' (fun σ' ↦ κ (σ'.comp inc))
    (fun σ' ↦ κ' (σ'.comp inc))
    (fun σ' τ ↦ mul_ne_zero ((map_ne_zero σ').2 (hβ0 τ)) (ht _ τ))
    (fun σ' τ ↦ mul_ne_zero ((map_ne_zero σ').2 (hβ'0 τ)) (ht' _ τ))
    (fun σ' ↦ hκ _) (fun σ' ↦ hκ' _) (fun σ' ↦ hκκ _) hper_T hper_T'
  have hsum_eq :
      ∑ τ : Φ.1, hodgeMarkedHeight T tT tT' τ =
        (∑ τ : Φ.1, hodgeMarkedHeight L t t' τ) +
          (∑ τ : Φ.1,
            (Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmB hzF τ) : ℝ) +
              Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmB' hzF' τ) : ℝ))) /
            (2 * (Module.finrank ℚ L : ℝ)) := by
    have hpt (τ : Φ.1) :
        hodgeMarkedHeight T tT tT' τ =
          hodgeMarkedHeight L t t' τ +
            (Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmB hzF τ) : ℝ) +
              Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmB' hzF' τ) : ℝ)) /
              (2 * (Module.finrank ℚ L : ℝ)) := by
      rw [hodgeMarkedHeight_rescale_baseChange hLT t t' β β' ht ht' hβ0 hβ'0 τ]
      congr 1
      have h1 := log_absNorm_gen_div_finrank_eq_log_fractionalIdeal_absNorm hLT
        (lieLatticeAxisIdeal_ne_zero hsmB hzF τ) (hβ0 τ) (hβ_span τ)
      have h2 := log_absNorm_gen_div_finrank_eq_log_fractionalIdeal_absNorm hLT
        (lieLatticeAxisIdeal_ne_zero hsmB' hzF' τ) (hβ'0 τ) (hβ'_span τ)
      calc (Real.log |(Algebra.norm ℚ (β τ) : ℝ)| + Real.log |(Algebra.norm ℚ (β' τ) : ℝ)|) /
              (2 * (Module.finrank ℚ T : ℝ))
          = (Real.log |(Algebra.norm ℚ (β τ) : ℝ)| / (Module.finrank ℚ T : ℝ) +
              Real.log |(Algebra.norm ℚ (β' τ) : ℝ)| / (Module.finrank ℚ T : ℝ)) / 2 := by ring
        _ = (Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmB hzF τ) : ℝ) /
                (Module.finrank ℚ L : ℝ) +
              Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmB' hzF' τ) : ℝ) /
                (Module.finrank ℚ L : ℝ)) / 2 := by rw [h1, h2]
        _ = _ := by ring
    rw [Finset.sum_congr rfl fun τ _ ↦ hpt τ, Finset.sum_add_distrib, Finset.sum_div]
  rw [hsum_eq] at hmain
  exact hmain

/-- **`h_eig`-FREE `erh-14 PKT-q220` (`IsDualPeriodPairAtInt.exists_periodData`) Consumer on
`ERH.bottomCMModelFamily P`:** ZERO `h_eig`, ZERO `h_eig'`, ZERO `fibres`, ZERO `κ/κ'`, ZERO
`IsPeriodDatum`, ZERO `hidx`, ZERO `pl`, ZERO `M_bot`, ZERO `h_gal`! -/
theorem complexFaltingsHeight_bottomCMVariety_eq_of_dualPeriodPairs_cyclic_anyChart
    (P : New.Parameters k) (Φ : P.BottomCMType)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (B B' : Over (Spec (of (𝓞 L)))) [AddObj B] [AddObj B']
    [mB : ModuleObj (𝓞 P.F) B] [mB' : ModuleObj (𝓞 P.F) B']
    {dB dB' : ℕ} (hsmB : SmoothOfRelativeDimension dB B.hom)
    (hsmB' : SmoothOfRelativeDimension dB' B'.hom)
    (hB_eq : faltingsHeight B =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (hB'_eq : faltingsHeight B' =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (emb : Φ.1 → (P.F →+* L)) (hemb : ∀ (τ : Φ.1) (x : P.F), (emb τ x : ℂ) = τ.1 x)
    (emb' : Φ.1 → (P.F →+* L))
    (hemb' : ∀ (τ : Φ.1) (x : P.F), (emb' τ x : ℂ) = (P.conjEmb τ.1) x)
    (V : B.left.Opens) (z : Φ.1 → Γ(B.left, V))
    (hzF : IsLieChart B (genericBase L) V z (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb τ a))
    (V' : B'.left.Opens) (z' : Φ.1 → Γ(B'.left, V'))
    (hzF' : IsLieChart B' (genericBase L) V' z' (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb' τ a))
    (h_cyc : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice B z,
      lieLattice B z ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb τ a * u τ) ⊔
          Q • lieLattice B z)
    (h_cyc' : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice B' z',
      lieLattice B' z' ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb' τ a * u τ) ⊔
          Q • lieLattice B' z')
    {σ₀ : L →+* ℂ} {A₀ A₀' : Over (Spec (of ℂ))} [AddObj A₀] [AddObj A₀']
    {J : Type} {N : LineBundle A₀.left J}
    {rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ B}
    {rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ B'}
    {uA : Uniformisation A₀ (Φ.1 → ℂ)} {uA' : Uniformisation A₀' (Φ.1 → ℂ)}
    (t t' : (L →+* ℂ) → Φ.1 → ℂ)
    (ht : ∀ σ i, t σ i ≠ 0) (ht' : ∀ σ i, t' σ i ≠ 0)
    (h_dpp : ∀ σ : L →+* ℂ, ∃ s : ℂ ≃+* ℂ,
      New.Arakelov.IsDualPeriodPairAtInt z z' s N rA₀ rA₀' uA uA' σ (t σ) (t' σ)) :
    New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) =
      (∑ τ : Φ.1, hodgeMarkedHeight L t t' τ) +
        (∑ τ : Φ.1,
          (Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmB hzF τ) : ℝ) +
            Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmB' hzF' τ) : ℝ))) /
          (2 * (Module.finrank ℚ L : ℝ)) -
        (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) := by
  have hne : Nonempty Φ.1 := by
    have hpos : 0 < Fintype.card Φ.1 := by
      rw [Fintype.card_coe, P.card_bottomCMType_val]; exact Module.finrank_pos
    exact Fintype.card_pos_iff.1 hpos
  have hex (σ : L →+* ℂ) :
      letI : ModuleObj ℤ B := New.instModuleObjInt
      letI : ModuleObj ℤ B' := New.instModuleObjInt
      ∃ κ κ' : ℝ, 0 < κ ∧ 0 < κ' ∧ κ * κ' = 1 ∧
        IsPeriodDatum B z σ (Matrix.diagonal (t σ)) κ ∧
        IsPeriodDatum B' z' σ (Matrix.diagonal (t' σ)) κ' := by
    obtain ⟨s, hs⟩ := h_dpp σ
    exact New.Arakelov.IsDualPeriodPairAtInt.exists_periodData hs
  choose κ κ' hκ hκ' hκκ hper hper' using hex
  exact complexFaltingsHeight_bottomCMVariety_eq_of_hodgeDual_cyclic_anyChart P Φ B B' hsmB hsmB'
    hB_eq hB'_eq emb hemb emb' hemb' V z hzF V' z' hzF' h_cyc h_cyc' t t' κ κ' ht ht' hκ hκ' hκκ
    hper hper'

/-- **Flagship `h_eig`-FREE `C/END-19` (`hAvg`) producer consuming `erh-14 PKT-q220`
(`IsDualPeriodPairAtInt.exists_periodData`) on ANY locally `𝓞 P.F`-cyclic eigen-charts `(z, z')`:**
ZERO `h_eig`, ZERO `h_eig'`, ZERO `fibres`, ZERO `κ/κ'`, ZERO `IsPeriodDatum`, ZERO `hidx`,
ZERO `pl`, ZERO `localDiscWeight`, ZERO `M_bot`, ZERO `h_gal`! -/
theorem yuanZhangAveraged_bottomCMModelFamily_of_dualPeriodPairs_cyclic_anyChart
    (P : New.Parameters k) (Φ : P.BottomCMType)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (B B' : Over (Spec (of (𝓞 L)))) [AddObj B] [AddObj B']
    [mB : ModuleObj (𝓞 P.F) B] [mB' : ModuleObj (𝓞 P.F) B']
    {dB dB' : ℕ} (hsmB : SmoothOfRelativeDimension dB B.hom)
    (hsmB' : SmoothOfRelativeDimension dB' B'.hom)
    (hB_eq : faltingsHeight B =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (hB'_eq : faltingsHeight B' =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (emb : Φ.1 → (P.F →+* L)) (hemb : ∀ (τ : Φ.1) (x : P.F), (emb τ x : ℂ) = τ.1 x)
    (emb' : Φ.1 → (P.F →+* L))
    (hemb' : ∀ (τ : Φ.1) (x : P.F), (emb' τ x : ℂ) = (P.conjEmb τ.1) x)
    (V : B.left.Opens) (z : Φ.1 → Γ(B.left, V))
    (hzF : IsLieChart B (genericBase L) V z (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb τ a))
    (V' : B'.left.Opens) (z' : Φ.1 → Γ(B'.left, V'))
    (hzF' : IsLieChart B' (genericBase L) V' z' (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb' τ a))
    (h_cyc : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice B z,
      lieLattice B z ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb τ a * u τ) ⊔
          Q • lieLattice B z)
    (h_cyc' : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice B' z',
      lieLattice B' z' ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb' τ a * u τ) ⊔
          Q • lieLattice B' z')
    {σ₀ : L →+* ℂ} {A₀ A₀' : Over (Spec (of ℂ))} [AddObj A₀] [AddObj A₀']
    {J : Type} {N : LineBundle A₀.left J}
    {rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ B}
    {rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ B'}
    {uA : Uniformisation A₀ (Φ.1 → ℂ)} {uA' : Uniformisation A₀' (Φ.1 → ℂ)}
    (t t' : (L →+* ℂ) → Φ.1 → ℂ)
    (ht : ∀ σ i, t σ i ≠ 0) (ht' : ∀ σ i, t' σ i ≠ 0)
    (h_dpp : ∀ σ : L →+* ℂ, ∃ s : ℂ ≃+* ℂ,
      New.Arakelov.IsDualPeriodPairAtInt z z' s N rA₀ rA₀' uA uA' σ (t σ) (t' σ))
    (h_marked_sum :
      (∑ τ : Φ.1, hodgeMarkedHeight L t t' τ) +
          (∑ τ : Φ.1,
            (Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmB hzF τ) : ℝ) +
              Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmB' hzF' τ) : ℝ))) /
            (2 * (Module.finrank ℚ L : ℝ)) =
        -(1 / 2 : ℝ) * (logDeriv P.completedQuadL 0).re +
          (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) -
          (Module.finrank ℚ k : ℝ) / 4 * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi))) :
    ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height := by
  have hcfh := complexFaltingsHeight_bottomCMVariety_eq_of_dualPeriodPairs_cyclic_anyChart P Φ B B'
    hsmB hsmB' hB_eq hB'_eq emb hemb emb' hemb' V z hzF V' z' hzF' h_cyc h_cyc' t t' ht ht' h_dpp
  refine yuanZhangAveraged_bottomCMModelFamily_of_complexFaltingsHeight_eq P ?_
  rw [hcfh, h_marked_sum]
  ring

/-- Any base change `B / Spec (𝓞 L)` of `(ERH.bottomCMModelFamily P).A Φ` along any ring
homomorphism `φ : K_Φ →+* L` has `faltingsHeight B = complexFaltingsHeight (bottomCMVariety P)`. -/
theorem faltingsHeight_eq_bottomCMVariety_of_baseChange
    (P : New.Parameters k) (Φ : P.BottomCMType) {L : Type} [Field L] [NumberField L]
    (φ : (ERH.bottomCMModelFamily P).K Φ →+* L)
    {B : Over (Spec (of (𝓞 L)))} [AddObj B]
    {p : (Over.map (intBaseOfRingHom φ)).obj B ⟶ (ERH.bottomCMModelFamily P).A Φ}
    (hp : letI : ModuleObj ℤ B := New.instModuleObjInt
      letI : ModuleObj ℤ ((ERH.bottomCMModelFamily P).A Φ) := New.instModuleObjInt
      IsGroupBaseChange (R := ℤ) (intBaseOfRingHom φ) p) :
    faltingsHeight B =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) := by
  let : ModuleObj ℤ B := New.instModuleObjInt
  let : ModuleObj ℤ ((ERH.bottomCMModelFamily P).A Φ) := New.instModuleObjInt
  exact (((ERH.bottomCMModelFamily P).hasHeight_model Φ).ringHom φ hp).2.trans
    (ERH.bottomCMModelFamily_height_eq P Φ)

/-- Any smooth integral abelian-scheme model `B / Spec (𝓞 L)` whose complex fibre at some
`σ : L →+* ℂ` is additively isomorphic to `bottomCMVariety P` automatically has `HasHeight B` and
satisfies `faltingsHeight B = complexFaltingsHeight (bottomCMVariety P)` (ZERO `HasHeight`
hypothesis!). -/
theorem faltingsHeight_eq_bottomCMVariety_of_complexFibre
    (P : New.Parameters k) {L : Type} [Field L] [NumberField L] (σ : L →+* ℂ)
    {B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme B] {d : ℕ}
    (hsm : SmoothOfRelativeDimension d B.hom)
    (e : ERH.BottomCMModel.bottomCMVariety P ≅ (Over.pullback (complexBase σ)).obj B)
    [IsAdditive e.hom] :
    faltingsHeight B =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) := by
  obtain ⟨hN, -, -, -, -⟩ := ERH.BottomCMModel.bottomCMVariety_spec P
  have hB : HasHeight B :=
    hasHeight_of_complexFibre_isProjEmbedding σ
      ((IsGroupBaseChange.toInt
        (Variety.isGroupBaseChange_counit (O := ℤ) (A := B) (complexBase σ))).precomp_iso e)
      hN hsm
  exact (complexFaltingsHeight_eq_of_iso σ hB e).symm

/-- **Transfer of the bottom height formula along integral Hodge-dual homomorphisms
(`YuanZhangHodgeBridge` + `DualPeriodPairHom`):**
if `(A, A')` is ONE locally `𝓞 P.F`-cyclic dual pair over `Spec (𝓞 L)` with actual bottom heights
(ZERO `h_eig`, ZERO `h_eig'`!), and `(B, B')` is ANY other dual pair connected to `(A, A')` by
integral additive morphisms `fAB : A ⟶ B`, `fB'A' : B' ⟶ A'` with diagonal tangent matrices `c, c'`
of equal norms `|Nm(c' i)| = |Nm(c i)|`, then `complexFaltingsHeight (bottomCMVariety P)` equals
the `(B, B')`-marked height sum plus the `(A, A')` axis-content correction minus
`(1 / 4) * log |discr k|` — with **ZERO `h_cyc`/`h_cyc'`, ZERO `h_eig`/`h_eig'`, and ZERO
`faltingsHeight B`/`faltingsHeight B'` required on `(B, B')`!** -/
theorem complexFaltingsHeight_bottomCMVariety_eq_of_dualPeriodPairs_hom_transfer
    (P : New.Parameters k) (Φ : P.BottomCMType)
    {L : IntermediateField ℚ ℂ} [NumberField L] {σ₀ : L →+* ℂ}
    (A B A' B' : Over (Spec (of (𝓞 L)))) [AddObj A] [AddObj B] [AddObj A'] [AddObj B']
    [mA : ModuleObj (𝓞 P.F) A] [mB : ModuleObj (𝓞 P.F) B]
    [mA' : ModuleObj (𝓞 P.F) A'] [mB' : ModuleObj (𝓞 P.F) B']
    {X Y' : Over (Spec (of L))} [AddObj X] [AddObj Y']
    [ModuleObj (𝓞 P.F) X] [ModuleObj (𝓞 P.F) Y']
    {pA : (Over.map (genericBase L)).obj X ⟶ A} {pB' : (Over.map (genericBase L)).obj Y' ⟶ B'}
    (hpA : IsGroupBaseChange (R := 𝓞 P.F) (genericBase L) pA)
    (hpB' : IsGroupBaseChange (R := 𝓞 P.F) (genericBase L) pB')
    (fAB : A ⟶ B) [IsAdditive fAB] (fB'A' : B' ⟶ A') [IsAdditive fB'A']
    [UniversallyClosed B.hom] [UniversallyClosed A'.hom]
    (hdivA : HasDivisorialPoints A) (hdivB' : HasDivisorialPoints B')
    {dA dA' dB : ℕ}
    (hsmA : SmoothOfRelativeDimension dA A.hom) (hsmA' : SmoothOfRelativeDimension dA' A'.hom)
    (hsmB : SmoothOfRelativeDimension dB B.hom)
    (hA_eq : faltingsHeight A =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (hA'_eq : faltingsHeight A' =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P))
    (emb : Φ.1 → (P.F →+* L)) (hemb : ∀ (τ : Φ.1) (x : P.F), (emb τ x : ℂ) = τ.1 x)
    (emb' : Φ.1 → (P.F →+* L))
    (hemb' : ∀ (τ : Φ.1) (x : P.F), (emb' τ x : ℂ) = (P.conjEmb τ.1) x)
    {VA : A.left.Opens} {zA : Φ.1 → Γ(A.left, VA)}
    {VB : B.left.Opens} {zB : Φ.1 → Γ(B.left, VB)}
    {VA' : A'.left.Opens} {zA' : Φ.1 → Γ(A'.left, VA')}
    {VB' : B'.left.Opens} {zB' : Φ.1 → Γ(B'.left, VB')}
    {mB_mat mB'_mat : 𝓞 P.F → Matrix Φ.1 Φ.1 (of L)}
    (hzA : IsLieChart A (genericBase L) VA zA (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb τ a))
    (hzA' : IsLieChart A' (genericBase L) VA' zA' (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb' τ a))
    (hzB : IsLieChart B (genericBase L) VB zB mB_mat)
    (hzB' : IsLieChart B' (genericBase L) VB' zB' mB'_mat)
    (h_cyc_A : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice A zA,
      lieLattice A zA ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb τ a * u τ) ⊔
          Q • lieLattice A zA)
    (h_cyc_A' : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ u ∈ lieLattice A' zA',
      lieLattice A' zA' ≤
        Submodule.span (𝓞 L) (Set.range fun a : 𝓞 P.F ↦ fun τ ↦ emb' τ a * u τ) ⊔
          Q • lieLattice A' zA')
    {A₀ B₀ A₀' B₀' : Over (Spec (of ℂ))} [IsAbelianScheme A₀] [IsAbelianScheme B₀]
    [IsAbelianScheme A₀'] [IsAbelianScheme B₀']
    [ModuleObj (𝓞 P.F) A₀] [ModuleObj (𝓞 P.F) B₀]
    [ModuleObj (𝓞 P.F) A₀'] [ModuleObj (𝓞 P.F) B₀']
    {JA JB JA' : Type} [Finite JA] [Finite JA'] {NA : LineBundle A₀.left JA}
    {NB : LineBundle B₀.left JB} {MA' : LineBundle A₀'.left JA'}
    {rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ A}
    (hrA₀ : IsGroupBaseChange (R := 𝓞 P.F) (complexBase σ₀) rA₀)
    {rB₀ : (Over.map (complexBase σ₀)).obj B₀ ⟶ B}
    (hrB₀ : IsGroupBaseChange (R := 𝓞 P.F) (complexBase σ₀) rB₀)
    {rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ A'}
    (hrA₀' : IsGroupBaseChange (R := 𝓞 P.F) (complexBase σ₀) rA₀')
    {rB₀' : (Over.map (complexBase σ₀)).obj B₀' ⟶ B'}
    (hrB₀' : IsGroupBaseChange (R := 𝓞 P.F) (complexBase σ₀) rB₀')
    {uA : Uniformisation A₀ (Φ.1 → ℂ)} {uB : Uniformisation B₀ (Φ.1 → ℂ)}
    {uA' : Uniformisation A₀' (Φ.1 → ℂ)} {uB' : Uniformisation B₀' (Φ.1 → ℂ)}
    (embA : NA.IsProjEmbedding A₀.hom) (parA : NA.picClass.ParallelogramLaw)
    (embA' : MA'.IsProjEmbedding A₀'.hom) (parA' : MA'.picClass.ParallelogramLaw)
    (parB : NB.picClass.ParallelogramLaw)
    (f : A₀ ⟶ B₀) [IsAdditive f] (hf : f.left ≫ rB₀.left = rA₀.left ≫ fAB.left)
    (f' : B₀' ⟶ A₀') [IsAdditive f'] (hf' : f'.left ≫ rA₀'.left = rB₀'.left ≫ fB'A'.left)
    (T T' : (Φ.1 → ℂ) →L[ℂ] (Φ.1 → ℂ)) (hT : ∀ a, uB.expMap (T a) = uA.expMap a ≫ f)
    (hT' : ∀ w, uA'.expMap (T' w) = uB'.expMap w ≫ f')
    (hadj : ∀ w z, ERH.Colmez.hodgePeriodPairing Φ.1 (T' w) z =
      ERH.Colmez.hodgePeriodPairing Φ.1 w (T z))
    (g : B₀ ⟶ A₀) [IsAdditive g] {m : ℕ} (hm : m ≠ 0) (hfg : f ≫ g = m • 𝟙 A₀)
    (tA tB tA' tB' : (L →+* ℂ) → Φ.1 → ℂ)
    (htA : ∀ σ j, tA σ j ≠ 0) (htB : ∀ σ j, tB σ j ≠ 0)
    (htA' : ∀ σ j, tA' σ j ≠ 0) (htB' : ∀ σ j, tB' σ j ≠ 0)
    (h_dpp : ∀ σ : L →+* ℂ, ∃ s : ℂ ≃+* ℂ, (∀ x, s (σ₀ x) = σ x) ∧
      IsDualPeriodPairAtInt zA zA' s NA rA₀ rA₀' uA uA' σ (tA σ) (tA' σ) ∧
      IsDualPeriodPairAtInt zB zB' s NB rB₀ rB₀' uB uB' σ (tB σ) (tB' σ))
    {c c' : Φ.1 → L} (hc_i : ∀ i, c i ≠ 0) (hc'_i : ∀ i, c' i ≠ 0)
    (hc : HasTangentMatrix zA zB fAB (Matrix.diagonal c))
    (hc' : HasTangentMatrix zB' zA' fB'A' (Matrix.diagonal c'))
    (hnorm : ∀ i : Φ.1, |(Algebra.norm ℚ (c' i) : ℝ)| = |(Algebra.norm ℚ (c i) : ℝ)|) :
    New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) =
      (∑ i : Φ.1, hodgeMarkedHeight L tB tB' i) +
        (∑ i : Φ.1,
          (Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmA hzA i) : ℝ) +
            Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmA' hzA' i) : ℝ))) /
          (2 * (Module.finrank ℚ L : ℝ)) -
        (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) := by
  have hA_cfh := complexFaltingsHeight_bottomCMVariety_eq_of_dualPeriodPairs_cyclic_anyChart P Φ A A'
    hsmA hsmA' hA_eq hA'_eq emb hemb emb' hemb' VA zA hzA VA' zA' hzA' h_cyc_A h_cyc_A'
    tA tA' htA htA' fun σ ↦ by
      obtain ⟨s, -, hPA, -⟩ := h_dpp σ
      exact ⟨s, hPA⟩
  have hsum_eq :
      ∑ i : Φ.1, hodgeMarkedHeight L tA tA' i = ∑ i : Φ.1, hodgeMarkedHeight L tB tB' i :=
    Finset.sum_congr rfl fun i _ ↦
      (New.Arakelov.hodgeMarkedHeight_eq_of_dualPeriodPairs_hom_int hpA hpB' fAB fB'A'
        hdivA hdivB' hsmB hsmA' hzA hzB hzA' hzB' hrA₀ hrB₀ hrA₀' hrB₀' embA parA embA' parA' parB
        f hf f' hf' T T' hT hT' hadj g hm hfg tA tB tA' tB' htA htB htA' htB' h_dpp hc_i hc'_i
        hc hc' i (hnorm i)).symm
  rwa [hsum_eq] at hA_cfh

/-! ## §7. Uncompleted-`L_f` & Quaternionic Hodge-Line (`H`, `d_B`) Cancellation into Flagship `hAvg` -/

/-- **Direct `C/END-19` (`hAvg`) discharge on `ERH.bottomCMModelFamily P` from the uncompleted
Hecke L-function formula at `s = 0`** (matching `erh-1`'s `erh-1-physical-averaged-colmez.md`):
`complexFaltingsHeight (bottomCMVariety P) = -(1/2) Re (L_f'/L_f)(0) - (1/4) log (|discr k| * P.d)`. -/
theorem yuanZhangAveraged_bottomCMModelFamily_of_uncompleted_complexFaltingsHeight_eq
    (P : New.Parameters k)
    (h_eq :
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) =
        -(1 / 2 : ℝ) * (logDeriv (New.entireRayHeckeL k P.quadChar) 0).re -
          (1 / 4 : ℝ) * Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ))) :
    ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height := by
  have hdk_pos : (0 : ℝ) < ((NumberField.discr k).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero k))
  have hratio :
      ((NumberField.discr P.F).natAbs : ℝ) / ((NumberField.discr k).natAbs : ℝ) =
        ((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ) := by
    rw [P.natAbs_discr_F_eq]
    push_cast
    field_simp [hdk_pos.ne']
  refine ERH.yuanZhangAveraged_bottomCMModelFamily_of_complexFaltingsHeight_eq P ?_
  rw [h_eq, ← hratio]
  exact ERH.yuanZhangAveraged_rhs_eq_completedLogDeriv_zero P

/-- **Direct `C/END-19` (`hAvg`) cancellation of the common metrized Shimura Hodge line degree `H`
and quaternion discriminant `d_B`** (Yuan–Zhang Theorems 1.6 & 1.7, `erh-1` `E-HEIGHT-AVG`):
from `complexFaltingsHeight (bottomCMVariety P) = H / 2 - (1/4) log (d_B * |discr k|)` and
`H = -Re (L_f'/L_f)(0) + (1/2) log (d_B / P.d)` for ANY `0 < d_B` and `H : ℝ`, cancels `d_B`
identically and produces `ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height`! -/
theorem yuanZhangAveraged_bottomCMModelFamily_of_hodgeLine_comparison
    (P : New.Parameters k) {d_B H : ℝ} (hdB : 0 < d_B)
    (h_geom :
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) =
        H / 2 - (1 / 4 : ℝ) * Real.log (d_B * ((NumberField.discr k).natAbs : ℝ)))
    (h_anal :
      H = -(logDeriv (New.entireRayHeckeL k P.quadChar) 0).re +
        (1 / 2 : ℝ) * Real.log (d_B / (P.d : ℝ))) :
    ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height := by
  have hdk_pos : (0 : ℝ) < ((NumberField.discr k).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero k))
  have hd_pos : (0 : ℝ) < (P.d : ℝ) := Nat.cast_pos.2 P.d_prime.pos
  refine yuanZhangAveraged_bottomCMModelFamily_of_uncompleted_complexFaltingsHeight_eq P ?_
  rw [h_geom, h_anal, Real.log_mul hdB.ne' hdk_pos.ne', Real.log_div hdB.ne' hd_pos.ne',
    Real.log_mul hdk_pos.ne' hd_pos.ne']
  ring

/-- **Direct `erh-14` (`exists_physicalIdeal_cyclicDualPair_height`) + `erh-1` (Theorems 1.6/1.7)
assembly into flagship `C/END-19` (`hAvg`):**
given the unconditional cyclic-pair decomposition
`complexFaltingsHeight (bottomCMVariety P) = (∑ i, hodgeMarkedHeight L t t' i) - (1/4) log |discr k|`
(as output by `erh-14`'s `exists_physicalIdeal_cyclicDualPair_height`), the base discriminant
`-(1/4) log |discr k|` cancels identically, leaving ONLY:
1. the marked-height / Shimura Hodge-line identity `∑ i, hodgeMarkedHeight L t t' i = H / 2 - (1/4) log d_B`,
2. the analytic evaluation `H = -Re (L_f'/L_f)(0) + (1/2) log (d_B / P.d)`! -/
theorem yuanZhangAveraged_bottomCMModelFamily_of_markedHeight_hodgeLine
    (P : New.Parameters k) {L : Type} [Field L] [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (t t' : (L →+* ℂ) → ι → ℂ) {d_B H : ℝ} (hdB : 0 < d_B)
    (h_cyclic :
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) =
        (∑ i : ι, hodgeMarkedHeight L t t' i) -
          (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ))
    (h_geom_marked :
      (∑ i : ι, hodgeMarkedHeight L t t' i) = H / 2 - (1 / 4 : ℝ) * Real.log d_B)
    (h_anal :
      H = -(logDeriv (New.entireRayHeckeL k P.quadChar) 0).re +
        (1 / 2 : ℝ) * Real.log (d_B / (P.d : ℝ))) :
    ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height := by
  have hdk_pos : (0 : ℝ) < ((NumberField.discr k).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero k))
  refine yuanZhangAveraged_bottomCMModelFamily_of_hodgeLine_comparison P hdB ?_ h_anal
  rw [h_cyclic, h_geom_marked, Real.log_mul hdB.ne' hdk_pos.ne']
  ring

/-! ## §8. Unconditional `h_cyc`-FREE & `h_eig`-FREE Bottom-Model Bridges (`BottomModelCyclicLie`) -/

/-- **UNCONDITIONAL `h_cyc`-FREE & `h_eig`-FREE bottom-CM-variety height formula consuming landed
`ERH.exists_numberField_cyclicLie_bottomModel` (`erh-14` `BottomModelCyclicLie.lean`) LIVE:**
produces a single threshold number field `T₂ ⊆ ℂ` such that over ANY number field `L ⊆ ℂ`
containing `σ(T₂)` and `σ'(T₂)` for ANY `σ, σ' : ℂ ≃+* ℂ`, EVERY pair of base changes `(B, B')`
of `(ERH.bottomCMModelFamily P).A P.vacuumBottomCMType` along `j, j' : K₀ →+* L` (with
`j x = σ (η x)`, `j' x = σ' (η x)`), EVERY pair of eigen-charts `(z, z')` (ZERO `h_eig`, ZERO
`h_cyc`, ZERO `faltingsHeight B` / `SmoothOfRelativeDimension` hypotheses!), and EVERY dual period
table `(t, t')` (`IsDualPeriodPairAtInt`) satisfies the exact bottom-variety height identity! -/
theorem exists_cyclicThreshold_bottomCMModelFamily_anyChart
    (P : New.Parameters k) :
    let M := ERH.bottomCMModelFamily P
    let K₀ := M.K P.vacuumBottomCMType
    let η : K₀ →+* ℂ := M.embK P.vacuumBottomCMType
    let A₀ := M.A P.vacuumBottomCMType
    letI : IsAbelianScheme A₀ := M.isAbelian P.vacuumBottomCMType
    letI : ModuleObj (𝓞 P.F) A₀ := M.moduleF P.vacuumBottomCMType
    ∃ (T₂ : IntermediateField ℚ ℂ) (_ : NumberField T₂),
      ∀ (Φ : P.BottomCMType) (L : IntermediateField ℚ ℂ) [NumberField L]
        (σ σ' : ℂ ≃+* ℂ) (j j' : K₀ →+* L),
        (∀ x, (j x : ℂ) = σ (η x)) → (∀ x ∈ T₂, σ x ∈ L) →
        (∀ x, (j' x : ℂ) = σ' (η x)) → (∀ x ∈ T₂, σ' x ∈ L) →
        ∀ (B B' : Over (Spec (of (𝓞 L)))) [IsAbelianScheme B] [IsAbelianScheme B']
          [ModuleObj (𝓞 P.F) B] [ModuleObj (𝓞 P.F) B']
          (pB : (Over.map (intBaseOfRingHom j)).obj B ⟶ A₀)
          (pB' : (Over.map (intBaseOfRingHom j')).obj B' ⟶ A₀)
          (hpB : IsGroupBaseChange (R := 𝓞 P.F) _ pB)
          (hpB' : IsGroupBaseChange (R := 𝓞 P.F) _ pB')
          (emb : Φ.1 → (P.F →+* L)) (_ : ∀ (τ : Φ.1) (x : P.F), (emb τ x : ℂ) = τ.1 x)
            (emb' : Φ.1 → (P.F →+* L))
            (_ : ∀ (τ : Φ.1) (x : P.F), (emb' τ x : ℂ) = (P.conjEmb τ.1) x)
            (V : B.left.Opens) (z : Φ.1 → Γ(B.left, V))
            (hzF : IsLieChart B (genericBase L) V z
              (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb τ a))
            (V' : B'.left.Opens) (z' : Φ.1 → Γ(B'.left, V'))
            (hzF' : IsLieChart B' (genericBase L) V' z'
              (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb' τ a))
            {σ₀ : L →+* ℂ} {A₁ A₁' : Over (Spec (of ℂ))} [AddObj A₁] [AddObj A₁']
            {J : Type} {N : LineBundle A₁.left J}
            {rA₁ : (Over.map (complexBase σ₀)).obj A₁ ⟶ B}
            {rA₁' : (Over.map (complexBase σ₀)).obj A₁' ⟶ B'}
            {uA : Uniformisation A₁ (Φ.1 → ℂ)} {uA' : Uniformisation A₁' (Φ.1 → ℂ)}
            (t t' : (L →+* ℂ) → Φ.1 → ℂ),
            (∀ ρ i, t ρ i ≠ 0) → (∀ ρ i, t' ρ i ≠ 0) →
            (∀ ρ : L →+* ℂ, ∃ s : ℂ ≃+* ℂ,
              New.Arakelov.IsDualPeriodPairAtInt z z' s N rA₁ rA₁' uA uA' ρ (t ρ) (t' ρ)) →
            let hsmB : SmoothOfRelativeDimension (Module.finrank ℚ k) B.hom :=
              (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
                hpB.isPullback (M.smooth P.vacuumBottomCMType)
            let hsmB' : SmoothOfRelativeDimension (Module.finrank ℚ k) B'.hom :=
              (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
                hpB'.isPullback (M.smooth P.vacuumBottomCMType)
            New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) =
              (∑ τ : Φ.1, hodgeMarkedHeight L t t' τ) +
                (∑ τ : Φ.1,
                  (Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmB hzF τ) : ℝ) +
                    Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmB' hzF' τ) : ℝ))) /
                  (2 * (Module.finrank ℚ L : ℝ)) -
                (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) := by
  let M := ERH.bottomCMModelFamily P
  let : IsAbelianScheme (M.A P.vacuumBottomCMType) := M.isAbelian P.vacuumBottomCMType
  let : ModuleObj (𝓞 P.F) (M.A P.vacuumBottomCMType) := M.moduleF P.vacuumBottomCMType
  obtain ⟨T₂, hNFT₂, hcyc_bot⟩ := ERH.exists_numberField_cyclicLie_bottomModel P
  refine ⟨T₂, hNFT₂, fun Φ L _ σ σ' j j' hj hT hj' hT' B B' _ _ _ _ pB pB' hpB hpB'
    emb hemb emb' hemb' V z hzF V' z' hzF' σ₀ A₁ A₁' _ _ J N rA₁ rA₁' uA uA' t t' ht ht' h_dpp ↦ ?_⟩
  have hsmB : SmoothOfRelativeDimension (Module.finrank ℚ k) B.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      hpB.isPullback (M.smooth P.vacuumBottomCMType)
  have hsmB' : SmoothOfRelativeDimension (Module.finrank ℚ k) B'.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      hpB'.isPullback (M.smooth P.vacuumBottomCMType)
  have hB_eq : faltingsHeight B =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) :=
    faltingsHeight_eq_bottomCMVariety_of_baseChange P P.vacuumBottomCMType j hpB.toInt
  have hB'_eq : faltingsHeight B' =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) :=
    faltingsHeight_eq_bottomCMVariety_of_baseChange P P.vacuumBottomCMType j' hpB'.toInt
  have h_cyc (Q : Ideal (𝓞 L)) (hQ : Q.IsMaximal) :=
    hcyc_bot L σ j hj hT B pB hpB emb hzF Q
  have h_cyc' (Q : Ideal (𝓞 L)) (hQ : Q.IsMaximal) :=
    hcyc_bot L σ' j' hj' hT' B' pB' hpB' emb' hzF' Q
  exact complexFaltingsHeight_bottomCMVariety_eq_of_dualPeriodPairs_cyclic_anyChart P Φ B B'
    hsmB hsmB' hB_eq hB'_eq emb hemb emb' hemb' V z hzF V' z' hzF' h_cyc h_cyc' t t' ht ht' h_dpp

/-- **UNCONDITIONAL `h_cyc`-FREE & `h_eig`-FREE `DualPeriodPairHom` transfer** consuming BOTH
landed `ERH.exists_numberField_cyclicLie_bottomModel` (`BottomModelCyclicLie.lean`) AND landed
`New.Arakelov.hodgeMarkedHeight_eq_of_dualPeriodPairs_hom_int` (`DualPeriodPairHom.lean`) LIVE:
transfers the bottom-variety height directly from ANY base-changed `(A, A')` of
`(ERH.bottomCMModelFamily P).A P.vacuumBottomCMType` (over `L ⊇ σ(T₂), σ'(T₂)`) to ANY isogenous
nearby-Shimura dual pair `(B, B')` with **ZERO `h_cyc`, ZERO `h_eig`, and ZERO `faltingsHeight`
hypotheses on EITHER `(A, A')` OR `(B, B')`**! -/
theorem exists_cyclicThreshold_dualPeriodPairs_hom_transfer
    (P : New.Parameters k) :
    let M := ERH.bottomCMModelFamily P
    let K₀ := M.K P.vacuumBottomCMType
    let η : K₀ →+* ℂ := M.embK P.vacuumBottomCMType
    let A₀ := M.A P.vacuumBottomCMType
    letI : IsAbelianScheme A₀ := M.isAbelian P.vacuumBottomCMType
    letI : ModuleObj (𝓞 P.F) A₀ := M.moduleF P.vacuumBottomCMType
    ∃ (T₂ : IntermediateField ℚ ℂ) (_ : NumberField T₂),
      ∀ (Φ : P.BottomCMType) (L : IntermediateField ℚ ℂ) [NumberField L] {σ₀ : L →+* ℂ}
        (σ σ' : ℂ ≃+* ℂ) (j j' : K₀ →+* L),
        (∀ x, (j x : ℂ) = σ (η x)) → (∀ x ∈ T₂, σ x ∈ L) →
        (∀ x, (j' x : ℂ) = σ' (η x)) → (∀ x ∈ T₂, σ' x ∈ L) →
        ∀ (A B A' B' : Over (Spec (of (𝓞 L)))) [IsAbelianScheme A] [AddObj B]
          [IsAbelianScheme A'] [AddObj B']
          [ModuleObj (𝓞 P.F) A] [ModuleObj (𝓞 P.F) B]
          [ModuleObj (𝓞 P.F) A'] [ModuleObj (𝓞 P.F) B']
          (pA_bot : (Over.map (intBaseOfRingHom j)).obj A ⟶ A₀)
          (pA'_bot : (Over.map (intBaseOfRingHom j')).obj A' ⟶ A₀)
          (hpA_bot : IsGroupBaseChange (R := 𝓞 P.F) _ pA_bot)
          (hpA'_bot : IsGroupBaseChange (R := 𝓞 P.F) _ pA'_bot)
          {X Y' : Over (Spec (of L))} [AddObj X] [AddObj Y']
            [ModuleObj (𝓞 P.F) X] [ModuleObj (𝓞 P.F) Y']
            {pA : (Over.map (genericBase L)).obj X ⟶ A}
            {pB' : (Over.map (genericBase L)).obj Y' ⟶ B'},
            IsGroupBaseChange (R := 𝓞 P.F) (genericBase L) pA →
            IsGroupBaseChange (R := 𝓞 P.F) (genericBase L) pB' →
            ∀ (fAB : A ⟶ B) [IsAdditive fAB] (fB'A' : B' ⟶ A') [IsAdditive fB'A']
              [UniversallyClosed B.hom] [UniversallyClosed A'.hom],
              HasDivisorialPoints A → HasDivisorialPoints B' →
              ∀ {dB : ℕ} (_ : SmoothOfRelativeDimension dB B.hom)
                (emb : Φ.1 → (P.F →+* L)) (_ : ∀ (τ : Φ.1) (x : P.F), (emb τ x : ℂ) = τ.1 x)
                (emb' : Φ.1 → (P.F →+* L))
                (_ : ∀ (τ : Φ.1) (x : P.F), (emb' τ x : ℂ) = (P.conjEmb τ.1) x)
                {VA : A.left.Opens} {zA : Φ.1 → Γ(A.left, VA)}
                {VB : B.left.Opens} {zB : Φ.1 → Γ(B.left, VB)}
                {VA' : A'.left.Opens} {zA' : Φ.1 → Γ(A'.left, VA')}
                {VB' : B'.left.Opens} {zB' : Φ.1 → Γ(B'.left, VB')}
                {mB_mat mB'_mat : 𝓞 P.F → Matrix Φ.1 Φ.1 (of L)}
                (hzA : IsLieChart A (genericBase L) VA zA
                  (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb τ a))
                (hzA' : IsLieChart A' (genericBase L) VA' zA'
                  (fun a : 𝓞 P.F ↦ Matrix.diagonal fun τ ↦ emb' τ a)),
                IsLieChart B (genericBase L) VB zB mB_mat →
                IsLieChart B' (genericBase L) VB' zB' mB'_mat →
                ∀ {A₁ B₁ A₁' B₁' : Over (Spec (of ℂ))} [IsAbelianScheme A₁] [IsAbelianScheme B₁]
                  [IsAbelianScheme A₁'] [IsAbelianScheme B₁']
                  [ModuleObj (𝓞 P.F) A₁] [ModuleObj (𝓞 P.F) B₁]
                  [ModuleObj (𝓞 P.F) A₁'] [ModuleObj (𝓞 P.F) B₁']
                  {JA JB JA' : Type} [Finite JA] [Finite JA'] {NA : LineBundle A₁.left JA}
                  {NB : LineBundle B₁.left JB} {MA' : LineBundle A₁'.left JA'}
                  {rA₁ : (Over.map (complexBase σ₀)).obj A₁ ⟶ A}
                  (_ : IsGroupBaseChange (R := 𝓞 P.F) (complexBase σ₀) rA₁)
                  {rB₁ : (Over.map (complexBase σ₀)).obj B₁ ⟶ B}
                  (_ : IsGroupBaseChange (R := 𝓞 P.F) (complexBase σ₀) rB₁)
                  {rA₁' : (Over.map (complexBase σ₀)).obj A₁' ⟶ A'}
                  (_ : IsGroupBaseChange (R := 𝓞 P.F) (complexBase σ₀) rA₁')
                  {rB₁' : (Over.map (complexBase σ₀)).obj B₁' ⟶ B'}
                  (_ : IsGroupBaseChange (R := 𝓞 P.F) (complexBase σ₀) rB₁')
                  {uA : Uniformisation A₁ (Φ.1 → ℂ)} {uB : Uniformisation B₁ (Φ.1 → ℂ)}
                  {uA' : Uniformisation A₁' (Φ.1 → ℂ)} {uB' : Uniformisation B₁' (Φ.1 → ℂ)},
                  NA.IsProjEmbedding A₁.hom → NA.picClass.ParallelogramLaw →
                  MA'.IsProjEmbedding A₁'.hom → MA'.picClass.ParallelogramLaw →
                  NB.picClass.ParallelogramLaw →
                  ∀ (f : A₁ ⟶ B₁) [IsAdditive f], f.left ≫ rB₁.left = rA₁.left ≫ fAB.left →
                  ∀ (f' : B₁' ⟶ A₁') [IsAdditive f'], f'.left ≫ rA₁'.left = rB₁'.left ≫ fB'A'.left →
                  ∀ (T T' : (Φ.1 → ℂ) →L[ℂ] (Φ.1 → ℂ)),
                    (∀ a, uB.expMap (T a) = uA.expMap a ≫ f) →
                    (∀ w, uA'.expMap (T' w) = uB'.expMap w ≫ f') →
                    (∀ w z, ERH.Colmez.hodgePeriodPairing Φ.1 (T' w) z =
                      ERH.Colmez.hodgePeriodPairing Φ.1 w (T z)) →
                    ∀ (g : B₁ ⟶ A₁) [IsAdditive g] {m : ℕ}, m ≠ 0 → f ≫ g = m • 𝟙 A₁ →
                    ∀ (tA tB tA' tB' : (L →+* ℂ) → Φ.1 → ℂ),
                      (∀ ρ i, tA ρ i ≠ 0) → (∀ ρ i, tB ρ i ≠ 0) →
                      (∀ ρ i, tA' ρ i ≠ 0) → (∀ ρ i, tB' ρ i ≠ 0) →
                      (∀ ρ : L →+* ℂ, ∃ s : ℂ ≃+* ℂ, (∀ x, s (σ₀ x) = ρ x) ∧
                        IsDualPeriodPairAtInt zA zA' s NA rA₁ rA₁' uA uA' ρ (tA ρ) (tA' ρ) ∧
                        IsDualPeriodPairAtInt zB zB' s NB rB₁ rB₁' uB uB' ρ (tB ρ) (tB' ρ)) →
                      ∀ {c c' : Φ.1 → L}, (∀ i, c i ≠ 0) → (∀ i, c' i ≠ 0) →
                        HasTangentMatrix zA zB fAB (Matrix.diagonal c) →
                        HasTangentMatrix zB' zA' fB'A' (Matrix.diagonal c') →
                        (∀ i : Φ.1, |(Algebra.norm ℚ (c' i) : ℝ)| = |(Algebra.norm ℚ (c i) : ℝ)|) →
                        let hsmA : SmoothOfRelativeDimension (Module.finrank ℚ k) A.hom :=
                          (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
                            hpA_bot.isPullback (M.smooth P.vacuumBottomCMType)
                        let hsmA' : SmoothOfRelativeDimension (Module.finrank ℚ k) A'.hom :=
                          (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
                            hpA'_bot.isPullback (M.smooth P.vacuumBottomCMType)
                        New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) =
                          (∑ i : Φ.1, hodgeMarkedHeight L tB tB' i) +
                            (∑ i : Φ.1,
                              (Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmA hzA i) : ℝ) +
                                Real.log (FractionalIdeal.absNorm (lieLatticeAxisIdeal hsmA' hzA' i) : ℝ))) /
                              (2 * (Module.finrank ℚ L : ℝ)) -
                            (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) := by
  let M := ERH.bottomCMModelFamily P
  let : IsAbelianScheme (M.A P.vacuumBottomCMType) := M.isAbelian P.vacuumBottomCMType
  let : ModuleObj (𝓞 P.F) (M.A P.vacuumBottomCMType) := M.moduleF P.vacuumBottomCMType
  obtain ⟨T₂, hNFT₂, hcyc_bot⟩ := ERH.exists_numberField_cyclicLie_bottomModel P
  refine ⟨T₂, hNFT₂, fun Φ L _ σ₀ σ σ' j j' hj hT hj' hT' A B A' B' _ _ _ _ _ _ _ _
    pA_bot pA'_bot hpA_bot hpA'_bot X Y' _ _ _ _ pA pB' hpA hpB' fAB _ fB'A' _ _ _ hdivA hdivB'
    dB hsmB emb hemb emb' hemb' VA zA VB zB VA' zA' VB' zB' mB_mat mB'_mat hzA hzA' hzB hzB'
    A₁ B₁ A₁' B₁' _ _ _ _ _ _ _ _ JA JB JA' _ _ NA NB MA' rA₁ hrA₁ rB₁ hrB₁ rA₁' hrA₁' rB₁' hrB₁'
    uA uB uA' uB' embA parA embA' parA' parB f _ hf f' _ hf' T T' hT_exp hT'_exp hadj g _ m hm hfg
    tA tB tA' tB' htA htB htA' htB' h_dpp c c' hc_i hc'_i hc hc' hnorm ↦ ?_⟩
  have hsmA : SmoothOfRelativeDimension (Module.finrank ℚ k) A.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      hpA_bot.isPullback (M.smooth P.vacuumBottomCMType)
  have hsmA' : SmoothOfRelativeDimension (Module.finrank ℚ k) A'.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      hpA'_bot.isPullback (M.smooth P.vacuumBottomCMType)
  have hA_eq : faltingsHeight A =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) :=
    faltingsHeight_eq_bottomCMVariety_of_baseChange P P.vacuumBottomCMType j hpA_bot.toInt
  have hA'_eq : faltingsHeight A' =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) :=
    faltingsHeight_eq_bottomCMVariety_of_baseChange P P.vacuumBottomCMType j' hpA'_bot.toInt
  have h_cyc_A (Q : Ideal (𝓞 L)) (hQ : Q.IsMaximal) :=
    hcyc_bot L σ j hj hT A pA_bot hpA_bot emb hzA Q
  have h_cyc_A' (Q : Ideal (𝓞 L)) (hQ : Q.IsMaximal) :=
    hcyc_bot L σ' j' hj' hT' A' pA'_bot hpA'_bot emb' hzA' Q
  exact complexFaltingsHeight_bottomCMVariety_eq_of_dualPeriodPairs_hom_transfer P Φ A B A' B'
    hpA hpB' fAB fB'A' hdivA hdivB' hsmA hsmA' hsmB hA_eq hA'_eq emb hemb emb' hemb'
    hzA hzA' hzB hzB' h_cyc_A h_cyc_A' hrA₁ hrB₁ hrA₁' hrB₁' embA parA embA' parA' parB
    f hf f' hf' T T' hT_exp hT'_exp hadj g hm hfg tA tB tA' tB' htA htB htA' htB' h_dpp
    hc_i hc'_i hc hc' hnorm

end ERH
