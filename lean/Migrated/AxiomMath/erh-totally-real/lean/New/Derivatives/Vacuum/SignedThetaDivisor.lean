import New.Derivatives.Vacuum.CubicalFibreUniformisation

/-!
# The rigidified signed basis from the divisor of the principal section

On the given complex uniformisation, compare the local equation of the integral section to
the standard signed vacuum theta function. Equality of their principal analytic ideals is
enough, including at theta zeros. The quotient extends across the divisor, its transition
and period laws follow by cancellation on the dense complement, and the integral
rigidification fixes its one scalar.

The geometric identification in `HasSignedThetaDivisor` is the identification of the
principal theta divisor *with characteristic* on the marked complex fibre. The underlying
complex torus and its period lattice alone do not specify that divisor. See Mumford,
*Tata Lectures on Theta I*, Chapter I, for the analytic theta divisor, and Birkenhake–Lange,
*Complex Abelian Varieties*, Chapter 3, for the Appell–Humbert description.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space Filter Topology

namespace ERH.VacuumDescent.CubicalFibreModel

section Division

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Two continuous values agreeing away from the zero set of a nonzero entire function
agree at the centre, even when the centre is a multiple zero. -/
theorem cancel_off_divisor {F f g : V → ℂ} (hF : Differentiable ℂ F)
    (hne : F ≠ 0) {z : V} (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (h : ∀ᶠ w in 𝓝 z, F w ≠ 0 → f w = g w) : f z = g z := by
  by_contra hneq
  have hzero : F =ᶠ[𝓝 z] 0 := by
    filter_upwards [h, (hf.sub hg).eventually_ne (sub_ne_zero.mpr hneq)] with w hw hsub
    by_contra hwF
    exact hsub (sub_eq_zero.mpr (hw hwF))
  apply hne
  funext x
  let γ (t : ℂ) := z + t • (x - z)
  have hγ : Differentiable ℂ γ := by dsimp [γ]; fun_prop
  have hcentre : Tendsto γ (𝓝 0) (𝓝 z) := by simpa [γ] using hγ.continuous.tendsto 0
  have hline := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun t _ ↦ (hF.comp hγ).analyticAt t) isPreconnected_univ (Set.mem_univ (0 : ℂ))
    (hzero.comp_tendsto hcentre) (Set.mem_univ (1 : ℂ))
  simpa [Function.comp_def, γ] using hline

/-- Mutual local analytic divisibility yields one analytic and nowhere vanishing quotient
on the open set. Its values on the common zero set are determined by analytic continuation. -/
private theorem exists_divisor_quotient {F s : V → ℂ} (hF : Differentiable ℂ F)
    (hne : F ≠ 0) {U : Set V} (hU : ∀ z ∈ U, ∀ᶠ w in 𝓝 z, w ∈ U)
    (hdiv : ∀ z ∈ U, ∃ a b : V → ℂ, AnalyticAt ℂ a z ∧ AnalyticAt ℂ b z ∧
      (∀ᶠ w in 𝓝 z, F w = a w * s w ∧ s w = b w * F w)) :
    ∃ q : V → ℂ, ∀ z ∈ U, AnalyticAt ℂ q z ∧ q z ≠ 0 ∧ F z = q z * s z := by
  classical
  choose a b ha hb heq using hdiv
  let q (z : V) := if hz : z ∈ U then a z hz z else 0
  refine ⟨q, fun z hz ↦ ?_⟩
  have hq : q =ᶠ[𝓝 z] a z hz := by
    filter_upwards [hU z hz, (ha z hz).eventually_analyticAt, eventually_eventually_nhds.2
      (heq z hz)] with w hw haw hew
    dsimp [q]
    rw [dite_eq_left hw]
    apply cancel_off_divisor hF hne (ha w hw).continuousAt haw.continuousAt
    filter_upwards [heq w hw, hew] with x hx hx' hxF
    exact mul_right_cancel₀ (right_ne_zero_of_mul (hx.1 ▸ hxF)) (hx.1.symm.trans hx'.1)
  have hab : a z hz z * b z hz z = 1 := by
    apply cancel_off_divisor hF hne ((ha z hz).mul (hb z hz)).continuousAt
      (continuousAt_const (y := (1 : ℂ)))
    filter_upwards [heq z hz] with w hw hn
    exact mul_right_cancel₀ hn (by simpa [mul_assoc, ← hw.2] using hw.1.symm)
  refine ⟨(ha z hz).congr hq.symm, ?_, ?_⟩
  · rw [hq.self_of_nhds]
    exact left_ne_zero_of_mul (hab ▸ one_ne_zero)
  · rw [hq.self_of_nhds]
    exact (heq z hz).self_of_nhds.1

end Division

section WeilField

variable {E : Type} [Field E] [CMType E] [WeilData E] {K : Type} [Field K] {σ : K →+* ℂ}
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
variable (e : (InfinitePlace E × Unit → ℂ) →+ (Over.mk (complexBase σ) ⟶ M.group)) (S : M.chart → PointFn M.X)

/-- Equality of the principal analytic ideals of the pulled-back section and the signed
vacuum theta at each point. Both divisibilities are in the local analytic ring. This
is the signed Cartier divisor identification on this particular uniformising map. -/
def HasVacuumThetaDivisor : Prop :=
  ∀ z, ∃ i, LandsIn (e z).left (M.line.opens i) ∧
    ∃ a b : (InfinitePlace E × Unit → ℂ) → ℂ, AnalyticAt ℂ a z ∧ AnalyticAt ℂ b z ∧
      ∀ᶠ w in 𝓝 z, entireTheta (stdSpace E Unit).vacElem w = a w * S i _ (e w).left ∧
        S i _ (e w).left = b w * entireTheta (stdSpace E Unit).vacElem w

variable {e S}

/-- The divisor comparison on one chart through a point gives both divisibilities on
every chart through that point, by the transition functions of the integral section. -/
theorem HasVacuumThetaDivisor.onChart
    (hdiv : HasVacuumThetaDivisor (E := E) (M := M) e S)
    (he : ∀ z, HolomorphicAt (fun w ↦ (e w).left) z) (hS : M.line.IsSection S)
    {z : InfinitePlace E × Unit → ℂ} {j : M.chart} (hj : LandsIn (e z).left (M.line.opens j)) :
    ∃ a b : (InfinitePlace E × Unit → ℂ) → ℂ, AnalyticAt ℂ a z ∧ AnalyticAt ℂ b z ∧
      ∀ᶠ w in 𝓝 z, entireTheta (stdSpace E Unit).vacElem w = a w * S j _ (e w).left ∧
        S j _ (e w).left = b w * entireTheta (stdSpace E Unit).vacElem w := by
  obtain ⟨i, hi, a, b, ha, hb, hab⟩ := hdiv z
  let t (i j : M.chart) := fun w ↦ M.line.transition i j _ (e w).left
  obtain ⟨hnear, hij⟩ := he z (M.line.regular i j) (landsIn_inf.mpr ⟨hi, hj⟩)
  have hji := (he z (M.line.regular j i) (landsIn_inf.mpr ⟨hj, hi⟩)).2
  refine ⟨a * t i j, t j i * b, ha.mul hij, hji.mul hb, ?_⟩
  filter_upwards [hab, hnear] with w hw hwij
  obtain ⟨hwi, hwj⟩ := landsIn_inf.mp hwij
  constructor
  · rw [hw.1, hS.2 i j _ _ hwi hwj]
    exact (mul_assoc ..).symm
  · rw [hS.2 j i _ _ hwj hwi, hw.2]
    exact (mul_assoc ..).symm

private theorem exists_signed_basis
    (he : ∀ z, HolomorphicAt (fun w ↦ (e w).left) z)
    (hper : ∀ l ∈ idealLattice E Unit, e (realImage l) = 0)
    (hS : M.line.IsSection S) (hdiv : HasVacuumThetaDivisor (E := E) (M := M) e S) :
    ∃ B : (InfinitePlace E × Unit → ℂ) → M.chart → ℂ,
      (∀ z i, LandsIn (e z).left (M.line.opens i) → B z i ≠ 0) ∧
      (∀ z i, LandsIn (e z).left (M.line.opens i) → AnalyticAt ℂ (B · i) z) ∧
      (∀ z i j, LandsIn (e z).left (M.line.opens i) → LandsIn (e z).left (M.line.opens j) →
        B z i * M.line.transition i j _ (e z).left = B z j) ∧
      (∀ l ∈ idealLattice E Unit, ∀ z i, LandsIn (e z).left (M.line.opens i) →
        B (z + realImage l) i = ahMultiplier l z * B z i) ∧
      ∀ j, LandsIn (complexBase σ) ((M.line.pull M.origin).opens j) →
        B 0 j * M.rigidification j _ (complexBase σ) = 1 := by
  classical
  have hθ := isThetaFunction_iff_ahMultiplier.mp (stdSpace E Unit).isThetaFunction_vacElem
  have hF := hθ.1
  have hne := (stdSpace E Unit).entireTheta_vacElem_ne_zero
  let U (i : M.chart) : Set (InfinitePlace E × Unit → ℂ) := {z | LandsIn (e z).left (M.line.opens i)}
  have hopen (i : M.chart) (z : (InfinitePlace E × Unit → ℂ)) (hz : z ∈ U i) : ∀ᶠ w in 𝓝 z, w ∈ U i :=
    (he z (hS.1 i) hz).1
  choose q hq using fun i ↦ exists_divisor_quotient hF hne (hopen i)
    (fun _ hz ↦ hdiv.onChart he hS hz)
  have tr (z : (InfinitePlace E × Unit → ℂ)) (i j : M.chart) (hi : z ∈ U i) (hj : z ∈ U j) :
      q i z * M.line.transition i j _ (e z).left = q j z := by
    have hreg := (he z (M.line.regular i j) (landsIn_inf.mpr ⟨hi, hj⟩)).2
    apply cancel_off_divisor hF hne ((hq i z hi).1.mul hreg).continuousAt (hq j z hj).1.continuousAt
    filter_upwards [hopen i z hi, hopen j z hj] with w hwi hwj hFw
    have hsj := (hq j w hwj).2.2
    apply mul_right_cancel₀ (right_ne_zero_of_mul (hsj ▸ hFw))
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← hS.2 i j _ _ hwi hwj, ← (hq i w hwi).2.2, ← hsj]
  have aut (l : Unit → E) (hl : l ∈ idealLattice E Unit) (z : (InfinitePlace E × Unit → ℂ))
      (i : M.chart) (hi : z ∈ U i) : q i (z + realImage l) = ahMultiplier l z * q i z := by
    have hp (w : InfinitePlace E × Unit → ℂ) : (e (w + realImage l)).left = (e w).left := by simp [hper l hl]
    have hm (w : InfinitePlace E × Unit → ℂ) (hw : w ∈ U i) : w + realImage l ∈ U i := by
      simpa only [U, Set.mem_ofPred_eq, hp] using hw
    have hmul : ContinuousAt (ahMultiplier l) z :=
      continuousAt_const.mul (((fockForm _ (realImage l)).continuous.continuousAt.add
        continuousAt_const).cexp)
    apply cancel_off_divisor hF hne (f := fun w ↦ q i (w + realImage l))
      (g := fun w ↦ ahMultiplier l w * q i w)
      ((hq i _ (hm z hi)).1.continuousAt.comp (f := fun w ↦ w + realImage l)
        (continuous_id.add_const (realImage l)).continuousAt)
      (hmul.mul (hq i z hi).1.continuousAt)
    filter_upwards [hopen i z hi] with w hw hFw
    have hew := (hq i w hw).2.2
    have het := (hq i _ (hm w hw)).2.2
    rw [hp] at het
    apply mul_right_cancel₀ (right_ne_zero_of_mul (hew ▸ hFw))
    rw [← het, hθ.2 l hl w, mul_assoc, ← hew]
  have hzero : (e 0).left = complexBase σ ≫ M.origin := by
    let π : Over.mk (complexBase σ) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase σ)
    change (e 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
    rw [map_zero, comp_zero]
  let r (i : M.chart) := M.rigidification i _ (complexBase σ)
  obtain ⟨j, hj⟩ := (M.line.pull M.origin).exists_landsIn (complexBase σ)
  have atZero (i : M.chart) (hi : LandsIn (complexBase σ) ((M.line.pull M.origin).opens i)) :
      (0 : (InfinitePlace E × Unit → ℂ)) ∈ U i := by
    change LandsIn (e 0).left _
    rw [hzero]
    exact landsIn_preimage.mp hi
  let c := q j 0 * r j
  have hc : c ≠ 0 := mul_ne_zero (hq j _ (atZero j hj)).2.1 (M.rigidified.2 j _ _ hj).ne_zero
  refine ⟨fun z i ↦ q i z / c, fun z i hi ↦ div_ne_zero (hq i z hi).2.1 hc,
    fun z i hi ↦ (hq i z hi).1.div_const, ?_, ?_, ?_⟩
  · intro z i j hi hj
    rw [div_mul_eq_mul_div, tr z i j hi hj]
  · intro l hl z i hi
    change q i (z + realImage l) / c = ahMultiplier l z * (q i z / c)
    rw [aut l hl z i hi, mul_div_assoc]
  · intro i hi
    have ht := tr 0 j i (atZero j hj) (atZero i hi)
    rw [hzero] at ht
    have hr := M.rigidified.1.2 j i _ _ hj hi
    change r j = M.line.transition j i _ (complexBase σ ≫ M.origin) * r i at hr
    change q i 0 / c * r i = 1
    rw [div_mul_eq_mul_div, ← ht, mul_assoc, ← hr]
    exact div_self hc

/-- The signed basis of the fixed physical line on the given exponential, constructed
from the Cartier divisor of its section. The rigidifying scalar uses the integral zero
section and never requires the theta value at the origin to be nonzero. -/
def SignedCharts.ofVacuumThetaDivisor
    (he : ∀ z, HolomorphicAt (fun w ↦ (e w).left) z)
    (hper : ∀ l ∈ idealLattice E Unit, e (realImage l) = 0)
    (hS : M.line.IsSection S) (hdiv : HasVacuumThetaDivisor (E := E) (M := M) e S) :
    SignedCharts σ M E :=
  let h := exists_signed_basis he hper hS hdiv
  { expMap := e, holomorphic := he, period := hper
    basis := h.choose, nonzero := h.choose_spec.1, analytic := h.choose_spec.2.1
    transition := h.choose_spec.2.2.1, automorphy := h.choose_spec.2.2.2.1
    rigidified := h.choose_spec.2.2.2.2 }

end WeilField

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {n : ℕ} {K : Type} [Field K] {σ : K →+* ℂ}
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

variable (e : (InfinitePlace (P.E n) × Unit → ℂ) →+ (Over.mk (complexBase σ) ⟶ M.group)) (S : M.chart → PointFn M.X)

/-- The signed divisor condition on the native half-ideal presentation. -/
abbrev HasSignedThetaDivisor : Prop :=
  HasVacuumThetaDivisor (E := P.E n) (M := M) e S

variable {e S}

/-- The divisor comparison on one chart through a point gives both divisibilities on
every chart through that point, by the transition functions of the integral section. -/
theorem HasSignedThetaDivisor.onChart
    (hdiv : HasSignedThetaDivisor (P := P) (n := n) (M := M) e S)
    (he : ∀ z, HolomorphicAt (fun w ↦ (e w).left) z) (hS : M.line.IsSection S)
    {z : InfinitePlace (P.E n) × Unit → ℂ} {j : M.chart} (hj : LandsIn (e z).left (M.line.opens j)) :
    ∃ a b : (InfinitePlace (P.E n) × Unit → ℂ) → ℂ, AnalyticAt ℂ a z ∧ AnalyticAt ℂ b z ∧
      ∀ᶠ w in 𝓝 z, entireTheta (stdSpace (P.E n) Unit).vacElem w = a w * S j _ (e w).left ∧
        S j _ (e w).left = b w * entireTheta (stdSpace (P.E n) Unit).vacElem w :=
  HasVacuumThetaDivisor.onChart hdiv he hS hj

/-- The signed basis of the fixed physical line on the given exponential, constructed
from the Cartier divisor of its section. The rigidifying scalar uses the integral zero
section and never requires the theta value at the origin to be nonzero. -/
def SignedCharts.ofHalfIdealAppellHumbert
    (he : ∀ z, HolomorphicAt (fun w ↦ (e w).left) z)
    (hper : ∀ l ∈ idealLattice (P.E n) Unit, e (realImage l) = 0)
    (hS : M.line.IsSection S) (hdiv : HasSignedThetaDivisor (P := P) (n := n) (M := M) e S) :
    SignedCharts σ M (P.E n) :=
  SignedCharts.ofVacuumThetaDivisor he hper hS hdiv

/-- The signed charts of the principal section in a specified uniformisation. Its
Cartier divisor and its period lattice are identified on the same complex map. -/
def signedChartsOfMarkedUniformisation
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) (InfinitePlace (P.E n) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit) (hS : M.line.IsSection S)
    (divisor : HasSignedThetaDivisor (P := P) (n := n) (M := M) (markedExpMap u) S) :
    SignedCharts σ M (P.E n) :=
  let h := markedExpMapOfBaseChange_spec (Variety.isGroupBaseChange_counit (complexBase σ) (A := M.group)) u
  SignedCharts.ofHalfIdealAppellHumbert h.1
    (fun l hl ↦ (h.2.1 _).2 (lat ▸ mem_realLattice.2 ⟨l, hl, rfl⟩)) hS divisor

/-- Conversely, the section of any signed chart has the signed vacuum divisor as soon
as its complex section function is nonzero. This uses uniqueness of the signed theta
line; the scalar may depend on the integral choice of section. -/
theorem SignedCharts.hasSignedThetaDivisor (C : SignedCharts σ M (P.E n))
    (hS : M.line.IsSection S) (hne : C.sectionFunction S ≠ 0) :
    HasSignedThetaDivisor (P := P) (n := n) (M := M) C.expMap S := by
  obtain ⟨d, ⟨hd, heq⟩, -⟩ := existsUnique_vacuumScalar_of_isThetaFunction hne
    (C.isThetaFunction hS)
  intro z
  obtain ⟨i, hi⟩ := M.line.exists_landsIn (C.point z)
  refine ⟨i, hi, fun w ↦ C.basis w i / d, fun w ↦ d / C.basis w i,
    (C.analytic z i hi).div_const, analyticAt_const.div (C.analytic z i hi) (C.nonzero z i hi), ?_⟩
  filter_upwards [(C.holomorphic z (hS.1 i) hi).1] with w hw
  have hval := (congrFun heq w).trans (C.sectionFunction_eq hS hw)
  change d * entireTheta (stdSpace (P.E n) Unit).vacElem w = C.basis w i * S i _ (C.point w) at hval
  constructor
  · rw [div_mul_eq_mul_div, eq_div_iff hd, mul_comm]
    exact hval
  · rw [div_mul_eq_mul_div, eq_div_iff (C.nonzero w i hw), mul_comm]
    exact hval.symm

/-- Two signed trivialisations along the same exponential give equal coefficients on
every chart containing the point. The chartwise ratios glue to a holomorphic function
on the compact torus, and the rigidification gives its value at zero. -/
theorem SignedCharts.basis_eq_of_expMap_eq {E : Type} [Field E] [CMType E] [WeilData E]
    (C D : SignedCharts σ M E) (he : C.expMap = D.expMap)
    (z : InfinitePlace E × Unit → ℂ) (i : M.chart) (hi : LandsIn (C.point z) (M.line.opens i)) :
    C.basis z i = D.basis z i := by
  classical
  have hp (w : InfinitePlace E × Unit → ℂ) : D.point w = C.point w := by
    simp only [SignedCharts.point, he]
  have lands {w j} (hw : LandsIn (C.point w) (M.line.opens j)) :
      LandsIn (D.point w) (M.line.opens j) := hp w ▸ hw
  choose J hJ using fun w ↦ M.line.exists_landsIn (C.point w)
  let G (w : InfinitePlace E × Unit → ℂ) := C.basis w (J w) / D.basis w (J w)
  have hG (w : InfinitePlace E × Unit → ℂ) (j : M.chart) (hj : LandsIn (C.point w) (M.line.opens j)) :
      G w = C.basis w j / D.basis w j := by
    have hw := hJ w
    have hw' : LandsIn (D.point w) (M.line.opens (J w)) := hp w ▸ hw
    have hj' : LandsIn (D.point w) (M.line.opens j) := hp w ▸ hj
    have hc := C.transition w (J w) j hw hj
    have hd := D.transition w (J w) j hw' hj'
    change D.basis w (J w) * M.line.transition (J w) j _ (D.point w) = D.basis w j at hd
    rw [hp] at hd
    apply (div_eq_div_iff (D.nonzero _ _ hw') (D.nonzero _ _ hj')).2
    rw [← hc, ← hd]
    ring
  have hθ : G ∈ RealComplexForm.thetaSpace (L := realLattice E Unit) 1 0 := by
    constructor
    · intro w
      have hw := hJ w
      have hd := (C.analytic w _ hw).div (D.analytic w _ (lands hw)) (D.nonzero w _ (lands hw))
      exact hd.differentiableAt.congr_of_eventuallyEq
        ((C.holomorphic w (PointFn.isRegularOn_ofSection 0) hw).1.mono fun x hx ↦ hG x (J w) hx)
    · intro v hv w
      obtain ⟨l, hl, rfl⟩ := mem_realLattice.mp hv
      have hw := hJ w
      have per : C.point (w + realImage l) = C.point w := by simp [SignedCharts.point, C.period l hl]
      have hm : ahMultiplier l w ≠ 0 :=
        mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _)
      simpa using
        (calc G (w + realImage l) = _ := hG _ (J w) (per ▸ hw)
              _ = G w := by
                rw [C.automorphy l hl w (J w) hw, D.automorphy l hl w (J w) (lands hw)]
                exact mul_div_mul_left _ _ hm)
  have hdata : IsAppellHumbert (L := realLattice E Unit) 0 1 := by simp [isAppellHumbert_iff]
  have hconst : G z = G 0 := by simpa using hdata.apply_smul_of_nonpos hθ z (by simp) 1
  obtain ⟨j, hj⟩ := (M.line.pull M.origin).exists_landsIn (complexBase σ)
  have h0 : C.point 0 = complexBase σ ≫ M.origin := by
    let π : Over.mk (complexBase σ) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase σ)
    change (C.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
    rw [map_zero, comp_zero]
  have hj0 : LandsIn (C.point 0) (M.line.opens j) := h0 ▸ landsIn_preimage.mp hj
  have h0basis := mul_right_cancel₀ (M.rigidified.2 j _ _ hj).ne_zero
    ((C.rigidified j hj).trans (D.rigidified j hj).symm)
  have hone : G 0 = 1 := by rw [hG 0 j hj0, h0basis, div_self (D.nonzero 0 j (lands hj0))]
  exact (div_eq_one_iff_eq (D.nonzero _ _ (lands hi))).1 ((hG z i hi).symm.trans (hconst.trans hone))

/-- The section function used in the endpoint height bound is independent of the
construction of the rigidified signed chart along a fixed marked exponential. -/
theorem SignedCharts.sectionFunction_eq_of_expMap_eq {E : Type} [Field E] [CMType E] [WeilData E]
    (C D : SignedCharts σ M E) (he : C.expMap = D.expMap) (hS : M.line.IsSection S) :
    C.sectionFunction S = D.sectionFunction S := by
  funext z
  obtain ⟨i, hi⟩ := M.line.exists_landsIn (C.point z)
  have hp : C.point z = D.point z := by simp only [SignedCharts.point, he]
  have hi' : LandsIn (D.point z) (M.line.opens i) := hp ▸ hi
  rw [C.sectionFunction_eq hS hi, D.sectionFunction_eq hS hi', C.basis_eq_of_expMap_eq D he z i hi, hp]

end ERH.VacuumDescent.CubicalFibreModel
