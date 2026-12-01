import New.Derivatives.Vacuum.ProjectiveSignedThetaDivisor
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Descent of a power frame on the marked universal cover

A projective presentation of one positive power with the marked Riemann form
determines the signed frame of the trace-one graph line. The cubical comparison
is evaluated at z/d on the fixed universal cover. Lifting one holomorphic unit
through the exponential recovers the given projective power on every chart.
On the Poincaré graph the constants for the two translations cancel. The
physical section and the marked exponential occur in the final divisor and
integrality statements.
-/

noncomputable section

open Set Filter Topology Complex
open CategoryTheory AlgebraicGeometry New

namespace ERH.VacuumDescent.CubicalFibreModel

variable {V : Type} [FinComplexSpace V]

/-- A holomorphic unit on the universal cover has a holomorphic root taking any
specified compatible value at the origin. The lift of its logarithm is globally
single valued; around each point the principal logarithm computes its increment. -/
theorem exists_analytic_power_root {f : V → ℂ} (hf : ∀ z, AnalyticAt ℂ f z)
    (hu : ∀ z, f z ≠ 0) {n : ℕ} (hn : n ≠ 0) {a : ℂ} (ha : a ^ n = f 0) :
    ∃ h : V → ℂ, (∀ z, AnalyticAt ℂ h z) ∧ (∀ z, h z ≠ 0) ∧ h 0 = a ∧
      ∀ z, h z ^ n = f z := by
  let g : C(V, ℂ) := ⟨f, continuous_iff_continuousAt.mpr fun z ↦ (hf z).continuousAt⟩
  obtain ⟨L, ⟨_, hL⟩, _⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    g (a₀ := 0) (exp_log (hu 0)) (fun z ↦ hu z)
  have expL (z : V) : exp (L z) = f z := congrFun hL z
  have hol (z : V) : AnalyticAt ℂ L z := by
    have hlog := ((hf z).div_const (c := f z)).clog (by simp [div_self (hu z)])
    apply (hlog.add (analyticAt_const (v := L z))).congr
    have hlim : Tendsto (fun w ↦ (L w - L z).im) (𝓝 z) (𝓝 0) := by
      have hc : Continuous (fun w : V ↦ (L w - L z).im) := by fun_prop
      simpa only [sub_self, zero_im] using hc.tendsto z
    filter_upwards [hlim (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)] with w hw
    change log (f w / f z) + L z = L w
    rw [← expL, ← expL, ← exp_sub, log_exp hw.1 hw.2.le]
    exact sub_add_cancel _ _
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have ha' : a ≠ 0 := fun h ↦ hu 0 (by simpa [h, zero_pow hn] using ha.symm)
  refine ⟨fun z ↦ a * exp ((L z - L 0) / n), fun z ↦ analyticAt_const.mul
    (((hol z).sub analyticAt_const).div_const.cexp), fun z ↦ mul_ne_zero ha' (exp_ne_zero _), by simp, ?_⟩
  intro z
  rw [mul_pow, ← exp_nat_mul, mul_div_cancel₀ _ hnC, exp_sub, expL, expL, ha]
  exact mul_div_cancel₀ _ (hu 0)


variable {Y : Scheme.{0}} {I : Type} (L : LineBundle Y I)
    (t : V → (Spec (CommRingCat.of ℂ) ⟶ Y))

/-- An analytic frame for a tensor power, expressed on the original cover by
restricting the tensor-product cover to its diagonal charts. No period
character is part of this definition. -/
structure AnalyticPowerFrame (n : ℕ) where
  value : V → I → ℂ
  unit : ∀ z i, LandsIn (t z) (L.opens i) → value z i ≠ 0
  analytic : ∀ z i, LandsIn (t z) (L.opens i) → AnalyticAt ℂ (value · i) z
  changeChart : ∀ z i j, LandsIn (t z) (L.opens i) → LandsIn (t z) (L.opens j) →
    value z i * L.transition i j _ (t z) ^ n = value z j

variable {L t}

namespace AnalyticPowerFrame

/-- The ratio of two analytic frames on the same power is one holomorphic unit
on the cover. Its value at a point can be computed in any occupied chart. -/
theorem exists_ratio {n : ℕ} (A B : AnalyticPowerFrame L t n)
    (ht : ∀ z, HolomorphicAt t z) :
    ∃ u : V → ℂ, (∀ z, AnalyticAt ℂ u z) ∧ (∀ z, u z ≠ 0) ∧
      ∀ z i, LandsIn (t z) (L.opens i) → u z * B.value z i = A.value z i := by
  classical
  choose i hi using fun z ↦ L.exists_landsIn (t z)
  let u (z : V) := A.value z (i z) / B.value z (i z)
  have compare (z : V) (j : I) (hj : LandsIn (t z) (L.opens j)) :
      u z = A.value z j / B.value z j := by
    apply (div_eq_div_iff (B.unit z _ (hi z)) (B.unit z _ hj)).2
    rw [← B.changeChart z _ _ (hi z) hj, ← A.changeChart z _ _ (hi z) hj]
    ring
  refine ⟨u, ?_, fun z ↦ div_ne_zero (A.unit z _ (hi z)) (B.unit z _ (hi z)), ?_⟩
  · intro z
    have near := (ht z (L.regular (i z) (i z))
      (landsIn_inf.mpr ⟨hi z, hi z⟩)).1
    apply ((A.analytic z _ (hi z)).div (B.analytic z _ (hi z)) (B.unit z _ (hi z))).congr
    exact near.mono fun w hw ↦ (compare w (i z) (landsIn_inf.mp hw).1).symm
  · intro z j hj
    rw [compare z j hj, div_mul_cancel₀ _ (B.unit z j hj)]

/-- Tensor a frame with itself, keeping the physical chart cover. -/
def pow {n m : ℕ} (A : AnalyticPowerFrame L t n) (d : ℕ) (hm : n * d = m) :
    AnalyticPowerFrame L t m where
  value z i := A.value z i ^ d
  unit z i hi := pow_ne_zero _ (A.unit z i hi)
  analytic z i hi := (A.analytic z i hi).pow d
  changeChart z i j hi hj := by
    rw [← hm, pow_mul, ← mul_pow, A.changeChart z i j hi hj]

/-- Starting with an analytic frame, lift the specified projective power frame
itself. The corrected frame has exactly that tensor power on every chart. -/
theorem exists_power_lift (B : AnalyticPowerFrame L t 1) {d : ℕ} (hd : d ≠ 0)
    (A : AnalyticPowerFrame L t d) (ht : ∀ z, HolomorphicAt t z) :
    ∃ C : AnalyticPowerFrame L t 1, ∀ z i, LandsIn (t z) (L.opens i) →
      C.value z i ^ d = A.value z i := by
  let Bpow := B.pow d (Nat.one_mul d)
  have hBpow (z : V) (i : I) : Bpow.value z i = B.value z i ^ d := rfl
  obtain ⟨u, h_an, h_unit, hu⟩ := A.exists_ratio Bpow ht
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (u 0) (Nat.pos_of_ne_zero hd)
  obtain ⟨r, hr, hr_unit, _, hpow⟩ := exists_analytic_power_root h_an h_unit hd ha
  refine ⟨⟨fun z i ↦ r z * B.value z i, fun z i hi ↦ mul_ne_zero (hr_unit z) (B.unit z i hi),
    fun z i hi ↦ (hr z).mul (B.analytic z i hi),
    fun z i j hi hj ↦ by rw [mul_assoc, B.changeChart z i j hi hj]⟩, ?_⟩
  intro z i hi
  change (r z * B.value z i) ^ d = _
  rw [mul_pow, hpow, ← hBpow, hu z i hi]

/-- Evaluate an algebraic isomorphism of tensor powers in an analytic source
frame. Equality in the Picard group supplies the regular isomorphism on the
given scheme. Its cocycle makes the local definition independent of the source
chart, including where projective coordinates vanish. -/
theorem exists_transport {J : Type} {N : LineBundle Y J} {m n : ℕ}
    (B : AnalyticPowerFrame N t m) (hclass : m • N.picClass = n • L.picClass)
    (ht : ∀ z, HolomorphicAt t z) :
    ∃ A : AnalyticPowerFrame L t n,
      ∃ w : ((Fin m → J) × (Fin n → I)) → PointFn Y,
        ((N.pow m).mul (L.pow n).inv).IsFrame w ∧
        ∀ z i j, LandsIn (t z) (N.opens i) → LandsIn (t z) (L.opens j) →
          A.value z j = B.value z i * w (fun _ ↦ i, fun _ ↦ j) _ (t z) := by
  classical
  obtain ⟨w, hw⟩ := LineBundle.picClass_eq_iff.mp (show (N.pow m).picClass = (L.pow n).picClass by
    simpa only [LineBundle.picClass_pow] using hclass)
  have lands {z : V} {i : J} {j : I} (hi : LandsIn (t z) (N.opens i))
      (hj : LandsIn (t z) (L.opens j)) :
      LandsIn (t z) (((N.pow m).mul (L.pow n).inv).opens (fun _ ↦ i, fun _ ↦ j)) :=
    landsIn_inf.mpr ⟨(landsIn_iInf _).2 fun _ ↦ hi, (landsIn_iInf _).2 fun _ ↦ hj⟩
  let val (z : V) (i : J) (j : I) := B.value z i * w (fun _ ↦ i, fun _ ↦ j) _ (t z)
  have changeVal {z : V} {i i' : J} {j j' : I} (hi : LandsIn (t z) (N.opens i))
      (hi' : LandsIn (t z) (N.opens i')) (hj : LandsIn (t z) (L.opens j))
      (hj' : LandsIn (t z) (L.opens j')) :
      val z i j * L.transition j j' _ (t z) ^ n = val z i' j' := by
    have iso := hw.1.2 _ _ _ _ (lands hi' hj') (lands hi hj)
    simp only [LineBundle.mul_transition, LineBundle.inv_transition, LineBundle.pow,
      LineBundle.pi_transition, Pi.mul_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at iso
    simp only [Pi.pow_apply] at iso
    dsimp only [val]
    rw [iso, ← B.changeChart z i i' hi hi']
    have crossN := congrArg (· ^ m) (N.transition_mul_transition hi hi')
    simp only [mul_pow, one_pow] at crossN
    linear_combination -B.value z i * w (fun _ ↦ i, fun _ ↦ j) _ (t z) *
      L.transition j j' _ (t z) ^ n * crossN
  choose k hk using fun z ↦ N.exists_landsIn (t z)
  have val_eq {z : V} {i : J} {j : I} (hi : LandsIn (t z) (N.opens i))
      (hj : LandsIn (t z) (L.opens j)) : val z (k z) j = val z i j := by
    simpa [L.transition_self j _ _ hj] using changeVal (hk z) hi hj hj
  let A : AnalyticPowerFrame L t n :=
    { value := fun z j ↦ val z (k z) j
      unit := fun z j hj ↦ mul_ne_zero (B.unit z _ (hk z)) (hw.2 _ _ _ (lands (hk z) hj)).ne_zero
      analytic := fun z j hj ↦ by
        have a := ht z (hw.1.1 _) (lands (hk z) hj)
        have nearN := (ht z (PointFn.isRegularOn_ofSection 0) (hk z)).1
        have nearL := (ht z (PointFn.isRegularOn_ofSection 0) hj).1
        apply ((B.analytic z _ (hk z)).mul a.2).congr
        filter_upwards [nearN, nearL] with z' hi' hj'
        exact (val_eq hi' hj').symm
      changeChart := fun z i j hi hj ↦ changeVal (hk z) (hk z) hi hj }
  exact ⟨A, w, hw, fun _ _ _ hi hj ↦ val_eq hi hj⟩

/-- Tensor product and dual of analytic frames in the algebraic chart cover. -/
def tensor {J : Type} {N : LineBundle Y J} (C : AnalyticPowerFrame L t 1)
    (D : AnalyticPowerFrame N t 1) : AnalyticPowerFrame (L.mul N) t 1 where
  value z i := C.value z i.1 * D.value z i.2
  unit z i hi := mul_ne_zero (C.unit z _ (landsIn_inf.mp hi).1) (D.unit z _ (landsIn_inf.mp hi).2)
  analytic z i hi := (C.analytic z _ (landsIn_inf.mp hi).1).mul (D.analytic z _ (landsIn_inf.mp hi).2)
  changeChart z i j hi hj := by
    have hC := C.changeChart z _ _ (landsIn_inf.mp hi).1 (landsIn_inf.mp hj).1
    have hD := D.changeChart z _ _ (landsIn_inf.mp hi).2 (landsIn_inf.mp hj).2
    simpa [LineBundle.mul_transition, Pi.mul_apply, mul_mul_mul_comm] using congrArg₂ (· * ·) hC hD

/-- The dual frame has the reciprocal coefficient on each occupied chart. -/
def dual (C : AnalyticPowerFrame L t 1) : AnalyticPowerFrame L.inv t 1 where
  value z i := (C.value z i)⁻¹
  unit z i hi := inv_ne_zero (C.unit z i hi)
  analytic z i hi := (C.analytic z i hi).inv (C.unit z i hi)
  changeChart z i j hi hj := by
    have hc := C.changeChart z j i hj hi
    simp only [pow_one] at hc ⊢
    change (C.value z i)⁻¹ * L.transition j i _ (t z) = (C.value z j)⁻¹
    rw [← hc]
    have h₀ := (L.isUnit_transition hj hi).ne_zero
    simp [mul_inv_rev, h₀, mul_comm]

/-- Evaluate the chosen frame at a linear lift of a morphism of the scheme. -/
def pullLinear (C : AnalyticPowerFrame L t 1) (b : Y ⟶ Y) (g : V →L[ℂ] V)
    (hg : ∀ z, t (g z) = t z ≫ b) : AnalyticPowerFrame (L.pull b) t 1 where
  value z i := C.value (g z) i
  unit z i hi := C.unit _ _ ((hg z).symm ▸ landsIn_preimage.mp hi)
  analytic z i hi := (C.analytic _ _ ((hg z).symm ▸ landsIn_preimage.mp hi)).comp (g.analyticAt z)
  changeChart z i j hi hj := by
    simpa only [LineBundle.pull_transition, PointFn.pull, ← hg] using
      C.changeChart (g z) i j ((hg z).symm ▸ landsIn_preimage.mp hi)
        ((hg z).symm ▸ landsIn_preimage.mp hj)

end AnalyticPowerFrame


/-- Moret-Bailly, *Pinceaux de variétés abéliennes*, I, Prop. 5.5, specialized
to a rigidified symmetric line, gives the comparison [d]^*L ≅ L^(d²).
Evaluating this comparison at z/d constructs an initial frame on the given
exponential. Correcting it by an entire unit recovers the prescribed power
frame exactly. This works for even d as well. -/
theorem exists_cubical_power_lift (ht : ∀ z, HolomorphicAt t z)
    {d : ℕ} (hd : d ≠ 0) (m : Y ⟶ Y) (mult : ∀ z, t z ≫ m = t (d • z))
    (cube : (L.pull m).picClass = (d * d) • L.picClass) (A : AnalyticPowerFrame L t d) :
    ∃ C : AnalyticPowerFrame L t 1, ∀ z i, LandsIn (t z) (L.opens i) →
      C.value z i ^ d = A.value z i := by
  have hc : (d * d) • L.picClass = 1 • (L.pull m).picClass := by rw [one_nsmul, cube]
  obtain ⟨F, _, _, _⟩ := (A.pow d rfl).exists_transport hc ht
  let q (z : V) := (d : ℂ)⁻¹ • z
  have hq (z : V) : d • q z = z := by
    simp [q, ← Nat.cast_smul_eq_nsmul ℂ d, smul_smul, hd]
  have point (z : V) : t (q z) ≫ m = t z := (mult (q z)).trans (congrArg t (hq z))
  have lands {z : V} {i : I} (hi : LandsIn (t z) (L.opens i)) :
      LandsIn (t (q z)) ((L.pull m).opens i) :=
    landsIn_preimage.mpr ((point z).symm ▸ hi)
  let C : AnalyticPowerFrame L t 1 :=
    { value := fun z i ↦ F.value (q z) i
      unit := fun z i hi ↦ F.unit (q z) i (lands hi)
      analytic := fun z i hi ↦ (F.analytic (q z) i (lands hi)).comp
        ((analyticAt_const (v := (d : ℂ)⁻¹)).smul (analyticAt_id (𝕜 := ℂ) (z := z)))
      changeChart := fun z i j hi hj ↦ by
        simpa only [LineBundle.pull_transition, PointFn.pull, point] using
          F.changeChart (q z) i j (lands hi) (lands hj) }
  exact C.exists_power_lift hd A ht

/-- Homogeneous theta coordinates give a frame on each occupied chart. -/
def analyticFrameOfThetaCoords {J : Type} {N : LineBundle Y J} {Λ : Submodule ℤ V}
    {T : RealComplexForm V} {χ : V → ℂ} {a : V → J → ℂ}
    (A : HasThetaCoords Λ t N T χ a) : AnalyticPowerFrame N t 1 where
  value := a
  unit z i hi := ((A.hasFieldCoords z i).1.mp hi).ne_zero
  analytic z i _ := analyticAt_of_eventually_differentiableAt (.of_forall (A.mem_thetaSpace i).1) (p := z)
  changeChart z i j hi _ := by
    have h := (A.hasFieldCoords z i).2 j ((A.hasFieldCoords z i).1.mp hi)
    have hn := ((A.hasFieldCoords z i).1.mp hi).ne_zero
    simp [h, field]

/-- A period of a power frame lifts up to one root of unity, independent of the
point and the chart. This is the finite-character ambiguity before selecting
the trace-one graph. -/
theorem AnalyticPowerFrame.period_of_power (C : AnalyticPowerFrame L t 1) {d : ℕ}
    (hd : d ≠ 0) {v : V} (ht : ∀ z, HolomorphicAt t z) (hp : ∀ z, t (z + v) = t z)
    {a : V → ℂ} (ha : ∀ z, AnalyticAt ℂ a z) (ha' : ∀ z, a z ≠ 0)
    (h : ∀ z i, LandsIn (t z) (L.opens i) → C.value (z + v) i ^ d = (a z * C.value z i) ^ d) :
    ∃ ε : ℂ, ε ^ d = 1 ∧ ∀ z i, LandsIn (t z) (L.opens i) →
      C.value (z + v) i = ε * (a z * C.value z i) := by
  let A : AnalyticPowerFrame L t 1 :=
    { value := fun z i ↦ C.value (z + v) i
      unit := fun z i hi ↦ C.unit _ _ ((hp z).symm ▸ hi)
      analytic := fun z i hi ↦ (C.analytic _ _ ((hp z).symm ▸ hi)).comp
        ((analyticAt_id (𝕜 := ℂ) (z := z)).add (analyticAt_const (v := v)))
      changeChart := fun z i j hi hj ↦ by
        simpa only [hp] using C.changeChart (z + v) i j ((hp z).symm ▸ hi) ((hp z).symm ▸ hj) }
  let B : AnalyticPowerFrame L t 1 :=
    { value := fun z i ↦ a z * C.value z i
      unit := fun z i hi ↦ mul_ne_zero (ha' z) (C.unit z i hi)
      analytic := fun z i hi ↦ (ha z).mul (C.analytic z i hi)
      changeChart := fun z i j hi hj ↦ by rw [mul_assoc, C.changeChart z i j hi hj] }
  obtain ⟨u, hu, _, eqn⟩ := A.exists_ratio B ht
  have root (z : V) : u z ^ d = 1 := by
    obtain ⟨i, hi⟩ := L.exists_landsIn (t z)
    have e := h z i hi
    change A.value z i ^ d = B.value z i ^ d at e
    rw [← eqn z i hi, mul_pow] at e
    exact (mul_eq_right₀ (pow_ne_zero d (B.unit z i hi))).mp e
  have bound : Bornology.IsBounded (Set.range u) := by
    apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hd).mp
      (by rw [← norm_pow, root, norm_one]))
  refine ⟨u 0, root 0, fun z i hi ↦ ?_⟩
  have e := eqn z i hi
  rw [(show Differentiable ℂ u from fun x ↦ (hu x).differentiableAt).apply_eq_apply_of_bounded bound z 0] at e
  exact e.symm


open New.ThetaTori

/-- The normalized Poincaré graph has the signed multiplier regardless of the
constants in the period law of the initial line. Translation of the numerator
first by l and then by βl cancels both constants with the denominator. -/
theorem exists_traceOne_graph_frame {J : Type} {M : LineBundle Y J} {Λ : Submodule ℤ V} (H : RealComplexForm V)
    {χ : V → ℂ} (hH : IsAppellHumbert (L := Λ) H χ) (β : V →L[ℂ] V)
    (hβ : ∀ l ∈ Λ, β l ∈ Λ)
    (adj : ∀ l z, H (β l) z + H l (β z) = H l z)
    (b c : Y ⟶ Y) (hb : ∀ z, t (β z) = t z ≫ b)
    (hc : ∀ z, t (z + β z) = t z ≫ c)
    (pic : M.picClass + L.picClass + L.picClass.pull b = L.picClass.pull c)
    (ht : ∀ z, HolomorphicAt t z) (hp : ∀ l ∈ Λ, ∀ z, t (z + l) = t z)
    (C : AnalyticPowerFrame L t 1)
    (period : ∀ l ∈ Λ, ∃ a : ℂ, a ≠ 0 ∧ ∀ z i, LandsIn (t z) (L.opens i) →
      C.value (z + l) i = a * exp (H l z) * C.value z i) :
    ∃ D : AnalyticPowerFrame M t 1, ∀ l ∈ Λ, ∀ z i, LandsIn (t z) (M.opens i) →
      D.value (z + l) i = canonicalMultiplier H β l * exp (H l z + H l l / 2) * D.value z i := by
  let N := (L.pull c).mul (L.mul (L.pull b)).inv
  let G : AnalyticPowerFrame N t 1 :=
    (C.pullLinear c (1 + β) hc).tensor ((C.tensor (C.pullLinear b β hb)).dual)
  have cls : 1 • N.picClass = 1 • M.picClass := by
    change 1 • (L.picClass.pull c + -(L.picClass + L.picClass.pull b)) = _
    rw [← pic, one_nsmul, one_nsmul]
    abel
  obtain ⟨D, w, _, hw⟩ := G.exists_transport cls ht
  refine ⟨D, fun l hl z i hi ↦ ?_⟩
  obtain ⟨a, ha, ea⟩ := period l hl
  obtain ⟨a', ha', ea'⟩ := period (β l) (hβ l hl)
  obtain ⟨j, hj⟩ := N.exists_landsIn (t z)
  have hjc : LandsIn (t (z + β z)) (L.opens j.1) :=
    (hc z).symm ▸ landsIn_preimage.mp (landsIn_inf.mp hj).1
  have hjz : LandsIn (t z) (L.opens j.2.1) := (landsIn_inf.mp (landsIn_inf.mp hj).2).1
  have hjb : LandsIn (t (β z)) (L.opens j.2.2) :=
    (hb z).symm ▸ landsIn_preimage.mp (landsIn_inf.mp (landsIn_inf.mp hj).2).2
  have phase : exp (H (β l) ((z + β z) + l)) * exp (H l (z + β z)) =
      canonicalMultiplier H β l * exp (H l z + H l l / 2) *
        exp (H l z) * exp (H (β l) (β z)) := by
    simp only [canonicalMultiplier, ← exp_add, map_add]
    congr 1
    linear_combination adj l z + (adj l l + hH.sub_eq_riemannForm (β l) l) / 2
  have trans : G.value (z + l) j =
      canonicalMultiplier H β l * exp (H l z + H l l / 2) * G.value z j := by
    change C.value ((z + l) + β (z + l)) j.1 * (C.value (z + l) j.2.1 * C.value (β (z + l)) j.2.2)⁻¹ =
      _ * (C.value (z + β z) j.1 * (C.value z j.2.1 * C.value (β z) j.2.2)⁻¹)
    have addβ : (z + l) + β (z + l) = ((z + β z) + l) + β l := by rw [map_add]; abel
    rw [addβ, ea' _ _ ((hp l hl _).symm ▸ hjc), ea _ _ hjc, ea z _ hjz, map_add β z l, ea' _ _ hjb]
    field_simp [ha, ha', exp_ne_zero, C.unit z _ hjz, C.unit (β z) _ hjb]
    rw [show H l z + H l l / 2 = (H l z * 2 + H l l) / 2 by ring] at phase
    linear_combination C.value (z + β z) j.1 * phase
  have hw' := hw (z+l) j i ((hp l hl z).symm ▸ hj) ((hp l hl z).symm ▸ hi)
  rw [hw', hp l hl z, trans, hw z j i hj hi, mul_assoc]


open NumberField New.Space
variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- A single marked projective power suffices for the signed half-ideal frame
of the trace-one graph line. The proof uses the cube on that line; the degree
of the available projective realization may be even. -/
theorem exists_signed_frame_of_one_power {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A]
    {I : Type} (L : LineBundle A.left I)
    (u : Uniformisation A (InfinitePlace E × Unit → ℂ)) (lat : u.lattice = realLattice E Unit)
    (par : Pic.ParallelogramLaw (A := A) L.picClass)
    (law : HasTraceOnePicardLaw L (atGeneric (O := ℂ) u.expMap)) {d : ℕ} (hd : d ≠ 0)
    (proj : HasPolarizedProjectivePower (E := E) L (atGeneric (O := ℂ) u.expMap) d) :
    ∃ C : AnalyticPowerFrame L (atGeneric (O := ℂ) u.expMap) 1,
      ∀ γ ∈ idealLattice E Unit, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (L.opens i) →
        C.value (z + realImage γ) i = ahMultiplier γ z * C.value z i := by
  let t := atGeneric (O := ℂ) u.expMap
  let H := fockForm (InfinitePlace E × Unit)
  let β := cmActionFock E Unit (traceOneStarInt E)
  let χ := canonicalMultiplier H β
  have hp : ∀ l ∈ realLattice E Unit, ∀ z, t (z + l) = t z := lat ▸ u.atGeneric_add_of_mem
  have herm := isHermitianAction_realLattice E Unit
  have hχ : IsAppellHumbert (L := realLattice E Unit) H χ := herm.isAppellHumbert
  obtain ⟨J, N, a, T, α, hn, ⟨h⟩, hR⟩ := proj
  have hr : T.riemannForm = (d • H).riemannForm := by rw [map_nsmul]; exact hR
  have hc : ∀ l ∈ realLattice E Unit, α l = (χ ^ d) l :=
    law.multiplier u.holomorphicAt hp hn h hR
  let a' z i := exp (((d • H) z z - T z z) / 2) * a z i
  have h' : HasThetaCoords (realLattice E Unit) t N (d • H) (χ ^ d) a' :=
    ⟨h.isLinearSystem, hχ.nsmul d, fun i ↦ h.isAppellHumbert.exp_mul_mem_thetaSpace
      (hχ.nsmul d) hr hc (h.mem_thetaSpace i), fun z ↦ (h.hasFieldCoords z).smul (exp_ne_zero _).isUnit⟩
  have hn' : 1 • N.picClass = d • L.picClass := by simpa using hn
  obtain ⟨P, w, _, hw⟩ := (analyticFrameOfThetaCoords h').exists_transport hn' u.holomorphicAt
  have mult (z) : t z ≫ (d • 𝟙 A).left = t (d • z) := by
    change (u.expMap z ≫ (d • 𝟙 A)).left = (u.expMap (d • z)).left
    simp only [comp_nsmul, Category.comp_id, map_nsmul]
  have cube : (L.pull (d • 𝟙 A).left).picClass = (d * d) • L.picClass := by
    simpa [Pic.pull_picClass, pow_two] using (Variety.pull_nsmul_eq_sq_smul par d)
  obtain ⟨F, hF⟩ := exists_cubical_power_lift u.holomorphicAt hd _ mult cube P
  obtain ⟨b, c, hb, hsum, pic⟩ := law
  have adj (v z) : H (β v) z + H v (β z) = H v z := by
    have e := herm.adjoint (traceOneStarInt E) v z
    change H (β v) z = H v (cmActionFock E Unit (star (traceOneStarInt E)) z) at e
    rw [star_traceOneStarInt, map_sub, map_one] at e
    change H (β v) z = H v (z - β z) at e
    rw [e, map_sub]
    abel
  obtain ⟨C, hC⟩ := exists_traceOne_graph_frame H hχ β (herm.map_mem _) adj b c hb hsum pic
    u.holomorphicAt hp F (by
      intro l hl
      let m (z : InfinitePlace E × Unit → ℂ) := χ l * exp (H l z + H l l / 2)
      have hm (z) : AnalyticAt ℂ m z :=
        analyticAt_const.mul (((H l).analyticAt z).add analyticAt_const).cexp
      have hm' (z) : m z ≠ 0 := mul_ne_zero (hχ.ne_zero hl) (exp_ne_zero _)
      obtain ⟨ε, hε, htrans⟩ := F.period_of_power hd u.holomorphicAt (hp l hl) hm hm' (by
        intro z i hi
        obtain ⟨j, hj⟩ := N.exists_landsIn (t z)
        have atz := hw z j i hj hi
        have next := hw (z+l) j i ((hp l hl z).symm ▸ hj) ((hp l hl z).symm ▸ hi)
        rw [hp l hl z] at next
        have hi' : LandsIn (t (z + l)) (L.opens i) := (hp l hl z).symm ▸ hi
        rw [hF _ _ hi', mul_pow, hF z i hi, atz, next]
        change a' (z + l) j * _ = _ * (a' z j * _)
        have shift : a' (z + l) j = (χ ^ d) l *
            exp ((d • H) l z + (d • H) l l / 2) * a' z j := (h'.mem_thetaSpace j).2 l hl z
        rw [shift]
        simp only [m, Pi.pow_apply, mul_pow, ← exp_nat_mul, _root_.smul_apply, nsmul_eq_mul]
        rw [show (d : ℂ) * H l z + d * H l l / 2 = d * (H l z + H l l / 2) by ring]
        ring)
      have hε' : ε ≠ 0 := by rintro rfl; simp [zero_pow hd] at hε
      refine ⟨ε * χ l * exp (H l l / 2), mul_ne_zero (mul_ne_zero hε' (hχ.ne_zero hl)) (exp_ne_zero _), ?_⟩
      intro z i hi
      rw [htrans z i hi]
      simp only [m, exp_add]
      ring)
  refine ⟨C, fun γ hγ z i hi ↦ ?_⟩
  have hb' (v : InfinitePlace E × Unit → ℂ) (x) :
      β v x = starRingEnd ℂ (New.Φ x.1 (WeilData.traceOne : E)) * v x := by
    simp [β, cmActionFock_apply, coe_traceOneStarInt, map_star_complex]
  simpa only [canonicalMultiplier_realImage hb', ahMultiplier, H] using
    hC (realImage γ) (mem_realLattice.mpr ⟨γ, hγ, rfl⟩) z i hi


/-- The normalized trace-one graph inherits the cube law of its polarization.
On each test scheme its eight-term difference is the difference of the
eight-term differences at (β + 1)x, βx and x. -/
theorem traceOneGraphClass_cubeLaw {S : Scheme.{0}} {A : Over S} [AddObj A]
    [ModuleObj (𝓞 E) A] {c : Pic A.left} (cube : c.CubeLaw) :
    (traceOneGraphClass (E := E) (A := A) c).CubeLaw := by
  intro T x y z
  let b := traceOneStarInt E
  have point (v : T ⟶ A) : (traceOneGraphClass (E := E) c).atPoint v =
      c.atPoint ((b + 1) • v) - c.atPoint (b • v) - c.atPoint v + c.atPoint 0 := by
    simp [traceOneGraphClass, Pic.atPoint, Pic.pairing, ← c.pull_comp, ← Over.comp_left,
      comp_add, ModuleObj.comp_smul, add_smul, b]
  simp only [point, smul_add, smul_zero]
  linear_combination (norm := abel) cube ((b + 1) • x) ((b + 1) • y) ((b + 1) • z)
    - cube (b • x) (b • y) (b • z) - cube x y z

variable {K : Type} [Field K] {σ : K →+* ℂ}

/-- The six fields on the integral line, at the specified marked exponential.
Rigidification at zero divides by a chart-independent nonzero scalar. It
uses the integral rigidification even when the section vanishes at zero. -/
theorem exists_signedCharts_of_frame (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) (InfinitePlace E × Unit → ℂ))
    (lat : u.lattice = realLattice E Unit)
    (F : AnalyticPowerFrame (M.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left)
      (atGeneric (O := ℂ) u.expMap) 1)
    (automorphy : ∀ l ∈ idealLattice E Unit, ∀ z i,
      LandsIn (atGeneric (O := ℂ) u.expMap z)
        ((M.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left).opens i) →
        F.value (z + realImage l) i = ahMultiplier l z * F.value z i) :
    ∃ C : SignedCharts σ M E, C.expMap = markedExpMap u ∧
      ∀ (S : M.chart → PointFn M.X), M.line.IsSection S →
        ∀ γ : Unit → E, IsIntegral ℤ (ratShift γ (C.sectionFunction S) 0) := by
  let π := ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left
  let t := atGeneric (O := ℂ) u.expMap
  let e := markedExpMap (M := M) u
  have hbase := Variety.isGroupBaseChange_counit (complexBase σ) (A := M.group) (O := ℤ)
  have he (z) : t z ≫ π = (e z).left := (complexPointEquiv_left (M := M) hbase (u.expMap z)).symm
  have lands {z} {i} (hi : LandsIn (e z).left (M.line.opens i)) :
      LandsIn (t z) ((M.line.pull π).opens i) := landsIn_preimage.mpr ((he z).symm ▸ hi)
  have tr {z} {i j} (hi : LandsIn (e z).left (M.line.opens i)) (hj : LandsIn (e z).left (M.line.opens j)) :
      F.value z i * M.line.transition i j _ (e z).left = F.value z j := by
    simpa only [LineBundle.pull_transition, PointFn.pull, pow_one, ← he] using
      F.changeChart z i j (lands hi) (lands hj)
  have hzero : (e 0).left = complexBase σ ≫ M.origin := by
    let η : Over.mk (complexBase σ) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase σ)
    change (e 0).left = (η ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
    rw [map_zero, comp_zero]
  have atZero {i} (hi : LandsIn (complexBase σ) ((M.line.pull M.origin).opens i)) :
      LandsIn (e 0).left (M.line.opens i) := hzero ▸ landsIn_preimage.mp hi
  obtain ⟨i, hi⟩ := (M.line.pull M.origin).exists_landsIn (complexBase σ)
  let r j := M.rigidification j _ (complexBase σ)
  let α := F.value 0 i * r i
  have hα : α ≠ 0 := mul_ne_zero (F.unit 0 _ (lands (atZero hi))) (M.rigidified.2 i _ _ hi).ne_zero
  have spec := markedExpMapOfBaseChange_spec (M := M) hbase u
  let C : SignedCharts σ M E :=
    { expMap := e
      holomorphic := spec.1
      period := fun l hl ↦ (spec.2.1 _).2 (lat ▸ mem_realLattice.mpr ⟨l, hl, rfl⟩)
      basis := fun z j ↦ F.value z j / α
      nonzero := fun z j hj ↦ div_ne_zero (F.unit z j (lands hj)) hα
      analytic := fun z j hj ↦ (F.analytic z j (lands hj)).div_const
      transition := fun _ _ _ hi hj ↦ by rw [div_mul_eq_mul_div, tr hi hj]
      automorphy := fun l hl z j hj ↦ by rw [automorphy l hl z j (lands hj), mul_div_assoc]
      rigidified := fun j hj ↦ by
        have ht := tr (atZero hi) (atZero hj)
        rw [hzero] at ht
        have hr := M.rigidified.1.2 i j _ _ hi hj
        change r i = M.line.transition i j _ (complexBase σ ≫ M.origin) * r j at hr
        change F.value 0 j / α * r j = 1
        rw [div_mul_eq_mul_div, ← ht, mul_assoc, ← hr]
        exact div_self hα }
  exact ⟨C, rfl, fun _ hS ↦ (C.torsionCharts hS).isIntegral_ratShift hS⟩

/-- A single positive polarized projective power supplies the frame on the physical line. -/
theorem exists_signedCharts_of_one_power (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) (InfinitePlace E × Unit → ℂ))
    (lat : u.lattice = realLattice E Unit) (par : M.line.picClass.ParallelogramLaw)
    (law : HasTraceOnePicardLaw (M.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left)
      (atGeneric (O := ℂ) u.expMap)) {d : ℕ} (hd : d ≠ 0)
    (proj : HasPolarizedProjectivePower (E := E)
      (M.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left)
      (atGeneric (O := ℂ) u.expMap) d) :
    ∃ C : SignedCharts σ M E, C.expMap = markedExpMap u ∧
      ∀ (S : M.chart → PointFn M.X), M.line.IsSection S →
        ∀ γ : Unit → E, IsIntegral ℤ (ratShift γ (C.sectionFunction S) 0) := by
  let π := ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left
  have hbase := Variety.isGroupBaseChange_counit (complexBase σ) (A := M.group) (O := ℤ)
  have hpar : Pic.ParallelogramLaw (A := (Over.pullback (complexBase σ)).obj M.group)
      (M.line.pull π).picClass := by
    intro T x y
    have hpt (v : T ⟶ (Over.pullback (complexBase σ)).obj M.group) :
        Pic.atPoint (A := (Over.pullback (complexBase σ)).obj M.group) (T := T) (M.line.pull π).picClass v =
        Pic.atPoint (A := M.group) (T := (Over.map (complexBase σ)).obj T) M.line.picClass (hbase.pointEquiv v) :=
      hbase.atPoint_picClass_pull v
    simp only [hpt, map_add, map_sub, map_zero]
    exact par (hbase.pointEquiv x) (hbase.pointEquiv y)
  obtain ⟨F, hF⟩ := exists_signed_frame_of_one_power (M.line.pull π) u lat hpar law hd proj
  exact exists_signedCharts_of_frame M u lat F hF

/-- The divisor field of the common physical CM model on its chosen generator. -/
theorem hasSignedThetaDivisor_of_signedCharts [NumberField K] {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ} (D : PrincipalThetaModel K)
    (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj D.group) (InfinitePlace (P.E n) × Unit → ℂ))
    (C : SignedCharts σ (D.model par) (P.E n)) (he : C.expMap = markedExpMap u) :
    HasSignedThetaDivisor (P := P) (n := n) (M := D.model par) (markedExpMap u) D.section := by
  rw [← he]
  apply C.hasSignedThetaDivisor D.isSection
  have surj := (markedExpMapOfBaseChange_spec (M := D.model par)
    (Variety.isGroupBaseChange_counit (complexBase σ) (A := D.group)) u).2.2
  have hs : Function.Surjective C.expMap := he ▸ surj
  obtain ⟨z, i, hi, hval⟩ := D.exists_nonzero_complex_reading C.expMap hs
  intro h
  have hzero : C.sectionFunction D.section z = 0 := congrFun h z
  rw [C.sectionFunction_eq D.isSection hi] at hzero
  exact mul_ne_zero (C.nonzero _ _ hi) hval hzero

/-- The positive-power construction gives the signed divisor of the integral generator. -/
theorem hasSignedThetaDivisor_of_one_power [NumberField K] {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ} (D : PrincipalThetaModel K)
    (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj D.group) (InfinitePlace (P.E n) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit)
    (law : HasTraceOnePicardLaw (D.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app D.group).left)
      (atGeneric (O := ℂ) u.expMap)) {d : ℕ} (hd : d ≠ 0)
    (proj : HasPolarizedProjectivePower (E := P.E n)
      (D.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app D.group).left)
      (atGeneric (O := ℂ) u.expMap) d) :
    HasSignedThetaDivisor (P := P) (n := n) (M := D.model par) (markedExpMap u) D.section := by
  obtain ⟨C, he, _⟩ := exists_signedCharts_of_one_power (D.model par) u lat par law hd proj
  exact hasSignedThetaDivisor_of_signedCharts D par u C he

end ERH.VacuumDescent.CubicalFibreModel
