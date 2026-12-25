module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.LinearMapInc
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.Rep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable (p : ℕ) [Fact p.Prime]
abbrev FpSpace := ℕ →₀ ZMod p
abbrev FpDual := Module.Dual (ZMod p) (FpSpace p)
def e (n : ℕ) : FpSpace p := Finsupp.single n 1
def coordFunctional (n : ℕ) : FpDual p := Finsupp.lapply n
theorem mulIdentity_551 {g h : FpSpace p ≃ₗ[ZMod p] FpSpace p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n)
    (hh : ∀ᶠ n in atTop, h (e p n) = e p n) : ∀ᶠ n in atTop, (g * h) (e p n) = e p n := by
  filter_upwards [hg, hh] with n h₁ h₂
  simp [LinearEquiv.mul_apply, h₁, h₂]
theorem atTopInProof_23 {g : FpSpace p ≃ₗ[ZMod p] FpSpace p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := by
  filter_upwards [hg] with n h₁
  exact g.symm_apply_eq.2 h₁.symm
def eventuallyFixingGL : Subgroup (FpSpace p ≃ₗ[ZMod p] FpSpace p) where
  carrier := {g | ∀ᶠ n in atTop, g (e p n) = e p n}
  mul_mem' := mulIdentity_551 p
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' := atTopInProof_23 p
def IsNonzeroFinitelySupported (φ : FpDual p) : Prop := φ ≠ 0 ∧ ∀ᶠ n in atTop, φ (e p n) = 0
variable {p}
abbrev toLinearMapOnePoint (g : eventuallyFixingGL p) (φ : FpDual p) : FpDual p := φ ∘ₗ g.1.symm.toLinearMap
def pointVector : OnePoint (ZMod p) → FpSpace p
  | OnePoint.infty => e p 1
  | (s : ZMod p) => e p 0 + s • e p 1
def pointCovector : OnePoint (ZMod p) → FpDual p
  | OnePoint.infty => coordFunctional p 0
  | (s : ZMod p) => s • coordFunctional p 0 - coordFunctional p 1

private theorem fEqG_22 {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {f g : FpSpace p →ₗ[ZMod p] M}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

private theorem eventuallyFixingGL.fEqG_22 {g h : eventuallyFixingGL p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective (ArithmeticProofFramework.ResidueGeometry.fEqG_22 H))

private theorem finiteDimensionalZModEq (n : ℕ) (v : FpSpace p) : coordFunctional p n v = v n := rfl

private theorem eventuallyForallGeAtTopEq_2 (g : eventuallyFixingGL p) (φ : FpDual p) (v : FpSpace p) : toLinearMapOnePoint g φ v = φ (g.1.symm v) := rfl

private theorem iffLinearEquivSymmApplyApply {g : eventuallyFixingGL p} {φ ψ : FpDual p} : toLinearMapOnePoint g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v := by
  constructor
  · rintro rfl v
    rw [eventuallyForallGeAtTopEq_2, LinearEquiv.symm_apply_apply]
  · intro h
    refine LinearMap.ext fun v => ?_
    rw [eventuallyForallGeAtTopEq_2, ← h, LinearEquiv.apply_symm_apply]

private theorem linearMapCongrFunEq_7 {g : eventuallyFixingGL p} {φ ψ : FpDual p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    toLinearMapOnePoint g φ = ψ :=
  iffLinearEquivSymmApplyApply.2 (LinearMap.congr_fun (fEqG_22 (f := ψ ∘ₗ g.1.toLinearMap) (g := φ) h))

private theorem mulIdentity_586 (g h : eventuallyFixingGL p) (φ : FpDual p) : toLinearMapOnePoint (g * h) φ = toLinearMapOnePoint g (toLinearMapOnePoint h φ) := rfl

private theorem valueEqZero_426 (v : FpSpace p) : ∀ᶠ n in atTop, v n = 0 := by
  obtain ⟨N, hN⟩ := v.support.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  exact Finsupp.notMem_support_iff.1 fun h => (hN h).not_gt hn

theorem valueNeZero_3 (n : ℕ) : e p n ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
@[simp] theorem finsuppLapplyIdentity_2 (i j : ℕ) : coordFunctional p i (e p j) = if i = j then 1 else 0 := by
  simp [coordFunctional, e, Finsupp.single_apply, eq_comm]
theorem eventuallyGtAtTopMono (n : ℕ) : IsNonzeroFinitelySupported p (coordFunctional p n) := by
  refine ⟨fun h => by simpa using LinearMap.congr_fun h (e p n), ?_⟩
  filter_upwards [eventually_gt_atTop n] with m hm
  simp [hm.ne]
theorem IsNonzeroFinitelySupported.toLinearMapOnePoint {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) (g : eventuallyFixingGL p) : IsNonzeroFinitelySupported p (toLinearMapOnePoint g φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => (iffLinearEquivSymmApplyApply.1 h₀ v).symm), ?_⟩
  filter_upwards [h.2, atTopInProof_23 p g.2] with n h₁ h₂
  rw [eventuallyForallGeAtTopEq_2, show g.1.symm (e p n) = e p n from h₂, h₁]
theorem IsNonzeroFinitelySupported.smul {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) {c : ZMod p} (hc : c ≠ 0) : IsNonzeroFinitelySupported p (c • φ) := by
  refine ⟨smul_ne_zero hc h.1, ?_⟩
  filter_upwards [h.2] with n hn
  rw [LinearMap.smul_apply, hn, _root_.smul_zero]

private def zMod_161 : (Fin 2 → ZMod p) →ₗ[ZMod p] FpSpace p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
private def zMod_188 : FpSpace p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![coordFunctional p 1, coordFunctional p 0]

private theorem zModEqAdd_14 (x : Fin 2 → ZMod p) : zMod_161 x = x 1 • e p 0 + x 0 • e p 1 := rfl

private theorem zModEqX_6 (x : Fin 2 → ZMod p) : zMod_188 (zMod_161 x) = x := by
  ext i
  fin_cases i <;> simp [zMod_188, zModEqAdd_14]

private theorem zModEqZero_12 {n : ℕ} (hn : 2 ≤ n) : zMod_188 (e p n) = 0 := by
  ext i
  fin_cases i <;> simp [zMod_188] <;> omega

private theorem finsuppLapplyEqZero_2 {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ZMod p) : coordFunctional p n (zMod_161 x) = 0 := by
  have h₀ : n ≠ 0 := by omega
  have h₁ : n ≠ 1 := by omega
  simp [zModEqAdd_14, h₀, h₁]

private theorem repIdentity_8 (s : OnePoint (ZMod p)) : pointVector s = zMod_161 (GenFrRootJacData_2.rep s) := by
  induction s using OnePoint.rec
  · change e p 1 = _
    simp [zModEqAdd_14]
  · rename_i s
    change e p 0 + s • e p 1 = _
    simp [zModEqAdd_14]

private theorem dimIdentity_23 (s : OnePoint (ZMod p)) (v : FpSpace p) :
    pointCovector s v = GenFrRootJacData_2.dimInProof_4 (GenFrRootJacData_2.rep s) (zMod_188 v) := by
  induction s using OnePoint.rec
  · change coordFunctional p 0 v = _
    simp [zMod_188, GenFrRootJacData_2.dimInProof_4]
  · rename_i s
    change (s • coordFunctional p 0 - coordFunctional p 1) v = _
    simp [zMod_188, GenFrRootJacData_2.dimInProof_4]

private theorem iffDimIdentityRepIdentity {s t : OnePoint (ZMod p)} : pointCovector s (pointVector t) = 0 ↔ s = t := by
  rw [dimIdentity_23, repIdentity_8, zModEqX_6, GenFrRootJacData_2.dimIff]

private theorem tNeS (s : OnePoint (ZMod p)) : ∃ t, t ≠ s := by
  induction s using OnePoint.rec
  · exact ⟨_, OnePoint.coe_ne_infty 0⟩
  · exact ⟨_, OnePoint.infty_ne_coe _⟩

theorem valueNeZero_5 (s : OnePoint (ZMod p)) : pointVector s ≠ 0 := by
  obtain ⟨t, ht⟩ := tNeS s
  exact fun h => ht (iffDimIdentityRepIdentity.1 (by rw [h, map_zero]))
theorem linearMapZeroApply (s : OnePoint (ZMod p)) : IsNonzeroFinitelySupported p (pointCovector s) := by
  obtain ⟨t, ht⟩ := tNeS s
  refine ⟨fun h => ht (iffDimIdentityRepIdentity.1 (by rw [h, LinearMap.zero_apply])).symm, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp [dimIdentity_23, zModEqZero_12 hn, GenFrRootJacData_2.dimInProof_4]
theorem iffSubgroupZModAtTop {s t : OnePoint (ZMod p)} : pointCovector s (pointVector t) = 0 ↔ s = t := iffDimIdentityRepIdentity
theorem eventuallyFixingGL.finsuppLapplyIdentity_4 (g : eventuallyFixingGL p) : ∀ᶠ n in atTop, toLinearMapOnePoint g (coordFunctional p n) = coordFunctional p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, g.1 (e p i) n = 0 :=
    (Finset.eventually_all _).2 fun i _ => valueEqZero_426 _
  filter_upwards [hsupp, eventually_ge_atTop N] with n hn hNBound_4
  refine linearMapCongrFunEq_7 fun i => ?_
  rcases lt_or_ge i N with hi | hi
  · rw [finiteDimensionalZModEq, hn i (Finset.mem_range.2 hi), finsuppLapplyIdentity_2, ite_eq_right (by omega)]
  · rw [hN i hi]

private theorem eventuallyFixingGL.xIdentity_55 {n : ℕ} (v w : Fin n → FpSpace p) (φ ψ : Fin n → FpDual p)
    (hφ : ∀ i, IsNonzeroFinitelySupported p (φ i)) (hψ : ∀ i, IsNonzeroFinitelySupported p (ψ i))
    (incInProof : ∀ i j, φ i (v j) = if i = j then 1 else 0) (incInProof_3 : ∀ i j, ψ i (w j) = if i = j then 1 else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (incInProof_2 : ∀ i j, ψ i (v j) = 0) :
    ∃ g : eventuallyFixingGL p, ∀ i, g.1 (v i) = w i ∧ ArithmeticProofFramework.ResidueGeometry.toLinearMapOnePoint g (φ i) = ψ i := by
  obtain ⟨g, h₁, h₂, h₃⟩ := GenFrRootJacData_2.xIdentity_55 v w φ ψ incInProof incInProof_3 hφw incInProof_2
  refine ⟨⟨g, ?_⟩, fun i => ⟨h₁ i, LinearMap.ext (h₂ i)⟩⟩
  have := (eventually_all.2 fun i => (hφ i).2).and (eventually_all.2 fun i => (hψ i).2)
  exact this.mono fun m hm => h₃ _ hm.1 hm.2

theorem eventuallyFixingGL.derivationIdentity {n : ℕ} (v : Fin n → FpSpace p) (φ : Fin n → FpDual p) (hφ : ∀ i, IsNonzeroFinitelySupported p (φ i))
    (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : eventuallyFixingGL p, ∀ i : Fin n, g.1 (e p i) = v i ∧ toLinearMapOnePoint g (coordFunctional p i) = φ i := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((eventually_all.2 fun i => (hφ i).2).and
    (eventually_all.2 fun i => valueEqZero_426 (v i))).and (eventually_ge_atTop n))
  have hnN : n ≤ N := (hN N le_rfl).2
  have hfarImpl : ∀ i j : Fin n, coordFunctional p (N + i) (e p (N + j)) = if i = j then 1 else 0 := fun i j => by
    simp [Fin.ext_iff]
  obtain ⟨g₁, hg₁⟩ := eventuallyFixingGL.xIdentity_55 (fun i : Fin n => e p i) (fun i => e p (N + i))
    (fun i => coordFunctional p i) (fun i => coordFunctional p (N + i)) (fun i => eventuallyGtAtTopMono _) (fun i => eventuallyGtAtTopMono _)
    (fun i j => by simp [Fin.ext_iff]) hfarImpl
    (fun i j => by rw [finsuppLapplyIdentity_2, ite_eq_right (by omega)]) (fun i j => by rw [finsuppLapplyIdentity_2, ite_eq_right (by omega)])
  obtain ⟨g₂, hg₂⟩ := eventuallyFixingGL.xIdentity_55 (fun i : Fin n => e p (N + i)) v (fun i => coordFunctional p (N + i)) φ
    (fun i => eventuallyGtAtTopMono _) hφ hfarImpl h (fun i j => (hN _ (Nat.le_add_right N i)).1.2 j)
    (fun i j => (hN _ (Nat.le_add_right N j)).1.1 i)
  refine ⟨g₂ * g₁, fun i => ⟨?_, ?_⟩⟩
  · exact (congrArg g₂.1 (hg₁ i).1).trans (hg₂ i).1
  · rw [mulIdentity_586, (hg₁ i).2, (hg₂ i).2]

private theorem tendstoIdentity_3 (φ : FpDual p) (N : ℕ) : ∃ ψ : FpDual p, (∀ᶠ n in atTop, ψ (e p n) = 0) ∧
    ∀ v : FpSpace p, (∀ n ≥ N, v n = 0) → ψ v = φ v := by
  refine ⟨Finsupp.linearCombination (ZMod p) fun n => if n < N then φ (e p n) else 0, ?_, fun v hvImpl => ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    simp [e, hn.not_gt]
  · have hφ : φ = Finsupp.linearCombination (ZMod p) fun n => φ (e p n) := fEqG_22 fun n => by simp [e]
    rw [hφ, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    rw [ite_eq_left (lt_of_not_ge fun h => Finsupp.mem_support_iff.1 hn (hvImpl n h)), ← hφ]

theorem ringHomEqLamSubmodule {n : ℕ} (v : Fin n → FpSpace p) (hvImpl : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → FpDual p, (∀ i, IsNonzeroFinitelySupported p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := GenFrRootJacData_2.mvPolynomialNeAeval_3 v hvImpl
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i => valueEqZero_426 (v i))
  choose ψ hfin hψ using fun i => tendstoIdentity_3 (φ i) N
  have hSpanGtWithLp : ∀ i j, ψ i (v j) = if i = j then 1 else 0 := fun i j =>
    (hψ i (v j) fun m hm => hN m hm j).trans (hφ i j)
  exact ⟨ψ, fun i => ⟨fun h => by simpa [h] using hSpanGtWithLp i i, hfin i⟩, hSpanGtWithLp⟩
theorem existsSubgroupZModOnePoint {n : ℕ} (φ : Fin n → FpDual p) (hφ : LinearIndependent (ZMod p) φ) :
    ∃ v : Fin n → FpSpace p, ∀ i j, φ i (v j) = if i = j then 1 else 0 := GenFrRootJacData_2.existsHsurjLinearMap φ hφ
theorem eventuallyFixingGL.finsuppLapplyIdentity_6 {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : eventuallyFixingGL p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ toLinearMapOnePoint g (coordFunctional p n) = coordFunctional p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (pointVector c) = r • pointVector (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ toLinearMapOnePoint g (pointCovector c) = r • pointCovector (π c) := by
  obtain ⟨γ, hs, ht, hu⟩ := GenFrRootJacData_2.addEqCoprime h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨ρ, hρ⟩ := GenFrRootJacData_2.incIdentity (zModEqX_6 (p := p))
  let A := Matrix.GeneralLinearGroup.toLin γ |>.toLinearEquiv
  have hA : ∀ v, ρ A v = v + zMod_161 (γ.val.mulVec (zMod_188 v) - zMod_188 v) := hρ A
  have hfix : ∀ n ≥ 2, ρ A (e p n) = e p n := fun n hn => by simp [hA, zModEqZero_12 hn]
  have hpr : ∀ v, zMod_188 (ρ A v) = γ.val.mulVec (zMod_188 v) := fun v => by
    rw [hA, map_add, zModEqX_6, add_sub_cancel]
  refine ⟨⟨ρ A, (eventually_ge_atTop 2).mono hfix⟩, γ, MulAction.toPerm γ, hs, ht, hu, fun c => rfl,
    fun n hn => ⟨hfix n hn, iffLinearEquivSymmApplyApply.2 fun v => ?_⟩, fun c => ?_⟩
  · change coordFunctional p n (ρ A v) = _
    rw [hA, map_add, finsuppLapplyEqZero_2 hn, add_zero]
  obtain ⟨r, hr, hγ⟩ := GenFrRootJacData_2.rNeRep γ c
  have hdetImpl : γ.val.det ≠ 0 := γ.det_ne_zero
  refine ⟨⟨r, hr, ?_⟩, r / γ.val.det, div_ne_zero hr hdetImpl, iffLinearEquivSymmApplyApply.2 fun v => ?_⟩
  · change ρ A (pointVector c) = r • pointVector (γ • c)
    rw [hA, repIdentity_8, repIdentity_8, zModEqX_6, map_sub, add_sub_cancel, hγ, _root_.map_smul]
  · change (r / γ.val.det) * pointCovector (γ • c) (ρ A v) = _
    have := GenFrRootJacData_2.dimEqDet γ.val (GenFrRootJacData_2.rep c) (zMod_188 v)
    rw [hγ, GenFrRootJacData_2.dimIdentity_9] at this
    rw [dimIdentity_23, dimIdentity_23, hpr, div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ hdetImpl]

theorem finsuppDomLCongr_3 (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ eventuallyFixingGL p := by
  filter_upwards [h] with n hn
  simp [e, hn]
def subgroupZMod_18 (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : eventuallyFixingGL p := ⟨_, finsuppDomLCongr_3 σ h⟩
theorem equivEqN (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'
def subgroupZMod_5 (p : ℕ) [Fact p.Prime] (i j : ℕ) : eventuallyFixingGL p := subgroupZMod_18 (Equiv.swap i j) (equivEqN i j)
@[simp] theorem subgroupZMod_9 (σ h n) : (subgroupZMod_18 (p := p) σ h).1 (e p n) = e p (σ n) := by
  simp [subgroupZMod_18, e]
@[simp] theorem subgroupZMod_10 (σ h n) : toLinearMapOnePoint (subgroupZMod_18 (p := p) σ h) (coordFunctional p n) = coordFunctional p (σ n) :=
  linearMapCongrFunEq_7 fun m => by simp

def zMod_14 (ι : ℕ ↪ ℕ) : FpSpace p →ₗ[ZMod p] FpSpace p := Finsupp.lmapDomain _ _ ι
def finsuppLcomapDomain (ι : ℕ ↪ ℕ) (φ : FpDual p) : FpDual p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
def succSuccInjective : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem addIdentity_72 (n : ℕ) : succSuccInjective n = n + 1 := rfl
private def zMod_183 (ι : ℕ ↪ ℕ) : FpSpace p →ₗ[ZMod p] FpSpace p := Finsupp.lcomapDomain ι ι.injective

private theorem zModIdentity_63 (ι : ℕ ↪ ℕ) (v : FpSpace p) (n : ℕ) : zMod_183 ι v n = v (ι n) := rfl

private theorem lamEqT (ι : ℕ ↪ ℕ) (v : FpSpace p) : zMod_183 ι (zMod_14 ι v) = v :=
  Finsupp.ext fun n => Finsupp.mapDomain_apply_of_injective ι.injective v n

private theorem zModEqZero_15 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) : zMod_183 ι (e p n) = 0 :=
  Finsupp.ext fun m => Finsupp.single_eq_of_ne fun hm => h ⟨m, hm⟩

private theorem zModIdentity_162 (ι : ℕ ↪ ℕ) (φ : FpDual p) (v : FpSpace p) : finsuppLcomapDomain ι φ v = φ (zMod_183 ι v) := rfl

private theorem valueEqZero_456 (ι : ℕ ↪ ℕ) (φ : FpDual p) {n : ℕ} (h : n ∉ Set.range ι) : finsuppLcomapDomain ι φ (e p n) = 0 := by
  rw [zModIdentity_162, zModEqZero_15 ι h, map_zero]

private theorem finsuppLapplyEqZero_3 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) (v : FpSpace p) : coordFunctional p n (zMod_14 ι v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v n h

private theorem atTopInProof_29 (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h ⊢
  refine (h.image ι).subset fun n hn => ?_
  obtain ⟨m, rfl⟩ : n ∈ Set.range ι := by_contra fun hr => hn (h' n hr)
  exact ⟨m, hn, rfl⟩

@[simp] theorem zModIdentity_10 (ι : ℕ ↪ ℕ) (n) : zMod_14 ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem finsuppLapplyIdentity (ι : ℕ ↪ ℕ) (n) : finsuppLcomapDomain ι (coordFunctional p n) = coordFunctional p (ι n) :=
  LinearMap.ext fun v => zModIdentity_63 ι v n
@[simp] theorem zModIdentity_18 (ι : ℕ ↪ ℕ) (φ : FpDual p) (v) : finsuppLcomapDomain ι φ (zMod_14 ι v) = φ v := by
  rw [zModIdentity_162, lamEqT]
theorem injectiveInProof_8 (ι : ℕ ↪ ℕ) : Function.Injective (zMod_14 (p := p) ι) :=
  Function.LeftInverse.injective (lamEqT ι)
theorem IsNonzeroFinitelySupported.finsuppLcomapDomain {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) (ι : ℕ ↪ ℕ) : IsNonzeroFinitelySupported p (finsuppLcomapDomain ι φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => ?_), atTopInProof_29 ι ?_ fun n hn => valueEqZero_456 ι φ hn⟩
  · rw [← zModIdentity_18 ι φ v, h₀, LinearMap.zero_apply, LinearMap.zero_apply]
  · filter_upwards [h.2] with n hn
    rw [← zModIdentity_10, zModIdentity_18, hn]
theorem zModIdentity_90 (ι : ℕ ↪ ℕ) : ∃ ρ : eventuallyFixingGL p →* eventuallyFixingGL p, ∀ g,
    (∀ v, (ρ g).1 (zMod_14 ι v) = zMod_14 ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ, hρ⟩ := GenFrRootJacData_2.incIdentity (lamEqT (p := p) ι)
  have hupImpl : ∀ g v, ρ g (zMod_14 ι v) = zMod_14 ι (g v) := fun g v => by
    rw [hρ, lamEqT, map_sub, add_sub_cancel]
  have hout : ∀ g, ∀ n ∉ Set.range ι, ρ g (e p n) = e p n := fun g n hn => by
    simp [hρ, zModEqZero_15 ι hn]
  have hmem : ∀ g : eventuallyFixingGL p, ρ g.1 ∈ eventuallyFixingGL p := fun g => by
    refine atTopInProof_29 ι (P := fun n => ρ g.1 (e p n) = e p n) ?_ (hout g.1)
    filter_upwards [g.2] with n hn
    rw [← zModIdentity_10, hupImpl, hn]
  exact ⟨(ρ.comp (eventuallyFixingGL p).subtype).codRestrict _ hmem, fun g => ⟨hupImpl g.1, hout g.1⟩⟩
def valuationEqOne_7 (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : eventuallyFixingGL p →* eventuallyFixingGL p := (zModIdentity_90 ι).choose
theorem zModIdentity_22 (ι : ℕ ↪ ℕ) (g : eventuallyFixingGL p) (v) : (valuationEqOne_7 p ι g).1 (zMod_14 ι v) = zMod_14 ι (g.1 v) :=
  ((zModIdentity_90 ι).choose_spec g).1 v
theorem subgroupZModRangeEq (ι : ℕ ↪ ℕ) (g : eventuallyFixingGL p) {n} (h : n ∉ Set.range ι) : (valuationEqOne_7 p ι g).1 (e p n) = e p n :=
  ((zModIdentity_90 ι).choose_spec g).2 n h
theorem rangeLinearEquivEq (ι : ℕ ↪ ℕ) (g : eventuallyFixingGL p) (φ) : toLinearMapOnePoint (valuationEqOne_7 p ι g) (finsuppLcomapDomain ι φ) = finsuppLcomapDomain ι (toLinearMapOnePoint g φ) := by
  refine linearMapCongrFunEq_7 fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← zModIdentity_10, zModIdentity_22, zModIdentity_18, zModIdentity_18, eventuallyForallGeAtTopEq_2, LinearEquiv.symm_apply_apply]
  · rw [subgroupZModRangeEq ι g h, valueEqZero_456 ι _ h, valueEqZero_456 ι _ h]
theorem finsuppLapplyIdentity_5 (ι : ℕ ↪ ℕ) (g : eventuallyFixingGL p) {n} (h : n ∉ Set.range ι) :
    toLinearMapOnePoint (valuationEqOne_7 p ι g) (coordFunctional p n) = coordFunctional p n := by
  refine linearMapCongrFunEq_7 fun m => ?_
  by_cases hm : m ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hm
    rw [← zModIdentity_10, zModIdentity_22, finsuppLapplyEqZero_3 ι h, finsuppLapplyEqZero_3 ι h]
  · rw [subgroupZModRangeEq ι g hm]
private theorem hIdentity_6 {ι : ℕ ↪ ℕ} {g h : eventuallyFixingGL p} (h₁ : ∀ n, h.1 (e p (ι n)) = zMod_14 ι (g.1 (e p n)))
    (h₂ : ∀ n ∉ Set.range ι, h.1 (e p n) = e p n) : valuationEqOne_7 p ι g = h := by
  refine eventuallyFixingGL.fEqG_22 fun n => ?_
  by_cases hn : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hn
    rw [h₁, ← zModIdentity_10, zModIdentity_22]
  · rw [h₂ n hn, subgroupZModRangeEq ι g hn]
theorem subgroupZModIdentity (ι : ℕ ↪ ℕ) (i j) : valuationEqOne_7 p ι (subgroupZMod_5 p i j) = subgroupZMod_5 p (ι i) (ι j) := by
  refine hIdentity_6 (fun n => ?_) fun n hn => ?_
  · rw [subgroupZMod_5, subgroupZMod_5, subgroupZMod_9, subgroupZMod_9, zModIdentity_10, ι.injective.swap_apply]
  · rw [subgroupZMod_5, subgroupZMod_9, Equiv.swap_apply_of_ne_of_ne (fun h => hn ⟨i, h.symm⟩) fun h => hn ⟨j, h.symm⟩]

private theorem rangeIff_16 {n : ℕ} : n ∉ Set.range succSuccInjective ↔ n = 0 := by
  cases n <;> simp

private theorem zModEqV {v : FpSpace p} (h : coordFunctional p 0 v = 0) : zMod_14 succSuccInjective (zMod_183 succSuccInjective v) = v := by
  ext n
  cases n with
  | zero => exact (finsuppLapplyEqZero_3 succSuccInjective (rangeIff_16.2 rfl) _).trans h.symm
  | succ n => exact DFunLike.congr_fun (lamEqT succSuccInjective (zMod_183 succSuccInjective v)) n

theorem gIdentity_12 (g : eventuallyFixingGL p) (h : g.1 (e p 0) = e p 0) (h' : toLinearMapOnePoint g (coordFunctional p 0) = coordFunctional p 0) :
    ∃ g', valuationEqOne_7 p succSuccInjective g' = g := by
  have h0 : ∀ v, coordFunctional p 0 (zMod_14 succSuccInjective v) = 0 := finsuppLapplyEqZero_3 succSuccInjective (rangeIff_16.2 rfl)
  have hg : ∀ v, zMod_14 succSuccInjective (zMod_183 succSuccInjective (g.1 (zMod_14 succSuccInjective v))) = g.1 (zMod_14 succSuccInjective v) := fun v =>
    zModEqV ((iffLinearEquivSymmApplyApply.1 h' _).trans (h0 v))
  have hg' : ∀ v, zMod_14 succSuccInjective (zMod_183 succSuccInjective (g.1.symm (zMod_14 succSuccInjective v))) = g.1.symm (zMod_14 succSuccInjective v) := fun v =>
    zModEqV ((LinearMap.congr_fun h' _).trans (h0 v))
  let A : FpSpace p ≃ₗ[ZMod p] FpSpace p := LinearEquiv.ofLinearMap (zMod_183 succSuccInjective ∘ₗ g.1.toLinearMap ∘ₗ zMod_14 succSuccInjective)
    (zMod_183 succSuccInjective ∘ₗ g.1.symm.toLinearMap ∘ₗ zMod_14 succSuccInjective)
    (LinearMap.ext fun v => by simp [hg', lamEqT]) (LinearMap.ext fun v => by simp [hg, lamEqT])
  have hA : ∀ v, zMod_14 succSuccInjective (A v) = g.1 (zMod_14 succSuccInjective v) := hg
  refine ⟨⟨A, ?_⟩, hIdentity_6 (fun n => ?_) fun n hn => ?_⟩
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually g.2] with n hn
    exact injectiveInProof_8 succSuccInjective (by rw [hA, zModIdentity_10, addIdentity_72, hn])
  · rw [← zModIdentity_10, ← hA]
  · rw [rangeIff_16.1 hn, h]

private theorem atTopIdentity_2 (ι : ℕ ↪ ℕ) (n : ℕ) :
    ∃ σ : Equiv.Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
  induction n with
  | zero => exact ⟨1, Eventually.of_forall fun _ => rfl, fun i hi => absurd hi i.not_lt_zero⟩
  | succ n ih =>
    obtain ⟨σ, hfin, hσ⟩ := ih
    refine ⟨Equiv.swap (σ n) (ι n) * σ, ?_, fun i hi => ?_⟩
    · filter_upwards [hfin, equivEqN (σ n) (ι n)] with m h₁ h₂
      rw [Equiv.Perm.mul_apply, h₁, h₂]
    · rw [Equiv.Perm.mul_apply]
      rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hlt
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hlt.ne) (hσ i hlt ▸ ι.injective.ne hlt.ne), hσ i hlt]

private theorem rangeIdentity_96 {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : ∀ i < n, σ i = ι i) {k : ℕ} (hk : n ≤ k) :
    σ k ∉ Set.range ι ∨ ∃ j ≥ n, σ k = ι j := by
  by_cases h : σ k ∈ Set.range ι
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, le_of_not_gt fun hjn => ?_, hj.symm⟩
    have := σ.injective ((hσ j hjn).trans hj)
    omega
  · exact Or.inl h

private theorem subgroupZModEqZMod_3 {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hfin) (hσ : ∀ i < n, σ i = ι i) {v : FpSpace p}
    (hvImpl : ∀ m ≥ n, v m = 0) : (subgroupZMod_18 σ hfin).1 v = zMod_14 ι v := by
  have h : (subgroupZMod_18 (p := p) σ hfin).1.toLinearMap = Finsupp.lmapDomain _ _ σ :=
    fEqG_22 fun m => (subgroupZMod_9 σ hfin m).trans Finsupp.mapDomain_single.symm
  refine (LinearMap.congr_fun h v).trans (Finsupp.mapDomain_congr fun m hm => hσ m ?_)
  exact lt_of_not_ge fun hnm => Finsupp.mem_support_iff.1 hm (hvImpl m hnm)

theorem tendstoIdentity (ι : ℕ ↪ ℕ) : ∃ c : ℕ → eventuallyFixingGL p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = zMod_14 ι v) ∧
    (∀ φ, IsNonzeroFinitelySupported p φ → ∀ᶠ n in atTop, toLinearMapOnePoint (c n) φ = finsuppLcomapDomain ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = valuationEqOne_7 p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ toLinearMapOnePoint (c n) (coordFunctional p (f n)) = coordFunctional p m := by
  choose σ hfin hσ using atTopIdentity_2 ι
  refine ⟨fun n => subgroupZMod_18 (σ n) (hfin n), fun v => ?_, fun φ hφ => ?_, fun g => ?_, fun m hm => ?_⟩
  · filter_upwards [eventually_forall_ge_atTop.2 (valueEqZero_426 v)] with n hn
    exact subgroupZModEqZMod_3 (hfin n) (hσ n) hn
  · filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with n hn
    refine linearMapCongrFunEq_7 fun k => ?_
    rw [subgroupZMod_9]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← zModIdentity_10, zModIdentity_18]
    rcases rangeIdentity_96 (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [valueEqZero_456 ι φ h, hn k hk]
    · rw [h, ← zModIdentity_10, zModIdentity_18, hn k hk, hn j hj]
  · obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
    have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, ∀ m ≥ n, g.1 (e p i) m = 0 :=
      (Finset.eventually_all _).2 fun i _ => eventually_forall_ge_atTop.2 (valueEqZero_426 _)
    filter_upwards [hsupp, eventually_ge_atTop N] with n hn hNBound_4
    rw [mul_inv_eq_iff_eq_mul]
    refine eventuallyFixingGL.fEqG_22 fun k => ?_
    change (subgroupZMod_18 (σ n) (hfin n)).1 (g.1 (e p k)) = (valuationEqOne_7 p ι g).1 ((subgroupZMod_18 (σ n) (hfin n)).1 (e p k))
    rw [subgroupZMod_9]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← zModIdentity_10, zModIdentity_22]
      rcases lt_or_ge k N with hkN | hkN
      · exact subgroupZModEqZMod_3 (hfin n) (hσ n) (hn k (Finset.mem_range.2 hkN))
      · rw [hN k hkN, subgroupZMod_9, zModIdentity_10, hσ n k hk]
    rw [hN k (hNBound_4.trans hk), subgroupZMod_9]
    rcases rangeIdentity_96 (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [subgroupZModRangeEq ι g h]
    · rw [h, ← zModIdentity_10, zModIdentity_22, hN j (hNBound_4.trans hj)]
  · refine ⟨fun n => (σ n).symm m, tendsto_atTop_mono (fun n => ?_) tendsto_id, fun n => by simp⟩
    exact le_of_not_gt fun h => hm ⟨_, (hσ n _ h).symm.trans ((σ n).apply_symm_apply m)⟩

def finsuppLinearCombination (u : FpSpace p) : FpDual p := Finsupp.linearCombination (ZMod p) u

private theorem eventuallyForallGeAtTopEq_3 (u : FpSpace p) (n : ℕ) : finsuppLinearCombination u (e p n) = u n := by simp [finsuppLinearCombination, e]

private theorem injectiveInProof_152 : Function.Injective (finsuppLinearCombination (p := p)) := fun u v h =>
  Finsupp.ext fun n => by rw [← eventuallyForallGeAtTopEq_3, h, eventuallyForallGeAtTopEq_3]

private theorem valueEqZero_637 : finsuppLinearCombination (0 : FpSpace p) = 0 := fEqG_22 fun n => eventuallyForallGeAtTopEq_3 0 n

private theorem existsCofiniteEqAtTopEventually {φ : FpDual p} (h : ∀ᶠ n in atTop, φ (e p n) = 0) : ∃ u, finsuppLinearCombination u = φ := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
  exact ⟨Finsupp.ofSupportFinite (fun n => φ (e p n)) h, fEqG_22 fun n => eventuallyForallGeAtTopEq_3 _ n⟩

theorem existsImpAbsurd (φ : FpDual p) : ∃ u : FpSpace p, IsNonzeroFinitelySupported p φ → finsuppLinearCombination u = φ := by
  by_cases h : IsNonzeroFinitelySupported p φ
  · exact (existsCofiniteEqAtTopEventually h.2).imp fun u hu _ => hu
  · exact ⟨0, fun h' => absurd h' h⟩
def injectiveMono_2 (φ : FpDual p) : FpSpace p := (existsImpAbsurd φ).choose
theorem injectiveMonoIdentity_3 {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) : finsuppLinearCombination (injectiveMono_2 φ) = φ := (existsImpAbsurd φ).choose_spec h
theorem injectiveMono {u : FpSpace p} (h : u ≠ 0) : IsNonzeroFinitelySupported p (finsuppLinearCombination u) :=
  ⟨fun h₀ => h (injectiveInProof_152 (h₀.trans valueEqZero_637.symm)),
    (valueEqZero_426 u).mono fun n hn => (eventuallyForallGeAtTopEq_3 u n).trans hn⟩
theorem injectiveMonoEqU {u : FpSpace p} (h : u ≠ 0) : injectiveMono_2 (finsuppLinearCombination u) = u :=
  injectiveInProof_152 (injectiveMonoIdentity_3 (injectiveMono h))
theorem injectiveMonoNeZero {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) : injectiveMono_2 φ ≠ 0 := fun h₀ =>
  h.1 (by rw [← injectiveMonoIdentity_3 h, h₀, valueEqZero_637])
theorem addIdentity_67 (u v : FpSpace p) : finsuppLinearCombination (u + v) = finsuppLinearCombination u + finsuppLinearCombination v :=
  fEqG_22 fun n => by simp [eventuallyForallGeAtTopEq_3]
theorem finsuppLapplyIfCongrEq (c : ZMod p) (u : FpSpace p) : finsuppLinearCombination (c • u) = c • finsuppLinearCombination u :=
  fEqG_22 fun n => by simp [eventuallyForallGeAtTopEq_3]
@[simp] theorem finsuppLapplyIdentity_3 (n) : finsuppLinearCombination (e p n) = coordFunctional p n :=
  fEqG_22 fun m => by rw [eventuallyForallGeAtTopEq_3, ← finiteDimensionalZModEq, finsuppLapplyIdentity_2, finsuppLapplyIdentity_2, if_congr eq_comm rfl rfl]

private def zMod_191 : FpSpace p →ₗ[ZMod p] FpDual p where
  toFun := finsuppLinearCombination
  map_add' := addIdentity_67
  map_smul' := finsuppLapplyIfCongrEq

theorem zModFlipEq (u v : FpSpace p) : finsuppLinearCombination u v = finsuppLinearCombination v u := by
  have h : zMod_191.flip v = finsuppLinearCombination v := fEqG_22 fun n => by
    change finsuppLinearCombination (e p n) v = _
    rw [finsuppLapplyIdentity_3, eventuallyForallGeAtTopEq_3, finiteDimensionalZModEq]
  exact LinearMap.congr_fun h u
@[simp] theorem injectiveMonoIdentity (n) : injectiveMono_2 (coordFunctional p n) = e p n := by
  rw [← finsuppLapplyIdentity_3, injectiveMonoEqU (valueNeZero_3 n)]
theorem zModIdentity_140 (ι : ℕ ↪ ℕ) (u : FpSpace p) : finsuppLinearCombination (zMod_14 ι u) = finsuppLcomapDomain ι (finsuppLinearCombination u) := by
  refine fEqG_22 fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [eventuallyForallGeAtTopEq_3, ← zModIdentity_63, lamEqT, ← zModIdentity_10, zModIdentity_18, eventuallyForallGeAtTopEq_3]
  · rw [eventuallyForallGeAtTopEq_3, valueEqZero_456 ι _ h, ← finiteDimensionalZModEq, finsuppLapplyEqZero_3 ι h]

private theorem existsZMod_6 (g : eventuallyFixingGL p) :
    ∃ T : FpSpace p →ₗ[ZMod p] FpSpace p, ∀ v, finsuppLinearCombination (T v) = toLinearMapOnePoint g (finsuppLinearCombination v) := by
  choose t ht using fun n => existsCofiniteEqAtTopEventually ((eventuallyGtAtTopMono (p := p) n).toLinearMapOnePoint g).2
  have h : zMod_191 ∘ₗ Finsupp.linearCombination (ZMod p) t = g.1.symm.dualMap.toLinearMap ∘ₗ zMod_191 :=
    fEqG_22 fun n => by
      change finsuppLinearCombination (Finsupp.linearCombination (ZMod p) t (e p n)) = toLinearMapOnePoint g (finsuppLinearCombination (e p n))
      rw [finsuppLapplyIdentity_3, ← ht, e, Finsupp.linearCombination_single, _root_.one_smul]
  exact ⟨_, LinearMap.congr_fun h⟩

theorem supportMonomialBound : ∃ τ : eventuallyFixingGL p →* eventuallyFixingGL p, ∀ g u, toLinearMapOnePoint (τ g) (finsuppLinearCombination u) = finsuppLinearCombination (g.1 u) := by
  choose T hT using existsZMod_6 (p := p)
  have hmul : ∀ g h v, T (g * h) v = T g (T h v) := fun g h v =>
    injectiveInProof_152 (by rw [hT, hT, hT, mulIdentity_586])
  have honeImpl : ∀ v, T 1 v = v := fun v => injectiveInProof_152 (hT 1 v)
  let E : eventuallyFixingGL p → (FpSpace p ≃ₗ[ZMod p] FpSpace p) := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [mul_inv_cancel]; exact honeImpl v))
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [inv_mul_cancel]; exact honeImpl v))
  have hmem : ∀ g, E g ∈ eventuallyFixingGL p := fun g => by
    filter_upwards [eventuallyFixingGL.finsuppLapplyIdentity_4 g] with n hn
    exact injectiveInProof_152 ((hT g _).trans (by rw [finsuppLapplyIdentity_3, hn]))
  refine ⟨MonoidHom.mk' (fun g => ⟨E g, hmem g⟩) fun g h => Subtype.ext (LinearEquiv.ext (hmul g h)),
    fun g u => iffLinearEquivSymmApplyApply.2 fun v => ?_⟩
  change finsuppLinearCombination (g.1 u) (T g v) = finsuppLinearCombination u v
  rw [zModFlipEq, hT, eventuallyForallGeAtTopEq_2, LinearEquiv.symm_apply_apply, zModFlipEq]
def rankLeMinpoly (p : ℕ) [Fact p.Prime] : eventuallyFixingGL p →* eventuallyFixingGL p := supportMonomialBound.choose
theorem eventuallyForallGeAtTopEq (g : eventuallyFixingGL p) (u) : toLinearMapOnePoint (rankLeMinpoly p g) (finsuppLinearCombination u) = finsuppLinearCombination (g.1 u) := supportMonomialBound.choose_spec g u

private theorem eventuallyForallGeAtTopEq_4 (g : eventuallyFixingGL p) (v : FpSpace p) : finsuppLinearCombination ((rankLeMinpoly p g).1 v) = toLinearMapOnePoint g (finsuppLinearCombination v) := by
  refine (iffLinearEquivSymmApplyApply.2 fun u => ?_).symm
  rw [zModFlipEq, iffLinearEquivSymmApplyApply.1 (eventuallyForallGeAtTopEq g u), zModFlipEq]

private theorem primesENNRealIdentity {g h : eventuallyFixingGL p} (H : ∀ n, toLinearMapOnePoint g (coordFunctional p n) = finsuppLinearCombination (h.1 (e p n))) : rankLeMinpoly p g = h :=
  eventuallyFixingGL.fEqG_22 fun n => injectiveInProof_152 (by rw [eventuallyForallGeAtTopEq_4, finsuppLapplyIdentity_3, H])

theorem starEqV (g : eventuallyFixingGL p) : rankLeMinpoly p (rankLeMinpoly p g) = g := primesENNRealIdentity fun n => by rw [← finsuppLapplyIdentity_3, eventuallyForallGeAtTopEq]
theorem injectiveMonoIdentity_2 (g : eventuallyFixingGL p) {φ} (h : IsNonzeroFinitelySupported p φ) : (rankLeMinpoly p g).1 (injectiveMono_2 φ) = injectiveMono_2 (toLinearMapOnePoint g φ) :=
  injectiveInProof_152 (by rw [eventuallyForallGeAtTopEq_4, injectiveMonoIdentity_3 h, injectiveMonoIdentity_3 (h.toLinearMapOnePoint g)])
theorem rangeEq (ι : ℕ ↪ ℕ) (g : eventuallyFixingGL p) : rankLeMinpoly p (valuationEqOne_7 p ι g) = valuationEqOne_7 p ι (rankLeMinpoly p g) := by
  refine primesENNRealIdentity fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← zModIdentity_10, zModIdentity_22, zModIdentity_140, eventuallyForallGeAtTopEq_4, finsuppLapplyIdentity_3, ← rangeLinearEquivEq, finsuppLapplyIdentity]
  · rw [finsuppLapplyIdentity_5 ι g h, subgroupZModRangeEq ι _ h, finsuppLapplyIdentity_3]

end ArithmeticProofFramework.ResidueGeometry
