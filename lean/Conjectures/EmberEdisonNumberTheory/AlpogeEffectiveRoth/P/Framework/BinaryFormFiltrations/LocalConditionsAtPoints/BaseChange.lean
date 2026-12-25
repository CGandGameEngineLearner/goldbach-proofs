module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.MonicMonicProdOfMonic

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

theorem submoduleSubsetSpanMem {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ idealMvPowerSeries s) (hx : x ∈ S) :
    r ⊗ₜ x ∈ submoduleRatFunc_2 s S := Submodule.subset_span ⟨r, x, hr, hx, rfl⟩

theorem nMembership_13 {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V) {s : OnePoint K}
    {S : Submodule K W} (h : ∀ r ∈ idealMvPowerSeries s, ∀ x ∈ S, f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ submoduleRatFunc_2 s S) : f w ∈ N := by
  have : submoduleRatFunc_2 s S ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨r, x, hr, hx, rfl⟩
    exact h r hr x hx
  exact this hw

theorem nMembershipLinearMapMem {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ idealMvPowerSeries s) {w}
    (hw : w ∈ submoduleRatFunc_2 s S) : r • w ∈ submoduleRatFunc_2 s S :=
  nMembership_13 (r • LinearMap.id) _ (fun _ hr' _ hx => submoduleSubsetSpanMem (mul_mem hr hr') hx) hw

theorem baseChangeMembership {s : OnePoint K} {S S' : Submodule K W} (f : Module.End K W) (hf : ∀ x ∈ S, f x ∈ S')
    {w} (hw : w ∈ submoduleRatFunc_2 s S) : f.baseChange (RatFunc K) w ∈ submoduleRatFunc_2 s S' :=
  nMembership_13 _ _ (fun _ hr x hx => submoduleSubsetSpanMem hr (hf x hx)) hw

def co (φ : Module.Dual K W) : RatFunc K ⊗[K] W →ₗ[RatFunc K] RatFunc K :=
  LinearMap.liftBaseChange (RatFunc K) (Algebra.linearMap K (RatFunc K) ∘ₗ φ)
theorem ratFuncSmulEqCMulEq (φ : Module.Dual K W) (r : RatFunc K) (x : W) : co φ (r ⊗ₜ x) = φ x • r := by
  simp [co, RatFunc.smul_eq_C_mul, mul_comm]
theorem coneLam {s : OnePoint K} {S : Submodule K W} (φ : Module.Dual K W) {w} (hw : w ∈ submoduleRatFunc_2 s S) :
    co φ w ∈ idealMvPowerSeries s :=
  nMembership_13 (co φ) (Subalgebra.toSubmodule (idealMvPowerSeries s))
    (fun r hr x _ => ratFuncSmulEqCMulEq φ r x ▸ Submodule.smul_mem _ _ hr) hw
theorem monomialIdentity {J : Type} [Fintype J] (φ : Module.Dual K W) (f : J → K[X]) (x : J → W) :
    co φ (∑ j, mNePolynomial (f j) ⊗ₜ x j) = mNePolynomial (∑ j, φ (x j) • f j) := by
  simp only [map_sum, ratFuncSmulEqCMulEq, Algebra.smul_def, map_mul]
  rfl

section Val
variable {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W}
theorem ratFunc_60 (c : K) : OnePointSubmoduleCondition c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
theorem huAddMem (h : OnePointSubmoduleCondition c w x) (h' : OnePointSubmoduleCondition c w' x') : OnePointSubmoduleCondition c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [tmul_add, smul_add]; abel⟩
theorem sumMembership_15 {J : Type} (s : Finset J) {w : J → RatFunc K ⊗[K] W} {x : J → W}
    (h : ∀ j ∈ s, OnePointSubmoduleCondition c (w j) (x j)) : OnePointSubmoduleCondition c (∑ j ∈ s, w j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ratFunc_60 c
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact huAddMem (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem wMemOnePoint (h : OnePointSubmoduleCondition c w x) : w ∈ submoduleRatFunc_2 (c : OnePoint K) (⊤ : Submodule K W) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact add_mem (submoduleSubsetSpanMem (one_mem _) trivial) (nMembershipLinearMapMem (aevalIdentityMemOnePoint_3 c c) hu)
theorem evalInProof_8 (p : K[X]) (h : OnePointSubmoduleCondition c w x) : OnePointSubmoduleCondition c (mNePolynomial p • w) (p.eval c • x) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := p)
  have hp : mNePolynomial p = RatFunc.C (p.eval c) + aevalIdentity c * mNePolynomial q := by
    rw [← subEqAevalIdentity, ← map_mul, ← hq, map_sub, RatFunc.algebraMap_C]; ring
  have hw := wMemOnePoint h
  obtain ⟨u, hu, e⟩ := h
  refine ⟨p.eval c • u + mNePolynomial q • w, add_mem (Submodule.smul_mem _ _ hu) (nMembershipLinearMapMem (onePointMembership c q) hw), ?_⟩
  have hC : RatFunc.C (p.eval c) • w = p.eval c • w := algebraMap_smul (RatFunc K) (p.eval c) w
  rw [hp, add_smul, mul_smul, hC, smul_add, tmul_smul, ← add_assoc, smul_comm (aevalIdentity c) (p.eval c), ← smul_add, ← e]
theorem evalInProof_12 (c : K) (p : K[X]) (x : W) : OnePointSubmoduleCondition c (mNePolynomial p ⊗ₜ[K] x) (p.eval c • x) := by
  have := evalInProof_8 p (⟨0, zero_mem _, by simp⟩ : OnePointSubmoduleCondition c ((1 : RatFunc K) ⊗ₜ[K] x) x)
  rwa [smul_tmul', smul_eq_mul, mul_one] at this
theorem aevalIdentity_142 (hw : w ∈ submoduleRatFunc_2 (c : OnePoint K) (⊤ : Submodule K W)) : OnePointSubmoduleCondition c (aevalIdentity c • w) 0 :=
  ⟨w, hw, by simp⟩
theorem baseChangeRatFunc (f : Module.End K W) (h : OnePointSubmoduleCondition c w x) : OnePointSubmoduleCondition c (f.baseChange (RatFunc K) w) (f x) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨_, baseChangeMembership (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) hu,
    by rw [map_add, map_smul, LinearMap.baseChange_tmul]⟩
end Val

def submoduleRatFunc (c : K) (z : ℤ → Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ (a : ℤ), ∃ r ∈ idealMvPowerSeries (c : OnePoint K), ∃ x ∈ z a, w = aevalIdentity c ^ (-a) • r ⊗ₜ x}

section submoduleRatFunc
variable {c : K} {z z' : ℤ → Submodule K W}
theorem aevalIdentityMembership_3 (a : ℤ) {r : RatFunc K} (hr : r ∈ idealMvPowerSeries (c : OnePoint K)) {x : W} (hx : x ∈ z a) :
    aevalIdentity c ^ (-a) • r ⊗ₜ x ∈ submoduleRatFunc c z := Submodule.subset_span ⟨a, r, hr, x, hx, rfl⟩
theorem aevalIdentityMembership_6 (a : ℤ) {u} (hu : u ∈ submoduleRatFunc_2 (c : OnePoint K) (z a)) : aevalIdentity c ^ (-a) • u ∈ submoduleRatFunc c z :=
  nMembership_13 (aevalIdentity c ^ (-a) • LinearMap.id) _ (fun _ hr _ hx => aevalIdentityMembership_3 a hr hx) hu
theorem nMembership_5 {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V)
    (h : ∀ a, ∀ r ∈ idealMvPowerSeries (c : OnePoint K), ∀ x ∈ z a, aevalIdentity c ^ (-a) • f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ submoduleRatFunc c z) :
    f w ∈ N := by
  have : submoduleRatFunc c z ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨a, r, hr, x, hx, rfl⟩
    simpa using h a r hr x hx
  exact this hw
theorem baseChangeMembership_3 (f : Module.End K W) (hf : ∀ a, ∀ x ∈ z a, f x ∈ z' a) {w} (hw : w ∈ submoduleRatFunc c z) :
    f.baseChange (RatFunc K) w ∈ submoduleRatFunc c z' :=
  nMembership_5 _ _ (fun a _ hr x hx => aevalIdentityMembership_3 a hr (hf a x hx)) hw
theorem aevalIdentityMemOnePoint_2 {R : ℕ} (hz : ∀ a : ℤ, (R : ℤ) < a → z a = ⊥) {w} (hw : w ∈ submoduleRatFunc c z) :
    aevalIdentity c ^ R • w ∈ submoduleRatFunc_2 (c : OnePoint K) (⊤ : Submodule K W) := by
  refine nMembership_5 (aevalIdentity c ^ R • LinearMap.id) _ (fun a r hr x hx => ?_) hw
  rcases lt_or_ge (R : ℤ) a with ha | ha
  · obtain rfl : x = 0 := by simpa [hz a ha] using hx
    simp
  · rw [LinearMap.smul_apply, smul_smul, ← zpow_natCast, ← zpow_add₀ (aevalIdentityNeZero c)]
    exact nMembershipLinearMapMem (aevalIdentityMemOnePoint c (by omega)) (submoduleSubsetSpanMem hr trivial)
theorem aevalIdentityMemOnePoint_4 (anti : Antitone z) {a : ℤ} {φ : Module.Dual K W} (hφ : ∀ x ∈ z a, φ x = 0) {w}
    (hw : w ∈ submoduleRatFunc c z) : aevalIdentity c ^ (a - 1) * co φ w ∈ idealMvPowerSeries (c : OnePoint K) := by
  refine nMembership_5 (aevalIdentity c ^ (a - 1) • co φ) (Subalgebra.toSubmodule (idealMvPowerSeries c)) (fun a' r hr x hx => ?_) hw
  rw [LinearMap.smul_apply, smul_smul, ← zpow_add₀ (aevalIdentityNeZero c), ratFuncSmulEqCMulEq]
  rcases le_or_gt a a' with ha | ha
  · simp [hφ x (anti ha hx)]
  · exact (idealMvPowerSeries _).mul_mem (aevalIdentityMemOnePoint c (by omega)) ((idealMvPowerSeries _).smul_mem hr _)
end submoduleRatFunc

structure mvPowerSeries_2 {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) (w : RatFunc K ⊗[K] W) : Prop where
  node : ∀ v, w ∈ submoduleRatFunc (b v) (z v)
  off : ∀ s : K, (∀ v, s ≠ b v) → w ∈ submoduleRatFunc_2 (s : OnePoint K) (⊤ : Submodule K W)
  infty : (RatFunc.X : RatFunc K) ^ c • w ∈ submoduleRatFunc_2 OnePoint.infty (⊤ : Submodule K W)

namespace mvPowerSeries_2
variable {k : ℕ} {b : Fin k → K} {z : Fin k → ℤ → Submodule K W} {c c' : ℤ} {w : RatFunc K ⊗[K] W}
theorem normLeSingle (h : mvPowerSeries_2 b z c w) (hc : c' ≤ c) : mvPowerSeries_2 b z c' w := by
  refine ⟨h.node, h.off, ?_⟩
  have := nMembershipLinearMapMem (ratFuncMemOnePoint_2 (sub_nonpos.2 hc)) h.infty
  rwa [smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel] at this
theorem baseChangeImpl (h : mvPowerSeries_2 b z c w) (f : Module.End K W) (hf : ∀ v a, ∀ x ∈ z v a, f x ∈ z v a) :
    mvPowerSeries_2 b z c (f.baseChange (RatFunc K) w) := by
  refine ⟨fun v => baseChangeMembership_3 f (hf v) (h.node v),
    fun s hs => baseChangeMembership (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) (h.off s hs), ?_⟩
  rw [← map_smul]
  exact baseChangeMembership (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) h.infty
end mvPowerSeries_2
def gen {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) :
    Submodule (RatFunc K) (RatFunc K ⊗[K] W) := Submodule.span (RatFunc K) {w | mvPowerSeries_2 b z c w}

end ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
