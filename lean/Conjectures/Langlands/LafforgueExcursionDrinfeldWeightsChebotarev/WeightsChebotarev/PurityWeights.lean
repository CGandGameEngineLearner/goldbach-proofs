
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.WeightsChebotarev.PrimitiveLefschetz
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic


/-! Geometric Frobenius convention. The filtration on inertia invariants
is the one induced from the ambient representation. -/
noncomputable section
namespace LanglandsGaloisGeo.WeightsChebotarev
open Module LinearMap
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {N : Module.End K V} {m : ℕ}

structure Twist (N F : Module.End K V) (c : K) : Prop where
  unit : c ≠ 0
  relation : ∀ x, F (N x) = c • N (F x)

namespace Twist
variable {F : Module.End K V} {c : K} (t : Twist N F c)
include t in
theorem power (a : ℕ) (x : V) : F ((N ^ a) x) = c ^ a • (N ^ a) (F x) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_apply_eq_comp, t.relation, ih, map_smul, smul_smul,
      pow_succ' c, mul_apply_eq_comp]

include t in
theorem stable {k : ℤ} {x : V} (hx : x ∈ M N k) : F x ∈ M N k := by
  refine test.mpr fun a b hb => ?_
  obtain ⟨y,hy⟩ := test.mp hx a b hb
  refine ⟨(c ^ a)⁻¹ • c ^ b • F y, ?_⟩
  rw [map_smul, map_smul, ← t.power, hy, t.power, inv_smul_smul₀ (pow_ne_zero _ t.unit)]

include t in
theorem invariants {x : V} (hx : x ∈ ker N) : F x ∈ ker N := by
  have e := t.relation x
  rw [mem_ker.mp hx, map_zero] at e
  exact mem_ker.mpr ((smul_eq_zero.mp e.symm).resolve_left t.unit)

def action (k : ℤ) : Module.End K (Grade N k) :=
  graded F (fun _ hx => t.stable hx) (fun _ hx => t.stable hx)

theorem action_cls {k : ℤ} {x : V} (hx : x ∈ M N k) :
    t.action k (cls x hx) = cls (F x) (t.stable hx) := rfl

theorem commute {k l : ℤ} {a : ℕ} (e : k - 2*a = l) (z : Grade N k) :
    t.action l (descend N a e z) = c ^ a • descend N a e (t.action k z) := by
  obtain ⟨x,hx,rfl⟩ := represent z
  let Q := ((M N (l-1)).submoduleOf (M N l)).mkQ
  change Q _ = _ • Q _
  rw [← map_smul]
  apply congrArg Q
  exact Subtype.ext (t.power a x)

theorem stablePrimitive {r : ℕ} {z : Grade N r} (hz : z ∈ primitive N r) :
    t.action r z ∈ primitive N r := by
  let e : (r : ℤ)-2*↑(r+1 : ℕ) = -(r : ℤ)-2 := by omega
  have h := t.commute e z
  rw [show descend N (r+1) e z = 0 from hz, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ t.unit)

theorem stableString {r j : ℕ} {l : ℤ} (e : (r : ℤ)-2*j = l)
    {z : Grade N l} (hz : z ∈ summand N l j) : t.action l z ∈ summand N l j := by
  rw [summand_eq e] at hz ⊢
  obtain ⟨y,hy,rfl⟩ := hz
  rw [t.commute]
  exact Submodule.smul_mem _ _ ⟨_, t.stablePrimitive hy, rfl⟩

def eigenOn {E : Type*} [AddCommGroup E] [Module K E] (A : Module.End K E)
    (S : Submodule K E) (α : K) : Prop := ∃ z ∈ S, z ≠ 0 ∧ A z = α • z

theorem eigenShift {r j : ℕ} {l : ℤ} (e : (r : ℤ)-2*j = l) (hj : j ≤ r) (α : K) :
    eigenOn (t.action r) (primitive N r) α ↔
    eigenOn (t.action l) (summand N l j) (c ^ j * α) := by
  have hi := descend_injective (N := N) e hj
  rw [summand_eq e]
  constructor
  · rintro ⟨z,hz,hne,he⟩
    refine ⟨_, ⟨z,hz,rfl⟩, fun h => hne (hi (h.trans (map_zero _).symm)), ?_⟩
    rw [t.commute, he, map_smul, smul_smul]
  rintro ⟨_,⟨y,hy,rfl⟩,hne,he⟩
  refine ⟨y,hy,fun h => hne (by rw [h, map_zero]), hi ?_⟩
  rw [t.commute, ← smul_smul, smul_right_inj (pow_ne_zero _ t.unit)] at he
  rw [map_smul, he]
end Twist

def fixedFiltration (N : Module.End K V) (k : ℤ) :=
  (M N k).submoduleOf (ker N)

theorem kernelNonpositive (N : Module.End K V) {k : ℤ} (hk : 0 < k) :
    Subsingleton (Gr (fixedFiltration N) k) := by
  suffices ∀ z : Gr (fixedFiltration N) k, z = 0 from
    ⟨fun x y => (this x).trans (this y).symm⟩
  intro z
  obtain ⟨x,hx,rfl⟩ := represent z
  apply cls_zero.mpr
  have h : (N ^ (0+1)) x.val = 0 := by simp
  exact increasing N (show (0 : ℕ) ≤ (k-1 : ℤ) by omega) (kernel h)

theorem firstGrade (hn : N ^ (m+1) = 0) {x : V} (hx : x ≠ 0) :
    ∃ (k : ℤ) (h : x ∈ M N k), cls x h ≠ 0 := by
  have b : ∃ b, ∀ k, x ∈ M N k → b ≤ k := by
    refine ⟨-(m : ℤ), fun k h => ?_⟩
    by_contra h'
    have hz := increasing N (show k ≤ -(m : ℤ)-1 by omega) h
    rw [bottom hn] at hz
    exact hx hz
  obtain ⟨k,h,hm⟩ := Int.exists_least_of_bdd b ⟨m, by rw [top hn]; trivial⟩
  exact ⟨k,h, fun he => by have := hm _ (cls_zero.mp he); omega⟩

section Complex
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {D A : Module.End ℂ E} {q : ℝ}

def Pure (t : Twist D A (q : ℂ)⁻¹) (w : ℤ) : Prop :=
  ∀ (k : ℤ) (α : ℂ), (t.action k).HasEigenvalue α →
    ‖α‖ = q ^ (((w : ℝ) + k) / 2)

theorem localFactor (hn : D ^ (m+1) = 0) (hq : 1 < q)
    {t : Twist D A (q : ℂ)⁻¹} {w : ℤ} (hp : Pure t w)
    {α : ℂ} {x : E} (hx : x ∈ ker D) (hv : A.HasEigenvector α x) :
    ‖α‖ ≤ q ^ ((w : ℝ) / 2) := by
  obtain ⟨k,h,hne⟩ := firstGrade hn hv.2
  have hk : k ≤ 0 := by
    by_contra! hpos
    have h0 : (D ^ (0+1)) x = 0 := by simpa using mem_ker.mp hx
    exact hne (cls_zero.mpr (increasing D (by omega) (kernel h0)))
  have he : (t.action k).HasEigenvector α (cls x h) := by
    refine ⟨End.mem_eigenspace_iff.mpr ?_, hne⟩
    let Q := ((M D (k-1)).submoduleOf (M D k)).mkQ
    change Q _ = _ • Q _
    rw [← map_smul]
    exact congrArg Q (Subtype.ext (End.mem_eigenspace_iff.mp hv.1))
  rw [hp k α (fun e => hne (show cls x h ∈ (⊥ : Submodule ℂ (Grade D k)) from e ▸ he.1))]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  exact div_le_div_of_nonneg_right (add_le_of_nonpos_right (by exact_mod_cast hk)) (by norm_num)

end Complex
end LanglandsGaloisGeo.WeightsChebotarev
