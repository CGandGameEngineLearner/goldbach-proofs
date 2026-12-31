
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.Unfold

/-! Hecke factors. A standard local test gives a translated geometric
sequence on valuation shells. A ramified local character has α = 0, hence
a single nonzero shell. The shifts and amplitudes for the transformed
test are local data. The global epsilon factor is computed from these,
independently of the two global L-functions. -/
noncomputable section
open Filter Topology
namespace LanglandsAutomorphic.TateAndAdjoint

namespace Euler
variable {ι : Type*}

structure Standard (ι : Type*) where
  bad : Finset ι
  degree : ι → ℕ
  positive : ∀ i, 0 < degree i
  α : ι → ℂ
  shift : ι → ℤ
  amplitude : ι → ℂ
  nonzero : ∀ i, amplitude i ≠ 0
  good : ∀ i ∉ bad, amplitude i = 1 ∧ shift i = 0

namespace Standard
variable (S R : Standard ι)

def ratio (u : ℂ) (i : ι) := S.α i * u ^ S.degree i
def factor (u : ℂ) (i : ι) := (1 - S.ratio u i)⁻¹
def scalar (u : ℂ) (i : ι) := S.amplitude i * u ^ S.shift i
def adjust (u : ℂ) := ∏ i ∈ S.bad, S.scalar u i

def shells (u : ℂ) (i : ι) : ℤ → ℂ :=
  Function.extend (fun m : ℕ => S.shift i + m)
    (fun m => S.scalar u i * S.ratio u i ^ m) 0

theorem inject (i : ι) : Function.Injective (fun m : ℕ => S.shift i + m) :=
  fun _ _ h => Nat.cast_injective (add_left_cancel h)

theorem local_zeta {u : ℂ} (i : ι) (h : ‖S.ratio u i‖ < 1) :
    HasSum (S.shells u i) (S.scalar u i * S.factor u i) :=
  (hasSum_extend_zero (S.inject i)).mpr ((hasSum_geometric_of_norm_lt_one h).mul_left _)

def tensor (u : ℂ) : Tensor ι where
  bad := S.bad
  b := S.shells u
  unitMass i hi := by
    have h := (S.inject i).extend_apply (fun m => S.scalar u i * S.ratio u i ^ m)
      (0 : ℤ → ℂ) 0
    simpa [shells, scalar, (S.good i hi).1, (S.good i hi).2] using h

theorem adjust_ne {u : ℂ} (hu : u ≠ 0) : S.adjust u ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (S.nonzero i) (zpow_ne_zero _ hu)

theorem unramified (u : ℂ) (i : ι) (h : i ∉ S.bad) : S.scalar u i = 1 := by
  simp [scalar, (S.good i h).1, (S.good i h).2]

theorem ramified (u : ℂ) (i : ι) (h : S.α i = 0) : S.factor u i = 1 := by
  simp [factor, ratio, h]

theorem normalized {u v : ℂ} (hu : u ≠ 0) (h : HasSum (S.tensor u).mass v)
    (hsmall : ∀ i, ‖S.ratio u i‖ < 1) :
    HasProd (S.factor u) (v / S.adjust u) := by
  have hp := (S.tensor u).factorization h (fun i => S.local_zeta i (hsmall i))
  have hi : HasProd (fun i => (S.scalar u i)⁻¹) (S.adjust u)⁻¹ := by
    unfold adjust
    rw [← Finset.prod_inv_distrib]
    exact hasProd_prod_of_ne_finset_one fun i he => by rw [S.unramified u i he, inv_one]
  rw [div_eq_mul_inv]
  refine (hp.mul hi).congr_fun fun i => ?_
  have hn : S.scalar u i ≠ 0 := mul_ne_zero (S.nonzero i) (zpow_ne_zero _ hu)
  rw [mul_comm (S.scalar u i), mul_assoc, mul_inv_cancel₀ hn, mul_one]

def L (P : ShellPair) (z : ℂ) (δ : ℕ) (u : ℂ) := P.Z (z * u ^ δ) / S.adjust u

def epsilon (q u : ℂ) := R.adjust (q⁻¹ * u⁻¹) / S.adjust u

theorem epsilon_monomial (q u : ℂ) (hq : q ≠ 0) (hu : u ≠ 0) :
    S.epsilon R q u =
      ((∏ i ∈ R.bad, R.amplitude i) * (q⁻¹) ^ (∑ i ∈ R.bad, R.shift i) /
        (∏ i ∈ S.bad, S.amplitude i)) *
      u ^ (-(∑ i ∈ R.bad, R.shift i) - ∑ i ∈ S.bad, S.shift i) := by
  have ep (s : Finset ι) (f : ι → ℤ) (a : ℂ) (ha : a ≠ 0) :
      ∏ i ∈ s, a ^ f i = a ^ (∑ i ∈ s, f i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ ha, ih]
  unfold epsilon adjust scalar
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ep _ _ _ (mul_ne_zero (inv_ne_zero hq) (inv_ne_zero hu)), ep _ _ u hu,
    mul_zpow, zpow_sub₀ hu, zpow_neg, inv_zpow]
  simp only [div_eq_mul_inv, mul_inv, inv_zpow]
  ring

theorem hecke_FE (P : ShellPair) {q z u : ℂ} {δ : ℕ}
    (hq : P.Q = q ^ δ) (h0 : q ≠ 0) (hu : u ≠ 0)
    (hw : z * u ^ δ ≠ 0) (h₁ : 1 - z * u ^ δ ≠ 0) (h₂ : 1 - P.Q * (z * u ^ δ) ≠ 0) :
    S.L P z δ u = S.epsilon R q u * R.L P.dual z⁻¹ δ (q⁻¹ * u⁻¹) := by
  unfold L epsilon
  rw [P.global_FE hq hw h₁ h₂]
  have h := R.adjust_ne (mul_ne_zero (inv_ne_zero h0) (inv_ne_zero hu))
  rw [div_mul_div_comm, mul_comm (R.adjust _), mul_div_mul_right _ _ h]

variable {F A K : Type*} [Field F] [CommRing A] [Algebra F A] [CommGroup K]
  [TopologicalSpace K] [MeasurableSpace K] {D : AdelicData F A} [Countable ι]
  (M : DegreeModel D K) (μ : MeasureTheory.Measure K)
  {deg : (ι →₀ ℤ) → ℤ} (route : ∀ n : ℤ, K → Fˣ → Fiber deg n)

theorem L_euler (P : ShellPair) {u z : ℂ} {f : A → ℂ} {χ : K → ℂ}
    (hf : f ∈ D.S) (hc : P.c = M.coefficient μ f χ) (hu : u ≠ 0)
    (hw : ‖z * u ^ M.δ‖ < 1) (hq : ‖P.Q * (z * u ^ M.δ)‖ < 1)
    (H : UnitIntegrals M μ χ f route (z * u ^ M.δ) (S.tensor u))
    (h : Summable (S.tensor u).mass) (hsmall : ∀ i, ‖S.ratio u i‖ < 1) :
    HasProd (S.factor u) (S.L P z M.δ u) := by
  apply S.normalized hu _ hsmall
  have ht := P.convergence hw hq
  rw [hc] at ht
  apply h.hasSum_iff.mpr
  exact ((h.hasSum.tsum_fiberwise deg).congr_fun
    (degree_sum M μ χ f route _ hf H)).unique ht

end Standard
end Euler

end LanglandsAutomorphic.TateAndAdjoint

