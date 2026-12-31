
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.Weil.Swan

/-! Finite inertia Weil–Deligne data in the local geometric convention. -/

noncomputable section
namespace LFInfra.Weil
open Module

/-- A degree-one geometric lift acts on inertia by θ. The relation is
Φ N Φ⁻¹ = q⁻¹ N. No semisimplicity or integrality is imposed. -/
structure WD (k : Type*) [Field k] [CharZero k] (q : ℕ)
    {I : Type*} [Group I] [Finite I] (θ : MulAut I)
    (V : Type*) [AddCommGroup V] [Module k V] [FiniteDimensional k V] where
  size : 1 < q
  ρ : Representation k I V
  Φ : V ≃ₗ[k] V
  N : End k V
  nilpotent : IsNilpotent N
  normalize : ∀ g x, Φ (ρ g x) = ρ (θ g) (Φ x)
  commute : ∀ g x, N (ρ g x) = ρ g (N x)
  geometric : ∀ x, Φ (N x) = (q : k)⁻¹ • N (Φ x)

namespace WD
variable {I : Type*} [Group I] [Finite I] {k : Type*} [Field k] [CharZero k]
  {q : ℕ} {θ : MulAut I} {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {U : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  (D : WD k q θ V) (E : WD k q θ U)

theorem conjugation : D.Φ.conj D.N = (q : k)⁻¹ • D.N := by
  ext x
  rw [LinearEquiv.conj_apply_apply, D.geometric, LinearEquiv.apply_symm_apply]
  rfl

def W : Submodule k V := D.ρ.invariants ⊓ LinearMap.ker D.N

theorem mem_W (x : V) : x ∈ D.W ↔ (∀ g, D.ρ g x = x) ∧ D.N x = 0 := Iff.rfl

theorem stable_invariants (x : V) (hx : x ∈ D.ρ.invariants) : D.Φ x ∈ D.ρ.invariants := by
  intro g
  obtain ⟨s, rfl⟩ := θ.surjective g
  rw [← D.normalize, show D.ρ s x = x from hx s]

theorem stable_W (x : V) (hx : x ∈ D.W) : D.Φ x ∈ D.W := by
  refine ⟨D.stable_invariants x hx.1, ?_⟩
  have h := D.geometric x
  rw [show D.N x = 0 from hx.2, map_zero] at h
  have hn : (q : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans Nat.zero_lt_one D.size))
  exact (smul_eq_zero.mp h.symm).resolve_left (inv_ne_zero hn)

/-- Local geometric Frobenius restricted to inertia-fixed monodromy cycles. -/
def frob : End k D.W := D.Φ.toLinearMap.restrict D.stable_W

theorem stable_N (x : V) (hx : x ∈ D.ρ.invariants) : D.N x ∈ D.ρ.invariants := by
  intro g
  rw [← D.commute, show D.ρ g x = x from hx g]

def fixedN : End k D.ρ.invariants := D.N.restrict D.stable_N

def kerFixedEquiv : LinearMap.ker D.fixedN ≃ₗ[k] D.W where
  toFun x := ⟨x.val.val, x.val.property, congrArg Subtype.val
    (show D.fixedN x.val = 0 from x.property)⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, LinearMap.mem_ker.mpr (Subtype.ext x.property.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def conductor (F : Filtration I) : ℚ :=
  artin F D.ρ + finrank k (LinearMap.range D.fixedN)

theorem conductor_nonneg (F : Filtration I) : 0 ≤ D.conductor F := add_nonneg (artin_nonneg _ _) (Nat.cast_nonneg _)

theorem rank_nullity :
    finrank k (LinearMap.range D.fixedN) + finrank k D.W = finrank k D.ρ.invariants := by
  rw [← D.kerFixedEquiv.finrank_eq, LinearMap.finrank_range_add_finrank_ker]

theorem conductor_eq (F : Filtration I) :
    D.conductor F = swan F D.ρ + finrank k V - finrank k D.W := by
  rw [conductor, artin, defect, ← D.rank_nullity, Nat.cast_add]
  ring

/-- An isomorphism intertwines the inertia action, geometric lift and monodromy. -/
structure Iso where
  e : V ≃ₗ[k] U
  inertia : ∀ g x, e (D.ρ g x) = E.ρ g (e x)
  lift : ∀ x, e (D.Φ x) = E.Φ (e x)
  monodromy : ∀ x, e (D.N x) = E.N (e x)

variable {D E}

theorem Iso.mem_iff (f : D.Iso E) (x : V) : f.e x ∈ E.W ↔ x ∈ D.W := by
  rw [mem_W, mem_W]
  simp only [← f.inertia, ← f.monodromy, f.e.injective.eq_iff, map_eq_zero_iff _ f.e.injective]

def Iso.onW (f : D.Iso E) : D.W ≃ₗ[k] E.W :=
  f.e.ofSubmodules D.W E.W (by
    ext y
    obtain ⟨x, rfl⟩ := f.e.surjective y
    rw [f.mem_iff, Submodule.mem_map]
    exact ⟨fun ⟨z, hz, he⟩ => f.e.injective he ▸ hz,
      fun hx => ⟨x, hx, rfl⟩⟩)

theorem Iso.onW_frob (f : D.Iso E) (x : D.W) : f.onW (D.frob x) = E.frob (f.onW x) :=
  Subtype.ext (f.lift x.val)

variable (D E)

def inertiaEquiv (g : I) : V ≃ₗ[k] V :=
  LinearEquiv.ofLinearMap (D.ρ g) (D.ρ g⁻¹)
    (by change D.ρ g * D.ρ g⁻¹ = 1; rw [← map_mul, mul_inv_cancel, map_one])
    (by change D.ρ g⁻¹ * D.ρ g = 1; rw [← map_mul, inv_mul_cancel, map_one])

/-- Replacing Φ by ρ(i)Φ changes the action on I by inner conjugation. -/
def changeLift (i : I) : WD k q (MulAut.conj i * θ) V where
  size := D.size
  ρ := D.ρ
  Φ := D.Φ.trans (D.inertiaEquiv i)
  N := D.N
  nilpotent := D.nilpotent
  normalize g x := by
    change D.ρ i (D.Φ (D.ρ g x)) = D.ρ (i * θ g * i⁻¹) (D.ρ i (D.Φ x))
    rw [D.normalize, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
      inv_mul_cancel_right]
  commute := D.commute
  geometric x := by
    change D.ρ i (D.Φ (D.N x)) = (q : k)⁻¹ • D.N (D.ρ i (D.Φ x))
    rw [D.geometric, map_smul, D.commute]

theorem changeLift_frob (i : I) : (D.changeLift i).frob = D.frob := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (D.stable_invariants x.val x.property.1) i

/-- Direct sum for a common inertia action of the geometric lift. -/
def sum : WD k q θ (V × U) where
  size := D.size
  ρ := D.ρ.prod E.ρ
  Φ := D.Φ.prodCongr E.Φ
  N := D.N.prodMap E.N
  nilpotent := by
    have pow_prod (n : ℕ) : D.N.prodMap E.N ^ n = (D.N ^ n).prodMap (E.N ^ n) := by
      induction n with
      | zero => rw [pow_zero, pow_zero, pow_zero, LinearMap.prodMap_one]
      | succ n ih => rw [pow_succ, ih, LinearMap.prodMap_mul, pow_succ, pow_succ]
    obtain ⟨m, hm⟩ := D.nilpotent
    obtain ⟨n, hn⟩ := E.nilpotent
    refine ⟨max m n, ?_⟩
    rw [pow_prod, pow_eq_zero_of_le (le_max_left _ _) hm,
      pow_eq_zero_of_le (le_max_right _ _) hn, LinearMap.prodMap_zero]
  normalize g x := Prod.ext (D.normalize g x.1) (E.normalize g x.2)
  commute g x := Prod.ext (D.commute g x.1) (E.commute g x.2)
  geometric x := Prod.ext (D.geometric x.1) (E.geometric x.2)

theorem sum_W : (D.sum E).W = D.W.prod E.W := by
  change (D.ρ.prod E.ρ).invariants ⊓ LinearMap.ker (D.N.prodMap E.N) = _
  rw [invariants_prod, LinearMap.ker_prodMap]
  ext x
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
    fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

def sumEquiv : (D.sum E).W ≃ₗ[k] D.W × E.W :=
  (LinearEquiv.ofEq _ _ (D.sum_W E)).trans (D.W.prodEquiv E.W)

theorem sumEquiv_frob (x : (D.sum E).W) :
    D.sumEquiv E ((D.sum E).frob x) = D.frob.prodMap E.frob (D.sumEquiv E x) := rfl

theorem conductor_sum (F : Filtration I) :
    (D.sum E).conductor F = D.conductor F + E.conductor F := by
  rw [conductor_eq, conductor_eq, conductor_eq, (D.sumEquiv E).finrank_eq,
    finrank_prod, finrank_prod, Nat.cast_add, Nat.cast_add]
  change swan F (D.ρ.prod E.ρ) + _ - _ = _
  rw [swan_prod]
  ring

end WD
end LFInfra.Weil
