
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.GeoCorr.TwistedTrace

/-! Integer-graded bounded cochains. The support window is (a, a+n]. -/
noncomputable section
namespace LFInfra.GeoCorr
open LinearMap
variable {K : Type*} [Field K]

def alternating (a : ℤ) (n : ℕ) (t : ℤ → K) : K :=
  ∑ i ∈ Finset.range n, (-1 : K) ^ (a + i + 1) * t (a + i + 1)

variable (K) (W : ℤ → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

structure Bounded (a : ℤ) (n : ℕ) where
  d : ∀ i, W i →ₗ[K] W (i + 1)
  square : ∀ i, d (i + 1) ∘ₗ d i = 0
  outside : ∀ i, i ≤ a ∨ a + n < i → Subsingleton (W i)

variable {K W} {a : ℤ} {n : ℕ}

namespace Bounded
variable (C : Bounded K W a n)

structure Endomorphism where
  f : ∀ i, Module.End K (W i)
  chain : ∀ i, f (i + 1) ∘ₗ C.d i = C.d i ∘ₗ f i

variable {C} (F G : C.Endomorphism)

structure Homotopy where
  h : ∀ i, W (i + 1) →ₗ[K] W i
  boundary : ∀ i, F.f (i + 1) - G.f (i + 1) =
    C.d i ∘ₗ h i + h (i + 1) ∘ₗ C.d (i + 1)

def Endomorphism.lefschetz (F : C.Endomorphism) : K :=
  alternating a n fun i => trace K _ (F.f i)

theorem homotopy_invariant [∀ i, FiniteDimensional K (W i)] (H : Homotopy F G) :
    F.lefschetz = G.lefschetz := by
  let b (i : ℤ) := (-1 : K) ^ i * trace K _ (H.h i ∘ₗ C.d i)
  have step (i : ℤ) :
      (-1 : K) ^ (i + 1) * trace K _ (F.f (i + 1)) -
      (-1 : K) ^ (i + 1) * trace K _ (G.f (i + 1)) = b (i + 1) - b i := by
    rw [← mul_sub, ← map_sub, H.boundary, map_add, trace_comp_comm' (H.h i) (C.d i)]
    unfold b
    rw [zpow_add₀ (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)), zpow_one]
    ring
  have lo : b a = 0 := by
    have := C.outside a (Or.inl le_rfl)
    have hz : H.h a ∘ₗ C.d a = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
    simp [b, hz]
  have hi : b (a + n) = 0 := by
    have := C.outside (a + n + 1) (Or.inr (lt_add_one _))
    have hz : C.d (a + n) = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
    simp [b, hz]
  apply sub_eq_zero.mp
  unfold Endomorphism.lefschetz alternating
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ Finset.range n, (b (a + ((i + 1 : ℕ) : ℤ)) - b (a + i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using step (a + i)
    _ = 0 := by
      rw [Finset.sum_range_sub (fun i : ℕ => b (a + i))]
      simp [hi, lo]
end Bounded

variable {P S : Type*} [Group P] [MulAction P S] [DecidableEq S]
    {V : ℤ → S → Type*} [∀ i s, AddCommGroup (V i s)] [∀ i s, Module K (V i s)]
    (D : ∀ i, Twist K P (V i))

/-- Equivariant cochain differential on the sum of the fibers. -/
structure Differential (a : ℤ) (n : ℕ) extends Bounded K (fun i => ∀ s, V i s) a n where
  equivariant : ∀ i g, (D (i + 1)).ρ g ∘ₗ d i = d i ∘ₗ (D i).ρ g
  chain : ∀ i, (D (i + 1)).F ∘ₗ d i = d i ∘ₗ (D i).F

namespace Differential
variable {D} (C : Differential D a n)

def fixed : Bounded K (fun i => (D i).ρ.invariants) a n where
  d i := (C.d i).restrict fun x hx g => by
    change ((D (i + 1)).ρ g ∘ₗ C.d i) x = C.d i x
    rw [C.equivariant, comp_apply, hx g]
  square i := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (C.square i) x.val)
  outside i hi := by
    have := C.outside i hi
    exact ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩

def action : C.fixed.Endomorphism where
  f i := (D i).fixedMap
  chain i := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (C.chain i) x.val)

variable [Fintype S] [Fintype P] [CharZero K] [∀ i s, FiniteDimensional K (V i s)]

theorem trace_formula :
    C.action.lefschetz = alternating a n (fun i => (D i).groupSum) ∧
    C.action.lefschetz = alternating a n (fun i => (D i).orbitSum) := by
  constructor
  · exact congrArg (alternating a n) (funext fun i => (D i).projector)
  · exact congrArg (alternating a n) (funext fun i => (D i).stacky)

theorem homotopic_orbit_sum (G : C.fixed.Endomorphism) (H : Bounded.Homotopy C.action G) :
    G.lefschetz = alternating a n (fun i => (D i).orbitSum) :=
  (Bounded.homotopy_invariant _ _ H).symm.trans C.trace_formula.2
end Differential
end LFInfra.GeoCorr
