
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Trace
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FieldSimp

/-! Twisted fixed point sums for variable-rank finite biproducts. -/
noncomputable section
namespace LFInfra.GeoCorr
open LinearMap MulAction
variable {K P S : Type*} [Field K] [Group P]

section
variable {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : Representation K P W) (F : Module.End K W) (h : ∀ g, Commute (ρ g) F)

def onFixed : Module.End K ρ.invariants :=
  F.restrict (p := ρ.invariants) (q := ρ.invariants) fun x hx g => by
    change (ρ g * F) x = F x
    rw [(h g).eq, mul_apply_eq_comp, hx g]

theorem trace_onFixed [FiniteDimensional K W] [Fintype P] [CharZero K] :
    trace K _ (onFixed ρ F h) =
      (Fintype.card P : K)⁻¹ * ∑ g, trace K W (ρ g * F) := by
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
    (Fintype.card P : K) ≠ 0)
  let π := ρ.averageMap.codRestrict ρ.invariants ρ.averageMap_invariant
  have he : onFixed ρ F h = (π ∘ₗ F) ∘ₗ ρ.invariants.subtype := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (ρ.averageMap_id _ (onFixed ρ F h x).property).symm
  rw [he, trace_comp_comm']
  change trace K W (ρ.averageMap * F) = _
  simp only [Representation.averageMap, GroupAlgebra.average, map_smul, map_sum,
    MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one, invOf_eq_inv,
    smul_mul_assoc, Finset.sum_mul, smul_eq_mul]
end

variable [MulAction P S] [DecidableEq S]
variable (K P) (V : S → Type*) [∀ s, AddCommGroup (V s)] [∀ s, Module K (V s)]

/-- The finite direct sum is represented by the dependent product. The two
single-vector laws identify the global maps on every biproduct injection. -/
structure Twist where
  σ : Equiv.Perm S
  compat : ∀ (g : P) s, σ (g • s) = g • σ s
  act : ∀ (g : P) s, V s →ₗ[K] V (g • s)
  step : ∀ s, V s →ₗ[K] V (σ s)
  ρ : Representation K P (∀ s, V s)
  F : Module.End K (∀ s, V s)
  act_single : ∀ g s v, ρ g (Pi.single s v) = Pi.single (g • s) (act g s v)
  step_single : ∀ s v, F (Pi.single s v) = Pi.single (σ s) (step s v)
  equivariant : ∀ g, Commute (ρ g) F

variable {K P V}

def slice (K : Type*) [Field K] (V : S → Type*) [∀ s, AddCommGroup (V s)]
    [∀ s, Module K (V s)] (s : S) : Module.End K (∀ i, V i) :=
  single K V s ∘ₗ proj s

theorem slice_sum [Fintype S] :
    ∑ s, slice K V s = 1 := by
  apply LinearMap.ext
  intro x
  funext i
  rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single i]
  · exact Pi.single_eq_same i (x i)
  · intro j _ h
    exact Pi.single_eq_of_ne (Ne.symm h) (x j)
  · simp

section Assembly
variable [Fintype S]

/-- Assemble fiber arrows without choosing bases or identifications of fibers. -/
def assemble (f : S → S) (a : ∀ s, V s →ₗ[K] V (f s)) : Module.End K (∀ s, V s) :=
  ∑ s, single K V (f s) ∘ₗ (a s ∘ₗ proj s)

theorem assemble_single (f : S → S) (a : ∀ s, V s →ₗ[K] V (f s)) (s : S) (x : V s) :
    assemble f a (Pi.single s x) = Pi.single (f s) (a s x) := by
  rw [assemble, LinearMap.sum_apply, Finset.sum_eq_single s]
  · simp
  · intro i _ h
    simp [Pi.single_eq_of_ne h]
  · simp

/-- Local group and equivariance laws live in the common sum to absorb the
index equalities for 1 • s, (gh) • s, and σ (g • s). -/
def Twist.ofFibers (σ : Equiv.Perm S) (compat : ∀ (g : P) s, σ (g • s) = g • σ s)
    (a : ∀ (g : P) s, V s →ₗ[K] V (g • s)) (b : ∀ s, V s →ₗ[K] V (σ s))
    (unit : ∀ s x, (Pi.single ((1 : P) • s) (a 1 s x) : ∀ i, V i) = Pi.single s x)
    (mul : ∀ (g h : P) s x, (Pi.single ((g*h) • s) (a (g*h) s x) : ∀ i, V i) =
      Pi.single (g • h • s) (a g (h • s) (a h s x)))
    (comm : ∀ (g : P) s x, (Pi.single (g • σ s) (a g (σ s) (b s x)) : ∀ i, V i) =
      Pi.single (σ (g • s)) (b (g • s) (a g s x))) : Twist K P V where
  σ := σ
  compat := compat
  act := a
  step := b
  ρ :=
    { toFun := fun g => assemble (g • ·) (a g)
      map_one' := by
        apply LinearMap.pi_ext
        intro s x
        rw [assemble_single]
        exact unit s x
      map_mul' := by
        intro g h
        apply LinearMap.pi_ext
        intro s x
        rw [mul_apply_eq_comp, assemble_single, assemble_single, assemble_single]
        exact mul g h s x }
  F := assemble σ b
  act_single g := assemble_single _ (a g)
  step_single := assemble_single σ b
  equivariant g := by
    change assemble (g • ·) (a g) * assemble σ b =
      assemble σ b * assemble (g • ·) (a g)
    apply LinearMap.pi_ext
    intro s x
    simp only [mul_apply_eq_comp, assemble_single]
    exact comm g s x
end Assembly

namespace Twist
variable (D : Twist K P V)

def fixedMap := onFixed D.ρ D.F D.equivariant

/-- The diagonal block. On the fixed locus this is the transported g ∘ F_s. -/
def block (g : P) (s : S) : Module.End K (V s) :=
  proj s ∘ₗ ((D.ρ g * D.F) ∘ₗ single K V s)

theorem block_apply (g : P) (s : S) (v : V s) :
    D.block g s v = Pi.single (g • D.σ s) (D.act g (D.σ s) (D.step s v)) s := by
  simp only [block, comp_apply, proj_apply, single_apply, mul_apply_eq_comp,
    D.step_single, D.act_single]

theorem block_zero {g : P} {s : S} (h : g • D.σ s ≠ s) : D.block g s = 0 := by
  apply LinearMap.ext
  intro v
  rw [block_apply]
  exact Pi.single_eq_of_ne (Ne.symm h) _

variable [Fintype S]

theorem move_slice (h : P) (s : S) :
    slice K V (h • s) * D.ρ h = D.ρ h * slice K V s := by
  apply LinearMap.pi_ext
  intro t v
  by_cases e : s = t
  · subst t
    simp [slice, D.act_single]
  · have ne : h • s ≠ h • t := (MulAction.injective h).ne e
    simp [slice, D.act_single, Pi.single_eq_of_ne e,
      Pi.single_eq_of_ne ne]

variable [∀ s, FiniteDimensional K (V s)]

theorem block_trace (g : P) (s : S) :
    trace K _ (D.block g s) = trace K _ ((D.ρ g * D.F) * slice K V s) :=
  trace_comp_comm' _ _

theorem conjugate (h g : P) (s : S) :
    trace K _ (D.block (h * g * h⁻¹) (h • s)) = trace K _ (D.block g s) := by
  have he : (D.ρ (h * g * h⁻¹) * D.F * slice K V (h • s)) * D.ρ h =
      D.ρ h * (D.ρ g * D.F * slice K V s) := by
    rw [mul_assoc, D.move_slice, ← mul_assoc, mul_assoc _ D.F,
      ← (D.equivariant h).eq, ← mul_assoc, ← map_mul]
    simp [mul_assoc]
  rw [block_trace, block_trace]
  have ht := congrArg (trace K (∀ i, V i)) (congrArg (· * D.ρ h⁻¹) he)
  rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one,
    trace_mul_comm K _ (D.ρ h⁻¹), ← mul_assoc, ← map_mul, inv_mul_cancel, map_one,
    one_mul] at ht
  exact ht

def point (g : P) (s : S) : K :=
  if g • D.σ s = s then trace K _ (D.block g s) else 0

omit [Fintype S] [∀ s, FiniteDimensional K (V s)] in
theorem point_eq (g : P) (s : S) :
    D.point g s = trace K _ (D.block g s) := by
  unfold point
  split
  · rfl
  · next h => rw [D.block_zero h, map_zero]

theorem fixed_points (g : P) :
    trace K _ (D.ρ g * D.F) = ∑ s, D.point g s := by
  simp only [point_eq, block_trace, ← map_sum, ← Finset.mul_sum, slice_sum, mul_one]

variable [Fintype P] [CharZero K]

def groupSum : K := (Fintype.card P : K)⁻¹ * ∑ g, ∑ s, D.point g s

theorem projector : trace K _ D.fixedMap = D.groupSum := by
  simp only [fixedMap, trace_onFixed, groupSum, D.fixed_points]

omit [CharZero K] in
theorem transport (h : P) (s : S) :
    (∑ g, D.point g (h • s)) = ∑ g, D.point g s := by
  symm
  apply Fintype.sum_equiv (MulAut.conj h).toEquiv
  intro g
  rw [point_eq, point_eq]
  exact (D.conjugate h g s).symm

def orbitSum : K :=
  let := Fintype.ofFinite (orbitRel.Quotient P S)
  ∑ o : orbitRel.Quotient P S, (Fintype.card (stabilizer P o.out) : K)⁻¹ *
    ∑ g, D.point g o.out

theorem orbit_stabilizer : D.groupSum = D.orbitSum := by
  classical
  let := Fintype.ofFinite (orbitRel.Quotient P S)
  let orbitFinite (s : S) := Fintype.ofFinite (orbit P s)
  unfold groupSum orbitSum
  rw [Finset.sum_comm, ← (selfEquivSigmaOrbits P S).symm.sum_comp, Fintype.sum_sigma,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  change (Fintype.card P : K)⁻¹ *
    (∑ x : orbit P o.out, ∑ g, D.point g x.val) = _
  have hc (x : orbit P o.out) : (∑ g, D.point g x.val) = ∑ g, D.point g o.out := by
    obtain ⟨h, e⟩ := x.property
    rw [← e, D.transport]
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card (orbit P o.out) : K) ≠ 0 := by
    let : Nonempty (orbit P o.out) := ⟨⟨_, mem_orbit_self _⟩⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← card_orbit_mul_card_stabilizer_eq_card_group P o.out, Nat.cast_mul,
    mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hn]

theorem stacky : trace K _ D.fixedMap = D.orbitSum :=
  D.projector.trans D.orbit_stabilizer

end Twist
end LFInfra.GeoCorr
