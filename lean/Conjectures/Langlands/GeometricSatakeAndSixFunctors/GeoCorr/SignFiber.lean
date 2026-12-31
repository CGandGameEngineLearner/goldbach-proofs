
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.GeoCorr.TwistedTrace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section
namespace LFInfra.GeoCorr.SignFiber
open LinearMap

abbrev C := Multiplicative (Fin 2)
abbrev S := Fin 3
def τ : C := Multiplicative.ofAdd 1
def swap := Equiv.swap (0 : S) 1

theorem casesC : ∀ g : C, g = 1 ∨ g = τ := by decide

local instance action : MulAction C S where
  smul g i := if g = 1 then i else swap i
  one_smul := by decide
  mul_smul := by decide



theorem moved : τ • (0 : S) = 1 ∧ τ • (1 : S) = 0 ∧ τ • (2 : S) = 2 := by decide

def sign (g : C) (i : S) : ℚ := if g = τ ∧ i = 2 then -1 else 1

def permute (g : C) : Module.End ℚ (S → ℚ) :=
  LinearMap.pi fun i => sign g i • proj (g • i)

theorem sign_cocycle (g h : C) (i : S) :
    sign (g * h) i = sign g i * sign h (g • i) := by
  rcases casesC g with rfl | rfl <;> rcases casesC h with rfl | rfl <;>
    fin_cases i <;> norm_num [sign, show τ * τ = 1 by decide, show (1 : C) ≠ τ by decide,
      show (1 : C) * τ = τ by decide, moved.1, moved.2.1, moved.2.2]

def ρ : Representation ℚ C (S → ℚ) where
  toFun := permute
  map_one' := by
    apply LinearMap.ext
    intro x
    funext i
    simp [permute, sign, show (1 : C) ≠ τ by decide]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    funext i
    have e : (g * h) • i = h • (g • i) := by rw [mul_comm, mul_smul]
    simp [permute, sign_cocycle, e, mul_assoc]

def flipMap : Module.End ℚ (S → ℚ) := LinearMap.pi fun i => proj (swap i)

theorem act_on_single (g : C) (s : S) (v : ℚ) :
    ρ g (Pi.single s v) = Pi.single (g • s) (sign g s * v) := by
  funext i
  have e : g • i = s ↔ i = g • s := by
    revert g i s
    decide
  change sign g i * (Pi.single s v : S → ℚ) (g • i) = _
  simp only [Pi.single_apply, e]
  split
  · next h =>
    subst i
    have inv : g • s = (2 : S) ↔ s = 2 := by decide +revert
    simp [sign, inv]
  · exact mul_zero _

def exampleTwist : Twist ℚ C (fun _ : S => ℚ) where
  σ := swap
  compat := by decide
  act g s := sign g s • LinearMap.id
  step _ := LinearMap.id
  ρ := ρ
  F := flipMap
  act_single := act_on_single
  step_single s v := by
    funext i
    change (Pi.single s v : S → ℚ) (swap i) = (Pi.single (swap s) v : S → ℚ) i
    simp [Pi.single_apply, show swap i = s ↔ i = swap s by decide +revert]
  equivariant g := by
    apply LinearMap.ext
    intro x
    funext i
    have e : swap (g • i) = g • swap i := by revert g i; decide
    have d : swap i = 2 ↔ i = 2 := by decide +revert
    change sign g i * x (swap (g • i)) = sign g (swap i) * x (g • swap i)
    simp [sign, e, d]

theorem scalar_trace (f : Module.End ℚ ℚ) : trace ℚ ℚ f = f 1 := by
  have e : f = f 1 • LinearMap.id := LinearMap.ext_ring (by simp)
  calc
    _ = trace ℚ ℚ (f 1 • LinearMap.id) := congrArg _ e
    _ = _ := by simp [trace_id]

theorem point_value (g : C) (s : S) :
    exampleTwist.point g s = if g • swap s = s then sign g (swap s) else 0 := by
  rw [Twist.point_eq, scalar_trace, Twist.block_apply]
  change (Pi.single (g • swap s) (sign g (swap s) * 1) : S → ℚ) s = _
  simp only [Pi.single_apply, mul_one, eq_comm (a := s)]

theorem sumC (f : C → ℚ) : ∑ g, f g = f 1 + f τ := by
  rw [← (Multiplicative.ofAdd (α := Fin 2)).sum_comp, Fin.sum_univ_two]
  rfl

theorem twisted_values :
    (∑ s, exampleTwist.point 1 s) = 1 ∧ (∑ s, exampleTwist.point τ s) = 1 := by
  have e0 : swap 0 = 1 := by decide
  have e1 : swap 1 = 0 := by decide
  have e2 : swap 2 = 2 := by decide
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num [show (1 : C) • (0 : S) = 0 by decide, point_value, e0, e1, e2, moved.1, moved.2.1,
    moved.2.2, sign, show (1 : C) ≠ τ by decide]

theorem regression :
    trace ℚ _ exampleTwist.fixedMap = 1 ∧ exampleTwist.groupSum = 1 ∧
      exampleTwist.orbitSum = 1 := by
  have h : exampleTwist.groupSum = 1 := by
    rw [Twist.groupSum, sumC, twisted_values.1, twisted_values.2]
    norm_num [show Fintype.card C = 2 by decide]
  exact ⟨exampleTwist.projector.trans h, h, exampleTwist.orbit_stabilizer.symm.trans h⟩

theorem naive_fails :
    ((Finset.univ.filter fun s => swap s = s).card : ℚ) / Fintype.card C ≠
      trace ℚ _ exampleTwist.fixedMap ∧
    (Fintype.card S : ℚ) / Fintype.card C ≠ trace ℚ _ exampleTwist.fixedMap := by
  rw [regression.1]
  norm_num [show (Finset.univ.filter fun s => swap s = s).card = 1 by decide,
    show Fintype.card C = 2 by decide, show Fintype.card S = 3 by decide]


/-- Even retaining every twist while discarding its fiber weight gives 2. -/
theorem unweighted_twists_fail :
    ((∑ g : C, ∑ s : S, if g • swap s = s then (1 : ℚ) else 0) / Fintype.card C) = 2 ∧
    trace ℚ _ exampleTwist.fixedMap ≠ 2 := by
  rw [sumC, Fin.sum_univ_three, Fin.sum_univ_three, regression.1]
  norm_num [show Fintype.card C = 2 by decide, show swap 0 = 1 by decide,
    show swap 1 = 0 by decide, show swap 2 = 2 by decide, moved.1, moved.2.1, moved.2.2]

end LFInfra.GeoCorr.SignFiber
