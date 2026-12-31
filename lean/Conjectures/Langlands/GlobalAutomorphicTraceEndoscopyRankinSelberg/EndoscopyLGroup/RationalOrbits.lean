
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.StableClasses
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

namespace Local
open Matrix

variable {F : Type} [Field F] {E : UnramifiedQuad F}

abbrev GLtwo (F : Type) [Field F] := Matrix.GeneralLinearGroup (Fin 2) F

structure RegularElement (E : UnramifiedQuad F) where
  a : F
  b : F
  norm : quad E.c E.d a b = 1
  regular : b ≠ 0
  k : ℕ
  conductor : E.v b = k

namespace RegularElement
variable (z : RegularElement E)

def gamma : GLtwo F := GeneralLinearGroup.mkOfDetNeZero (mult E.c E.d z.a z.b)
  (by rw [norm_det,z.norm]; exact one_ne_zero)

theorem special : GeneralLinearGroup.det z.gamma = 1 :=
  Units.ext ((norm_det _ _ _ _).trans z.norm)

def rep (g : GLtwo F) : GLtwo F := g * z.gamma * g⁻¹

theorem rep_special (g : GLtwo F) : GeneralLinearGroup.det (z.rep g) = 1 := by
  simp [rep,z.special]

def rational (g h : GLtwo F) := ∃ r : GLtwo F, GeneralLinearGroup.det r = 1 ∧
    r * z.rep g = z.rep h * r

theorem det_centralizer (u : Fˣ) :
    (∃ m : GLtwo F, Commute m z.gamma ∧ GeneralLinearGroup.det m = u) ↔ E.kappa u = 1 := by
  rw [← E.norm_iff]
  constructor
  · rintro ⟨m,h,rfl⟩
    have hm : Commute m.val (mult E.c E.d z.a z.b) := congrArg Units.val h.eq
    refine ⟨m.val 0 0,m.val 1 0,?_⟩
    rw [← norm_det, ← centralizer z.regular m.val hm, GeneralLinearGroup.val_det_apply]
  · rintro ⟨x,y,e⟩
    have ne : (mult E.c E.d x y).det ≠ 0 := by rw [norm_det,e]; exact u.ne_zero
    exact ⟨GeneralLinearGroup.mkOfDetNeZero _ ne,
      Units.ext (mul_commutes E.c E.d x y z.a z.b).eq, Units.ext ((norm_det _ _ _ _).trans e)⟩

theorem transport (g h r : GLtwo F) :
    r * z.rep g = z.rep h * r ↔ Commute (h⁻¹*r*g) z.gamma := by
  unfold rep Commute SemiconjBy
  constructor
  · intro e
    calc
      _ = h⁻¹ * (r * (g * z.gamma * g⁻¹)) * g := by group
      _ = _ := by rw [e]; group
  · intro e
    calc
      _ = h * (h⁻¹*r*g*z.gamma) * g⁻¹ := by group
      _ = _ := by rw [e]; group

def parity (E : UnramifiedQuad F) (g : GLtwo F) := E.kappa (GeneralLinearGroup.det g)

theorem classification (g h : GLtwo F) : z.rational g h ↔ parity E g = parity E h := by
  unfold parity
  rw [eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul, ← z.det_centralizer]
  constructor
  · rintro ⟨r,hr,e⟩
    refine ⟨_,(z.transport g h r).mp e,?_⟩
    simp [hr]
  · rintro ⟨m,hm,e⟩
    refine ⟨h*m*g⁻¹,?_,(z.transport _ _ _).mpr ?_⟩
    · simp only [map_mul, map_inv, e]
      group
    · rw [show h⁻¹*(h*m*g⁻¹)*g = m by group]
      exact hm

def other (E : UnramifiedQuad F) : GLtwo F :=
  GeneralLinearGroup.mkOfDetNeZero (diagonal ![(E.pi : F),1])
    (by simp [det_diagonal,E.pi.ne_zero])

theorem other_parity : parity E (other E) = -1 := by
  have h : GeneralLinearGroup.det (other E) = E.pi := by
    apply Units.ext
    change (diagonal ![(E.pi : F),1]).det = _
    simp [det_diagonal]
  rw [parity,h,E.nontrivial]

theorem exactly_two : ¬ z.rational 1 (other E) ∧ ∀ g, z.rational g 1 ∨ z.rational g (other E) := by
  have h : parity E 1 = 1 := by simp [parity]
  simp only [classification,h,other_parity]
  exact ⟨by decide, fun g => Int.units_eq_one_or _⟩

theorem discriminant :
    (2*z.a + E.c*z.b)^2 - 4 = z.b^2 * (E.c^2-4*E.d) := by
  have h := z.norm
  unfold quad at h
  linear_combination 4*h

theorem depth : E.v ((2*z.a + E.c*z.b)^2 - 4) = 2*(z.k : ℤ) := by
  rw [z.discriminant, E.add _ _ (pow_ne_zero _ z.regular) E.separable, E.discUnit,
    sq, E.add _ _ z.regular z.regular,z.conductor]
  omega

/-- The wedge of a primitive vector with its translate detects exactly
how many edges of its ray are fixed. -/
def wedge (x y : F) : F :=
  x * (z.b*x + (z.a+E.c*z.b)*y) - y * (z.a*x - E.d*z.b*y)

theorem wedge_depth {x y : F} (h : Primitive E.v x y) :
    z.wedge x y ≠ 0 ∧ E.v (z.wedge x y) = z.k := by
  have e : z.wedge x y = z.b * quad E.c E.d x y := by unfold wedge quad; ring
  obtain ⟨hn,hv⟩ := E.residual x y h
  rw [e, E.add _ _ z.regular hn, hv, add_zero, z.conductor]
  exact ⟨mul_ne_zero z.regular hn, rfl⟩

end RegularElement
end Local

end LanglandsGroups.EndoscopyLGroup
