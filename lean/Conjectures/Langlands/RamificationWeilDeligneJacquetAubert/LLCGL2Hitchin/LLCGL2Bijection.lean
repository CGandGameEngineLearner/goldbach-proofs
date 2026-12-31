
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.LLCTameParameters



/-!
# Rank two depth-zero parameter correspondence

The two inductive types are labels. No smooth representation or LLC theorem
on actual representations is assumed by either type. The extra character
family on the automorphic side is essential even for the trivial character.
-/


noncomputable section
namespace LanglandsGaloisGeo.LLCGL2Hitchin.DepthZero

variable (q : ℕ) (K : Type*) [Field K]

/-- A square root of q for normalized parabolic induction. -/
structure Scale where
  t : Kˣ
  sq_eq : (t.val : K) ^ 2 = (q : K)
  sep : t ^ 2 * t ^ 2 ≠ 1

inductive Parameter
  | split (p : Sym2 (Tame q K))
  | special (x : Tame q K)
  | induced (d : Regular q K)

variable {q K}

def ur (z : Kˣ) : Tame q K := (z, 1)

def boundary (b : Scale q K) (x : Tame q K) :=
  s(x * ur b.t, x * ur b.t⁻¹)

theorem boundary_injective (b : Scale q K) : Function.Injective (boundary b) := by
  intro x y h
  unfold boundary at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h, _⟩ | ⟨h, h'⟩
  · exact mul_right_cancel h
  · have h₁ : x.1 * b.t = y.1 * b.t⁻¹ := congrArg Prod.fst h
    have h₂ : x.1 * b.t⁻¹ = y.1 * b.t := congrArg Prod.fst h'
    have e₁ : x.1 * b.t ^ 2 = y.1 := by rw [sq, ← mul_assoc, h₁, inv_mul_cancel_right]
    have e₂ : y.1 * b.t ^ 2 = x.1 := by rw [sq, ← mul_assoc, ← h₂, inv_mul_cancel_right]
    exfalso
    apply b.sep
    apply mul_left_cancel (a := x.1)
    rw [← mul_assoc, e₁, e₂, mul_one]

theorem boundary_iff (b : Scale q K) (x y : Tame q K) :
    (∃ z, boundary b z = s(x, y)) ↔ x = y * ur (b.t ^ 2) ∨ y = x * ur (b.t ^ 2) := by
  have h (z : Tame q K) : z * ur b.t⁻¹ * ur (b.t ^ 2) = z * ur b.t := by
    change (z.1 * b.t⁻¹ * b.t ^ 2, z.2 * 1 * 1) = (z.1 * b.t, z.2 * 1)
    rw [sq, ← mul_assoc, inv_mul_cancel_right, mul_one]
  constructor
  · rintro ⟨z, hz⟩
    unfold boundary at hz
    rw [Sym2.eq_iff] at hz
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (h z).symm
    · exact Or.inr (h z).symm
  · have e (z : Tame q K) : boundary b (z * ur b.t) = s(z * ur (b.t ^ 2), z) := by
      have a : ur b.t * ur b.t = (ur (b.t ^ 2) : Tame q K) := by simp [ur, sq]
      have c : ur b.t * ur b.t⁻¹ = (1 : Tame q K) := by
        change (b.t * b.t⁻¹, (1 : inertia q K) * 1) = (1, 1)
        rw [mul_inv_cancel, one_mul]
      rw [boundary, mul_assoc, mul_assoc z (ur b.t) (ur b.t⁻¹), a, c, mul_one]
    rintro (rfl | rfl)
    · exact ⟨_, e _⟩
    · exact ⟨_, (e _).trans Sym2.eq_swap⟩

def Principal (b : Scale q K) := {p : Sym2 (Tame q K) // ∀ x, boundary b x ≠ p}

inductive Label (b : Scale q K)
  | character (x : Tame q K)
  | principal (p : Principal b)
  | steinberg (x : Tame q K)
  | cuspidal (d : Regular q K)

variable {b : Scale q K}

def correspond : Label b → Parameter q K
  | .character x => .split (boundary b x)
  | .principal p => .split p.val
  | .steinberg x => .special x
  | .cuspidal d => .induced (rectify d)

theorem correspond_injective : Function.Injective (correspond (b := b)) := by
  intro x y h
  cases x <;> cases y <;> simp only [correspond, Parameter.split.injEq,
    Parameter.special.injEq, Parameter.induced.injEq, Label.character.injEq,
    Label.principal.injEq, Label.steinberg.injEq, Label.cuspidal.injEq,
    reduceCtorEq] at h ⊢
  · exact boundary_injective b h
  · rename_i a p
    exact p.property a h
  · rename_i p a
    exact p.property a h.symm
  · exact Subtype.ext h
  · exact h
  · simpa only [rectify_twice] using congrArg rectify h

theorem correspond_surjective : Function.Surjective (correspond (b := b)) := by
  rintro (p | x | d)
  · by_cases h : ∃ x, boundary b x = p
    · obtain ⟨a, rfl⟩ := h
      exact ⟨.character a, rfl⟩
    · exact ⟨.principal ⟨p, fun x hx => h ⟨x, hx⟩⟩, rfl⟩
  · exact ⟨.steinberg x, rfl⟩
  · exact ⟨.cuspidal (rectify d), congrArg Parameter.induced (rectify_twice d)⟩

def parameterEquiv (b : Scale q K) : Label b ≃ Parameter q K :=
  Equiv.ofBijective correspond ⟨correspond_injective, correspond_surjective⟩

def Principal.twist (p : Principal b) (a : Tame q K) : Principal b := by
  refine ⟨p.val.map (· * a), fun x hx => p.property (x * a⁻¹) ?_⟩
  have e := congrArg (Sym2.map (· * a⁻¹)) hx
  have h : (p.val.map (· * a)).map (· * a⁻¹) = p.val := by
    induction p.val using Sym2.ind with
    | _ u v => simp
  rw [h] at e
  rw [← e, boundary, boundary, Sym2.map_mk, mul_right_comm x a⁻¹, mul_right_comm x a⁻¹]

def Label.twist (a : Tame q K) : Label b → Label b
  | .character x => .character (x * a)
  | .principal p => .principal (p.twist a)
  | .steinberg x => .steinberg (x * a)
  | .cuspidal d => .cuspidal (d.twist a)

def Parameter.twist (a : Tame q K) : Parameter q K → Parameter q K
  | .split p => .split (p.map (· * a))
  | .special x => .special (x * a)
  | .induced d => .induced (d.twist a)

theorem correspond_twist (π : Label b) (a : Tame q K) :
    correspond (π.twist a) = (correspond π).twist a := by
  cases π with
  | character x =>
    simp only [Label.twist, correspond, Parameter.twist, boundary, Sym2.map_mk,
      mul_right_comm x a]
  | principal p => rfl
  | steinberg x => rfl
  | cuspidal d => exact congrArg Parameter.induced (rectify_twist d a)

def central : Label b → Tame q K
  | .character x | .steinberg x => x ^ 2
  | .principal p => p.val.mul
  | .cuspidal d => restriction d

def determinant : Parameter q K → Tame q K
  | .split p => p.mul
  | .special x => x ^ 2
  | .induced d => inducedDet d

theorem determinant_central (π : Label b) : determinant (correspond π) = central π := by
  cases π with
  | character x =>
    rw [correspond, determinant, boundary, Sym2.mul_mk, central, sq, mul_mul_mul_comm]
    have h : ur b.t * ur b.t⁻¹ = (1 : Tame q K) := by
      change (b.t * b.t⁻¹, (1 : inertia q K) * 1) = (1, 1)
      rw [mul_inv_cancel, one_mul]
    rw [h, mul_one]
  | principal p => rfl
  | steinberg x => rfl
  | cuspidal d => simp [correspond, determinant, inducedDet, central, rectify, restriction]

theorem determinant_twist (σ : Parameter q K) (a : Tame q K) :
    determinant (σ.twist a) = determinant σ * a ^ 2 := by
  rcases σ with (p | x | d)
  · induction p using Sym2.ind with
    | _ x y => exact (mul_mul_mul_comm x a y a).trans (by rw [sq]; rfl)
  · exact mul_pow x a 2
  · exact inducedDet_twist d a

theorem central_twist (π : Label b) (a : Tame q K) :
    central (π.twist a) = central π * a ^ 2 := by
  rw [← determinant_central, correspond_twist, determinant_twist, determinant_central]

end LanglandsGaloisGeo.LLCGL2Hitchin.DepthZero
