
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.LLCLocalFactors
import Mathlib.Algebra.Polynomial.Eval.Defs


/-!
# Separating noncuspidal parameters

Twist by the inverse inertial character and test at the inverse Frobenius
eigenvalue. Equal Euler polynomials and determinant leave only the
regular quadratic case, where the Gauss sums are needed.
-/


noncomputable section
namespace LanglandsGaloisGeo.LLCGL2Hitchin.DepthZero
open Polynomial
variable {q : ℕ} {K : Type*} [Field K] {b : Scale q K}
variable {G : GaussData q K}

def probe (x : Tame q K) : Tame q K := (1, x.2⁻¹)

theorem euler_probe (hg : G.wild = 0) (x y : Tame q K) :
    eval (x.1⁻¹).val (euler G (y * probe x)) = 0 ↔ x = y := by
  by_cases h : y.2 = x.2
  · have hu : conductor G (y * probe x).2 = 0 := by simp [probe, conductor, hg, h]
    rw [euler, ite_eq_left hu, eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero]
    change 1 = (y.1 * 1).val * (x.1⁻¹).val ↔ _
    rw [mul_one, ← Units.val_mul]
    constructor
    · intro e
      exact Prod.ext (mul_inv_eq_one.mp (Units.ext e.symm)).symm h.symm
    · rintro rfl
      simp
  · have hu : conductor G (y * probe x).2 = 1 := by
      simp [probe, conductor, hg, mul_inv_eq_one, h]
    have hne : x ≠ y := fun e => h (congrArg Prod.snd e.symm)
    rw [euler, hu]
    simp [hne]

def visible (b : Scale q K) (x : Tame q K) : Parameter q K → Prop
  | .split p => x ∈ p
  | .special y => x = y * ur b.t⁻¹
  | .induced _ => False

theorem visible_iff (b : Scale q K) (hg : G.wild = 0) (x : Tame q K)
    (σ : Parameter q K) : visible b x σ ↔
      eval (x.1⁻¹).val (arithmeticLInv b G (σ.twist (probe x))) = 0 := by
  rcases σ with p | y | d
  · induction p using Sym2.ind with
    | _ y z =>
      change x ∈ s(y, z) ↔ eval _ (euler G (y * probe x) * euler G (z * probe x)) = 0
      rw [Sym2.mem_iff, eval_mul, mul_eq_zero, euler_probe hg, euler_probe hg]
  · rw [Parameter.twist, arithmeticLInv, mul_right_comm, euler_probe hg, visible]
  · simp [visible, Parameter.twist, arithmeticLInv]

theorem split_ne_special (b : Scale q K) (p : Sym2 (Tame q K)) (y : Tame q K)
    (hd : p.mul = y ^ 2) (hv : ∀ x, x ∈ p ↔ x = y * ur b.t⁻¹) : False := by
  have ep : p = s(y * ur b.t⁻¹, y * ur b.t⁻¹) := by
    apply Sym2.ext
    intro x
    rw [hv, Sym2.mem_iff, or_self]
  rw [ep, Sym2.mul_mk, ← sq, mul_pow] at hd
  have he : (ur b.t⁻¹ : Tame q K) ^ 2 = 1 :=
    mul_left_cancel (hd.trans (mul_one (y ^ 2)).symm)
  have ht : b.t⁻¹ ^ 2 = 1 := congrArg Prod.fst he
  rw [inv_pow, inv_eq_one] at ht
  exact b.sep (by rw [ht, one_mul])

theorem recover (b : Scale q K) (hg : G.wild = 0) (σ τ : Parameter q K)
    (hd : determinant σ = determinant τ)
    (hL : ∀ a, arithmeticLInv b G (σ.twist a) = arithmeticLInv b G (τ.twist a)) :
    σ = τ ∨ ∃ d e, σ = .induced d ∧ τ = .induced e := by
  have hv (x : Tame q K) : visible b x σ ↔ visible b x τ := by
    rw [visible_iff b hg, visible_iff b hg, hL]
  rcases σ with p | y | d <;> rcases τ with r | z | e
  · exact Or.inl (congrArg Parameter.split (Sym2.ext hv))
  · exact (split_ne_special b p z hd hv).elim
  · obtain ⟨⟨u, v⟩, hp⟩ := Sym2.mk_surjective p
    exact ((hv u).mp (by rw [visible, ← hp]; exact Sym2.mem_iff.mpr (.inl rfl))).elim
  · exact (split_ne_special b r y hd.symm (fun x => (hv x).symm)).elim
  · exact Or.inl (congrArg Parameter.special (mul_right_cancel ((hv _).mp rfl)))
  · exact ((hv _).mp rfl).elim
  · obtain ⟨⟨u, v⟩, hr⟩ := Sym2.mk_surjective r
    exact ((hv u).mpr (by rw [visible, ← hr]; exact Sym2.mem_iff.mpr (.inl rfl))).elim
  · exact ((hv _).mpr rfl).elim
  · exact Or.inr ⟨d, e, rfl, rfl⟩

/-- Determinant fixes the extension uniformizer and the restriction.
Coefficient comparison recovers all twisted extension Gauss sums. -/
theorem recover_induced (b : Scale q K) (hg : G.wild = 0) (d e : Regular q K)
    (hd : inducedDet d = inducedDet e)
    (hε : ∀ a, arithmeticEpsilon b G ((Parameter.induced d).twist a) =
      arithmeticEpsilon b G ((Parameter.induced e).twist a)) :
    d.1 = e.1 ∧ d.2.restrict = e.2.restrict ∧
      ∀ a, G.extension (d.2.twist a) = G.extension (e.2.twist a) := by
  have hv : -d.1 = -e.1 := congrArg Prod.fst hd
  have h : d.1 = e.1 := neg_injective hv
  refine ⟨h, congrArg Prod.snd hd, fun a => ?_⟩
  have ht := congrArg (eval (1 : K)) (hε (1, a))
  simp [Parameter.twist, arithmeticEpsilon, inducedEpsilon, Regular.twist, extConductor,
    hg, h] at ht
  exact ht

end LanglandsGaloisGeo.LLCGL2Hitchin.DepthZero
