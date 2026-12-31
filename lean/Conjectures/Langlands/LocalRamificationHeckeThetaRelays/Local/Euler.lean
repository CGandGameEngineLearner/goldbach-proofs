import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.WeilDeligne
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace LanglandsBCKit.LocalInterfaces

/-! Intrinsic determinant and inverse Euler polynomial on the full
Weil–Deligne quotient, with geometric Frobenius. -/

noncomputable section
namespace LanglandsBCLocal.Weil

variable {W V : Type*} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  {d : W →* Multiplicative ℤ} {φ : W} {q : ℕ}

namespace Parameter

variable (D : Parameter d φ q V)

def cycles : Submodule ℂ V :=
  Representation.invariants (D.rep.comp d.ker.subtype) ⊓ LinearMap.ker D.monodromy

theorem memCycles (v : V) :
    v ∈ D.cycles ↔ (∀ i : d.ker, D.rep i v = v) ∧ D.monodromy v = 0 := Iff.rfl

theorem stable (v : V) (hv : v ∈ D.cycles) : D.rep φ v ∈ D.cycles := by
  obtain ⟨hi, hn⟩ := (D.memCycles v).mp hv
  apply (D.memCycles _).mpr
  constructor
  · intro i
    let j : d.ker := ⟨_, Subgroup.Normal.conj_mem' (inferInstance : d.ker.Normal)
      i.val i.property φ⟩
    have e : φ * j.val = i.val * φ := by simp only [j, mul_inv_cancel_left, mul_assoc]
    rw [← mul_apply_eq_comp, ← map_mul, ← e, map_mul, mul_apply_eq_comp, hi j]
  · have h := D.atFrobenius v
    rw [hn, map_zero] at h
    have hq := D.property.size
    exact (smul_eq_zero.mp h.symm).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))

def frobenius : Module.End ℂ D.cycles := (D.rep φ).restrict D.stable

def determinant : W →* ℂˣ := (Units.map LinearMap.det).comp D.rep.asGroupHom

variable {D} {E : Parameter d φ q V}

theorem conjugate (e : D.rep.Equiv E.rep) (w : W) :
    e.toLinearEquiv.conj (D.rep w) = E.rep w := by
  apply LinearMap.ext
  intro v
  rw [LinearEquiv.conj_apply_apply]
  have he (x : V) : e.toLinearEquiv (D.rep w x) = E.rep w (e.toLinearEquiv x) :=
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' w) _
  rw [he, LinearEquiv.apply_symm_apply]

theorem determinantEq (h : D.Same E) : D.determinant = E.determinant := by
  obtain ⟨e, _⟩ := h
  apply MonoidHom.ext
  intro w
  apply Units.ext
  change LinearMap.det (D.rep w) = LinearMap.det (E.rep w)
  rw [← conjugate e]
  exact (LinearMap.det_conj (D.rep w) e.toLinearEquiv).symm

theorem mapCycles (e : D.rep.Equiv E.rep)
    (hn : ∀ v, e (D.monodromy v) = E.monodromy (e v)) :
    D.cycles.map e.toLinearEquiv.toLinearMap = E.cycles := by
  ext v
  obtain ⟨v, rfl⟩ := EquivLike.surjective e v
  have hi (i : d.ker) : e (D.rep i v) = E.rep i (e v) :=
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' i) _
  have eq : e v ∈ E.cycles ↔ v ∈ D.cycles := by
    rw [E.memCycles, D.memCycles]
    simp only [← hi, ← hn, (EquivLike.injective e).eq_iff,
      map_eq_zero_iff _ (EquivLike.injective e)]
  rw [eq, Submodule.mem_map]
  exact ⟨fun ⟨w, hw, h⟩ => (EquivLike.injective e h) ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩

variable [FiniteDimensional ℂ V]

def polynomial (D : Parameter d φ q V) : Polynomial ℂ := D.frobenius.charpoly.reverse

theorem polynomialEq (h : D.Same E) : D.polynomial = E.polynomial := by
  obtain ⟨e, hn⟩ := h
  let a := e.toLinearEquiv.ofSubmodules D.cycles E.cycles (mapCycles e hn)
  have hf : a.conj D.frobenius = E.frobenius := by
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := a.surjective v
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact Subtype.ext (LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' φ) x.val)
  change D.frobenius.charpoly.reverse = E.frobenius.charpoly.reverse
  rw [← hf, LinearEquiv.charpoly_conj]

end Parameter

def determinant : Classes d φ q V → W →* ℂˣ :=
  Quotient.lift Parameter.determinant (fun _ _ h => Parameter.determinantEq h)

def polynomial [FiniteDimensional ℂ V] : Classes d φ q V → Polynomial ℂ :=
  Quotient.lift Parameter.polynomial (fun _ _ h => Parameter.polynomialEq h)

theorem polynomialAtZero [FiniteDimensional ℂ V] (X : Classes d φ q V) :
    (polynomial X).eval 0 = 1 := by
  induction X using Quotient.inductionOn with
  | _ D =>
    change D.frobenius.charpoly.reverse.eval 0 = 1
    rw [← D.frobenius.charpoly_toMatrix (Module.Free.chooseBasis ℂ D.cycles),
      Matrix.reverse_charpoly, Matrix.eval_charpolyRev]

end LanglandsBCLocal.Weil
end

end LanglandsBCKit.LocalInterfaces
