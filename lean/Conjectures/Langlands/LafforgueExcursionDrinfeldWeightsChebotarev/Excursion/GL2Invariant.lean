
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.Excursion.Standard
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.Excursion.ExcursionAlgebra


noncomputable section
namespace LFInfra.Excursion

open Matrix
variable {K Γ : Type*} [Field K] [Group Γ] {I : Type} [Finite I]

abbrev GL2 (K : Type*) [Field K] := (Mat2 K)ˣ

/-- The only regular functions for which membership is needed in this specialization. -/
structure GL2Tests (O : Coordinate K (GL2 K)) where
  tr : O.ring Unit
  det : O.ring Unit
  tr_eval : ∀ z, tr.val z = (z ()).val.trace
  det_eval : ∀ z, det.val z = (z ()).val.det

namespace GL2Tests
variable {O : Coordinate K (GL2 K)} (F : GL2Tests O) (P : Pseudo O Γ)

def T (g : Γ) := P.atTuple (fun _ : Unit => g) F.tr
def D (g : Γ) := P.atTuple (fun _ : Unit => g) F.det

private def word (f : O.ring Unit) (w : List I) :=
  O.pull (fun _ : Unit => w) f

private lemma evaluate (f : O.ring Unit) (w : List I) (z : I → Γ) :
    P.atTuple z (word f w) = P.atTuple (fun _ : Unit => (w.map z).prod) f :=
  P.natural (fun _ : Unit => w) z f

private lemma wt (w : List I) (z : I → GL2 K) :
    (word F.tr w).val z = ((w.map z).prod).val.trace :=
  F.tr_eval _

private lemma wd (w : List I) (z : I → GL2 K) :
    (word F.det w).val z = ((w.map z).prod).val.det :=
  F.det_eval _

lemma t_one : F.T P 1 = 2 := by
  have h : word F.tr ([] : List Unit) = 2 := by
    apply Subtype.ext
    funext z
    rw [F.wt]
    change (1 : Mat2 K).trace = 2
    simp
  have q := congrArg (P.atTuple (1 : Unit → Γ)) h
  rw [map_ofNat] at q
  exact (evaluate P F.tr [] (1 : Unit → Γ)).symm.trans q

lemma d_one : F.D P 1 = 1 := by
  have h : word F.det ([] : List Unit) = 1 := by
    apply Subtype.ext
    funext z
    rw [F.wd]
    exact Matrix.det_one
  have q := congrArg (P.atTuple (1 : Unit → Γ)) h
  rw [map_one, evaluate] at q
  exact q

lemma d_mul (g h : Γ) : F.D P (g*h) = F.D P g * F.D P h := by
  have e : word F.det [(0 : Fin 2),1] = word F.det [0] * word F.det [1] := by
    apply Subtype.ext
    funext z
    change _ = (word F.det [0]).val z * (word F.det [1]).val z
    simp [F.wd, det_mul]
  have H := congrArg (P.atTuple ![g,h]) e
  rw [map_mul, evaluate, evaluate, evaluate] at H
  simpa [D] using H

lemma cyclic (g h : Γ) : F.T P (g*h) = F.T P (h*g) := by
  have e : word F.tr [(0 : Fin 2),1] = word F.tr [1,0] := by
    apply Subtype.ext
    funext z
    simp [F.wt, trace_mul_comm (z 0).val]
  have H := congrArg (P.atTuple ![g,h]) e
  rw [evaluate, evaluate] at H
  simpa [T] using H

lemma newton (g : Γ) : 2 * F.D P g = F.T P g ^ 2 - F.T P (g*g) := by
  have e : 2 * F.det = F.tr ^ 2 - word F.tr [(),()] := by
    apply Subtype.ext
    funext z
    change 2 * F.det.val z = F.tr.val z ^ 2 - (word F.tr [(),()]).val z
    rw [F.det_eval, F.tr_eval, F.wt]
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using!
      (Pseudo2.ofMatrix (Units.coeHom (Mat2 K))).newton (z ())
  have H := congrArg (P.atTuple (fun _ : Unit => g)) e
  rw [map_mul, map_ofNat, map_sub, map_pow, evaluate] at H
  simpa [D,T] using H

lemma cubic (g h k : Γ) :
    F.T P (g*h*k) + F.T P (h*g*k) =
    F.T P g * F.T P (h*k) + F.T P h * F.T P (g*k) +
      (F.T P (g*h) - F.T P g * F.T P h) * F.T P k := by
  let t : List (Fin 3) → O.ring (Fin 3) := word F.tr
  have e : t [0,1,2] + t [1,0,2] =
      t [0] * t [1,2] + t [1] * t [0,2] + (t [0,1] - t [0] * t [1]) * t [2] := by
    apply Subtype.ext
    funext z
    simp only [t, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_sub, Pi.add_apply,
      Pi.mul_apply, Pi.sub_apply, F.wt, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, ← mul_assoc]
    exact (Pseudo2.ofMatrix (Units.coeHom (Mat2 K))).cubic (z 0) (z 1) (z 2)
  have H := congrArg (P.atTuple ![g,h,k]) e
  simp only [t, map_add, map_mul, map_sub, evaluate] at H
  simpa [T,mul_assoc] using H

/-- Specialize a group-valued pseudocharacter without assuming a lift to matrices. -/
def specialize : Pseudo2 K Γ where
  t := F.T P
  d := ⟨⟨F.D P, F.d_one P⟩, F.d_mul P⟩
  one := F.t_one P
  cyc := F.cyclic P
  newton := F.newton P
  cubic := F.cubic P

variable {H : Type*} [AddCommGroup H] [Module K H]

theorem excursion_twoLeg [CharZero K] (E : ExcursionSystem O Γ H) (ν : E.algebra →ₐ[K] K)
    (g h : Γ) :
    F.T (E.extract ν) (g*h) + F.T (E.extract ν) (g*h⁻¹) * F.D (E.extract ν) h =
      F.T (E.extract ν) g * F.T (E.extract ν) h :=
  (F.specialize (E.extract ν)).twoLeg g h

/-- From any spectral character with a split regular test, recover the two invariants
in the original field and a completely reducible action on K². -/
theorem lift [CharZero K] (E : ExcursionSystem O Γ H) (ν : E.algebra →ₐ[K] K)
    (s : (F.specialize (E.extract ν)).Split) :
    ∃ ρ : Γ →* GL2 K,
      (∀ g, (ρ g).val.trace = F.T (E.extract ν) g ∧ (ρ g).val.det = F.D (E.extract ν) g) ∧
      (linearRep ((Units.coeHom (Mat2 K)).comp ρ)).IsSemisimpleRepresentation :=
  ⟨s.reconstruct, s.reconstruction⟩

end GL2Tests
end LFInfra.Excursion
