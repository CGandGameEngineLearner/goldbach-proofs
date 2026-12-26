import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.FrobeniusRoots
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.LongDivisor.SharpDwork

/-!
# The signed local trace

The characteristic series of the Frobenius permutation is identified by
its traces. Its highest coefficient equals the arithmetic Möbius sign.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Finset Filter TgfqtShortProof Dwork Polynomial LongDivisor

namespace RootTransfer

variable {n p d s : ℕ} [Fact p.Prime]

def liftList (v : Fin n → Geom p) : Fin n → ℂ_[p] := teichLift p ∘ v

theorem lift_perm {v : Fin n → Geom p} {τ : Equiv.Perm (Fin n)}
    {m : ℕ} (hτ : ∀ i, v (τ i) = v i ^ m) :
    ∀ i, liftList v (τ i) = liftList v i ^ m := by
  intro i
  rw [liftList,Function.comp_apply,hτ,teichLift_pow]
  rfl

theorem mobius_value (hd : 1 ≤ d) (hs : 1 ≤ s)
    {f : (FExt p d s)[X]} {v : Fin n → Geom p} (hv : f.map (embed p d s) = rootPoly v)
    {τ : Equiv.Perm (Fin n)} (hτ : ∀ i, v (τ i) = v i ^ (p^(d*s))) (hf : f.IsMonicOfDegree n) :
    (if Function.Injective (liftList v) then
      (-1:ℂ_[p])^n * (perm ℂ_[p] τ).det else 0) = (GFGStep.muZ f : ℂ_[p]) := by
  split
  · rename_i h
    have hi : Function.Injective v := fun i j he => h (congrArg (teichLift p) he)
    have he := zeta_unique (perm_zeta hd hs hv hi hτ hf.monic) (signs_zeta hf.monic)
    rw [← finiteZeta_top,he,Polynomial.coeff_coe,Polynomial.coeff_map,
      ← hf.natDegree_eq,signs_coeff_natDegree hf.monic]
    rfl
  · rename_i h
    have hsf : ¬ Squarefree f := fun hh => h (teichLift_injective.comp ((sf_iff hv).mp hh))
    simp [GFGStep.muZ,hsf]

end RootTransfer
