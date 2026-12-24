import Conjectures.Goldbach.DswStepGammaProgression.Oriented
import Conjectures.Goldbach.DswStepGammaProgression.GPCharacters
import Conjectures.Goldbach.DswStepGammaProgression.GPImages

noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime]
variable {π : Perm (Fin m)} {α β : Fin m → Bar p}

open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
variable [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

def scale (c : ℂ_[p]) (U : Block p) : Block p :=
  ⟨_,_,c • U.op,U.nuc.smul c⟩

lemma scale_trace (c : ℂ_[p]) (U : Block p) (j : ℕ) :
    (scale c U).trace j = c^j * U.trace j := by
  change nuclearTrace ((c • U.op)^j) = _
  rw [smul_pow,nuclearTrace_smul]
  rfl

lemma scale_dim (c : ℂ_[p]) (U : Block p) (z : ℂ_[p]) :
    (scale c U).dim z = U.dim (z*c) := GpFruit.Spectrum.mult_smul U.op c z

variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]

def period (n d : ℕ) [LinearOrder (Positions n d)] (hp : 2 ≤ p)
    (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y) : PeriodComplex p :=
  (Stage.cube (Equiv.refl (Positions n d)) hp ht (place_cycle h.based)).total.folded

theorem PeriodTrace (h : Regular b τ x y) (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t))
    (hd : d < n) (hr : Stage.Restored p (Fin t) (Equiv.refl (Positions n d))) :
    Signed (signal b n d τ x y)
      (scale (sign p τ n) (period n d hp ht h).even)
      (scale (sign p τ n) (period n d hp ht h).odd) := by
  intro j hj
  let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
  let C := Stage.cube (Equiv.refl (Positions n d)) hp ht (place_cycle h.based)
  rw [scale_trace,scale_trace,← mul_sub,h.projection hp hd j]
  exact congrArg (sign p τ n ^ j * ·) (((C.total.trace_eq hj).trans
    (C.trace_eq hj)).trans (projected_cycle hp ht hd h.based hr j)).symm

/- The saturated boundary comparison is the restoration argument of
   DswStepPerturbedSawinSum.Complete by @xiao-qiu-qiu, 10423e4295. -/
theorem restored (p : ℕ) [Fact p.Prime] (hd : d < t) :
    Stage.Restored p (Fin t) (Equiv.refl (Positions n d)) := by
  intro π q a hq ha U V hu hv h
  exact Rank.Facial.super_projected (Equiv.refl (Positions n d))
    (by simpa only [Fintype.card_fin]) hq ha hu hv h

theorem signed (h : Regular b τ x y) (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t))
    (hd : d < t) (hn : d < n) :
    Signed (signal b n d τ x y)
      (scale (sign p τ n) (period n d hp ht h).even)
      (scale (sign p τ n) (period n d hp ht h).odd) :=
  PeriodTrace h hp ht hn (restored p hd)

omit [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))] in
theorem finite_signal (h : Regular b τ x y) (hp : 2 ≤ p) (hd : d < t) (s : ℕ) :
    ∃ (r : Finset ℂ_[p]) (a c : ℂ_[p] → ℕ), PowerData (signal b (t+1+s) d τ x y) r a c := by
  let e := Fintype.equivFin (Positions (t+1+s) d)
  let _ : LinearOrder (Positions (t+1+s) d) := LinearOrder.lift' e e.injective
  let _ : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (finSuccEquiv t).symm (finSuccEquiv t).symm.injective
  have ht : 1 ≤ Fintype.card (Fin t) := by rw [Fintype.card_fin];omega
  have hq : 1 ≤ Real.sqrt (p^b:ℕ) :=
    Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (pow_pos (Fact.out : p.Prime).pos _))
  exact (signed h hp ht hd (show d < t+1+s by omega)).finite
    (h.integral (by omega)) hq (h.growth (by omega) (by omega) s)
