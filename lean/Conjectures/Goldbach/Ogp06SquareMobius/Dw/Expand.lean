import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Weights

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Expand.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Expand the formal derivatives of the phase into one-dimensional and
two-dimensional polynomials. -/
noncomputable section
namespace OGP.Dw.Family
open R40.PAdic R44 R47 Rows Polynomial Module Finset
open R45 (atom)
variable {f : Family} {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (m : f.G → ℕ)
  (good : Good f)

def advance (w : f.Addr) (n : ℕ) := replaceAt none (w none+n) w
theorem plug_base (P : ℤ[X]) (x : f.Store p) (w : f.Addr) :
    plug (f.baseS p) P x w =
      ∑ n ∈ range (P.natDegree+1), P.coeff n • x (advance w n) := by
  have e := eval_shift none x P (w none) w
  rw [replace_id] at e
  exact e

@[simp] theorem advance_none (w : f.Addr) (n : ℕ) : advance w n none = w none+n := replace_self _ _ _
@[simp] theorem advance_some (w : f.Addr) (n : ℕ) (i : f.G ⊕ f.I × Bool) :
    advance w n (some i) = w (some i) :=
  by simp [advance,replaceAt]

theorem advance_ga (w : f.Addr) (n : ℕ) (g : f.G) : advance w n (ga g) = w (ga g) :=
  advance_some _ _ _
theorem advance_ax (w : f.Addr) (n : ℕ) (i : f.I) (a : Bool) :
    advance w n (ax i a) = w (ax i a) := advance_some _ _ _

def evaluatePoly (P : Bi) (F : ℕ → ℕ → ℂ_[p]) :=
  ∑ k ∈ range (P.natDegree+1), ∑ j ∈ range ((P.coeff k).natDegree+1),
    (P.coeff k).coeff j • F k j

theorem op_base (P : Bi) (X : Array2 (f.Store p)) (j k : ℕ) (w : f.Addr) :
    op (plug (f.baseS p)) P (X j) k w =
      evaluatePoly P (fun n l => X j (k+n) (advance w l)) := by
  rw [op_at,Finset.sum_apply]
  exact sum_congr rfl fun _ _ => plug_base _ _ _

variable (F : (f.V → ℤ) → ℂ_[p]) (z : f.V → ℤ)
def terms (v : f.V) := ∑ j, leg (powers m) v D.pi j F z

include good in
theorem terms_ga (g : f.G) :
    terms D m F z (ga g) =
      ∑ n ∈ range ((factor m g).natDegree+1),
        (factor m g).coeff n • (D.pi*2*F (shove z (gm g n))) := by
  unfold terms leg
  rw [power_sum m good (fun u => D.pi * (u (ga g):ℂ_[p]) * F (shove z u))]
  have e (i : f.I) (k j : ℕ) : bm i k j (ga g) = 0 := by simp [bm,atom,ax,ga]
  simp only [e,Nat.cast_zero,mul_zero,zero_mul,smul_zero,sum_const_zero,add_zero]
  rw [sum_eq_single g]
  · apply sum_congr rfl
    intro n _
    rw [show gm g n (ga g) = 2 by simp [gm,atom,ga],Nat.cast_ofNat]
  · intro i _ h
    have d (n : ℕ) : gm i n (ga g) = 0 := by simp [gm,atom,ga,Ne.symm h]
    simp [d]
  simp

include good in
theorem terms_ax (i : f.I) (b : Bool) :
    terms D m F z (ax i b) =
      evaluatePoly (f.pair i).P (fun k n =>
        D.pi * ((if b then widthU i else k : ℕ) : ℂ_[p]) * F (shove z (bm i k n))) := by
  unfold terms leg evaluatePoly
  rw [power_sum m good (fun u => D.pi * (u (ax i b):ℂ_[p]) * F (shove z u))]
  have e (g : f.G) (j : ℕ) : gm g j (ax i b) = 0 := by simp [gm,atom,ax,ga]
  simp only [e,Nat.cast_zero,mul_zero,zero_mul,smul_zero,sum_const_zero,zero_add]
  rw [sum_eq_single i]
  · refine sum_congr rfl fun k _ => sum_congr rfl fun n _ => ?_
    rw [show bm i k n (ax i b) = (if b then widthU i else k) by
      cases b <;> simp [bm,atom,ax]]
  · intro a _ h
    have d (k n : ℕ) : bm a k n (ax i b) = 0 := by simp [bm,atom,ax,Ne.symm h]
    simp [d]
  simp

theorem eval_mul (P : Bi) (F : ℕ → ℕ → ℂ_[p]) (c : ℂ_[p]) :
    evaluatePoly P (fun k n => c * F k n) = c * evaluatePoly P F := by
  simp only [evaluatePoly,mul_sum,mul_smul_comm]

theorem eval_bound (P : Bi) (F : ℕ → ℕ → ℂ_[p]) {n : ℕ} (b : P.natDegree < n) :
    evaluatePoly P F =
    ∑ k ∈ range n, ∑ j ∈ range ((P.coeff k).natDegree+1),
      (P.coeff k).coeff j • F k j := by
  apply sum_subset (range_mono b)
  intro k _ hk
  rw [mem_range] at hk
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  simp

theorem eval_derivative (P : Bi) (F : ℕ → ℕ → ℂ_[p]) :
    evaluatePoly P (fun k n => (k:ℂ_[p]) * F k n) =
      evaluatePoly (derivative P) (fun k n => F (k+1) n) := by
  rw [eval_bound P _ (Nat.lt_succ_of_le (Nat.le_succ _)),
      eval_bound (derivative P) _ (Nat.lt_succ_of_le ((natDegree_derivative_le P).trans (Nat.sub_le _ _)))]
  rw [sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,smul_zero,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro k _
  rw [coeff_derivative,← Nat.cast_succ]
  have e : ((k+1:ℕ) : ℤ[X]) = C ((k+1:ℕ):ℤ) := (map_natCast C _).symm
  rw [e,mul_comm _ (C _),natDegree_C_mul (by positivity)]
  apply sum_congr rfl
  intro n _
  rw [coeff_C_mul,← Int.cast_smul_eq_zsmul ℂ_[p],← Int.cast_smul_eq_zsmul ℂ_[p],
    Int.cast_mul,Int.cast_natCast,smul_eq_mul,smul_eq_mul]
  ring
end OGP.Dw.Family
