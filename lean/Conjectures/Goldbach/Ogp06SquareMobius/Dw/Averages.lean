import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Moments
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.C01

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Averages.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

-- SPDX-License-Identifier: Apache-2.0
-- Adapted and generalized from the Goldbach-Proofs contributors'
-- RedTeamAHeckeProgressionMoments, blocks B01–B05.

namespace OGP.Dw
open R44 R40.PAdic Finset Filter Topology
open R45 hiding Axis Seed home Blocks Big Term inside torus gain tie amp home_cost amp_cost machine BigKey depth depth_step falls big_pushes elevate
open R46 (pick rule_one has_read rawCut raw_limit)
open R47 hiding band_shove core_ready curve_link wide_link
open R48 (High Cycle high_get diff_null direct_zero)
open R28Linear R41 R40.PAdic.Scale
open R42 R43 R40

-- Bound
section
noncomputable section
variable {Ω : Spec}
open R40 R28Linear Finset
variable {p : ℕ} [hp : Fact p.Prime]
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
theorem individual_bound {z : ℂ} (h : IsPrimitiveRoot z p) {a : ZMod p}
    (ha : a ≠ 0) (k : ℕ) :
    ‖moment Ω (fieldGrid F) (twisted h F a) k‖ ≤
      Real.sqrt ((Fintype.card F : ℝ)^((dim Ω)*k+(dim Ω+2))) := by
  have c : a.val.Coprime p :=
    ZMod.val_coe_unit_coprime (Units.mk0 a ha)
  have he := h.pow_of_coprime _ c
  have t : twisted h F a = (absolute he F : F → ℂ) := by
    funext x
    rw [twist_pow,absolute_apply]
  apply Real.le_sqrt_of_sq_le
  rw [t,Complex.sq_norm]
  have b := moment_bound standard Ω (fieldGrid F) (usable he) k
  rw [wtGrid] at b
  exact b
theorem averaged_bound (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] (k : ℕ) :
    (averaged Ω p F k : ℝ)^2 ≤ ((p:ℝ)-1)^2 * (Fintype.card F:ℝ)^((dim Ω)*k+(dim Ω+2)) := by
  obtain ⟨z,h⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ p
  have e : ‖(averaged Ω p F k : ℂ)‖ ≤ ((p:ℝ)-1)*Real.sqrt ((Fintype.card F:ℝ)^((dim Ω)*k+(dim Ω+2))) := by
    rw [← moment_twist h Ω]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun i hi => individual_bound (Ω:=Ω) F h (mem_erase.mp hi).1 k)).trans
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
      nsmul_eq_mul,Nat.cast_sub (Fact.out : p.Prime).pos,Nat.cast_one]
  have f := pow_le_pow_left₀ (norm_nonneg _) e 2
  rw [mul_pow,Real.sq_sqrt (by positivity),← Complex.ofReal_intCast,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at f
  exact f
def broad (Ω : Spec) (p : ℕ) [Fact p.Prime] (k m : ℕ) := averaged Ω p (GaloisField p m) k
theorem wide_bound (k m : ℕ) (hm : 0 < m) :
    (broad Ω p k m : ℝ)^2 ≤ ((p:ℝ)-1)^2 * ((p:ℝ)^((dim Ω)*k+(dim Ω+2)))^m := by
  have b := averaged_bound (Ω:=Ω) p (GaloisField p m) k
  rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hm.ne',Nat.cast_pow,pow_right_comm] at b
  exact b
end
end

-- Integral
section
noncomputable section
variable {Ω : Spec}
open R40 Filter Topology Finset
variable {p : ℕ} [hp : Fact p.Prime] (D : PAdic.Scale p)
theorem both_sides (Ω : Spec) (large : 5 ≤ p) :
    ∃ E : ZMod p → PAdic.Scale p, E 1 = D ∧
      ∀ k n : ℕ, 0 < n →
      ∑ a ∈ univ.erase (0:ZMod p), moment Ω (fieldGrid (GaloisField p n))
        (absolute ((E a).unity_primitive large) (GaloisField p n)) k =
        (broad Ω p k n : ℂ_[p]) := by
  have ex (a : ZMod p) : ∃ E : PAdic.Scale p, (a=1 → E=D) ∧
      (a ≠ 0 → E.unity = D.unity^a.val) := by
    by_cases e : a=1
    · exact ⟨D,fun _ => rfl,fun _ => by rw [e,ZMod.val_one,pow_one]⟩
    by_cases f : a=0
    · exact ⟨D,fun _ => rfl,fun g => False.elim (g f)⟩
    obtain ⟨E,h⟩ := D.turn large f
    exact ⟨E,fun g => False.elim (e g),fun _ => h⟩
  choose E h using ex
  refine ⟨E,(h 1).1 rfl,?_⟩
  intro k n _
  unfold broad
  rw [← moment_twist (D.unity_primitive large) Ω]
  apply sum_congr rfl
  intro a ha
  have e : twisted (D.unity_primitive large) (GaloisField p n) a =
      (absolute ((E a).unity_primitive large) (GaloisField p n) : GaloisField p n → ℂ_[p]) := by
    funext x
    rw [twist_pow,absolute_apply,(h a).2 (mem_erase.mp ha).1]
  rw [e]
end
end

-- Growth
section
noncomputable section
variable {Ω : Spec}
open R40.PAdic R41 R42 R43
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
theorem wide_spectrum :
    ∃ Z : ZMod p → Scale p, Z 1=D ∧ ∀ k : ℕ, Expands (broad Ω p (k+1)) (bigIndex k h Z) := by
  have l : 5 ≤ p := by omega
  obtain ⟨Z,e,t⟩ := both_sides D Ω l
  refine ⟨Z,e,fun k => ?_⟩
  let f (a : ZMod p) (n : ℕ) :=
    moment Ω (R40.fieldGrid (GaloisField p n))
      (absolute ((Z a).unity_primitive l) (GaloisField p n)) (k+1)
  let b (a : ZMod p) (z : ℂ_[p]) := ((machine k h).euler (Z a) z:ℂ_[p])
  have v := Expansion.sum (univ.erase 0) f b (fun a _ => moments (Z a) k h)
  apply agree v
  · intro n hn
    rw [Finset.sum_apply]
    exact t _ n hn
  intro z _
  simp only [Finset.sum_apply,b,bigIndex,Int.cast_sum]
end
end

-- Amplification
section
noncomputable section
variable {Ω : Spec}
open Module Module.End Finset
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
def HasRoot (z : ℂ_[p]) :=
  ∃ x : Box ℂ_[p] (Tile Ω), x≠0 ∧ R48.Cycle (curveChart h) D x ∧ (curveChart h).frob D x=z • x
theorem sends {a : ℂ_[p] → ℤ} (b : ∀ z≠0, a z<0 → HasRoot D h z) : Sends a (broad Ω p) := by
  obtain ⟨Z,e,t⟩ := wide_spectrum D h
  intro n
  refine ⟨n+1,Nat.le_succ _,bigIndex n h Z,t n,fun z hz m => ?_⟩
  obtain ⟨x,r,w,g⟩ := b z hz m
  exact sent_weight D h hz e n w g r
end
end

end OGP.Dw
