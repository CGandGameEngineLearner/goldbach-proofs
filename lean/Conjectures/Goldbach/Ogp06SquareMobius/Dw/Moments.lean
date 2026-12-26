import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Lift

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Moments.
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

-- GeneralPhase
section
open R28Linear
noncomputable section
variable {Ω : Spec}
variable {I A R : Type} [Field I] [Field A] [CommRing R] [LinearOrder R]
abbrev dim (Ω : Spec) := Fintype.card Ω.Axis
def eqv (Ω : Spec) : Ω.Axis ≃ Fin (dim Ω) := Fintype.equivFin _
def mainPhase (Ω : Spec) (z : Fin (dim Ω) → I) := R45.phase Ω.home (z ∘ eqv Ω)
def perturb (Ω : Spec) (b : I) (z : Fin (dim Ω) → I) :=
  mainPhase Ω z + b * coordinates (dim Ω) (fun i => (z i)^(18*(Ω.d+1)))
def liftPhase (Ω : Spec) (k : Nat) (b : I) (z : Fin k → Fin (dim Ω) → I) :=
  b^7 + rowsPhase (blockDot (dim Ω)) (perturb Ω) b k (fun _ => 0) z
def moment (Ω : Spec) [DecidableEq I] (D : Grid I) (χ : I → A) (k : Nat) :=
  sigma D.points fun b => if b = 0 then 0 else
    sigma (vectorGrid (vectorGrid D (dim Ω)) k).points fun z => χ (liftPhase Ω k b z)
variable [DecidableEq I] (M : StarModel A R) {χ : I → A}
theorem moment_eq (Ω : Spec) (D : Grid I) (e : Additive M χ) (k : Nat) :
    moment Ω D χ k = amplified D (vectorGrid D (dim Ω)) (blockDot (dim Ω)) χ (perturb Ω)
      (fun b => b^7) (fun _ => 0) k := by
  unfold moment amplified liftPhase
  apply congrArg (sigma D.points)
  funext b
  simp only [e.plus,sLeft,M.rowsPhaseTrace _ e]
variable [IsStrictOrderedRing R]
theorem moment_bound (Ω : Spec) (D : Grid I) (e : Additive M χ) (k : Nat) :
    M.sq (moment Ω D χ k) ≤ (weight D R)^((dim Ω)*k+(dim Ω+2)) := by
  classical
  rw [moment_eq M Ω D e]
  exact M.amplifiedBound D (vectorGrid D (dim Ω)) e (blockDotSpans (dim Ω)) _ _ _ _ (dim Ω) (vectorSize D (dim Ω))
end
end

-- Consecutive
section
noncomputable section
variable {Ω : Spec}
open R40.PAdic.Scale
variable {F : Type} [Field F]
open R28Linear
theorem adjacent {k : ℕ} (b : F) (a : Fin (dim Ω) → F) (x : Fin (k+1) → Fin (dim Ω) → F) :
    rowsPhase (blockDot (dim Ω)) (perturb Ω) b (k+1) a x =
      b*blockDot (dim Ω) a (x 0) + (∑ i, perturb Ω b (x i)) +
        ∑ i : Fin k, b*blockDot (dim Ω) (x i.castSucc) (x i.succ) := by
  induction k generalizing a with
  | zero =>
    simp [rowsPhase]
  | succ k ih =>
    rw [Fin.sum_univ_succ (n:=k),Fin.sum_univ_succ (n:=k+1),rowsPhase,ih]
    simp only [Fin.castSucc_zero,Fin.succ_castSucc]
    abel
end
end

-- GeneralBoard
section
noncomputable section
variable {Ω : Spec}
open R40.PAdic.Scale R28Linear
variable {F : Type} [Field F] {k p : ℕ}
abbrev Stack (Ω : Spec) (k : ℕ) (F : Type) := Fin (k+1) → Fin (dim Ω) → F
def board (b : F) (x : Stack Ω k F) : Big Ω k → F
  | none => b
  | some (i,v) => x i (eqv Ω v)
def cells (Ω : Spec) (k : ℕ) (F : Type) [Field F] : F × Stack Ω k F ≃ (Big Ω k → F) where
  toFun z := board z.1 z.2
  invFun f := (f none,fun i a => f (some (i,(eqv Ω).symm a)))
  left_inv := by
    rintro ⟨b,x⟩
    simp [board]
  right_inv := by
    intro f
    funext j
    cases j with
    | none => rfl
    | some v => simp [board]
theorem keep_board {K : Type} [Field K] [DecidableEq F] (b : F) (x : Stack Ω k F) :
    allowedValue torus K (board b x)=if b=0 then 0 else 1 := by
  rw [allowedValue,Fintype.prod_option]
  simp [board,keep,torus]
theorem inside_term (b : F) (x : Stack Ω k F) (i : Fin (k+1)) :
    (∑ j, monomial (amp (Sum.inl (i,j))) (board b x)) = mainPhase Ω (x i) := by
  simp only [amp,spread_mono]
  rfl
theorem pure_term (b : F) (x : Stack Ω k F) (i : Fin (k+1)) :
    (∑ v, monomial (amp (Sum.inr (Sum.inl (i,v)))) (board b x)) =
      b * coordinates (dim Ω) (fun j => (x i j)^(18*(Ω.d+1))) := by
  rw [coordinate_sum,← (eqv Ω).sum_comp,Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  rw [amp,monomial_add,monomial_atom,monomial_atom,pow_one]
  rfl
theorem tie_term (b : F) (x : Stack Ω k F) (i : Fin k) :
    (∑ v, monomial (tie i v) (board b x)) =
      b * blockDot (dim Ω) (x i.castSucc) (x i.succ) := by
  rw [dot_sum,← (eqv Ω).sum_comp,Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [tie,monomial_add,monomial_atom,pow_one,mul_assoc]
  rfl
end
end

-- AmplifierTrace
section
noncomputable section
variable {Ω : Spec}
open R40.PAdic.Scale R28Linear
variable {F : Type} [Field F] {k p : ℕ}
open R41 R40.PAdic
theorem amp_eq (b : F) (x : Stack Ω k F) :
    phase amp (board b x) = liftPhase Ω (k+1) b x := by
  have z : blockDot (dim Ω) (fun _ => 0) (x 0) = 0 := by rw [dot_sum];simp
  rw [phase,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_unique,inside_term,pure_term]
  have w (i : Fin k) : (∑ v, monomial (amp (.inr (.inr (.inl (i,v))))) (board b x)) =
      b*blockDot (dim Ω) (x i.castSucc) (x i.succ) := tie_term b x i
  have y : monomial (amp (.inr (.inr (.inr default)))) (board b x) = b^7 := by
    rw [amp,monomial_atom]
    rfl
  simp only [w,y,liftPhase,adjacent,z,mul_zero,zero_add,perturb,sum_add_distrib]
  abel
variable [hp : Fact p.Prime] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
  {z : ℂ_[p]} (h : IsPrimitiveRoot z p)
theorem finite_eq (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] (k : ℕ) :
    finiteSum torus (@amp Ω k) h F =
      moment Ω (R40.fieldGrid F) (absolute h F) (k+1) := by
  rw [finiteSum,← (cells Ω k F).sum_comp,Fintype.sum_prod_type]
  simp only [cells,Equiv.coe_fn_mk,keep_board,amp_eq,moment,R41.complete]
  apply sum_congr rfl
  intro b _
  split
  · simp
  simp
theorem actual_moment (k : ℕ) (D : Scale p) (hp' : (1344*(Ω.d+1)) ≤ p) (m : ℕ) (hm : 0 < m)
    [Fintype (GaloisField p m)] [DecidableEq (GaloisField p m)] :
    R42.Traced (parity p (allowable (@torus Ω k)) * (machine k hp').frob D ^ m)
      (moment Ω (R40.fieldGrid (GaloisField p m))
        (absolute (D.unity_primitive (by omega)) (GaloisField p m)) (k+1)) := by
  rw [← finite_eq]
  obtain ⟨L⟩ := ordinary_lift p m hm
  apply Chart.traced _ _ m hm L _ (GaloisField.finrank p hm.ne')
  rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hm.ne']
end
end

-- MomentSpectrum
section
noncomputable section
variable {Ω : Spec}
variable {p q : ℕ} {V J : Type} [Fintype J]
variable {E : Region V} {ν : J → V → ℕ}
variable [Fintype V] {r : V → ℕ}
open R40.PAdic R42
variable [hp : Fact p.Prime] (C : Chart p E ν) (D : Scale p)
variable (k : ℕ) (h : (1344*(Ω.d+1)) ≤ p)
open R41
theorem moments [∀ n : ℕ, Fintype (GaloisField p n)] [∀ n : ℕ, DecidableEq (GaloisField p n)] :
    Expansion (fun n => moment Ω (R40.fieldGrid (GaloisField p n))
        (absolute (D.unity_primitive (show 5 ≤ p by omega)) (GaloisField p n)) (k+1))
      (fun z => ((machine k h).euler D z:ℂ_[p])) :=
  (machine k h).expansion D (fun n hn => actual_moment k D h n hn)
end
end

-- Rationality
section
noncomputable section
variable {Ω : Spec}
open AddChar R40 R28Linear Finset
variable {p : ℕ} [hp : Fact p.Prime]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
variable {K : Type} [Field K] {z : K} (h : IsPrimitiveRoot z p)
def averaged (Ω : Spec) (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] (k : ℕ) : ℤ :=
  ∑ b : F, if b=0 then 0 else ∑ x : Fin k → Fin (dim Ω) → F, penalty p (liftPhase Ω k b x)
theorem moment_twist (Ω : Spec) (k : ℕ) :
    ∑ a ∈ univ.erase 0, moment Ω (fieldGrid F) (twisted h F a) k = (averaged Ω p F k : K) := by
  simp only [moment,complete,averaged,Int.cast_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  split
  · simp
  rw [sum_comm, Int.cast_sum]
  exact sum_congr rfl (fun _ _ => twist_sum h _)
end
end

end OGP.Dw
