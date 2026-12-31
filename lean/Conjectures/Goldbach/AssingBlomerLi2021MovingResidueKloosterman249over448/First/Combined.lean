import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Low
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.MovingPrime
-- SPDX-License-Identifier: Apache-2.0

/-! ### Remaining -/

namespace MovingKloosterman
open scoped Classical

def LiveAssing : Prop :=
  letI := Classical.propDecidable;
  (∀ (ε : ℝ), 0 < ε →
    ∀ (B : ℕ → ℝ), (∀ j : ℕ, 0 < B j) →
    ∃ C_abl : ℝ, 0 < C_abl ∧
      ∀ (C D N R S : ℝ) (a : ℤ) (q₀ c₀ d₀ : ℕ),
        1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 ≤ S →
        a ≠ 0 → 1 ≤ q₀ → Nat.Coprime (c₀ * d₀) q₀ →
        ∀ (b : ℕ → ℕ → ℕ → ℂ) (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℂ),
          (∀ n r s : ℕ,
            (¬(1 ≤ n ∧ (n : ℝ) ≤ N ∧ R < (r : ℝ) ∧ (r : ℝ) ≤ 2 * R ∧
               S < (s : ℝ) ∧ (s : ℝ) ≤ 2 * S)) → b n r s = 0) →
          (∀ c d n r s : ℝ,
            (c ≤ C ∨ 2 * C < c ∨ d ≤ D ∨ 2 * D < d ∨
             n < (1 : ℝ) / 2 ∨ 2 * N + 1 < n ∨
             r < R / 2 ∨ 3 * R < r ∨ s < S / 2 ∨ 3 * S < s) → g c d n r s = 0) →
          (let g₅ : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
             fun j₅ c d n r s => iteratedDeriv j₅ (fun s' => g c d n r s') s;
           let g₄ : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
             fun j₄ j₅ c d n r s => iteratedDeriv j₄ (fun r' => g₅ j₅ c d n r' s) r;
           let g₃ : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
             fun j₃ j₄ j₅ c d n r s => iteratedDeriv j₃ (fun n' => g₄ j₄ j₅ c d n' r s) n;
           let g₂ : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
             fun j₂ j₃ j₄ j₅ c d n r s => iteratedDeriv j₂ (fun d' => g₃ j₃ j₄ j₅ c d' n r s) d;
           let g₁ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
             fun j₁ j₂ j₃ j₄ j₅ c d n r s => iteratedDeriv j₁ (fun c' => g₂ j₂ j₃ j₄ j₅ c' d n r s) c;
           (∀ j₅ c d n r, Differentiable ℝ (fun s => g₅ j₅ c d n r s)) ∧
           (∀ j₄ j₅ c d n s, Differentiable ℝ (fun r => g₄ j₄ j₅ c d n r s)) ∧
           (∀ j₃ j₄ j₅ c d r s, Differentiable ℝ (fun n => g₃ j₃ j₄ j₅ c d n r s)) ∧
           (∀ j₂ j₃ j₄ j₅ c n r s, Differentiable ℝ (fun d => g₂ j₂ j₃ j₄ j₅ c d n r s)) ∧
           (∀ j₁ j₂ j₃ j₄ j₅ d n r s, Differentiable ℝ (fun c => g₁ j₁ j₂ j₃ j₄ j₅ c d n r s)) ∧
           (∀ j₁ j₂ j₃ j₄ j₅,
             Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
               g₁ j₁ j₂ j₃ j₄ j₅ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ∧
             ∀ c d n r s : ℝ,
               ‖g₁ j₁ j₂ j₃ j₄ j₅ c d n r s‖ ≤
                 B (j₁ + j₂ + j₃ + j₄ + j₅) *
                   (C ^ (-(j₁ : ℝ))) * (D ^ (-(j₂ : ℝ))) *
                   (N ^ (-(j₃ : ℝ))) * (R ^ (-(j₄ : ℝ))) * (S ^ (-(j₅ : ℝ))))) →
          ‖∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c : ℕ => c % q₀ = c₀ % q₀),
            ∑ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => d % q₀ = d₀ % q₀),
              ∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
                ∑ s ∈ (Finset.Ioc ⌊S⌋₊ ⌊2 * S⌋₊).filter
                  (fun s : ℕ => Nat.Coprime (q₀ * r * d) (s * c)),
                  (let m_sc : ℕ := s * c;
                   let rd_val : ℕ := r * d;
                   let inv_rd : ℤ := (ZMod.val ((rd_val : ZMod m_sc)⁻¹) : ℕ);
                   ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
                     b n r s * g (c : ℝ) (d : ℝ) (n : ℝ) (r : ℝ) (s : ℝ) *
                       Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                         (((a * (n : ℤ) * inv_rd : ℤ) : ℂ) / (m_sc : ℂ))))‖ ≤
          C_abl * ((((Int.natAbs a : ℝ) * (q₀ : ℝ) * C * D * N * R * S)) ^ ε) *
            ((q₀ : ℝ) ^ ((3 : ℝ) / 2)) *
            Real.sqrt (
              (((Int.natAbs a : ℝ) ^ ((7 : ℝ) / 32)) * ((q₀ : ℝ) ^ 2) *
                ∑ npp ∈ (Finset.Icc 1 ⌊N⌋₊).filter
                  (fun npp : ℕ => ∀ p : ℕ, p.Prime → p ∣ npp → p ∣ Int.natAbs a),
                  ((npp : ℝ) ^ ((7 : ℝ) / 32)) *
                    (C * S * (R * S + N / (npp : ℝ)) * (C + R * D) +
                      (Int.natAbs a : ℝ) * S * N * R) *
                    ∑ np ∈ (Finset.Icc 1 ⌊N / (npp : ℝ)⌋₊).filter
                      (fun np : ℕ => Nat.Coprime np (Int.natAbs a)),
                      ∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
                        ∑ s ∈ Finset.Ioc ⌊S⌋₊ ⌊2 * S⌋₊,
                          ‖b (np * npp) r s‖ ^ 2) +
              ((q₀ : ℝ) * (C ^ 2 * D * S * Real.sqrt (R * (R * S + N)) + D ^ 2 * N * R) *
                ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
                  ∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
                    ∑ s ∈ Finset.Ioc ⌊S⌋₊ ⌊2 * S⌋₊,
                      ‖b n r s‖ ^ 2))) ∧
  (∀ (ε A B_exp : ℝ), 0 < ε → 0 < A → 0 ≤ B_exp →
    ∃ C_mr : ℝ, 0 < C_mr ∧
      ∀ (x Q : ℝ) (a : ℤ) (w : ℕ → ℝ),
        3 ≤ x → 1 ≤ Q → Q ≤ x ^ (((249 : ℝ) / 448) - ε) →
        a ≠ 0 → (Int.natAbs a : ℝ) ≤ x * ((Real.log x) ^ B_exp) →
        (∀ R S : ℝ, 1 ≤ R → 1 ≤ S → R * S = Q →
          ∃ α β : ℕ → ℝ,
            (∀ u : ℕ, (u = 0 ∨ R < (u : ℝ) → α u = 0) ∧ |α u| ≤ 1) ∧
            (∀ v : ℕ, (v = 0 ∨ S < (v : ℝ) → β v = 0) ∧ |β v| ≤ 1) ∧
            (∀ q ∈ Finset.Icc 1 ⌊Q⌋₊,
              w q = ∑ u ∈ q.divisors, α u * β (q / u))) →
        |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
          w q *
            ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
                ArithmeticFunction.vonMangoldt n) -
             (1 / (Nat.totient q : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
                ArithmeticFunction.vonMangoldt n))| ≤
        C_mr * x / ((Real.log x) ^ A))

theorem remaining : LiveAssing ↔ Blocks ResidualMove :=
  ⟨fun h => move_residual.mp h.1, fun h => ⟨move_residual.mpr h, prime_distribution⟩⟩

end MovingKloosterman

/-! ### JointResidual -/

/-! Exact reduction of the conjunction after the folded and moving bounds. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}


theorem joint_remaining : LiveAssing ↔ Blocks ResidualFold :=
  ⟨fun h => fold_residual.mp h.1, fun h => ⟨fold_residual.mpr h, prime_distribution⟩⟩


end MovingKloosterman
end

/-! ### FlipRegion -/

/-! A complementary short-product range after reciprocity. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}

open scoped ContDiff Topology
open BettinChandee
variable {W : ℕ → ℝ} {g : Weight} {u v r s c l m n : ℕ} {w x : ℝ}

lemma reverse_scale (e : Params C D N R S a k) (h : D^2*R ≤ C^2*S) :
    D ≤ C*S := by
  obtain ⟨hc,hD,hn,hr,hs,_⟩ := e.basic
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (le_mul_of_one_le_right (sq_nonneg D) e.hr).trans
    (h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ e.hs (by decide)) (sq_nonneg C)))

def ShortReverse (C D N R S : ℝ) (a : ℤ) (k : ℕ) :=
  (∀ r ∈ band R, k.Coprime r) ∧ D^2*R ≤ C^2*S ∧
  D*N ≤ 4*S*C ∧ a.natAbs*N ≤ 4*D^2*R

lemma short_reverse_fit (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (hp : ShortReverse C D N R S a k) :
    FlipFits AnyGeom C D N R S a k d := by
  obtain ⟨hk,h,h₁,h₂⟩ := hp
  obtain ⟨hc,hD,hn,hr,hs,_⟩ := e.basic
  have hl := flip_params e hd
  have hu := flip_part e hd
  refine ⟨hk,h₂.trans ?_,(flip_prize e hd h).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (prize_nn e d)),.inr (.inr ?_)⟩
  · linear_combination (4*D*R)*(reverse_scale e h)
  have hh : D*(N/d/(↑(1:ℕ):ℝ)) ≤ 4*S*C := by
    rw [Nat.cast_one,div_one]
    exact (mul_le_mul_of_nonneg_left (part_range hn hd).2 hD.le).trans h₁
  have ha : ((-(a*d)*(↑(1:ℕ):ℤ):ℤ).natAbs:ℝ) ≤ 4*D^2*R := by
    rw [Nat.cast_one,mul_one,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hd).1).2).trans
      (Nat.floor_le hn.le)) (by positivity)).trans h₂
  exact ⟨_,_,folded_area hl hu hh ha,(fold_pay hl hu).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (prize_nn hl 1))⟩

theorem short_reverse : Claim ShortReverse :=
  claim_of_blocks (flip_blocks.restrict fun e hd hp => short_reverse_fit e hd hp)


end MovingKloosterman
end

/-! ### LaneJoint -/

/-! The exact issued conjunction after the new average estimates. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}


theorem joint_multiple : LiveAssing ↔ Blocks ResidualMultiple :=
  ⟨fun h => multiple_residual.mp h.1,fun h => ⟨multiple_residual.mpr h,prime_distribution⟩⟩


end MovingKloosterman
end

/-! ### BareJoint -/

/-! Combining both clauses of the unchanged issued formula. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}


theorem joint_beyond : LiveAssing ↔ Blocks Beyond :=
  ⟨fun h => beyond_iff.mp h.1,fun h => ⟨beyond_iff.mpr h,prime_distribution⟩⟩


end MovingKloosterman
end
