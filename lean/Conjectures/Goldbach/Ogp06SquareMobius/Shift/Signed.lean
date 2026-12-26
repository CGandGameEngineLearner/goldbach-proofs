import Conjectures.Goldbach.Ogp06SquareMobius.Shift.Induction

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Shift.Signed.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Both orientations of the progression estimate with modulus one. -/
noncomputable section
open Finset Filter
open DeltaTransfer (Cancellation)
open scoped Classical
namespace OGP.Shift

def indices (h : ℤ) (X : ℕ) :=
  (Icc 1 X).filter (fun n : ℕ => 0 < (n:ℤ)+h)

def shifted (G : ℕ → ℂ) (h : ℤ) (n : ℕ) : ℂ := G ((n:ℤ)+h).toNat

variable {G : ℕ → ℂ} {η : ℝ} {H B X h k k' : ℕ}

lemma signed_sum (X h : ℕ) (η : ℝ) (H k : ℕ) (f G : ℕ → ℂ) :
    ∑ n ∈ (indices (-(h:ℤ)) X).filter (ASingle.Typical η H k), f n * shifted G (-(h:ℤ)) n =
      ∑ m ∈ (Ico 1 (1+(X-h))).filter (fun m => ASingle.Typical η H k (m+h)), G m * f (m+h) := by
  symm
  refine sum_nbij' (fun m => m+h) (fun n => n-h) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm,ht⟩ := mem_filter.mp hm
    obtain ⟨hm1,hm2⟩ := mem_Ico.mp hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩,ht⟩
  · intro n hn
    obtain ⟨hn,ht⟩ := mem_filter.mp hn
    obtain ⟨hn,hl⟩ := mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    rwa [Nat.sub_add_cancel (by omega : h ≤ n)]
  · intro m _
    omega
  · intro n hn
    have := (mem_filter.mp (mem_filter.mp hn).1).2
    omega
  · intro m _
    simp [shifted,mul_comm]

lemma signed_tests (hg : Ogp.Bdd G) (hm : ∀ p : ℕ, p.Prime → G p = -1)
    (he : 0 < η) (he' : η < 1) (hb : 0 < B) :
    ∃ k k' : ℕ, ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, ∀ h : ℤ,
      h ≠ 0 → 1+X+h.natAbs ≤ H → h.natAbs ∣ H → (h.natAbs:ℝ) ≤ Real.log H →
      ∃ i : ℕ, (i = k ∨ i = k') ∧ Cancellation
        ((indices h X).filter (ASingle.Typical η H i)) (shifted G h)
          (2*((H:ℝ)/(Real.log H)^B)) := by
  obtain ⟨k,k',_,_,h⟩ := Ogp.progress he he' (show (0:ℝ) < 1 by norm_num) (Nat.cast_pos.mpr hb)
  refine ⟨k,k',?_⟩
  filter_upwards [h,Ogp.shift_below he he' (show (0:ℝ) < 1 by norm_num)]
    with H hprog hbelow
  intro X t ht hsize hd hl
  let a := t.natAbs
  have ha : 1 ≤ a := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ht)
  have hlog : (a:ℝ) ≤ Real.log H ^ (1:ℝ) := by simpa [a] using hl
  have hu := Ogp.factors hg (fun p hp _ => hm _ hp) (hbelow a ha hd hlog).1
  have hq : ((1:ℕ):ℝ) ≤ Real.log H ^ (1:ℝ) := (Nat.cast_le.mpr ha).trans hlog
  rcases lt_or_gt_of_ne ht with neg|pos
  · have ht' : t = -(a:ℤ) := by unfold a; omega
    refine ⟨k',.inr rfl,?_⟩
    intro f h1 h2 h3
    rw [ht',signed_sum]
    have hv := (hprog 1 (X-a) 1 0 a le_rfl (by unfold a;omega) ha hd hlog le_rfl
      hq G f hu ⟨h1,h2,h3⟩).2
    simpa [Nat.mod_one] using hv
  · have ht' : t = (a:ℤ) := by unfold a; omega
    refine ⟨k,.inl rfl,?_⟩
    intro f h1 h2 h3
    have hv := (hprog 1 X 1 0 a le_rfl hsize ha hd hlog le_rfl
      hq G f hu ⟨h1,h2,h3⟩).1
    have heq : indices t X = Ico 1 (1+X) := by ext n; simp [indices]; omega
    rw [heq,ht']
    have e (n : ℕ) : ((n:ℤ)+a).toNat = n+a := by omega
    simpa [Nat.mod_one,shifted,e] using hv

end OGP.Shift
