import Conjectures.Goldbach.Ogp06SquareMobius.Mean

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Slices.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Decomposition according to the exact multiplicity of a prime. -/
noncomputable section
open Filter Finset
namespace OGP

structure Weight (W : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 ≤ W n
  zero : W 0 = 0
  one : W 1 = 1
  mul : ∀ m n : ℕ, m.Coprime n → W (m*n) = W m * W n
  upper : Upper W
  lower : Lower W

def cut (p : ℕ) (W : ℕ → ℝ) (m : ℕ) := if p ∣ m then 0 else W m
def localW (p : ℕ) (W : ℕ → ℝ) (j : ℕ) := W (p^j) / (p:ℝ)^j
def Exponential (p : ℕ) (W : ℕ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ Summable (fun j => localW p W j * ((p:ℝ)^j)^δ)

def pieces (X p j : ℕ) (s : Finset ℕ) :=
  (Icc 1 (X / p^j)).filter fun m => ¬p ∣ m ∧ p^j*m ∈ s

variable {X p J : ℕ} {s : Finset ℕ} {W : ℕ → ℝ}

lemma val_mul {m : ℕ} (hp : p.Prime) (j : ℕ) (hpm : ¬p ∣ m) :
    (p^j*m).factorization p = j := by
  have hm : m ≠ 0 := by rintro rfl; simp at hpm
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm, Finsupp.add_apply,
    Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]

lemma peel {n : ℕ} (hp : p.Prime) (hs : s ⊆ Icc 1 X) (hn : n ∈ s) :
    n / p ^ n.factorization p ∈ pieces X p (n.factorization p) s ∧ n.factorization p ≤ X := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp (hs hn)
  have hpow := Nat.le_of_dvd hl (Nat.ordProj_dvd n p)
  have hmul := Nat.ordProj_mul_ordCompl_eq_self n p
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos hpow (pow_pos hp.pos _),
    Nat.div_le_div_right hu⟩, Nat.not_dvd_ordCompl hp (by omega), ?_⟩, ?_⟩
  · simpa only [Nat.ordProj_mul_ordCompl_eq_self] using
      (show p ^ n.factorization p * (n / p ^ n.factorization p) ∈ s from hmul.symm ▸ hn)
  · exact (Nat.lt_two_pow_self (n := n.factorization p)).le.trans
      ((Nat.pow_le_pow_left hp.two_le _).trans (hpow.trans hu))

lemma piece_sum {A : Type*} [AddCommMonoid A] (hp : p.Prime) (hs : s ⊆ Icc 1 X) (F : ℕ → A) :
    ∑ n ∈ s, F n = ∑ j ∈ range (X+1), ∑ m ∈ pieces X p j s, F (p^j*m) := by
  rw [sum_sigma']
  refine sum_nbij' (fun n => ⟨n.factorization p,n / p ^ n.factorization p⟩)
    (fun r => p^r.1*r.2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,h⟩ := peel hp hs hn
    exact mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),hn⟩
  · rintro ⟨j,m⟩ h
    exact (mem_filter.mp (mem_sigma.mp h).2).2.2
  · exact fun n _ => Nat.ordProj_mul_ordCompl_eq_self n p
  · rintro ⟨j,m⟩ h
    have hv := val_mul hp j (mem_filter.mp (mem_sigma.mp h).2).2.1
    simp only [hv, Nat.mul_div_cancel_left _ (pow_pos hp.pos j)]
  · intro n _
    simp only [Nat.ordProj_mul_ordCompl_eq_self]

lemma piece_weight (hW : Weight W) (hp : p.Prime) (hs : s ⊆ Icc 1 X) :
    ∑ n ∈ s, W n = ∑ j ∈ range (X+1), W (p^j) * ∑ m ∈ pieces X p j s, W m := by
  rw [piece_sum hp hs]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun m hm => hW.mul _ _
    ((hp.coprime_iff_not_dvd.mpr (mem_filter.mp hm).2.1).pow_left _)

lemma cut_sum (hp : p.Prime) (W : ℕ → ℝ) (X j : ℕ) :
    ∑ m ∈ pieces X p j (Icc 1 X), W m = ∑ m ∈ Icc 1 (X / p^j), cut p W m := by
  rw [pieces, sum_filter]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hm
  have hpj := pow_pos hp.pos j
  have ht : p^j*m ∈ Icc 1 X :=
    mem_Icc.mpr ⟨Nat.mul_pos hpj h1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hpj).mp h2⟩
  simp only [ht, and_true, cut, ite_not]

lemma Weight.local_pos (hW : Weight W) (p j : ℕ) : 0 ≤ localW p W j :=
  div_nonneg (hW.pos _) (by positivity)

lemma Weight.summable (hW : Weight W) (hp : p.Prime) (hl : RawLower (cut p W)) :
    Summable (localW p W) := by
  obtain ⟨B,hB,h⟩ := hW.upper
  obtain ⟨D,hD,g⟩ := hl
  refine summable_of_sum_range_le (hW.local_pos p) (c := B/D) ?_
  intro J
  let X := p^J
  have hpX : 0 < (X:ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos J)
  have hh : ∑ n ∈ Icc 1 X, W n ≤ B * X := by
    rw [show Icc 1 X = Ioc 0 X by ext; simp; omega]
    exact h X
  rw [piece_weight hW hp (Subset.rfl : Icc 1 X ⊆ _)] at hh
  rw [le_div_iff₀ hD, ← mul_le_mul_iff_left₀ hpX, sum_mul, sum_mul]
  refine le_trans ?_ hh
  have hs : range J ⊆ range (X+1) :=
    range_mono (by have h1 : J < X := (Nat.lt_two_pow_self (n := J)).trans_le
                         (Nat.pow_le_pow_left hp.two_le J)
                   omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    mul_nonneg (hW.pos _) (sum_nonneg fun m _ => hW.pos m))
  refine sum_le_sum fun j hj => ?_
  rw [cut_sum hp]
  have hjJ := (mem_range.mp hj).le
  have hd : p^j ∣ X := pow_dvd_pow p hjJ
  have hx : ((X / p^j : ℕ):ℝ) = (X:ℝ)/(p:ℝ)^j := by rw [Nat.cast_div hd (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)),Nat.cast_pow (α := ℝ) p j]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (g _) (hW.pos _))
  rw [hx, localW]
  exact le_of_eq (by ring)

end OGP
