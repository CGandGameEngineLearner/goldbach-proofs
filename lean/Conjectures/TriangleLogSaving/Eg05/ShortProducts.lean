import Conjectures.TriangleLogSaving.Eg05.PowerWindow

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05
open EG05.Uniform

structure Regime (S M T : ℕ) : Prop where
  large : 100 ≤ S
  size : M = S^10000
  lo : S^2499 ≤ T
  hi : T ≤ S^2500
  power : ∃ n, S = 2^n
  plenty : Supply S

def startAt (T i : ℕ) := T/(2*i)
def endAt (T i : ℕ) := 6*startAt T i/5
def mates (T i : ℕ) := primeRange (startAt T i) (endAt T i)
def pieces (S T : ℕ) := (primeBand S 1000).sigma (mates T)
def combinedFactors (x : Σ _ : ℕ, ℕ) := x.1*x.2
def negative (S T : ℕ) := (pieces S T).image combinedFactors

variable {S M T i j t : ℕ}

namespace Regime
variable (r : Regime S M T)
include r

lemma pos : 0 < S := by have := r.large; omega
lemma two : 2 ≤ S := by have := r.large; omega
lemma pow {a b : ℕ} (h : a ≤ b) : S^a ≤ S^b := Nat.pow_le_pow_right r.pos h
lemma grow {u a b : ℕ} (hu : u ≤ 100) (h : a < b) : u*S^a ≤ S^b :=
  (Nat.mul_le_mul_right _ (hu.trans r.large)).trans ((pow_succ' _ _).symm.le.trans (r.pow h))
lemma start (hi : i ∈ primeBand S 1000) : S^1400 ≤ startAt T i := by
  obtain ⟨_,hu,hp⟩ := mem_primeBand.mp hi
  rw [startAt,Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hp.pos)]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hu)).trans
  exact (le_of_eq (show S^1400*(2*S^(1000+1)) = 2*S^2401 by ring)).trans
    ((r.grow (by decide) (by decide : 2401 < 2499)).trans r.lo)

lemma interval (hi : i ∈ primeBand S 1000) :
    S ≤ startAt T i ∧ 11*startAt T i ≤ 10*endAt T i ∧ endAt T i ≤ 2*startAt T i := by
  have h : S ≤ startAt T i := (Nat.le_pow (by decide)).trans (r.start hi)
  have := r.large
  unfold endAt
  omega

lemma mate (hi : i ∈ primeBand S 1000) (hj : j ∈ mates T i) :
    S^1400 < j ∧ T < 2*(i*j) ∧ 5*(i*j) ≤ 3*T := by
  obtain ⟨hl,hu,_⟩ := mem_primeRange.mp hj
  have hp := (mem_primeBand.mp hi).2.2.pos
  have h₀ := (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide : 0 < 2) hp)).mp hl
  have h₁ := (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mp hu
  refine ⟨(r.start hi).trans_lt hl,h₀.trans_eq (by ring),?_⟩
  have h₂ := Nat.mul_le_mul_right (2*i) h₁
  have h₃ := Nat.mul_le_mul_left 6 (Nat.div_mul_le_self T (2*i))
  unfold startAt at h₂
  nlinarith only [h₂,h₃]

lemma order (hi : i ∈ primeBand S 1000) (hj : j ∈ mates T i) :
    i < j := (mem_primeBand.mp hi).2.1.trans_lt
      ((r.pow (show 1000+1 ≤ 1400 by decide)).trans_lt (r.mate hi hj).1)

lemma negative_mem (ht : t ∈ negative S T) :
    (S^2498 ≤ t ∧ t ≤ S^2500) ∧ T < 2*t ∧ 5*t ≤ 3*T ∧
    ∃ i j : ℕ, i.Prime ∧ j.Prime ∧ S^1000 ≤ i ∧ S^1400 ≤ j ∧ i < j ∧ t = i*j := by
  obtain ⟨⟨i,j⟩,hq,rfl⟩ := mem_image.mp ht
  obtain ⟨hi,hj⟩ := mem_sigma.mp hq
  dsimp only at hi hj
  obtain ⟨h₁,h₂,h₃⟩ := r.mate hi hj
  have hl := (r.grow (by decide : 2 ≤ 100) (by decide : 2498 < 2499)).trans r.lo
  have hu := r.hi
  change (S^2498 ≤ i*j ∧ i*j ≤ S^2500) ∧ _
  obtain ⟨ha,_,hb⟩ := mem_primeBand.mp hi
  exact ⟨by omega,h₂,h₃,i,j,hb,(mem_primeRange.mp hj).2.2,ha.le,h₁.le,r.order hi hj,rfl⟩

lemma distinct : Set.InjOn combinedFactors ↑(pieces S T) := by
  rintro ⟨i,j⟩ h₁ ⟨a,b⟩ h₂ he
  change i*j = a*b at he
  obtain ⟨hi,hj⟩ := mem_sigma.mp h₁
  dsimp only at hi hj
  obtain ⟨ha,hb⟩ := mem_sigma.mp h₂
  dsimp only at ha hb
  have hp := (mem_primeBand.mp hi).2.2
  have hne : i ≠ b := ((mem_primeBand.mp hi).2.1.trans_lt
    ((r.pow (show 1000+1 ≤ 1400 by decide)).trans_lt (r.mate ha hb).1)).ne
  have h₀ := (hp.dvd_mul.mp ((dvd_mul_right i j).trans (dvd_of_eq he))).resolve_right
    (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp (mem_primeRange.mp hb).2.2).mp hd))
  have e := (Nat.prime_dvd_prime_iff_eq hp (mem_primeBand.mp ha).2.2).mp h₀
  subst a
  rw [Nat.eq_of_mul_eq_mul_left hp.pos he]

end Regime
end EG05
end
