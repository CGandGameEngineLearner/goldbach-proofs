import Conjectures.ArxivProblems.HoweRigidTwo.OddGap

/-! Passing from lists free of quadratic obstructions to the prime-list
condition required for the mixed character argument. -/

open Finset
open scoped BigOperators Classical
namespace RigidTwo.OldPrimeList
open NeighbourClass NeighbourSupport NeighbourPhysical OldProjection OldPowerImage
open LocalImage OldGap RoughSize

variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, CommGroup (G i)] {d Q : ℕ}
  [NeZero d] [NeZero Q]

set_option maxHeartbeats 520000 in
theorem of_eligible (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B T : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (R : ℕ → ℕ) [∀ a, NeZero (R a)] (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (t E L W total k Y : ℕ) (p q e : ℝ)
    (he : 0 ≤ e) (hes : e ≤ B.card) (hs : 0 < B.card)
    (hp : 0 < p) (hp1 : p ≤ 1) (hwide : 16 * E ≤ L) (hE : 0 < E)
    (hsize : (E : ℝ)^2 * e ≤ B.card) (hpL : (L : ℝ)*p ≤ 1/2)
    (hcoll : 64 * L * (B.card : ℝ) * (p * (E : ℝ)^k)^2 ≤ 1)
    (hlog : ((L : ℝ) + 1) * Real.log (2 * ((d * (Q * Y) : ℕ) : ℝ)) < p*e/4)
    (hY : 0 < Y)
    (hrough : ∀ a ∈ T, Squarefree (R a) ∧ (R a).primeFactors.card ≤ k ∧ R a ≤ Y)
    (hlift : ∀ a ∈ T, ∀ i ∈ B, (r a i : ZMod (R a)) = i)
    (hlists : ∀ (m : ι → ℕ), (∀ i, 0 < m i) → (∏ i, m i) ≤ W^2 →
      let K := localImage ρ m
      (powerImage K E).index ≤ W^2 * Nat.card {z : (ZMod Q)ˣ // z ^ E = 1} →
      ∀ g : oldGroup (ZMod d)ˣ K E, (∃ J ⊆ B, Odd J.card ∧ (∏ i ∈ J, labels K E u v i) = g) →
        ∃ U ⊆ T, total ≤ U.card ∧ ∀ a ∈ U,
          Eligible B t a (R a) K E (g ^ oddPart E) ∧
          Symbols.Clean B (labels K E u v) (r a)) :
    primeLists ρ B T u v R r t E L W total p q e := by
  have hw := (Nat.mul_le_mul_left 16 (oddPart_le E)).trans hwide
  have hL : (16:ℝ) ≤ L := by exact_mod_cast (by omega : 16 ≤ L)
  obtain ⟨hpq,hq⟩ := union_bounds hp.le hp1 (oddPart_pos hE)
  have hhalf := hq.trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show oddPart E ≤ L by omega)) hp.le).trans hpL)
  refine ⟨hE,hp,hpq.trans hhalf,hp.trans_le hpq,hhalf.trans_lt (by norm_num),hsize,?_⟩
  intro m hm hmW K hindex
  constructor
  · let g := Fintype.card (oldGroup (ZMod d)ˣ K E)
    let N := d * (Q * Y)
    have hg : g ≤ N := (old_card K E).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hY))
    have hg1 : (1:ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g from Fintype.card_pos)
    have hg' : (g:ℝ) ≤ 2 * N := by
      have : (g:ℝ) ≤ N := Nat.cast_le.mpr hg
      linarith
    have hgm := Real.log_le_log (by linarith : 0 < (g:ℝ)) hg'
    have hgm' := mul_le_mul hL hgm (Real.log_nonneg hg1) (Nat.cast_nonneg L)
    change (L+1:ℝ) * Real.log (2 * (N:ℝ)) < p*e/4 at hlog
    change Real.log (g:ℝ) < _
    linarith only [hgm',hlog,hgm,Real.log_nonneg hg1,mul_le_mul_of_nonneg_left hes hp.le]
  intro g hrep
  obtain ⟨U,hU,hnum,ha⟩ := hlists m hm hmW hindex g hrep
  refine ⟨U,hU,hnum,?_⟩
  intro a hin
  obtain ⟨hsq,hk,hy⟩ := hrough a (hU hin)
  refine ⟨hlift a (hU hin),(ha a hin).1,(ha a hin).2,
    gap_of_bounds B K hw hp hpq hhalf he hs hes ?_ ?_⟩
  · have hc : (Fintype.card (lateGroup (ZMod (R a))ˣ (oddPart E)) : ℝ) ≤ (E : ℝ)^k := by
      exact_mod_cast (late_card hsq hk (oddPart_pos hE)).trans
        (Nat.pow_le_pow_left (oddPart_le E) k)
    refine le_trans ?_ hcoll
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hc hp.le) _) (by positivity)
  · have hc : Fintype.card (V d Q (R a)) ≤ d * (Q * Y) :=
      (ambient_card d Q (R a)).trans (Nat.mul_le_mul_left d (Nat.mul_le_mul_left Q hy))
    have hc' : (Fintype.card (V d Q (R a)) : ℝ) ≤ ((d * (Q * Y) : ℕ) : ℝ) := by
      exact_mod_cast hc
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hc' (by norm_num))) (by positivity)) hlog

end RigidTwo.OldPrimeList
