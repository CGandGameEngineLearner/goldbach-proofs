import Mathlib
import Conjectures.ArxivProblems.HoweOrderTwo.Part033

/- Witness theorem from Mikhail Ivanov, Baillie–PSW v0.1.0, DOI 10.5281/zenodo.25456332 (MIT). -/

namespace GoldbachHoweBridge

theorem full_of_neighbours {n p : ℕ} (hn : 1 ≤ n) (hp : p % 8 = 5) (hn8 : n % 8 = 5)
    (hpred : p - 1 ∣ n - 1) (hsucc : p + 1 ∣ n + 1) :
    Nat.ModEq (p^2-1) n p := by
  have hpPos : 1 ≤ p := by omega
  have hd1 : n ≡ p [MOD p - 1] :=
    ((Nat.modEq_iff_dvd' hn).mpr hpred).symm.trans
      ((Nat.modEq_iff_dvd' hpPos).mpr dvd_rfl)
  have hd2 : n ≡ p [MOD p + 1] := by
    apply (Nat.ModEq.add_iff_right (c := 1) (d := 1) Nat.ModEq.rfl).mp
    exact (Nat.modEq_zero_iff_dvd.mpr hsucc).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
  let a := 2 * (p / 8) + 1
  let b := 2 * a + 1
  have ha : p - 1 = 4 * a := by dsimp [a]; omega
  have hb : p + 1 = 2 * b := by dsimp [b, a]; omega
  have haodd : Odd a := ⟨p / 8, by rfl⟩
  have hbodd : Odd b := ⟨a, by rfl⟩
  have hab : a.Coprime b := by
    change a.Coprime (2 * a + 1)
    exact (Nat.coprime_mul_right_add_right a 1 2).mpr (Nat.coprime_one_right _)
  have h8ab : (8 : ℕ).Coprime (a * b) := by
    have ha' := (Nat.coprime_two_left.mpr haodd).pow_left 3
    have hb' := (Nat.coprime_two_left.mpr hbodd).pow_left 3
    exact ha'.mul_right hb'
  have hdab : n ≡ p [MOD a * b] := by
    rw [← hab.lcm_eq_mul]
    exact Nat.mod_lcm (hd1.of_dvd (ha ▸ dvd_mul_left a 4))
      (hd2.of_dvd (hb ▸ dvd_mul_left b 2))
  have h8 : n ≡ p [MOD 8] := hn8.trans hp.symm
  have h8ab' : n ≡ p [MOD 8 * (a * b)] := by
    rw [← h8ab.lcm_eq_mul]
    exact Nat.mod_lcm h8 hdab
  rw [show p^2 - 1 = (p - 1) * (p + 1) by
    apply Nat.sub_eq_of_eq_add
    have h : p - 1 + 1 = p := Nat.sub_add_cancel hpPos
    nlinarith, ha, hb, show 4 * a * (2 * b) = 8 * (a * b) by ring]
  exact h8ab'

def NeighbourData (n : ℕ) : Prop :=
  Squarefree n ∧ ¬ n.Prime ∧ n % 8 = 5 ∧
    ∀ p ∈ n.primeFactors, p % 8 = 5 ∧ p - 1 ∣ n - 1 ∧ p + 1 ∣ n + 1

theorem howe_order_two_of_unbounded (h : ∀ B : ℕ, ∃ n > B, NeighbourData n) :
    (by
      classical
      exact
        let m : ℕ := 2
        {n : ℕ | Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧
          ∀ p ∈ n.primeFactors, ∀ r ∈ Finset.Icc 1 m,
            ∃ i : ℕ, Nat.ModEq (p^r-1) n (p^i)}.Infinite) := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n, hBound, hSq, hnp, hn8, hLoc⟩ := h (max 1 B)
  refine ⟨n, ⟨hSq, (le_max_left 1 B).trans_lt hBound, hnp, ?_⟩,
    (le_max_right 1 B).trans_lt hBound⟩
  intro p hp r hr
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hlt : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hle : r ≤ 2 := (Finset.mem_Icc.mp hr).2
  obtain ⟨hp8, hpred, hsucc⟩ := hLoc p hp
  have hn : 1 ≤ n := (le_max_left 1 B).trans hBound.le
  interval_cases r
  · refine ⟨0, ?_⟩
    simp only [pow_one, pow_zero]
    exact ((Nat.modEq_iff_dvd' hn).mpr hpred).symm
  · exact ⟨1, by simpa using full_of_neighbours hn hp8 hn8 hpred hsucc⟩


end GoldbachHoweBridge

theorem Conjectures.ArxivProblems.HoweOrderTwo : (by
  classical
  exact
    let m : ℕ := 2
    {n : ℕ | Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧ ∀ p ∈ n.primeFactors, ∀ r ∈ Finset.Icc 1 m, ∃ i : ℕ, Nat.ModEq (p^r-1) n (p^i)}.Infinite) := by
  apply GoldbachHoweBridge.howe_order_two_of_unbounded
  intro B
  obtain ⟨n, a, hBa, _, haN, _, _, h⟩ := BPSW.Variants.full_with_large_prime_divisor B
  refine ⟨n, hBa.trans haN, h.squarefree, h.not_prime, h.residues.1, ?_⟩
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  exact ⟨(h.prime_residues p hprime hd).1, h.predecessors p hprime hd, h.successors p hprime hd⟩
