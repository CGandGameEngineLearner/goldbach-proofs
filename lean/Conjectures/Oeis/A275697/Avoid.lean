import Mathlib

namespace O275

lemma choose_v {K : ℕ} (h : Fin K → ℕ)
    (hadm : ∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i : Fin K, ¬ p ∣ r + h i)
    (M a D : ℕ) (hM : 0 < M) (hc : ∀ i, Nat.Coprime (a+h i) M) :
    ∃ v0 : ℕ, v0 ≡ a [MOD M] ∧ ∀ i, Nat.Coprime (v0+h i) (Nat.factorial D) := by
  classical
  let S := (Finset.range (D+1)).filter fun p => p.Prime ∧ ¬ p ∣ M
  have hs {p : ℕ} (hp : p ∈ S) : p.Prime ∧ ¬ p ∣ M :=
    (Finset.mem_filter.mp hp).2
  let r (p : ℕ) := if hp : p ∈ S then (hadm p (hs hp).1).choose else a
  have hn : M ∉ S := fun h => (hs h).2 (dvd_refl M)
  have hnz : ∀ p ∈ insert M S, p ≠ 0 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hM.ne'
    · exact (hs hp).1.ne_zero
  have hpair : Set.Pairwise (↑(insert M S) : Set ℕ) Nat.Coprime := by
    intro p hp q hq hne
    rcases Finset.mem_insert.mp hp with rfl | hp <;>
      rcases Finset.mem_insert.mp hq with rfl | hq
    · exact (hne rfl).elim
    · exact ((hs hq).1.coprime_iff_not_dvd.mpr (hs hq).2).symm
    · exact (hs hp).1.coprime_iff_not_dvd.mpr (hs hp).2
    · exact (Nat.coprime_primes (hs hp).1 (hs hq).1).mpr hne
  obtain ⟨v, hv⟩ := Nat.chineseRemainderOfFinset r id (insert M S) hnz hpair
  have hva : v ≡ a [MOD M] := by
    simpa only [id_eq, r, dite_eq_right hn] using hv M (Finset.mem_insert_self M S)
  refine ⟨v, hva, fun i => Nat.coprime_of_dvd ?_⟩
  intro p hp hd hf
  by_cases hm : p ∣ M
  · exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (((hva.add_right (h i)).dvd_iff hm).mp hd) hm (hc i)
  · have hps : p ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hp.dvd_factorial.mp hf)), hp, hm⟩
    have hvp : v ≡ (hadm p hp).choose [MOD p] := by
      simpa only [id_eq, r, dite_eq_left hps] using hv p (Finset.mem_insert_of_mem hps)
    exact (hadm p hp).choose_spec i (((hvp.add_right (h i)).dvd_iff (dvd_refl p)).mp hd)

end O275
