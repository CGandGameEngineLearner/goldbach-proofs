import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.Tactic

/-!
# Support of Frobenius-Recurrence Couplings in Characteristic `p`

For a permutation `F : Equiv.Perm σ`, an involution `c : σ → σ` commuting with `F`, and a CM mark
predicate `mark : σ → Prop` satisfying `mark (c i) ↔ ¬ mark i`, any zero-constant solution `Y` of
the characteristic-`p` one-step Frobenius recurrence
`Y (F k) = (if mark (F k) then X (F k) else 0) + (Y k) ^ p`
has every nonzero coefficient of a finite coupling sum
`∑ u ∈ T, (B u • J_u + C u • J_u ^ p)` (`J_u = Y (start u) ^ (p ^ shift u) * Y (c (F^[shift u] (start u)))`)
supported on common Frobenius shifts `p ^ t • (single i (p ^ e) + single (c (F^[e] i)) 1)`
of signed exit pairs (`mark i`, `0 < e`, `¬ mark (F^[e] i)`).
-/

namespace New.ThetaWord

open Finset MvPowerSeries
open scoped Classical

variable {σ K : Type*} [CommRing K] {p : ℕ} [Fact p.Prime] [CharP K p]

private theorem coeff_frobenius_power (Y : MvPowerSeries σ K) (i : σ) (a e : ℕ) :
    coeff (Finsupp.single i (p ^ e)) (Y ^ p ^ a) =
      if a ≤ e then (coeff (Finsupp.single i (p ^ (e - a))) Y) ^ p ^ a else 0 := by
  have hp := Fact.out (p := p.Prime)
  rw [← map_iterateFrobenius_expand p hp.ne_zero, coeff_map]
  split <;> rename_i h
  · have hsingle : Finsupp.single i (p ^ e) = (p ^ a) • Finsupp.single i (p ^ (e - a)) := by
      rw [Finsupp.smul_single, smul_eq_mul, ← pow_add, Nat.add_sub_of_le h]
    rw [hsingle, coeff_expand_smul, iterateFrobenius_def]
  · have hlt := Nat.pow_lt_pow_right hp.one_lt (lt_of_not_ge h)
    have hn : ¬ p ^ a ∣ (Finsupp.single i (p ^ e)) i := by
      rw [Finsupp.single_eq_same]
      exact fun hd ↦ hlt.not_ge (Nat.le_of_dvd (pow_pos hp.pos e) hd)
    rw [coeff_expand_of_not_dvd _ _ _ hn, map_zero]

private noncomputable def parameter (p : ℕ) (F : Equiv.Perm σ) (mark : σ → Prop)
    (j : σ) : MvPowerSeries σ K := fun d ↦
  if ∃ i e, d = Finsupp.single i (p ^ e) ∧ mark i ∧ F^[e] i = j then 1 else 0

omit [CharP K p] in
private lemma parameter_coeff (F : Equiv.Perm σ) (mark : σ → Prop) (i j : σ) (e : ℕ) :
    coeff (Finsupp.single i (p ^ e)) (parameter (K := K) p F mark j) =
      if mark i ∧ F^[e] i = j then 1 else 0 := by
  classical
  have hp := Fact.out (p := p.Prime)
  change (if ∃ k a, Finsupp.single i (p ^ e) = Finsupp.single k (p ^ a) ∧ mark k ∧ F^[a] k = j
    then (1 : K) else 0) = _
  congr 1
  apply propext
  constructor
  · rintro ⟨k, a, hh, hm, hk⟩
    obtain ⟨rfl, hpa⟩ := ((Finsupp.single_eq_single_iff ..).mp hh).resolve_right
      (fun h ↦ (pow_ne_zero _ hp.ne_zero) h.1)
    exact (Nat.pow_right_injective hp.two_le hpa) ▸ And.intro hm hk
  · exact fun h ↦ ⟨i, e, rfl, h⟩

private theorem parameter_recurrence (F : Equiv.Perm σ) (mark : σ → Prop) [DecidablePred mark]
    (k : σ) :
    parameter (K := K) p F mark (F k) =
      (if mark (F k) then X (F k) else 0) + (parameter p F mark k) ^ p := by
  classical
  have hp := Fact.out (p := p.Prime)
  ext d
  by_cases hex : ∃ i e, d = Finsupp.single i (p ^ e)
  · obtain ⟨i, e, rfl⟩ := hex
    rw [parameter_coeff, map_add]
    cases e with
    | zero =>
      have h := coeff_frobenius_power (parameter (K := K) p F mark k) i 1 0 (p := p)
      simp at h
      rw [pow_zero, h, add_zero]
      by_cases hm : mark (F k) <;> by_cases hi : i = F k <;>
        simp [hm, hi, coeff_index_single_X]
    | succ e =>
      have h := coeff_frobenius_power (parameter (K := K) p F mark k) i 1 (e + 1) (p := p)
      simp only [pow_one, ite_eq_left (show 1 ≤ e + 1 by omega), Nat.add_sub_cancel] at h
      rw [h, parameter_coeff, Function.iterate_succ_apply', F.injective.eq_iff]
      have hx : coeff (Finsupp.single i (p ^ (e + 1)))
          (if mark (F k) then X (F k) else (0 : MvPowerSeries σ K)) = 0 := by
        by_cases hm : mark (F k) <;> simp [hm, coeff_X, Finsupp.single_eq_single_iff, hp.ne_one]
      rw [hx, zero_add]
      split <;> simp [hp.ne_zero]
  · have vanish (l : σ) : coeff d (parameter (K := K) p F mark l) = 0 := by
      change (if _ then (1 : K) else 0) = 0
      exact ite_eq_right fun ⟨i, e, h, _, _⟩ ↦ hex ⟨i, e, h⟩
    have hx : coeff d (if mark (F k) then X (F k) else (0 : MvPowerSeries σ K)) = 0 := by
      have hlin : d ≠ Finsupp.single (F k) 1 := fun h ↦ hex ⟨F k, 0, by simpa using h⟩
      by_cases hm : mark (F k) <;> simp [hm, coeff_X, hlin]
    rw [vanish, map_add, hx, zero_add, ← map_frobenius_expand p hp.ne_zero, coeff_map]
    suffices h : coeff d (expand p hp.ne_zero (parameter (K := K) p F mark k)) = 0 by
      rw [h, map_zero]
    by_contra hn
    obtain ⟨m, hm, hm'⟩ := support_expand_subset p hp.ne_zero (parameter (K := K) p F mark k) hn
    have hm0 :
        (if ∃ i e, m = Finsupp.single i (p ^ e) ∧ mark i ∧ F^[e] i = k then (1 : K) else 0) ≠ 0 :=
      hm
    split at hm0 <;> rename_i hh
    · obtain ⟨i, e, rfl, _, _⟩ := hh
      refine hex ⟨i, e + 1, ?_⟩
      rw [← hm']
      change p • Finsupp.single i (p ^ e) = Finsupp.single i (p ^ (e + 1))
      rw [Finsupp.smul_single, smul_eq_mul, pow_succ']
    · exact hm0 rfl

omit [CharP K p] in
private theorem constantCoeff_parameter (F : Equiv.Perm σ) (mark : σ → Prop) (k : σ) :
    constantCoeff (parameter (K := K) p F mark k) = 0 := by
  classical
  change (if _ then (1 : K) else 0) = 0
  apply ite_eq_right
  rintro ⟨i, e, h, _, _⟩
  exact (pow_ne_zero e (Fact.out : p.Prime).ne_zero) (Finsupp.single_eq_zero.mp h.symm)

private theorem eq_parameter_of_recurrence (F : Equiv.Perm σ) (mark : σ → Prop) [DecidablePred mark]
    (Y : σ → MvPowerSeries σ K) (h0 : ∀ k, constantCoeff (Y k) = 0)
    (hY : ∀ k, Y (F k) = (if mark (F k) then X (F k) else 0) + (Y k) ^ p) :
    Y = parameter p F mark := by
  classical
  have hp := Fact.out (p := p.Prime)
  let Z := fun k ↦ Y k - parameter p F mark k
  have hshift (k) : Z (F k) = (Z k) ^ p := by
    change Y (F k) - parameter p F mark (F k) = (Y k - parameter p F mark k) ^ p
    rw [hY, parameter_recurrence, add_sub_add_left_eq_sub,
      ← map_frobenius_expand p hp.ne_zero (f := Y k - parameter p F mark k)]
    simp only [map_sub, map_frobenius_expand]
  have hiter (n k) : Z (F^[n] k) = (Z k) ^ (p ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', hshift, ih, pow_succ, pow_mul]
  funext k
  ext d
  suffices h : coeff d (Z k) = 0 by exact sub_eq_zero.mp (by simpa only [Z, map_sub] using h)
  by_cases hd : d = 0
  · simp [hd, Z, coeff_zero_eq_constantCoeff, h0, constantCoeff_parameter]
  · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by simpa [Finsupp.ext_iff] using hd
    obtain ⟨j, hj⟩ := (F.surjective.iterate (d i)) k
    have hn : ¬ p ^ (d i) ∣ d i := fun h ↦
      (Nat.lt_pow_self hp.one_lt (n := d i)).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) h)
    rw [← hj, hiter, ← map_iterateFrobenius_expand p hp.ne_zero, coeff_map,
      coeff_expand_of_not_dvd _ _ _ hn, map_zero]

/-- The normalized exponent of a finite family of primitive couplings and their first Frobenius
shifts. -/
noncomputable def couplingSum {ι : Type*} (T : Finset ι) (start partner : ι → σ)
    (shift : ι → ℕ) (B C : ι → K) (Y : σ → MvPowerSeries σ K) (p : ℕ) :
    MvPowerSeries σ K :=
  ∑ u ∈ T,
    let J := Y (start u) ^ p ^ (shift u) * Y (partner u)
    B u • J + C u • J ^ p

/-- A common Frobenius shift of a signed exit-partner monomial. -/
def IsSignedMonomial (p : ℕ) (F : Equiv.Perm σ) (c : σ → σ) (mark : σ → Prop)
    (d : σ →₀ ℕ) : Prop :=
  ∃ i e t, mark i ∧ 0 < e ∧ ¬ mark (F^[e] i) ∧
    d = (p ^ t) • (Finsupp.single i (p ^ e) + Finsupp.single (c (F^[e] i)) 1)

private theorem signed_of_reaches (p : ℕ) (F : Equiv.Perm σ) (c : σ → σ)
    (hcomm : Function.Commute c F) (mark : σ → Prop) (hopp : ∀ i, mark (c i) ↔ ¬ mark i)
    {i j : σ} (hi : mark i) (hj : mark j) {a b : ℕ} (hle : b ≤ a)
    (h : c (F^[a] i) = F^[b] j) :
    IsSignedMonomial p F c mark (Finsupp.single i (p ^ a) + Finsupp.single j (p ^ b)) := by
  have hreach : c (F^[a - b] i) = j := by
    apply F.injective.iterate b
    rw [← hcomm.iterate_right b, ← Function.iterate_add_apply, Nat.add_sub_of_le hle, h]
  have hout : ¬ mark (F^[a - b] i) := (hopp _).mp (hreach ▸ hj)
  have he : 0 < a - b := by
    by_contra! hn
    exact hout (by simpa [Nat.eq_zero_of_le_zero hn] using hi)
  refine ⟨i, a - b, b, hi, he, hout, ?_⟩
  rw [hreach, smul_add, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
    mul_one, ← pow_add, Nat.add_sub_of_le hle]

private theorem exists_support_frobenius {d : σ →₀ ℕ} {G : MvPowerSeries σ K} (n : ℕ)
    (hd : coeff d (G ^ (p ^ n)) ≠ 0) : ∃ m, coeff m G ≠ 0 ∧ d = (p ^ n) • m := by
  have hp := Fact.out (p := p.Prime)
  rw [← map_iterateFrobenius_expand p hp.ne_zero, coeff_map] at hd
  have h : coeff d (expand (p ^ n) (pow_ne_zero _ hp.ne_zero) G) ≠ 0 := by
    intro hz; exact hd (by rw [hz, map_zero])
  obtain ⟨m, hm, he⟩ := support_expand_subset _ (pow_ne_zero _ hp.ne_zero) G h
  exact ⟨m, hm, he.symm⟩

private theorem IsSignedMonomial.frobenius {p : ℕ} {F : Equiv.Perm σ} {c : σ → σ}
    {mark : σ → Prop} {d : σ →₀ ℕ} (h : IsSignedMonomial p F c mark d) :
    IsSignedMonomial p F c mark (p • d) := by
  obtain ⟨i, e, t, hi, he, hu, rfl⟩ := h
  exact ⟨i, e, t + 1, hi, he, hu, by rw [smul_smul, pow_succ']⟩

/-- Every nonzero coefficient of the characteristic-`p` coupling sum is a common Frobenius shift of
a signed exit-partner monomial. -/
theorem support_couplingSum {ι : Type*} (T : Finset ι) (start : ι → σ) (shift : ι → ℕ)
    (F : Equiv.Perm σ) (c : σ → σ) (hc : Function.Involutive c) (hcomm : Function.Commute c F)
    (mark : σ → Prop) [DecidablePred mark] (hopp : ∀ i, mark (c i) ↔ ¬ mark i)
    (Y : σ → MvPowerSeries σ K) (h0 : ∀ k, constantCoeff (Y k) = 0)
    (hY : ∀ k, Y (F k) = (if mark (F k) then X (F k) else 0) + (Y k) ^ p)
    (B C : ι → K) {d : σ →₀ ℕ}
    (hd : coeff d (couplingSum T start (fun u ↦ c (F^[shift u] (start u))) shift B C Y p) ≠ 0) :
    IsSignedMonomial p F c mark d := by
  classical
  have hpar := eq_parameter_of_recurrence F mark Y h0 hY
  have hs {k m} (hn : coeff m (Y k) ≠ 0) :
      ∃ i e, m = Finsupp.single i (p ^ e) ∧ mark i ∧ F^[e] i = k := by
    by_contra h
    apply hn
    simp only [hpar, coeff_apply, parameter, ite_eq_right h]
  rw [couplingSum, map_sum] at hd
  obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero hd
  let J := (Y (start u)) ^ (p ^ (shift u)) * Y (c (F^[shift u] (start u)))
  have hJ {m} (hm : coeff m J ≠ 0) : IsSignedMonomial p F c mark m := by
    change coeff m (_ * _) ≠ 0 at hm
    rw [coeff_mul] at hm
    obtain ⟨⟨x, y⟩, hxy, hmul⟩ := exists_ne_zero_of_sum_ne_zero hm
    obtain ⟨x', hx', rfl⟩ := exists_support_frobenius (shift u) (left_ne_zero_of_mul hmul)
    obtain ⟨i, a, rfl, hi, ha⟩ := hs hx'
    obtain ⟨j, b, rfl, hj, hb⟩ := hs (right_ne_zero_of_mul hmul)
    have hdxy := Finset.mem_antidiagonal.mp hxy
    change p ^ (shift u) • Finsupp.single i (p ^ a) + Finsupp.single j (p ^ b) = m at hdxy
    rw [Finsupp.smul_single, smul_eq_mul, ← pow_add] at hdxy
    have hreach : c (F^[shift u + a] i) = F^[b] j := by rw [Function.iterate_add_apply, ha, hb]
    rw [← hdxy]
    rcases le_total b (shift u + a) with h | h
    · exact signed_of_reaches p F c hcomm mark hopp hi hj h hreach
    · rw [add_comm]
      exact signed_of_reaches p F c hcomm mark hopp hj hi h (by rw [← hreach, hc])
  change coeff d (B u • J + C u • J ^ p) ≠ 0 at hu
  rw [map_add, coeff_smul, coeff_smul] at hu
  by_cases hm : coeff d J = 0
  · have hp : coeff d (J ^ (p ^ 1)) ≠ 0 := fun h ↦ hu (by simp_all)
    obtain ⟨m, hm', he⟩ := exists_support_frobenius 1 hp
    simpa [he] using (hJ hm').frobenius
  · exact hJ hm

end New.ThetaWord
