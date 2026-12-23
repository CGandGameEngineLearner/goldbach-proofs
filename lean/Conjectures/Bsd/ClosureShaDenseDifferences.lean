import Mathlib

namespace ClosureShaDenseDifferencesAux

private theorem cyclic_power_sub {H : AddSubgroup ℝ} {x : ℝ} (hx : 0 < x)
    (hm : x ∈ H) {r : H} (hr : Function.Surjective fun k : ℤ => k • r) :
    ∃ n : ℕ, 0 < n ∧ x = n * |(r : ℝ)| := by
  obtain ⟨k, hk⟩ := hr ⟨x, hm⟩
  have hkR : (k : ℝ) * (r : ℝ) = x := by
    have h := congrArg Subtype.val hk
    simpa [zsmul_eq_mul] using h
  have hpos : 0 < (k : ℝ) * (r : ℝ) := by rw [hkR]; exact hx
  have e : (k : ℝ) * (r : ℝ) = (k.natAbs : ℝ) * |(r : ℝ)| := by
    rw [← abs_of_pos hpos, abs_mul]
    simp
  refine ⟨k.natAbs, ?_, ?_⟩
  · by_contra hk0
    have hz : k.natAbs = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hz, Nat.cast_zero, zero_mul] at e
    have hx0 : x = 0 := by rw [← hkR, e]
    linarith
  · rw [← hkR]
    exact e

private theorem two_logs {p q : Nat.Primes} (hne : p.val < q.val)
    (H : AddSubgroup ℝ) (hp : Real.log p.val ∈ H) (hq : Real.log q.val ∈ H) :
    Dense (H : Set ℝ) := by
  rcases p with ⟨p0, hp0⟩
  rcases q with ⟨q0, hq0⟩
  change p0 < q0 at hne
  change Real.log (p0 : ℝ) ∈ H at hp
  change Real.log (q0 : ℝ) ∈ H at hq
  have hp1 : (1 : ℝ) < (p0 : ℝ) := by exact_mod_cast hp0.one_lt
  have hq1 : (1 : ℝ) < (q0 : ℝ) := by exact_mod_cast hq0.one_lt
  rcases H.dense_or_isCyclic with h | ⟨r, hr⟩
  · exact h
  obtain ⟨m, hm, em⟩ := cyclic_power_sub (Real.log_pos hp1) hp hr
  obtain ⟨n, -, en⟩ := cyclic_power_sub (Real.log_pos hq1) hq hr
  have e : (p0 : ℝ) ^ n = (q0 : ℝ) ^ m := by
    apply Real.log_injOn_pos (pow_pos (zero_lt_one.trans hp1) _)
      (pow_pos (zero_lt_one.trans hq1) _)
    change Real.log ((p0 : ℝ) ^ n) = Real.log ((q0 : ℝ) ^ m)
    rw [Real.log_pow (p0 : ℝ) n, Real.log_pow (q0 : ℝ) m, em, en]
    push_cast
    ring
  have E : p0 ^ n = q0 ^ m := by exact_mod_cast e
  have h : q0 ∣ p0 ^ n := E.symm ▸ dvd_pow_self _ hm.ne'
  exact (hne.not_ge (Nat.le_of_dvd hp0.pos (hq0.dvd_of_dvd_pow h))).elim

theorem dense_differences (P : ℝ → Prop) (nn : ∀ {x}, P x → 0 ≤ x)
    (sub : ∀ {x y}, P x → P y → y ≤ x → P (x - y))
    (logs : ∀ n : ℕ, ∃ p : Nat.Primes, n < p.val ∧ P (Real.log p.val))
    {x : ℝ} (hx : 0 ≤ x) :
    x ∈ closure {z : ℝ | x ≤ z ∧ P z} := by
  obtain ⟨⟨p0, hp0⟩, -, hp⟩ := logs 0
  obtain ⟨⟨q0, hq0⟩, hne, hq⟩ := logs p0
  have zero : P 0 := by simpa using sub hp hp le_rfl
  have hadd {y z : ℝ} (hy : P y) (hz : P z) : P (y + z) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (y + z))
    obtain ⟨⟨r0, hr0⟩, hg, hr⟩ := logs n
    have h : y + z < Real.log (r0 : ℝ) :=
      (Real.lt_log_iff_exp_lt (by exact_mod_cast hr0.pos)).mpr
        (hn.trans (by exact_mod_cast hg))
    have k := sub (sub hr hy (by linarith [nn hz])) hz (by linarith)
    have e := sub hr k (by linarith [nn hy, nn hz])
    rwa [sub_sub, sub_sub_cancel] at e
  let H : AddSubgroup ℝ :=
    { carrier := {z | ∃ a b, P a ∧ P b ∧ z = a - b}
      zero_mem' := ⟨0, 0, zero, zero, (sub_self _).symm⟩, add_mem' := by
        rintro _ _ ⟨a, b, ha, hb, rfl⟩ ⟨c, d, hc, hd, rfl⟩
        exact ⟨a + c, b + d, hadd ha hc, hadd hb hd, by ring⟩
      neg_mem' := by
        rintro _ ⟨a, b, ha, hb, rfl⟩
        exact ⟨b, a, hb, ha, neg_sub ..⟩ }
  have hp0H : Real.log (p0 : ℝ) ∈ H := ⟨_, _, hp, zero, (sub_zero _).symm⟩
  have hq0H : Real.log (q0 : ℝ) ∈ H := ⟨_, _, hq, zero, (sub_zero _).symm⟩
  have hpne : (⟨p0, hp0⟩ : Nat.Primes).val < (⟨q0, hq0⟩ : Nat.Primes).val := hne
  have dense := two_logs hpne H hp0H hq0H
  refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
  obtain ⟨z, hz, h1, h2⟩ := dense.exists_between (show x < x + ε by linarith)
  refine ⟨z, ⟨h1.le, ?_⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := hz
  exact sub ha hb (by linarith)

end ClosureShaDenseDifferencesAux

open ClosureShaDenseDifferencesAux in
theorem Conjectures.Bsd.ClosureShaDenseDifferences :
    ∀ (P : ℝ → Prop), (∀ {x : ℝ}, P x → 0 ≤ x) →
    (∀ {x y : ℝ}, P x → P y → y ≤ x → P (x - y)) →
    (∀ n : ℕ, ∃ p : Nat.Primes, n < p.val ∧ P (Real.log (p.val : ℝ))) →
    ∀ {x : ℝ}, 0 ≤ x → x ∈ closure {z : ℝ | x ≤ z ∧ P z} := by
  intro P nn sub logs x hx
  exact dense_differences P nn sub logs hx
