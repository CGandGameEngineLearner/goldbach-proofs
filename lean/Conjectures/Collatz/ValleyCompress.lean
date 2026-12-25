import Mathlib

namespace VCAux

theorem card_filter_range_add (P : ℕ → Prop) [DecidablePred P] (n L : ℕ) :
    ((Finset.range (n + L)).filter P).card =
      ((Finset.range n).filter P).card + ((Finset.range L).filter (fun t => P (n + t))).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_range_add _ n L

section
variable (T : ℕ → ℕ) (hT : ∀ b, T b = if b % 2 = 0 then b / 2 else (3 * b + 1) / 2)
include hT

theorem odd_run (a s : ℕ) : ∀ k, (∀ t, t < k → T^[s + t] a % 2 = 1) →
    2 ^ k * (T^[s + k] a + 1) = 3 ^ k * (T^[s] a + 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro h
    have hk := ih (fun t ht => h t (by omega))
    have hodd := h k (by omega)
    rw [show s + (k + 1) = (s + k) + 1 by omega, Function.iterate_succ_apply', hT (T^[s + k] a),
      if_neg (by omega)]
    have h3 : 2 * ((3 * T^[s + k] a + 1) / 2) = 3 * T^[s + k] a + 1 := by omega
    calc 2 ^ (k + 1) * ((3 * T^[s + k] a + 1) / 2 + 1)
        = 2 ^ k * (2 * ((3 * T^[s + k] a + 1) / 2) + 2) := by ring
      _ = 2 ^ k * (3 * (T^[s + k] a + 1)) := by rw [h3]; ring
      _ = 3 * (2 ^ k * (T^[s + k] a + 1)) := by ring
      _ = 3 * (3 ^ k * (T^[s] a + 1)) := by rw [hk]
      _ = 3 ^ (k + 1) * (T^[s] a + 1) := by ring

theorem even_run (a s : ℕ) : ∀ e, (∀ t, t < e → T^[s + t] a % 2 = 0) →
    T^[s] a = 2 ^ e * T^[s + e] a := by
  intro e
  induction e with
  | zero =>
    intro _
    simp
  | succ e ih =>
    intro h
    have he := ih (fun t ht => h t (by omega))
    have hev := h e (by omega)
    rw [show s + (e + 1) = (s + e) + 1 by omega, Function.iterate_succ_apply', hT (T^[s + e] a),
      if_pos hev, he]
    have h2 : T^[s + e] a = 2 * (T^[s + e] a / 2) := by omega
    calc 2 ^ e * T^[s + e] a = 2 ^ e * (2 * (T^[s + e] a / 2)) := by rw [← h2]
      _ = 2 ^ (e + 1) * (T^[s + e] a / 2) := by ring

theorem main (a p : ℕ) (hp : 0 < p) (ha : a % 2 = 1) (hper : T^[p] a = a)
    (hlast : T^[p - 1] a % 2 = 0) :
    ∃ (m : ℕ) (x k e : ℕ → ℕ),
      m = ((Finset.range p).filter (fun i => T^[i] a % 2 = 0 ∧ T^[i + 1] a % 2 = 1)).card ∧
      0 < m ∧
      (∀ i, i ≤ m → x i % 2 = 1) ∧
      (∀ i, i < m → 0 < k i ∧ 0 < e i ∧ 2 ^ k i * (2 ^ e i * x (i + 1) + 1) = 3 ^ k i * (x i + 1)) ∧
      x 0 = a ∧ x m = a ∧
      (∑ i ∈ Finset.range m, (k i + e i)) = p ∧
      (∑ i ∈ Finset.range m, k i) = ((Finset.range p).filter (fun i => T^[i] a % 2 = 1)).card ∧
      ∀ j, j ≤ m → x j = T^[∑ i ∈ Finset.range j, (k i + e i)] a := by
  have hperm : ∀ n, T^[p * n] a = a := by
    intro n
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hper n
  have hex0 : ∀ s, ∃ t, T^[s + t] a % 2 = 0 := by
    intro s
    refine ⟨p * s + (p - 1) - s, ?_⟩
    have h1 : s ≤ p * s := by nlinarith
    rw [show s + (p * s + (p - 1) - s) = (p - 1) + p * s by omega, Function.iterate_add_apply,
      hperm]
    exact hlast
  have hex1 : ∀ s, ∃ t, T^[s + t] a % 2 = 1 := by
    intro s
    refine ⟨p * (s + 1) - s, ?_⟩
    have h1 : s + 1 ≤ p * (s + 1) := by nlinarith
    rw [show s + (p * (s + 1) - s) = p * (s + 1) by omega, hperm]
    exact ha
  obtain ⟨kk, hkk1, hkk2⟩ : ∃ kk : ℕ → ℕ, (∀ s, T^[s + kk s] a % 2 = 0) ∧
      ∀ s t, t < kk s → T^[s + t] a % 2 = 1 := by
    refine ⟨fun s => Nat.find (hex0 s), fun s => Nat.find_spec (hex0 s), fun s t ht => ?_⟩
    have := Nat.find_min (hex0 s) ht
    omega
  obtain ⟨ee, hee1, hee2⟩ : ∃ ee : ℕ → ℕ, (∀ s, T^[s + ee s] a % 2 = 1) ∧
      ∀ s t, t < ee s → T^[s + t] a % 2 = 0 := by
    refine ⟨fun s => Nat.find (hex1 s), fun s => Nat.find_spec (hex1 s), fun s t ht => ?_⟩
    have := Nat.find_min (hex1 s) ht
    omega
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℕ → ℕ, S 0 = 0 ∧
      ∀ j, S (j + 1) = S j + kk (S j) + ee (S j + kk (S j)) :=
    ⟨fun j => Nat.rec 0 (fun _ y => y + kk y + ee (y + kk y)) j, rfl, fun j => rfl⟩
  have hSodd : ∀ j, T^[S j] a % 2 = 1 := by
    intro j
    cases j with
    | zero =>
      rw [hS0]
      exact ha
    | succ j =>
      rw [hS]
      exact hee1 (S j + kk (S j))
  have hkpos : ∀ j, 0 < kk (S j) := by
    intro j
    by_contra h
    have h0 : kk (S j) = 0 := by omega
    have h1 := hkk1 (S j)
    rw [h0, Nat.add_zero] at h1
    have := hSodd j
    omega
  have hepos : ∀ j, 0 < ee (S j + kk (S j)) := by
    intro j
    by_contra h
    have h0 : ee (S j + kk (S j)) = 0 := by omega
    have h1 := hee1 (S j + kk (S j))
    rw [h0, Nat.add_zero] at h1
    have := hkk1 (S j)
    omega
  have hblock : ∀ j, 2 ^ kk (S j) * (2 ^ ee (S j + kk (S j)) * T^[S (j + 1)] a + 1) =
      3 ^ kk (S j) * (T^[S j] a + 1) := by
    intro j
    have hA := odd_run T hT a (S j) (kk (S j)) (hkk2 (S j))
    have hB := even_run T hT a (S j + kk (S j)) (ee (S j + kk (S j))) (hee2 (S j + kk (S j)))
    rw [hS, ← hB]
    exact hA
  have hSge : ∀ j, j ≤ S j := by
    intro j
    induction j with
    | zero => rw [hS0]
    | succ j ih =>
      rw [hS]
      have := hkpos j
      omega
  have hNS : ∀ j, ∑ i ∈ Finset.range j, (kk (S i) + ee (S i + kk (S i))) = S j := by
    intro j
    induction j with
    | zero => simp [hS0]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih, hS]
      omega
  have hcntV : ∀ j, ((Finset.range (S j)).filter
      (fun i => T^[i] a % 2 = 0 ∧ T^[i + 1] a % 2 = 1)).card = j := by
    intro j
    induction j with
    | zero => simp [hS0]
    | succ j ih =>
      rw [show S (j + 1) = S j + (kk (S j) + ee (S j + kk (S j))) by rw [hS]; omega,
        card_filter_range_add, ih, card_filter_range_add]
      have h1 : ((Finset.range (kk (S j))).filter
          (fun t => T^[S j + t] a % 2 = 0 ∧ T^[S j + t + 1] a % 2 = 1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t ht
        have := hkk2 (S j) t (Finset.mem_range.mp ht)
        omega
      have h2 : ((Finset.range (ee (S j + kk (S j)))).filter
          (fun t => T^[S j + (kk (S j) + t)] a % 2 = 0 ∧
            T^[S j + (kk (S j) + t) + 1] a % 2 = 1)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨ee (S j + kk (S j)) - 1, ?_⟩
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨ht, hv0, hv1⟩
          by_contra hne
          have := hee2 (S j + kk (S j)) (t + 1) (by omega)
          rw [show S j + kk (S j) + (t + 1) = S j + (kk (S j) + t) + 1 by omega] at this
          omega
        · intro ht
          have hep := hepos j
          refine ⟨by omega, ?_, ?_⟩
          · have := hee2 (S j + kk (S j)) t (by omega)
            rw [show S j + kk (S j) + t = S j + (kk (S j) + t) by omega] at this
            exact this
          · have := hee1 (S j + kk (S j))
            rw [show S j + kk (S j) + ee (S j + kk (S j)) = S j + (kk (S j) + t) + 1 by omega]
              at this
            exact this
      rw [h1, h2]
  have hcntO : ∀ j, ((Finset.range (S j)).filter (fun i => T^[i] a % 2 = 1)).card =
      ∑ i ∈ Finset.range j, kk (S i) := by
    intro j
    induction j with
    | zero => simp [hS0]
    | succ j ih =>
      rw [show S (j + 1) = S j + (kk (S j) + ee (S j + kk (S j))) by rw [hS]; omega,
        card_filter_range_add, ih, card_filter_range_add, Finset.sum_range_succ]
      have h1 : ((Finset.range (kk (S j))).filter (fun t => T^[S j + t] a % 2 = 1)).card =
          kk (S j) := by
        rw [Finset.filter_true_of_mem, Finset.card_range]
        intro t ht
        exact hkk2 (S j) t (Finset.mem_range.mp ht)
      have h2 : ((Finset.range (ee (S j + kk (S j)))).filter
          (fun t => T^[S j + (kk (S j) + t)] a % 2 = 1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t ht
        have := hee2 (S j + kk (S j)) t (Finset.mem_range.mp ht)
        rw [show S j + kk (S j) + t = S j + (kk (S j) + t) by omega] at this
        omega
      rw [h1, h2, add_zero]
  obtain ⟨j0, hj0, hj0min⟩ : ∃ j0, p ≤ S j0 ∧ ∀ j, j < j0 → S j < p := by
    have hexj : ∃ j, p ≤ S j := ⟨p, hSge p⟩
    refine ⟨Nat.find hexj, Nat.find_spec hexj, fun j hj => ?_⟩
    have := Nat.find_min hexj hj
    omega
  obtain ⟨j, rfl⟩ : ∃ j, j0 = j + 1 := by
    rcases Nat.eq_zero_or_pos j0 with h | h
    · rw [h, hS0] at hj0
      omega
    · exact ⟨j0 - 1, by omega⟩
  have hSj : S j < p := hj0min j (by omega)
  have hSp : S (j + 1) = p := by
    by_contra hne
    have hlt : p < S (j + 1) := by omega
    rw [hS] at hlt
    by_cases hc : p - 1 < S j + kk (S j)
    · have := hkk2 (S j) (p - 1 - S j) (by omega)
      rw [show S j + (p - 1 - S j) = p - 1 by omega] at this
      omega
    · have := hee2 (S j + kk (S j)) (p - (S j + kk (S j))) (by omega)
      rw [show S j + kk (S j) + (p - (S j + kk (S j))) = p by omega, hper] at this
      omega
  refine ⟨j + 1, fun i => T^[S i] a, fun i => kk (S i), fun i => ee (S i + kk (S i)),
    ?_, by omega, fun i _ => hSodd i, fun i _ => ⟨hkpos i, hepos i, hblock i⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hSp]
    exact (hcntV (j + 1)).symm
  · show T^[S 0] a = a
    rw [hS0]
    rfl
  · show T^[S (j + 1)] a = a
    rw [hSp, hper]
  · show ∑ i ∈ Finset.range (j + 1), (kk (S i) + ee (S i + kk (S i))) = p
    rw [hNS, hSp]
  · show ∑ i ∈ Finset.range (j + 1), kk (S i) = _
    rw [← hSp]
    exact (hcntO (j + 1)).symm
  · intro j' _
    show T^[S j'] a = T^[∑ i ∈ Finset.range j', (kk (S i) + ee (S i + kk (S i)))] a
    rw [hNS]

end

end VCAux

theorem Conjectures.Collatz.ValleyCompress : (by
  classical
  exact (
    let T : ℕ → ℕ := fun a => if a % 2 = 0 then a / 2 else (3 * a + 1) / 2
    let path : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun m x k e =>
      (∀ i : ℕ, i ≤ m → x i % 2 = 1) ∧
      (∀ i : ℕ, i < m → 0 < k i ∧ 0 < e i ∧
        2 ^ k i * (2 ^ e i * x (i + 1) + 1) = 3 ^ k i * (x i + 1))
    let K : (ℕ → ℕ) → ℕ → ℕ := fun k j => ∑ i ∈ Finset.range j, k i
    let N : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ := fun k e j =>
      ∑ i ∈ Finset.range j, (k i + e i)
    
    ∀ (a p : ℕ), 0 < p → a % 2 = 1 → T^[p] a = a → T^[p - 1] a % 2 = 0 →
    let m := ((Finset.range p).filter (fun i =>
      T^[i] a % 2 = 0 ∧ T^[i + 1] a % 2 = 1)).card
    0 < m ∧ ∃ x k e : ℕ → ℕ, path m x k e ∧ x 0 = a ∧ x m = a ∧
      N k e m = p ∧ K k m = ((Finset.range p).filter (fun i => T^[i] a % 2 = 1)).card ∧
      ∀ j : ℕ, j ≤ m → x j = T^[N k e j] a)) := by
  intro T path K N a p hp ha hper hlast m
  have hT : ∀ b, T b = if b % 2 = 0 then b / 2 else (3 * b + 1) / 2 := fun b => rfl
  obtain ⟨m', x, k, e, hm, hpos, hodd, hstep, hx0, hxm, hN, hK, hxj⟩ :=
    VCAux.main T hT a p hp ha hper hlast
  have hmm : m = m' := hm.symm
  rw [hmm]
  exact ⟨hpos, x, k, e, ⟨hodd, hstep⟩, hx0, hxm, hN, hK, hxj⟩
