import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Defs
namespace TW
variable {F : Type} [Field F] {n : ℕ}
theorem detZero (O : ValuationSubring F) (ϖ : Fˣ) (ψ : F → ℂˣ) (W : G F n → ℂ)
    (hψ : ∀ x, (∀ t ∈ O, ψ (x*t) = 1) ↔ x ∈ O)
    (hl : ∀ u, N u → ∀ g, W (u * g) = (θ ψ u : ℂ) * W g)
    (hr : ∀ k, K O k → ∀ g, W (g*k) = W g)
    (hiwa : ∀ g : G F n, ∃ (a : Fin n → ℤ) (u k : G F n), N u ∧ K O k ∧ g = u * D ϖ a * k)
    (hdom : ∀ a : Fin n → ℤ, W (D ϖ a) ≠ 0 → Antitone a)
    (hsum : ∀ a : Fin n → ℤ, Antitone a → ∃ (m : ℕ) (k : Fin m → G F n),
      (∀ i, K O (k i)) ∧ (∃ i, k i = 1) ∧ (∑ i, W (k i * D ϖ a)) = 0)
    (score : (Fin n → ℤ) → ℕ)
    (hstep : ∀ a b : Fin n → ℤ, Antitone a → Antitone b → ∀ u k l : G F n, N u →
      K O k → K O l → k * D ϖ a * l = u * D ϖ b →
      score b < score a ∨ (b = a ∧ ∀ i j : Fin n, i.val + 1 = j.val → u.val i j ∈ O)) :
    ∀ g, W g = 0 := by
  classical
  have hdiag (t : ℕ) : ∀ a : Fin n → ℤ, score a = t → W (D ϖ a) = 0 := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro a ht
      by_contra hn
      have ha := hdom a hn
      obtain ⟨m, k, hk, ⟨i₀, hi₀⟩, hz⟩ := hsum a ha
      let s := Finset.univ.filter (fun i => W (k i * D ϖ a) ≠ 0)
      have hs : s.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hi₀, one_mul]⟩⟩
      have he (i : Fin m) (h : i ∈ s) : W (k i * D ϖ a) = W (D ϖ a) := by
        have hne := (Finset.mem_filter.mp h).2
        obtain ⟨b, u, l, hu, hL, eg⟩ := hiwa (k i * D ϖ a)
        rw [eg, hr l hL, hl u hu] at hne ⊢
        have hb : W (D ϖ b) ≠ 0 := fun e => hne (by rw [e, mul_zero])
        have hinv : K O l⁻¹ := by
          intro x y
          rw [inv_inv]
          exact (hL x y).symm
        rcases hstep a b ha (hdom b hb) u (k i) l⁻¹ hu (hk i) hinv (by rw [eg, mul_inv_cancel_right]) with hlt | ⟨e, hm⟩
        · exact (hb (ih _ (hlt.trans_eq ht) b rfl)).elim
        subst b
        have hθ : θ ψ u = 1 := by
          unfold θ
          have hh := (hψ 1).mpr O.one_mem
          simp only [one_mul] at hh
          apply hh
          apply O.sum_mem
          intro i _
          apply O.sum_mem
          intro j _
          split
          · exact hm i j (by assumption)
          · exact O.zero_mem
        rw [hθ, Units.val_one, one_mul]
      have H : (s.card : ℂ) * W (D ϖ a) = 0 := by
        calc
          _ = ∑ _i ∈ s, W (D ϖ a) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ i ∈ s, W (k i * D ϖ a) := Finset.sum_congr rfl (fun i hi => (he i hi).symm)
          _ = ∑ i, W (k i * D ϖ a) := by
            apply Finset.sum_subset (Finset.subset_univ s)
            intro i hi hi'
            exact not_not.mp (fun h => hi' (Finset.mem_filter.mpr ⟨hi,h⟩))
          _ = 0 := hz
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hs.card_pos.ne') hn H
  intro g
  obtain ⟨a, u, k, hu, hk, rfl⟩ := hiwa g
  rw [hr k hk, hl u hu, hdiag _ a rfl, mul_zero]
end TW
namespace TW

private theorem diffT {n : ℕ} (a : Fin n → ℤ) (j : Fin n) :
    tail a (n - j.val) - tail a (n - j.val - 1) = a j := by
  unfold tail
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · rw [if_pos (by omega), if_neg (by omega), sub_zero]
  · intro k _ hk
    by_cases h : k.val < j.val
    · rw [if_neg (by omega), if_neg (by omega), sub_self]
    · rw [if_pos (by omega), if_pos (by omega), sub_self]
  · simp

private def ceilingTail {n : ℕ} (a : Fin n → ℤ) (r : ℕ) : ℤ :=
  tail (fun _ : Fin n => tail a n - tail a (n-1)) r

def score {n : ℕ} (a : Fin n → ℤ) : ℕ :=
  ∑ r ∈ Finset.range (n+1), (ceilingTail a r - tail a r).toNat

theorem decrease {n : ℕ} (a b : Fin n → ℤ) (hb : Antitone b)
    (ht : tail a n = tail b n) (hle : ∀ r, r ≤ n → tail a r ≤ tail b r)
    (hne : b ≠ a) : score b < score a := by
  have aux : ∀ r, tail b r ≤ ceilingTail b r ∧ ceilingTail b r ≤ ceilingTail a r := by
    intro r
    constructor
    · unfold ceilingTail
      unfold tail
      apply Finset.sum_le_sum
      intro i _
      split
      · let j : Fin n := ⟨0, by omega⟩
        have hj := diffT b j
        have jj : j.val = 0 := rfl
        rw [jj, Nat.sub_zero] at hj
        change b i ≤ tail b n - tail b (n-1)
        rw [hj]
        exact hb (by omega)
      · exact le_rfl
    · unfold ceilingTail
      unfold tail
      apply Finset.sum_le_sum
      intro i _
      split
      · change tail b n - tail b (n-1) ≤ tail a n - tail a (n-1)
        have := hle (n-1) (by omega)
        omega
      · exact le_rfl
  have hs : ∃ r, r ≤ n ∧ tail a r < tail b r := by
    by_contra! h
    have he : ∀ r, r ≤ n → tail a r = tail b r := fun r hr => le_antisymm (hle r hr) (h r hr)
    apply hne
    funext j
    have h₁ := diffT a j
    rw [he (n-j.val) (by omega), he (n-j.val-1) (by omega), diffT b j] at h₁
    exact h₁
  unfold score
  apply Finset.sum_lt_sum
  · intro r hr
    have h1 := hle r (by simpa using hr)
    have h2 := (aux r).2
    omega
  · obtain ⟨r,hr,h⟩ := hs
    refine ⟨r, by simpa using hr, ?_⟩
    obtain ⟨h₁,h₂⟩ := aux r
    omega
end TW

