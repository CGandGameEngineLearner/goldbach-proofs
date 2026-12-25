import Mathlib
noncomputable section
open Module

namespace SunLow

/-- The rank grows until the image is the whole target. The initial
injectivity range follows from a bound on the degree of the norm. -/
lemma rank_growth (r : ℕ → ℕ) (d n t : ℕ) (hd : 3 ≤ d) (hd' : d ≤ 4)
    (h1 : ∀ k, d*(k+4) < n → d*k ≤ r k)
    (h2 : ∀ k, r k ≤ n)
    (h3 : ∀ k, r k < n → r k < r (k+1))
    (h4 : Monotone r) (ht : n + 100 ≤ d*t) : r t = n := by
  have key (k : ℕ) : n ≤ r k + 20 → k + 20 ≤ t → r t = n := by
    intro hx hy
    by_contra he
    have hb : ∀ i ≤ 20, r k + i ≤ r (k+i) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        have hz : r (k+i) ≤ r t := h4 (by omega)
        have hz' := h2 t
        have hh := h3 (k+i) (by omega)
        rw [← Nat.add_assoc k i 1]
        specialize ih (by omega)
        omega
    have hf := hb 20 le_rfl
    have hg := h4 hy
    have hh := h2 t
    omega
  rcases show d = 3 ∨ d = 4 by omega with rfl|rfl
  · by_cases h : n ≤ 20
    · exact key 0 (by omega) (by omega)
    · have hi := h1 ((n-1)/3-4) (by omega)
      exact key ((n-1)/3-4) (by omega) (by omega)
  · by_cases h : n ≤ 20
    · exact key 0 (by omega) (by omega)
    · have hi := h1 ((n-1)/4-4) (by omega)
      exact key ((n-1)/4-4) (by omega) (by omega)

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def levels (u : Submodule K V) (Y : V →ₗ[K] V) : ℕ → Submodule K V
  | 0 => ⊥
  | k+1 => u ⊔ (levels u Y k).map Y

lemma levels_mono (u : Submodule K V) (Y : V →ₗ[K] V) :
    Monotone (levels u Y) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => rw [levels];exact bot_le
  | succ k ih =>
    change u ⊔ (levels u Y k).map Y ≤ u ⊔ (levels u Y (k+1)).map Y
    exact sup_le_sup le_rfl (Submodule.map_mono ih)

theorem interpolation (u : Submodule K V) (Y : V →ₗ[K] V)
    (d t : ℕ) (hd : 3 ≤ d) (hd' : d ≤ 4)
    (hinj : ∀ k, d*(k+4) < finrank K V → d*k ≤ finrank K (levels u Y k))
    (hspan : ∃ l, levels u Y l = ⊤)
    (ht : finrank K V + 100 ≤ d*t) : levels u Y t = ⊤ := by
  have hm := levels_mono u Y
  have hr : Monotone (fun k => finrank K (levels u Y k)) :=
    fun i j hij => Submodule.finrank_mono (hm hij)
  apply Submodule.eq_top_of_finrank_eq
  refine rank_growth _ d _ t hd hd' hinj (fun k => Submodule.finrank_le _) ?_ hr ht
  intro k hk
  by_contra! he
  have hs : levels u Y k = levels u Y (k+1) :=
    Submodule.eq_of_le_of_finrank_le (hm (Nat.le_succ _)) he
  have hfix (i : ℕ) : levels u Y (k+i) = levels u Y k := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← Nat.add_assoc,levels,ih]
      exact hs.symm
  obtain ⟨l,hl⟩ := hspan
  have hle := hm (Nat.le_add_left l k)
  rw [hl,hfix] at hle
  rw [top_unique hle,finrank_top] at hk
  exact lt_irrefl _ hk

end SunLow
