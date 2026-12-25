import Mathlib
import Conjectures.Collatz.EscapeBlock

open scoped BigOperators

private def cT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def cTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => cT y) k
private def cS (k : ℕ) : ℕ := ∑ s ∈ Finset.range (k + 1), min (k.choose s) (2 * 3 ^ s)

private lemma escapeWindowAux : ∀ k a : ℕ, ∀ A : Finset ℕ,
    (∀ n ∈ A, a ≤ n ∧ n < a + 2 ^ k) → Set.InjOn (cTn k) (↑A : Set ℕ) →
    A.card ≤ 2 * cS k := by
  classical
  intro k a A hbox hinj
  let q := a / 2 ^ k
  let r := a % 2 ^ k
  have hsplit : a = q * 2 ^ k + r := by
    have h := Nat.div_add_mod a (2 ^ k)
    dsimp [q, r]
    rw [mul_comm]
    exact h.symm
  have hrlt : r < 2 ^ k := by
    dsimp [r]
    exact Nat.mod_lt _ (by positivity)
  let B0 : Finset ℕ := Finset.Ico (q * 2 ^ k) ((q + 1) * 2 ^ k)
  let A0 : Finset ℕ := A.filter (fun n => n ∈ B0)
  let A1 : Finset ℕ := A.filter (fun n => n ∉ B0)
  have hbox0 : ∀ n ∈ A0, q * 2 ^ k ≤ n ∧ n < (q + 1) * 2 ^ k := by
    intro n hn
    exact Finset.mem_Ico.mp (Finset.mem_filter.mp hn).2
  have hbox1 : ∀ n ∈ A1, (q + 1) * 2 ^ k ≤ n ∧ n < ((q + 1) + 1) * 2 ^ k := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnA, hnB⟩
    have hbn := hbox n hnA
    have hge0 : q * 2 ^ k ≤ n := by
      have ha0 : q * 2 ^ k ≤ a := by nlinarith [hsplit]
      omega
    have hge1 : (q + 1) * 2 ^ k ≤ n := by
      have : ¬ n < (q + 1) * 2 ^ k := by
        intro hlt
        exact hnB (Finset.mem_Ico.mpr ⟨hge0, hlt⟩)
      omega
    have hlt2 : n < ((q + 1) + 1) * 2 ^ k := by
      have hpow : 0 < 2 ^ k := by positivity
      have h1 : q * 2 ^ k + 2 ^ k = (q + 1) * 2 ^ k := by ring
      have h2 : (q + 1) * 2 ^ k + 2 ^ k = ((q + 1) + 1) * 2 ^ k := by ring
      have h3 : a + 2 ^ k = q * 2 ^ k + r + 2 ^ k := by rw [hsplit]
      have h4 : r + 2 ^ k < 2 ^ k + 2 ^ k := by omega
      nlinarith [hbn.2, h4, h3, hsplit, hpow]
    exact ⟨hge1, hlt2⟩
  have hinj0 : Set.InjOn (cTn k) (↑A0 : Set ℕ) := by
    apply hinj.mono
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
  have hinj1 : Set.InjOn (cTn k) (↑A1 : Set ℕ) := by
    apply hinj.mono
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
  have h0 : A0.card ≤ cS k := Conjectures.Collatz.EscapeBlock k q A0 hbox0 hinj0
  have h1 : A1.card ≤ cS k := Conjectures.Collatz.EscapeBlock k (q + 1) A1 hbox1 hinj1
  have hcard := Finset.card_filter_add_card_filter_not (s := A) (p := fun n => n ∈ B0)
  calc
    A.card = A0.card + A1.card := hcard.symm
    _ ≤ cS k + cS k := Nat.add_le_add h0 h1
    _ = 2 * cS k := by ring

theorem Conjectures.Collatz.EscapeWindow : by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let S : ℕ → ℕ := fun k => ∑ s ∈ Finset.range (k + 1), min (k.choose s) (2 * 3 ^ s); ∀ k a : ℕ, ∀ A : Finset ℕ, (∀ n ∈ A, a ≤ n ∧ n < a + 2 ^ k) → Set.InjOn (Tn k) (↑A : Set ℕ) → A.card ≤ 2 * S k) := by
  classical
  dsimp only
  intro k a A hbox hinj
  exact escapeWindowAux k a A hbox hinj
