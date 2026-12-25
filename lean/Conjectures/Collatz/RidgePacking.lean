import Mathlib

namespace FiniteIterationAux

private def it {α : Type} (F : α → α) (n : ℕ) (x : α) : α :=
  Nat.rec (motive := fun _ => α) x (fun _ y => F y) n

private theorem periodicInjective {α : Type} (F : α → α) (t : ℕ)
    (x y : α) (hx : ∃ a : ℕ, 0 < a ∧ it F a x = x)
    (hy : ∃ b : ℕ, 0 < b ∧ it F b y = y)
    (he : it F t x = it F t y) : x = y := by
  have hadd (a b : ℕ) (z : α) : it F (a+b) z = it F b (it F a z) := by
    induction b with
    | zero => rfl
    | succ b ih =>
      change F (it F (a+b) z) = F (it F b (it F a z))
      rw [ih]
  have multiples (z : α) (a : ℕ) (h : it F a z = z) (k : ℕ) :
      it F (k*a) z = z := by
    induction k with
    | zero => simp [it]
    | succ k ih => rw [Nat.succ_mul, hadd, ih, h]
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  let m := (t+1)*a*b
  have hm₁ : t+1 ≤ (t+1)*a := Nat.le_mul_of_pos_right _ ha
  have hm₂ : (t+1)*a ≤ m := Nat.le_mul_of_pos_right _ hb
  have htm : t ≤ m := by omega
  have hrx : it F m x = x := by
    rw [show m = ((t+1)*b)*a by dsimp [m]; ring]
    exact multiples x a hxa _
  have hry : it F m y = y := multiples y b hyb _
  have h := congrArg (it F (m-t)) he
  rw [← hadd, ← hadd, Nat.add_sub_of_le htm, hrx, hry] at h
  exact h

private theorem finitePacking (F : ℕ → ℕ) (L : ℕ → ℕ → ℕ)
    (threshold : ℕ → ℝ) (q : ℝ)
    (H : ∃ U : ℝ, 0 < U ∧ ∀ u Y t : ℕ, 2 ≤ Y → threshold Y ≤ (t:ℝ) →
      (((Finset.Ico u (u+Y)).image (fun z => (it F t z,L t z))).card : ℝ) ≤ U*(Y:ℝ)^q) :
    ∃ V : ℝ, 0 < V ∧ ∀ u Y : ℕ, 0 < Y → ∀ S : Finset ℕ,
      (∀ z ∈ S, u ≤ z ∧ z < u+Y ∧ 0 < z ∧ ∃ A : ℕ, 0 < A ∧ it F A z = z) →
      (S.card:ℝ) ≤ V*(Y:ℝ)^q := by
  classical
  obtain ⟨U,hU,hH⟩ := H
  refine ⟨max U 1, by positivity, ?_⟩
  intro u Y hY S hS
  have hsub : S ⊆ Finset.Ico u (u+Y) := by
    intro z hz
    exact Finset.mem_Ico.mpr ⟨(hS z hz).1,(hS z hz).2.1⟩
  by_cases h1 : Y = 1
  · have hc : S.card ≤ 1 := by
      have h := Finset.card_le_card hsub
      rwa [Nat.card_Ico, Nat.add_sub_cancel_left, h1] at h
    have hc' : (S.card:ℝ) ≤ 1 := by exact_mod_cast hc
    simpa [h1] using hc'.trans (le_max_right U (1:ℝ))
  · let t := ⌈threshold Y⌉₊
    have ht : threshold Y ≤ (t:ℝ) := Nat.le_ceil _
    have he : (S.image (fun z => (it F t z,L t z))).card = S.card := by
      apply Finset.card_image_iff.mpr
      intro z hz z' hz' h
      exact periodicInjective F t z z' (hS z hz).2.2.2 (hS z' hz').2.2.2
        (congrArg Prod.fst h)
    have hc := Finset.card_le_card (Finset.image_subset_image (f := fun z => (it F t z,L t z)) hsub)
    rw [he] at hc
    calc
      (S.card:ℝ) ≤ _ := by exact_mod_cast hc
      _ ≤ U*(Y:ℝ)^q := hH u Y t (by omega) ht
      _ ≤ max U 1*(Y:ℝ)^q :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)

end FiniteIterationAux

theorem Conjectures.Collatz.RidgePacking : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let q : ℝ := 46583 / 50000; let H : Prop := ∃ U : ℝ, 0 < U ∧ ∀ u Y t : ℕ, 2 ≤ Y → (241 / 20 : ℝ) * (Real.log (2 * (Y : ℝ)) / Real.log 2) ≤ (t : ℝ) → (((Finset.Ico u (u + Y)).image (fun z => (X t z, W t z))).card : ℝ) ≤ U * (Y : ℝ) ^ q; H → ∃ V : ℝ, 0 < V ∧ ∀ u Y : ℕ, 0 < Y → ∀ S : Finset ℕ, (∀ z ∈ S, u ≤ z ∧ z < u + Y ∧ 0 < z ∧ ∃ A : ℕ, 0 < A ∧ X A z = z) → (S.card : ℝ) ≤ V * (Y : ℝ) ^ q)) := by
  classical
  intro T X O W q H hH
  exact FiniteIterationAux.finitePacking T W (fun Y => (241/20 : ℝ)*(Real.log (2*(Y:ℝ))/Real.log 2)) q hH
