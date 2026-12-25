import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Ring

private def colT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def colTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => colT y) k
private def colW (n x : ℕ) : Finset ℕ := (Finset.range n).filter (fun i => colTn i x % 2 = 1)

private lemma colTn_succ_shift : ∀ j x : ℕ, colTn (j + 1) x = colTn j (colT x)
  | 0, _ => rfl
  | j + 1, x => by
    change colT (colTn (j + 1) x) = colT (colTn j (colT x))
    rw [colTn_succ_shift j x]

private lemma parity_step (k u v : ℕ) (hpar : u % 2 = v % 2)
    (hmod : Nat.ModEq (2 ^ k) (colT u) (colT v)) : Nat.ModEq (2 ^ (k + 1)) u v := by
  have h2 : Nat.ModEq (2 ^ (k + 1)) (2 * colT u) (2 * colT v) := by
    have hm := hmod.mul_left' 2
    rw [show 2 * 2 ^ k = 2 ^ (k + 1) by ring] at hm
    exact hm
  unfold colT at h2
  by_cases hu : u % 2 = 0
  · have hv : v % 2 = 0 := hpar.symm.trans hu
    rw [if_pos hu, if_pos hv] at h2
    have hu2 : 2 * (u / 2) = u := by omega
    have hv2 : 2 * (v / 2) = v := by omega
    rw [hu2, hv2] at h2
    exact h2
  · have hv : v % 2 ≠ 0 := by omega
    rw [if_neg hu, if_neg hv] at h2
    have hu2 : 2 * ((3 * u + 1) / 2) = 3 * u + 1 := by omega
    have hv2 : 2 * ((3 * v + 1) / 2) = 3 * v + 1 := by omega
    rw [hu2, hv2] at h2
    have h3 : Nat.ModEq (2 ^ (k + 1)) (3 * u) (3 * v) := Nat.ModEq.add_right_cancel' 1 h2
    have hcop : Nat.Coprime (2 ^ (k + 1)) 3 := (show Nat.Coprime 2 3 by decide).pow_left (k + 1)
    exact Nat.ModEq.cancel_left_of_coprime hcop h3

private lemma mod_of_code_eq : ∀ k u v : ℕ, colW k u = colW k v → Nat.ModEq (2 ^ k) u v
  | 0, u, v, _ => Nat.modEq_one
  | k + 1, u, v, hW => by
    have hpar : u % 2 = v % 2 := by
      have h0 : (0 ∈ colW (k + 1) u) ↔ (0 ∈ colW (k + 1) v) := by rw [hW]
      have hu0 : (0 ∈ colW (k + 1) u) ↔ u % 2 = 1 := by
        unfold colW; rw [Finset.mem_filter, Finset.mem_range]; simp [colTn]
      have hv0 : (0 ∈ colW (k + 1) v) ↔ v % 2 = 1 := by
        unfold colW; rw [Finset.mem_filter, Finset.mem_range]; simp [colTn]
      rw [hu0, hv0] at h0
      omega
    have hWt : colW k (colT u) = colW k (colT v) := by
      ext j
      simp only [colW, Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hj, hp⟩
      · refine ⟨hj, ?_⟩
        have hmem : j + 1 ∈ colW (k + 1) u := by
          simp only [colW, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by rw [colTn_succ_shift]; exact hp⟩
        rw [hW] at hmem
        have hp' := (Finset.mem_filter.mp hmem).2
        rw [colTn_succ_shift] at hp'
        exact hp'
      · refine ⟨hj, ?_⟩
        have hmem : j + 1 ∈ colW (k + 1) v := by
          simp only [colW, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by rw [colTn_succ_shift]; exact hp⟩
        rw [← hW] at hmem
        have hp' := (Finset.mem_filter.mp hmem).2
        rw [colTn_succ_shift] at hp'
        exact hp'
    exact parity_step k u v hpar (mod_of_code_eq k (colT u) (colT v) hWt)


private lemma return_word_inj (n : ℕ) :
    Set.InjOn (colW n) (Finset.Ico (2 ^ n) (2 ^ (n + 1)) : Set ℕ) := by
  intro u hu v hv heq
  have hmod : Nat.ModEq (2 ^ n) u v := mod_of_code_eq n u v heq
  have hu' := Finset.mem_Ico.mp hu
  have hv' := Finset.mem_Ico.mp hv
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  change u % 2 ^ n = v % 2 ^ n at hmod
  have hu_eq : u = 2 ^ n + u % 2 ^ n := by
    have hdiv : u / 2 ^ n = 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    have := (Nat.div_add_mod u (2 ^ n)).symm
    rw [hdiv, mul_one] at this
    exact this
  have hv_eq : v = 2 ^ n + v % 2 ^ n := by
    have hdiv : v / 2 ^ n = 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    have := (Nat.div_add_mod v (2 ^ n)).symm
    rw [hdiv, mul_one] at this
    exact this
  omega

private lemma return_word_image (n : ℕ) :
    (Finset.Ico (2 ^ n) (2 ^ (n + 1))).image (colW n) = (Finset.range n).powerset := by
  have hsub : (Finset.Ico (2 ^ n) (2 ^ (n + 1))).image (colW n) ⊆ (Finset.range n).powerset := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hcard1 : ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).image (colW n)).card = 2 ^ n := by
    rw [Finset.card_image_of_injOn (return_word_inj n), Nat.card_Ico, pow_succ]
    omega
  have hcard2 : (Finset.range n).powerset.card = 2 ^ n := by
    rw [Finset.card_powerset, Finset.card_range]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard1, hcard2])

theorem Conjectures.Collatz.ReturnLayer : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; ∀ n k : ℕ, ((I n).filter (fun x => K n x = k)).card = Nat.choose n k)) := by
  classical
  dsimp only
  intro n k
  set S : Finset ℕ := (Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x => (colW n x).card = k)
  have hinj : Set.InjOn (colW n) (S : Set ℕ) :=
    (return_word_inj n).mono (Finset.filter_subset _ _)
  have himg : S.image (colW n) = (Finset.range n).powersetCard k := by
    ext s
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨x, ⟨_, hxcard⟩, rfl⟩
      exact ⟨Finset.filter_subset _ _, hxcard⟩
    · rintro ⟨hsub, hcard⟩
      have hmem : s ∈ (Finset.Ico (2 ^ n) (2 ^ (n + 1))).image (colW n) := by
        rw [return_word_image n]
        exact Finset.mem_powerset.mpr hsub
      rcases Finset.mem_image.mp hmem with ⟨x, hxI, hxW⟩
      exact ⟨x, ⟨hxI, by rw [hxW]; exact hcard⟩, hxW⟩
  calc S.card = (S.image (colW n)).card := (Finset.card_image_of_injOn hinj).symm
    _ = ((Finset.range n).powersetCard k).card := by rw [himg]
    _ = Nat.choose n k := by rw [Finset.card_powersetCard, Finset.card_range]
