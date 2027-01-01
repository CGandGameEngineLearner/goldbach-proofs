import Conjectures.EdgePublic.FerroTrueOrbitDensity.Basic
import Conjectures.EdgePublic.FerroTrueOrbitDensity.WordSeries

noncomputable section
namespace FTOD

open Finset
open scoped Classical

variable {A B I J : Type}

/-- Independent letters on disjoint components. -/
def disjointLetters (τ : I → Equiv.Perm A) (ρ : J → Equiv.Perm B) :
    I ⊕ J → Equiv.Perm (A ⊕ B)
  | .inl i => Equiv.Perm.sumCongr (τ i) 1
  | .inr j => Equiv.Perm.sumCongr 1 (ρ j)

private def shuffle (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), (n.choose i : ℝ) * a i * b (n-i)

private lemma shuffle_succ (a b : ℕ → ℝ) (n : ℕ) :
    shuffle a b (n+1) =
      shuffle (fun i => a (i+1)) b n + shuffle a (fun j => b (j+1)) n := by
  let t := fun i => ((n+1).choose i : ℝ) * a i * b (n+1-i)
  let u := fun i => (n.choose i : ℝ) * a (i+1) * b (n-i)
  let v := fun i => (n.choose i : ℝ) * a i * b (n-i+1)
  have hz : t 0 = v 0 := by simp [t, v]
  have hv : v (n+1) = 0 := by simp [v]
  have hs (i : ℕ) (hi : i ∈ range (n+1)) : t (i+1) = u i + v (i+1) := by
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    dsimp only [t, u, v]
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
    by_cases he : i = n
    · simp [he]
    · rw [show n-(i+1)+1 = n-i by omega]
      ring
  change (∑ i ∈ range (n+1+1), t i) =
    (∑ i ∈ range (n+1), u i) + (∑ i ∈ range (n+1), v i)
  rw [sum_range_succ' t, sum_congr rfl hs, sum_add_distrib, add_assoc,
    hz, ← sum_range_succ' v, sum_range_succ v, hv, add_zero]

private lemma shuffle_left [Fintype I] (a : I → ℕ → ℝ) (b : ℕ → ℝ) (n : ℕ) :
    (∑ i, shuffle (a i) b n) = shuffle (fun k => ∑ i, a i k) b n := by
  unfold shuffle
  rw [sum_comm]
  simp only [mul_sum, sum_mul]

private lemma shuffle_right [Fintype J] (a : ℕ → ℝ) (b : J → ℕ → ℝ) (n : ℕ) :
    (∑ j, shuffle a (b j) n) = shuffle a (fun k => ∑ j, b j k) n := by
  unfold shuffle
  rw [sum_comm]
  simp only [mul_sum]

variable [Fintype I] [Fintype J]

private def disjointWords (τ : I → Equiv.Perm A) (f : Equiv.Perm A → ℝ) (n : ℕ) : ℝ :=
  ∑ p : Fin n → I, f (FSM.net τ p)

private lemma disjointWords_zero (τ : I → Equiv.Perm A) (f : Equiv.Perm A → ℝ) :
    disjointWords τ f 0 = f 1 := by
  simp [disjointWords, FSM.net]

variable [Fintype A] [Fintype B]

private lemma disjointWords_succ (τ : I → Equiv.Perm A) (f : Equiv.Perm A → ℝ) (n : ℕ) :
    disjointWords τ f (n+1) = ∑ i, disjointWords τ (fun u => f (τ i * u)) n := by
  unfold disjointWords
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => I)).sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => congrArg f (FSM.snoc τ p i)

private lemma disjoint_shuffle (τ : I → Equiv.Perm A) (ρ : J → Equiv.Perm B)
    (f : Equiv.Perm A → ℝ) (h : Equiv.Perm B → ℝ) (F : Equiv.Perm (A ⊕ B) → ℝ)
    (hf : ∀ u v, F (Equiv.Perm.sumCongr u v) = f u * h v) (n : ℕ) :
    disjointWords (disjointLetters τ ρ) F n =
      shuffle (disjointWords τ f) (disjointWords ρ h) n := by
  induction n generalizing F f h with
  | zero =>
    simpa [shuffle, disjointWords_zero, Equiv.Perm.sumCongr_one] using hf 1 1
  | succ n ih =>
    have hl (i : I) : disjointWords (disjointLetters τ ρ)
          (fun s => F (disjointLetters τ ρ (.inl i) * s)) n =
        shuffle (disjointWords τ (fun u => f (τ i * u))) (disjointWords ρ h) n := by
      apply ih
      intro u v
      simp only [disjointLetters, Equiv.Perm.sumCongr_mul, one_mul, hf]
    have hr (j : J) : disjointWords (disjointLetters τ ρ)
          (fun s => F (disjointLetters τ ρ (.inr j) * s)) n =
        shuffle (disjointWords τ f) (disjointWords ρ (fun v => h (ρ j * v))) n := by
      apply ih
      intro u v
      simp only [disjointLetters, Equiv.Perm.sumCongr_mul, one_mul, hf]
    rw [disjointWords_succ, Fintype.sum_sum_type, shuffle_succ]
    simp only [hl, hr, disjointWords_succ]
    rw [shuffle_left, shuffle_right]

theorem disjoint_word_sum (τ : I → Equiv.Perm A) (ρ : J → Equiv.Perm B)
    (f : Equiv.Perm A → ℝ) (h : Equiv.Perm B → ℝ) (F : Equiv.Perm (A ⊕ B) → ℝ)
    (hf : ∀ (u : Equiv.Perm A) (v : Equiv.Perm B),
      F (Equiv.sumCongr u v) = f u * h v) (n : ℕ) :
    (∑ p : Fin n → I ⊕ J, F (FSM.net (disjointLetters τ ρ) p)) =
      ∑ k ∈ range (n+1), (n.choose k : ℝ) * (∑ p : Fin k → I, f (FSM.net τ p)) *
        (∑ p : Fin (n-k) → J, h (FSM.net ρ p)) :=
  disjoint_shuffle τ ρ f h F hf n

private lemma shuffle_coeff (g : ℝ) {n k : ℕ} (hk : k ≤ n) (a b : ℝ) :
    g^n / (n.factorial:ℝ) * ((n.choose k : ℝ) * a * b) =
      (g^k / (k.factorial:ℝ) * a) * (g^(n-k) / ((n-k).factorial:ℝ) * b) := by
  rw [Nat.cast_choose ℝ hk,
    show g^n = g^k * g^(n-k) by rw [← pow_add, Nat.add_sub_of_le hk]]
  have hz : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The exponential word sum factors for multiplicative observables on
the two components, without a sign assumption on the letter rate. -/
theorem totf_disjoint (τ : I → Equiv.Perm A) (ρ : J → Equiv.Perm B)
    (g : ℝ) (f : Equiv.Perm A → ℝ) (h : Equiv.Perm B → ℝ)
    (F : Equiv.Perm (A ⊕ B) → ℝ)
    (hf : ∀ (u : Equiv.Perm A) (v : Equiv.Perm B),
      F (Equiv.sumCongr u v) = f u * h v) :
    FSM.totf (disjointLetters τ ρ) g F = FSM.totf τ g f * FSM.totf ρ g h := by
  unfold FSM.totf
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (FSM.tot_summable τ g f).norm (FSM.tot_summable ρ g h).norm]
  refine tsum_congr fun n => ?_
  rw [disjoint_word_sum τ ρ f h F hf n, mul_sum]
  exact sum_congr rfl fun k hk => shuffle_coeff g (Nat.le_of_lt_succ (mem_range.mp hk)) _ _

end FTOD

end

noncomputable section
namespace FTOD

variable {A B C : Type} [DecidableEq C]

/-- Relabel a pair of edge systems, with all destinations on the starting side. -/
def seam (e : A ⊕ B ≃ C) (f : A × Fin 3 → A) (g : B × Fin 3 → B)
    (p : C × Fin 3) : Equiv.Perm C :=
  Equiv.swap p.1 (e (Sum.elim (fun x => Sum.inl (f (x,p.2)))
    (fun y => Sum.inr (g (y,p.2))) (e.symm p.1)))

lemma seam_swap (e : A ⊕ B ≃ C) (f : A × Fin 3 → A) (g : B × Fin 3 → B)
    (p : C × Fin 3) : ∃ x y, seam e f g p = Equiv.swap x y := by
  unfold seam
  exact ⟨_, _, rfl⟩

lemma seam_left (e : A ⊕ B ≃ C) (f : A × Fin 3 → A) (g : B × Fin 3 → B)
    (x : A) (i : Fin 3) :
    seam e f g (e (.inl x),i) = Equiv.swap (e (.inl x)) (e (.inl (f (x,i)))) := by
  simp [seam]

lemma seam_right (e : A ⊕ B ≃ C) (f : A × Fin 3 → A) (g : B × Fin 3 → B)
    (y : B) (i : Fin 3) :
    seam e f g (e (.inr y),i) = Equiv.swap (e (.inr y)) (e (.inr (g (y,i)))) := by
  simp [seam]

lemma seam_letters [DecidableEq A] [DecidableEq B] (e : A ⊕ B ≃ C)
    (f : A × Fin 3 → A) (g : B × Fin 3 → B) :
    ∃ s : (A × Fin 3) ⊕ (B × Fin 3) ≃ C × Fin 3, ∀ i,
      seam e f g (s i) = e.permCongr (disjointLetters
        (fun x : A × Fin 3 => Equiv.swap x.1 (f x))
        (fun y : B × Fin 3 => Equiv.swap y.1 (g y)) i) := by
  refine ⟨(Equiv.sumProdDistrib A B (Fin 3)).symm.trans
    (Equiv.prodCongr e (Equiv.refl (Fin 3))), ?_⟩
  rintro (⟨x,i⟩ | ⟨y,i⟩)
  · change seam e f g (e (.inl x),i) =
      e.permCongr (Equiv.Perm.sumCongr (Equiv.swap x (f (x,i))) (1 : Equiv.Perm B))
    rw [seam_left, Equiv.Perm.sumCongr_swap_one, permCongr_swap]
  · change seam e f g (e (.inr y),i) =
      e.permCongr (Equiv.Perm.sumCongr (1 : Equiv.Perm A) (Equiv.swap y (g (y,i))))
    rw [seam_right, Equiv.Perm.sumCongr_one_swap, permCongr_swap]

end FTOD

end
