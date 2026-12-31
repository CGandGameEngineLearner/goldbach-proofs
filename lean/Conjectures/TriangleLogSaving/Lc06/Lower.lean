import Conjectures.TriangleLogSaving.Lc06.Score
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace LC06
open Finset

lemma score_offset (a : ℕ) (f : Bits → ℕ) (t : List (Bits × Bits)) :
    score (fun b => a + f b) t = score f t := by
  induction t with
  | nil => rfl
  | cons e t ih => simp only [score, Nat.add_left_cancel_iff, ih]

private lemma score_cover {n : ℕ} (f : Bits → ℕ) (g : Fin n → Bits → ℕ)
    (h : ∀ b c, (∀ i, g i b = g i c) → f b = f c) (t : List (Bits × Bits)) :
    score f t ≤ ∑ i, score (g i) t := by
  induction t with
  | nil => simp [score]
  | cons e t ih =>
    simp only [score, sum_add_distrib]
    refine Nat.add_le_add ?_ ih
    split
    · exact Nat.zero_le _
    · rename_i hne
      obtain ⟨i, hi⟩ := not_forall.mp (mt (h e.1 e.2) hne)
      have hle := single_le_sum (f := fun j => if g j e.1 = g j e.2 then 0 else 1)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      simpa [hi] using hle

def Valid (W : Bits → Finset ℕ) (s : Bool) : Prop :=
  ∀ h ∈ Icc 1 (k / 2), ∃ c : ℕ, ∃ f : Bits → ℕ,
    Model s f ∧ ∀ b, C (W b) h = c + f b

def Totals (W : Bits → Finset ℕ) : Prop :=
  ∀ b, (W b).card = 335 ∧ G (W b) = 570+b.card ∧ H (W b) = 110

lemma Totals.pass_eq {W : Bits → Finset ℕ} (hg : Totals W) (b : Bits) :
    pass (W b) = if 5 ≤ b.card then 1 else 0 := by
  obtain ⟨a,d,e⟩ := hg b
  unfold pass M
  rw [a,d,e]
  split <;> split <;> omega

lemma pass_lower {W : Bits → Finset ℕ} {s : Bool} (hg : Totals W) (hv : Valid W s)
    {n : ℕ} (h : Fin n → ℕ) (hh : ∀ i, h i ∈ Icc 1 (k / 2))
    (hsep : ∀ b c, (∀ i, C (W b) (h i) = C (W c) (h i)) → pass (W b) = pass (W c)) :
    (if s then 2 else 3) ≤ n := by
  let q := fun i b => C (W b) (h i)
  have hs := score_cover (fun b => pass (W b)) q hsep testPass
  have he : score (fun b => pass (W b)) testPass = 5 := by
    rw [show (fun b => pass (W b)) = (fun b : Bits => if 5 ≤ b.card then 1 else 0)
      from funext hg.pass_eq]
    decide +kernel
  rw [he] at hs
  have hle : 5 ≤ ∑ _ : Fin n, (if s then 3 else 2 : ℕ) := by
    refine hs.trans (sum_le_sum fun i _ => ?_)
    obtain ⟨a,f,hf,hc⟩ := hv (h i) (hh i)
    rw [show q i = fun b => a + f b from funext hc, score_offset]
    exact (score_bound hf).1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hle
  cases s <;> simp at * <;> omega

lemma g_lower {W : Bits → Finset ℕ} {s : Bool} (hg : Totals W) (hv : Valid W s)
    {n : ℕ} (h : Fin n → ℕ) (hh : ∀ i, h i ∈ Icc 1 (k / 2))
    (hsep : ∀ b c, (∀ i, C (W b) (h i) = C (W c) (h i)) → G (W b) = G (W c)) :
    4 ≤ n := by
  let q := fun i b => C (W b) (h i)
  have hs := score_cover (fun b => G (W b)) q hsep testG
  have he : score (fun b => G (W b)) testG = 14 := by
    rw [show (fun b => G (W b)) = (fun b : Bits => 570 + b.card)
      from funext (fun b => (hg b).2.1)]
    decide +kernel
  rw [he] at hs
  have hle : 14 ≤ ∑ _ : Fin n, (4 : ℕ) := by
    refine hs.trans (sum_le_sum fun i _ => ?_)
    obtain ⟨a,f,hf,hc⟩ := hv (h i) (hh i)
    rw [show q i = fun b => a + f b from funext hc, score_offset]
    exact (score_bound hf).2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hle
  omega

end LC06
