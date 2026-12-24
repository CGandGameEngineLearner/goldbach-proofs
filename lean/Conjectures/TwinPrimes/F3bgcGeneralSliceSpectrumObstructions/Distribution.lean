import Conjectures.TwinPrimes.F3bgcGeneralSliceSpectrumObstructions.Match
-- SPDX-License-Identifier: Apache-2.0

/-
SPDX-License-Identifier: Apache-2.0
The uniform estimate for a partition measure. At fixed product, all
prime assignments arise by reindexing one witness assignment.
-/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace GenThree.Counter
open FlatThree

def hit (n : ℕ) {L : ℕ} (m : Box L → I → ℕ) (P : Family) (F : R) :=
  (trials n L).filter fun e => atom (m e.1) (readRow e.2) P = F

def atomBound : ℕ := (Fintype.card Block)^(Fintype.card Block) * rangeBound

theorem count_cover {α β : Type} [Fintype α] [DecidableEq α] (E : Finset β)
    (f : (α → α) → Finset β) (u v w : ℕ)
    (hs : ∀ x ∈ E, ∃ σ, x ∈ f σ) (h : ∀ σ, (f σ).card * u ≤ v*w) :
    E.card*u ≤ v*((Fintype.card α)^(Fintype.card α)*w) := by
  have hsub : E ⊆ univ.biUnion f := by
    intro x hx
    obtain ⟨σ,hσ⟩ := hs x hx
    exact mem_biUnion.mpr ⟨σ,mem_univ _,hσ⟩
  apply (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ _σ : α → α, v*w := sum_le_sum fun σ _ => h σ
    _ = _ := by rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fun,mul_left_comm]

variable {n L : ℕ} {S : Block} {P : Family} {m : Box L → I → ℕ}
  {e e' : Trial n L} {F : R}

theorem reorder (a : ∀ x, Labels n S (m x)) (t : Tiling S P)
    (h : e ∈ hit n m P F) (h' : e' ∈ hit n m P F) :
    ∃ σ : Block → Block, ∀ B ∈ P, stamp m e B = stamp m e' (σ B) := by
  obtain ⟨hv,he⟩ := mem_filter.mp h
  obtain ⟨hv',he'⟩ := mem_filter.mp h'
  have p := (a e.1).pr (rowTable (trial_mem.mp hv)) t Subset.rfl
  have p' := (a e'.1).pr (rowTable (trial_mem.mp hv')) t Subset.rfl
  have heq := p.inj p' (he.trans he'.symm)
  have hh (B : Block) : ∃ C, B ∈ P → stamp m e B = stamp m e' C := by
    by_cases hb : B ∈ P
    · have hh' : stamp m e B ∈ stones (m e'.1) (readRow e'.2) P := by
        rw [← heq]; exact mem_image_of_mem _ hb
      obtain ⟨C,_,hc⟩ := mem_image.mp hh'
      exact ⟨C,fun _ => hc.symm⟩
    exact ⟨B,fun h₀ => (hb h₀).elim⟩
  choose σ hσ using hh
  exact ⟨σ,hσ⟩

theorem Frame.hit_count (h : Frame n L) (a : ∀ x, Labels n S (m x)) (u : Offset S m)
    (s : Supply n) (t : Tiling S P) (F : R) :
    (hit n m P F).card * (primes n).card ≤ (trials n L).card * atomBound := by
  rcases (hit n m P F).eq_empty_or_nonempty with h₀|⟨e₀,he₀⟩
  · rw [h₀,card_empty,zero_mul]; exact Nat.zero_le _
  let f (σ : Block → Block) := matchesAll n m P (fun B => stamp m e₀ (σ B))
  refine count_cover (hit n m P F) f (primes n).card (trials n L).card rangeBound ?_ ?_
  · intro e he
    obtain ⟨σ,hσ⟩ := reorder a t he he₀
    exact ⟨σ,mem_filter.mpr ⟨(mem_filter.mp he).1,hσ⟩⟩
  exact fun σ => h.match_bound a u s t (fun B => stamp m e₀ (σ B))

def weightBound (S : Block) : ℝ := ∑ P ∈ parts S, |coeffOf S P| * atomBound

def scale (n L : ℕ) := ((primes n).card:ℝ)/(trials n L).card

def mean (n : ℕ) {L : ℕ} (f : Trial n L → ℝ) :=
  scale n L * ∑ e ∈ trials n L, f e

theorem Frame.frequency (h : Frame n L) (a : ∀ x, Labels n S (m x)) (u : Offset S m)
    (s : Supply n) (t : Tiling S P) (F : R) :
    scale n L * (hit n m P F).card ≤ atomBound := by
  have ht : (0:ℝ) < (trials n L).card := by exact_mod_cast h.trials_pos s
  rw [scale,div_mul_eq_mul_div,div_le_iff₀ ht,mul_comm,mul_comm (atomBound:ℝ)]
  exact_mod_cast h.hit_count a u s t F

theorem Frame.mean_charge (h : Frame n L) (a : ∀ x, Labels n S (m x)) (u : Offset S m)
    (s : Supply n) (F : R) :
    |mean n (fun e : Trial n L => charge S (m e.1) (readRow e.2) F)| ≤ weightBound S := by
  unfold mean charge
  rw [sum_comm,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun P hp => ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change |scale n L * ((hit n m P F).card * coeffOf S P)| ≤ _
  have hn : 0 ≤ scale n L := by unfold scale; positivity
  rw [← mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg hn (Nat.cast_nonneg _)),mul_comm]
  exact mul_le_mul_of_nonneg_left (h.frequency a u s (part_mem.mp hp) F) (abs_nonneg _)

theorem weightBound_nonneg (S : Block) : 0 ≤ weightBound S :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

end GenThree.Counter
