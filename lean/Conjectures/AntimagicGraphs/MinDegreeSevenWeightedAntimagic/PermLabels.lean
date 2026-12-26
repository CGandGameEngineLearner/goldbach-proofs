import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.PermBasic

/-! Extensions of bijections by assigning an endpoint of a consecutive interval. -/
namespace WAM.Perm

variable {ι E : Type} [AddCommGroup E] [Module K E]

def lab (a : ℕ) (s : Finset ι) (l : ι → ℕ) : Prop :=
  Set.BijOn l (s : Set ι) (Set.Icc (a + 1) (a + s.card))

def total (a n : ℕ) : K :=
  ∑ t ∈ Finset.Icc (a + 1) (a + n), (t : K)

def wt (s : Finset ι) (g : ι → E) (l : ι → ℕ) : E :=
  ∑ i ∈ s, (l i : K) • g i

def misses (a : ℕ) (s : Finset ι) (g : ι → E) (P : E → K) : Prop :=
  ∀ l : ι → ℕ, lab a s l → P (wt s g l) = 0

variable {a : ℕ} {s : Finset ι} {g : ι → E} {l : ι → ℕ} {P : E → K} {r : ι}

lemma lab_exists (a : ℕ) (s : Finset ι) : ∃ l, lab a s l := by
  apply s.finite_toSet.exists_bijOn_of_encard_eq
  rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard,
    Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc]
  congr 1
  omega

lemma lab.sum (h : lab a s l) : ∑ i ∈ s, (l i : K) = total a s.card := by
  apply Finset.sum_bij (fun i _ => l i)
  · exact fun i hi => Finset.mem_Icc.mpr (h.1 hi)
  · exact fun i hi j hj he => h.2.1 hi hj he
  · intro n hn
    obtain ⟨i, hi, he⟩ := h.2.2 (Finset.mem_Icc.mp hn)
    exact ⟨i, hi, he⟩
  · exact fun i _ => rfl

variable [DecidableEq ι]

lemma total_erase (a : ℕ) (hr : r ∈ s) :
    total a s.card = total a (s.erase r).card + ((a : K) + (s.card : K)) := by
  have hp : 0 < s.card := Finset.card_pos.mpr ⟨r, hr⟩
  have hset : Finset.Icc (a+1) (a+s.card) =
      insert (a+s.card) (Finset.Icc (a+1) (a+(s.erase r).card)) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.card_erase_of_mem hr]
    omega
  have hout : a+s.card ∉ Finset.Icc (a+1) (a+(s.erase r).card) := by
    simp only [Finset.mem_Icc, Finset.card_erase_of_mem hr]
    omega
  unfold total
  rw [hset, Finset.sum_insert hout, Nat.cast_add]
  ring

lemma extend_wt (hr : r ∈ s) (g : ι → E) {l : ι → ℕ} (b : ℕ)
    (I : Set ℕ) (hl : Set.BijOn l (↑(s.erase r)) I) (hb : b ∉ I)
    (hi : insert b I = Set.Icc (a + 1) (a + s.card)) :
    ∃ L, lab a s L ∧ wt s g L = wt (s.erase r) g l + (b : K) • g r := by
  let L : ι → ℕ := fun i => if i = r then b else l i
  have he : Set.EqOn l L ↑(s.erase r) := fun i h => (ite_eq_right (Finset.mem_erase.mp h).1).symm
  have hlr : L r = b := ite_eq_left rfl
  have hx := (hl.congr he).insert (a := r) (by rwa [hlr])
  rw [← Finset.coe_insert, Finset.insert_erase hr, hlr, hi] at hx
  refine ⟨L, hx, ?_⟩
  unfold wt
  rw [← s.sum_erase_add _ hr, hlr]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [he hi]

lemma misses.high (h : misses a s g P) (hr : r ∈ s) (hl : lab a (s.erase r) l) :
    P (wt (s.erase r) g l + ((a : K) + (s.card : K)) • g r) = 0 := by
  have hp : 0 < s.card := Finset.card_pos.mpr ⟨r, hr⟩
  obtain ⟨L, hL, he⟩ := extend_wt (a := a) hr g (a+s.card) _ hl
    (by simp only [Set.mem_Icc, Finset.card_erase_of_mem hr]; omega)
    (by
      ext i
      simp only [Set.mem_insert_iff, Set.mem_Icc, Finset.card_erase_of_mem hr]
      omega)
  rw [Nat.cast_add] at he
  rw [← he]
  exact h L hL

lemma misses.low (h : misses a s g P) (hr : r ∈ s) (hl : lab a (s.erase r) l) :
    P (wt (s.erase r) g l + ((∑ i ∈ s, g i) + (a : K) • g r)) = 0 := by
  have hp : 0 < s.card := Finset.card_pos.mpr ⟨r, hr⟩
  have hu : Set.BijOn (fun n : ℕ => n + 1)
      (Set.Icc (a + 1) (a + (s.erase r).card)) (Set.Icc (a + 2) (a+s.card)) := by
    rw [Finset.card_erase_of_mem hr]
    constructor
    · rintro i ⟨hi, hi'⟩
      exact ⟨by dsimp; omega, by dsimp; omega⟩
    · constructor
      · exact fun i _ j _ he => Nat.succ.inj he
      · rintro i ⟨hi, hi'⟩
        exact ⟨i-1, ⟨by omega, by omega⟩, by dsimp; omega⟩
  obtain ⟨L, hL, he⟩ := extend_wt (a := a) hr g (a+1) _ (hu.comp hl)
    (by simp only [Set.mem_Icc]; omega)
    (by ext i; simp only [Set.mem_insert_iff, Set.mem_Icc]; omega)
  have hw : wt (s.erase r) g ((fun n : ℕ => n + 1) ∘ l) =
      wt (s.erase r) g l + ∑ i ∈ s.erase r, g i := by
    unfold wt
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Function.comp_apply, Nat.cast_succ]
    module
  have hz := h L hL
  rw [he, hw, Nat.cast_succ] at hz
  rw [← s.sum_erase_add g hr]
  convert hz using 2
  module

end WAM.Perm
