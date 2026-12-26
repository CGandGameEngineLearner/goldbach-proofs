import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.StarGap

/-! Ordering all marks, with an anchor represented by its center. -/
namespace WAM.StarOrder

open WAM.StarRank WAM.StarGap

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def leaves (m : X → Y) : Finset Y := Finset.univ \ Finset.univ.image m

lemma mem_leaves (m : X → Y) (y : Y) : y ∈ leaves m ↔ y ∉ Set.range m := by
  simp [leaves, Set.mem_range]

lemma anchor_not_leaf (m : X → Y) (x : X) : m x ∉ leaves m := by
  rw [mem_leaves]
  exact fun h => h ⟨x, rfl⟩

lemma sum_split (m : X → Y) (hm : Function.Injective m) (v : Y → ℤ) :
    ∑ y, v y = (∑ y ∈ leaves m, v y) + ∑ i, v (m i) := by
  have h := Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image m)) (f := v)
  rw [Finset.sum_image hm.injOn] at h
  exact h.symm

lemma sum_star (f : Y → X) (m : X → Y) (h : ∀ x, f (m x) = x)
    (v : Y → ℤ) (i : X) :
    (∑ y with f y = i, v y) =
      (∑ y ∈ leaves m with f y = i, v y) + v (m i) := by
  rw [Finset.sum_filter, Finset.sum_filter, sum_split m (Function.LeftInverse.injective h)]
  simp [h]

def mark (s : Finset Y) (p : Y → ℤ) (f : Y → X) (g : X → ℤ) (y : Y) : ℤ :=
  if y ∈ s then p y else g (f y)

/-- A leaf precedes all centers in the gap immediately following it. -/
def code (s : Finset Y) (p : Y → ℤ) (f : Y → X) (g : X → ℤ) (y : Y) : ℤ :=
  2 * mark s p f g y + if y ∈ s then 0 else 1

noncomputable def label (s : Finset Y) (p : Y → ℤ) (f : Y → X) (g : X → ℤ) : Y → ℕ :=
  rank Finset.univ (code s p f g)

noncomputable def score (s : Finset Y) (p : Y → ℤ) (f : Y → X) (g : X → ℤ) (y : Y) : ℤ :=
  level s p (mark s p f g y) + label s p f g y

lemma score_injective {s : Finset Y} {p : Y → ℤ} (hp : Set.InjOn p ↑s)
    (f : Y → X) (g : X → ℤ) : Function.Injective (score s p f g) := by
  have hs {y z : Y} (h : key (code s p f g) y < key (code s p f g) z) :
      score s p f g y < score s p f g z := by
    have hc := key_le h.le
    have hmark : mark s p f g y ≤ mark s p f g z := by
      unfold code at hc
      split_ifs at hc <;> omega
    exact add_lt_add_of_le_of_lt (level_mono hp hmark)
      (by unfold label; exact_mod_cast rank_lt (Finset.mem_univ _) h)
  intro y z he
  rcases lt_trichotomy (key (code s p f g) y) (key (code s p f g) z) with h|h|h
  · exact False.elim ((hs h).ne he)
  · exact key_injective _ h
  · exact False.elim ((hs h).ne he.symm)

lemma leaf_before_leaf {s : Finset Y} (b : Y → ℤ) (f : Y → X) (g : X → ℤ)
    {z y : Y} (hz : z ∈ s) (hy : y ∈ s) :
    key (code s (pos s b) f g) z ≤ key (code s (pos s b) f g) y ↔ key b z ≤ key b y := by
  constructor
  · intro h
    have h' := key_le h
    simp only [code, mark, if_pos hz, if_pos hy] at h'
    apply (pos_le_iff hz).mp
    omega
  · intro h
    rcases h.lt_or_eq with h|h
    · apply le_of_lt
      apply key_lt
      have hl := pos_lt hy h
      simp only [code, mark, if_pos hz, if_pos hy]
      omega
    · rw [key_injective b h]

lemma anchor_before_leaf (f : Y → X) (m : X → Y) (h : ∀ x, f (m x) = x)
    (p : Y → ℤ) (g : X → ℤ) (x : X) {y : Y} (hy : y ∈ leaves m) :
    key (code (leaves m) p f g) (m x) ≤ key (code (leaves m) p f g) y ↔
      g x < p y := by
  constructor
  · intro hk
    have hc := key_le hk
    simp only [code, mark, if_pos hy, if_neg (anchor_not_leaf m x), h] at hc
    omega
  · intro hlt
    apply le_of_lt
    apply key_lt
    simp only [code, mark, if_pos hy, if_neg (anchor_not_leaf m x), h]
    omega

lemma label_leaf (f : Y → X) (m : X → Y) (h : ∀ x, f (m x) = x)
    (b : Y → ℤ) (g : X → ℤ) {y : Y} (hy : y ∈ leaves m) :
    (label (leaves m) (pos (leaves m) b) f g y : ℤ) =
      (rank (leaves m) b y : ℤ) + ∑ j, if g j < pos (leaves m) b y then 1 else 0 := by
  rw [label, rank, rank, ← Finset.sum_boole, ← Finset.sum_boole,
    sum_split m (Function.LeftInverse.injective h)]
  congr 1
  · apply Finset.sum_congr rfl
    intro z hz
    simp only [leaf_before_leaf b f g hz hy]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [anchor_before_leaf f m h _ g j hy]

end WAM.StarOrder
