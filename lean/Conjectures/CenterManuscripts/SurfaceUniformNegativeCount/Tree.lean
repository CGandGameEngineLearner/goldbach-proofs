import Mathlib
namespace Twig
noncomputable section

abbrev Path := List Bool
def cost (x y : ℝ) : Path → ℝ
  | [] => x+y
  | true :: w => cost (x+y) y w
  | false :: w => cost (x+y) x w
termination_by w => w.length

def all (L x y : ℝ) := {w | cost x y w ≤ L}
def mass (L x y : ℝ) := L^2 / (x*y)

lemma splitM {x y : ℝ} (L : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    mass L (x+y) y + mass L (x+y) x = mass L x y := by
  have : 0 < x := by linarith
  have : 0 < y := by linarith
  unfold mass
  field_simp


lemma cost_ge {x y : ℝ} (w : Path) (hx : 1 ≤ x) (hy : 1 ≤ y) : x+y ≤ cost x y w := by
  induction w generalizing x y with
  | nil => exact by rw [cost]
  | cons i w ih =>
    cases i <;> rw [cost] 
    · linarith [ih (show 1 ≤ x+y by linarith) hx]
    · linarith [ih (show 1 ≤ x+y by linarith) hy]

lemma all_empty {x y L : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : L < x+y) :
    all L x y = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw => h.not_ge ((cost_ge w hx hy).trans hw)

lemma all_count_aux (n : ℕ) {x y L : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hle : x+y ≤ L)
    (hn : L < x+y+n) : (all L x y).Finite ∧ ((all L x y).ncard : ℝ) + 1 ≤ mass L x y := by
  induction n generalizing x y with
  | zero => simp at hn; linarith
  | succ n ih =>
    push_cast at hn
    have hx' : 0 < x := by linarith
    have hy' : 0 < y := by linarith
    have hm (z : ℝ) (hz : 1 ≤ z) (hz' : z ≤ x+y) :
        (all L (x+y) z).Finite ∧ ((all L (x+y) z).ncard : ℝ) + 1 ≤ mass L (x+y) z := by
      by_cases h : x+y+z ≤ L
      · exact ih (by linarith) hz h (by linarith)
      rw [all_empty (by linarith) hz (lt_of_not_ge h)]
      have : 0 < z := by linarith
      simp only [Set.ncard_empty, Nat.cast_zero, zero_add, mass, le_div_iff₀ (by positivity : 0 < (x+y)*z)]
      refine ⟨Set.finite_empty, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ x+y),pow_le_pow_left₀ (by positivity : 0 ≤ x+y) hle 2]
    obtain ⟨ft,ht⟩ := hm y hy (by linarith)
    obtain ⟨ff,hf⟩ := hm x hx (by linarith)
    let a := List.cons true '' all L (x+y) y
    let b := List.cons false '' all L (x+y) x
    have ha : a.Finite := ft.image _
    have hb : b.Finite := ff.image _
    have hs : all L x y ⊆ {[]} ∪ (a ∪ b) := by
      intro w hw
      change cost x y w ≤ L at hw
      cases w with
      | nil => exact Or.inl rfl
      | cons i w =>
        cases i <;> rw [cost] at hw
        · exact Or.inr (Or.inr ⟨w,hw,rfl⟩)
        · exact Or.inr (Or.inl ⟨w,hw,rfl⟩)
    have fin := (Set.finite_singleton ([] : Path)).union (ha.union hb)
    refine ⟨fin.subset hs, ?_⟩
    have hc : (all L x y).ncard ≤ 1 + ((all L (x+y) y).ncard + (all L (x+y) x).ncard) := by
      apply (Set.ncard_le_ncard hs fin).trans
      apply (Set.ncard_union_le _ _).trans
      rw [Set.ncard_singleton]
      exact Nat.add_le_add_left ((Set.ncard_union_le _ _).trans (Nat.add_le_add
        (Set.ncard_image_le ft) (Set.ncard_image_le ff))) _
    rw [← splitM L hx hy]
    have hc' : ((all L x y).ncard : ℝ) ≤ 1 + (((all L (x+y) y).ncard : ℝ) + (all L (x+y) x).ncard) :=
      by exact_mod_cast hc
    linarith

lemma all_count {x y : ℝ} (L : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (all L x y).Finite ∧ ((all L x y).ncard : ℝ) ≤ mass L x y := by
  by_cases h : x+y ≤ L
  · obtain ⟨n,hn⟩ := exists_nat_gt L
    obtain ⟨ha,hb⟩ := all_count_aux n hx hy h (by linarith)
    exact ⟨ha, by linarith⟩
  rw [all_empty hx hy (lt_of_not_ge h)]
  have : 0 < x := by linarith
  have : 0 < y := by linarith
  simp only [Set.ncard_empty, Nat.cast_zero, mass]
  exact ⟨Set.finite_empty, by positivity⟩

def step (i : Fin 3) (z : ℤ) := if i=0 then z else if i=1 then 1-z else -z

structure State where
  i : Fin 3
  j : Fin 3
  k : Fin 3
  z : ℤ

def Ok (s : State) := s.i ≠ s.j ∧ s.i ≠ s.k ∧ s.j ≠ s.k
def go (s : State) : Bool → State
  | true => ⟨s.j,s.i,s.k,step s.j s.z⟩
  | false => ⟨s.k,s.i,s.j,step s.k s.z⟩

lemma Ok.goT {s : State} (h : Ok s) : Ok (go s true) := ⟨h.1.symm,h.2.2,h.2.1⟩
lemma Ok.goF {s : State} (h : Ok s) : Ok (go s false) := ⟨h.2.1.symm,h.2.2.symm,h.1⟩

def val (s : State) : Path → ℤ
  | [] => s.z
  | i :: w => val (go s i) w
termination_by w => w.length

def hits (P : ℤ → Prop) (L : ℝ) (d : ℕ) (s : State) (x y : ℝ) : Set Path :=
  {w | cost x y w ≤ L ∧ d ≤ w.length ∧ P (val s w)}
def cnt (P : ℤ → Prop) (L : ℝ) (d : ℕ) (s : State) (x y : ℝ) :=
  ((hits P L d s x y).ncard : ℝ)

variable {P : ℤ → Prop} {L x y : ℝ} {d : ℕ} {s : State}

lemma hits_fin (P : ℤ → Prop) (L : ℝ) (d : ℕ) (s : State) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (hits P L d s x y).Finite :=
  (all_count L hx hy).1.subset fun _ h => h.1

lemma trivial_count (P : ℤ → Prop) (L : ℝ) (d : ℕ) (s : State) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    cnt P L d s x y ≤ mass L x y := by
  have h := all_count L hx hy
  exact le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard (fun _ a => a.1) h.1)) h.2

lemma branch (hx : 1 ≤ x) (hy : 1 ≤ y) {n : ℕ} (hd : n < d) :
    cnt P L d s x y ≤ cnt P L n (go s true) (x+y) y + cnt P L n (go s false) (x+y) x := by
  let a := hits P L n (go s true) (x+y) y
  let b := hits P L n (go s false) (x+y) x
  have ha : a.Finite := hits_fin _ _ _ _ (by linarith) hy
  have hb : b.Finite := hits_fin _ _ _ _ (by linarith) hx
  have hs : hits P L d s x y ⊆ List.cons true '' a ∪ List.cons false '' b := by
    rintro (_|⟨i,w⟩) ⟨hw,h',h''⟩
    · simp at h'; omega
    simp only [List.length_cons] at h'
    rw [val] at h''
    cases i <;> rw [cost] at hw
    · exact Or.inr ⟨w,⟨hw,by omega,h''⟩,rfl⟩
    · exact Or.inl ⟨w,⟨hw,by omega,h''⟩,rfl⟩
  unfold cnt
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr ((Set.ncard_le_ncard hs ((ha.image _).union (hb.image _))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (Set.ncard_image_le ha) (Set.ncard_image_le hb))))

end
end Twig
