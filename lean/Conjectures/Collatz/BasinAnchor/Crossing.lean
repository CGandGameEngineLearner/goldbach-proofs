import Conjectures.Collatz.BasinAnchor.Charge

open Finset
noncomputable section
namespace AnchorFusion

def crosses (l a z : ℕ) := 3^(Q a z) * l ≤ 2^a

def firstAt (l a z : ℕ) := crosses l a z ∧ ∀ j < a, ¬ crosses l j z

lemma affine_bounds {l a z : ℕ} (h : ∀ j < a, ¬ crosses l j z) :
    3^(Q a z) * z ≤ 2^a * U a z ∧
    2^a * U a z ≤ 3^(Q a z) * (z + a*l) := by
  induction a with
  | zero => simp [U,Q]
  | succ a ih =>
    obtain ⟨lo,hi⟩ := ih (fun j hj => h j (by omega))
    have hn : 2^a < 3^(Q a z) * l := Nat.lt_of_not_ge (h a (by omega))
    rw [Q_step,U_step,pow_succ (2:ℕ)]
    by_cases he : U a z % 2 = 0
    · have hv : 2^a * 2 * T (U a z) = 2^a * U a z := by
        rw [mul_assoc,T,ite_eq_left he,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero he)]
      rw [hv,he,Nat.add_zero]
      exact ⟨lo, hi.trans (by gcongr; omega)⟩
    · have hd : 2 ∣ 3 * U a z + 1 := by omega
      have hv : 2^a * 2 * T (U a z) = 2^a * (3 * U a z + 1) := by
        rw [mul_assoc,T,ite_eq_right he,Nat.mul_div_cancel' hd]
      rw [hv,show U a z % 2 = 1 by omega,pow_succ]
      constructor
      · linarith only [lo,Nat.zero_le (2^a)]
      · linarith only [hi,hn,Nat.zero_le (2^a)]

lemma first_bounds {l a z : ℕ} (hl : 0 < l) (h : firstAt l a z) :
    3^(Q a z) * l ≤ 2^a ∧ 2^a < 2 * (3^(Q a z) * l) := by
  refine ⟨h.1,?_⟩
  cases a with
  | zero => simp [Q]; omega
  | succ a =>
    have hn : 2^a < 3^(Q a z) * l := Nat.lt_of_not_ge (h.2 a (by omega))
    rw [pow_succ',Q_step]
    exact Nat.mul_lt_mul_of_pos_left (hn.trans_le (by gcongr;omega)) (by decide)

lemma first_compare {l a z w : ℕ} (hl : 0 < l) (hz : firstAt l a z) (hw : firstAt l a w) :
    Q a z ≤ Q a w := by
  by_contra! h
  have e : 3^(Q a w+1) * l ≤ 3^(Q a z) * l := by gcongr; omega
  rw [pow_succ] at e
  linarith only [e,(first_bounds hl hz).1,(first_bounds hl hw).2,Nat.zero_le (3^(Q a w)*l)]

lemma first_eq {l a z w : ℕ} (hl : 0 < l) (hz : firstAt l a z) (hw : firstAt l a w) :
    Q a z = Q a w := le_antisymm (first_compare hl hz hw) (first_compare hl hw hz)

lemma first_spread {l a x i j : ℕ} (hl : 0 < l) (hi : i < l)
    (hz : firstAt l a (x+i)) (hw : firstAt l a (x+j)) :
    U a (x+i) ≤ U a (x+j) + (a+1) := by
  have up := (affine_bounds hz.2).2
  have lo := (affine_bounds hw.2).1
  rw [first_eq hl hz hw] at up
  have hsize : x+i+a*l ≤ (x+j)+(a+1)*l := by rw [add_mul,one_mul]; omega
  have total := up.trans (Nat.mul_le_mul_left _ hsize)
  have ec := Nat.mul_le_mul_right (a+1) (first_bounds hl hw).1
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^a)
  linarith only [total,lo,ec]

def groupAt (l a x : ℕ) : Finset ℕ := by
  classical
  exact (range l).filter fun i => firstAt l a (x+i)

lemma group_iff {l a x i : ℕ} : i ∈ groupAt l a x ↔ i < l ∧ firstAt l a (x+i) := by
  classical
  simp [groupAt]

lemma narrow {s : Finset ℕ} {b : ℕ} (h : ∀ i ∈ s, ∀ j ∈ s, i ≤ j + b) :
    s.card ≤ b + 1 := by
  by_cases hn : s.Nonempty
  · have e : s ⊆ Icc (s.min' hn) (s.min' hn + b) := fun i hi =>
      mem_Icc.mpr ⟨min'_le _ _ hi,h i hi _ (min'_mem s hn)⟩
    apply (card_le_card e).trans
    rw [Nat.card_Icc]
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- All first crossings at a common date have the same exponent.
Count the distinct endpoints at that date before advancing the labels. -/
lemma group_card {m l a x : ℕ} (hl : 0 < l) (ha : a ≤ m) :
    ((groupAt l a x).image (fun i => label m (x+i))).card ≤ a+2 := by
  let s := (groupAt l a x).image (fun i => U a (x+i))
  have hs : s.card ≤ a+2 := by
    apply narrow (b := a+1)
    intro v hv w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    exact first_spread hl (group_iff.mp hi).1 (group_iff.mp hi).2 (group_iff.mp hj).2
  let f := fun i => label m (x+i)
  have hq (p : Lab) (hp : p ∈ (groupAt l a x).image f) :
      ∃ i ∈ groupAt l a x, f i = p := mem_image.mp hp
  choose! chooseIndex hc he using hq
  apply le_trans _ hs
  apply card_le_card_of_injOn (fun p => U a (x+chooseIndex p))
  · intro p hp
    exact mem_image_of_mem (fun i => U a (x+i)) (hc p hp)
  · intro p hp q hq eq
    have v := first_eq hl (group_iff.mp (hc p hp)).2 (group_iff.mp (hc q hq)).2
    have t := label_fwd ha (show label a (x+chooseIndex p) = label a (x+chooseIndex q) from
      Prod.ext v eq)
    exact (he p hp).symm.trans (t.trans (he q hq))

def late (m l x : ℕ) : Finset ℕ := by
  classical
  exact (range l).filter (fun i => ¬ crosses l m (x+i))

lemma shapes_card {m l x : ℕ} (hl : 0 < l) :
    (shapes m l x).card ≤ (m+1)*(m+2) + (late m l x).card := by
  classical
  let f := fun i => label m (x+i)
  let g := fun a => (groupAt l a x).image f
  have h : shapes m l x ⊆ (range (m+1)).biUnion g ∪ (late m l x).image f := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    by_cases h : crosses l m (x+i)
    · have he : ∃ a, crosses l a (x+i) := ⟨m,h⟩
      have e : firstAt l (Nat.find he) (x+i) := ⟨Nat.find_spec he, fun _ hj => Nat.find_min he hj⟩
      apply mem_union_left
      exact mem_biUnion.mpr ⟨Nat.find he, mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' he h)),
        mem_image_of_mem f (group_iff.mpr ⟨mem_range.mp hi,e⟩)⟩
    · apply mem_union_right
      exact mem_image_of_mem f (mem_filter.mpr ⟨hi,h⟩)
  have e : ((range (m+1)).biUnion g).card ≤ (m+1)*(m+2) := by
    conv_rhs => lhs; rw [← card_range (m+1)]
    refine card_biUnion_le_card_mul _ _ _ (fun a ha => ?_)
    have u := mem_range.mp ha
    exact (group_card hl (by omega : a ≤ m)).trans (by omega)
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add e card_image_le))

end AnchorFusion
end
