import Conjectures.Collatz.DriftWeightedBoundary.Base

/- A length B trajectory in the interval of B positive integers has a repeated
point. Its endpoint lies on a periodic orbit contained in the interval. -/
namespace DCut
open DWB Finset
open scoped Classical

noncomputable def S (B : ℕ) :=
  ((Icc 1 B).filter (fun x => ∀ i : ℕ, i ≤ B → X i x ≤ B)).image (X B)
noncomputable def A (B : ℕ) := (S B).filter (fun x => x % 2 = 1)

def bounded : Prop := ∃ M : ℕ, ∀ y n : ℕ, 1 ≤ y → 0 < n → X n y = y → y ≤ M

theorem next_pos {x : ℕ} (hx : 0 < x) : 0 < T x := by
  unfold T
  split <;> omega

theorem X_pos {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < X i x := by
  induction i with
  | zero => exact hx
  | succ i ih => exact next_pos ih

theorem X_add (m n x : ℕ) : X (m+n) x = X m (X n x) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact congrArg T ih

theorem X_comm (m n x : ℕ) : X m (X n x) = X n (X m x) := by
  rw [← X_add,Nat.add_comm,X_add]

private theorem repeat_indices {B x : ℕ} (hx : 0 < x) (h : ∀ i, i ≤ B → X i x ≤ B) :
    ∃ i j, i < j ∧ j ≤ B ∧ X i x = X j x := by
  have hc : (Icc 1 B).card < (range (B+1)).card := by simp
  have ht : Set.MapsTo (fun i => X i x) (↑(range (B+1)) : Set ℕ) (↑(Icc 1 B) : Set ℕ) :=
    fun i hi => mem_Icc.mpr ⟨X_pos hx i,h i (Nat.le_of_lt_succ (mem_range.mp hi))⟩
  obtain ⟨i,hi,j,hj,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc ht
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact ⟨i,j,hl,Nat.le_of_lt_succ (mem_range.mp hj),he⟩
  · exact ⟨j,i,hl,Nat.le_of_lt_succ (mem_range.mp hi),he.symm⟩

private theorem repeat_reduce {i j x : ℕ} (h : X i x = X j x)
    {m : ℕ} (hm : j ≤ m) : X (m-j+i) x = X m x := by
  rw [X_add,h,← X_add,Nat.sub_add_cancel hm]

private theorem repeat_forever {i j x B C : ℕ} (hij : i < j) (hj : j ≤ B)
    (h : X i x = X j x) (hb : ∀ n, n ≤ B → X n x ≤ C) (m : ℕ) : X m x ≤ C := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m ≤ B
    · exact hb m hm
    rw [← repeat_reduce h (by omega : j ≤ m)]
    exact ih _ (by omega)

private theorem X_multiple {p x : ℕ} (h : X p x = x) (k : ℕ) : X (k*p) x = x := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih => rw [Nat.succ_mul,X_add,h,ih]

theorem mem_S {B y : ℕ} :
    y ∈ S B ↔ 0 < y ∧ (∃ p : ℕ, 0 < p ∧ X p y = y) ∧ ∀ i, X i y ≤ B := by
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    have hx' := (mem_Icc.mp hx).1
    obtain ⟨i,j,hij,hj,he⟩ := repeat_indices hx' hb
    refine ⟨X_pos hx' _,⟨j-i,by omega,?_⟩,?_⟩
    · rw [← X_add]
      have hstep := repeat_reduce he (by omega : j ≤ j-i+B)
      rw [show j-i+B-j+i = B by omega] at hstep
      exact hstep.symm
    · intro n
      rw [← X_add]
      exact repeat_forever hij hj he hb _
  · rintro ⟨hy,⟨p,hp,h⟩,hb⟩
    let m := B*p - B
    refine mem_image.mpr ⟨X m y,mem_filter.mpr ⟨mem_Icc.mpr ⟨X_pos hy _,hb _⟩,?_⟩,?_⟩
    · intro i _
      rw [← X_add]
      exact hb _
    · have hl : B ≤ B*p := Nat.le_mul_of_pos_right _ hp
      rw [← X_add,show B + m = B*p from Nat.add_sub_of_le hl]
      exact X_multiple h B

theorem S_mono {B C : ℕ} (h : B ≤ C) : S B ⊆ S C := by
  intro y hy
  obtain ⟨hp,hh,hb⟩ := mem_S.mp hy
  exact mem_S.mpr ⟨hp,hh,fun n => (hb n).trans h⟩

theorem S_closed {B y : ℕ} (hy : y ∈ S B) (k : ℕ) : X k y ∈ S B := by
  obtain ⟨hp,⟨p,hs,he⟩,hb⟩ := mem_S.mp hy
  refine mem_S.mpr ⟨X_pos hp _,⟨p,hs,?_⟩,?_⟩
  · rw [X_comm,he]
  · intro n
    rw [← X_add]
    exact hb _

theorem S_pre (B : ℕ) : S B ⊆ (S B).image T := by
  intro y hy
  obtain ⟨p,hp,he⟩ := (mem_S.mp hy).2.1
  refine mem_image.mpr ⟨X (p-1) y,S_closed hy _,?_⟩
  change X ((p-1)+1) y = y
  rw [Nat.sub_add_cancel hp,he]

theorem periodic_in_S {y p : ℕ} (hy : 0 < y) (hp : 0 < p) (he : X p y = y) :
    ∃ B, y ∈ S B := by
  let B := (range (p+1)).sup (fun n => X n y)
  have hb : ∀ n, n ≤ p → X n y ≤ B :=
    fun n hn => le_sup (f:=fun n => X n y) (mem_range.mpr (by omega : n < p+1))
  refine ⟨B,mem_S.mpr ⟨hy,⟨p,hp,he⟩,fun i => ?_⟩⟩
  exact repeat_forever (by omega : 0 < p) le_rfl (x:=y) he.symm hb i

end DCut
