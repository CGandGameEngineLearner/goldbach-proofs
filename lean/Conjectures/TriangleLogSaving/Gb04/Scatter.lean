import Conjectures.TriangleLogSaving.Gb04.Board

-- Adapted from our GB03 with original credits.
-- Adapted from our GL05 with original credits.
-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our private GL06 Scatter, with common origins selected by GR05 spacing.
open Finset Filter Real
open scoped BigOperators Topology
noncomputable section
namespace ReedK
open Crown

variable {N m : ℕ} {v : V} {U : USet} {t : Picks}

private def idx (t : Picks) (x : ℕ) : Fin 5 :=
  if h : ∃ i, t i = x then h.choose else 0

private lemma atPick (h : Dry N m v U t) (j : Fin 5) : idx t (t j) = j := by
  unfold idx
  split
  · next e => exact h.inj e.choose_spec
  · next e => exact False.elim (e ⟨j,rfl⟩)

private def src (U : USet) (t : Picks) := univ.biUnion U ∪ univ.image t
private def row (k : ℕ) (i : Fin 5) := offs k (Fin.natAdd 5 i)
private def bit (k : ℕ) (i : Fin 5) (z : ℤ) : ℕ := if z ∈ row k i then 1 else 0
private def countM (k : ℕ) (i : Fin 5) (z : ℤ) (r : Fin 5) : ℕ :=
  bit k i (z-ds k r) + bit k i (z+ds k r)

private lemma collide (k : ℕ) (hk : 0 < k) (i : Fin 5) (z : ℤ) :
    let r := fun j => z-ds k j ∈ row k i
    let l := fun j => z+ds k j ∈ row k i
    (¬(r 0 ∧ l 0)) ∧ (¬(r 1 ∧ l 1)) ∧ (¬(r 2 ∧ l 2)) ∧
    ((r 0 ∨ l 0) → (r 1 ∨ l 1) → i = 3) ∧
    ((r 1 ∨ l 1) → (r 2 ∨ l 2) → i = 1) ∧
    (¬((r 3 ∨ l 3) ∧ (r 4 ∨ l 4))) ∧
    (r 3 → l 3 → i = 1 ∧ z = ds k 3) ∧
    (r 4 → l 4 → i = 2 ∧ z = ds k 4) := by
  fin_cases i <;> norm_num [row, offs, ds, Fin.natAdd, Matrix.cons_val] <;>
    (repeat' apply And.intro) <;> omega

private lemma checkRow (k : ℕ) (hk : 0 < k) (i : Fin 5) (z : ℤ) :
    let c := countM k i z
    (c 0 + c 1 + c 2 ≤ 2) ∧ (c 0 ≤ 1 ∧ c 1 ≤ 1 ∧ c 2 ≤ 1) ∧
    c 3 + c 4 ≤ 2 ∧
    (c 3 + c 4 = 2 → (i = 1 ∧ z = ds k 3) ∨ (i = 2 ∧ z = ds k 4)) := by
  let c := countM k i z
  have pos (j) (hj : 0 < c j) : z-ds k j ∈ row k i ∨ z+ds k j ∈ row k i := by
    simp only [c, countM, bit] at hj
    split_ifs at hj <;> first | omega | tauto
  have two (j) (hj : 2 ≤ c j) : z-ds k j ∈ row k i ∧ z+ds k j ∈ row k i := by
    simp only [c, countM, bit] at hj
    split_ifs at hj <;> first | omega | tauto
  have b (j) : c j ≤ 2 := by
    simp only [c, countM, bit]
    split_ifs <;> omega
  obtain ⟨h0,h1,h2,h01,h12,h34,h3,h4⟩ := collide k hk i z
  have a0 : c 0 ≤ 1 := Classical.byContradiction fun e => h0 (two 0 (by omega))
  have a1 : c 1 ≤ 1 := Classical.byContradiction fun e => h1 (two 1 (by omega))
  have a2 : c 2 ≤ 1 := Classical.byContradiction fun e => h2 (two 2 (by omega))
  refine ⟨?_,⟨a0,a1,a2⟩,?_,?_⟩
  · change c 0 + c 1 + c 2 ≤ 2
    by_contra e
    have := h01 (pos 0 (by omega)) (pos 1 (by omega))
    have := h12 (pos 1 (by omega)) (pos 2 (by omega))
    omega
  · change c 3 + c 4 ≤ 2
    have := b 3
    have := b 4
    by_contra e
    exact h34 ⟨pos 3 (by omega),pos 4 (by omega)⟩
  · intro e
    change c 3 + c 4 = 2 at e
    by_cases u : 2 ≤ c 3
    · exact Or.inl (h3 (two 3 u).1 (two 3 u).2)
    by_cases w : 2 ≤ c 4
    · exact Or.inr (h4 (two 4 w).1 (two 4 w).2)
    exact (h34 ⟨pos 3 (by omega),pos 4 (by omega)⟩).elim

private lemma rowSub (k : ℕ) (i : Fin 5) : ∀ j ∈ row k i, j ∈ extra k := by
  fin_cases i <;> norm_num [row, offs, Fin.natAdd, Matrix.cons_val, extra]

private lemma origin (h : Dry N m v U t) {x : ℤ} (hx : x ∈ board v U t) :
    ∃ a ∈ src U t, ∃ j ∈ row v.k (idx t a), (a:ℤ) + j*R v = x := by
  have pick (i : Fin 5) : t i ∈ src U t :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨t 0,pick 0,0,by rw [atPick h]; exact mem_singleton_self _,by simp⟩
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have ne : ¬∃ i, t i = a := by
      rintro ⟨i,rfl⟩
      exact disjoint_left.mp h.dis ha (mem_image_of_mem _ (mem_univ i))
    exact ⟨a,mem_union_left _ ha,0,by simp only [idx,dite_eq_right ne]; exact mem_singleton_self _,by simp⟩
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact ⟨t i,pick i,j,by rw [atPick h]; exact hj,rfl⟩

private lemma recover (h : Dry N m v U t) {a : ℕ} (ha : a ∈ src U t) {j : ℤ}
    (hj : j ∈ row v.k (idx t a)) : (a:ℤ) + j*R v ∈ board v U t := by
  by_cases hh : ∃ i, t i = a
  · obtain ⟨i,rfl⟩ := hh
    rw [atPick h] at hj
    by_cases hi : i = 0
    · subst i
      have : j = 0 := mem_singleton.mp hj
      simp [this, board]
    exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,mem_image_of_mem _ hj⟩))
  simp only [idx,dite_eq_right hh] at hj
  have : j = 0 := mem_singleton.mp hj
  have hu : a ∈ univ.biUnion U := (mem_union.mp ha).resolve_right (by simpa using hh)
  rw [this,zero_mul,add_zero]
  exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hu))

private lemma keyRaw (E F : Finset ℤ) (l u r : ℤ) (hl : l ∈ E) (hu : u ∈ F) :
    l*r+u ∈ E.biUnion (fun j => (insert 0 F).image fun d => j*r+d) :=
  mem_biUnion.mpr ⟨l,hl,mem_image.mpr ⟨u,mem_insert_of_mem hu,rfl⟩⟩

private lemma sepRaw (X : Finset ℕ) (E F : Finset ℤ) (r : ℤ)
    (hs : spaced X (E.biUnion (fun j => (insert 0 F).image fun d => j*r+d)))
    (a w : ℕ) (ha : a ∈ X) (hw : w ∈ X) (j k d b : ℤ)
    (hj : j ∈ E) (hk : k ∈ E) (hd : d ∈ F) (hb : b ∈ F)
    (he : (a:ℤ)+j*r+d=w+k*r+b) : a = w :=
  hs a ha w hw (j*r+d) (keyRaw E F j d r hj hd) (k*r+b) (keyRaw E F k b r hk hb)
    (by rw [← add_assoc, ← add_assoc]; exact he)

private lemma fiber (h : Dry N m v U t) {a : ℕ} (ha : a ∈ src U t) {j : ℤ}
    (hj : j ∈ row v.k (idx t a)) {d b : ℤ} (hd : d ∈ rest v) (hb : b ∈ rest v)
    {x : ℤ} (hx : x ∈ board v U t) (he : (a:ℤ) + j*R v + d = x + b) :
    ∃ k ∈ row v.k (idx t a), (a:ℤ) + k*R v = x := by
  obtain ⟨w,hw,k,hk,hwx⟩ := origin h hx
  have eq : a = w := sepRaw (src U t) (extra v.k) (rest v) (R v)
    h.separate a w ha hw j k d b (rowSub _ _ _ hj) (rowSub _ _ _ hk) hd hb
    (he.trans (congrArg (· + b) hwx.symm))
  rw [eq]
  exact ⟨k,hk,hwx⟩

private lemma armD (v : V) (i : Fin 5) : D v i ∈ arms v ∧ -D v i ∈ arms v :=
  ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ i)),
    mem_union_right _ (mem_image_of_mem (fun j => -D v j) (mem_univ i))⟩

private lemma dEq (v : V) (i : Fin 5) : D v i = ds v.k i * R v := rfl

private lemma shiftOf {d : ℤ} (hd : d ∈ arms v) :
    ∃ k : ℤ, (∃ i, k = ds v.k i ∨ k = -ds v.k i) ∧ d = k*R v := by
  rcases mem_union.mp hd with hd|hd <;> obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  · exact ⟨ds v.k i,⟨i,Or.inl rfl⟩,rfl⟩
  · exact ⟨-ds v.k i,⟨i,Or.inr rfl⟩,by rw [dEq,neg_mul]⟩

private lemma readM (h : Dry N m v U t) {a : ℕ} (ha : a ∈ src U t) {j : ℤ}
    (hj : j ∈ row v.k (idx t a)) {d : ℤ} (hd : d*R v ∈ arms v) (i : Fin 5) :
    mark (board v U t) v i (a+(j+d)*R v) = (countM v.k (idx t a) (j+d) i : ℝ) := by
  have hit (k : ℤ) (hk : k*R v ∈ arms v) :
      (a:ℤ)+(j+d)*R v-k*R v ∈ board v U t ↔ j+d-k ∈ row v.k (idx t a) := by
    rw [show (a:ℤ)+(j+d)*R v-k*R v = a+(j+d-k)*R v by ring]
    constructor
    · intro hx
      obtain ⟨l,hl,he⟩ := fiber h ha hj (mem_union_left _ hd) (mem_union_left _ hk) hx
        (by ring)
      rwa [← mul_right_cancel₀ h.ds.ne' (add_left_cancel he)]
    · exact recover h ha
  have hi := hit (ds v.k i) (by rw [← dEq]; exact (armD v i).1)
  have hn := hit (-ds v.k i) (by rw [neg_mul,← dEq]; exact (armD v i).2)
  rw [neg_mul,sub_neg_eq_add,sub_neg_eq_add] at hn
  simp only [mark,col,dEq,hi,hn,countM,bit,Nat.cast_ite,Nat.cast_add,
    Nat.cast_zero,Nat.cast_one]

private lemma noPort (h : Dry N m v U t) {x z d b : ℤ} (hx : x ∈ board v U t)
    (hd : d ∈ arms v) (hz : z ∈ board v U t) (hb : b ∈ ports v) : x+d ≠ z+b := by
  intro he
  obtain ⟨w,hw,j,hj,rfl⟩ := origin h hx
  obtain ⟨k,hk,rfl⟩ := fiber h hw hj (mem_union_left _ hd) (mem_union_right _ hb) hz he
  obtain ⟨l,hl,rfl⟩ := shiftOf hd
  have hp := h.kp
  have bound (i : Fin 5) : ∀ j ∈ row v.k i, 0 ≤ j ∧ j ≤ 8010*(v.k:ℤ) := by
    fin_cases i <;> norm_num [row,offs,ds,Fin.natAdd,Matrix.cons_val] <;> omega
  have hl' : -4010*(v.k:ℤ) ≤ l ∧ l ≤ 4010*(v.k:ℤ) := by
    obtain ⟨i,rfl|rfl⟩ := hl <;> fin_cases i <;> norm_num [ds,Matrix.cons_val] <;> omega
  have hj' := bound _ j hj
  have hk' := bound _ k hk
  have hr := h.ds
  have hp' : (1:ℤ) ≤ v.k := by omega
  have hh : R v ≤ v.k * R v := by simpa using mul_le_mul_of_nonneg_right hp' hr.le
  have h1 := mul_le_mul_of_nonneg_right hj'.1 hr.le
  have h2 := mul_le_mul_of_nonneg_right hj'.2 hr.le
  have h3 := mul_le_mul_of_nonneg_right hk'.1 hr.le
  have h4 := mul_le_mul_of_nonneg_right hk'.2 hr.le
  have h5 := mul_le_mul_of_nonneg_right hl'.1 hr.le
  have h6 := mul_le_mul_of_nonneg_right hl'.2 hr.le
  simp only [ports,mem_insert,mem_singleton,S,B] at hb
  rcases hb with rfl|rfl|rfl|rfl <;> linarith

private lemma wingEq (h : Dry N m v U t) {x z b a : ℤ} (hx : x ∈ board v U t)
    (hb : b ∈ wings v) (hz : z ∈ board v U t) (ha : a ∈ wings v)
    (he : x+b=z+a) : x=z ∧ b=a := by
  have port {u : ℤ} (hu : u ∈ wings v) : S v + u ∈ ports v := by
    simp only [wings,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl <;> simp [ports,sub_eq_add_neg]
  obtain ⟨w,hw,j,hj,rfl⟩ := origin h hx
  obtain ⟨k,hk,rfl⟩ := fiber h hw hj (mem_union_right _ (port hb))
    (mem_union_right _ (port ha)) hz (by omega)
  have gap (i : Fin 5) : ∀ p ∈ row v.k i, ∀ q ∈ row v.k i, p ≠ q+2 := by
    have := h.kp
    fin_cases i <;> norm_num [row,offs,ds,Fin.natAdd,Matrix.cons_val] <;> omega
  have h1 := gap _ j hj k hk
  have h2 := gap _ k hk j hj
  simp only [wings,mem_insert,mem_singleton,B] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  all_goals first | exact ⟨add_right_cancel he,rfl⟩ |
    exfalso
    first | apply h1; apply mul_right_cancel₀ h.ds.ne'; linarith |
      apply h2; apply mul_right_cancel₀ h.ds.ne'; linarith

def y1 (v : V) (t : Picks) := (t 1:ℤ)+D v 3
def y2 (v : V) (t : Picks) := (t 2:ℤ)+D v 4

private lemma tallyM (h : Dry N m v U t) (y : ℤ) :
    let f := fun i => mark (board v U t) v i y
    f 0 + f 1 + f 2 ≤ 2 ∧ (f 0 ≤ 1 ∧ f 1 ≤ 1 ∧ f 2 ≤ 1) ∧
    f 3 + f 4 ≤ 2 ∧ (f 3 + f 4 = 2 → y = y1 v t ∨ y = y2 v t) := by
  dsimp only
  by_cases hy : ∃ d ∈ arms v, y-d ∈ board v U t
  · obtain ⟨d,hd,hx⟩ := hy
    obtain ⟨a,ha,j,hj,he⟩ := origin h hx
    obtain ⟨k,_,rfl⟩ := shiftOf hd
    have ey : y = (a:ℤ)+(j+k)*R v := by rw [add_mul]; omega
    obtain ⟨hs,⟨h0,h1,h2⟩,hu,heq⟩ := checkRow v.k h.kp (idx t a) (j+k)
    rw [ey]
    simp only [readM h ha hj hd]
    refine ⟨by exact_mod_cast hs, ⟨by exact_mod_cast h0, by exact_mod_cast h1,
      by exact_mod_cast h2⟩, by exact_mod_cast hu, ?_⟩
    intro hm'
    have back (i : Fin 5) (hi : i ≠ 0) (e : idx t a = i) : t i = a := by
      unfold idx at e
      split at e
      · next hex => rw [← e]; exact hex.choose_spec
      · exact (hi e.symm).elim
    rcases heq (by exact_mod_cast hm') with ⟨hi,hh⟩|⟨hi,hh⟩
    · left
      rw [y1, back 1 (by decide) hi, hh, dEq]
    · right
      rw [y2, back 2 (by decide) hi, hh, dEq]
  · have hn (d : ℤ) (hd : d ∈ arms v) : y-d ∉ board v U t :=
      fun hx => hy ⟨d,hd,hx⟩
    have zero (i : Fin 5) : mark (board v U t) v i y = 0 := by
      have hp := hn _ (armD v i).1
      have hm := hn _ (armD v i).2
      rw [sub_neg_eq_add] at hm
      simp [mark,col,hp,hm]
    norm_num [zero]

theorem scatter {N m : ℕ} {v : V} {U : USet} {t : Picks} (h : Dry N m v U t) :
   let Z := board v U t
   (∀ x ∈ Z, ∀ d ∈ arms v, ∀ z ∈ Z, ∀ b ∈ ports v, x+d ≠ z+b) ∧
   (∀ x ∈ Z, ∀ b ∈ wings v, ∀ z ∈ Z, ∀ a ∈ wings v, x+b = z+a → x=z ∧ b=a) ∧
   (∀ y : ℤ, (∑ i : Fin 3, mark Z v (Fin.castLE (by decide : 3 ≤ 5) i) y) ≤ 2) ∧
   (∀ i : Fin 3, ∀ y : ℤ, mark Z v (Fin.castLE (by decide : 3 ≤ 5) i) y ≤ 1) ∧
   (∀ y : ℤ, mark Z v 3 y + mark Z v 4 y ≤ 2 ∧
      (mark Z v 3 y + mark Z v 4 y = 2 → y = y1 v t ∨ y = y2 v t)) ∧
   ∀ i j : Fin 5, mark Z v i ((t 0:ℤ) + D v j) = if i=j then 1 else 0 := by
  refine ⟨fun _ hx _ hd _ hz _ hb => noPort h hx hd hz hb,
    fun _ hx _ hb _ hz _ ha => wingEq h hx hb hz ha, ?_, ?_, fun y => (tallyM h y).2.2, ?_⟩
  · intro y
    rw [Fin.sum_univ_three]
    exact (tallyM h y).1
  · intro i y
    obtain ⟨h0,h1,h2⟩ := (tallyM h y).2.1
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro i j
    have ht : t 0 ∈ src U t := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    have hj : (0:ℤ) ∈ row v.k (idx t (t 0)) := by rw [atPick h]; exact mem_singleton_self _
    have hr := readM h ht hj (d := ds v.k j) (by rw [← dEq]; exact (armD v j).1) i
    have he : countM v.k 0 (ds v.k j) i = if i=j then 1 else 0 := by
      have := h.kp
      fin_cases i <;> fin_cases j <;>
        norm_num [countM,bit,row,offs,ds,Fin.natAdd,Matrix.cons_val] <;>
        omega
    rw [zero_add, atPick h, he, ← dEq] at hr
    simpa using hr

end ReedK
