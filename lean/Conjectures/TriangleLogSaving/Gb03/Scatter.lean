import Conjectures.TriangleLogSaving.Gb03.Board

-- Adapted from our GL05 with original credits.
-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our private GL06 Scatter, with common origins selected by GR05 spacing.
open Finset Filter Real
open scoped BigOperators Topology
noncomputable section
namespace TideB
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
private def row (i : Fin 5) := offs (Fin.natAdd 4 i)
private def ds : Fin 5 → ℤ := ![0,1,10,1000,1200]
private def shifts : Finset ℤ := {0,1,-1,10,-10,1000,-1000,1200,-1200}
private def bit (i : Fin 5) (z : ℤ) : ℕ := if z ∈ row i then 1 else 0
private def countM (i : Fin 5) (z : ℤ) (k : Fin 5) : ℕ :=
  if k = 0 then bit i z else bit i (z-ds k) + bit i (z+ds k)

private lemma checkRow (i : Fin 5) :
    ∀ j ∈ row i, ∀ d ∈ shifts,
      let z := j+d
      let c := countM i z
      (c 0 + c 1 + c 2 ≤ 2) ∧ (c 0 ≤ 1 ∧ c 1 ≤ 1 ∧ c 2 ≤ 1) ∧
      c 3 + c 4 ≤ 2 ∧
      (c 3 + c 4 = 2 → (i = 1 ∧ z = 1000) ∨ (i = 2 ∧ z = 1200)) := by
  fin_cases i <;> decide +kernel

private lemma rowSub (i : Fin 5) : ∀ j ∈ row i, j ∈ extra := by
  fin_cases i <;> decide

private lemma origin (h : Dry N m v U t) {x : ℤ} (hx : x ∈ board v U t) :
    ∃ a ∈ src U t, ∃ j ∈ row (idx t a), (a:ℤ) + j*R v = x := by
  have pick (i : Fin 5) : t i ∈ src U t :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨t 0,pick 0,0,by rw [atPick h]; decide,by simp⟩
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have ne : ¬∃ i, t i = a := by
      rintro ⟨i,rfl⟩
      exact disjoint_left.mp h.dis ha (mem_image_of_mem _ (mem_univ i))
    exact ⟨a,mem_union_left _ ha,0,by simp only [idx,dite_eq_right ne]; decide,by simp⟩
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact ⟨t i,pick i,j,by rw [atPick h]; exact hj,rfl⟩

private lemma recover (h : Dry N m v U t) {a : ℕ} (ha : a ∈ src U t) {j : ℤ}
    (hj : j ∈ row (idx t a)) : (a:ℤ) + j*R v ∈ board v U t := by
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

private lemma fiber (h : Dry N m v U t) {a : ℕ} (ha : a ∈ src U t) {j : ℤ}
    (hj : j ∈ row (idx t a)) {d b : ℤ} (hd : d ∈ rest v) (hb : b ∈ rest v)
    {x : ℤ} (hx : x ∈ board v U t) (he : (a:ℤ) + j*R v + d = x + b) :
    ∃ k ∈ row (idx t a), (a:ℤ) + k*R v = x := by
  obtain ⟨w,hw,k,hk,rfl⟩ := origin h hx
  have key {i : Fin 5} {l u : ℤ} (hl : l ∈ row i) (hu : u ∈ rest v) : l*R v + u ∈ keys v :=
    mem_biUnion.mpr ⟨l,rowSub i l hl,mem_image_of_mem _ hu⟩
  have eq : a = w := h.separate a ha w hw _ (key hj hd) _ (key hk hb)
    (by rw [← add_assoc,← add_assoc]; exact he)
  subst w
  exact ⟨k,hk,rfl⟩

private lemma armD (v : V) (i : Fin 5) : D v i ∈ arms v ∧ -D v i ∈ arms v :=
  ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ i)),
    mem_union_right _ (mem_image_of_mem (fun j => -D v j) (mem_univ i))⟩

private lemma dEq (v : V) (i : Fin 5) : D v i = ds i * R v := by
  fin_cases i <;> simp [D,ds]

private lemma shiftOf {d : ℤ} (hd : d ∈ arms v) :
    ∃ k ∈ shifts, d = k*R v := by
  rcases mem_union.mp hd with hd|hd <;> obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  · exact ⟨ds i,by fin_cases i <;> decide,dEq v i⟩
  · exact ⟨-ds i,by fin_cases i <;> decide,by rw [dEq,neg_mul]⟩

private lemma readM (h : Dry N m v U t) {a : ℕ} (ha : a ∈ src U t) {j : ℤ}
    (hj : j ∈ row (idx t a)) {d : ℤ} (hd : d*R v ∈ arms v) (i : Fin 5) :
    mark (board v U t) v i (a+(j+d)*R v) = (countM (idx t a) (j+d) i : ℝ) := by
  have hit (k : ℤ) (hk : k*R v ∈ arms v) :
      (a:ℤ)+(j+d)*R v-k*R v ∈ board v U t ↔ j+d-k ∈ row (idx t a) := by
    rw [show (a:ℤ)+(j+d)*R v-k*R v = a+(j+d-k)*R v by ring]
    constructor
    · intro hx
      obtain ⟨l,hl,he⟩ := fiber h ha hj (mem_union_left _ hd) (mem_union_left _ hk) hx
        (by ring)
      rwa [← mul_right_cancel₀ h.ds.ne' (add_left_cancel he)]
    · exact recover h ha
  have hi := hit (ds i) (by rw [← dEq]; exact (armD v i).1)
  have hn := hit (-ds i) (by rw [neg_mul,← dEq]; exact (armD v i).2)
  have hz := hit 0 (by simpa [D] using (armD v 0).1)
  rw [neg_mul,sub_neg_eq_add,sub_neg_eq_add] at hn
  rw [zero_mul,sub_zero,sub_zero] at hz
  simp only [mark,col,dEq,hi,hn,hz,countM,bit,Nat.cast_ite,Nat.cast_add,
    Nat.cast_zero,Nat.cast_one]

private lemma noPort (h : Dry N m v U t) {x z d b : ℤ} (hx : x ∈ board v U t)
    (hd : d ∈ arms v) (hz : z ∈ board v U t) (hb : b ∈ ports v) : x+d ≠ z+b := by
  intro he
  obtain ⟨w,hw,j,hj,rfl⟩ := origin h hx
  obtain ⟨k,hk,rfl⟩ := fiber h hw hj (mem_union_left _ hd) (mem_union_right _ hb) hz he
  obtain ⟨l,hl,rfl⟩ := shiftOf hd
  have bound : ∀ i ∈ extra, 0 ≤ i ∧ i ≤ 2400 := by decide
  have hl' : -1200 ≤ l ∧ l ≤ 1200 :=
    (show ∀ i ∈ shifts, -1200 ≤ i ∧ i ≤ 1200 by decide) l hl
  have hj' := bound j (rowSub _ _ hj)
  have hk' := bound k (rowSub _ _ hk)
  have hr := h.ds
  simp only [ports,mem_insert,mem_singleton,S,B] at hb
  rcases hb with rfl|rfl|rfl|rfl <;> nlinarith

private lemma wingEq (h : Dry N m v U t) {x z b a : ℤ} (hx : x ∈ board v U t)
    (hb : b ∈ wings v) (hz : z ∈ board v U t) (ha : a ∈ wings v)
    (he : x+b=z+a) : x=z ∧ b=a := by
  have port {u : ℤ} (hu : u ∈ wings v) : S v + u ∈ ports v := by
    simp only [wings,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl <;> simp [ports,sub_eq_add_neg]
  obtain ⟨w,hw,j,hj,rfl⟩ := origin h hx
  obtain ⟨k,hk,rfl⟩ := fiber h hw hj (mem_union_right _ (port hb))
    (mem_union_right _ (port ha)) hz (by omega)
  have gap (i : Fin 5) : ∀ p ∈ row i, ∀ q ∈ row i, p ≠ q+200 := by
    fin_cases i <;> decide
  have h1 := gap _ j hj k hk
  have h2 := gap _ k hk j hj
  simp only [wings,mem_insert,mem_singleton,B] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  all_goals first | exact ⟨add_right_cancel he,rfl⟩ |
    exfalso
    first | apply h1; apply mul_right_cancel₀ h.ds.ne'; linarith |
      apply h2; apply mul_right_cancel₀ h.ds.ne'; linarith

def y1 (v : V) (t : Picks) := (t 1:ℤ)+1000*R v
def y2 (v : V) (t : Picks) := (t 2:ℤ)+1200*R v

private lemma tallyM (h : Dry N m v U t) (y : ℤ) :
    let f := fun i => mark (board v U t) v i y
    f 0 + f 1 + f 2 ≤ 2 ∧ (f 0 ≤ 1 ∧ f 1 ≤ 1 ∧ f 2 ≤ 1) ∧
    f 3 + f 4 ≤ 2 ∧ (f 3 + f 4 = 2 → y = y1 v t ∨ y = y2 v t) := by
  dsimp only
  by_cases hy : ∃ d ∈ arms v, y-d ∈ board v U t
  · obtain ⟨d,hd,hx⟩ := hy
    obtain ⟨a,ha,j,hj,he⟩ := origin h hx
    obtain ⟨k,hk,rfl⟩ := shiftOf hd
    have ey : y = (a:ℤ)+(j+k)*R v := by rw [add_mul]; omega
    obtain ⟨hs,⟨h0,h1,h2⟩,hu,heq⟩ := checkRow _ _ hj _ hk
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
      rw [y1, back 1 (by decide) hi, hh]
    · right
      rw [y2, back 2 (by decide) hi, hh]
  · have hn (d : ℤ) (hd : d ∈ arms v) : y-d ∉ board v U t :=
      fun hx => hy ⟨d,hd,hx⟩
    have zero (i : Fin 5) : mark (board v U t) v i y = 0 := by
      have hz : y ∉ board v U t := by simpa [D] using hn _ (armD v 0).1
      have hp := hn _ (armD v i).1
      have hm := hn _ (armD v i).2
      rw [sub_neg_eq_add] at hm
      simp [mark,col,hz,hp,hm]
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
    have hj : (0:ℤ) ∈ row (idx t (t 0)) := by rw [atPick h]; decide
    have hr := readM h ht hj (d := ds j) (by rw [← dEq]; exact (armD v j).1) i
    have he : countM 0 (ds j) i = if i=j then 1 else 0 := by
      fin_cases i <;> fin_cases j <;> decide
    rw [zero_add, atPick h, he, ← dEq] at hr
    simpa using hr

end TideB
