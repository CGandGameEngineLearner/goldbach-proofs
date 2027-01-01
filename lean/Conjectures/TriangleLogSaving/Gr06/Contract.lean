import Conjectures.TriangleLogSaving.Gr06.Lag

-- Adapted from our private GL06 Scatter, with common origins selected by GR05 spacing.
-- Origin decomposition adapted from our GQ05 Scatter.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace PairV
open Crown

variable {N m : ℕ} {v : V} {U : USet} {t : Picks}

private def idx (t : Picks) (x : ℕ) : Fin 5 :=
  if h : ∃ i, t i = x then h.choose else 0

private lemma atPick (h : Dry N m v U t) (j : Fin 5) : idx t (t j) = j := by
  unfold idx
  split
  · next e => exact h.inj e.choose_spec
  · next e => exact False.elim (e ⟨j,rfl⟩)

private def low (i : Fin 5) : Fin 10 := ![0,0,6,0,0] i
private def high (i : Fin 5) : Fin 10 := ![0,6,7,7,9] i
private def ends (i : Fin 5) : Finset (Fin 10) := {low i, high i}
private def src (U : USet) (t : Picks) := univ.biUnion U ∪ univ.image t

private lemma origin (h : Dry N m v U t) {x : ℤ} (hx : x ∈ board v U t) :
    ∃ a ∈ src U t, ∃ j ∈ ends (idx t a), (a:ℤ) + extra v j = x := by
  have pick (i : Fin 5) : t i ∈ src U t :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨t 0,pick 0,0,by rw [atPick h]; decide,by simp [extra]⟩
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have ne : ¬∃ i, t i = a := by
      rintro ⟨i,rfl⟩
      exact disjoint_left.mp h.dis ha (mem_image_of_mem _ (mem_univ i))
    exact ⟨a,mem_union_left _ ha,0,by simp [idx,ne,ends,low],by simp [extra]⟩
  simp only [auxSet,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨t 1,pick 1,0,by rw [atPick h]; decide,by simp [extra]⟩
  · exact ⟨t 1,pick 1,6,by rw [atPick h]; decide,rfl⟩
  · exact ⟨t 2,pick 2,6,by rw [atPick h]; decide,rfl⟩
  · exact ⟨t 2,pick 2,7,by rw [atPick h]; decide,rfl⟩
  · exact ⟨t 3,pick 3,0,by rw [atPick h]; decide,by simp [extra]⟩
  · exact ⟨t 3,pick 3,7,by rw [atPick h]; decide,rfl⟩
  · exact ⟨t 4,pick 4,0,by rw [atPick h]; decide,by simp [extra]⟩
  · exact ⟨t 4,pick 4,9,by rw [atPick h]; decide,rfl⟩

private lemma endpointGap {v' : V} (h : Both N m v v' U t) (i : Fin 5)
    (hd : S v' - S v ∣ extra v (high i) - extra v (low i)) :
    extra v (high i) = extra v (low i) := by
  have hp (j : Fin 4) : D v j ∈ arms v :=
    mem_union_left _ (mem_image_of_mem _ (mem_univ j))
  have hn (j : Fin 4) : -D v j ∈ arms v :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  have hz : (0 : ℤ) ∈ arms v := hp 0
  fin_cases i <;> simp [extra,high,low] at hd ⊢
  · exact h.sepD _ (hp 1) _ hz (by simpa using hd)
  · have e := h.sepD _ (hp 2) _ hz (by simpa using hd)
    omega
  · have e := h.sepD _ (hp 1) _ (hn 2) (by simpa using hd)
    omega
  · have e := h.sepD _ (hp 3) _ (hn 3) (by simpa [two_mul] using hd)
    omega

private lemma separated {v' : V} (h : Both N m v v' U t)
    (x : ℤ) (hx : x ∈ board v U t) (y : ℤ) (hy : y ∈ board v U t) :
    x + S v ≠ y + S v' := by
  intro he
  obtain ⟨a,ha,j,hj,rfl⟩ := origin h.toDry hx
  obtain ⟨b,hb,k,hk,rfl⟩ := origin h.toDry hy
  have key (l : Fin 10) {u : ℤ} (hu : u ∈ more v (S v')) :
      extra v l + u ∈ keys2 v (S v') :=
    mem_biUnion.mpr ⟨l,mem_univ _,mem_image_of_mem _ hu⟩
  have eq : a = b := h.far a ha b hb _ (key j (by simp [more,rest] : S v ∈ more v (S v')))
    _ (key k (mem_insert_self _ _)) (by rw [← add_assoc,← add_assoc]; exact he)
  subst b
  have hn := h.ne
  have eg := endpointGap h (idx t a)
  simp only [ends,mem_insert,mem_singleton] at hj hk
  rcases hj with rfl|rfl <;> rcases hk with rfl|rfl
  · omega
  · have := eg ⟨-1,by omega⟩
    omega
  · have := eg ⟨1,by omega⟩
    omega
  · omega

private lemma frontSum {n : ℕ} {Z : Finset ℤ} {s : ℤ}
    (hs : ∀ x ∈ Z, x+s < n) (f : ℤ → ℝ) :
    (∑ p ∈ front n s Z, f p) = ∑ x ∈ Z, f ((n:ℤ)-x-s) := by
  unfold front
  rw [sum_image]
  · refine sum_congr rfl fun x hx => congrArg f ?_
    have := hs x hx
    unfold face
    omega
  intro x hx y hy he
  have := hs x hx
  have := hs y hy
  unfold face at he
  dsimp only at he
  omega

private lemma joinFront {n : ℕ} {Z : Finset ℤ} {s r : ℤ}
    (hs : ∀ x ∈ Z, x+s < n) (hr : ∀ x ∈ Z, x+r < n)
    (he : ∀ x ∈ Z, ∀ y ∈ Z, x+s ≠ y+r) : Contract n Z s r := by
  have hd : Disjoint (front n s Z) (front n r Z) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,e⟩ := mem_image.mp hq
    have := hs x hx
    have := hr y hy
    apply he x hx y hy
    unfold face at e
    omega
  intro f
  rw [twin,sum_union hd,frontSum hs,frontSum hr,sum_add_distrib]

theorem contract {N m : ℕ} {v v' : V} {U : USet} {t : Picks} (h : Both N m v v' U t) :
  let n := spanN v
  let Z := board v U t
  (∀ x ∈ Z, 1 ≤ x - S v ∧ x + S v < n) →
  (∀ x ∈ Z, 1 ≤ x - S v' ∧ x + S v' < n) →
  Contract n Z (S v) (S v') ∧ Contract n Z (-S v) (-S v') ∧
    (twin n (S v) (S v') Z).card = 2 * Z.card := by
  intro n Z hs hr
  have pos : Contract n Z (S v) (S v') :=
    joinFront (fun x hx => (hs x hx).2) (fun x hx => (hr x hx).2) (separated h)
  refine ⟨pos,joinFront ?_ ?_ ?_,?_⟩
  · intro x hx
    have := (hs x hx).2
    have := h.ds
    omega
  · intro x hx
    have := (hr x hx).2
    have := h.second.ds
    omega
  · intro x hx y hy
    have := separated h y hy x hx
    omega
  · have e := pos (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one,one_add_one_eq_two] at e
    rw [mul_comm]
    exact_mod_cast e

end PairV
