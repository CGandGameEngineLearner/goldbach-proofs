
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.BruhatCore


/-!
# Tits multiplication for shortest expressions

We allow minimization over an arbitrary subalphabet of S. In the inductive step,
a spurious term in the product would identify the prefx and suffix obtained by
dropping a single letter. Cancelling the first two letters then gives a shorter
word over the same alphabet. This avoids assuming parabolic independence.
-/

namespace LFInfra.RootTits.TitsBNPair

open DoubleCoset
open scoped Pointwise

variable {G W : Type*} [Group G] [Group W] (T : TitsBNPair G W)

theorem simple_ne_one {s : W} (hs : s ∈ T.S) : s ≠ 1 := by
  rintro rfl
  obtain ⟨b, hb, hn⟩ := T.thick 1 (by rw [map_one]; exact hs)
  rw [Subgroup.coe_one, one_mul, mul_one] at hn
  exact hn hb

theorem cell_subset_mul_of_mem {x : G} {u v w : W} (hx : x ∈ T.cell u)
    (hy : x ∈ T.cell v * T.cell w) : T.cell u ⊆ T.cell v * T.cell w := by
  rw [T.cell_eq_of_mem hx, doubleCoset]
  have h : {x} ⊆ T.cell v * T.cell w := Set.singleton_subset_iff.mpr hy
  have hc := Set.mul_subset_mul_right (t := (T.B : Set G))
    (Set.mul_subset_mul_left (s := (T.B : Set G)) h)
  rw [← mul_assoc (T.B : Set G) (T.cell v), T.B_mul_cell,
    mul_assoc (T.cell v), T.cell_mul_B] at hc
  exact hc

/-- Thickness gives the full two-term rule for a square. -/
theorem simple_square {s : W} (hs : s ∈ T.S) :
    T.cell s * T.cell s = T.cell 1 ∪ T.cell s := by
  have h := T.mul_cell_of_simple hs s
  rw [T.invol s hs] at h
  refine Set.Subset.antisymm h (Set.union_subset ?_ ?_)
  · simpa only [T.invol s hs] using T.cell_mul_subset s s
  obtain ⟨m, rfl⟩ := T.surj s
  obtain ⟨b, hb, hn⟩ := T.thick m hs
  have hx : (m : G) * b * (m : G) ∈ T.cell (T.π m) * T.cell (T.π m) :=
    Set.mul_mem_mul (by rw [← T.cell_mul_B]; exact Set.mul_mem_mul (T.mem_cell_pi m) hb)
      (T.mem_cell_pi m)
  refine T.cell_subset_mul_of_mem ?_ hx
  rw [T.cell_one] at h
  exact (h hx).resolve_left hn

/-- Shortest among expressions in a specified alphabet. -/
def Shortest (I : Set W) (l : List W) : Prop :=
  (∀ a ∈ l, a ∈ I) ∧ ∀ m : List W, (∀ a ∈ m, a ∈ I) → m.prod = l.prod → l.length ≤ m.length

theorem exists_shortest {I : Set W} (hI : I ⊆ T.S) {w : W} (hw : w ∈ Subgroup.closure I) :
    ∃ l : List W, Shortest I l ∧ l.prod = w := by
  classical
  let p (v : W) (n : ℕ) := ∃ l : List W, (∀ a ∈ l, a ∈ I) ∧ l.prod = v ∧ l.length = n
  have h : ∃ n, p w n := by
    refine T.word_induction (p := fun v => ∃ n, p v n) hI ?_ ?_ hw
    · exact ⟨0, [], by simp, rfl, rfl⟩
    · rintro s hs v ⟨_, l, hl, rfl, rfl⟩
      refine ⟨_, s :: l, ?_, List.prod_cons, rfl⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hs
      · exact hl a ha
  obtain ⟨l, hl, hp, hn⟩ := Nat.find_spec h
  refine ⟨l, ⟨hl, fun m hm he => ?_⟩, hp⟩
  rw [hn]
  exact Nat.find_min' h ⟨m, hm, he.trans hp, rfl⟩

theorem Shortest.tail {I : Set W} {s : W} {l : List W} (h : Shortest I (s :: l)) :
    Shortest I l := by
  refine ⟨fun a ha => h.1 a (List.mem_cons_of_mem s ha), fun m hm he => ?_⟩
  have hsm : ∀ a ∈ s :: m, a ∈ I := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1 _ (List.mem_cons_self ..)
    · exact hm a ha
  exact Nat.le_of_succ_le_succ (h.2 (s :: m) hsm (by rw [List.prod_cons, List.prod_cons, he]))

theorem Shortest.init {I : Set W} {t : W} {l : List W} (h : Shortest I (l ++ [t])) :
    Shortest I l := by
  refine ⟨fun a ha => h.1 a (List.mem_append_left _ ha), fun m hm he => ?_⟩
  have hmt : ∀ a ∈ m ++ [t], a ∈ I := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hm a ha
    · exact h.1 a (List.mem_append_right _ ha)
  have hl := h.2 _ hmt (by rw [List.prod_append, List.prod_append, he])
  rw [List.length_append, List.length_append] at hl
  exact Nat.le_of_add_le_add_right hl

theorem cell_mul_shortest {I : Set W} (hI : I ⊆ T.S) {s : W} {l : List W}
    (h : Shortest I (s :: l)) :
    T.cell s * T.cell l.prod = T.cell (s * l.prod) := by
  induction l using List.reverseRecOn with
  | nil => rw [List.prod_nil, T.cell_one, T.cell_mul_B, mul_one]
  | append_singleton l t ih =>
    rw [← List.cons_append] at h
    have hs := hI (h.init.1 s (List.mem_cons_self ..))
    have ht := hI (h.1 t (List.mem_append_right _ (List.mem_singleton_self _)))
    have hne : l.prod * t ≠ s * l.prod := by
      intro he
      have hp : l.prod = ((s :: l) ++ [t]).prod := by
        rw [List.prod_append, List.prod_cons, List.prod_singleton, mul_assoc, he,
          ← mul_assoc, T.invol s hs, one_mul]
      have hlen := h.2 l h.init.tail.1 hp
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    rw [List.prod_append, List.prod_singleton]
    refine Set.Subset.antisymm ?_ (T.cell_mul_subset _ _)
    intro x hx
    rcases T.mul_cell_of_simple hs _ hx with hx₁ | hx₁
    · exact hx₁
    · have hx₂ := Set.mul_subset_mul_left (T.cell_mul_subset l.prod t) hx
      rw [← mul_assoc, ih h.init] at hx₂
      rcases T.cell_mul_of_simple _ ht hx₂ with hx₃ | hx₃
      · rw [mul_assoc] at hx₃
        exact hx₃
      · exact (Set.disjoint_left.mp (T.disjoint_cell hne) hx₁ hx₃).elim

/-- The head simple cell occurs in the product with the inverse cell. -/
theorem head_subset {I : Set W} (hI : I ⊆ T.S) {s : W} {l : List W}
    (h : Shortest I (s :: l)) :
    T.cell s ⊆ T.cell (s * l.prod) * T.cell (s * l.prod)⁻¹ := by
  have hs := hI (h.1 _ (List.mem_cons_self ..))
  have hone : T.cell 1 ⊆ T.cell l.prod * T.cell l.prod⁻¹ := by
    simpa only [mul_inv_cancel] using T.cell_mul_subset l.prod l.prod⁻¹
  have hi := Set.mul_subset_mul_right (t := T.cell s)
    (Set.mul_subset_mul_left (s := T.cell s) hone)
  rw [T.cell_one, T.cell_mul_B, T.simple_square hs, ← mul_assoc (T.cell s) (T.cell l.prod),
    T.cell_mul_shortest hI h, mul_assoc] at hi
  have he : T.cell l.prod⁻¹ * T.cell s = T.cell (s * l.prod)⁻¹ := by
    rw [T.cell_inv (s * l.prod), ← T.cell_mul_shortest hI h, mul_inv_rev, ← T.cell_inv, ← T.cell_inv,
      T.inv_simple hs]
  rw [he] at hi
  exact Set.Subset.trans Set.subset_union_right hi

/-- No simple generator is generated by the other simple generators. -/
theorem simple_mem_closure {I : Set W} (hI : I ⊆ T.S) {s : W} (hs : s ∈ T.S) :
    s ∈ Subgroup.closure I ↔ s ∈ I := by
  refine ⟨fun hw => ?_, fun h => Subgroup.subset_closure h⟩
  obtain ⟨l, hl, he⟩ := T.exists_shortest hI hw
  cases l with
  | nil => exact (T.simple_ne_one hs he.symm).elim
  | cons t l =>
    have ht := hl.1 t (List.mem_cons_self ..)
    have hh := T.head_subset hI hl
    rw [List.prod_cons] at he
    rw [he, T.inv_simple hs, T.simple_square hs] at hh
    obtain ⟨x, hx⟩ := T.cell_nonempty t
    rcases hh hx with hn | hn
    · exact (Set.disjoint_left.mp (T.disjoint_cell (T.simple_ne_one (hI ht))) hx hn).elim
    have hts := T.eq_of_cell_eq t s ((T.cell_eq_of_mem hx).trans (T.cell_eq_of_mem hn).symm)
    exact hts ▸ ht

end LFInfra.RootTits.TitsBNPair
