import Mathlib
set_option maxHeartbeats 2000000 in

theorem Conjectures.TriangleLogSaving.Gj03 : (open scoped Classical in
∀ n : ℕ, ∀ P Q E : Finset ℕ, P ∪ Q ∪ E ⊆ Finset.Icc 0 n →
 Disjoint P Q → Disjoint (P ∪ Q) E → P.Nonempty → P.card = Q.card →
∀ a b : ℕ, a < b → a ∈ P ∪ Q → b ∈ P ∪ Q → P ∪ Q ⊆ Finset.Icc a b →
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let F := E.filter fun x => ∃ y ∈ E, x ≤ y ∧ x+y = a+b
let Z := fun z : ℝ => ∃ k : ℤ, z = (k:ℝ)
∀ w : ℕ → ℝ,
 ((∀ x ∈ F, w x = 0) → (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) →
    ∀ x ∈ E, w x = 0) ∧
 ((∀ x ∈ F, Z (w x)) → (∀ d ∈ J, Z (∑ x ∈ E, M d x * w x)) →
    ∀ x ∈ E, Z (w x))) := by
  classical
  intro n P Q E hn hpq _ _ _ a b hab ha hb hi M J F Z w
  have core (K : AddSubgroup ℝ) (hf : ∀ x ∈ F, w x ∈ K)
      (hs : ∀ d ∈ J, (∑ x ∈ E, M d x * w x) ∈ K) :
      ∀ x ∈ E, w x ∈ K := by
    intro u hu
    by_contra hbad
    let r := fun x : ℕ => max (b-x) (x-a)
    let D := E.filter fun x => w x ∉ K
    obtain ⟨x,hx,hm⟩ := Finset.exists_max_image D r
      ⟨u,Finset.mem_filter.mpr ⟨hu,hbad⟩⟩
    obtain ⟨hxe,hxw⟩ := Finset.mem_filter.mp hx
    have asym (y) (hy : y ∈ D) : x+y ≠ a+b := by
      intro eq
      obtain ⟨hye,hyw⟩ := Finset.mem_filter.mp hy
      rcases le_total x y with h|h
      · exact hxw (hf _ (Finset.mem_filter.mpr ⟨hxe,y,hye,h,eq⟩))
      · exact hyw (hf _ (Finset.mem_filter.mpr ⟨hye,x,hxe,h,by omega⟩))
    have hxx := asym x hx
    have xb := (Finset.mem_Icc.mp (hn (Finset.mem_union_right _ hxe))).2
    have bb := (Finset.mem_Icc.mp (hn (Finset.mem_union_left _ hb))).2
    have hr : r x ∈ J := Finset.mem_Icc.mpr (by unfold r;omega)
    have rest : (∑ y ∈ E.erase x, M (r x) y * w y) ∈ K := by
      apply K.sum_mem
      intro y hy
      obtain ⟨hne,hye⟩ := Finset.mem_erase.mp hy
      by_cases h : w y ∈ K
      · unfold M
        rw [sub_mul,← nsmul_eq_mul,← nsmul_eq_mul]
        exact K.sub_mem (K.nsmul_mem h _) (K.nsmul_mem h _)
      have hyD : y ∈ D := Finset.mem_filter.mpr ⟨hye,h⟩
      have hle := hm y hyD
      have hne' := asym y hyD
      have emp (S : Finset ℕ) (hS : S ⊆ P ∪ Q) :
          (S.filter fun p => Nat.dist p y = r x) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
        obtain ⟨_,_⟩ := Finset.mem_Icc.mp (hi (hS hp))
        rw [Nat.dist.eq_def] at he
        unfold r at hle he
        omega
      simp [M,emp P Finset.subset_union_left,emp Q Finset.subset_union_right,K.zero_mem]
    have H := hs _ hr
    rw [← Finset.add_sum_erase E _ hxe] at H
    have hxK := K.sub_mem H rest
    rw [add_sub_cancel_right] at hxK
    let t := if x+x < a+b then b else a
    have ht : t ∈ P ∪ Q := by unfold t;split <;> assumption
    have one (S : Finset ℕ) (hS : S ⊆ P ∪ Q) :
        (S.filter fun p => Nat.dist p x = r x) = if t ∈ S then {t} else ∅ := by
      ext p
      have iff : p ∈ S → (Nat.dist p x = r x ↔ p = t) := by
        intro h
        obtain ⟨_,_⟩ := Finset.mem_Icc.mp (hi (hS h))
        rw [Nat.dist.eq_def]
        unfold t r
        split <;> omega
      simp only [Finset.mem_filter]
      split <;> simp only [Finset.mem_singleton,Finset.notMem_empty] <;> grind
    unfold M at hxK
    rw [one P Finset.subset_union_left,one Q Finset.subset_union_right] at hxK
    rcases Finset.mem_union.mp ht with h|h
    · have hq := Finset.disjoint_left.mp hpq h
      exact hxw (by simpa [h,hq] using hxK)
    · have hp := Finset.disjoint_right.mp hpq h
      exact hxw (by simpa [h,hp] using hxK)
  constructor
  · exact core ⊥
  · intro hf hs x hx
    have h := core (Int.castRingHom ℝ).range.toAddSubgroup (by
      intro y hy
      obtain ⟨z,hz⟩ := hf y hy
      exact ⟨z,hz.symm⟩) (by
      intro y hy
      obtain ⟨z,hz⟩ := hs y hy
      exact ⟨z,hz.symm⟩) x hx
    obtain ⟨z,hz⟩ := h
    exact ⟨z,hz.symm⟩
