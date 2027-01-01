import Conjectures.TriangleLogSaving.Gc07

/- Uses tiphereth-a's Gc07 uniform sieve and back lemma, building on kamyururi's Gf05. -/
open Finset DualSieve319
namespace PeakGL

private theorem ten (u v d : ℕ) (hd : 0 < d) (hv : 0 < v) (hu : v+2*d < u) :
    let s := 2*u+d
    ({0,s,u,u+d,v,v+d,v+2*d,s-v,s-v-d,s-v-2*d} : Finset ℕ).card = 10 := by
  intro s
  unfold s
  repeat rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega)]
  rfl

private theorem estimate (ε : ℝ) (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ P S : Finset ℕ, P.Nonempty → S.card = 10 →
      (∀ x ∈ P, x.Prime ∧ n ≤ 4*x ∧ x ≤ n) →
      (∀ x ∈ P, ∀ t ∈ S, 2*(x+t) < n ∧ (n-(x+t)).Prime) →
      (P.card:ℝ)*(Real.log n)^((11:ℝ)-ε) ≤ n := by
  obtain ⟨n₀,h⟩ := Filter.eventually_atTop.mp (uniform 11 0 (by decide) ε he)
  refine ⟨n₀, ?_⟩
  intro n hn P S hP hS h1 h2
  obtain ⟨p,hp⟩ := hP
  let f := fun t : ℕ => (t:ℤ)-n
  let T := insert 0 (S.image f)
  have hc : T.card = 11 := by
    have hz : 0 ∉ S.image f := by
      intro h0
      obtain ⟨t,ht,ht0⟩ := mem_image.mp h0
      have := (h2 p hp t ht).1
      unfold f at ht0
      omega
    rw [show T = _ from rfl, card_insert_of_notMem hz, card_image_of_injective, hS]
    · intro x y hxy
      unfold f at hxy
      omega
  have hb : ∀ a ∈ T, |a| ≤ 2*(n:ℤ) := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · simp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    have := (h2 p hp t ht).1
    unfold f
    rw [abs_le]
    omega
  have ht : ∀ x ∈ P, ∀ a ∈ T, strong n ((x:ℤ)+a) := by
    intro x hx a ha
    rcases mem_insert.mp ha with rfl | ha
    · simpa [strong] using And.intro (h1 x hx).1 (h1 x hx).2.1
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨hl,hr⟩ := h2 x hx t ht
    unfold strong f
    rw [back (by push_cast; rfl) hl]
    exact ⟨hr,by omega⟩
  have hfinal := h n hn T T (Subset.refl _) hc hc hb P fun x hx =>
    ⟨(h1 x hx).2.2, fun a ha => Or.inl (ht x hx a ha), ht x hx⟩
  norm_num at hfinal
  exact hfinal

theorem upper : (open scoped Classical in
let pattern := fun (n : ℕ) (r : ℝ) =>
  let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
  let A := I.filter Nat.Prime
  let B := I.filter fun x => (n-x).Prime
  ∃ P : Finset ℕ, ∃ d u v : ℕ, P.Nonempty ∧ P ⊆ A ∧ 0 < d ∧ 0 < v ∧ v+2*d < u ∧
  let s := 2*u+d
  let Q := P.image fun x => x+s
  let D : Finset ℕ := {u,u+d,v,v+d,v+2*d,s-v,s-v-d,s-v-2*d}
  let E := D.biUnion fun t => P.image (fun x => x+t)
  let M := fun (d x : ℕ) =>
     ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
     ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
  let J := Finset.Icc 1 n
  let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
    let valid := fun w : ℕ → ℝ =>
      (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
    let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
    let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
    let pack := fun t : Finset ℕ → ℝ =>
      (∀ W ∈ family, 0 ≤ t W) ∧
      (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
    let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
    let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
    (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
    (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
    (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
  (P.card:ℝ) = r ∧ P ∪ Q ∪ E ⊆ B ∧ Disjoint A (Q ∪ E) ∧ Disjoint Q E ∧
    opt E (4*r) (3*r) (2*r)
(∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
  ∀ r : ℝ, pattern n r → r*(Real.log n)^((11:ℝ)-ε) ≤ n)) := by
  intro pattern ε he
  obtain ⟨n₀,h⟩ := estimate ε he
  refine ⟨n₀, ?_⟩
  intro n hn _ _ r hr
  obtain ⟨P,d,u,v,hP,hA,hd,hv,hu,hcard,hB,_⟩ := hr
  let s := 2*u+d
  let D : Finset ℕ := {u,u+d,v,v+d,v+2*d,s-v,s-v-d,s-v-2*d}
  rw [← hcard]
  apply h n hn P (insert 0 (insert s D)) hP (ten u v d hd hv hu)
  · intro x hx
    obtain ⟨hi,hpr⟩ := mem_filter.mp (hA hx)
    exact ⟨hpr,(mem_filter.mp hi).2.1,(mem_Icc.mp (mem_filter.mp hi).1).2⟩
  intro x hx t ht
  have hm : x+t ∈ P ∪ P.image (fun y => y+s) ∪ D.biUnion (fun a => P.image (fun y => y+a)) := by
    rcases mem_insert.mp ht with rfl | ht
    · exact mem_union_left _ (mem_union_left _ (by simpa using hx))
    rcases mem_insert.mp ht with rfl | ht
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hx))
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_image_of_mem _ hx⟩)
  obtain ⟨hi,hpr⟩ := mem_filter.mp (hB hm)
  exact ⟨(mem_filter.mp hi).2.2,hpr⟩

end PeakGL
