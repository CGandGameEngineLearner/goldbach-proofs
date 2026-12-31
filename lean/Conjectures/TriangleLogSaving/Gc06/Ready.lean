import Conjectures.TriangleLogSaving.Gc06.Grid
import Conjectures.TriangleLogSaving.Gc06.Space

open Finset
open scoped Classical
noncomputable section
namespace TileC

private theorem extraSub {k : ℕ} (s : Ix k → ℤ) (i : Job k) :
    offs s i ⊆ extra s := fun _ hx =>
  mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ _, hx⟩)

private theorem auxCard {k : ℕ} (v : V k) : v.aux.card ≤ (k+3)*(extra v.s).card := by
  have eq : (univ : Finset (Job k)).card = k+3 := by simp [Job]
  rw [← eq]
  exact card_biUnion_le_card_mul _ _ _ fun i _ =>
    card_image_le.trans (card_le_card (extraSub v.s i))

private theorem fromJob {k : ℕ} {v : V k} {x : ℤ} (hx : x ∈ v.aux ∪ v.R) :
    ∃ i : Job k, ∃ b ∈ extra v.s, v.t i + b = x := by
  rcases mem_union.mp hx with ha | hr
  · obtain ⟨i, _, hi⟩ := mem_biUnion.mp ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    exact ⟨i, b, extraSub v.s i hb, rfl⟩
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    exact ⟨.inl j, 0, mem_insert_self .., add_zero _⟩

theorem ready {k N m : ℕ} (v : V k) (h : Dry v)
    (g : RangeData N v.s v.S v.H) (h2 : 2 ≤ m)
    (hu : v.U.card = 10*m) (ha : v.A.card = m) (hd : Disjoint v.U v.A)
    (he : 1+(k+3)*(extra v.s).card ≤ m) (hr : k ≤ m)
    (hp : (v.H + v.S) % 2 = 0) (hf : ∀ x ∈ allF v.s, x % 5 = 0)
    (hx : ∀ x ∈ extra v.s, x % 5 = 0)
    (hun : ∀ x ∈ v.U, propRow N v.s v.S v.H false {0} (full v.s 3) x ∧
      ∀ d ∈ allF v.s, (x+d).toNat.Prime → d ∈ full v.s 3)
    (han : ∀ x ∈ v.A, propRow N v.s v.S v.H false {0} (allF v.s) x)
    (hw : propRow N v.s v.S v.H true (extra v.s) (allF v.s) v.a)
    (hy : ∀ i, propRow N v.s v.S v.H false (extra v.s) (allF v.s) (v.t i))
    (hn : ∃ f : ℤ → ℤ, ∀ t : ℤ, t ∉ allF v.s → ∃ x ∈ v.A,
      (t ∈ ports v.s v.S ∨ ¬ passes v.H v.S (x+t)) ∧
      ∀ y ∈ v.R, t+x-y ∉ allF v.s ∧ f t < f (t+x-y)) :
    Ready N m v := by
  have rows (x : ℤ) (hz : x ∈ v.Z) :
      center N v.s v.S v.H x ∧ ∀ d ∈ allF v.s,
        (x+d).toNat.Prime ↔ x ∉ v.U ∨ d ∈ full v.s 3 := by
    have good (hnx : x ∉ v.U) (hc : center N v.s v.S v.H x ∧
        ∀ d ∈ allF v.s, (x+d).toNat.Prime) :
        center N v.s v.S v.H x ∧ ∀ d ∈ allF v.s,
          (x+d).toNat.Prime ↔ x ∉ v.U ∨ d ∈ full v.s 3 :=
      ⟨hc.1, fun d hd' => ⟨fun _ => Or.inl hnx, fun _ => hc.2 d hd'⟩⟩
    have casesZ : x = v.a ∨ x ∈ v.U ∨ x ∈ v.A ∨ x ∈ v.aux ∪ v.R := by
      simpa only [V.Z,V.L,V.C,V.plain,mem_union,mem_insert,or_assoc] using hz
    rcases casesZ with rfl | hu' | ha' | hj
    · apply good (fun h' => h.no (mem_union_left _ h'))
      simpa only [add_zero] using hw.2 0 (mem_insert_self ..)
    · obtain ⟨hurow, hex⟩ := hun x hu'
      have hc := hurow.2 0 (mem_singleton_self _)
      rw [add_zero] at hc
      exact ⟨hc.1, fun d hd' => ⟨fun p => Or.inr (hex d hd' p), fun e =>
        hc.2 d (e.resolve_left (not_not.mpr hu'))⟩⟩
    · apply good (fun h' => disjoint_left.mp hd h' ha')
      simpa only [add_zero] using (han x ha').2 0 (mem_singleton_self _)
    · apply good (fun h' => disjoint_left.mp (spatial h).2.2.2.2.1
        (mem_union_left _ h') (mem_insert_of_mem hj))
      obtain ⟨i,b,hb,rfl⟩ := fromJob hj
      exact (hy i).2 b hb
  refine ⟨h,g,h2,hu,ha,hd,?_,?_,hp,hw.1,?_,hf,fun x hz => (rows x hz).1,
    fun x hz => (rows x hz).2,hn⟩
  · have := auxCard v
    have := card_insert_le v.a v.aux
    omega
  · apply card_image_le.trans
    simpa using hr
  · intro x hz
    have casesC : x ∈ v.U ∨ x ∈ v.A ∨ x ∈ v.aux ∪ v.R := by
      simpa only [V.C,V.plain,mem_union,or_assoc] using hz
    rcases casesC with hu' | ha' | hj
    · exact (hun x hu').1.1
    · exact (han x ha').1
    · obtain ⟨i,b,hb,rfl⟩ := fromJob hj
      have hi : v.t i % 5 = 1 := (hy i).1
      rw [Int.add_emod, hi, hx b hb]
      decide

end TileC
