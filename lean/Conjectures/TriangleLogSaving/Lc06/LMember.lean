import Conjectures.TriangleLogSaving.Lc06.LQuick
namespace LC06

private def Shape (f : Finset (Fin 5) → Prop) :=
  (∀ b, f b ↔ f ∅) ∨ ∃ i : Fin 5, (∀ b, f b ↔ i ∈ b) ∨ (∀ b, f b ↔ i ∉ b)

private structure Select (l : List ℕ) (f : Finset (Fin 5) → List ℕ) : Prop where
  sub : ∀ b, (f b).Sublist l
  shape : l.Nodup → ∀ j, Shape (fun b => j ∈ f b)

private theorem constSel {l x : List ℕ} (h : x.Sublist l) :
    Select l (fun _ => x) := ⟨fun _ => h,fun _ _ => Or.inl fun _ => Iff.rfl⟩

private theorem selBlock (i : Fin 5) (h l : List ℕ) :
    Select (h ++ l) (fun b => if i ∈ b then h else l) := by
  constructor
  · intro b
    split
    · exact List.sublist_append_left _ _
    · exact List.sublist_append_right _ _
  · intro _ j
    by_cases hh : j ∈ h <;> by_cases hl : j ∈ l
    · left
      intro b
      by_cases hz : i ∈ b <;> simp_all
    · right
      refine ⟨i,Or.inl ?_⟩
      intro b
      by_cases hz : i ∈ b <;> simp_all
    · right
      refine ⟨i,Or.inr ?_⟩
      intro b
      by_cases hz : i ∈ b <;> simp_all
    · left
      intro b
      by_cases hz : i ∈ b <;> simp_all

private theorem Select.add {l r : List ℕ} {f g : Finset (Fin 5) → List ℕ}
    (hl : Select l f) (hr : Select r g) :
    Select (l ++ r) (fun b => f b ++ g b) := by
  refine ⟨fun b => (hl.sub b).append (hr.sub b), ?_⟩
  intro hn j
  obtain ⟨hnl,hnr,hdis⟩ := List.nodup_append.mp hn
  by_cases hj : j ∈ l
  · have hz (b) : j ∉ g b := fun hm => hdis j hj j ((hr.sub b).subset hm) rfl
    simpa only [List.mem_append,hz,or_false] using hl.shape hnl j
  · have hz (b) : j ∉ f b := fun hm => hj ((hl.sub b).subset hm)
    simpa only [List.mem_append,hz,false_or] using hr.shape hnr j

def pivot (s : Bool) := if s then v else u

private theorem chosen (s : Bool) : Select full (table (pivot s)) := by
  have h : [pivot s].Sublist [u,v] := by
    cases s
    · exact List.sublist_append_left [u] [v]
    · exact List.sublist_append_right [u] [v]
  have e := (constSel h).add ((constSel (List.Sublist.refl common)).add
    ((selBlock 0 hi0 lo0).add ((selBlock 1 hi1 lo1).add
      ((selBlock 2 hi2 lo2).add ((selBlock 3 hi3 lo3).add (selBlock 4 hi4 lo4))))))
  change Select full (fun b => table (pivot s) b)
  simpa only [List.append_assoc, List.cons_append, List.nil_append, full, table] using e

theorem Q_eq (s : Bool) (b : Finset (Fin 5)) :
    Q s b = (table (pivot s) b).toFinset := by cases s <;> rfl

theorem table_nd (s : Bool) (b : Finset (Fin 5)) :
    (table (pivot s) b).Nodup := full_nd.sublist ((chosen s).sub b)

theorem Q_sub : ∀ s b, Q s b ⊆ U := by
  intro s b x hx
  rw [Q_eq] at hx
  exact List.mem_toFinset.mpr (((chosen s).sub b).subset (List.mem_toFinset.mp hx))

theorem Q_mem : ∀ s x, (∀ b, x ∈ Q s b ↔ x ∈ Q s ∅) ∨
    ∃ i : Fin 5, (∀ b, x ∈ Q s b ↔ i ∈ b) ∨ (∀ b, x ∈ Q s b ↔ i ∉ b) := by
  intro s x
  simp only [Q_eq,List.mem_toFinset]
  exact (chosen s).shape full_nd x

end LC06
