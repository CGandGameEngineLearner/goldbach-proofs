import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.LabelPools

namespace WAM.CutWitness.Reserved

open Finset Label

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

/-- Transfer a labeling of the four classes to an edge labeling. -/
lemma glue {L : R.Roles → ℕ} (hinj : Function.Injective L)
    (hb : ∀ i, 1 ≤ L i ∧ L i ≤ G.edgeFinset.card) :
    ∃ F : Sym2 V → ℕ, Set.BijOn F G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      ∀ i, F (R.edgeOf i) = L i := by
  let F : Sym2 V → ℕ := Function.extend R.edgeOf L (fun _ => 0)
  have hf : ∀ i, F (R.edgeOf i) = L i :=
    fun i => R.edgeOf_injective.extend_apply L (fun _ => 0) i
  have him : univ.image L = Icc 1 G.edgeFinset.card := by
    apply eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨i, _, rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr (hb i)
    · rw [Nat.card_Icc, card_image_of_injective _ hinj]
      have hh : G.edgeFinset.card = (univ : Finset R.Roles).card := by
        rw [← R.edgeOf_image, card_image_of_injective _ R.edgeOf_injective]
      omega
  refine ⟨F, ⟨?_, ?_, ?_⟩, hf⟩
  · intro e he
    obtain ⟨i, rfl⟩ := R.edgeOf_surj e (SimpleGraph.mem_edgeFinset.mpr he)
    rw [hf]
    exact hb _
  · intro e he e' he' hh
    obtain ⟨i, rfl⟩ := R.edgeOf_surj e (SimpleGraph.mem_edgeFinset.mpr he)
    obtain ⟨i', rfl⟩ := R.edgeOf_surj e' (SimpleGraph.mem_edgeFinset.mpr he')
    rw [hf, hf] at hh
    exact congrArg R.edgeOf (hinj hh)
  · intro n hn
    obtain ⟨i, _, hi⟩ := mem_image.mp (him.symm ▸ mem_Icc.mpr hn : n ∈ univ.image L)
    exact ⟨R.edgeOf i, SimpleGraph.mem_edgeFinset.mp (R.edgeOf_mem i), (hf i).trans hi⟩

def armSum (C : CutWitness G) (d : C.Y → C.X) (L : C.Y → ℕ) (v : V) : ℤ :=
  ∑ y, if v ∈ arm C d y then (L y : ℤ) else 0

lemma armSum_x (C : CutWitness G) (d : C.Y → C.X) (L : C.Y → ℕ) (x : C.X) :
    armSum C d L x = ∑ y with d y = x, (L y : ℤ) := by
  rw [armSum, sum_filter]
  apply sum_congr rfl
  intro y _
  have he : (x : V) ∈ arm C d y ↔ d y = x := by
    rw [arm, Sym2.mem_iff, or_iff_left (arm_ne_xy C x y)]
    exact ⟨fun h => Subtype.ext h.symm, fun h => congrArg Subtype.val h.symm⟩
  simp only [he]

lemma armSum_y (C : CutWitness G) (d : C.Y → C.X) (L : C.Y → ℕ) (y : C.Y) :
    armSum C d L y = (L y : ℤ) := by
  unfold armSum
  rw [sum_eq_single_of_mem y (mem_univ _)]
  · simp [arm]
  · intro z _ hz
    have he : (y : V) ≠ (z : V) := fun h => hz (Subtype.ext h.symm)
    simp [arm, Sym2.mem_iff, (arm_ne_xy C (d z) y).symm, he]

lemma incidence_slots {L : R.Roles → ℕ} {F : Sym2 V → ℕ} (hf : ∀ i, F (R.edgeOf i) = L i) (v : V) :
    ∑ e ∈ G.incidenceFinset v, (F e : ℤ) =
      ∑ i : R.Roles, if v ∈ R.edgeOf i then (L i : ℤ) else 0 := by
  have hi : G.incidenceFinset v = G.edgeFinset.filter (fun e => v ∈ e) := by
    ext e
    rw [SimpleGraph.mem_incidenceFinset, mem_filter, SimpleGraph.mem_edgeFinset]
    rfl
  rw [hi, sum_filter, ← R.edgeOf_image, sum_image R.edgeOf_injective.injOn]
  simp only [hf]

lemma incidence_parts {adj : Bool} {l : R.H → ℕ} {s : C.Y → ZMod 3} {i j k : C.Y → ℕ}
    {F : Sym2 V → ℕ} (hf : ∀ u, F (R.edgeOf u) = R.slot adj l s i j k u) (v : V) :
    ∑ e ∈ G.incidenceFinset v, (F e : ℤ) =
      (∑ e : R.H, if v ∈ (e : Sym2 V) then (l e : ℤ) else 0) +
        (armSum C R.f (fun y => anchor adj (k y)) v +
          (armSum C R.a (atA adj s i j) v + armSum C R.b (atB adj s i j) v)) := by
  rw [R.incidence_slots hf]
  simp only [Roles, Fintype.sum_sum_type, R.slot_a, R.slot_b]
  rfl

end WAM.CutWitness.Reserved
