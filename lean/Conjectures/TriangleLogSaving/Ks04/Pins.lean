import Conjectures.TriangleLogSaving.Ks04.Ann
import Conjectures.TriangleLogSaving.Ks04.Counter
import Conjectures.TriangleLogSaving.Ks04.Graph
namespace KAO
open Finset

lemma project (root : ∀ i ∈ I, goodRoot i = true) (emp : valid [] = true)
    (d : ℕ → ℝ) (e : ℕ) (he : e ∈ J) (T : Finset ℕ) (ht : T ⊆ J) (en : e ∉ T)
    (sup : ∀ i ∈ J, i ≠ e → sc d (r i) ≠ 0 → i ∈ T) (h : coherent d T)
    (k : Fin 3) (hs : sc d {point k.castSucc} = 0) :
    sc d (r e) = 0 := by
  have hp : picked T := by
    by_cases non : T.Nonempty
    · refine groupRoot T (fun _ hi => memBase (ht hi)) non ?_ root
      intro i hi j hj lt
      exact (graphOK i (memBase (ht hi)) j (memBase (ht hj)) lt).resolve_right (h.1 i hi j hj lt)
    · rw [not_nonempty_iff_eq_empty.mp non]
      exact sound [] emp
  have hr : ∀ j ∈ T, rep T j ∈ T ∧ sc d (r j) = sc d (r (rep T j)) := by
    intro j hj
    unfold rep
    split
    · next v => exact ⟨v.2.2,(h.2 j hj v.1 v.2.1 v.2.2).1⟩
    · exact ⟨hj,rfl⟩
  rcases hp with ng|p|p
  · exact absurd (ht ng) (show 175 ∉ J by decide)
  · refine forced plain T (fun i => sc d (r i)) e he en hr sup (ann d _ ?_) ht p
    simp [plain,lastEntry]
  · exact forced (mode k T) T (fun i => sc d (r i)) e he en hr sup
      (ann d _ (special d k T h hs)) ht (p k)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 32768 in
lemma children : ∀ i ∈ J, 28 ≤ i → i ∉ L → r i ⊆ r (i % 28) ∧
    ∀ j ∈ J, 28 ≤ j → i % 28 = j % 28 → i ≠ j → r j ⊆ r (j % 28) → Disjoint (r i) (r j) :=
  by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
lemma filled : ∀ i ∈ J, (r i).Nonempty := by decide +kernel

lemma hereditary {d : ℕ → ℝ} {S T : Finset ℕ}
    (ht : S ⊆ T) (h : coherent d T) : coherent d S :=
  ⟨fun i hi j hj => h.1 i (ht hi) j (ht hj),
    fun i hi h₁ h₂ h₃ => h.2 i (ht hi) h₁ h₂ (ht h₃)⟩

lemma pin54 (root : ∀ i ∈ I, goodRoot i = true) (emp : valid [] = true) :
    KPIN.pins 54 := by
  intro x hx G hg _ _ inter W hw link H e he d hd off eqs pin
  have g : G ⊆ J := mem_powerset.mp hg
  have sub : W ⊆ G := mem_powerset.mp hw
  have subH : H ⊆ J := by
    intro j hj
    rcases mem_union.mp hj with h|h
    · exact g h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (by omega)
  have covers : ∀ i ∈ H, ∃ j ∈ G, r j ⊆ r i := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact ⟨i,h,Subset.rfl⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨j,sub hj,(link j hj).2⟩
  have hco : coherent d H := by
    constructor
    · intro i hi j hj _ dis
      obtain ⟨u,hu,hs⟩ := covers i hi
      obtain ⟨v,hv,ht⟩ := covers j hj
      have z : Disjoint (r u) (r v) := Disjoint.mono hs ht dis
      by_cases h : u = v
      · subst v
        obtain ⟨a,ha⟩ := filled u (g hu)
        exact disjoint_left.mp z ha ha
      exact (inter u hu v hv h).1 z
    · intro i hi big special hp
      have gi : i ∈ G := by
        rcases mem_union.mp hi with h|h
        · exact h
        obtain ⟨j,_,eij⟩ := mem_image.mp h
        omega
      have ch := children i (g gi) big special
      have iw : i ∈ W := by
        rcases mem_union.mp hp with h|h
        · exact ((inter i gi _ h (by omega)).2.1 ch.1).elim
        obtain ⟨j,hj,eq⟩ := mem_image.mp h
        by_cases h : i = j
        · exact h.symm ▸ hj
        exact ((inter i gi j (sub hj) h).1
          (ch.2 j (g (sub hj)) (link j hj).1 eq.symm h (link j hj).2)).elim
      exact ⟨eqs i iw, fun h => pin ⟨i,iw,h⟩⟩
  have mem : ∃ k : Fin 3, x = point k.castSucc := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨k,hk⟩ := mem
  rw [hk] at hd
  obtain ⟨heJ,heH⟩ := mem_sdiff.mp he
  have supp : ∀ j ∈ J, j ≠ e → sc d (r j) ≠ 0 → j ∈ H := by
    intro j hj ne nz
    by_contra hn
    exact nz (off j (mem_sdiff.mpr ⟨hj,fun h => (mem_insert.mp h).elim ne hn⟩))
  have ez := project root emp d e heJ H subH heH supp hco k hd
  have all (i : ℕ) (hi : i ∈ J) : sc d (r i) = 0 := by
    refine project root emp d i hi (H.erase i) ((erase_subset ..).trans subH) (by simp)
      ?_ (hereditary (erase_subset ..) hco) k hd
    intro j hj ne nz
    exact mem_erase.mpr ⟨ne,supp j hj (fun h => nz (h ▸ ez)) nz⟩
  intro j hj
  have f := KSD.baseD d j hj
  rw [← sumBase, sum_eq_zero (fun i hi => by rw [all i hi,mul_zero])] at f
  exact (mul_eq_zero.mp f.symm).resolve_left (by norm_num [denominator])
end KAO
