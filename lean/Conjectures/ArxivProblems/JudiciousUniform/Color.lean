import Conjectures.ArxivProblems.JudiciousUniform.Greedy

/-!
Good sets and color classes. A disjoint selection for the requests at
one edge is sufficient, since the marks themselves are all distinct.
-/

noncomputable section
namespace UniformPartition
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : Finset V → Prop} {B U L : Finset V} {E : Finset (Finset V)} {r : ℕ}

def good (E : Finset (Finset V)) (r : ℕ) (T : Finset V) :=
  (r:ℝ)/(2*r-1) * E.card ≤ (covered E T).card

omit [Fintype V] in
theorem up_good (E : Finset (Finset V)) (r : ℕ) : Up (good E r) := by
  intro S T st hi
  apply le_trans hi
  have h : covered E S ⊆ covered E T := by
    intro e he
    obtain ⟨m,d⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨m,fun g => d (g.mono_right st)⟩
  exact_mod_cast card_le_card h

def Colorable (E : Finset (Finset V)) (r : ℕ) :=
  ∃ f : V → Fin r, ∀ i : Fin r, (r:ℝ)/(2*r-1)*E.card ≤
    (E.filter fun e => ∃ v ∈ e, f v = i).card

omit [Fintype V] in
theorem from_classes (f : V → Fin r) (T : Fin r → Finset V)
    (goodT : ∀ i, good E r (T i)) (col : ∀ i, ∀ v ∈ T i, f v = i) :
    Colorable E r := by
  refine ⟨f,fun i => le_trans (goodT i) ?_⟩
  have sub : covered E (T i) ⊆ E.filter fun e => ∃ v ∈ e, f v=i := by
    intro e he
    obtain ⟨m,d⟩ := mem_filter.mp he
    obtain ⟨v,hv,hT⟩ := not_disjoint_iff.mp d
    exact mem_filter.mpr ⟨m,v,hv,col i v hT⟩
  exact_mod_cast card_le_card sub

omit [Fintype V] in
lemma color_blocks (hr : 0<r) (T : Fin r → Finset V)
    (goodT : ∀ i, good E r (T i)) (d : ∀ i j, i ≠ j → Disjoint (T i) (T j)) :
    Colorable E r := by
  let f := fun x : V => if t : ∃ i, x ∈ T i then Classical.choose t else (⟨0,hr⟩:Fin r)
  refine from_classes f T goodT ?_
  intro i x hx
  have tv : ∃ j, x ∈ T j := ⟨i,hx⟩
  rw [show f x = _ from dite_eq_left tv]
  by_contra ne
  exact disjoint_left.mp (d _ _ ne) (Classical.choose_spec tv) hx

lemma color_pick (hr : 0<r) (hb : B.card=r)
    (p : Pick (request (good E r) B univ) B (univ \ B)) : Colorable E r := by
  obtain ⟨X,hx,d⟩ := p
  let e : Fin r ≃ B := Fintype.equivOfCardEq (by simp [hb])
  let T (i : Fin r) := insert (e i).val (X (e i).val)
  refine color_blocks hr T ?_ ?_
  · intro i
    have be : B ∪ univ = univ := by ext; simp
    simpa [request,be,T] using (hx _ (e i).prop).2
  intro i j ne
  have n : (e i).val ≠ (e j).val := fun h => ne (e.injective (Subtype.ext h))
  have ex (i j : Fin r) : (e i).val ∉ X (e j).val :=
    fun h => (mem_sdiff.mp ((hx _ (e j).prop).1 h)).2 (e i).prop
  simp [T,n.symm,ex,d _ (e i).prop _ (e j).prop n]

theorem uniform (hr : 1 ≤ r) (sz : ∀ B ∈ E, B.card=r) : Colorable E r := by
  by_contra fail
  have emp : ¬ good E r ∅ := by
    intro he
    exact fail (color_blocks hr (fun _ => ∅) (fun _ => he) (by simp))
  have p (B) (hb : B ∈ E) : NoBlocks (good E r) B :=
    fun g => fail (color_pick hr (sz B hb) g)
  obtain ⟨T,low,high⟩ := cover (up_good E r) emp p hr sz
  exact low high

end UniformPartition

