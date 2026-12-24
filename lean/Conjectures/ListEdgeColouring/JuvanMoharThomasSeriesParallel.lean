import Mathlib
import Conjectures.ListEdgeColouring.SmallIndexAndDegreeTwo
import Conjectures.ListEdgeColouring.JuvanMoharThomasSeriesParallel.ThinSolve

/-!
List edge coloring of finite simple graphs without a K₄ minor.

Reference for the configurations, reducibility and marker color:
M. Juvan, B. Mohar and R. Thomas, List edge-colorings of series-parallel
graphs, Electronic Journal of Combinatorics 6 (1999), R42,
Lemmas 2.1, 2.2 and Theorem 3.1.
https://www.sfu.ca/~mohar/Reprints/1999/BM99_EJC6_Juvan_ListEdgeColorings.pdf

Here the structural part is derived directly from the branch-set definition.
ThinBag descends through packings with a protected clique. ThinShape assigns
all degree-two vertices at once and detects triangles by collisions.
ThinBoard translates to and from indexed edges. ThinMinor and ThinMerge
handle a general minor operation and the forbidden boundary pair.
ThinPalette, ThinPaint and ThinFigures give the local extension results.
ThinSolve carries out the induction with arbitrary lists of size at least k.

The approved SmallIndexAndDegreeTwo result covers the last claim for k ≤ 2.
-/

theorem Conjectures.ListEdgeColouring.JuvanMoharThomasSeriesParallel : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let DegBound : SetE → ℕ → Prop := fun S k => ∀ v : V, (Star S v).card ≤ k
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Simple : SetE → Prop := fun S => ∀ e ∈ S, (Par S e).card = 1
    let ActV : SetE → Finset V := fun S => S.biUnion (fun e => (ends e).toFinset)
    let ConnOn : SetE → Finset V → Prop := fun S U =>
      U.Nonempty ∧ ∀ W ⊆ U, W.Nonempty → W ≠ U →
        ∃ e ∈ S, (∃ u ∈ W, u ∈ ends e) ∧ (∃ v ∈ U \ W, v ∈ ends e)
    let HasK4Minor : SetE → Prop := fun S =>
      ∃ B : Fin 4 → Finset V,
        (∀ i, B i ⊆ ActV S ∧ ConnOn S (B i)) ∧
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
        (∀ i j, i ≠ j → ∃ e ∈ S, (∃ u ∈ B i, u ∈ ends e) ∧ (∃ v ∈ B j, v ∈ ends e))
    (Loop →
      (∀ (S : SetE) (k : ℕ) (L : Lists),
        Simple S → ¬ HasK4Minor S → 3 ≤ k → DegBound S k → Exact S k L → Sol S L) ∧
      (∀ (S : SetE) (k : ℕ) (L : Lists),
        Simple S → ¬ HasK4Minor S → Plain S k → Exact S k L → Sol S L))) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Star DegBound
    Par Simple ActV ConnOn HasK4Minor loop
  have solve (S : SetE) (k : ℕ) (L : Lists) (hs : Simple S) (hm : ¬ HasK4Minor S)
      (hk : 3 ≤ k) (hd : DegBound S k) (hl : Exact S k L) : Sol S L := by
    have h : ThinGraph.Board ends S k :=
      ⟨fun e _ => loop e, ThinGraph.inj_of_simple hs, ThinGraph.safe_of_no_model hm, hd⟩
    obtain ⟨c,p⟩ := h.solve (L := L) (fun e he => (hl e he).ge) hk
    exact ⟨c,p.proper,p.fits⟩
  refine ⟨solve,?_⟩
  intro S k L hs hm hp hl
  by_cases small : k ≤ 2
  · exact (Conjectures.ListEdgeColouring.SmallIndexAndDegreeTwo V E ends loop).1 S k L small hp hl
  obtain ⟨c,hc,hk⟩ := hp
  exact solve S k L hs hm (by omega) (ThinGraph.Proper.bound (D := ends) hc hk) hl
