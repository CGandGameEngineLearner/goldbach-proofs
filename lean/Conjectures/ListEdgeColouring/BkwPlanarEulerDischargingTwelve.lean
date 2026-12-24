import Mathlib
import Conjectures.ListEdgeColouring.BkwBipartiteLocalDegreeList
import Conjectures.ListEdgeColouring.BkwPlanarEulerDischargingTwelve.PlaneFace
import Conjectures.ListEdgeColouring.BkwPlanarEulerDischargingTwelve.PlaneLoad

/-!
For the original planar result see O. V. Borodin, A. V. Kostochka and
D. R. Woodall, List Edge and List Total Colourings of Multigraphs, JCTB 71
(1997), Section 6, Theorems 8 and 9.
https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf

This proof replaces the triangulation and local charge redistribution by
a two-density criterion. After deleting degree-two vertices use the ordinary
density bound. On edges at degrees three through five use bipartite density.
The remaining deficit is covered by a capacity inequality at degrees two
and three, via the public BKW local list theorem. This part works unchanged
for loopless multigraphs satisfying the two density bounds.

For the heredity of the Euler bounds, coarsen face labels without changing
rotations, using connectivity to choose a deletion order. Count each label
by its vertex support. The proof uses no topological embedding theorem.

ThinGraph refers to the previously approved series-parallel development.
Only its edge bookkeeping and single-edge extension API are used here.
-/

open TwoDensity

theorem Conjectures.ListEdgeColouring.BkwPlanarEulerDischargingTwelve : (by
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
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let DegBound : SetE → ℕ → Prop := fun S k => ∀ v : V, (Star S v).card ≤ k
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Simple : SetE → Prop := fun S => ∀ e ∈ S, (Par S e).card = 1
    let ActV : SetE → Finset V := fun S => S.biUnion (fun e => (ends e).toFinset)
    let Cut : SetE → Finset V → SetE := fun S W =>
      S.filter (fun e => (∃ u ∈ W, u ∈ ends e) ∧ ∃ v, v ∉ W ∧ v ∈ ends e)
    let Conn : SetE → Prop := fun S =>
      S.Nonempty ∧ ∀ W ⊆ ActV S, W.Nonempty → W ≠ ActV S → (Cut S W).Nonempty
    let predFin : ∀ {d : ℕ}, Fin d → Fin d := fun {d} i =>
      ⟨(i.val + d - 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    let RotDeg (S : SetE) (ρ : ∀ v : V, Fin (Star S v).card → E) : Prop :=
      ∀ v ∈ ActV S, Finset.univ.image (ρ v) = Star S v
    let OMapDeg (S : SetE) (ρ : ∀ v : V, Fin (Star S v).card → E) (F : Type)
        (cr : ∀ v : V, Fin (Star S v).card → F) : Prop :=
      ∀ e ∈ S, ∀ u v, u ≠ v → ends e = s(u, v) →
        ∀ (i : Fin (Star S u).card) (j : Fin (Star S v).card),
          ρ u i = e → ρ v j = e →
          cr u i = cr v (predFin j) ∧ cr u (predFin i) = cr v j
    let PlMapDeg (S : SetE) (ρ : ∀ v : V, Fin (Star S v).card → E) : Prop :=
      ∃ (F : Type) (_ : Fintype F) (cr : ∀ v : V, Fin (Star S v).card → F),
        OMapDeg S ρ F cr ∧
        (∀ f : F, ∃ v ∈ ActV S, ∃ i : Fin (Star S v).card, cr v i = f) ∧
        (ActV S).card + Fintype.card F = S.card + 2
    (Loop → ∀ (S : SetE) (Δ : ℕ) (ρ : ∀ v : V, Fin (Star S v).card → E) (L : Lists),
      Conn S → Simple S → 12 ≤ Δ → DegBound S Δ →
      RotDeg S ρ → PlMapDeg S ρ → Exact S Δ L → Sol S L)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Exact Star DegBound
    Par Simple ActV Cut Conn predFin RotDeg OMapDeg PlMapDeg lp S Δ ρ L
    connected simple big bound rot plane exactL
  obtain ⟨F,inst,cr,glue,onto,chi⟩ := plane
  let _ : Fintype F := inst
  have r : Rotation ends S ρ cr := ⟨rot,glue⟩
  have top := r.euler_top onto chi
  have sp := top.sparse lp connected (ThinGraph.inj_of_simple simple)
  have bkw : LocalLists ends := by
    intro T J bi degs
    obtain ⟨c,p,f⟩ :=
      Conjectures.ListEdgeColouring.BkwBipartiteLocalDegreeList V E ends lp T J bi degs
    exact ⟨c,p,f⟩
  obtain ⟨c,q⟩ := sp.color (L := L) lp bkw big bound (fun e he => (exactL _ he).ge)
  exact ⟨c,q.proper,q.fits⟩
