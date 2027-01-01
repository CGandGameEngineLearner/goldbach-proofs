import Step156
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N] [MeasurableSpace N]

namespace Chart
variable (C : Chart r N Q E) (H : Subgroup N)
theorem rep_iff {a : Lattice r} (hs : C.stable H a) (g : N) :
    C.rep (C.proj a g) ∈ H ↔ g ∈ H := by
  have e := C.section_eq (C.proj a g)
  rw [C.level] at e
  exact ⟨hs _ _ e, hs _ _ e.symm⟩

theorem read_shift {m : ℕ} {u : Lattice r} {b : Lattice r → N}
    (hd : C.Fits H (cube r m)) (hf : C.Fits H (moveCube r m u))
    (hb : ∀ a ∈ moveCube r m u, b a ∈ H)
    (c : Q → ℂ) (w : ℂ) (hw : ∀ q, c q * C.amp (C.step u b q) = w * C.amp q) (q : Q) :
    c q * C.read (C.packet H (cube r m)) (C.step u b q) =
      w * C.read (C.packet H (moveCube r m u)) q := by
  simp only [C.read_packet H hd,C.read_packet H hf,move_iff]
  have e : C.ht (C.step u b q) = C.ht q + u := C.level _ _
  simp only [e]
  by_cases h : C.ht q + u ∈ cube r m
  · have ha := hb (C.ht q) ((move_iff _ _ _).mpr h)
    have he : C.rep (C.step u b q) ∈ H ↔ C.rep q ∈ H := by
      rw [step,C.rep_iff H (hd _ h).2]
      exact ⟨fun k => by simpa using H.mul_mem k (H.inv_mem ha),fun k => H.mul_mem k ha⟩
    simp only [he]
    split
    · exact hw q
    · simp
  · simp [h]

#print axioms read_shift
