import LeviCompact136
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

namespace ModelSpace
open Reynolds Matrix.SpecialLinearGroup
variable {X : Type} [TopologicalSpace X] [TopologicalSpace B.G]
  (K : Set B.G) (j : X → SL →* B.G)

def valid : Set (X × (W → K)) :=
  {a | (a.2 1).val = 1 ∧
    (∀ u v, (a.2 (u*v)).val = (a.2 u).val * (a.2 v).val) ∧
    (∀ w, B.proj (a.2 w).val = B.action w) ∧
    ∀ w s, (a.2 w).val * j a.1 s = j a.1 s * (a.2 w).val}

theorem closed_all {Y I : Type} [TopologicalSpace Y] {p : Y → I → Prop}
    (h : ∀ i, IsClosed {y | p y i}) : IsClosed {y | ∀ i, p y i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem compact_valid [T2Space B.G] [IsTopologicalGroup B.G] [CompactSpace X]
    (hk : IsCompact K) (hj : ∀ s, Continuous fun x => j x s)
    (hp : ∀ w, IsClosed {g : B.G | B.proj g = B.action w}) :
    IsCompact (valid K j) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have b (w : W) : Continuous (fun a : X × (W → K) => (a.2 w).val) :=
    continuous_subtype_val.comp ((_root_.continuous_apply w).comp continuous_snd)
  have c (s : SL) : Continuous (fun a : X × (W → K) => j a.1 s) :=
    (hj s).comp continuous_fst
  apply IsClosed.isCompact
  unfold valid
  simp only [Set.ofPred_and]
  refine (isClosed_eq (b 1) continuous_const).inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact closed_all fun u => closed_all fun v => isClosed_eq (b (u*v)) ((b u).mul (b v))
  · exact closed_all fun w => (hp w).preimage (b w)
  exact closed_all fun w => closed_all fun s =>
    isClosed_eq ((b w).mul (c s)) ((c s).mul (b w))

#print axioms compact_valid
