-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.LanglandsGroup.Statement
import GaussianModel.Foundations.Limit.Blocks
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts

noncomputable section
namespace LanglandsGroupTheory.Spectator
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent GaussianFoundations.Limit Filter Equiv Statement
open GaussianFoundations.Nullstellensatz (Family Term)

variable {L : Lin} [World L] {ι : Type} [Finite ι] {X : L.Sub ι} {V : ℕ → Type} {J : Type} {s : Site} {S T : Finset Site}

def blocks (g : Perm Site) : Perm Site := cell.permCongr (g.prodCongr (.refl _))

@[simp] theorem blocks_cell (g s t) : blocks g (cell (s, t)) = cell (g s, t) := by simp [blocks]

@[simp] theorem index_cell_eq_fst (p) : owner (cell p) = p.1 := by simp [owner]

theorem turn_mul (x y : Op L) (X : L.Sub ι) : turn (x * y).graph X = turn x.graph (turn y.graph X) := by
  ext; simp only [Op.mem_turn_graph, exists_exists_and_eq_and]; rfl

theorem turn_off {x : Op L} (u : IsUnit x) (i : Indep X x.graph) : turn x.graph X = X :=
  eq_of_le_of_rk_le (fun _ m => by obtain ⟨v, h, rfl⟩ := Op.mem_turn_graph.1 m; exact Op.apply_mem i h) ((Op.turnEmb u).rk_eq X).ge

variable (L) in
structure Turns where
  θ : Site → Op L
  unit (s : Site) : IsUnit (θ s)
  neutral (s : Site) : Neutral (θ s).graph
  on (s : Site) : On {x | owner x = s} (θ s).graph
  smul (g) (s : Site) : blocks g • θ s = θ (g s)

namespace Turns
variable (t : Turns L)

theorem commute (a b) : Commute (t.θ a) (t.θ b) := by
  obtain rfl | n := eq_or_ne a b
  · rfl
  refine ((Op.turn_graph (t.unit a)).1 (turn_off (t.unit a) ⟨_, t.on b, On.mono (t.on a) fun x h k => n (h.symm.trans k)⟩))

def prod (S : Finset Site) : Op L := S.noncommProd t.θ fun a _ b _ _ => t.commute a b

theorem prod_insert (n : s ∉ S) : t.prod (insert s S) = t.θ s * t.prod S := Finset.noncommProd_insert_of_notMem _ _ _ _ n

theorem isUnit (S) : IsUnit (t.prod S) := Finset.noncommProd_induction _ _ _ IsUnit (fun _ _ => .mul) isUnit_one fun s _ => t.unit s

def emb (S : Finset Site) : Emb L L := Op.turnEmb (t.isUnit S)

theorem mem {P : Class L} (h : ∀ s ∈ S, P (t.θ s).graph) (x : P X) : P (t.emb S X) :=
  P.turn (Finset.noncommProd_induction _ _ _ (fun x : Op L => P x.graph)
    (fun _ _ a b => by rw [Op.graph_mul]; exact P.relComp a b) (by rw [Op.graph_one]; exact P.relOfMat) h) x

end Turns

end LanglandsGroupTheory.Spectator
