
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.BruhatTits.Branches
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric



namespace LFInfra.BruhatTits
namespace Tree
noncomputable section
open Matrix
open scoped Matrix
open SimpleGraph

/-- No immediate reversal. On a one-edge walk the endpoint differs
from the starting vertex by looplessness. -/
def Reduced {V : Type*} {A : SimpleGraph V} {x y : V} : A.Walk x y → Prop
  | .nil => True
  | @Walk.cons _ _ a _ _ _ p => a ≠ p.snd ∧ Reduced p

theorem reduced_of_path {V : Type*} {A : SimpleGraph V} {x y : V}
    (p : A.Walk x y) (hp : p.IsPath) : Reduced p := by
  induction p with
  | nil => trivial
  | @cons x z y h p ih =>
    rw [Walk.cons_isPath_iff] at hp
    exact ⟨fun e => hp.2 (e.symm ▸ (show p.snd ∈ p.support from p.getVert_mem_support 1)),
      ih hp.1⟩

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R F]
  {π : R} (hp : Irreducible π)

def graph (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F] :
    SimpleGraph (Vertex R F) where
  Adj := Adj hp
  symm := ⟨fun _ _ => adj_symm hp⟩
  loopless := ⟨fun x h => by
    have := (dist_zero hp x x).mpr rfl
    change dist hp x x = 1 at h
    omega⟩

variable {x y : Vertex R F}

theorem reachable (x y : Vertex R F) : (graph hp F).Reachable x y := by
  induction h : dist hp x y generalizing x with
  | zero =>
    rw [(dist_zero hp _ _).mp h]
  | succ m ih =>
    obtain ⟨z,hz,ez,_⟩ := branch hp h
    obtain ⟨p⟩ := ih z ez
    exact ⟨.cons hz p⟩

theorem connected : (graph hp F).Connected := ⟨reachable hp⟩

theorem reduced_distance (p : (graph hp F).Walk x y) (hp' : Reduced p) :
    dist hp x y = p.length ∧ ∀ z, Adj hp x z → z ≠ p.snd → dist hp z y = p.length + 1 := by
  induction p with
  | @nil x =>
    exact ⟨(dist_zero hp _ _).mpr rfl,fun _ h _ => adj_symm hp h⟩
  | @cons x z y h p ih =>
    obtain ⟨hne,hr⟩ := hp'
    obtain ⟨e,he⟩ := ih hr
    have d := he x (adj_symm hp h) hne
    rw [Walk.length_cons, Walk.snd_cons]
    exact ⟨d,fun _ ha hn => next_away hp d h e ha hn⟩

theorem graph_dist (x y : Vertex R F) : (graph hp F).dist x y = dist hp x y := by
  obtain ⟨p,hp'⟩ := (connected hp).exists_walk_length_eq_dist x y
  exact hp'.symm.trans
    (reduced_distance hp p (reduced_of_path p (p.isPath_of_length_eq_dist hp'))).1.symm

theorem triangle (x y z : Vertex R F) : dist hp x z ≤ dist hp x y + dist hp y z := by
  simp only [← graph_dist hp]
  exact (connected hp).dist_triangle

theorem reduced_unique (p q : (graph hp F).Walk x y) (hr : Reduced p) (hs : Reduced q) :
    p = q := by
  have he : p.length = q.length :=
    (reduced_distance hp p hr).1.symm.trans (reduced_distance hp q hs).1
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons => simp at he
  | @cons x z y h p ih =>
    cases q with
    | nil => simp at he
    | @cons _ w _ k q =>
      have d := (reduced_distance hp (.cons h p) hr).1
      rw [Walk.length_cons] at d
      simp only [Walk.length_cons, Nat.add_right_cancel_iff] at he
      have e := closer_unique hp d h (reduced_distance hp p hr.2).1 k
        ((reduced_distance hp q hs.2).1.trans he.symm)
      subst w
      exact congrArg (Walk.cons h) (ih q hr.2 hs.2 he)

theorem isTree : (graph hp F).IsTree := by
  refine isTree_iff_existsUnique_path.mpr ⟨inferInstance,fun a b => ?_⟩
  obtain ⟨p,h⟩ := (reachable hp a b).exists_isPath
  exact ⟨p,h,fun q k => reduced_unique hp q p (reduced_of_path q k) (reduced_of_path p h)⟩

theorem unique_geodesic {m : ℕ} (h : dist hp x y = m) :
    ∃! p : (graph hp F).Walk x y, Reduced p ∧ p.length = m := by
  obtain ⟨p,k,_⟩ := (isTree hp).existsUnique_path x y
  have hr := reduced_of_path p k
  exact ⟨p,⟨hr,(reduced_distance hp p hr).1.symm.trans h⟩,fun q hq =>
    reduced_unique hp q p hq.1 hr⟩

end
end Tree
end LFInfra.BruhatTits
