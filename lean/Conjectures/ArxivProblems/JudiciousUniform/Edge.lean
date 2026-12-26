import Conjectures.ArxivProblems.JudiciousUniform.State

/-!
The cost of an edge B is the product bound for its remaining conditions.
Once the accepted vertices meet B its cost is zero.
-/

noncomputable section
namespace UniformPartition
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : Finset V → Prop} {B U L : Finset V} {x : V}

def NoBlocks (G : Finset V → Prop) (B : Finset V) :=
  ¬ Pick (request G B univ) B (univ \ B)

def fixed (G : Finset V → Prop) (B : Finset V) :=
  weight B (univ \ B) (request G B univ)

def value (G : Finset V → Prop) (B U : Finset V) :=
  pot B (fixed G B) (request G B U) (U \ B)

def cost (G : Finset V → Prop) (B U L : Finset V) : ℝ :=
  if Disjoint B L then value G B U else 0

lemma value_nn (p : NoBlocks G B) (U : Finset V) : 0 ≤ value G B U :=
  pot_nn (weights p) _ _

lemma cost_le (p : NoBlocks G B) (U L : Finset V) : cost G B U L ≤ value G B U := by
  unfold cost
  split
  · exact le_rfl
  exact value_nn p U

lemma already (n : ¬Disjoint B L) (G : Finset V → Prop) (U : Finset V) :
    cost G B U L = 0 := by simp [cost,n]

lemma value_open (hr : 1 ≤ (B.card:ℝ)) (p : NoBlocks G B) :
    cost G B univ ∅ ≤ 1 - (B.card:ℝ)/(2*B.card-1) := by
  exact (cost_le p _ _).trans (start p hr rfl)

lemma close (up : Up G) (h : Ready G ∅ L) (B : Finset V) :
    cost G B ∅ L = if Disjoint B L then 1 else 0 := by
  unfold cost
  split
  next d =>
    exact pot_done _ _ (fun i _ => request_up up B ∅ i)
      (fun i hi => earlier up h d i hi (notMem_empty _))
  rfl

lemma same (G : Finset V → Prop) (U : Finset V) (hx : x ∈ B) :
    value G B (U.erase x) = value G B U := by
  have e : B ∪ U.erase x = B ∪ U := by
    ext y; by_cases hy : y=x <;> simp [hy,hx]
  have e' : U.erase x \ B = U \ B := by
    ext y; by_cases hy : y=x <;> simp [hy,hx]
  have f : request G B (U.erase x) = request G B U := by
    funext i T
    simp only [request,e]
  rw [value,f,e',value]

lemma fresh (G : Finset V → Prop) (hx : x ∈ U \ B) :
    value G B (U.erase x) =
    pot B (fixed G B) (reveal (request G B U) x) ((U \ B).erase x) := by
  obtain ⟨hu,hb⟩ := mem_sdiff.mp hx
  have e : univ \ (B ∪ U.erase x) = insert x (univ \ (B ∪ U)) := by
    ext y; by_cases hy : y=x <;> simp [hy,hb]
  have e' : U.erase x \ B = (U \ B).erase x := by
    ext y; simp [and_assoc]
  have f : request G B (U.erase x) = reveal (request G B U) x := by
    funext i T
    simp only [request,reveal,give,e,insert_union,union_insert]
  rw [value,f,e']

end UniformPartition

