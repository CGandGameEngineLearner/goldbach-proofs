import Conjectures.TriangleLogSaving.Ov01.Rules
namespace OV01
open PairErasure Finset


def pairsAt (xs : List ℕ) := xs.flatMap fun i => (ahead i).map fun j => (i,j)
def smallAt (xs : List ℕ) :=
  (pairsAt xs).filter fun p => tag.testBit p.1 && tag.testBit p.2
def triplesAt (xs : List ℕ) :=
  ((pairsAt xs).flatMap fun p =>
    ((ahead p.2).filter fun k => edge p.1 k).map fun k => (p.1,p.2,k)).filter fun t =>
      pass t.1 t.2.1 t.2.2

def audit (xs : List ℕ) (d t : ℕ) : Prop :=
  (smallAt xs).length = d ∧ (triplesAt xs).length = t ∧
    ∀ u ∈ triplesAt xs, certified u.1 u.2.1 u.2.2

instance (xs : List ℕ) (d t : ℕ) : Decidable (audit xs d t) := by unfold audit; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem join {a b : List ℕ} {m n p q : ℕ} (f : audit a m n) (g : audit b p q) :
    audit (a ++ b) (m+p) (n+q) := by
  have h : smallAt (a++b) = smallAt a ++ smallAt b := by
    simp only [smallAt, pairsAt, List.flatMap_append, List.filter_append]
  have t : triplesAt (a++b) = triplesAt a ++ triplesAt b := by
    simp only [triplesAt, pairsAt, List.flatMap_append, List.filter_append]
  unfold audit
  rw [h, t, List.length_append, List.length_append, f.1,f.2.1,g.1,g.2.1]
  refine ⟨rfl,rfl,fun u hu => ?_⟩
  exact (List.mem_append.mp hu).elim (f.2.2 u) (g.2.2 u)

end OV01
