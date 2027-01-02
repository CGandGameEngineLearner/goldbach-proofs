import Conjectures.LanglandsBridges.Assembly.LiuV4.TraceGroup
namespace LiuGlobalTransfer.Trace
open LB4
theorem finite (p l n : ℕ) [Fact l.Prime] (F k : Type) [Field F] [NormedField k]
    [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k] (t : Aut F → k)
    (hc : ∀ a ∈ Weil p F, ContinuousOn (fun x => t (x*a)) (Geometric p F))
    (hw : ∀ m, ∀ y : Fin m → Aut F, (∀ i, y i ∈ Weil p F) →
      ∃ A : Fin m → Matrix (Fin n) (Fin n) k,
        ∀ i j, Matrix.trace (A i * A j) = t (y i * y j)) :
    ∃ B : Subalgebra (Padic l) k, FiniteDimensional (Padic l) B ∧ ∀ g ∈ Weil p F, t g ∈ B := by
  obtain ⟨S,hs⟩ := generated p F
  have ct (a : group p F) : ContinuousOn (fun x : group p F => t (x.val * a.val)) (geo p F : Set _) :=
    (hc a.val a.property).comp continuous_subtype_val.continuousOn (fun _ h => h)
  obtain ⟨B,fd,hB⟩ := Conjectures.LanglandsBridges.V4WeilTraceCoefficientDescent l n k
    (group p F) (geo p F) S (fun x => t x.val) (compact p) hs ct
    (fun m y => hw m (fun i => (y i).val) (fun i => (y i).property))
  exact ⟨B,fd,fun g hg => hB ⟨g,hg⟩⟩
#print axioms finite
end LiuGlobalTransfer.Trace
