import Conjectures.TriangleLogSaving.Ob02.Recover
import Conjectures.TriangleLogSaving.Ob02.RS0
import Conjectures.TriangleLogSaving.Ob02.RS1
import Conjectures.TriangleLogSaving.Ob02.RS2
import Conjectures.TriangleLogSaving.Ob02.RS3
namespace OBTwo
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
def pivots := rs0 ++ rs1 ++ rs2 ++ rs3
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma verified : okR pivots := by
  intro v hv
  simp only [pivots,List.mem_append] at hv
  rcases hv with ((h|h)|h)|h
  · exact rs0ok v h
  · exact rs1ok v h
  · exact rs2ok v h
  · exact rs3ok v h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma ordered : sequenceOK pivots [] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma cover : ∀ x : Fin 171, x.val ∈ pivots.map Pivot.x := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma injective (w v : ℕ → ℝ) (h : ∀ i ∈ I, lin (R i) w = lin (R i) v) : eqD w v :=
  unique pivots verified ordered cover w v h
end OBTwo
