import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Shared

noncomputable section
namespace GPath

def cut (d m : ℕ) : ℝ :=
  let s := (d:ℝ)/2
  (s-1)/(4*s*((m:ℝ)+3))

def saving (d m : ℕ) : ℝ := cut d m * min 1 ((d:ℝ)/2-1)/8

def delay (d m : ℕ) (β : ℝ) : ℝ := β^(1-cut d m)

end GPath
end
