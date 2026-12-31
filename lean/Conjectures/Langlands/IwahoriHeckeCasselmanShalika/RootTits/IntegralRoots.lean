
import Mathlib.Logic.Function.Basic


/-! # Labels for integral root subgroups in ranks two -/

namespace LFInfra.RootTits


/-- The root `rij` denotes `εᵢ - εⱼ`, using 1-based coordinates. -/
inductive A2
  | r12 | r21 | r13 | r31 | r23 | r32

/-- The short roots are ±(ε₁ − ε₂), ±(ε₁ + ε₂). The long roots are ±2εᵢ. -/
inductive C2
  | sub | negSub | add | negAdd | longOne | negLongOne | longTwo | negLongTwo

def A2.opp : A2 → A2
  | .r12 => .r21
  | .r21 => .r12
  | .r13 => .r31
  | .r31 => .r13
  | .r23 => .r32
  | .r32 => .r23

def C2.opp : C2 → C2
  | .sub => .negSub
  | .negSub => .sub
  | .add => .negAdd
  | .negAdd => .add
  | .longOne => .negLongOne
  | .negLongOne => .longOne
  | .longTwo => .negLongTwo
  | .negLongTwo => .longTwo

theorem A2.opp_involutive : Function.Involutive A2.opp := by intro a; cases a <;> rfl

theorem C2.opp_involutive : Function.Involutive C2.opp := by intro a; cases a <;> rfl

end LFInfra.RootTits
