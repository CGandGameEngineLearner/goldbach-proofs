import Conjectures.EdgePublic.FerroTrueOrbitDensity

noncomputable section
namespace FTOD.EndWindow
open Finset Matrix NormedSpace
open scoped Classical

variable {l : ℕ}

def cost (N : ℕ) : ℝ := 96*((N:ℝ)+1)
def D (B : Finset (X l)) (q : ℕ) (x : X l) := casimir (Axis.slide B x) ^ q

def packet (B G : Finset (X l)) (q : ℕ) (s : ℝ) (I : Finset ↥G) :=
  (I.toList.map (fun i => (-s) • D B q i.val)).prod

def free (B G : Finset (X l)) (I : Finset ↥G) :=
  (Finset.univ : Finset (Patch.Bonds l)) \ Patch.touch (I.biUnion (fun i => Axis.slide B i.val))

def window (B G : Finset (X l)) (β τ : ℝ) (q : ℕ) (s : ℝ) :=
  ∑ I : Finset ↥G, trace (exp (((β/2-τ):ℝ) • Patch.ham 1 Finset.univ) *
    exp (τ • Patch.ham 1 (free B G I)) * packet B G q s I)

def cnt (B : Finset (X l)) (k : ℕ) (σ : Equiv.Perm (X l)) :=
  ∑ z ∈ B, if Alive σ z k then (1:ℝ) else 0

def bias (a : ℝ) (k : ℕ) (σ : Equiv.Perm (X l)) := Real.exp (-a * cnt univ k σ)
def base (l : ℕ) (β a : ℝ) (k : ℕ) := total l β (marked univ (-a) k)
def law (l : ℕ) (β a : ℝ) (k : ℕ) (σ : Equiv.Perm (X l)) :=
  FSM.ww (tau l) (β/2) σ * bias a k σ / base l β a k

end FTOD.EndWindow
