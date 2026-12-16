module

public import EHP.Certificates.SignedStripAngles
public import EHP.HasseGridEnclosures

@[expose] public section
open Finset
namespace EHP.Certificates

structure PairedStripGrid where
  /-- Number of phase cells on an arc of length pi/n. -/
  sectors : ℕ
  /-- Number of source-direction cells per phase cell. -/
  step : ℕ
  levels : ℕ
  den : ℕ

namespace PairedStripGrid

def period (g : PairedStripGrid) := g.step*g.sectors
def count (g : PairedStripGrid) (n : ℕ) := n*g.period

def bins (g : PairedStripGrid) (n d i f k : ℕ) : ℕ × ℕ × ℕ :=
  let N := g.count n
  (stripAngleMargin g.period i 1,
   stripAngleMargin N (d*i+g.step*k) (d+g.step)/g.step,
   stripSignedBin N g.period g.levels i ((n-2)*i+g.step*f) (n-2+g.step))

def cellTest (g : PairedStripGrid) (m d : ℕ) (cap : ℕ→ℚ) (v b₀ : ℚ)
    (x y j h : ℕ) (pair : Bool) : Prop :=
  let n := m+d
  let X := stripSineLower g.period x
  let S := v*stripSineLower (g.count n) (g.step*y)
  let A := stripSignedUpper g.levels j (hasseRatio ℚ n d (n-2)) b₀ (cap (n-2)) X
  hasseGridTest m d cap ((h:ℚ)/g.den) X S A pair

instance (g : PairedStripGrid) (m d : ℕ) (cap : ℕ→ℚ) (v b₀ : ℚ)
    (x y j h : ℕ) (pair : Bool) : Decidable (g.cellTest m d cap v b₀ x y j h pair) := by
  unfold cellTest hasseGridTest signedHasseStripTest
  infer_instance

def validPair (g : PairedStripGrid) (m d : ℕ) (cap : ℕ→ℚ) (v b₀ : ℚ)
    (x y j : ℕ) (height : ℕ×ℕ) : Prop :=
  height.1 ≤ height.2 ∧ (0<height.1 → g.cellTest m d cap v b₀ x y j height.1 false) ∧
    (0<height.2 → g.cellTest m d cap v b₀ x y j height.2 true)

instance (g : PairedStripGrid) (m d : ℕ) (cap : ℕ→ℚ) (v b₀ : ℚ)
    (x y j : ℕ) (height : ℕ×ℕ) : Decidable (g.validPair m d cap v b₀ x y j height) := by
  unfold validPair; infer_instance

def heightAt (g : PairedStripGrid) (n d : ℕ) (height : ℕ→ℕ→ℕ→ℕ×ℕ)
    (f k i : ℕ) : ℕ×ℕ :=
  let b := g.bins n d i f k
  height b.1 b.2.1 b.2.2

def area (g : PairedStripGrid) (n d : ℕ) (height : ℕ→ℕ→ℕ→ℕ×ℕ) (f k : ℕ) : ℕ :=
  ∑ i ∈ range (g.count n), let h := g.heightAt n d height f k i; h.1+h.2

end PairedStripGrid
end EHP.Certificates
