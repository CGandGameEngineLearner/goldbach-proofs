import Mathlib

/-!
Signature-only interfaces extracted mechanically from:
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
- OAI/NumberTheory/EllipticRank/Apex/Wind/{Sector, Faces}
- OAI/NumberTheory/EllipticRank/Apex/Burke/{Mean, Geom, Turn, Run, Strip}.
Zero proof bodies, zero custom tactics, zero global instances.
-/

noncomputable section

namespace Conjectures.Bsd.UpperWaveCV1

open scoped Classical

namespace Wind

abbrev Mom (ι : Type) := Option ι → ℝ
abbrev Slope (ι : Type) := ι → ℝ
abbrev Face (ι : Type) [Fintype ι] := Mom ι →L[ℝ] ℝ

/-- Unit-vertical momentum at a slope. -/
def dir {ι : Type} (x : Slope ι) : Mom ι
  | none => 1
  | some i => x i

def slope {ι : Type} (p : Mom ι) : Slope ι := fun i => p (some i) / p none

def coord {ι : Type} [Fintype ι] (i : Option ι) : Face ι := ContinuousLinearMap.proj i

/-- Polyhedral region in slope space. -/
def Poly {ι : Type} [Fintype ι] (s : Set (Slope ι)) : Prop :=
  ∃ cuts : Finset (Face ι), ∀ x : Slope ι, x ∈ s ↔ ∀ a ∈ cuts, a (dir x) ≤ 0

/-- Sector of slopes: compact polytope with nonempty interior. -/
structure Sector (ι : Type) [Fintype ι] where
  carrier : Set (Slope ι)
  poly : Poly carrier
  compact : IsCompact carrier
  solid : (interior carrier).Nonempty

/-- Closed cone extending a sector. -/
def Sector.cone {ι : Type} [Fintype ι] (K : Sector ι) : Set (Mom ι) :=
  {p | ∃ r : ℝ, 0 ≤ r ∧ ∃ s ∈ K.carrier, p = r • dir s}

/-- Verbatim Wind.Faces package: every Sector admits a nonempty finite face set
of nonzero functionals cutting out the sector, its closed cone, compact slices,
additivity, and interior characterizations. -/
def WaveCWindSectorFaces : Prop :=
  ∀ (ι : Type) [Fintype ι] (K : Sector ι),
    ∃ cuts : Finset (Face ι),
      cuts.Nonempty ∧
      (0 : Face ι) ∉ cuts ∧
      -coord none ∈ cuts ∧
      (∀ x : Slope ι, x ∈ K.carrier ↔ ∀ f ∈ cuts, f (dir x) ≤ 0) ∧
      (∀ p : Mom ι, p ∈ K.cone ↔ ∀ f ∈ cuts, f p ≤ 0) ∧
      IsClosed K.cone ∧
      Convex ℝ K.cone ∧
      (∀ r : ℝ, IsCompact {p ∈ K.cone | p none ≤ r}) ∧
      (∀ p q : Mom ι, p ∈ K.cone → q ∈ K.cone → p + q ∈ K.cone) ∧
      (∀ p : Mom ι, p ∈ interior K.cone ↔ ∀ f ∈ cuts, f p < 0) ∧
      (∀ x : Slope ι, x ∈ interior K.carrier ↔ ∀ f ∈ cuts, f (dir x) < 0)

end Wind

namespace Burke

abbrev State (I : Type) := I → ℕ

def ratio (a : ℝ) : ℝ := max a 0 / (max a 0 + 1)

def geomWeight (a : ℝ) (n : ℕ) : ℝ := (1 - ratio a) * ratio a ^ n

def iidWeight {I : Type} [Fintype I] (A : I → ℝ) (z : State I) : ℝ :=
  ∏ i : I, geomWeight (A i) (z i)

/-- Bijection preserving independent geometric product weights. -/
def Stable {I : Type} [Fintype I] (A : I → ℝ) (f : State I → State I) : Prop :=
  Function.Bijective f ∧ ∀ z : State I, iidWeight A (f z) = iidWeight A z

/-- Exchange common minimum on `i, j` with `k`. -/
def turn {I : Type} (i j k : I) (z : State I) (t : I) : ℕ :=
  if t = i ∨ t = j then z t - min (z i) (z j) + z k
  else if t = k then min (z i) (z j) else z t

/-- Iterate `f` over the first `k` transitions. -/
def run {X : Type} {m : ℕ} (f : Fin m → X → X) (x : X) (k : Fin (m + 1)) : X :=
  Fin.induction x f k

inductive Side | rain | drain

/-- Locations in a state `I → ℕ` for vertical, horizontal, and bulk variables. -/
structure Strip (I : Type) (l m : ℕ) where
  v : Fin l → I
  h : Fin m → I
  bulk : Fin l → Fin m → I
  iv : Function.Injective v
  ih : Function.Injective h
  ib {i k j f} : bulk i k = bulk j f → i = j ∧ k = f
  vh (i k) : v i ≠ h k
  bv (i k j) : bulk i k ≠ v j
  bh (i k j) : bulk i k ≠ h j

namespace Strip

variable {I : Type} {l m : ℕ} (s : Strip I l m) (d : Side)

def step (k : Fin m) (i : Fin l) : State I → State I :=
  match d with
  | .rain => turn (s.v i) (s.bulk i k) (s.h k)
  | .drain => turn (s.v i) (s.h k) (s.bulk i k)

def col (k : Fin m) (z : State I) : State I := run (s.step d k) z (Fin.last l)

def flow (z : State I) : State I := run (s.col d) z (Fin.last m)

def grid (z : State I) (k : Fin (m + 1)) : State I := run (s.col d) z k

def scan (z : State I) (k : Fin m) : Fin (l + 1) → State I :=
  run (s.step d k) (s.grid d z k.castSucc)

def delta (x : ℕ) : ℤ :=
  match d with
  | .rain => x
  | .drain => -(x : ℤ)

def level (p : ℤ) (z : State I) (k : Fin (m + 1)) (i : Fin (l + 1)) : ℤ :=
  run (fun r a => a - s.grid d z k (s.v r))
    (run (fun j a => a + delta d (z (s.h j))) p k) i

end Strip

/-- Verbatim Burke.Strip flow stability, flux consistency, tropical rain/drain
height recurrences, and boundary telescoping formulas from OAI Apex/Burke/Strip. -/
def WaveCBurkeStripFlow : Prop :=
  ∀ (I : Type) [Fintype I] (l m : ℕ) (s : Strip I l m) (d : Side) (A : I → ℝ),
    ((∀ (i : Fin l) (k : Fin m),
        match d with
        | .rain => ratio (A (s.h k)) = ratio (A (s.v i)) * ratio (A (s.bulk i k))
        | .drain => ratio (A (s.bulk i k)) = ratio (A (s.v i)) * ratio (A (s.h k))) →
      Stable A (s.flow d)) ∧
    (∀ (k : Fin m) (i : Fin l) (z : State I),
      Strip.delta d (s.scan d z k i.succ (s.h k)) =
        Strip.delta d (s.scan d z k i.castSucc (s.h k)) +
        s.grid d z k.castSucc (s.v i) - s.grid d z k.succ (s.v i)) ∧
    (∀ (k : Fin m) (i : Fin l) (p : ℤ) (z : State I),
      s.level .rain p z k.succ i.succ =
        min (s.level .rain p z k.castSucc i.castSucc)
          (s.level .rain p z k.castSucc i.succ + z (s.bulk i k))) ∧
    (∀ (k : Fin m) (i : Fin l) (p : ℤ) (z : State I),
      s.level .drain p z k.succ i.succ =
        min (s.level .drain p z k.succ i.castSucc)
          (s.level .drain p z k.castSucc i.succ) - z (s.bulk i k)) ∧
    (∀ (p : ℤ) (z : State I),
      s.level d p z (Fin.last m) 0 = p + ∑ k : Fin m, Strip.delta d (z (s.h k))) ∧
    (∀ (p : ℤ) (z : State I),
      s.level d p z (Fin.last m) (Fin.last l) =
        s.level d p z (Fin.last m) 0 - ∑ i : Fin l, (s.flow d z (s.v i) : ℤ))

end Burke

end Conjectures.Bsd.UpperWaveCV1
