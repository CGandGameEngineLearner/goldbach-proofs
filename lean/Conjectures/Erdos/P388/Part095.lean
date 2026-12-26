import Conjectures.Erdos.P388.Part057
import Conjectures.Erdos.P388.Part078
import Conjectures.Erdos.P388.Part079

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.DetectFixedPull
section FileDetectFixedPull
section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Elim Five Six
open scoped Polynomial

variable {σ K : Type} [Field K] {p s m k l z b C₀ W₀ D e n : ℕ}

def xy (Q : Six → MvPolynomial σ ℤ) (i : Bool) := Q (five (coord i))

def xySub (Q : Six → MvPolynomial σ ℤ) :
    MvPolynomial Bool K →ₐ[K] MvPolynomial σ K :=
  aeval fun i => liftPoly K (xy Q i)

def unitPower (K : Type) [Field K] (Q : Six → MvPolynomial σ ℤ) (j : ℕ) :=
  liftPoly K (Q unit) ^ j

def divPower (K : Type) [Field K] (Q : Six → MvPolynomial σ ℤ) (b : ℕ) :=
  liftPoly K (Q (five common)) ^ b

def leadingTerm (Q : Six → MvPolynomial σ ℤ) (t : K[X]) (z : ℕ) :=
  xySub Q (atX t * X true ^ z)

def fixedFactor (K : Type) [Field K] (Q : Six → MvPolynomial σ ℤ) (B n z b : ℕ) :=
  divPower K Q b * leadingTerm Q (scaledT K B n) z

theorem lift_deg {w : σ → ℝ} {d : ℝ} {P : MvPolynomial σ ℤ} (h : Deg w d P) :
    Deg w d (liftPoly K P) := h.map _

theorem xySub_deg {Q : Six → MvPolynomial σ ℤ} {v : Six → ℝ} {w : σ → ℝ}
    {P : MvPolynomial Bool K} {d : ℝ}
    (hQ : ∀ i, Deg w (v i) (Q i)) (h : Deg (fun i => v (five (coord i))) d P) :
    Deg w d (xySub Q P) := h.aeval fun i => lift_deg (hQ (five (coord i)))

theorem leading_degree {Q : Six → MvPolynomial σ ℤ} {v : Six → ℝ} {w : σ → ℝ}
    {t : K[X]} (z : ℕ) (hQ : ∀ i, Deg w (v i) (Q i)) (hv : ∀ i, 0 ≤ v i)
    (ht : t.natDegree ≤ n) :
    Deg w (n * v (five (coord false)) + z * v (five (coord true))) (leadingTerm Q t z) := by
  have ⟨hx,hy⟩ := atXY_degrees (d:=z) ht
  exact xySub_deg hQ (deg_of_sides hx hy (fun _ => hv _))

variable [Fact p.Prime]

theorem pull_six (Q : Six → MvPolynomial σ ℤ) (f : WP Bool s K) :
    pull p Q (onSix p f) = pull p (xy Q) f := by
  rw [onSix,algHom_waeval]
  exact waeval_congr (fun _ => map_waeval_wx ..) _

theorem pull_six_eval (Q : Six → MvPolynomial σ ℤ) (T : σ → W p s K) (f : WP Bool s K) :
    waeval T (pull p (xy Q) f) = waeval (readAt Q T) (onSix p f) := by
  rw [← pull_six, pull_eval]

variable [CharP K p]

theorem pull_two_bases (Q : Six → MvPolynomial σ ℤ) (P : MvPolynomial Bool K) :
    pull p (xy Q) (toBases p m P) = project p m (xySub Q P) := pull_project ..

theorem pull_six_bases (Q : Six → MvPolynomial σ ℤ) (P : MvPolynomial Bool K) :
    pull p Q (onSix p (toBases p m P)) = project p m (xySub Q P) := by
  rw [pull_six, pull_two_bases]

theorem fixed_contact {κ : Bool → W p (m+1) K} {g : WP Bool (m+1) K}
    {L : WP Six (m+1) K} {lx ly : ℝ}
    (h : SixContact b W₀ lx ly (inner k) (positive l) κ g L)
    {Q : Six → MvPolynomial σ ℤ} {T : σ → W p (m+1) K}
    (hT : Normalized (inner k) (positive l) κ (readAt Q T)) :
    Jet T ((p:ℝ)^m/2)
      (project p m (unitPower K Q (denExp m W₀)) * pull p (xy Q) g)
      (project p m (divPower K Q b) * pull p Q L) := by
  have hj := pull_jet (Q := Q) (z := T) (h.jet _ hT)
  rw [map_mul, map_mul, pull_base_power, pull_base_power] at hj
  rw [← pull_six]
  exact hj

theorem fixed_nonvanishing {Q : Six → MvPolynomial σ ℤ} {T : σ → W p (m+1) K}
    {x y B b₀ : ℕ} {u : ℤ}
    (hT : readAt Q T = target p m K x y k l b₀ B u)
    (hu : u ≤ k) (hx : 3*k+1 ≤ x) (hy : 0 < y) (hB : 0 < B) (hn : 0 < n)
    (hp : x+k+n < p) (hpy : y < p) (hpB : B < p) (j b z : ℕ) :
    eval (point T) (unitPower K Q j) ≠ 0 ∧
      eval (point T) (fixedFactor K Q B n z b) ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := target_nonvanishing (K:=K) hu hx hy hB hn hp hpy hpB l m b₀ z j b
  rw [← hT, ← pull_eval, pull_base_power] at h₁
  rw [← hT, ← pull_eval, map_mul (pull p Q), pull_base_power, pull_six_bases,
    ← map_mul (project p m), project_eval] at h₂
  rw [project_eval] at h₁
  exact ⟨h₁,h₂⟩

theorem contact_bounds {κ : Bool → W p (m+1) K} {g : WP Bool (m+1) K}
    {L : WP Six (m+1) K} {lx ly : ℝ}
    (h : SixContact b W₀ lx ly (inner k) (positive l) κ g L)
    {Q : Six → MvPolynomial σ ℤ} {v : Six → ℝ} {w : σ → ℝ}
    (hQ : ∀ i, Deg w (v i) (Q i)) (hv : ∀ i, 0 ≤ v i) :
    WPBound p w
      ((lx * v (five (coord false)) + ly * v (five (coord true)) +
        W₀ * (v (five common) + v (five (aux false)) + v (five (aux true))) +
        denExp m W₀ * v unit) * (p:ℝ)^m)
      (W₀ * (p:ℝ)^m) (pull p Q L) :=
  ⟨pull_degree (h.deg v hv) hQ, pull_energy Q h.en⟩

theorem input_bounds {g : WP Bool (m+1) K} {dx dy e : ℝ}
    (h : TwoBounds p dx dy e g) {Q : Six → MvPolynomial σ ℤ}
    {v : Six → ℝ} {w : σ → ℝ} (hQ : ∀ i, Deg w (v i) (Q i)) (hv : ∀ i, 0 ≤ v i) :
    WPBound p w ((dx * v (five (coord false)) + dy * v (five (coord true))) * (p:ℝ)^m)
      (e * (p:ℝ)^m) (pull p (xy Q) g) :=
  ⟨pull_two h (hv _) (hv _) (hQ _) (hQ _), pull_energy (xy Q) h.en⟩

end Consecutive.Detect
end
end
end FileDetectFixedPull

-- Runs.DetectFixedCode
section FileDetectFixedCode
section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Elim Five Six
open scoped Polynomial

abbrev Grid (L J : ℕ) := Fin (L+1) × Fin (J+1)

variable {σ K : Type} [Field K] {p m k l z b C₀ W₀ D e n L J : ℕ}

def xWt (v : Six → ℝ) := v (five (coord false))
def yWt (v : Six → ℝ) := v (five (coord true))
def dWt (v : Six → ℝ) := v (five common)

def leadingCost (v : Six → ℝ) (n z : ℕ) := n * xWt v + z * yWt v
def errorCost (v : Six → ℝ) (k n z : ℕ) :=
  max (↑(n-k : ℕ)*xWt v + z*yWt v) (n*xWt v + ↑(z-1 : ℕ)*yWt v)

def inputCost (v : Six → ℝ) (dx dy : ℝ) := dx * xWt v + dy * yWt v

def contactCost (v : Six → ℝ) (dx dy : ℝ) (k l m W₀ : ℕ) :=
  inputCost v (dx+2*W₀*(outer k).card) (dy+2*W₀*(positive l).card) +
    W₀ * (dWt v + v (five (aux false)) + v (five (aux true))) + denExp m W₀ * v unit

def residualCost (wx wθ ω : ℝ) (Bx Bθ z e : ℕ) :=
  Bx*wx + Bθ*wθ + ↑(z+z : ℕ)*ω + e*max wx wθ

structure FixedCode {ny : ℕ} (Q : Six → MvPolynomial σ ℤ)
    (r q : Grid L J → MvPolynomial σ ℤ) (x θ : σ) (y : Fin ny → σ)
    (v : Six → ℝ) (w : σ → ℝ) (ω rs qs : ℝ) : Prop where
  hx : xy Q false = X x
  hy : xy Q true = digits θ y
  diff : x ≠ θ
  digits_ne : ∀ i, y i ≠ x ∧ y i ≠ θ
  v_nonneg : ∀ i, 0 ≤ v i
  w_nonneg : ∀ i, 0 ≤ w i
  ω_nonneg : 0 ≤ ω
  digits_small : ∀ i, w (y i) ≤ ω
  coord : ∀ i, Deg w (v i) (Q i)
  rem : ∀ i, Deg w rs (r i)
  quot : ∀ i, Deg w qs (q i)

variable [Fact p.Prime]

def FixedTable (Q : Six → MvPolynomial σ ℤ) (r q : Grid L J → MvPolynomial σ ℤ)
    (x θ : σ) (B n z b Bx Bθ : ℕ) (u : σ → W p (m+1) K) : Prop :=
  ∀ i, eval (point u) (divPower K Q b) * eval (point u) (binomTable K B Bx Bθ x θ i) =
    eval (point u) (liftPoly K (r i)) +
      eval (point u) (leadingTerm Q (scaledT K B n) z) * eval (point u) (liftPoly K (q i))

theorem fixed_identity [CharP K p] {dx dy : ℝ} {hz : z ≤ k}
    {κ : Bool → W p (m+1) K} {t : K[X]} {S : Indices m}
    {g : FixedIndex k S → WP Bool (m+1) K} {M : FixedIndex k S → WP Six (m+1) K}
    {R : ShortIndex k z S → WP Bool (m+1) K} {V : MvPolynomial Bool K}
    (h : FixedSystem b C₀ W₀ D e n l dx dy hz κ t S g M R V)
    (Q : Six → MvPolynomial σ ℤ) :
    project p m (leadingTerm Q t z + xySub Q V) =
      ∑ i, pull p (xy Q) (R i) * pull p (xy Q) (g (embed hz i)) := by
  rw [leadingTerm, ← map_add, ← pull_two_bases, h.relation, map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_mul ..

theorem fixed_reach {α : Type} {dx dy : ℝ} {hz : z ≤ k}
    {κ : Bool → W p (m+1) K} {t : K[X]} {S : Indices m}
    {g : FixedIndex k S → WP Bool (m+1) K} {M : FixedIndex k S → WP Six (m+1) K}
    {R : ShortIndex k z S → WP Bool (m+1) K} {V : MvPolynomial Bool K}
    (h : FixedSystem b C₀ W₀ D e n l dx dy hz κ t S g M R V)
    {Q : Six → MvPolynomial σ ℤ} {x₀ y₀ B b₀ : ℕ}
    {T : α → σ → W p (m+1) K} {δ : α → ℤ}
    (hT : ∀ a, readAt Q (T a) = target p m K x₀ y₀ k l b₀ B (δ a))
    (hx : 3*k+1 ≤ x₀) (hδ : ∀ a, -(k:ℤ) ≤ δ a ∧ δ a ≤ k) :
    ∀ a b i, waeval (T a) (pull p (xy Q) (g (embed hz i))) ≠ 0 →
        ∃ j, waeval (T b) (pull p (xy Q) (g j)) ≠ 0 := by
  simp_rw [pull_six_eval]
  refine h.reach (fun a => readAt Q (T a)) δ x₀ y₀ hδ ?_ ?_
  · intro a
    rw [hT, target_X (hδ a).1 (by omega)]
  · intro a
    rw [hT, target_Y]

end Consecutive.Detect
end
end
end FileDetectFixedCode

-- Runs.DetectFixedPair
section FileDetectFixedPair
section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Elim Five Six
open scoped Polynomial

variable {α σ K : Type} [Field K] [Fintype K] [Fintype α] [DecidableEq σ]
  {p m k l z b C₀ W₀ D e n L J : ℕ} [Fact p.Prime] [CharP K p]
  {x₀ y₀ B b₀ Bx Bθ ny : ℕ} {x θ : σ} {y : Fin ny → σ}
  {Q : Six → MvPolynomial σ ℤ} {r q : Grid L J → MvPolynomial σ ℤ}
  {v : Six → ℝ} {w : σ → ℝ} {ω rs qs dx dy : ℝ}
  {Z : Set (σ → W p (m+1) K)} {T : α → σ → W p (m+1) K}
  {δ : α → ℤ} {κ : Bool → W p (m+1) K}

set_option maxHeartbeats 1400000 in
theorem FixedCode.pair (c : FixedCode Q r q x θ y v w ω rs qs)
    {hz : z ≤ k} {S : Indices m}
    {g : FixedIndex k S → WP Bool (m+1) K} {M : FixedIndex k S → WP Six (m+1) K}
    {R : ShortIndex k z S → WP Bool (m+1) K} {V : MvPolynomial Bool K}
    (h : FixedSystem b C₀ W₀ D e n l dx dy hz κ (scaledT K B n) S g M R V)
    (hx : 3*k+1 ≤ x₀) (hy : 0 < y₀) (hB : 0 < B) (hn : 0 < n)
    (hp : x₀+k+n < p) (hpy : y₀ < p) (hpB : B < p) (hpL : L*Bx < p)
    (hL : n+k+z*D+D < (L+1)*Bx) (hJ : (z+z)*(ny-1) < (J+1)*Bθ)
    (hcard : Fintype.card α < Fintype.card K)
    (hδ : ∀ a, -(k:ℤ) ≤ δ a ∧ δ a ≤ k)
    (hT : ∀ a, readAt Q (T a) = target p m K x₀ y₀ k l b₀ B (δ a))
    (hZ : ∀ a, T a ∈ Z)
    (hnorm : ∀ u ∈ Z, Normalized (inner k) (positive l) κ (readAt Q u))
    (htable : ∀ u ∈ Z, FixedTable Q r q x θ B n z b Bx Bθ u) :
    let j := denExp m W₀ * v unit
    let d := b*dWt v
    let t := leadingCost v n z
    let res := residualCost (w x) (w θ) ω Bx Bθ z e
    ∃ F G, Pair w Z T (fixedFactor K Q B n z b)
      (leftCost j d t (errorCost v k n z) (res+rs) (inputCost v dx dy))
      (rightCost j d t (res+qs) (contactCost v dx dy k l m W₀))
      (leftCost 0 0 0 0 e C₀) (rightCost 0 0 0 e W₀) F G := by
  have hBK : (B : K) ≠ 0 := nonzero_dvd_factorial K (Nat.dvd_factorial hB le_rfl) hpB
  have htarget (a : α) := fixed_nonvanishing (hT a) (hδ a).2 hx hy hB hn hp hpy hpB
    (denExp m W₀) b z
  have hdec (i : ShortIndex k z S) := decomp_binom (B':=Bθ)
    (h.multipliers i) c.hx c.hy c.diff c.digits_ne c.w_nonneg c.ω_nonneg c.digits_small
    hBK hpL hL hJ
  have hd := (lift_deg (K:=K) (c.coord (five common))).pow b
  have hu := (lift_deg (K:=K) (c.coord unit)).pow (denExp m W₀)
  have ht := leading_degree z c.coord c.v_nonneg
    (scaledT_natDegree (n:=n) hBK (by omega : n < p)).le
  have he := xySub_deg (K:=K) c.coord
    (h.error (fun i => v (five (Five.coord i))) (fun i => c.v_nonneg _))
  exact projected_pair (p := p) (m := m) (J := unitPower K Q (denExp m W₀))
    (d := divPower K Q b) (t := leadingTerm Q (scaledT K B n) z) (V := xySub Q V)
    (f := fun i => pull p (xy Q) (g i)) (L := fun i => pull p Q (M i))
    (R := fun i => pull p (xy Q) (R i)) (embed hz) T hZ (fun a => (htarget a).1) (fun a => (htarget a).2)
    hcard (fixed_reach h hT hx hδ) (fixed_identity h Q)
    (fun u hU i => fixed_contact (h.contact i) (hnorm u hU))
    (r:=fun i => liftPoly K (r i)) (q:=fun i => liftPoly K (q i)) htable
    hdec hu hd ht he
    (fun i => input_bounds (h.inputs i) c.coord c.v_nonneg)
    (fun i => contact_bounds (h.contact i) c.coord c.v_nonneg)
    (fun i => lift_deg (c.rem i)) (fun i => lift_deg (c.quot i))

end Consecutive.Detect
end
end
end FileDetectFixedPair
