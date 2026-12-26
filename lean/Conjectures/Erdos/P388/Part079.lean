import Conjectures.Erdos.P388.Part057
import Conjectures.Erdos.P388.Part076
import Conjectures.Erdos.P388.Part077
import Conjectures.Erdos.P388.Part078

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

-- Runs.ProjMovingLabels
section FileProjMovingLabels
section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.WittGrid
open Five

variable {σ α : Type} {K : Type} [Field K] {p m b k l B B' L J : ℕ}

def coords (Q : Five → MvPolynomial σ ℤ) (i : Bool) := Q (coord i)

def substitute (Q : Five → MvPolynomial σ ℤ) :
    MvPolynomial Bool K →ₐ[K] MvPolynomial σ K :=
  aeval (fun i => liftPoly K (coords Q i))

def monomialTable (B B' : ℕ) (x y : σ) (i : Fin (L+1) × Fin (J+1)) :
    MvPolynomial σ K :=
  X x ^ (i.1.val * B) * X y ^ (i.2.val * B')

structure MovingLabels (k l b B B' : ℕ) (x y : σ) (Q : Five → MvPolynomial σ ℤ)
    (F : MvPolynomial Bool K) (r q : Fin (L+1) × Fin (J+1) → MvPolynomial σ K)
    [Fact p.Prime] (Z : Set (σ → W p (m+1) K)) (T : α → σ → W p (m+1) K) : Prop where
  mem : ∀ a, T a ∈ Z
  hit : ∀ a, eval (Detect.point (T a)) (liftPoly K (Q common) ^ b * substitute Q F) ≠ 0
  productX : ∀ z ∈ Z, block (inner k) (readAt Q z (coord false)) =
    readAt Q z common * readAt Q z (aux false)
  productY : ∀ z ∈ Z, block (inner l) (readAt Q z (coord true)) =
    readAt Q z common * readAt Q z (aux true)
  table : ∀ z ∈ Z, ∀ i : Fin (L+1) × Fin (J+1),
    eval (Detect.point z) (liftPoly K (Q common) ^ b) *
      eval (Detect.point z) (monomialTable B B' x y i) =
    eval (Detect.point z) (r i) + eval (Detect.point z) (substitute Q F) *
      eval (Detect.point z) (q i)
  shifts : ∃ (δ : α → Bool → ℤ) (z : Bool → W p (m+1) K),
    (∀ a, |δ a false| ≤ (k:ℤ) ∧ |δ a true| ≤ (l:ℤ)) ∧
    ∀ a i, readAt Q (T a) (coord i) = z i + δ a i

structure MovingWeights [DecidableEq σ] (x y : σ) (Q : Five → MvPolynomial σ ℤ)
    (r q : Fin (L+1) × Fin (J+1) → MvPolynomial σ K) (w : σ → ℝ) (v : Five → ℝ)
    (rx ry cr cq : ℝ) (nx ny : ℕ) : Prop where
  distinct : x ≠ y
  w_nonneg : ∀ i, 0 ≤ w i
  v_nonneg : ∀ i, 0 ≤ v i
  code : ∀ i, Deg w (v i) (Q i)
  axes : AxisCosts (coords Q) x y rx ry nx ny
  remainder : ∀ i, Deg w cr (r i)
  quotient : ∀ i, Deg w cq (q i)

def movingInputCost (v : Five → ℝ) (dx dy : ℝ) :=
  dx * v (coord false) + dy * v (coord true)

def movingContactCost (k l W₀ : ℕ) (v : Five → ℝ) (dx dy : ℝ) :=
  (dx+2*W₀*(outer k).card) * v (coord false) + (dy+2*W₀*(outer l).card) *
    v (coord true) + W₀ * (v common + v (aux false) + v (aux true))

def movingSplitCost (B B' e : ℕ) (w : σ → ℝ) (x y : σ) :=
  B*w x + B'*w y + e*max (w x) (w y)

end Consecutive.Detect
end
end
end FileProjMovingLabels

-- Runs.ProjMovingPull
section FileProjMovingPull
section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.WittGrid
open Five

variable {σ α ι K : Type} [Field K] [Fintype ι] {p m b k l B B' L J W₀ C₀ e : ℕ}
  [Fact p.Prime] {o : ι → Bool → ℤ} {h : bounded k l o}
  {x y : σ} {Q : Five → MvPolynomial σ ℤ} {F V : MvPolynomial Bool K}
  {r q : Fin (L+1) × Fin (J+1) → MvPolynomial σ K}
  {Z : Set (σ → W p (m+1) K)} {T : α → σ → W p (m+1) K}
  {S : Indices m} {g : MovingIndex k l S → WP Bool (m+1) K}
  {H : MovingIndex k l S → WP Five (m+1) K} {R : ι × ↥S → WP Bool (m+1) K}
  {dx dy rx ry : ℝ}

theorem pull_onFive (Q : Five → MvPolynomial σ ℤ) (f : WP Bool (m+1) K) :
    pull p Q (onFive p f) = pull p (coords Q) f := by
  rw [onFive, algHom_waeval]
  exact waeval_congr (fun i => by simp [pull, coords]) _

theorem moving_pull_reach (hM : MovingSystem (p:=p) b C₀ W₀ e dx dy rx ry h F V S g H R)
    (hZ : MovingLabels k l b B B' x y Q F r q Z T)
    (a a' : α) (i : ι × ↥S)
    (hi : waeval (T a) (pull p (coords Q) (g (movingEmbed h i))) ≠ 0) :
    ∃ j, waeval (T a') (pull p (coords Q) (g j)) ≠ 0 := by
  obtain ⟨δ,z,hδ,hz⟩ := hZ.shifts
  rw [← pull_onFive, pull_eval] at hi
  obtain ⟨j,hj⟩ := hM.reach (fun a => readAt Q (T a)) δ z hδ hz a a' i hi
  refine ⟨j, ?_⟩
  rw [← pull_onFive, pull_eval]
  exact hj

variable [CharP K p]

theorem moving_pull_jet (hM : MovingSystem (p:=p) b C₀ W₀ e dx dy rx ry h F V S g H R)
    (hZ : MovingLabels k l b B B' x y Q F r q Z T)
    (z) (hz : z ∈ Z) (i : MovingIndex k l S) :
    Jet z ((p : ℝ)^m/2) (project p m (1 : MvPolynomial σ K) * pull p (coords Q) (g i))
      (project p m (liftPoly K (Q common) ^ b) * pull p Q (H i)) := by
  have hj := (hM.contact i).jet (readAt Q z) (hZ.productX z hz) (hZ.productY z hz)
  have h' := pull_jet (Q:=Q) hj
  change Jet z _ (pull p Q (onFive p (g i)))
    (pull p Q (X (common,0)^(b*p^m) * H i)) at h'
  rw [pull_onFive, map_mul, pull_base_power] at h'
  rw [map_one, one_mul]
  exact h'.mono (half_le_self (pow_nonneg (Nat.cast_nonneg _) _))

theorem moving_pull_relation (hM : MovingSystem (p:=p) b C₀ W₀ e dx dy rx ry h F V S g H R)
    (Q : Five → MvPolynomial σ ℤ) :
    project p m (substitute Q F + substitute Q V) =
      ∑ i, pull p (coords Q) (R i) * pull p (coords Q) (g (movingEmbed h i)) := by
  have h' := congrArg (pull p (coords Q)) hM.relation
  change pull p (coords Q) (project p m (F+V)) = _ at h'
  rw [pull_project, map_add, map_sum] at h'
  simpa only [substitute,map_mul] using h'

variable [DecidableEq σ] {w : σ → ℝ} {v : Five → ℝ} {cr cq : ℝ} {nx ny : ℕ}

theorem moving_input_cost (hM : MovingSystem (p:=p) b C₀ W₀ e dx dy rx ry h F V S g H R)
    (hW : MovingWeights x y Q r q w v rx ry cr cq nx ny)
    (i : MovingIndex k l S) :
    WPBound p w (movingInputCost v dx dy * (p:ℝ)^m) (C₀ * (p:ℝ)^m)
      (pull p (coords Q) (g i)) :=
  ⟨pull_two (hM.inputs i) (hW.v_nonneg (coord false)) (hW.v_nonneg (coord true))
      (hW.code (coord false)) (hW.code (coord true)), pull_energy _ (hM.inputs i).en⟩

theorem moving_contact_cost (hM : MovingSystem (p:=p) b C₀ W₀ e dx dy rx ry h F V S g H R)
    (hW : MovingWeights x y Q r q w v rx ry cr cq nx ny)
    (i : MovingIndex k l S) :
    WPBound p w (movingContactCost k l W₀ v dx dy * (p:ℝ)^m) (W₀ * (p:ℝ)^m)
      (pull p Q (H i)) :=
  ⟨pull_degree ((hM.contact i).deg v hW.v_nonneg) hW.code,
    pull_energy _ (hM.contact i).en⟩

theorem moving_multiplier_cost (hM : MovingSystem (p:=p) b C₀ W₀ e dx dy rx ry h F V S g H R)
    (hW : MovingWeights x y Q r q w v rx ry cr cq nx ny)
    (hL : nx < (L+1)*B) (hJ : ny < (J+1)*B') (i : ι × ↥S) :
    Decomp p w (movingSplitCost B B' e w x y * (p:ℝ)^m) (e * (p:ℝ)^m)
      (fun j : Fin (L+1) × Fin (J+1) =>
        project p m (monomialTable B B' x y j)) (pull p (coords Q) (R i)) :=
  decomp_axes (hM.multipliers i) hW.distinct hW.w_nonneg hW.axes hL hJ

end Consecutive.Detect
end
end
end FileProjMovingPull

-- Runs.ProjMovingPair
section FileProjMovingPair
section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.WittGrid
open Five

variable {σ α ι K : Type} [Field K] [Fintype ι] {p m b k l B B' L J W₀ C₀ e : ℕ}
  [Fact p.Prime] {o : ι → Bool → ℤ} {h : bounded k l o}
  {x y : σ} {Q : Five → MvPolynomial σ ℤ} {F V : MvPolynomial Bool K}
  {r q : Fin (L+1) × Fin (J+1) → MvPolynomial σ K}
  {Z : Set (σ → W p (m+1) K)} {T : α → σ → W p (m+1) K}
  {S : Indices m} {g : MovingIndex k l S → WP Bool (m+1) K}
  {H : MovingIndex k l S → WP Five (m+1) K} {R : ι × ↥S → WP Bool (m+1) K}
  {dx dy rx ry : ℝ}

variable [CharP K p] [Fintype α] [Fintype K] [DecidableEq σ]
  {w : σ → ℝ} {v : Five → ℝ} {cr cq ct cV : ℝ} {nx ny : ℕ}

set_option maxHeartbeats 1800000 in
theorem moving_pair (hM : MovingSystem (p:=p) b C₀ W₀ e dx dy rx ry h F V S g H R)
    (hZ : MovingLabels k l b B B' x y Q F r q Z T)
    (hW : MovingWeights x y Q r q w v rx ry cr cq nx ny)
    (hL : nx < (L+1)*B) (hJ : ny < (J+1)*B')
    (hcard : Fintype.card α < Fintype.card K)
    (ht : Deg w ct (substitute Q F)) (hv : Deg w cV (substitute Q V)) :
    ∃ a b' : WP σ (m+1) K,
      Pair w Z T (liftPoly K (Q common)^b * substitute Q F)
        (leftCost 0 (b*v common) ct cV (movingSplitCost B B' e w x y+cr) (movingInputCost v dx dy))
        (rightCost 0 (b*v common) ct (movingSplitCost B B' e w x y+cq) (movingContactCost k l W₀ v dx dy))
        (leftCost 0 0 0 0 e C₀) (rightCost 0 0 0 e W₀) a b' := by
  refine projected_pair (J := 1) (m := m) (p := p)
    (d := liftPoly K (Q common) ^ b) (t := substitute Q F) (V := substitute Q V)
    (f := fun i => pull p (coords Q) (g i)) (L := fun i => pull p Q (H i))
    (R := fun i => pull p (coords Q) (R i))
    (U := monomialTable B B' x y) (r := r) (q := q)
    (movingEmbed h) T hZ.mem (by simp) hZ.hit hcard
    (moving_pull_reach hM hZ) (moving_pull_relation hM Q) (moving_pull_jet hM hZ)
    hZ.table (moving_multiplier_cost hM hW hL hJ)
    (Deg.one le_rfl) ?_ ht hv (moving_input_cost hM hW)
    (moving_contact_cost hM hW) hW.remainder hW.quotient
  exact ((hW.code common).map (Int.castRingHom K)).pow b

end Consecutive.Detect
end
end
end FileProjMovingPair

-- Runs.ProjMovingSystem
section FileProjMovingSystem
section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.WittGrid
open Consecutive.Elim

variable {A k l U : ℕ} {K : Type} [Field K]

def lengths (U : ℕ) (ν : Direction A k l) : ℕ := U * ν.length

def movingLeading (A k l U : ℕ) : MvPolynomial Bool ℤ :=
  formProduct (A:=A) (k:=k) (l:=l) (lengths U)

def movingLeadingCost (A k l U : ℕ) (wx wy : ℝ) : ℝ :=
  ∑ ν : Direction A k l, (lengths U ν) * ν.cost wx wy

def coeffX (A U : ℕ) := (2*A+1)*(2*A+1)*U + (2*A*A+2*A) + A

def coeffY (A U : ℕ) := (2*A+1)*(2*A+1)*U + (2*A+1) + A

def charThreshold (A k l : ℕ) := 2*k*l + A*k + A*l + k + l + 1

theorem bounded_grid (k l : ℕ) : bounded k l (@gridShift k l) := by
  intro j
  obtain ⟨h1,h2⟩ := gridShift_bound j
  rw [abs_le, abs_le]
  omega

variable {p m b C₀ W₀ : ℕ} [Fact p.Prime] [CharP K p]
  {dx dy : ℝ} {f : WP Bool (m+1) K} {B : MvPolynomial Bool K}

theorem leading_system (hf : Packet p b C₀ W₀ (k*A) (l*A) A dx dy (outer k) (outer l) f B)
    (hA : 1 ≤ A) (hk : A < k) (hl : A < l) (hU : 2*A*A+A+1 ≤ U)
    (hchar : charThreshold A k l ≤ p) :
    ∃ V : MvPolynomial Bool K, ∃ S : Indices m, ∃ g H R,
      MovingSystem (p:=p) b C₀ W₀ A dx dy (↑(coeffX A U*k : ℕ)) (↑(coeffY A U*l : ℕ))
        (bounded_grid k l) (liftPoly K (movingLeading A k l U)) V S g H R ∧
      ∀ wx wy δ : ℝ, 0 ≤ wx → 0 ≤ wy → 0 ≤ δ → δ ≤ k*wx → δ ≤ l*wy →
        Deg (fun i : Bool => if i then wy else wx) (movingLeadingCost A k l U wx wy)
          (liftPoly K (movingLeading A k l U)) ∧
        Deg (fun i : Bool => if i then wy else wx) (movingLeadingCost A k l U wx wy - δ) V := by
  have hX := hf.projected.degX
  have hY := hf.projected.degY
  rw [mul_comm] at hX hY
  obtain ⟨P,Q,hP,hD,hQx,hQy,hd⟩ := Consecutive.Elim.general hA hk hl B hf.projected.ne
    hX hY (cast_fin_injective hchar)
  have hn (ν : Direction A k l) : (P ν).natDegree + ν.length ≤ lengths U ν := by
    have hu := Nat.mul_le_mul_right ν.length hU
    rw [add_mul,one_mul] at hu
    exact (Nat.add_le_add_right (hD ν) _).trans hu
  obtain ⟨V,S,R,hV,hS,hR,he⟩ := hf.projected.directions_div (r:=Direction.length)
    (Direction.form K) P (fun ν => tPolynomial K (lengths U ν)) Q gridShift hd
    hQx hQy hP (fun ν => tPolynomial_degree _ _) hn
  have hc (i) : TwoBounds p (↑(coeffX A U*k : ℕ)) (↑(coeffY A U*l : ℕ)) A (R i) := by
    refine (hR i).mono (Nat.cast_le.mpr ?_) (Nat.cast_le.mpr ?_) le_rfl
    · conv_rhs => rw [coeffX, add_mul _ A k, add_mul _ _ k, mul_comm A k]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Direction.degree_sum_X K U) _) _
    · conv_rhs => rw [coeffY, add_mul _ A l, add_mul _ _ l, mul_comm A l]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Direction.degree_sum_Y K U) _) _
  have he' : toBases p m (liftPoly K (movingLeading A k l U) + V) =
      ∑ i, R i * atShift p (gridShift i.1) (invDeriv p i.2.val f) := by
    rw [movingLeading, lift_formProduct]
    exact he
  obtain ⟨g,H,hm⟩ := hf.moving_system (bounded_grid k l) hS hc he'
  refine ⟨V,S,g,H,R,hm,?_⟩
  intro wx wy δ hx hy hd hδx hδy
  rw [movingLeading, lift_formProduct]
  exact hV _ (fun ν => ν.cost wx wy) δ (fun ν => ν.cost_nonneg hx hy)
    (fun ν => ν.form_deg K wx wy) hd (fun ν =>
      (ν.length_cost hx hy hδx (le_max_left _ _) hδy (le_max_right _ _)).1)

end Consecutive.Detect
end
end
end FileProjMovingSystem

-- Runs.ProjLeading
section FileProjLeading
section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.WittGrid
open Consecutive.Elim Five

variable {σ α K : Type} [Field K] [DecidableEq σ] [Fintype α] [Fintype K]
  {A k l U p m b C₀ W₀ B B' L J : ℕ} [Fact p.Prime] [CharP K p]
  {w : σ → ℝ} {v : Five → ℝ} {dx dy cr cq δ : ℝ}
  {x y : σ} {Q : Five → MvPolynomial σ ℤ}
  {r q : Fin (L+1) × Fin (J+1) → MvPolynomial σ K}
  {Z : Set (σ → W p (m+1) K)} {T : α → σ → W p (m+1) K}

def leadingLeft (A k l U b B B' : ℕ) (w : σ → ℝ) (v : Five → ℝ) (x y : σ)
    (dx dy cr δ : ℝ) :=
  let τ := movingLeadingCost A k l U (v (coord false)) (v (coord true))
  leftCost 0 (b*v common) τ (τ-δ) (movingSplitCost B B' A w x y+cr)
    (movingInputCost v dx dy)

def leadingRight (A k l U b W₀ B B' : ℕ) (w : σ → ℝ) (v : Five → ℝ) (x y : σ)
    (dx dy cq : ℝ) :=
  let τ := movingLeadingCost A k l U (v (coord false)) (v (coord true))
  rightCost 0 (b*v common) τ (movingSplitCost B B' A w x y+cq)
    (movingContactCost k l W₀ v dx dy)

theorem leading_pair {f : WP Bool (m+1) K} {P : MvPolynomial Bool K}
    (hf : Packet p b C₀ W₀ (k*A) (l*A) A dx dy (outer k) (outer l) f P)
    (hA : 1 ≤ A) (hk : A < k) (hl : A < l) (hU : 2*A*A+A+1 ≤ U)
    (hchar : charThreshold A k l ≤ p)
    (hZ : MovingLabels k l b B B' x y Q (liftPoly K (movingLeading A k l U)) r q Z T)
    (hW : MovingWeights x y Q r q w v (↑(coeffX A U*k : ℕ)) (↑(coeffY A U*l : ℕ))
      cr cq (coeffX A U*k) (coeffY A U*l))
    (hL : coeffX A U*k < (L+1)*B) (hJ : coeffY A U*l < (J+1)*B')
    (hcard : Fintype.card α < Fintype.card K)
    (hδ : 0 ≤ δ) (hx : δ ≤ k*v (coord false)) (hy : δ ≤ l*v (coord true)) :
    ∃ a b' : WP σ (m+1) K,
      Pair w Z T (liftPoly K (Q common)^b * substitute Q (liftPoly K (movingLeading A k l U)))
        (leadingLeft A k l U b B B' w v x y dx dy cr δ)
        (leadingRight A k l U b W₀ B B' w v x y dx dy cq)
        (leftCost 0 0 0 0 A C₀) (rightCost 0 0 0 A W₀) a b' := by
  obtain ⟨V,S,g,H,R,hM,hD⟩ := leading_system hf hA hk hl hU hchar
  obtain ⟨ht,hv⟩ := hD _ _ _ (hW.v_nonneg (coord false)) (hW.v_nonneg (coord true))
    hδ hx hy
  have he (j : Bool) : Deg w (if j then v (coord true) else v (coord false))
      (liftPoly K (coords Q j)) := by
    cases j
    · exact (hW.code _).map _
    · exact (hW.code _).map _
  exact moving_pair hM hZ hW hL hJ hcard (ht.aeval he) (hv.aeval he)

end Consecutive.Detect
end
end
end FileProjLeading

-- Runs.ProjBinom
section FileProjBinom
section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.WittGrid
open scoped Polynomial

variable {σ : Type*} {K : Type} [Field K]
  {p m L J B B' B₀ k l n : ℕ}
  {w : σ → ℝ} {x θ : σ} {e : ℝ}
  {f : WP Bool (m+1) K} {Q : Bool → MvPolynomial σ ℤ}

def binomTable (K : Type) [Field K] (B₀ B B' : ℕ) (x θ : σ)
    (i : Fin (L+1) × Fin (J+1)) : MvPolynomial σ K :=
  Polynomial.aeval (X x) (scaledN K B₀ (i.1.val * B)) * X θ ^ (i.2.val * B')

theorem project_binomTable (p m : ℕ) (i : Fin (L+1) × Fin (J+1)) :
    project p m (binomTable K B₀ B B' x θ i) =
      tables p m x θ (fun a => scaledN K B₀ (a.val*B)) (powerBlocks K B') i := by
  rw [← project_blockTable]
  simp [binomTable, blockTable, powerBlocks]

def binomEntry (B₀ B B' X₀ θ₀ : ℕ) (i : Fin (L+1) × Fin (J+1)) : ℕ :=
  (if i.1.val * B = 0 then 1 else B₀ * binom (X₀ - 1) (i.1.val * B)) * θ₀ ^ (i.2.val * B')

variable [Fact p.Prime] [CharP K p]

theorem eval_binomTable (B₀ B' : ℕ) (v : σ → K)
    {X₀ θ₀ : ℕ} (hx : 0 < X₀) (he : v x = X₀) (ht : v θ = θ₀)
    (hP : L * B < p) (i : Fin (L+1) × Fin (J+1)) :
    eval v (binomTable K B₀ B B' x θ i) = (binomEntry B₀ B B' X₀ θ₀ i : K) := by
  have hi := (Nat.mul_le_mul_right B (Nat.le_of_lt_succ i.1.isLt)).trans_lt hP
  have h (P : K[X]) : eval v (Polynomial.aeval (X x) P) = P.eval (v x) := by
    induction P using Polynomial.induction_on with
    | C a => simp [algebraMap_eq]
    | add f g hf hg => simp [hf,hg]
    | monomial n a => simp [algebraMap_eq]
  rw [binomTable, map_mul, h, he, map_pow, eval_X, ht, binomEntry]
  by_cases hz : i.1.val * B = 0
  · simp [hz]
  simp [hz, scaledN_eval K B₀ hx hi (Nat.pos_of_ne_zero hz)]

variable [DecidableEq σ]

theorem decomp_binom {z : Fin n → σ} {ω : ℝ}
    (hf : TwoBounds p k l e f)
    (hQx : Q false = X x) (hQy : Q true = digits θ z)
    (hθ : x ≠ θ) (hz : ∀ i, z i ≠ x ∧ z i ≠ θ)
    (hw : ∀ i, 0 ≤ w i) (hω : 0 ≤ ω) (hd : ∀ i, w (z i) ≤ ω)
    (hB : (B₀ : K) ≠ 0) (hP : L*B < p)
    (hL : k < (L+1)*B) (hJ : l*(n-1) < (J+1)*B') :
    Decomp p w ((B*w x + B'*w θ + l*ω + e*max (w x) (w θ)) * (p:ℝ)^m)
      (e * (p:ℝ)^m) (fun i : Fin (L+1) × Fin (J+1) =>
        project p m (binomTable K B₀ B B' x θ i))
      (pull p Q f) := by
  simp_rw [project_binomTable]
  exact decomp_digits hf hQx hQy hθ hz hw hω hd
    (fun i => scaledN_degree hB
      ((Nat.mul_le_mul_right B (Nat.le_of_lt_succ i.isLt)).trans_lt hP)) hL hJ

end Consecutive.Detect
end
end
end FileProjBinom
