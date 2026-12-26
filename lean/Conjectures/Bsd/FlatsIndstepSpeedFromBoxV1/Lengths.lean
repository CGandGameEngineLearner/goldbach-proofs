import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Paths

/-
Routing and pricing for the bit grid, Lengths.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Lengths.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Geometry of opposite-half splicing
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open scoped Classical

namespace Stage

variable {c : Scale} (s : Stage c)

def portsBits := s.layout.bits + 20 + s.src.GBits
def distanceBits := c.R * 10 + s.portsBits

lemma ports_pow : s.Q = 2 ^ s.portsBits := by
  rw [s.Q_eq, s.layout.binary, radixExtra, shield_eq, s.src.G_pow, ← pow_add, ← pow_add]
  rfl

lemma dist_pow : s.L = 2 ^ s.distanceBits := by
  rw [Stage.L, s.ports_pow, c.r_eq, ← pow_mul, ← pow_add]; rfl

lemma factor_log : s.layout.bits ≤ c.R0 := by
  have a := s.layout.factor_le
  rw [s.layout.binary, c.r0_eq] at a
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a

lemma Q_pos : 0 < s.Q := by rw [s.ports_pow]; positivity
lemma L_pos : 0 < s.L := by rw [s.dist_pow]; positivity

end Stage

namespace Splice

variable {c : Scale} {s : Stage c}

def dir (b : Bool) : ℝ := if b then 1 else -1

/-- Absolute owner coordinate on this axis -/
def X (l : Line s) : ℕ :=
  (2 * (l.1 l.2).2.val + 1) * s.layout.M

/-- Center placement -/
def center (a : s.Pos) : PointV3 c.k :=
  WithLp.toLp _ (fun i => dir (a i).1 * X (s := s) (a, i))

/-- Edge incidences where contact bits live on our oriented line -/
def edge (l : Line s) (j : Fin (s.Q + 1)) : PointV3 c.k :=
  WithLp.toLp _ (fun i => if i = l.2 then
    dir (other l).1 * (2 * j.val * (s.layout.M : ℝ)) else center l.1 i)

/-- A path segment visits this precise point relative to a catalyst cell -/
lemma edge_contact (a : s.Pos) (t : TipV3 c.k) (q : Fin s.Q) :
    edge (s := s) (across a t.2 q, t.2) (edgeIndex a t) =
      s.layout.contact t + center a := by
  ext i
  rcases t with ⟨b, k⟩
  by_cases h : i = k
  · subst i
    simp [edge, edgeIndex, other, side, across_eq, Layout.contact, poleV3, center, X, dir]
    cases b <;> cases (a k).1 <;> simp <;> ring
  · simp [edge, h, Layout.contact, poleV3, center, X, across]

lemma edge_center (l : Line s) : dist (edge l 0) (center l.1) = X l := by
  rw [dist_comm, dist_eq_norm]
  have g : center l.1 - edge l 0 = EuclideanSpace.single l.2
      (dir (side l) * X l) := by
    ext i
    by_cases h : i = l.2
    · subst i
      simp [center, edge, side]
    · simp [edge, h]
  rw [g]
  cases side l <;> simp [dir]

/-- Half-width of grid -/
def radius (s : Stage c) := 2 * s.Q * s.layout.M

lemma X_le (l : Line s) : X l ≤ radius s :=
  Nat.mul_le_mul_right _ (by omega)

lemma center_le (a : s.Pos) (i : Fin c.k) :
    |center a i| ≤ radius s := by
  change |dir (a i).1 * X (s := s) (a, i)| ≤ _
  simpa [show |dir (a i).1| = 1 by cases (a i).1 <;> simp [dir], abs_mul]
    using (Nat.cast_le (α := ℝ)).mpr (X_le (s := s) (a, i))

def slack (s : Stage c) := s.src.G / c.r

lemma slack_pow (s : Stage c) : slack s = 2 ^ (s.src.GBits - c.R) := by
  rw [slack, s.src.G_pow, c.r_eq]
  apply expDiv
  have := s.src.bands.g_min
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  omega

lemma radius_upper (s : Stage c) : radius s ≤ 2 ^ (1 + s.portsBits + c.R0) := by
  refine (Nat.mul_le_mul_left _ s.layout.M_le).trans ?_
  rw [s.ports_pow, c.r0_eq, pow_add, pow_add, pow_one]

lemma far_rad (s : Stage c) : 2 * radius s ≤ s.L := by
  refine (Nat.mul_le_mul_left _ (radius_upper s)).trans ?_
  rw [mul_comm, ← pow_succ, s.dist_pow]
  apply expLe
  unfold Stage.distanceBits
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  omega

lemma transverse (s : Stage c) : c.k * radius s ^ 2 ≤ s.L * slack s := by
  refine (Nat.mul_le_mul c.factor_k (Nat.pow_le_pow_left (radius_upper s) 2)).trans ?_
  rw [← pow_mul, ← pow_add, s.dist_pow, slack_pow, ← pow_add]
  apply expLe
  have := s.factor_log
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  unfold Stage.distanceBits Stage.portsBits
  omega

/-- From terminal to grid point. Charge axial distance plus small slack; the squared
transverse distance is controlled by terminal radius times slack. -/
lemma reach (t : TipV3 c.k) (p : PointV3 c.k) (x : ℕ) (hx : x ≤ radius s)
    (axis : p t.2 = dir t.1 * x)
    (off : ∀ i, i ≠ t.2 → |p i| ≤ radius s) :
    dist (s.terminal t) p ≤ s.L - (x : ℝ) + slack s := by
  have coord (i : Fin c.k) :
      dist (s.terminal t i) (p i) ^ 2 ≤
        (if i = t.2 then (s.L - (x : ℝ)) ^ 2 else 0) + (radius s : ℝ) ^ 2 := by
    split
    next eq =>
      subst i
      rw [axis]
      refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
      rcases t with ⟨b, _⟩
      cases b <;> simp [Real.dist_eq, Stage.terminal, poleV3, dir]
    next ne =>
      simpa [Stage.terminal, poleV3, ne] using
        pow_le_pow_left₀ (abs_nonneg _) (off i ne) 2
  have sq : dist (s.terminal t) p ^ 2 ≤
      (s.L - (x : ℝ)) ^ 2 + c.k * (radius s : ℝ) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    refine (Finset.sum_le_sum fun i _ => coord i).trans ?_
    simp [Finset.sum_add_distrib]
  have far : 2 * (x : ℝ) ≤ s.L := by
    exact_mod_cast (Nat.mul_le_mul_left 2 hx).trans (far_rad s)
  have budget : c.k * (radius s : ℝ) ^ 2 ≤ s.L * slack s := by
    exact_mod_cast transverse s
  nlinarith only [sq, far, budget, Nat.cast_nonneg (α := ℝ) x,
    Nat.cast_nonneg (α := ℝ) (slack s)]

lemma friend_bound (l : Line s) :
    dist (s.terminal (friend l)) (center l.1) ≤ s.L - (X l : ℝ) + slack s :=
  reach _ _ _ (X_le _) rfl (fun _ _ => center_le _ _)

lemma other_bound (l : Line s) :
    dist (s.terminal (other l)) (edge l (Fin.last s.Q)) ≤
      s.L - (radius s : ℝ) + slack s := by
  apply reach _ _ _ le_rfl
  · simp [edge, other, radius]
  · intro i hi
    change i ≠ l.2 at hi
    simpa [edge, hi] using center_le l.1 i

end Splice
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
