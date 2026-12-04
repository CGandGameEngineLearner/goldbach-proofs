import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

/-!
Cut of L-square-packing-seventeen-lower-4661 (no unrestricted 17-square packing
of side 4.661 units in a 4.661 square).

The repository already proves the bridge for RATIONAL weighted sites
(Conjectures.SquarePacking.SeventeenWeightedBridge4661): a weighted covering
certificate forces failure. The open content is on the certificate side, so the
cut separates the two genuinely different objects:

* child 1: the certificate itself -- finitely many REAL sites with integer
  weights whose total is below 17 q while every admissible unit square meets
  weight at least q. This is a finite optimisation/search object.
* child 2: the bridge for REAL sites. The verified theorem only covers
  rational sites, so transferring the certificate from R to Q (density of the
  rationals, finitely many strict inequalities, so a small perturbation keeps
  every constraint) is a separate statement that must be established.

Neither premise implies the parent: child 1 alone gives no packing obstruction
without the real bridge, and child 2 alone has nothing to apply to.
-/

-- child 1 zh: 存在实坐标的加权覆盖证书：总权重小于 17q，且每个可允许的单位正方形至少覆盖权重 q。
-- child 1 en: There is a real-site weighted covering certificate whose total weight is below 17 q while every admissible unit square meets weight at least q.
-- child 2 zh: 实站点加权证书即可排除 17 个正方形装入边长 4.661 的正方形。
-- child 2 en: A real-site weighted certificate already rules out packing 17 squares into side 4.661.

theorem Conjectures.Cuts.Cut1c5507eecf60f79cf9d204e2
    (h₁ : ∃ (k : ℕ) (X Y : Fin k → ℝ) (w : Fin k → ℕ) (q : ℕ), 0 < q ∧ (∑ j : Fin k, w j) < 17 * q ∧ ∀ x y a b : ℝ, (a ^ 2 + b ^ 2 = 1 ∧ |a| + |b| ≤ 2*x ∧ |a| + |b| ≤ 2*((4661/1000:ℝ) - x) ∧ |a| + |b| ≤ 2*y ∧ |a| + |b| ≤ 2*((4661/1000:ℝ) - y)) → q ≤ ∑ j : Fin k, (if |a*((X j) - x) + b*((Y j) - y)| < 1/2 ∧ |(-b)*((X j) - x) + a*((Y j) - y)| < 1/2 then w j else 0))
    (h₂ : ∀ (k : ℕ) (X Y : Fin k → ℝ) (w : Fin k → ℕ) (q : ℕ), 0 < q →
      (∑ j : Fin k, w j) < 17 * q →
      (∀ x y a b : ℝ, (a ^ 2 + b ^ 2 = 1 ∧ |a| + |b| ≤ 2*x ∧ |a| + |b| ≤ 2*((4661/1000:ℝ) - x) ∧ |a| + |b| ≤ 2*y ∧ |a| + |b| ≤ 2*((4661/1000:ℝ) - y)) → q ≤ ∑ j : Fin k, (if |a*((X j) - x) + b*((Y j) - y)| < 1/2 ∧ |(-b)*((X j) - x) + a*((Y j) - y)| < 1/2 then w j else 0)) →
      (let inside := fun (x y a b X Y : ℝ) => |a*(X-x)+b*(Y-y)| < 1/2 ∧ |(-b)*(X-x)+a*(Y-y)| < 1/2; let fits := fun (n : ℕ) (s : ℝ) => 0 ≤ s ∧ ∃ x y a b : Fin n → ℝ, (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2*x i ∧ |a i| + |b i| ≤ 2*(s-x i) ∧ |a i| + |b i| ≤ 2*y i ∧ |a i| + |b i| ≤ 2*(s-y i)) ∧ (∀ i j, i ≠ j → ∀ X Y : ℝ, inside (x i) (y i) (a i) (b i) X Y → ¬ inside (x j) (y j) (a j) (b j) X Y); ¬ fits 17 (4661/1000))) :
    (let inside := fun (x y a b X Y : ℝ) => |a*(X-x)+b*(Y-y)| < 1/2 ∧ |(-b)*(X-x)+a*(Y-y)| < 1/2; let fits := fun (n : ℕ) (s : ℝ) => 0 ≤ s ∧ ∃ x y a b : Fin n → ℝ, (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2*x i ∧ |a i| + |b i| ≤ 2*(s-x i) ∧ |a i| + |b i| ≤ 2*y i ∧ |a i| + |b i| ≤ 2*(s-y i)) ∧ (∀ i j, i ≠ j → ∀ X Y : ℝ, inside (x i) (y i) (a i) (b i) X Y → ¬ inside (x j) (y j) (a j) (b j) X Y); ¬ fits 17 (4661/1000)) := by
  obtain ⟨k, X, Y, w, q, hq, hw, hc⟩ := h₁
  exact h₂ k X Y w q hq hw hc
