import Conjectures.Goldbach.BsdClosureExportTowerV2

/-! Private pure algebra source port. Original Hengbote/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
EC/Width/Pull.lean blob 1ccd901e2fc24c28fcba8f8273793546a3623f41.
Accepted TowerV2 b1adfcec8853505c1b6f2a82e0a8e2d41197d073. No HMat.pullL
in inspected accepted carrier, use actual matrix arithmetic instead.
NEED-PC1: not compiled; no Pic readiness or geometry claim. -/
namespace Dot3Private
open Conjectures.Bsd.SeedEcTower

theorem width_nsmul_pull {ι κ : Type} (W : HMat ι) (B : QMat ι κ) (n : ℕ) :
    (n • W).pull B = n • W.pull B := by
  rw [← Nat.cast_smul_eq_nsmul ℝ n W,
      ← Nat.cast_smul_eq_nsmul ℝ n (W.pull B)]
  apply HMat.ext
  simp only [HMat.mat_pull, HMat.mat_smul, QMat.mul_smul, QMat.smul_mul]

theorem width_pull_nsmul {ι κ : Type} (W : HMat ι) (B : QMat ι κ) (n : ℕ) :
    W.pull (n • B) = (n ^ 2) • W.pull B := by
  rw [← Nat.cast_smul_eq_nsmul ℝ n B,
      ← Nat.cast_smul_eq_nsmul ℝ (n ^ 2) (W.pull B)]
  apply HMat.ext
  simp only [HMat.mat_pull, HMat.mat_smul, QMat.adj_smul,
    QMat.mul_smul, QMat.smul_mul, smul_smul, Nat.cast_pow, pow_two, Nat.cast_mul]
end Dot3Private
