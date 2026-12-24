import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3
import Conjectures.Bsd.ClosureP15RfCrossV2

theorem Conjectures.Bsd.ClosureP15RfCrossTotal : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here] {F : W.C.Map V.C} [F.Total] {z : ℝ} (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z) {P : Conjectures.Bsd.SeedC04.GoodSet} {Y : W.C.RF} {p : Nat.Primes} {d : ℝ} {B A : Conjectures.Bsd.SeedC04.Box} (h : Y.WeakRF P) (hp : p ∈ P) (hd : 0 ≤ d) (x : Conjectures.Bsd.SeedC04.Box.Cross p d B A) (w : ℝ), (F.table Y).cross p d B A w = F.arr (Y.cross p d B A w)) := by
  intro W V _ _ F _ z H P Y p d B A h hp hd x w
  exact Conjectures.Bsd.ClosureP15RfCrossV2 H h hp hd x w
