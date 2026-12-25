import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1
import Conjectures.Bsd.ClosureVmarkDetpRayProfile
import Conjectures.Bsd.ClosureVmarkAxesClosed
import Conjectures.Bsd.ClosureVmarkRayMarklex

noncomputable section
open Conjectures.Bsd
open SeedC03 SeedC03.Sheet SeedC04 SeedC03.HeckeWeil.AR

namespace A6Assembly

variable {C : Sheet} [C.Length] {J : Type} {W : WallRep C J} {s : Finset ℕ} {c : ℝ}

/-- Regular from the proved detP profile and axes_closed. -/
theorem regular_of_isRat (h : W.IsRat s c) :
    W.Regular (WallDom.rat s) (Length.loc C) where
  isLocal _ _ := trivial
  shape {A v} hA hv := Or.inl (by
    obtain ⟨a, K, hK, hK'⟩ :=
      Conjectures.Bsd.ClosureVmarkDetpRayProfile hv
    have hclosed : (WallDom.rat s).Closed :=
      Conjectures.Bsd.ClosureVmarkAxesClosed s false
    have hrk : ∀ t : ℝ, (WallDom.rat s).Scalar t →
        (W.X (A + t • v.sq)).rk = (c * K) * max (a + t) 0 := by
      intro t ht
      rw [h.rk (hclosed.step' hA hv ht), hK' t]; ring
    have hslope : 0 ≤ c * K := by
      obtain ⟨n, hn⟩ := exists_nat_gt (-a)
      have ht : (WallDom.rat s).Scalar (n : ℝ) := hclosed.rat (RatReal.natCast n)
      have hpos : 0 < max (a + (n : ℝ)) 0 := lt_max_of_lt_left (by linarith)
      refine nonneg_of_mul_nonneg_left ?_ hpos
      rw [← hrk (n : ℝ) ht]
      exact Cut.len_nonneg _
    exact ⟨a, c * K, hslope, fun t ht => hrk t ht⟩)

end A6Assembly
end

theorem Conjectures.Bsd.ClosureVmarkWalldetMarklexV2 : (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] {J : Type} [Nontrivial J] {W : Conjectures.Bsd.SeedC04.WallRep C J} {s : Finset ℕ} {c : ℝ}, W.IsRat s c → ∀ {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] {m : Conjectures.Bsd.TowerUnified.MarkMap T C}, Conjectures.Bsd.TowerUnified.MarkLaws W (Conjectures.Bsd.SeedC04.WallDom.rat s) (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid m → Conjectures.Bsd.TowerUnified.MarkCover W (Conjectures.Bsd.SeedC04.WallDom.rat s) (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid m → (Conjectures.Bsd.SeedC04.WallDom.axes s false).MarkClosed (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid → (Conjectures.Bsd.SeedC04.WallDom.axes s false).MarkSteps (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid → ∀ {A H : Conjectures.Bsd.SeedC03.HMat ℕ} {x y : T.A}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid H → H.Step → Conjectures.Bsd.TowerUnified.towerPencil T H x y → ((m H A x).pair (m H A y)).Mono ∧ Conjectures.Bsd.SeedC03.Sheet.Exact ((m H A x).pair (m H A y)) ((-m H (A + H) y).copair (m H (A + H) x))) := by
  intro C _ _ J _ W s c h T _ m ml mc pc ps A H x y hA hH hS pen
  exact Conjectures.Bsd.ClosureVmarkRayMarklex
    (A6Assembly.regular_of_isRat h)
    (Conjectures.Bsd.ClosureVmarkAxesClosed s false)
    h.laws h.cover pc ps ml mc hA hH hS pen
