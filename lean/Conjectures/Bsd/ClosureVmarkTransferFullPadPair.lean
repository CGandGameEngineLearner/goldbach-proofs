import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC04.WallDom
  Conjectures.Bsd.RadcomC06Faithful Conjectures.Bsd.RadcomMegaC04C06

private lemma validLarge {u v : Finset ℕ} (le : u ⊆ v) {A : Conjectures.Bsd.SeedC03.HMat ℕ}
    (h : (rat u).Valid A) : (rat v).Valid A :=
  ⟨⟨fun _ _ e => le (h.1.1 e),fun _ _ e => le (h.1.2 e)⟩,h.2⟩

private lemma validSum {u : Finset ℕ} {A B : Conjectures.Bsd.SeedC03.HMat ℕ}
    (a : (rat u).Valid A) (b : (rat u).Valid B) : (rat u).Valid (A+B) := by
  have hit (i j : ℕ) (e : (A+B).mat i j ≠ 0) : A.mat i j ≠ 0 ∨ B.mat i j ≠ 0 := by
    by_contra! z
    change A.mat i j+B.mat i j ≠ 0 at e
    simp [z.1,z.2] at e
  exact ⟨⟨fun i j e => (hit i j e).elim (fun h => a.1.1 h) (fun h => b.1.1 h),
    fun i j e => (hit i j e).elim (fun h => a.1.2 h) (fun h => b.1.2 h)⟩,
    fun i j => add_mem (a.2 i j) (b.2 i j)⟩


theorem Conjectures.Bsd.ClosureVmarkTransferFullPadPair : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {s t : Finset ℕ} {B : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ t → (Conjectures.Bsd.SeedC04.WallDom.rat (t \ s)).Valid B → Conjectures.Bsd.RadcomMegaC04C06.hmatDiagonal B → Conjectures.Bsd.RadcomMegaC04C06.PacketRFLaws q t 1 → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.PosDefOn s → (B + A).PosDefOn t) → ∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ} {i j : ℕ} {z : ℤ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.PosDefOn s → Conjectures.Bsd.RadcomMegaC04C06.hmatDiagonal A → i ∈ s → j ∈ s → i ≠ j → (z = 1 ∨ z = -1) → ∀ (Bx : Conjectures.Bsd.SeedC04.Box) (w : ℝ) (g g' : Conjectures.Bsd.RadcomC06Faithful.curveDyadic E) (b b' : ℝ), 0 ≤ b → 0 ≤ b' → (q.shift B).cut A Bx w (Conjectures.Bsd.SeedC03.QMat.unitRow i + z • Conjectures.Bsd.SeedC03.QMat.unitRow j) (g + z • g') (b + b') ≤ (q.shift B).cut A Bx w (Conjectures.Bsd.SeedC03.QMat.unitRow i) g b ⊔ (q.shift B).cut A Bx w (Conjectures.Bsd.SeedC03.QMat.unitRow j) g' b') := by
  intro W _ P _ E q s t B st bv db h pd A i j z av ap da hi hj ne hz D w g g' b b' hb hb'
  have val := validSum (validLarge (show t \ s ⊆ t from Finset.sdiff_subset) bv)
    (validLarge st av)
  have diag : hmatDiagonal (B+A) := by
    intro u v huv
    change B u v + A u v = 0
    rw [db huv, da huv, add_zero]
  exact h.pair val (pd av ap) diag (st hi) (st hj) ne hz D w g g' hb hb'
