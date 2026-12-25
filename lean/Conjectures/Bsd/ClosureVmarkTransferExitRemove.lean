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

private lemma transport : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)} {s t : Finset ℕ} {B : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ t → (Conjectures.Bsd.SeedC04.WallDom.rat (t \ s)).Valid B → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked q t m → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked (q.shift B) s (fun H A u => m H (B + A) u)) := by
  intro T W _ P _ _ E q m s t B st bv h
  have shift {A} (ha : (rat s).Valid A) : (rat t).Valid (B+A) :=
    validSum (validLarge Finset.sdiff_subset bv) (validLarge st ha)
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro A H u a b e
    simpa only [PacketRF.shift, WallRep.shift, add_assoc] using
      h.laws.on (shift a) (validLarge st b) e
  · intro A a
    exact h.laws.one (shift a)
  · intro A H u v a b e f
    exact h.laws.add (shift a) (validLarge st b) e f
  · intro A H K u v a b c e f
    simpa only [add_assoc] using h.laws.mul (shift a) (validLarge st b) (validLarge st c) e f
  · intro A H u p a b e hp
    have step : (rat t).Step p :=
      ⟨⟨fun _ _ z => st (hp.ray.1 z),hp.ray.2⟩,hp.scalar,hp.nonneg⟩
    simpa only [PacketRF.shift, WallRep.shift, add_assoc] using
      h.laws.comm (shift a) (validLarge st b) e step
  · intro A H u v a b e g ne
    simpa only [PacketRF.shift, WallRep.shift,add_assoc] using
      h.cover (shift a) (validLarge st b) e g ne
  · intro A a c
    exact h.linear (shift a) c
  · intro A H f v a b e row _ D w g u
    have vt : Conjectures.Bsd.RadcomMegaC04C06.PacketRow t v := by
      cases row with
      | axis hi => exact .axis (st hi)
      | pair hi hj ne z => exact .pair (st hi) (st hj) ne z
    simpa only [PacketRF.shift,add_assoc] using
      h.map_cut (shift a) (validLarge st b) e vt trivial D w g u

theorem Conjectures.Bsd.ClosureVmarkTransferExitRemove : ((∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {s t : Finset ℕ} {K : ℝ}, s ⊆ t → Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q t 1 K → ∃ B : Conjectures.Bsd.SeedC03.HMat ℕ, (Conjectures.Bsd.SeedC04.WallDom.rat (t \ s)).Valid B ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull (q.shift B) s 1 K) → (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)} {s t : Finset ℕ} {K : ℝ}, s ⊆ t → Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q t 1 K → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked q t m → ∃ (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q' s 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked q' s m')) := by
  intro h T W _ P _ _ E q m s t K st full mark
  obtain ⟨B, valid, b⟩ := h (T := T) st full
  exact ⟨q.shift B, fun H A u => m H (B + A) u, b, transport st valid mark⟩
