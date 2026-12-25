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

private lemma rowLarge {s t : Finset ℕ} (st : s ⊆ t) {v}
    (row : Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v) :
    Conjectures.Bsd.RadcomMegaC04C06.PacketRow t v := by
  cases row with
  | axis hi => exact .axis (st hi)
  | pair hi hj ne z => exact .pair (st hi) (st hj) ne z

private lemma stepLarge {s t : Finset ℕ} (st : s ⊆ t) {p : Wall ℤ}
    (hp : (rat s).Step p) : (rat t).Step p :=
  ⟨⟨fun _ _ z => st (hp.ray.1 z),hp.ray.2⟩,hp.scalar,hp.nonneg⟩

theorem Conjectures.Bsd.ClosureVmarkTransferFullPadCore : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {s t : Finset ℕ} {K : ℝ} {B : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ t → (Conjectures.Bsd.SeedC04.WallDom.rat (t \ s)).Valid B → Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q t 1 K → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ} {v : Conjectures.Bsd.SeedC03.QRow ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v → ∀ (Bx : Conjectures.Bsd.SeedC04.Box) (w : ℝ) (g : Conjectures.Bsd.RadcomC06Faithful.curveDyadic E) (b : ℝ), (q.shift B).cut A Bx w v g b ≤ (Conjectures.Bsd.RadcomMegaC04C06.pktGS (q.shift B) A Bx w).full) ∧ (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ} {v : Conjectures.Bsd.SeedC03.QRow ℕ} {p : Conjectures.Bsd.SeedC04.Wall ℤ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → (Conjectures.Bsd.SeedC04.WallDom.rat s).Step p → Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v → ∀ (Bx : Conjectures.Bsd.SeedC04.Box) (w : ℝ) (g : Conjectures.Bsd.RadcomC06Faithful.curveDyadic E) (b : ℝ), ((Conjectures.Bsd.RadcomMegaC04C06.pktGv W P (Conjectures.Bsd.SeedC04.SlotV.slot Bx w)).arr ((q.shift B).d p A)).map ((q.shift B).cut A Bx w v g b) ≤ (q.shift B).cut (A + p.wt) Bx w v g b) ∧ (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ} {v : Conjectures.Bsd.SeedC03.QRow ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v → Conjectures.Bsd.RadcomMegaC04C06.RFPacketRat (Conjectures.Bsd.RadcomMegaC04C06.pktRf (q.shift B) A) (Conjectures.Bsd.RadcomMegaC04C06.pktPacket (q.shift B) A v))) := by
  intro _T W _ P _ _ E q s t K B st bv h
  have shift {A} (ha : (rat s).Valid A) : (rat t).Valid (B+A) :=
    validSum (validLarge Finset.sdiff_subset bv) (validLarge st ha)
  refine ⟨?_,?_,?_⟩
  · intro A v a r
    exact h.le (shift a) (rowLarge st r)
  · intro A v p a hp r D w g b
    simpa only [PacketRF.shift, WallRep.shift, add_assoc] using
      h.map_wall (shift a) (stepLarge st hp) (rowLarge st r) D w g b
  · intro A v a r
    exact h.reg (shift a) (rowLarge st r)
