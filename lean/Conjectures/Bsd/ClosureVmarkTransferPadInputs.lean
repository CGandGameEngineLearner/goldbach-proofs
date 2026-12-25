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

theorem Conjectures.Bsd.ClosureVmarkTransferPadInputs : (∀ {s t : Finset ℕ}, s ⊆ t → (∀ {B A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat (t \ s)).Valid B → (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → (Conjectures.Bsd.SeedC04.WallDom.rat t).Valid (B + A)) ∧ (∀ {v : Conjectures.Bsd.SeedC03.QRow ℕ}, Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v → Conjectures.Bsd.RadcomMegaC04C06.PacketRow t v) ∧ (∀ {p : Conjectures.Bsd.SeedC04.Wall ℤ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Step p → (Conjectures.Bsd.SeedC04.WallDom.rat t).Step p) ∧ (∀ {B A : Conjectures.Bsd.SeedC03.HMat ℕ}, Conjectures.Bsd.RadcomMegaC04C06.hmatDiagonal B → Conjectures.Bsd.RadcomMegaC04C06.hmatDiagonal A → Conjectures.Bsd.RadcomMegaC04C06.hmatDiagonal (B + A))) := by
  intro s t st
  refine ⟨?_,?_,?_,?_⟩
  · intro B A b a
    exact validSum (validLarge Finset.sdiff_subset b) (validLarge st a)
  · intro v r
    exact rowLarge st r
  · intro p h
    exact stepLarge st h
  · intro B A b a i j ne
    change B i j + A i j = 0
    rw [b ne, a ne, add_zero]
