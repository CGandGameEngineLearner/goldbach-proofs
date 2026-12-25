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

theorem Conjectures.Bsd.ClosureVmarkTransferWallIsrat : (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] {J : Type} {W : Conjectures.Bsd.SeedC04.WallRep C J} {s t : Finset ℕ} {B : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ t → (Conjectures.Bsd.SeedC04.WallDom.rat (t \ s)).Valid B → W.IsRat t 1 → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → ((B + A).restr t).detP = (B.restr (t \ s)).detP * (A.restr s).detP) → (W.shift B).IsRat s ((B.restr (t \ s)).detP)) := by
  intro C _ J W s t B st bv h det
  have shift {A} (ha : (rat s).Valid A) : (rat t).Valid (B+A) :=
    validSum (validLarge Finset.sdiff_subset bv) (validLarge st ha)
  have step {p : Wall J} (hp : (rat s).Step p) : (rat t).Step p :=
    ⟨⟨fun _ _ z => st (hp.ray.1 z),hp.ray.2⟩,hp.scalar,hp.nonneg⟩
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro A p a b
    simpa only [WallRep.shift, add_assoc] using h.laws.on (shift a) (step b)
  · intro A p a b z
    exact h.laws.zero (shift a) (step b) z
  · intro A p q a b c e
    simpa only [WallRep.shift, add_assoc] using h.laws.add (shift a) (step b) (step c) e
  · intro A p q a b c
    simpa only [WallRep.shift, add_assoc] using h.laws.comm (shift a) (step b) (step c)
  · intro A p q a b c e f
    simpa only [WallRep.shift, add_assoc] using h.cover (shift a) (step b) (step c) e f
  · intro A ha
    exact (h.rk (shift ha)).trans ((one_mul _).trans (det ha))
