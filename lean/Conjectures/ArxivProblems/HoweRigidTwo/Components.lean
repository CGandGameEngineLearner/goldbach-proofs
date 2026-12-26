import Conjectures.ArxivProblems.HoweRigidTwo.Clean

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section NeighbourPhysical. -/
section
open scoped BigOperators Classical

namespace RigidTwo.NeighbourPhysical

abbrev V (d Q R : ℕ) := (ZMod d)ˣ × (ZMod Q)ˣ × (ZMod R)ˣ

private theorem projected_product {K : Type*} [CommMonoid K] {m : ℕ}
    (A : Finset ℕ) (u : ℕ → K) (y : K) (f : K →* ZMod m)
    (hu : ∀ p ∈ A, f (u p) = (p : ZMod m))
    (hHit : ∏ p ∈ A, u p = y) :
    f y = (((∏ p ∈ A, p) : ℕ) : ZMod m) := by
  rw [← hHit, map_prod, Nat.cast_prod]
  exact Finset.prod_congr rfl hu

theorem projections_of_hit {A : Finset ℕ} {d Q R : ℕ}
    (u : ℕ → V d Q R) (y : V d Q R)
    (hu : ∀ p ∈ A, (↑((u p).1) : ZMod d) = (p : ZMod d) ∧
      (↑((u p).2.1) : ZMod Q) = (p : ZMod Q) ∧
      (↑((u p).2.2) : ZMod R) = (p : ZMod R))
    (hHit : ∏ p ∈ A, u p = y) :
    (↑y.1 : ZMod d) = (((∏ p ∈ A, p) : ℕ) : ZMod d) ∧
    (↑y.2.1 : ZMod Q) = (((∏ p ∈ A, p) : ℕ) : ZMod Q) ∧
    (↑y.2.2 : ZMod R) = (((∏ p ∈ A, p) : ℕ) : ZMod R) := by
  let fd : V d Q R →* ZMod d :=
    (Units.coeHom (ZMod d)).comp (MonoidHom.fst _ _)
  let fQ : V d Q R →* ZMod Q :=
    ((Units.coeHom (ZMod Q)).comp (MonoidHom.fst _ _)).comp (MonoidHom.snd _ _)
  let fR : V d Q R →* ZMod R :=
    ((Units.coeHom (ZMod R)).comp (MonoidHom.snd _ _)).comp (MonoidHom.snd _ _)
  exact ⟨projected_product A u y fd (fun p hp => (hu p hp).1) hHit,
    projected_product A u y fQ (fun p hp => (hu p hp).2.1) hHit,
    projected_product A u y fR (fun p hp => (hu p hp).2.2) hHit⟩

end RigidTwo.NeighbourPhysical
end

/- Upstream section NeighbourTrial. -/
section
open scoped BigOperators Classical
namespace RigidTwo.NeighbourTrial

open NeighbourPhysical OldHit OldPower OldQuotient

def rough (d Q R : ℕ) : (ZMod R)ˣ →* V d Q R where
  toFun x := (1, 1, x)
  map_one' := rfl
  map_mul' x y := by simp

def paidIn (d Q R : ℕ) : (ZMod d)ˣ →* V d Q R where
  toFun x := (x, 1, 1)
  map_one' := rfl
  map_mul' x y := by simp

def labelIn (d Q R : ℕ) : (ZMod Q)ˣ →* V d Q R where
  toFun x := (1, x, 1)
  map_one' := rfl
  map_mul' x y := by simp

theorem decompose {d Q R : ℕ} (χ : AddChar (Additive (V d Q R)) ℂ) (x : V d Q R) :
    χ (Additive.ofMul x) =
      pull (paidIn d Q R) χ (Additive.ofMul x.1) *
      pull (labelIn d Q R) χ (Additive.ofMul x.2.1) *
      pull (rough d Q R) χ (Additive.ofMul x.2.2) := by
  have he : x = paidIn d Q R x.1 * labelIn d Q R x.2.1 * rough d Q R x.2.2 := by
    ext <;> simp [paidIn, labelIn, rough]
  calc
    _ = χ (Additive.ofMul (paidIn d Q R x.1) + Additive.ofMul (labelIn d Q R x.2.1) +
        Additive.ofMul (rough d Q R x.2.2)) :=
      congrArg (fun z => χ (Additive.ofMul z)) he
    _ = _ := by rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; rfl

end RigidTwo.NeighbourTrial
end

/- Upstream section NeighbourClass. -/
section
open scoped BigOperators Classical
namespace RigidTwo.NeighbourClass

open NeighbourPhysical NeighbourTrial
open OldPowerImage OldProjection OldQuotient

variable {d Q R : ℕ}

theorem pure_lift (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (r : ℕ → (ZMod R)ˣ) (K : Subgroup (ZMod Q)ˣ) (e : ℝ) (hp : pure B u v K e)
    (χ : AddChar (Additive (V d Q R)) ℂ) (hχ : pull (rough d Q R) χ = 1)
    (he : (∑ i ∈ B, ‖1 - χ (Additive.ofMul (u i, v i, r i))‖ ^ 2) ≤ e) :
    ∀ z ∈ {y : V d Q R | y.1 = 1 ∧ y.2.1 ∈ K}, χ (Additive.ofMul z) = 1 := by
  have hn := hp (pull (paidIn d Q R) χ) (pull (labelIn d Q R) χ) (by
    simp only [decompose χ, hχ, AddChar.one_apply, mul_one] at he
    exact he)
  intro z hz
  rw [decompose χ z, hχ, hn _ hz.2, hz.1]
  simp

end RigidTwo.NeighbourClass
end
