import Conjectures.ArxivProblems.HoweRigidTwo.Split
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.IntervalCases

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


/- Upstream section SieveLists. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.SieveCoset RigidTwo.SievePaid RigidTwo.SieveLift RigidTwo.SieveClass
open RigidTwo.NeighbourClass RigidTwo.NeighbourFullNeighbours RigidTwo.OldProjection
open RigidTwo.OldPowerImage RigidTwo.HitSieve

namespace RigidTwo.SieveLists

variable {S W T : Finset ℕ} {a b d Q A E z t Y L total : ℕ} {R : ℕ → ℕ}

set_option maxHeartbeats 550000 in
noncomputable def tags (T : Finset ℕ) (b d z A : ℕ) (H : Subgroup (ZMod Q)ˣ)
    (x : (ZMod Q)ˣ) := T.filter fun a => Allowed a b d z A H x

set_option maxHeartbeats 550000 in
def Lower (T : Finset ℕ) (d Q z E A L total Y : ℕ) : Prop :=
  ∀ b : ℕ, b.Coprime d → Residues b → safe d b →
  ∀ H : Subgroup (ZMod Q)ˣ, powers H E →
    H.index ≤ L^2 * Nat.card {y : (ZMod Q)ˣ // y^E = 1} →
    ∀ x : (ZMod Q)ˣ, (total : ℝ) + 2 * ((Y : ℝ) + 1) / z ≤ (tags T b d z A H x).card

theorem preliminary [NeZero d] (hS : Primes S) (hd : small ∣ d) (hc : d.Coprime (modulus S))
    (hE : 0 < E) (hp : ∀ p ∈ S, 2 ^ (p-1).factorization 2 ∣ E)
    (hT : ∀ a ∈ T, 13 < a ∧ a ≤ Y ∧ a ∉ W)
    (hz : 2 ≤ z) (hR : ∀ a ∈ T, R a = SieveSplit.rough (a^2-1) z)
    (h : Lower T d (modulus S) z E 1 L total Y)
    (K : Subgroup (ZMod (modulus S))ˣ)
    (hindex : (powerImage K E).index ≤ L^2 * Nat.card {y : (ZMod (modulus S))ˣ // y^E = 1})
    (g : oldGroup (ZMod d)ˣ K E)
    (u : ℕ → (ZMod d)ˣ) {J : Finset ℕ} (hu : ∀ i ∈ J, (u i : ZMod d) = i)
    (hr : ∀ i ∈ J, Residues i) (ho : Odd J.card) (hg : (∏ i ∈ J, u i) = g.1) :
    ∃ U ⊆ T, total ≤ U.card ∧ ∀ a ∈ U, Eligible W t a (R a) K E (g ^ oddPart E) := by
  obtain ⟨b,hb,hres,hs,he⟩ := SievePaid.lift hd u g.1 hu hr ho hg (oddPart_odd hE)
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (powerImage K E) (g ^ oddPart E).2
  have hh := power_image_odd hS hE hp K
  let V := tags T b d z 1 (powerImage K E) (-x)
  let B := SieveSquares.bad T z
  have hv : V ⊆ T := Finset.filter_subset _ _
  have hn := h b hb hres hs (powerImage K E) hh hindex (-x)
  have hB := SieveSquares.bound T z Y hz (fun a ha =>
    ⟨lt_trans (by decide : 1 < 13) (hT a ha).1,(hT a ha).2.1⟩)
  have hn' : total + B.card ≤ V.card := by
    exact_mod_cast (add_le_add (le_refl (total : ℝ)) hB).trans hn
  refine ⟨V \ B,Finset.sdiff_subset.trans hv,?_,?_⟩
  · have hs' := Finset.le_card_sdiff B V
    omega
  · intro a ha
    obtain ⟨hv',hb'⟩ := Finset.mem_sdiff.mp ha
    have haT := hv hv'
    obtain ⟨h13,_,hout⟩ := hT a haT
    rw [hR a haT]
    refine eligible hS (NeZero.pos d) hd hc (g ^ oddPart E) hx hs hres he
      (Finset.mem_filter.mp hv').2 hout h13 ?_
    intro p hpr hlarge hdvd
    exact hb' (Finset.mem_filter.mpr ⟨haT,p,hpr,hlarge,hdvd⟩)

end RigidTwo.SieveLists
end
