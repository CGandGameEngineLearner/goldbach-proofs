import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaB
import Conjectures.Bsd.ClosureHwCelltestsRadial.Part2

/- SPDX-License-Identifier: Apache-2.0
   A transfer of the short-span test to the verified SeedTests theorem.
   The finite support observation is also used in ClosureErWindowRadialLargeTheory.
   We transfer the cell scores themselves, including the two translated echoes,
   while retaining the same rail measures and palette parameters. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace Conjectures.Bsd.ErUpperMegaB.Window.MixedTransfer
variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color}

/-- Cutting the prime-power sum down to the same finite window works for
arbitrary summands, including the rail integrals. -/
lemma sum_patch (S : Set Nat.Primes) (d : ℝ) (f : PPIdx → ℝ) :
    (∑' q : PPIdx, if q.1 ∈ S ∧ |d - shift q| ≤ 1 then f q else 0) =
      ∑ q ∈ SeedTests.Window.patch S d, f q := by
  have mem (q : PPIdx) :
      q ∈ SeedTests.Window.patch S d ↔ q.1 ∈ S ∧ |d - shift q| ≤ 1 :=
    (SeedTests.Window.patch_finite S d).mem_toFinset
  rw [tsum_eq_sum (s := SeedTests.Window.patch S d)
    (fun q hq => ite_eq_right (mt (mem q).mpr hq))]
  exact Finset.sum_congr rfl fun q hq => ite_eq_left ((mem q).mp hq)

lemma same_kernel (S : Set Nat.Primes) : kernel S = SeedTests.Window.kernel S := by
  funext f d
  exact sum_patch S d (fun q => weight q * tent (d - shift q) * f q)

lemma facts (h : KernelFacts S) : SeedTests.Window.KernelFacts S := by
  have z : Z S = SeedTests.Window.Z S := by
    funext d
    unfold Z
    rw [same_kernel]
    rfl
  obtain ⟨C, c, r⟩ := h.patch_mass
  refine ⟨⟨C,c,fun d => ?_⟩,?_,?_⟩
  · have hd := r d
    unfold patchMass at hd
    rw [sum_patch S d weight] at hd
    exact hd
  · rw [← z]
    exact h.poly_Z
  · rw [← z]
    exact h.lap_Z

lemma reflect_poly (h : SeedTests.Window.MixedPoly S θ) : MixedPoly S θ := by
  obtain ⟨C,n,hC,b⟩ := h
  refine ⟨C,n,hC,fun d hd => ?_⟩
  obtain ⟨k,m⟩ := b d hd
  unfold MixedBound K mixed
  rw [same_kernel]
  exact ⟨k,m⟩

def palette (P : SeedTests.Window.Palette) : Palette :=
  ⟨P.n,P.np,P.c,P.meas,P.cap,P.mem,P.base,P.prob⟩

def tracks (R : Tracks S θ) : SeedTests.Window.Tracks S θ where
  rail p hp := ⟨(R.rail p hp).μ, (R.rail p hp).marginal, (R.rail p hp).invariant⟩

variable (P : SeedTests.Window.Palette) (R : Tracks S θ)

lemma same_cell (X : ℝ) (χ : Color) (x y i t : ℝ) (a : Two) :
    (palette P).cellScore X R χ x y i t a =
      P.cellScore X (tracks R) χ x y i t a := by
  unfold Palette.cellScore
  rw [sum_patch S (y-x) (fun q => weight q * (palette P).reward X R χ q x y i t a)]
  rfl

lemma same_echo (X : ℝ) (χ : Color) (ζ g x y i t : ℝ) (a : Two) :
    (palette P).echoScore X R χ ζ g x y i t a =
      P.echoScore X (tracks R) χ ζ g x y i t a := by
  unfold Palette.echoScore SeedTests.Window.Palette.echoScore
  rw [same_cell, same_cell, same_cell]

lemma same_sorted (X : ℝ) (χ : Color) (ζ g x y i t : ℝ) (a : Two) :
    (palette P).sortedScore X R χ ζ g x y i t a =
      P.sortedScore X (tracks R) χ ζ g x y i t a := by
  unfold Palette.sortedScore SeedTests.Window.Palette.sortedScore
  rw [same_echo, same_echo]

lemma layout {spin : Bool} {X U D c ζ g : ℝ}
    (h : LayoutBound S θ χ spin (palette P) X U D c ζ g) :
    SeedTests.Window.LayoutBound S θ χ spin P X U D c ζ g := by
  obtain ⟨r,hr⟩ := h
  refine ⟨tracks r, ?_⟩
  intro n s x m σ hx sep hm t a
  have b := hr n s x m σ hx ⟨sep.spaced,sep.avoid⟩ hm t a
  simp only [same_sorted] at b
  exact b

lemma short (h : CellShort S θ χ) : SeedTests.Window.CellShort S θ χ := by
  filter_upwards [h] with X hX
  intro Q hcap hn ζ hz
  obtain ⟨T,δ,pos,l⟩ := hX (palette Q) hcap hn ζ hz
  refine ⟨T,δ,pos,?_⟩
  intro p hp hT k hk hi
  exact layout Q (l p hp hT k hk hi)

theorem prove_bound : MixedPolyTheory where
  mixed_poly S θ χ hS ht hf h := by
    have tr (p : Nat.Primes) (hp : p ∈ S) : SeedTests.Window.TraceAngle p (θ p) :=
      ⟨(ht p hp).large, (ht p hp).mem, (ht p hp).integral⟩
    exact reflect_poly (θ := colored θ χ)
      (SeedTests.Window.mixed_poly hS tr (facts hf) (short h))

end Conjectures.Bsd.ErUpperMegaB.Window.MixedTransfer
end

theorem Conjectures.Bsd.ClosureErWindowMixedPolyTheory : (Conjectures.Bsd.ErUpperMegaB.Window.MixedPolyTheory) := by
  exact Conjectures.Bsd.ErUpperMegaB.Window.MixedTransfer.prove_bound
