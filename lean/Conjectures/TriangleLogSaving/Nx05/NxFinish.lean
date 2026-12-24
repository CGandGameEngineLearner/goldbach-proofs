import Conjectures.TriangleLogSaving.Nx05.NxLift
import Conjectures.TriangleLogSaving.Nx05.NxFrozen
import Conjectures.TriangleLogSaving.Nx05.NxBound
import Conjectures.TriangleLogSaving.Nx05.NxGridLink
namespace NXF
open Finset

noncomputable def rawR (i : ℕ) := D.filter fun x => ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1

def RawCase (c : ℝ) (k : ℕ) : Prop := ∃ w v : ℕ → ℝ,
    ((∀ x ∈ D, 0 < w x) ∧ (∀ x ∈ D, 0 < v x) ∧
    (∀ i ∈ I, lin (rawR i) w ^ 2 = lin (rawR i) v ^ 2) ∧
        ¬ ∀ x ∈ D, w x = v x) ∧ box c w ∧ box c v ∧
        (I.filter fun i => lin (rawR i) w ≠ lin (rawR i) v).card = k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma raw_eq (c : ℝ) (k : ℕ) : RawCase c k ↔ Witness c k := by
  have e (i) (hi : i ∈ I) : rawR i = R i := frozen hi
  have agr (w v : ℕ → ℝ) : (∀ i ∈ I, lin (rawR i) w ^ 2 = lin (rawR i) v ^ 2) ↔ same w v := by
    unfold same
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [e i hi]
  have f (w v : ℕ → ℝ) : (I.filter fun i => lin (rawR i) w ≠ lin (rawR i) v) = flip w v :=
    filter_congr fun i hi => by rw [e i hi]
  unfold RawCase Witness
  simp only [agr,f]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma finished : ∀ c : ℝ, 1 ≤ c → ((RawCase c 2 ↔ 160 < c) ∧ (RawCase c 3 ↔ (125:ℝ)/4 < c)) := by
  intro c _
  rw [raw_eq,raw_eq]
  have ok : GridOk := fun _ _ h k ij => grid h k ij
  constructor
  · constructor
    · rintro ⟨w,v,⟨_,_,a,_⟩,b,b',ct⟩
      exact twoStrict b b' a ok colU colV ct
    intro h
    have a := tiltedWitness hitTwo (by decide +kernel) (by decide)
      (a:=1+(c-160)/320) (t:=(c-160)/3200000) (c:=c)
      (by linarith) (by linarith) (by push_cast;linarith) (by push_cast;linarith)
    rwa [show ({69,89}:Finset ℕ).card = 2 by decide] at a
  constructor
  · rintro ⟨w,v,⟨_,_,a,_⟩,b,b',ct⟩
    exact threeStrict b b' a ok colU ct
  intro h
  have a := tiltedWitness hitThree (by decide +kernel) (by decide)
      (a:=1/72+(c-125/4)/4500) (t:=(c-125/4)/625000) (c:=c)
      (by linarith) (by linarith) (by push_cast;linarith) (by push_cast;linarith)
  rwa [show ({5,12,24}:Finset ℕ).card = 3 by decide] at a
end NXF
