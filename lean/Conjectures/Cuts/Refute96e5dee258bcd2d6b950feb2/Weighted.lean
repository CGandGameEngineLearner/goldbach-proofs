import Mathlib
import Conjectures.Cuts.Refute96e5dee258bcd2d6b950feb2.Space

/- ThinD -/

namespace Reed
def activeD (b x : ℕ) := (List.range 175).filter fun i => (code b i).testBit x

def thinD (b : ℕ) := (List.range 3).all fun j =>
  (List.range 171).all fun x =>
    ((List.range 175).map (coefD b j)).sum == 2 * ((activeD b x).map (coefD b j)).sum

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem thin0D : thinD 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem thin1D : thinD 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem thin2D : thinD 2 = true := by decide +kernel

end Reed

/- NineD -/

namespace Reed
open Finset
namespace ClusterD

def tag (i : ℕ) : ℕ :=
  (2805405814159131291344743285497534768070777680230475229278750368418970508120150051717001202574929936452343264784554919651400725038296550547426767801877938210757566747851415948082272962882892097027757375016280592 >>> (4 * i)) &&& 15

def nbr (i : ℕ) : ℕ :=
  ([426,465,504,149,270,389,390,111,119] : List ℕ)[i]?.getD 0

def adj (i j : ℕ) : Bool := (nbr i).testBit j

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem triangles :
    (List.range 9).all (fun i => (List.range 9).all (fun j =>
      !adj i j || (List.range 9).all fun k =>
        !(adj i k && adj j k) || (nbr i &&& nbr j &&& nbr k == 0))) = true := by
  decide +kernel

theorem noClique {i j k l : ℕ} (hi : i < 9) (hj : j < 9) (hk : k < 9)
    (a : adj i j) (b : adj i k) (c : adj i l) (d : adj j k) (e : adj j l) (f : adj k l) : False := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp triangles i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  simp only [a, Bool.not_true, Bool.false_or] at h
  have ht := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simp [b, d] at ht
  have h0 := congrArg (fun n : ℕ => n.testBit l) ht
  simp [adj] at c e f
  simp [Nat.testBit_and, c, e, f] at h0

def verified (b : ℕ) := (List.range 175).all fun i =>
  decide (tag i < 9) && (List.range 175).all fun j =>
    !pairD b i j || adj (tag i) (tag j)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem verify0 : verified 0 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem verify1 : verified 1 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem verify2 : verified 2 = true := by decide +kernel

theorem color {b i : ℕ} (hb : b < 3) (hi : i ∈ I) :
    tag i < 9 ∧ ∀ j ∈ I, pairD b i j → adj (tag i) (tag j) := by
  have hh : verified b = true := by
    interval_cases b
    · exact verify0
    · exact verify1
    · exact verify2
  have h := List.all_eq_true.mp hh i (List.mem_range.mpr (mem_range.mp hi))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  intro j hj ht
  have e := List.all_eq_true.mp h.2 j (List.mem_range.mpr (mem_range.mp hj))
  simpa [ht] using e

end ClusterD
end Reed
