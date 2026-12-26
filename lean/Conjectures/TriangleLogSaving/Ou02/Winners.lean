import Conjectures.TriangleLogSaving.Ou02.Row

namespace OU02
open Finset

/- Candidate repairs, labeled once so the rank, compatibility, and
   cardinality checks all refer to the same list. -/
def winner : ℕ → Finset ℕ
  | 0 => {20,29,31}
  | 1 => {29,50}
  | 2 => {37,53}
  | 3 => {30,63}
  | 4 => {17,30,63}
  | 5 => {3,40,64}
  | 6 => {47,62,64}
  | 7 => {19,65}
  | 8 => {45,67}
  | 9 => {29,68}
  | 10 => {50,68}
  | 11 => {35,52,69}
  | 12 => {52,75}
  | 13 => {12,46,77}
  | 14 => {55,78}
  | 15 => {36,45,84}
  | 16 => {1,32,82,93}
  | 17 => {36,94}
  | 18 => {50,74,96}
  | 19 => {6,52,98}
  | 20 => {6,14,103}
  | 21 => {59,61,89,103}
  | 22 => {16,106}
  | 23 => {13,44,51,108}
  | 24 => {29,87,108}
  | 25 => {50,87,108}
  | 26 => {68,87,108}
  | 27 => {26,66,112}
  | 28 => {72,114}
  | 29 => {27,73,114}
  | 30 => {18,117}
  | 31 => {24,117}
  | 32 => {42,123}
  | 33 => {42,71,126}
  | 34 => {110,126}
  | 35 => {9,128}
  | 36 => {44,128}
  | 37 => {46,131}
  | 38 => {22,75,109,133}
  | 39 => {0,135,141}
  | 40 => {0,17,135,141}
  | 41 => {121,164}
  | _ => ∅

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private lemma specific : ∀ k ∈ range 42,
    winner k ⊆ D ∧ (winner k).card ≤ 85 ∧ winner k ∉ H₀ ∧
      ∀ i ∈ I \ L, mark (winner k) ≠ K.code false i := by
  decide +kernel

lemma winner_sub {k : ℕ} (h : k ∈ range 42) : winner k ⊆ D :=
  (specific k h).1

lemma winner_out {k : ℕ} (h : k ∈ range 42) : winner k ∉ M₀ := by
  intro hu
  rcases mem_union.mp hu with hb|hh
  · obtain ⟨i,hi,e⟩ := mem_image.mp hb
    apply (specific k h).2.2.2 i hi
    rw [← e,mark_row hi]
  exact (specific k h).2.2.1 hh

lemma winner_small {k : ℕ} (h : k ∈ range 42) : small (winner k) :=
  ⟨winner_sub h, fun hu => winner_out h (mem_union_left _ hu), (specific k h).2.1⟩

def winners := (range 42).image winner

end OU02
