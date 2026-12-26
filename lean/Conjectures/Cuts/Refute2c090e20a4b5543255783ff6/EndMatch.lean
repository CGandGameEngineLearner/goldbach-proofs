import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Gather
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Book
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankData

namespace OA09Search
open Finset OA09Fix
namespace Match

/- Each row of names parallels one row of OA09Rank.alternatives.
   The index 2143 is outside the dictionary and decodes to zero, the
   same fallback used by OA09Rank.slot. -/
def names : List (List ℕ) := [
  [0],
  [1],
  [2],
  [3],
  [4],
  [5],
  [6],
  [7],
  [8],
  [9],
  [10],
  [11],
  [12],
  [13],
  [14],
  [15],
  [16],
  [17],
  [18],
  [19],
  [20],
  [21],
  [22],
  [23],
  [24],
  [25],
  [26],
  [27],
  [28],
  [29],
  [30],
  [31],
  [32],
  [33],
  [34],
  [35],
  [36],
  [37],
  [38],
  [39],
  [40],
  [41],
  [42],
  [43],
  [44],
  [45],
  [46],
  [47],
  [48],
  [49],
  [50],
  [51],
  [52],
  [53],
  [54],
  [55],
  [56],
  [57],
  [58],
  [59],
  [60],
  [61],
  [62],
  [63],
  [64],
  [65],
  [66],
  [67],
  [68],
  [69],
  [70],
  [71],
  [72],
  [73],
  [74],
  [75],
  [76],
  [77],
  [78],
  [88],
  [89],
  [79],
  [90],
  [80],
  [81],
  [91,182],
  [92,179],
  [93],
  [94,181,183],
  [95],
  [96],
  [97],
  [98,190],
  [99,192,187],
  [100,191,197,188],
  [101,193,198,195,200],
  [102,194,199,196],
  [103,218],
  [104],
  [105,217],
  [106],
  [107],
  [108],
  [109],
  [110,250,249,248],
  [111,255,254],
  [112,243],
  [113],
  [114],
  [115],
  [116],
  [117],
  [118],
  [119],
  [82],
  [120],
  [121],
  [122],
  [123],
  [124],
  [125],
  [126],
  [127],
  [128,240],
  [129],
  [130,258],
  [131,259],
  [132,242],
  [133,222],
  [134,261],
  [135],
  [83],
  [84],
  [136],
  [137],
  [138],
  [139],
  [140,208,212,215,245,252,296,229,230,247,301,275,277,279,281,280,282,284,283],
  [141,180,227,228,207,211,214,244,251,209,213,216,246,253,295,297,302,305],
  [142],
  [143,296,298,303,306,301,304,276,278,281,280,282,284,285],
  [144,289,287,288,290],
  [145],
  [146,221],
  [147,231],
  [148],
  [85],
  [86],
  [149,263],
  [150,204,257,210,205,206],
  [151,264,265,256,266],
  [152,274],
  [153,307,308],
  [87],
  [154],
  [155],
  [156],
  [157],
  [158],
  [159],
  [160],
  [161],
  [162],
  [163,241],
  [164],
  [165,286],
  [166,262],
  [167,260],
  [168,239],
  [169],
  [170,267],
  [171],
  [172],
  [173],
  [174,270,186,293,220,219,225,237,185,234,271],
  [175,292,224,236,184,233,291,223,232,300,189],
  [176,238,299,294,226,235],
  [177,269,268],
  [178,201,273,202,272,203]]

def represent : List (List ℕ) → ℕ → ℕ
  | [], _ => 0
  | row :: rows, a => 2 ^ (row.getD (a % 64) 2143) ||| represent rows (a >>> 6)

def state (k : ℕ) := OA09Rank.selector (OA09Rank.tableCode k)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
lemma consistent : names.map (List.map book) =
    OA09Rank.alternatives.map (List.map Prod.fst) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
lemma fixed_consistent : fixedIndices.image (fun i => mark (KAO.r i)) =
    (range 88).image book := by
  decide +kernel

/- The six-bit selectors are evaluated in batches to limit kernel memory. -/
def block (b : ℕ) : Bool :=
  (List.range 32).all fun j =>
    let k := 32*b+j
    represent names (state k) == (target k ||| (2^88-1))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block00 : block 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block01 : block 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block02 : block 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block03 : block 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block04 : block 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block05 : block 5 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block06 : block 6 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block07 : block 7 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block08 : block 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block09 : block 9 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block10 : block 10 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block11 : block 11 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block12 : block 12 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block13 : block 13 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block14 : block 14 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block15 : block 15 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block16 : block 16 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block17 : block 17 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block18 : block 18 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block19 : block 19 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block20 : block 20 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block21 : block 21 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma block22 : block 22 = true := by decide +kernel

private lemma complete (b : ℕ) (h : b < 23) : block b = true := by
  interval_cases b
  · exact block00
  · exact block01
  · exact block02
  · exact block03
  · exact block04
  · exact block05
  · exact block06
  · exact block07
  · exact block08
  · exact block09
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22

lemma verified : ∀ k ∈ range 736,
    represent names (state k) = target k ||| (2^88-1) := by
  intro k hk
  have h : k / 32 < 23 := by
    rw [mem_range] at hk
    omega
  have good := complete _ h
  unfold block at good
  have e := List.all_eq_true.mp good (k % 32)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 32)))
  dsimp only at e
  rw [Nat.div_add_mod] at e
  exact eq_of_beq e

lemma name_eq (i j : ℕ) :
    book ((names.getD i []).getD j 2143) =
      ((OA09Rank.candidates i).getD j (0,[])).1 := by
  have h : (names.getD i []).map book = (OA09Rank.candidates i).map Prod.fst := by
    unfold OA09Rank.candidates
    rw [← List.getD_map names [] (List.map book),
      ← List.getD_map OA09Rank.alternatives [] (List.map Prod.fst)]
    exact congrArg (fun l : List (List ℕ) => l.getD i []) consistent
  have hzero : book 2143 = 0 := by decide +kernel
  rw [← List.getD_map _ 2143 book, h, hzero]
  exact List.getD_map _ (0,[]) Prod.fst

lemma shows_represent (rows : List (List ℕ)) (a y : ℕ) :
    shows book (represent rows a) y ↔
      ∃ i < rows.length, book ((rows.getD i []).getD ((a >>> (6*i)) % 64) 2143) = y := by
  induction rows generalizing a with
  | nil => simp [represent, shows]
  | cons row rows ih =>
    rw [represent, shows_or, shows_one, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, Nat.zero_lt_succ _, by simpa using h⟩
      · refine ⟨i+1, Nat.succ_lt_succ hi, ?_⟩
        rwa [List.getD_cons_succ, Nat.mul_succ, Nat.add_comm (6*i), Nat.shiftRight_add]
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero => exact .inl (by simpa using h)
      | succ i =>
        rw [List.getD_cons_succ, Nat.mul_succ, Nat.add_comm (6*i), Nat.shiftRight_add] at h
        exact .inr ⟨i, Nat.lt_of_succ_lt_succ hi, h⟩

lemma fixed_shows (y : ℕ) :
    shows book (2^88 - 1) y ↔ ∃ i ∈ fixedIndices, mark (KAO.r i) = y := by
  have h := congrArg (fun s : Finset ℕ => y ∈ s) fixed_consistent
  simp only [mem_image] at h
  rw [h]
  simp only [shows, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, mem_range]

lemma shows_family {k : ℕ} (hk : k < 736) (y : ℕ) :
    (shows book (target k) y ∨ (∃ i ∈ fixedIndices, mark (KAO.r i) = y)) ↔
      y ∈ OA09Rank.family k := by
  have hn : names.length = 179 := by decide +kernel
  rw [← fixed_shows, ← shows_or, ← verified k (mem_range.mpr hk), shows_represent, hn]
  simp only [name_eq, state, OA09Rank.family, OA09Rank.key, OA09Rank.slot,
    List.mem_map, List.mem_range]

end Match

theorem match_family {r : Table} (hs : ∀ i ∈ I, r i ⊆ D)
    {k : ℕ} (hk : k < 736)
    (he : ∀ y, (shows book (target k) y ∨ (∃ i ∈ fixedIndices, mark (KAO.r i) = y)) ↔
      ∃ i ∈ I, mark (r i) = y) :
    I.image r = OA09Rank.decode (OA09Rank.family k) := by
  have marks : I.image (fun i => mark (r i)) = (OA09Rank.family k).toFinset := by
    ext y
    rw [mem_image, List.mem_toFinset, ← Match.shows_family hk]
    exact (he y).symm
  change I.image r = (OA09Rank.family k).toFinset.image readRow
  rw [← marks, image_image]
  exact image_congr fun i hi => (read_mark (hs i hi)).symm

end OA09Search
