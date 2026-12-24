import Mathlib.Combinatorics.Colex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Group.Even

/-
KU03, TriangleLogSaving desk, Goldbach.
The JR11 incidence table is due to @cyrofan, as supplied in the frozen statement.
Background credited by the desk: @alkaid910 (JR06), @fyyyaug (JG07, JD05,
JD07, KC04), @carl-joseph-lee (KB03), and @xc01 (KC06).
See https://github.com/CGandGameEngineLearner/goldbach-proofs.
We reuse our bit counting and parity lemmas from KU01 (@rrnadesuwa).

Our argument uses the unmodified rows. The two parity errors must both lie
among the changed children. Decode their possible supports using a column
certificate with two free coordinates and check the three weights. If neither
error set has three rows, their union must be {139,148}. Otherwise we group
possible third rows by their check bits, leaving just 31 exceptional triples.
Each case contains a row whose old points must remain in it: losing a point
would put it in two distinct gaps or in a gap and a large fixed child.
Gap size or a fixed gap point also prevents this row from growing.
-/

namespace KuX
open Finset

theorem sum_bound {A : Finset ℕ} {m : ℕ} (ha : A ⊆ range m) :
    (∑ i ∈ A, 2^i : ℕ) < 2^m := by
  refine lt_of_le_of_lt (sum_le_sum_of_subset ha) ?_
  suffices h : ∀ n : ℕ, (∑ i ∈ range n, 2^i : ℕ) + 1 = 2^n by
    rw [← h m]; exact Nat.lt_succ_self _
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ];omega

end KuX


namespace KuX

/-- The ith hexadecimal digit from the right is the bit count of i, for i < 512. -/
private def weightTable : ℕ :=
  0x98878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

private def lookup9 (v : ℕ) : ℕ :=
  (weightTable >>> (4 * v)) % 16

private def countBlocks (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => countBlocks n j + lookup9 ((n >>> (9*j)) % 512)

/-- Count the set bits at positions 0 through 170. -/
def wt (n : ℕ) : ℕ := countBlocks n 19

private def countSlow (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => countSlow n j + (n.testBit j).toNat

private theorem lookup9_correct (i : Fin 512) : lookup9 i = countSlow i 9 := by
  exact (show ∀ j : Fin 512, lookup9 j = countSlow j 9 by decide +kernel) i

private theorem slow_sum (n k : ℕ) :
    countSlow n k = ∑ i ∈ Finset.range k, (n.testBit i).toNat := by
  induction k with
  | zero => simp [countSlow]
  | succ k ih => rw [countSlow, ih, Finset.sum_range_succ]

private theorem blocks_sum (n k : ℕ) :
    countBlocks n k = ∑ i ∈ Finset.range (9*k), (n.testBit i).toNat := by
  induction k with
  | zero => simp [countBlocks]
  | succ k ih =>
    rw [countBlocks, ih, Nat.mul_succ, Finset.sum_range_add]
    have h := lookup9_correct ⟨(n >>> (9*k)) % 512, Nat.mod_lt _ (by decide)⟩
    rw [slow_sum] at h
    refine congrArg (_ + ·) (h.trans ?_)
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < 9 := Finset.mem_range.mp hi
    change (((n >>> (9*k)) % 2^9).testBit i).toNat = _
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi', Bool.true_and, Nat.testBit_shiftRight]

theorem encode_testBit (A : Finset ℕ) :
    ∀ i : ℕ, (∑ x ∈ A, (2:ℕ)^x).testBit i = decide (i ∈ A) := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a A ha ih =>
    have hn : a ∉ A := fun h => (lt_irrefl a) (ha a h)
    have hlt : (∑ x ∈ A, (2:ℕ)^x) < 2^a := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      have ni : i ∉ A := fun h => (not_lt.mpr hi) (ha i h)
      simp [ih, ni]
    intro i
    rw [Finset.sum_insert hn, Nat.add_comm, ← Nat.or_two_pow_eq_add_of_lt hlt,
      Nat.testBit_or, ih, Nat.testBit_two_pow]
    simp [Bool.or_comm, eq_comm]

theorem wt_encode (A : Finset ℕ) (h : A ⊆ Finset.range 171) :
    wt (∑ x ∈ A, 2^x) = A.card := by
  rw [wt, blocks_sum, Finset.card_eq_sum_ite h]
  change (∑ i ∈ Finset.range 171, ((∑ x ∈ A, (2:ℕ)^x).testBit i).toNat) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [encode_testBit]
  by_cases hi : i ∈ A <;> simp [hi]

end KuX


namespace KuX

def mix (f : ℕ → ℕ) (s : Finset ℕ) : ℕ := s.fold (· ^^^ ·) 0 f

theorem mix_empty (f : ℕ → ℕ) : mix f ∅ = 0 := rfl

theorem mix_insert (f : ℕ → ℕ) {i : ℕ} {s : Finset ℕ} (h : i ∉ s) :
    mix f (insert i s) = f i ^^^ mix f s :=
  Finset.fold_insert h

theorem mix_singleton (f : ℕ → ℕ) (i : ℕ) : mix f {i} = f i := by
  simp [mix]

theorem mix_pair (f : ℕ → ℕ) {i j : ℕ} (h : i ≠ j) : mix f {i,j} = f i ^^^ f j := by
  rw [mix_insert f (by simpa using h : i ∉ ({j} : Finset ℕ)), mix_singleton]

theorem testBit_sum (A : Finset ℕ) (i : ℕ) :
    (∑ x ∈ A, 2^x : ℕ).testBit i = decide (i ∈ A) := by
  have e := Finset.toFinset_bitIndices_sum_two_pow A
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, ← Nat.mem_bitIndices, ← List.mem_toFinset, e]

theorem sum_xor (A B : Finset ℕ) :
    (∑ x ∈ A, 2^x : ℕ) ^^^ (∑ x ∈ B, 2^x : ℕ) =
    (∑ x ∈ (A \ B) ∪ (B \ A), 2^x : ℕ) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_sum, testBit_sum, testBit_sum]
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha,hb]

theorem mix_pow (A : Finset ℕ) :
    mix (fun i => 2^i) A = (∑ x ∈ A, 2^x : ℕ) := by
  induction A using Finset.induction_on with
  | empty => simp [mix_empty]
  | @insert i A h ih =>
    rw [mix_insert _ h, ih]
    have e : ({i} \ A) ∪ (A \ {i}) = insert i A := by
      ext j
      by_cases hj : j = i
      · subst j; simp [h]
      · simp [hj]
    simpa only [Finset.sum_singleton,e] using sum_xor {i} A

theorem mix_congr (A : Finset ℕ) {f g : ℕ → ℕ} (h : ∀ i ∈ A, f i = g i) :
    mix f A = mix g A := Finset.fold_congr h

theorem mix_xor (f g : ℕ → ℕ) (A : Finset ℕ) :
    mix (fun i => f i ^^^ g i) A = mix f A ^^^ mix g A := by
  have h := Finset.fold_op_distrib (op := (fun x y : ℕ => x ^^^ y)) (s := A) (f := f) (g := g)
    (b₁ := 0) (b₂ := 0)
  simpa only [Nat.zero_xor, mix] using h

theorem mix_filter (f : ℕ → ℕ) (A : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    mix f (A.filter p) = mix (fun i => if p i then f i else 0) A := by
  induction A using Finset.induction_on with
  | empty => simp [mix_empty]
  | @insert i A hi ih =>
    have hf : i ∉ A.filter p := by simp [hi]
    rw [Finset.filter_insert, mix_insert _ hi]
    by_cases h : p i <;> simp [h, mix_insert _ hf, ih]

theorem mix_const (c : ℕ) (A : Finset ℕ) :
    mix (fun _ => c) A = if ¬Even A.card then c else 0 := by
  induction A using Finset.induction_on with
  | empty => simp [mix_empty]
  | @insert i A hi ih =>
    rw [mix_insert _ hi, ih, Finset.card_insert_of_notMem hi]
    by_cases h : Even A.card <;> simp [Nat.even_add_one, ← Nat.not_even_iff_odd, h]

theorem mix_point (A : Finset ℕ) (a u : ℕ) :
    mix (fun x => if x = a then u else 0) A = if a ∈ A then u else 0 := by
  rw [← mix_filter (fun _ => u)]
  by_cases h : a ∈ A
  · have e : A.filter (fun x => x = a) = {a} := by
      ext x; simp; rintro rfl; exact h
    simp [e, mix_singleton, h]
  · have e : A.filter (fun x => x = a) = ∅ := by
      ext x; simp; rintro hx rfl; exact h hx
    simp [e, mix_empty, h]

theorem mix_comm (f : ℕ → ℕ → ℕ) (S A : Finset ℕ) :
    mix (fun i => mix (f i) A) S = mix (fun x => mix (fun i => f i x) S) A := by
  induction A using Finset.induction_on with
  | empty => simp [mix_empty, mix_const]
  | @insert x A hx ih =>
    simp only [mix_insert _ hx]
    rw [mix_xor, ih]

theorem mix_swap (f : ℕ → ℕ) (row col : ℕ → Finset ℕ) (A : Finset ℕ)
    (sub : ∀ x ∈ A, col x ⊆ Finset.range 175)
    (dual : ∀ x ∈ A, ∀ i ∈ Finset.range 175, x ∈ row i ↔ i ∈ col x) :
    mix f ((Finset.range 175).filter fun i => ¬Even ((row i) ∩ A).card) =
      mix (fun x => mix f (col x)) A := by
  let g := fun i x : ℕ => if x ∈ row i then f i else 0
  rw [mix_filter]
  trans mix (fun i => mix (g i) A) (Finset.range 175)
  · apply mix_congr
    intro i _
    have e : A.filter (fun x => x ∈ row i) = row i ∩ A := by
      ext x; simp [and_comm]
    unfold g
    rw [← mix_filter (fun _ => f i), e, mix_const]
  rw [mix_comm]
  apply mix_congr
  intro x hx
  have e : (Finset.range 175).filter (fun i => x ∈ row i) = col x := by
    ext i
    rw [Finset.mem_filter]
    exact ⟨fun h => (dual x hx i h.1).mp h.2,
      fun h => ⟨sub x hx h, (dual x hx i (sub x hx h)).mpr h⟩⟩
  unfold g
  rw [← mix_filter f, e]

theorem mix_linear (f : ℕ → ℕ) (row col : ℕ → Finset ℕ) (A : Finset ℕ) (a b u v : ℕ)
    (sub : ∀ x ∈ A, col x ⊆ Finset.range 175)
    (dual : ∀ x ∈ A, ∀ i ∈ Finset.range 175, x ∈ row i ↔ i ∈ col x)
    (hw : ∀ x ∈ A, mix f (col x) =
      2^x ^^^ (if x = a then u else 0) ^^^ (if x = b then v else 0)) :
    mix f ((Finset.range 175).filter fun i => ¬Even ((row i) ∩ A).card) =
      (∑ x ∈ A, 2^x) ^^^ (if a ∈ A then u else 0) ^^^ (if b ∈ A then v else 0) := by
  rw [mix_swap f row col A sub dual, mix_congr A hw]
  rw [mix_xor, mix_xor, mix_pow, mix_point, mix_point]

end KuX



namespace KvX

def D := Finset.range 171
def I := Finset.range 175
def tape : ℕ := 49015477768323113037693431032479005366124546488577395532876866348182464089039892595634842680280456982072754497318181909695750610079724134915354948163829532967745915050510842869726299290518533365589265300354211524454307310412393239900248180570514643611325489151810015883347030248500034381248294938729835242182588619059866131673238148097360387487502582612979532269689901445553443169542043022117901614751132132493125466845788887399511230601498184568777859750881213485856592474608501633625485228719414083440115436977579640326321494625918691237169599324710576970910273521141340719057952938950464220245381880281372963860378160127726537233278582462540746316742927158572723518895096552697698984448066712353835570223812906106062401658168667651565629802856289892297391463259252623660759903182556905994707792936486988670832773634536161387453685001641152430103220422584823323835646471361720555687579504353550339075486133416757658620240375444484998672181844816852006535340410213566680241949239509245611734664268804348213037404343543608399288780454690908191090478877558691537310894578288322389629697322243650589806613317417973143064925650735492051539679600300794962469745327021774626811428159978185390114648459989788486820435941566497625308872478569682427091985066199677960102444587830029526078755607871530787912864607162261788417906511078240990695986085596530032454461470994939990341044326548568896570608142867752363420406829903970240591044075051346174843115465880682404773750068125368960442384644740859679148278712220428463100108288505912877638696183018802098807696087702665099015325252587936763943299265989261828902417865471654713757508097605319340369557186426926340798012753801217482442877619322060201653753693832117947791150334842098355765649714171829024854305798083270641584542310395878760834410419945150637587394844646880894047082852649309727143174382492571785119220380713959502828353128239718735327009650928234998024649936136929244103171122988291859233181782788264192205528232027057343713599704862892659284270616566606125773745061690379077536847411315944883050841975432960169159053083159265780186872858672333772838893116820206622452277340912123097444027017050301849502579282981455506842345988563828517157844327641633394527283868732259092863458705405299932015267924257618168771517283272238507048051425968028986654822073627321269687984833499359813993254954245647387169886618913776851544176151971009382634108601265498827568863319676399621559986596268710162343725661022325307084552
def row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
def owners : ℕ := 219151937311367379564705556346639543638763007892009270922078541597845020528476914039519005336102284079626743096704291625101243637521580887622224600280353785284409065386856759368630674327650254132650830049856011131384727086756778574880079255009521421296426205415456
def owner := fun i : ℕ => (owners / 2^(5*i)) % 32
def P := Finset.range 28
def K := Finset.Ico 28 175

private def raw (x : ℕ) : Finset ℕ :=
  (((Finset.range 6).image fun j => (tape / 2^(8*(6*x+j))) % 256).erase 0).image
    (fun t => t - 1)

def col (x : ℕ) : Finset ℕ :=
  (raw x).filter (fun i => i < 175)

private theorem raw_spec (i x : ℕ) (hx : x ∈ D) : i ∈ raw x ↔ x ∈ row i := by
  simp only [raw, Finset.mem_image, Finset.mem_erase, row, Finset.mem_filter, hx, true_and]
  constructor
  · rintro ⟨v, ⟨hn, j, hj, he⟩, hv⟩
    exact ⟨j, hj, by omega⟩
  · rintro ⟨j, hj, he⟩
    exact ⟨i + 1, ⟨by omega, j, hj, he⟩, by omega⟩

theorem col_subset (x : ℕ) (_hx : x ∈ D) : col x ⊆ I := by
  intro i hi
  exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2

theorem mem_col (x : ℕ) (hx : x ∈ D) (i : ℕ) (hi : i ∈ I) :
    x ∈ row i ↔ i ∈ col x := by
  simp [col, Finset.mem_range.mp hi, raw_spec i x hx]

private def rows : List (List ℕ) := [
  [3, 8, 14, 26, 58, 59, 69, 73, 88, 100, 168],
  [3, 5, 17, 58, 60, 69, 74, 76, 86, 88, 149, 151],
  [6, 15, 29, 30, 34, 36, 38, 65, 67, 107, 138, 146, 148, 153, 155, 158, 164],
  [32, 35, 37, 40, 66, 68, 77, 78, 79, 81, 94, 101, 115, 118, 122, 145, 156, 162, 163],
  [2, 16, 19, 21, 23, 28, 31, 48, 52, 70, 102, 114, 119, 121, 136, 160, 165],
  [42, 44, 49, 54, 55, 71, 75, 82, 97, 103, 106, 111, 125, 128, 130, 134, 142, 147, 150],
  [43, 62, 72, 90, 95, 98, 108, 110, 112, 113, 133, 139, 140, 152, 157, 166, 169],
  [0, 1, 7, 18, 20, 41, 45, 61, 83, 87, 92, 96, 99, 116, 120, 126, 132, 170],
  [10, 13, 22, 24, 27, 33, 47, 50, 51, 64, 84, 85, 93, 105, 124, 127, 129, 131, 135, 141, 143, 144, 154],
  [4, 9, 11, 12, 25, 39, 46, 53, 56, 57, 63, 80, 89, 91, 104, 109, 117, 123, 137, 159, 161, 167],
  [25, 26, 27, 28, 41, 43, 47, 65, 78, 119, 141],
  [25, 27, 31, 36, 40, 54, 62, 66, 74, 78, 114, 126, 129],
  [1, 2, 12, 13, 15, 38, 39, 44, 50, 59, 63, 71, 73, 77, 89, 90, 102, 106, 134, 136, 138, 140, 144, 147, 168, 170],
  [14, 16, 51, 53, 92, 99, 101, 112, 113, 115, 120, 124, 130, 132, 143, 145, 146, 148, 159, 160, 165, 169],
  [0, 8, 24, 52, 56, 75, 97, 98, 100, 104, 105, 127, 131, 142, 152, 153, 158, 161, 163, 164, 166],
  [17, 22, 23, 29, 30, 49, 64, 68, 79, 87, 135, 137, 139, 149, 154, 155, 167],
  [4, 7, 18, 19, 32, 33, 34, 35, 48, 76, 81, 83, 84, 93, 103, 109, 110, 111, 117, 118, 121],
  [9, 42, 57, 60, 67, 70, 72, 82, 85, 86, 91, 95, 107, 116, 122, 125, 151, 156],
  [5, 6, 10, 11, 20, 21, 37, 45, 46, 55, 61, 80, 94, 96, 108, 123, 128, 133, 150, 157, 162],
  [5, 12, 22, 52, 53, 65, 72, 83, 89, 113, 140, 150, 153, 156, 162],
  [13, 21, 26, 28, 30, 33, 35, 38, 43, 50, 86, 92, 109, 117, 119, 134, 135, 142, 164],
  [6, 18, 47, 100, 102, 104, 111, 120, 123, 133, 136, 141, 149, 163, 169],
  [7, 9, 11, 16, 34, 37, 41, 46, 64, 69, 77, 84, 87, 93, 97, 112, 121, 122, 128, 132, 152],
  [14, 19, 31, 42, 63, 74, 79, 81, 105, 108, 114, 118, 126, 127, 131, 146, 148, 157],
  [3, 44, 45, 54, 56, 57, 61, 67, 70, 75, 85, 90, 96, 101, 106, 107, 110, 115, 139, 145, 147, 158, 159, 166],
  [1, 20, 40, 48, 66, 73, 76, 82, 94, 98, 103, 125, 129, 130, 137, 138, 151, 154, 167, 168],
  [8, 17, 24, 29, 32, 36, 39, 55, 59, 60, 71, 80, 88, 91, 95, 99, 144, 155, 160, 161, 165],
  [0, 2, 4, 10, 15, 23, 49, 51, 58, 62, 68, 116, 124, 143, 170],
  [5, 11],
  [5, 12],
  [6, 18],
  [6, 20],
  [0, 1],
  [0, 2],
  [3, 8],
  [3, 17],
  [25, 28],
  [25, 31],
  [22, 24],
  [22, 29],
  [4, 7],
  [4, 9],
  [14, 16],
  [14, 19],
  [10, 13],
  [10, 15],
  [21, 23],
  [21, 30],
  [26, 27],
  [26, 33],
  [32, 40],
  [32, 48],
  [34, 35],
  [34, 37],
  [43, 47],
  [43, 50],
  [42, 44],
  [42, 57],
  [58, 59],
  [58, 60],
  [49, 51],
  [49, 64],
  [52, 53],
  [52, 56],
  [36, 38],
  [36, 39],
  [69, 73],
  [69, 76],
  [41, 45],
  [41, 46],
  [77, 81],
  [77, 84],
  [54, 55],
  [54, 61],
  [85, 90],
  [85, 95],
  [98, 105],
  [98, 108],
  [62, 66],
  [62, 68],
  [110, 113],
  [110, 115],
  [116, 120],
  [116, 124],
  [63, 71],
  [63, 80],
  [70, 75],
  [70, 82],
  [126, 127],
  [126, 129],
  [130, 134],
  [130, 138],
  [139, 140],
  [139, 147],
  [83, 87],
  [83, 93],
  [86, 88],
  [86, 91],
  [92, 96],
  [92, 101],
  [149, 151],
  [149, 154],
  [163, 166],
  [163, 169],
  [65, 67],
  [65, 72],
  [74, 78],
  [74, 79],
  [88, 100, 168],
  [29, 107, 146, 164],
  [15, 30, 148, 153],
  [138, 155, 158],
  [35, 94, 145, 156],
  [37, 68, 78, 101, 118],
  [66, 79, 115, 122, 162],
  [2, 19, 28, 165],
  [31, 102, 121, 160],
  [16, 48, 114, 119, 136],
  [71, 75, 111, 125],
  [82, 97, 147, 150],
  [103, 106, 128, 142],
  [72, 90, 152, 157, 169],
  [95, 112, 133, 166],
  [18, 61, 132, 170],
  [7, 20, 99],
  [27, 50, 93, 127, 143, 154],
  [33, 64, 124, 129, 131, 141, 144],
  [47, 51, 84, 105, 135],
  [11, 89, 109, 159, 161, 167],
  [12, 56, 91, 123, 137],
  [39, 46, 53, 57, 104, 117],
  [78, 119, 141],
  [27, 40, 114],
  [12, 15, 73, 90, 102, 134],
  [1, 50, 59, 106],
  [2, 38, 89, 144, 147, 168],
  [13, 39, 44, 136, 138, 140, 170],
  [51, 113, 120, 145, 165],
  [53, 99, 112, 115, 143, 148],
  [124, 132, 146, 159, 160, 169],
  [8, 104, 127, 142, 152, 153],
  [24, 75, 100, 164],
  [97, 131, 158, 161],
  [17, 30, 68, 87, 167],
  [23, 79, 135, 137, 155],
  [18, 33, 118, 121],
  [19, 84, 103, 117],
  [76, 81, 109, 111],
  [9, 67, 151, 156],
  [60, 72, 107, 122, 125],
  [37, 61, 80, 133, 150],
  [45, 108, 123, 128, 162],
  [46, 55, 94, 96, 157],
  [89, 113, 162],
  [140, 150, 153, 156],
  [13, 28, 35, 142],
  [38, 109, 135],
  [117, 119, 134, 164],
  [47, 100, 111, 123, 136],
  [102, 104, 120, 133, 141],
  [7, 11, 16, 64, 152],
  [9, 87, 112, 121, 128],
  [93, 97, 122, 132],
  [31, 81, 108, 131, 148],
  [105, 114, 118, 146, 157],
  [44, 56, 101, 107],
  [45, 57, 145, 158],
  [67, 96, 106, 159, 166],
  [20, 40, 103, 137, 151, 168],
  [1, 66, 76, 82, 154],
  [48, 73, 94, 125, 129, 167],
  [8, 60, 80, 99, 144, 155],
  [17, 24, 55, 59, 91, 160],
  [29, 71, 88, 95, 161, 165],
  [23, 143, 170]]

def tab (i : ℕ) : Finset ℕ := (rows.getD i []).toFinset

-- Verify only entries present in one of the two sparse representations.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem col_to_tab : ∀ x ∈ D, ∀ i ∈ col x, x ∈ tab i := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem tab_to_col : ∀ i ∈ I, ∀ x ∈ tab i, x < 171 ∧ i ∈ col x := by
  decide +kernel

theorem row_tab (i : ℕ) (hi : i ∈ I) : row i = tab i := by
  ext x
  constructor
  · intro h
    have hx : x ∈ D := (Finset.mem_filter.mp h).1
    exact col_to_tab x hx i ((mem_col x hx i hi).mp h)
  · intro h
    obtain ⟨hx, hc⟩ := tab_to_col i hi x h
    exact (mem_col x (Finset.mem_range.mpr hx) i hi).mpr hc

end KvX

namespace KvX
open Finset KuX

def ma : ℕ := 268615659628425384912906941107551280008602306870960
def mb : ℕ := 1947006162945369443858205634890126033527866820221024
def table : List ℕ := [
 2993155353253689176481146537402947624255349848014848,
 5986310706507378352962293074805895248510699696029696,
 11972621413014756705924586149611790497021399392059392,
 23945242826029513411849172299223580994042798784118784,
 42767941435987043587398892339486399625516732835436640,
 95780971304118053647396689196894323976171195136475136,
 20976894562804294648728781839857311127915082484286096,
 383123885216472214589586756787577295904684780545900544,
 422892047434285602751823415583156932057648621865182864,
 419929297814743973977972875340888279083106772842046464,
 138570098843963309917043152988436600607812789684446928,
 404482458641611880295977828473392259750393999746186272,
 519067745212088032405748386964534764591765058288401504,
 401164079615746434124355531709165563133947015990994576,
 129592173782113752421466840034857175254587534057792583,
 401507475147419449190213352876816236783150149249394384,
 126964907962439126973901643320594096772082174759582816,
 6387675755573935988597394071545276345581764869364464,
 15035941829518616179682467389057589261358157646396512,
 98821186242097235768364079767861390585529307992024720,
 6394800431171834237123387924078141188589955164709888,
 25247570477812756181308997635828185126187193117566672,
 509742409769864692835029200521700935953328670253073104,
 135998356906589901890747816612077537363166616841217088,
 481952591347857663942674593483231522440711989830310904,
 126947187283046472956535942015568588160570376390223504,
 105214195089457385045454523227984060824285669363368592,
 25201365037141093560997875251885594053422272259037216,
 503753278816603013857198718881081411271791112844340288,
 425954345846450243077907094297469825332584157278762640,
 3398630387794736208392031989751380527369346561868496,
 24831615035544941117138657326487835162950749811382304,
 420293211624826450192661722770408847466314146720562210,
 141563423688180748404609168807408897952355322150338628,
 21330897654104360162129975379069095084205190396773328,
 494300914217971745530473612339567980637902923142748192,
 15348559019701560139046855877767563724756886114395136,
 95805835815729154230576465844227413820972858097277680,
 21400318978932388635485667000995347115089053855114304,
 135619184103468725116652044627222763443511332293919376,
 386123303477606672105487433459418672247103914962632304,
 141556042336755341206144119344300445464519000623545888,
 426310044530698203322902259082859932608680432335602320,
 107811204016310417054341992551593250979653152549896256,
 126591083280183654596764876555637686681422200636187344,
 510134419168339168052415929751413061325246621765166080,
 135926105268475114665928540496365552279137275981642848,
 107807549858018467732578392625010577660849666691824736,
 411363444247326364783689786974657517704548857168127696,
 490948041070684075386261985402547344562687041098867712,
 498164303913021134910338064070430508942081619316827856,
 500265127205185969970788374861641870352875948943087648,
 513065774576594412600678463742087733525534360255601328,
 141611984600712614472694401863279049812911488340976640,
 96186962302763541146896330673300121973243823280625696,
 33788737529611744182673333188816228380517459779917920,
 417304710573683201627066947415905649182243580756141776,
 395546662336096895509498565114569097354649002728839264,
 24852608544250023362443695439421221473355731737073696,
 9434912261402739391851691403553792915320481866399744,
 17986171654668580765725780103684835249091534990350432,
 503755191902001357173585115274289001840338447693899408,
 383196425515507681028213559439040261099044406522930896,
 395096519960082692618653345287069511413697489531698279,
 37179336159111908660818524394039384815689051854340160,
 516131461620723831306128352538236730129399287474159344,
 25248778615059712390363969663626788702618473776109664,
 482295559364130925837122870675126349908011693117545136,
 485268337932705484170142821498098784573959713030669008,
 497314623398840808730144210510434635864827028173612752,
 19218759769448422666744558203868458565835405723221680,
 27846693395516926870960886413692752553645623866900480,
 129636435559945014228173156661936837193210445587897072,
 135930796277526835538637985251833249457691697195695400,
 411369290273475939749180946314725017321032101151070568,
 499862476022459931836199130301723445978986602774707952,
 30842360646164879703044694328879071405201393274109031,
 37200424842165008702535389083392606346651121788517408,
 385397305643844520972202233036574230821618596226704,
 408323199565986554072680103449158206241688243547406336,
 28200815968555549125309625978932175027786908458860272,
 398163486771123186524916172822748986251392557474864120,
 392153225120183835798189736711256816406571661626566352,
 27844490831892698398250753177828025578118711171736576,
 46202314381807183256746686900225311552515213455349856,
 9363722902407142790945334587756984474692167388750912,
 485290666846601744057834339901813553574617035763524936,
 45800003461017844935785197525805799837031787886410784,
 18381404726348366153741092223646746117166385118176320,
 132930757777101326080798478682879494559710913994210336,
 401158193603967336137936712611301674570148990563515488,
 31160329956697208140366746672257689496109199251520608,
 509716755395648984487553467593747927466999047607556848,
 414291014759456713064387403872333699071219299041846600,
 383568370194729550667746149138897564532546035151135744,
 33779643157501079206038171063572826432766453050818288,
 420339745730976403015435990407422546844894787308181600,
 426333181157715882481135587386929901564558259463513744,
 401085285136594188655679373387258471236536212592525376,
 389533542262009343764951362607922284032606567042728656,
 46200868967408320841810616728070428017286921495111312,
 392527804994053102375577838891080079695136312143767184,
 504010733379433923421433246027521337214702054093177495,
 392932968303864014672383389906379409885152743099285504,
 39818584074525996862995617101863616033412018114002608,
 17984201916570867047884281043009819541872982686482160,
 40190839809943825345799651067771393215649104009970320,
 494245207709162575386256828310311620084009646154849008,
 129941889410548064682453513408889903197390280622128880,
 34206445891691882636755406712364627203641244410266320,
 30785481926345228962928380663567065564892577700822704,
 105209169761672335291675363393932262849923186485225104,
 123165734520410037709054152872293078998803809258307312,
 480206004128336055404969726394176731945397061852987120,
 16264007110490980420091734979349517733955837001285696,
 398164479809311398281690802424467034195964929761084048,
 425940009062803935347428972279735990971371013625692224,
 114137946096359717000947155358439227376087023794562768,
 113765485531341705198794038116210242474476965390713488,
 499884491337339044676996786088324267595823669311487008,
 107779450169374890636227685695999425023178237066347152,
 392525681161078309786027798059054033797806472139719312,
 18409674229623966131030625039394413982099492888461312,
 98782183908558139991307296148328325079752490110729968,
 34177645769785712455473554132421640765852236887627808,
 6412111565842082440833910740246903236912915468123168,
 392486681495090322685545644062784768378443886159510624,
 516100680247613580144885522799753453100680326425434800,
 2998043779745273164321423313976742167167590019491472,
 428929740443177453820430857216161418519196548378699408,
 12395419811285529041767648991706976308711535748883456,
 37172352641818875464202229793072438757799818449430160,
 525054387277173984501130045844249394883045684332766864,
 3442586188118406285331977537699084919827958842916592,
 129981584343945654171094047997556052117799539061643952,
 3043549027395142541879903750504163361605403027570416,
 509747749209441896097837727350632242513570517383462912,
 506729388645796136817227877539201495742023186867559152,
 525053278046708746170374211997345793131437282783700688,
 410920413222594558971342972216453623633374045363503168,
 429300716104717092026111517303403466731940932480188151,
 138987437071714752741700336337137775617525320311380071,
 6064456963894499892946859501093261225050090450976839,
 521688417877240868612104492642600511763122992206315520,
 9036877348392153799594761016715861266109005424056352,
 389558969802768034477282030720867876572707965234701968,
 503783136972002743786377796504171102999094257531830928,
 9402125878465688008738505024734881563912780445776928,
 411322784469517188546872794003274865748526431559745536,
 481927015063673070411265847344639289356101087154668176,
 120988182684941179162989138009770673280994886808806464,
 123623589890845097508490717126002431855234761733307424,
 386142715794105209851028738439641675834991707629557856,
 384061067229982538508132689892421342274024038770320,
 417307774905044957174323860990818286034064317939188368,
 484966944211507311452195498534144975831749874554633248,
 497311424917030524405318069707728247872977662975534800,
 25183134807763467997873976630041929341313784227306224,
 117135428148418589853245830185152930106869614932698112,
 108199338626906956802157604805350793258701129590373472,
 413964498615811197068778875359811512875342160948189280,
 389158307439263443118387203217072767478715563274485760,
 12000163126043117613265387707378468017193761960631024,
 30811377610290847753402962122611028531318955133901488,
 135598715738777367430560745408007114755371938984312896,
 39766180829837577089796208442428919744224333506412872,
 525108730747618784579274119765179200658422241291098472,
 104768447499094338287890895470712757144991859468320696,
 515752191670604730729556476617595342193665876093131504,
 478959030661924604763266167048374445392645923322854496,
 428904254125626855368817082905225577181387561769417824,
 386492098458337250004490226547134009987648557333879536,
 516101826224674815497056407690189270710890732158057568,
 404455232464712966233476301594131075098949548154856448,
 522068526229894593056853000981012703208278287841493712]
def readout (i : ℕ) := table.getD i 0
def err (A : Finset ℕ) := I.filter fun i => ¬Even (row i ∩ A).card

def kvOpts (w : ℕ → ℕ) (z : ℕ) : List ℕ :=
  if z < 2^171 then
    [z, z ^^^ ma, z ^^^ mb, z ^^^ ma ^^^ mb].filter
      (fun a => w a == 80)
  else []

theorem kvInside {w : ℕ → ℕ} {x z : ℕ} (hx : x < 2^171) (hw : w x = 80)
    (a b : Prop) [Decidable a] [Decidable b]
    (hz : z = x ^^^ (if a then ma else 0) ^^^ (if b then mb else 0)) :
    x ∈ kvOpts w z := by
  have hu : ma < 2^171 := by decide +kernel
  have hv : mb < 2^171 := by decide +kernel
  have lt : z < 2^171 := by
    rw [hz]
    refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx ?_) ?_ <;> split <;> first | assumption | exact Nat.two_pow_pos _
  unfold kvOpts
  rw [ite_eq_left lt, List.mem_filter]
  refine ⟨?_, by simp [hw]⟩
  have cn (m n : ℕ) : m ^^^ n ^^^ n = m := by rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  by_cases ha : a <;> by_cases hb : b
  · simp only [hz,ite_eq_left ha,ite_eq_left hb,List.mem_cons,List.not_mem_nil,or_false]
    right;right;right
    rw [Nat.xor_right_comm (x ^^^ ma) mb ma, cn,cn]
  · simp [hz,ha,hb,cn]
  · simp [hz,ha,hb,cn]
  · simp [hz,ha,hb]


def choices := kvOpts wt

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem columns : ∀ x ∈ D, mix readout (col x) =
    2^x ^^^ (if x = 167 then ma else 0) ^^^ (if x = 170 then mb else 0) := by
  decide +kernel

theorem candidate (A : Finset ℕ) (sub : A ⊆ D) (size : A.card = 80) :
    (∑ x ∈ A, 2^x : ℕ) ∈ choices (mix readout (err A)) := by
  have e := mix_linear readout row col A 167 170 ma mb
    (fun x hx => col_subset x (sub hx)) (fun x hx => mem_col x (sub hx))
    (fun x hx => columns x (sub hx))
  exact kvInside (w := wt) (sum_bound (m:=171) sub) ((wt_encode A sub).trans size)
    (167 ∈ A) (170 ∈ A) e

lemma card_difference {A B : Finset ℕ} (ha : A.card = 80) (hb : B.card = 80)
    (h : (A ∩ B).card = 40) : ((A \ B) ∪ (B \ A)).card = 80 := by
  have d : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ u v => (mem_sdiff.mp u).2 (mem_sdiff.mp v).1
  rw [card_union_of_disjoint d]
  have p := card_sdiff_add_card_inter A B
  have q := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at q
  omega


theorem wt_diff {A B : Finset ℕ} (ha : A ⊆ D) (hb : B ⊆ D) (sa : A.card = 80)
    (sb : B.card = 80) (ab : (A ∩ B).card = 40) :
    wt ((∑ x ∈ A, 2^x : ℕ) ^^^ (∑ x ∈ B, 2^x : ℕ)) = 80 := by
  rw [sum_xor, wt_encode _ (union_subset (Subset.trans sdiff_subset ha)
      (Subset.trans sdiff_subset hb))]
  exact card_difference sa sb ab
end KvX

namespace KvX

def labels (A B : Finset ℕ) : Prop :=
  A ⊆ D ∧ B ⊆ D ∧ A.card = 80 ∧ B.card = 80 ∧ (A ∩ B).card = 40

def enc (A B U : Finset ℕ) : Prop := Even (U ∩ A).card ∧ Even (U ∩ B).card

def gap (r : ℕ → Finset ℕ) (p : ℕ) : Finset ℕ :=
  r p \ ((K.filter fun i => owner i = p).biUnion r)

def changes (r : ℕ → Finset ℕ) : Finset ℕ := K.filter fun i => r i ≠ row i

def shape (r : ℕ → Finset ℕ) (A B : Finset ℕ) : Prop :=
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 175 ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap r p).card ∧ (gap r p).card ≤ 2) ∧
  (P.filter fun p => (gap r p).card = 2).card = 11 ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion (gap r)) → (r i).card = 2) ∧
  (∀ i ∈ I, enc A B (r i)) ∧
  labels A B ∧ ∀ p ∈ P, r p = row p

-- Column queries involve at most six rows, regardless of the size of K.
private def absent (p x : ℕ) : Prop := ∀ j ∈ col x, j ∈ K → owner j ≠ p

private instance (p x : ℕ) : Decidable (absent p x) := by
  unfold absent
  infer_instance

private def anchored (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ q ∈ col x, q ∈ P ∧ absent q x ∧ ∀ j ∈ S, owner j ≠ q

private instance (S : Finset ℕ) (x : ℕ) : Decidable (anchored S x) := by
  unfold anchored
  infer_instance

private def oldGap (p : ℕ) : Finset ℕ := (tab p).filter (absent p)

def locked (S : Finset ℕ) (i : ℕ) : Prop :=
  (∀ j ∈ S, owner j = owner i → j = i) ∧
  (∀ x ∈ tab i, owner i ∈ col x ∧
    (∀ j ∈ col x, j ∈ K → owner j = owner i → j = i) ∧
    ((∃ j ∈ col x, j ∈ K ∧ j ∉ S ∧ 2 < (tab j).card) ∨ anchored S x)) ∧
  ((oldGap (owner i)).card = 1 ∨ (tab i).card = 2 ∧ ∃ x ∈ tab i, anchored S x)

instance lockedDec (S : Finset ℕ) (i : ℕ) : Decidable (locked S i) := by
  unfold locked
  infer_instance

private theorem p_mem_I {p : ℕ} (hp : p ∈ P) : p ∈ I :=
  Finset.mem_range.mpr ((Finset.mem_range.mp hp).trans (by decide : 28 < 175))

private theorem k_mem_I {i : ℕ} (hi : i ∈ K) : i ∈ I :=
  Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2

theorem no_lock (r : ℕ → Finset ℕ) (A B : Finset ℕ) (h : shape r A B)
    (hd : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (gap r p) (gap r q))
    (i : ℕ) (hi : i ∈ changes r) : ¬ locked (changes r) i := by
  obtain ⟨_, _, _, _, gaps, _, child, siblings, touch, _, _, parents⟩ := h
  obtain ⟨hik, hne⟩ := Finset.mem_filter.mp hi
  obtain ⟨hp, hsub, _, _⟩ := child i hik
  have hid : ∀ x ∈ tab i, x ∈ D := by
    rw [← row_tab i (k_mem_I hik)]
    exact fun _ hx => (Finset.mem_filter.mp hx).1
  have fixed (j : ℕ) (hj : j ∈ K) (hj' : j ∉ changes r) : r j = row j :=
    Classical.byContradiction fun ne => hj' (Finset.mem_filter.mpr ⟨hj, ne⟩)
  -- A gap in a family of unchanged children persists.
  have persist (x : ℕ) (hx : x ∈ D) (ha : anchored (changes r) x) :
      ∃ q ∈ P, q ≠ owner i ∧ x ∈ gap r q := by
    obtain ⟨q, hq, hqp, hg, hstable⟩ := ha
    refine ⟨q, hqp, (hstable i hi).symm, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · rw [parents q hqp]
      exact (mem_col x hx q (p_mem_I hqp)).mpr hq
    · intro hc
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨hjk, ho⟩ := Finset.mem_filter.mp hj
      rw [fixed j hjk (fun hj' => hstable j hj' ho)] at hxj
      exact hg j ((mem_col x hx j (k_mem_I hjk)).mp hxj) hjk ho
  have two (j : ℕ) (hj : j ∈ K) (p : ℕ) (hp' : p ∈ P) (x : ℕ)
      (hxj : x ∈ r j) (hxg : x ∈ gap r p) : (r j).card = 2 :=
    touch j hj (fun dis => Finset.disjoint_left.mp dis hxj (Finset.mem_biUnion.mpr ⟨p,hp',hxg⟩))
  rintro ⟨unique, safe, finish⟩
  have unchanged (j : ℕ) (hj : j ∈ K) (ho : owner j = owner i) (hne' : j ≠ i) :
      r j = row j := fixed j hj (fun hchg => hne' (unique j hchg ho))
  -- Each removed old point would become a forbidden new gap.
  have keep : tab i ⊆ r i := by
    intro x hxi
    have hx := hid x hxi
    obtain ⟨hpar, only, block⟩ := safe x hxi
    by_contra hn
    have lost : x ∈ gap r (owner i) := by
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [parents _ hp]
        exact (mem_col x hx _ (p_mem_I hp)).mpr hpar
      · intro hc
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hc
        obtain ⟨hjk, ho⟩ := Finset.mem_filter.mp hj
        have ne : j ≠ i := by rintro rfl; exact hn hxj
        rw [unchanged j hjk ho ne] at hxj
        exact ne (only j ((mem_col x hx j (k_mem_I hjk)).mp hxj) hjk ho)
    rcases block with ⟨j, hj, hjk, hj', hbig⟩ | ha
    · have eq := fixed j hjk hj'
      have hxj : x ∈ r j := eq.symm ▸ (mem_col x hx j (k_mem_I hjk)).mpr hj
      have ht := two j hjk _ hp x hxj lost
      rw [eq, row_tab j (k_mem_I hjk)] at ht
      exact (Nat.ne_of_gt hbig) ht
    · obtain ⟨q, hq, hnq, hqgap⟩ := persist x hx ha
      exact Finset.disjoint_left.mp (hd q hq _ hp hnq) hqgap lost
  apply hne
  rw [row_tab _ (k_mem_I hik)]
  rcases finish with hsmall | ⟨hpair, x, hx, ha⟩
  · have shrink : gap r (owner i) ⊆ oldGap (owner i) := by
      intro x hx
      obtain ⟨hxp, hxc⟩ := Finset.mem_sdiff.mp hx
      rw [parents _ hp] at hxp
      have hxD : x ∈ D := (Finset.mem_filter.mp hxp).1
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [← row_tab _ (p_mem_I hp)]
        exact hxp
      · intro j hj hjk ho
        apply hxc
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hjk, ho⟩, ?_⟩
        have hxj := (mem_col x hxD j (k_mem_I hjk)).mpr hj
        by_cases e : j = i
        · subst j
          apply keep
          rwa [← row_tab _ (k_mem_I hik)]
        · rwa [unchanged j hjk ho e]
    have hg : gap r (owner i) = oldGap (owner i) :=
      Finset.eq_of_subset_of_card_le shrink (hsmall.symm ▸ (gaps _ hp).2.2.1)
    refine Finset.Subset.antisymm ?_ keep
    intro x hxi
    have hxp := hsub hxi
    rw [parents _ hp] at hxp
    have hxD : x ∈ D := (Finset.mem_filter.mp hxp).1
    by_contra hn
    have miss : x ∈ oldGap (owner i) := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rwa [← row_tab _ (p_mem_I hp)]
      · intro j hj hjk ho
        have hxj := (mem_col x hxD j (k_mem_I hjk)).mpr hj
        by_cases e : j = i
        · subst j
          exact hn ((row_tab i (k_mem_I hik)) ▸ hxj)
        · rw [← unchanged j hjk ho e] at hxj
          exact Finset.disjoint_left.mp (siblings j hjk i hik e ho) hxj hxi
    rw [← hg] at miss
    exact (Finset.mem_sdiff.mp miss).2
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hik, rfl⟩, hxi⟩)
  · obtain ⟨q, hq, _, hgap⟩ := persist x (hid x hx) ha
    exact (Finset.eq_of_subset_of_card_le keep
      (by rw [hpair, two i hik q hq x (keep hx) hgap])).symm

def survivors : List (ℕ × ℕ × ℕ) := [
  (35,56,141),
  (35,99,158),
  (38,102,166),
  (39,71,159),
  (39,99,132),
  (40,56,76),
  (41,67,97),
  (47,57,113),
  (49,130,169),
  (51,138,157),
  (52,62,134),
  (55,93,152),
  (55,95,153),
  (56,57,84),
  (56,76,152),
  (56,139,142),
  (59,71,91),
  (61,66,113),
  (61,68,163),
  (61,130,172),
  (65,127,153),
  (70,81,126),
  (72,84,159),
  (74,83,94),
  (82,119,159),
  (89,143,161),
  (99,165,170),
  (103,164,174),
  (114,134,141),
  (123,142,167),
  (158,169,173)]

end KvX


namespace KvX
open Finset KuX

theorem ordered {A : Finset ℕ} (hk : A ⊆ K) (hc : A.card = 3) :
    ∃ i ∈ K, ∃ j ∈ K, ∃ k ∈ K, i < j ∧ j < k ∧ A = {i,j,k} := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hc
  have ha : a ∈ K := hk (by simp)
  have hb : b ∈ K := hk (by simp)
  have hc : c ∈ K := hk (by simp)
  by_cases h : a < b
  · by_cases g : b < c
    · exact ⟨a,ha,b,hb,c,hc,h,g,rfl⟩
    by_cases f : a < c
    · refine ⟨a,ha,c,hc,b,hb,f,by omega,?_⟩
      ext x
      simp [or_comm]
    · refine ⟨c,hc,a,ha,b,hb,by omega,h,?_⟩
      ext x
      simp [or_left_comm, or_comm]
  · by_cases g : a < c
    · refine ⟨b,hb,a,ha,c,hc,by omega,g,?_⟩
      ext x
      simp [or_left_comm]
    by_cases f : b < c
    · refine ⟨b,hb,c,hc,a,ha,f,by omega,?_⟩
      ext x
      simp [or_left_comm, or_comm]
    · refine ⟨c,hc,b,hb,a,ha,by omega,by omega,?_⟩
      ext x
      simp [or_left_comm, or_comm]

def pool3 (i j k : ℕ) : List ℕ :=
  choices 0 ++ choices (readout i) ++ choices (readout j) ++ choices (readout k) ++
  choices (readout i ^^^ readout j) ++ choices (readout i ^^^ readout k) ++
  choices (readout j ^^^ readout k) ++ choices (readout i ^^^ readout j ^^^ readout k)

theorem sub_choices {i j k : ℕ} (hij : i < j) (hjk : j < k) {A : Finset ℕ}
    (hs : A ⊆ D) (hc : A.card = 80) (he : err A ⊆ {i,j,k}) :
    (∑ x ∈ A, 2^x : ℕ) ∈ pool3 i j k := by
  have h := candidate A hs hc
  have t : err A = ({i,j,k} : Finset ℕ).filter (· ∈ err A) := by
    ext x
    rw [mem_filter]
    exact ⟨fun hx => ⟨he hx, hx⟩, fun hx => hx.2⟩
  rw [t] at h
  have ij : i ≠ j := ne_of_lt hij
  have jk : j ≠ k := ne_of_lt hjk
  have ik : i ≠ k := ne_of_lt (lt_trans hij hjk)
  simp only [pool3, List.mem_append, Nat.xor_assoc]
  by_cases hi : i ∈ err A <;> by_cases hj : j ∈ err A <;> by_cases hk : k ∈ err A <;>
    simp [Finset.filter_insert, Finset.filter_singleton, hi, hj, hk,
      mix_insert, mix_singleton, mix_empty, ij, jk, ik] at h <;>
    simp only [h, true_or, or_true]

end KvX


namespace KvX
open KuX Finset

/- Each entry carries the entire error set together with one possible
   171-bit indicator. Only pairs of entries in this list need comparing. -/
private def tinyList : List (Finset ℕ × ℕ) := [
  (∅, 1947006162945369443858205634890126033527866820221024),
  (∅, 2063601801628052184547496431593899081823338441778896),
  ({30,128}, 610889910811137549231081348748872724819943713938160),
  ({36,114}, 1044124929420403138351266466727911493895299419429616),
  ({40,152}, 1920289103661472169360475314567315981715660217384560),
  ({46,164}, 1736235921537789544958431077369247538077635163544304),
  ({51,119}, 1569110538191017804316636255962067788262186116054112),
  ({59,144}, 618410011250412085622942330860606450871628963899024),
  ({60,70}, 1489877113884643841663472514478327790566378647148640),
  ({76,110}, 211462908240205499935208549798398895735580305259623),
  ({85,144}, 593965122156483977233993309377824780692724282901200),
  ({87,100}, 1552814466765895554124108784641114890906308599169744),
  ({88,105}, 1759113269403778397589433623569594163674888405908576),
  ({95,109}, 1739192671407352749170166137047169640203953542879984),
  ({102,146}, 683257877776938267292435391824062669871674177486519),
  ({105,122}, 428421748749477348067375885880027890366864699555568),
  ({111,167}, 453716739642846499130567360285928599686027022129448),
  ({127,168}, 1710569592718067534913310910560214718831968779282064),
  ({128,133}, 1758382406863053261576663123985308102148524798426800),
  ({129,140}, 632923041453976605571284512938289207117114989471447),
  ({133,135}, 1709962713931143831966873802225105582947231046346448),
  ({138,166}, 2113377213019742182413262844379233725864457099237736),
  ({139,148}, 611792968878012910729981690118585908527776342605552),
  ({139,148}, 1716767884510515385643524570353231974149161375278736),
  ({140,170}, 1501654527700671867692099096994211158714656824842999)]

private def tinyKeep (s : Finset ℕ) (z : ℕ) : Bool :=
  (choices z).all (fun w => decide ((s, w) ∈ tinyList))

private theorem tinyZero : tinyKeep ∅ 0 = true := by decide +kernel

private theorem tinyOne :
    (List.range' 28 147).all (fun i => tinyKeep {i} (readout i)) = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem tinyTwo :
    (List.range' 28 147).all (fun j =>
      (List.range' 28 (j-28)).all (fun i =>
        tinyKeep {i,j} (readout i ^^^ readout j))) = true := by
  decide +kernel

private theorem tinyCovered {s : Finset ℕ} (hs : s ⊆ K) (hc : s.card ≤ 2) :
    tinyKeep s (mix readout s) = true := by
  have rangeK {i : ℕ} (hi : i ∈ s) : i ∈ List.range' 28 147 :=
    List.mem_range'_1.mpr (Finset.mem_Ico.mp (hs hi))
  by_cases h2 : s.card = 2
  · obtain ⟨i, j, ne, rfl⟩ := Finset.card_eq_two.mp h2
    have hi := rangeK (show i ∈ ({i,j} : Finset ℕ) by simp)
    have hj := rangeK (show j ∈ ({i,j} : Finset ℕ) by simp)
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [mix_pair readout ne]
      have l := (List.mem_range'_1.mp hi).1
      exact List.all_eq_true.mp (List.all_eq_true.mp tinyTwo j hj) i
        (List.mem_range'_1.mpr ⟨l, by omega⟩)
    · rw [Finset.pair_comm i j, mix_pair readout ne.symm]
      have l := (List.mem_range'_1.mp hj).1
      exact List.all_eq_true.mp (List.all_eq_true.mp tinyTwo i hi) j
        (List.mem_range'_1.mpr ⟨l, by omega⟩)
  by_cases h1 : s.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
    rw [mix_singleton]
    exact List.all_eq_true.mp tinyOne i (rangeK (Finset.mem_singleton_self i))
  have h0 := Finset.card_eq_zero.mp (show s.card = 0 by omega)
  rw [h0,mix_empty]
  exact tinyZero

private theorem tinyMem {A : Finset ℕ} (ha : A ⊆ D) (sa : A.card = 80)
    (ea : err A ⊆ K) (ca : (err A).card ≤ 2) :
    (err A, (∑ x ∈ A, 2^x : ℕ)) ∈ tinyList := by
  have h := tinyCovered ea ca
  unfold tinyKeep at h
  exact of_decide_eq_true (List.all_eq_true.mp h _ (candidate A ha sa))

set_option maxHeartbeats 2000000 in
private theorem tinyPairs :
    tinyList.all (fun a => tinyList.all (fun b =>
      decide ((a.1 ∪ b.1).card ≤ 3 → wt (a.2 ^^^ b.2) = 80 →
        a.1 ∪ b.1 = {139,148}))) = true := by
  decide +kernel

theorem tiny {A B : Finset ℕ} (ha : A ⊆ D) (hb : B ⊆ D)
    (sa : A.card = 80) (sb : B.card = 80) (ab : (A ∩ B).card = 40)
    (ea : err A ⊆ K) (eb : err B ⊆ K)
    (ca : (err A).card ≤ 2) (cb : (err B).card ≤ 2)
    (cu : (err A ∪ err B).card ≤ 3) : err A ∪ err B = {139,148} := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp tinyPairs _ (tinyMem ha sa ea ca))
    _ (tinyMem hb sb eb cb)
  exact of_decide_eq_true h cu (wt_diff ha hb sa sb ab)

end KvX


namespace KvX
open Finset KuX

def bins : List (List ℕ) := [[78,153],
 [30,128,133,135],
 [125,142],
 [59,85,144,147],
 [130,162],
 [36,114],
 [60,70,88,105,122],
 [34,38],
 [31,58,66,157],
 [71,80,83],
 [76,91,110,163],
 [55,95,109,124],
 [64,77,131],
 [104,106,165],
 [],
 [84,87,100],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [37,54],
 [123],
 [],
 [111,167],
 [43,47,120,159],
 [],
 [117,118],
 [158],
 [150],
 [112,151],
 [44],
 [72,108,134],
 [89],
 [39,46,73,164],
 [141],
 [33,41,53],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [62,94],
 [40,152,171],
 [99,145,161],
 [82,101,103,121,126],
 [57,63],
 [81,115],
 [90,98],
 [173],
 [79],
 [48,74,139,148],
 [93,160],
 [56,154],
 [32,96],
 [],
 [29,42,97,116],
 [129,140,170],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [113,169],
 [67,149],
 [68,86,155],
 [],
 [49],
 [35,107],
 [50,69,156],
 [51,75,119],
 [28,61,102,146],
 [137],
 [45,92,136],
 [52],
 [65,127,168,172],
 [],
 [143,174],
 [132,138,166]]
def keyOf (z : ℕ) := z >>> 171
def groupOf (z : ℕ) : List ℕ := bins.getD (keyOf z) []

def screen (i j k : ℕ) : Bool :=
  let z := readout i ^^^ readout j ^^^ readout k
  (choices z).all fun a =>
    (pool3 i j k).all fun b =>
      !(wt (a ^^^ b) == 80) || survivors.contains (i,j,k)

def sweep (j : ℕ) : Bool :=
  (List.range (j-28)).all fun d =>
    let i := d+28
    (groupOf (readout i ^^^ readout j)).all fun k =>
      decide (k ≤ j) || screen i j k

def partScan (l m : ℕ) : Bool :=
  (List.range m).all fun d => sweep (d+l)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma bucket_self : ∀ k ∈ K, k ∈ groupOf (readout k) := by decide +kernel

lemma choices_low {a z : ℕ} (h : a ∈ choices z) : z < 2^171 := by
  by_contra bad
  unfold choices kvOpts at h
  rw [ite_eq_right bad] at h
  simp at h

lemma hits_bucket {z k : ℕ} (hk : k ∈ K) (hu : z ^^^ readout k < 2^171) :
    k ∈ groupOf z := by
  have eq := Nat.shiftRight_eq_zero _ _ hu
  rw [Nat.shiftRight_xor_distrib] at eq
  have e : keyOf z = keyOf (readout k) := by
    have p := congrArg (fun n => n ^^^ (readout k >>> 171)) eq
    simpa only [keyOf, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using p
  unfold groupOf
  rw [e]
  exact bucket_self k hk

theorem use_part {l m j : ℕ} (h : partScan l m = true) (lo : l ≤ j) (hi : j < l+m) :
    sweep j = true := by
  have e := List.all_eq_true.mp h (j-l) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel lo] using e

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem sweep0 : partScan 28 20 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem sweep1 : partScan 48 13 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem sweep2 : partScan 61 12 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem sweep3 : partScan 73 11 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem sweep4 : partScan 84 10 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem sweep5 : partScan 94 10 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem sweep6 : partScan 104 10 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem sweep7 : partScan 114 10 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem sweep8 : partScan 124 11 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem sweep9 : partScan 135 13 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem sweep10 : partScan 148 13 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem sweep11 : partScan 161 14 = true := by decide +kernel

theorem all_sweeps (j : ℕ) (hj : j ∈ K) : sweep j = true := by
  have hv : 28 ≤ j ∧ j < 175 := mem_Ico.mp hj
  by_cases b0 : j < 48
  · exact use_part sweep0 (by omega) (by omega)
  by_cases b1 : j < 61
  · exact use_part sweep1 (by omega) (by omega)
  by_cases b2 : j < 73
  · exact use_part sweep2 (by omega) (by omega)
  by_cases b3 : j < 84
  · exact use_part sweep3 (by omega) (by omega)
  by_cases b4 : j < 94
  · exact use_part sweep4 (by omega) (by omega)
  by_cases b5 : j < 104
  · exact use_part sweep5 (by omega) (by omega)
  by_cases b6 : j < 114
  · exact use_part sweep6 (by omega) (by omega)
  by_cases b7 : j < 124
  · exact use_part sweep7 (by omega) (by omega)
  by_cases b8 : j < 135
  · exact use_part sweep8 (by omega) (by omega)
  by_cases b9 : j < 148
  · exact use_part sweep9 (by omega) (by omega)
  by_cases b10 : j < 161
  · exact use_part sweep10 (by omega) (by omega)
  exact use_part sweep11 (by omega) (by omega)
end KvX

namespace KvX

private theorem locked_anti {S T : Finset ℕ} {i : ℕ} (sub : S ⊆ T)
    (h : locked T i) : locked S i := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨fun j hj => h1 j (sub hj), ?_, ?_⟩
  · intro x hx
    obtain ⟨h4,h5,h6⟩ := h2 x hx
    refine ⟨h4,h5,?_⟩
    rcases h6 with ⟨j,hc,hk,hj,hb⟩ | ⟨q,hc,hq,he,hu⟩
    · exact Or.inl ⟨j,hc,hk,fun hs => hj (sub hs),hb⟩
    · exact Or.inr ⟨q,hc,hq,he,fun j hj => hu j (sub hj)⟩
  · rcases h3 with h | ⟨ht,x,hx,q,hc,hq,he,hu⟩
    · exact Or.inl h
    · exact Or.inr ⟨ht,x,hx,q,hc,hq,he,fun j hj => hu j (sub hj)⟩

-- Removing these ten indices protects row 139. Adding any one of them
-- to the exceptional pair leaves row 148 protected.
private def exceptions : Finset ℕ := {42,99,109,116,121,123,126,128,137,138}

private theorem lock_first : locked (K \ exceptions) 139 := by decide +kernel

private theorem lock_second : locked (({139,148} : Finset ℕ) ∪ exceptions) 148 := by
  decide +kernel

theorem stop2 {S : Finset ℕ} (free : ∀ i ∈ S, ¬ locked S i) (hk : S ⊆ K)
    (hc : S.card ≤ 3) (sub : ({139,148} : Finset ℕ) ⊆ S) : False := by
  by_cases h : S ⊆ K \ exceptions
  · exact free 139 (sub (by decide)) (locked_anti h lock_first)
  obtain ⟨x,hx,hn⟩ := Finset.not_subset.mp h
  have hxe : x ∈ exceptions := by
    by_contra he
    exact hn (Finset.mem_sdiff.mpr ⟨hk hx,he⟩)
  have hxne : x ∉ ({139,148} : Finset ℕ) :=
    Finset.disjoint_left.mp (by decide : Disjoint exceptions ({139,148} : Finset ℕ)) hxe
  have hfull : insert x ({139,148} : Finset ℕ) = S := by
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hx sub) ?_
    rw [Finset.card_insert_of_notMem hxne]
    exact hc.trans (by decide)
  apply free 148 (sub (by decide))
  apply locked_anti _ lock_second
  rw [← hfull]
  exact Finset.insert_subset (Finset.mem_union_right _ hxe) Finset.subset_union_left

private def blocked (t : ℕ × ℕ × ℕ) : Prop :=
  locked {t.1, t.2.1, t.2.2} t.1

private instance (t : ℕ × ℕ × ℕ) : Decidable (blocked t) := by
  unfold blocked
  infer_instance

private theorem lock_all : ∀ t ∈ survivors, blocked t := by
  decide +kernel

theorem stop3 {S : Finset ℕ} (free : ∀ i ∈ S, ¬ locked S i)
    {i j k : ℕ} (hs : S = {i,j,k}) (ht : (i,j,k) ∈ survivors) : False := by
  subst S
  exact free i (Finset.mem_insert_self _ _) (lock_all _ ht)

end KvX


namespace KvX
open Finset KuX

lemma full_pattern {A B S : Finset ℕ}
    (ha : A ⊆ D) (hb : B ⊆ D) (sa : A.card = 80) (sb : B.card = 80)
    (ab : (A ∩ B).card = 40) (ea : err A = S) (eb : err B ⊆ S)
    (hk : S ⊆ K) (sc : S.card = 3) (free : ∀ i ∈ S, ¬ locked S i) : False := by
  obtain ⟨i,hi,j,hj,k,hk',ij,jk,eq⟩ := ordered hk sc
  have ma' := candidate A ha sa
  have mk : mix readout (err A) = readout i ^^^ readout j ^^^ readout k := by
    rw [ea,eq,mix_insert readout (by simp [ne_of_lt ij,ne_of_lt (ij.trans jk)] :
      i ∉ ({j,k} : Finset ℕ)),mix_pair _ (ne_of_lt jk),Nat.xor_assoc]
  rw [mk] at ma'
  rw [eq] at eb
  have mb' := sub_choices ij jk hb sb eb
  have bi := (mem_Ico.mp hi).1
  have hit := hits_bucket hk' (choices_low ma')
  have test := List.all_eq_true.mp (all_sweeps j hj) (i-28)
    (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel bi] at test
  have h := List.all_eq_true.mp test k hit
  have seen : screen i j k = true := by
    simpa only [decide_eq_false (not_le_of_gt jk), Bool.false_or] using h
  have win := List.all_eq_true.mp (List.all_eq_true.mp seen _ ma') _ mb'
  have keep : (i,j,k) ∈ survivors := by
    simpa only [wt_diff ha hb sa sb ab, beq_self_eq_true, Bool.not_true, Bool.false_or,
      List.contains_iff_mem] using win
  exact stop3 free eq keep

lemma all_errors {r : ℕ → Finset ℕ} {A B : Finset ℕ} (h : shape r A B) :
    err A ∪ err B ⊆ changes r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,he,_,hp⟩ := h
  intro i hi
  have hi' : i ∈ I ∧ ¬enc A B (row i) := by
    rcases mem_union.mp hi with hv|hv
    · exact ⟨(mem_filter.mp hv).1,fun u => (mem_filter.mp hv).2 u.1⟩
    · exact ⟨(mem_filter.mp hv).1,fun u => (mem_filter.mp hv).2 u.2⟩
  have ne : r i ≠ row i := fun e => hi'.2 (e ▸ he i hi'.1)
  have np : 28 ≤ i := Nat.le_of_not_gt (fun ht => ne (hp i (mem_range.mpr ht)))
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨np,mem_range.mp hi'.1⟩,ne⟩

lemma result (r : ℕ → Finset ℕ) (A B : Finset ℕ) (h : shape r A B)
    (hd : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (gap r p) (gap r q)) :
    4 ≤ (changes r).card := by
  by_contra! hl
  have hc : (changes r).card ≤ 3 := by omega
  have free := no_lock r A B h hd
  have hk : changes r ⊆ K := filter_subset _ _
  have he := all_errors h
  have ea : err A ⊆ changes r := Subset.trans subset_union_left he
  have eb : err B ⊆ changes r := Subset.trans subset_union_right he
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨ha,hb,sa,sb,ab⟩,_⟩ := h
  by_cases ca : (err A).card ≤ 2
  · by_cases cb : (err B).card ≤ 2
    · have e := tiny ha hb sa sb ab (Subset.trans ea hk) (Subset.trans eb hk)
        ca cb ((card_le_card he).trans hc)
      rw [e] at he
      exact stop2 free hk hc he
    have e := eq_of_subset_of_card_le eb (by omega)
    have p := card_le_card eb
    exact full_pattern hb ha sb sa (by rw [inter_comm];exact ab) e ea hk (by omega) free
  have e := eq_of_subset_of_card_le ea (by omega)
  have p := card_le_card ea
  exact full_pattern ha hb sa sb ab e eb hk (by omega) free
end KvX

theorem Conjectures.TriangleLogSaving.Ku03 : (open scoped Classical in
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 49015477768323113037693431032479005366124546488577395532876866348182464089039892595634842680280456982072754497318181909695750610079724134915354948163829532967745915050510842869726299290518533365589265300354211524454307310412393239900248180570514643611325489151810015883347030248500034381248294938729835242182588619059866131673238148097360387487502582612979532269689901445553443169542043022117901614751132132493125466845788887399511230601498184568777859750881213485856592474608501633625485228719414083440115436977579640326321494625918691237169599324710576970910273521141340719057952938950464220245381880281372963860378160127726537233278582462540746316742927158572723518895096552697698984448066712353835570223812906106062401658168667651565629802856289892297391463259252623660759903182556905994707792936486988670832773634536161387453685001641152430103220422584823323835646471361720555687579504353550339075486133416757658620240375444484998672181844816852006535340410213566680241949239509245611734664268804348213037404343543608399288780454690908191090478877558691537310894578288322389629697322243650589806613317417973143064925650735492051539679600300794962469745327021774626811428159978185390114648459989788486820435941566497625308872478569682427091985066199677960102444587830029526078755607871530787912864607162261788417906511078240990695986085596530032454461470994939990341044326548568896570608142867752363420406829903970240591044075051346174843115465880682404773750068125368960442384644740859679148278712220428463100108288505912877638696183018802098807696087702665099015325252587936763943299265989261828902417865471654713757508097605319340369557186426926340798012753801217482442877619322060201653753693832117947791150334842098355765649714171829024854305798083270641584542310395878760834410419945150637587394844646880894047082852649309727143174382492571785119220380713959502828353128239718735327009650928234998024649936136929244103171122988291859233181782788264192205528232027057343713599704862892659284270616566606125773745061690379077536847411315944883050841975432960169159053083159265780186872858672333772838893116820206622452277340912123097444027017050301849502579282981455506842345988563828517157844327641633394527283868732259092863458705405299932015267924257618168771517283272238507048051425968028986654822073627321269687984833499359813993254954245647387169886618913776851544176151971009382634108601265498827568863319676399621559986596268710162343725661022325307084552
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let owners : ℕ := 219151937311367379564705556346639543638763007892009270922078541597845020528476914039519005336102284079626743096704291625101243637521580887622224600280353785284409065386856759368630674327650254132650830049856011131384727086756778574880079255009521421296426205415456
let owner := fun i : ℕ => (owners / 2^(5*i)) % 32
let P := Finset.range 28
let K := Finset.Ico 28 175
let labels := fun A B : Finset ℕ => A ⊆ D ∧ B ⊆ D ∧ A.card = 80 ∧ B.card = 80 ∧ (A ∩ B).card = 40
let enc := fun A B U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let shape := fun (r : ℕ → Finset ℕ) (A B : Finset ℕ) =>
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 175 ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (P.filter fun p => (gap p).card = 2).card = 11 ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
  (∀ i ∈ I, enc A B (r i)) ∧
  labels A B ∧ ∀ p ∈ P, r p = row p
∀ r A B, shape r A B →
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (gap p) (gap q)) →
  4 ≤ (K.filter fun i => r i ≠ row i).card) := by
  exact KvX.result
