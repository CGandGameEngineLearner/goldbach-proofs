import Mathlib

namespace Of06Refute

abbrev Tuple6 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def of06Tape : ℕ :=
  42882158278272245206145695092341156403660429561207476491625895752242165522945756696018230409974341125148045698009406393638226550736476580190131101500489828218457832321579624457184952244868966655812508442115022701423624696381022461508875864503891145046032156381465689105410984226832080074919877793762991364257955702837658089170667801542059078281368693350665756886136579475840568827858144963327892125530717457558699940358740963447319394162075870783531453173865867183058700480859617439203004484857304332384862856250173289290627894038271886198327515455965241369254640722433054778927249056793501678912529434897257126275120864714051280951173036307848896674391779072934640708833169722330313319783947566478200491960917987250143273300654091698266244800719436673353138056652417105181552762297150439276340588424124286322901868186797484123344508734244978809564506827561124182523689420203080442606461136135107241663772084887155142734698002155797163078899121241858540026488684478912674202109437973377873294999744232591213092998250635771134220536837083600850045340477054247132368028778240408593897507420548197462671097780432044390574636753972951273225497555862327821026229494214731074544412639619560755642884242306002035357827924661979284484675132526172077216780666093751924467746296342827118328715277085252550197267823286395833922662377131329320571461693153192336535515851615841981732921143666930476694169715444850643900032466903984185815873591932958589301680186820290563359288024837916853651472778483637823242158533629836230210786349216955789216891293231117439323911036575658746780426133636012828205375009789801117639853023427363456924021866194928130412428171421061475169102634133029256573148141675455406764196609402023581836226897683156633228287629675523974546980349776143721656594446360872291358126263335122562842222152479775553766322772435924952158204850109584797636195312471328028735849700950269049670447916687996279774939870789804354606021187869314885176479972235626838159271351914570826630017613537175060087572132283695896198026311692959578502796330144925279285225842560773030336277532383031493186952536075628445556846324345633129379558211218738018707051823868408873265066947897334102353946809567900117151740909321264407589612729029029751735262630523017869276070569281564394645714062969121649444685036539696832228735531566432045789670016328387388435171611735945423397478786288352503990235806712829889906078626681393135808675209826327596575861923355098531766892012293262474153217

def bytes6 : List Tuple6 := [
  (1, 13, 23, 29, 30, 0), (2, 17, 23, 29, 31, 0), (1, 2, 27, 30, 83, 172), (1, 2, 27, 31, 80, 173), (6, 13, 20, 32, 33, 0), (5, 11, 20, 32, 34, 0),
  (5, 13, 28, 33, 93, 175), (5, 13, 28, 34, 123, 176), (7, 12, 24, 35, 36, 0), (7, 17, 21, 35, 37, 0), (4, 17, 24, 36, 90, 136), (4, 17, 24, 37, 91, 164),
  (2, 19, 20, 38, 39, 0), (4, 14, 20, 38, 40, 0), (4, 19, 21, 39, 92, 149), (4, 19, 21, 40, 143, 150), (9, 18, 27, 41, 42, 0), (9, 13, 22, 41, 43, 0),
  (5, 13, 27, 42, 94, 124), (5, 13, 27, 43, 95, 174), (1, 14, 24, 44, 45, 0), (5, 14, 23, 44, 95, 160), (5, 18, 24, 45, 96, 138), (8, 17, 20, 46, 47, 0),
  (8, 18, 24, 46, 139, 165), (9, 17, 24, 47, 109, 166), (6, 16, 23, 48, 49, 0), (6, 17, 22, 48, 136, 155), (5, 16, 22, 49, 94, 156), (3, 16, 26, 50, 51, 0),
  (3, 13, 25, 50, 123, 167), (8, 13, 26, 51, 105, 125), (8, 15, 27, 52, 53, 0), (8, 14, 28, 52, 127, 175), (6, 15, 28, 53, 98, 177), (7, 15, 26, 54, 55, 0),
  (7, 19, 22, 54, 144, 156), (6, 19, 26, 55, 99, 145), (4, 11, 22, 56, 57, 0), (10, 11, 23, 56, 112, 161), (10, 14, 22, 57, 113, 128), (10, 17, 25, 58, 59, 0),
  (10, 18, 28, 58, 140, 177), (7, 17, 28, 59, 103, 175), (3, 17, 22, 60, 61, 0), (5, 17, 27, 60, 97, 172), (5, 19, 22, 61, 96, 146), (7, 13, 20, 62, 63, 0),
  (3, 13, 21, 62, 86, 151), (3, 18, 20, 63, 87, 140), (9, 19, 23, 64, 65, 0), (4, 19, 21, 64, 90, 152), (4, 18, 23, 65, 92, 139), (9, 16, 28, 66, 67, 0),
  (9, 14, 24, 66, 129, 165), (2, 16, 24, 67, 83, 164), (3, 19, 27, 68, 69, 0), (3, 12, 26, 68, 119, 169), (6, 12, 27, 69, 100, 120), (10, 13, 27, 70, 71, 0),
  (9, 13, 24, 70, 110, 164), (9, 12, 27, 71, 111, 119), (5, 15, 25, 72, 73, 0), (8, 15, 22, 72, 106, 155), (8, 12, 25, 73, 107, 121), (8, 19, 21, 74, 75, 0),
  (10, 19, 22, 74, 112, 157), (10, 15, 21, 75, 113, 131), (6, 19, 24, 76, 77, 0), (6, 14, 22, 76, 127, 156), (5, 19, 22, 77, 93, 158), (5, 14, 26, 78, 79, 0),
  (5, 12, 27, 78, 122, 173), (3, 14, 27, 79, 88, 174), (1, 2, 28, 81, 84, 178), (1, 2, 28, 82, 85, 179), (1, 11, 21, 80, 115, 151), (1, 11, 22, 81, 116, 156),
  (1, 11, 22, 82, 117, 155), (1, 15, 21, 81, 132, 152), (1, 15, 22, 80, 131, 157), (2, 12, 26, 83, 121, 170), (2, 16, 27, 84, 134, 174), (2, 18, 23, 83, 138, 162),
  (2, 18, 23, 85, 140, 163), (3, 11, 21, 88, 118, 152), (3, 11, 21, 89, 117, 149), (3, 13, 24, 89, 124, 165), (3, 13, 25, 87, 126, 168), (3, 13, 28, 88, 125, 177),
  (3, 14, 23, 86, 129, 161), (3, 14, 27, 89, 130, 173), (3, 14, 28, 87, 128, 178), (3, 18, 28, 86, 139, 175), (3, 18, 28, 89, 142, 179), (4, 12, 28, 91, 119, 175),
  (4, 13, 24, 92, 125, 166), (4, 13, 26, 91, 124, 171), (4, 13, 26, 90, 123, 170), (4, 17, 27, 92, 137, 174), (4, 18, 20, 90, 138, 147), (4, 18, 20, 91, 142, 148),
  (5, 13, 20, 97, 125, 148), (5, 13, 28, 96, 126, 179), (5, 14, 21, 94, 129, 149), (5, 14, 21, 93, 127, 153), (5, 14, 23, 96, 128, 163), (5, 14, 23, 97, 130, 162),
  (5, 17, 28, 94, 136, 177), (5, 18, 23, 93, 142, 161), (5, 18, 24, 95, 140, 164), (5, 18, 28, 97, 141, 178), (5, 19, 21, 95, 145, 151), (5, 19, 21, 97, 144, 154),
  (6, 12, 27, 101, 121, 172), (6, 14, 21, 100, 128, 154), (6, 14, 21, 99, 130, 152), (6, 14, 22, 98, 129, 157), (6, 15, 22, 102, 132, 159), (6, 15, 25, 101, 131, 168),
  (6, 16, 21, 98, 134, 153), (6, 16, 27, 102, 135, 173), (6, 17, 28, 99, 137, 179), (6, 18, 21, 102, 140, 149), (6, 18, 21, 101, 142, 150), (6, 18, 26, 100, 138, 169),
  (6, 18, 26, 98, 139, 171), (6, 19, 25, 98, 146, 167), (6, 19, 28, 101, 144, 176), (6, 19, 28, 102, 143, 178), (7, 11, 23, 103, 116, 163), (7, 14, 27, 103, 129, 172),
  (7, 14, 28, 104, 130, 177), (7, 17, 26, 104, 137, 170), (7, 18, 23, 104, 141, 160), (7, 19, 22, 104, 145, 159), (7, 19, 22, 103, 143, 155), (8, 11, 12, 108, 116, 122),
  (8, 11, 12, 105, 115, 119), (8, 11, 23, 106, 117, 160), (8, 11, 23, 107, 118, 162), (8, 12, 28, 106, 120, 177), (8, 13, 26, 106, 126, 169), (8, 13, 28, 108, 124, 178),
  (8, 14, 24, 105, 130, 166), (8, 14, 24, 107, 128, 164), (8, 16, 22, 107, 135, 159), (8, 16, 22, 108, 134, 158), (8, 17, 22, 105, 137, 156), (8, 17, 26, 107, 136, 171),
  (8, 18, 25, 105, 141, 168), (8, 18, 25, 106, 142, 167), (8, 18, 26, 108, 140, 170), (9, 11, 12, 109, 117, 121), (9, 11, 12, 110, 118, 120), (9, 11, 21, 111, 116, 153),
  (9, 13, 20, 111, 126, 147), (9, 13, 27, 109, 123, 173), (9, 14, 25, 109, 127, 168), (9, 14, 25, 110, 130, 167), (9, 15, 21, 109, 133, 149), (9, 16, 21, 110, 135, 150),
  (10, 12, 26, 114, 120, 171), (10, 12, 28, 113, 122, 178), (10, 12, 28, 112, 121, 179), (10, 15, 22, 114, 133, 158), (10, 17, 24, 114, 137, 165), (10, 18, 21, 112, 141, 152),
  (10, 18, 24, 113, 142, 166), (10, 18, 28, 114, 138, 176), (10, 19, 21, 114, 146, 153)
]

def d0List : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 4, -4, -4, 0, 0, 0, 0, 0, 0, -2, 2, 2, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  -1, -1, 0, 1, 1, -3, 0, 1, 0, -1, -2, 1, -1, 1, -1, 2, -3, 1, -1,
  -1, 0, 0, -1, 0, 1, 1, -1, 1, -3, -1, 3, -3, 3, 1, -1, 9, 1, -1,
  1, 1, 5, -1, -1, -1, -1, -3, -5, 4, -1, -1, -1, 3, 1, 0, -3, 3, -1,
  7, -5, -1, 0, 3, 1, 5, 2, -3, 1, -1, -3, -1, 2, 1, 1, -3, 1, -3,
  -3, -3, -1, 1, -1, 1, 1, 0, 1, 1, 4, -3, 5, -1, -3, -5, 3, -1, 1
]

def fromWord6 (t : Tuple6) : ℕ :=
  t.1 + 256 * (t.2.1 + 256 * (t.2.2.1 + 256 * (t.2.2.2.1 + 256 * (t.2.2.2.2.1 + 256 * t.2.2.2.2.2))))

def fromWords : List Tuple6 → ℕ
  | [] => 0
  | t :: ts => fromWord6 t + 2 ^ 48 * fromWords ts

def getByte (t : Tuple6) (j : ℕ) : ℕ :=
  match j with
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | 3 => t.2.2.2.1
  | 4 => t.2.2.2.2.1
  | 5 => t.2.2.2.2.2
  | _ => 0

def hasRow (t : Tuple6) (k : ℕ) : Bool :=
  t.1 == k || t.2.1 == k || t.2.2.1 == k || t.2.2.2.1 == k || t.2.2.2.2.1 == k || t.2.2.2.2.2 == k

def tupleOk (t : Tuple6) : Bool :=
  decide (t.1 < 256) && decide (t.2.1 < 256) && decide (t.2.2.1 < 256) &&
  decide (t.2.2.2.1 < 256) && decide (t.2.2.2.2.1 < 256) && decide (t.2.2.2.2.2 < 256)

def d0 (x : ℕ) : ℤ := d0List.getD x 0

def rowDotAux : List Tuple6 → List ℤ → ℕ → ℤ → ℤ
  | [], _, _, acc => acc
  | _, [], _, acc => acc
  | t :: ts, v :: vs, k, acc =>
      rowDotAux ts vs k (if hasRow t k then acc - v else acc + v)

def rowDot (i : ℕ) : ℤ := rowDotAux bytes6 d0List (i + 1) 0

lemma fromWords_eq_tape : fromWords bytes6 = of06Tape := by
  decide +kernel

lemma bytes6_len : bytes6.length = 171 := by
  decide +kernel

lemma d0List_len : d0List.length = 171 := by
  decide +kernel

lemma bytes6_ok : bytes6.all tupleOk = true := by
  decide +kernel

lemma rowDot_zero_all :
    (List.range 179).all (fun i => decide (i = 86) || decide (i = 177) || decide (rowDot i = 0)) = true := by
  decide +kernel

lemma d0_abs_le_all :
    d0List.all (fun v => decide (-9 ≤ v) && decide (v ≤ 9)) = true := by
  decide +kernel

lemma d0_134 : d0 134 = -5 := by
  decide

lemma r86_has_49 : hasRow (bytes6.getD 49 (0, 0, 0, 0, 0, 0)) 87 = true := by
  decide

lemma r177_no_49 : hasRow (bytes6.getD 49 (0, 0, 0, 0, 0, 0)) 178 = false := by
  decide

lemma fromWord6_lt {t : Tuple6} (ht : tupleOk t = true) : fromWord6 t < 2 ^ 48 := by
  simp only [tupleOk, Bool.and_eq_true, decide_eq_true_eq] at ht
  rcases ht with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  unfold fromWord6
  omega

lemma byte_fromWord6_add {t : Tuple6} (ht : tupleOk t = true) (m j : ℕ) (hj : j < 6) :
    ((fromWord6 t + 2 ^ 48 * m) / 2 ^ (8 * j)) % 256 = getByte t j := by
  simp only [tupleOk, Bool.and_eq_true, decide_eq_true_eq] at ht
  rcases ht with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  interval_cases j <;> simp only [fromWord6, getByte] <;> omega

lemma byte_fromWords :
    ∀ (bs : List Tuple6), bs.all tupleOk = true → ∀ (x j : ℕ), j < 6 →
      (fromWords bs / 2 ^ (8 * (6 * x + j))) % 256 = getByte (bs.getD x (0, 0, 0, 0, 0, 0)) j
  | [], _, x, j, hj => by
      simp [fromWords, getByte]
      interval_cases j <;> simp
  | t :: ts, hok, 0, j, hj => by
      simp only [List.all_cons, Bool.and_eq_true] at hok
      simpa [fromWords] using byte_fromWord6_add hok.1 (fromWords ts) j hj
  | t :: ts, hok, x + 1, j, hj => by
      simp only [List.all_cons, Bool.and_eq_true] at hok
      have hw : fromWord6 t < 2 ^ 48 := fromWord6_lt hok.1
      have hdiv : fromWords (t :: ts) / 2 ^ 48 = fromWords ts := by
        change (fromWord6 t + 2 ^ 48 * fromWords ts) / 2 ^ 48 = fromWords ts
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 48), Nat.div_eq_of_lt hw, Nat.zero_add]
      have hexp : 8 * (6 * (x + 1) + j) = 48 + 8 * (6 * x + j) := by omega
      rw [hexp, pow_add, ← Nat.div_div_eq_div_mul, hdiv]
      exact byte_fromWords ts hok.2 x j hj

lemma hasRow_iff (t : Tuple6) (k : ℕ) :
    (∃ j ∈ Finset.range 6, getByte t j = k) ↔ hasRow t k = true := by
  constructor
  · rintro ⟨j, hj, hjk⟩
    have hj6 : j < 6 := Finset.mem_range.mp hj
    unfold hasRow
    interval_cases j <;> simp [getByte] at hjk <;> simp [hjk]
  · intro h
    simp only [hasRow, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((((h | h) | h) | h) | h) | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨5, by decide, h⟩

lemma mem_row_iff (i x : ℕ) :
    (∃ j ∈ Finset.range 6, (of06Tape / 2 ^ (8 * (6 * x + j))) % 256 = i + 1) ↔
    hasRow (bytes6.getD x (0, 0, 0, 0, 0, 0)) (i + 1) = true := by
  rw [← fromWords_eq_tape, ← hasRow_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    refine ⟨j, hj, ?_⟩
    rw [← byte_fromWords bytes6 bytes6_ok x j (Finset.mem_range.mp hj)]
    exact h
  · rintro ⟨j, hj, h⟩
    refine ⟨j, hj, ?_⟩
    rw [byte_fromWords bytes6 bytes6_ok x j (Finset.mem_range.mp hj)]
    exact h

lemma rowDotAux_add (bs : List Tuple6) (vs : List ℤ) (k : ℕ) (acc : ℤ) :
    rowDotAux bs vs k acc = acc + rowDotAux bs vs k 0 := by
  induction bs generalizing vs acc with
  | nil => simp [rowDotAux]
  | cons t ts ih =>
      cases vs with
      | nil => simp [rowDotAux]
      | cons v vs =>
          simp only [rowDotAux]
          split_ifs
          · rw [ih vs (acc - v), ih vs (0 - v)]; ring
          · rw [ih vs (acc + v), ih vs (0 + v)]; ring

lemma sum_range_eq_rowDotAux :
    ∀ (bs : List Tuple6) (vs : List ℤ), bs.length = vs.length → ∀ (k : ℕ),
      (∑ x ∈ Finset.range bs.length,
        if hasRow (bs.getD x (0, 0, 0, 0, 0, 0)) k = true then -(vs.getD x 0) else vs.getD x 0) =
      rowDotAux bs vs k 0
  | [], [], _, _ => by simp [rowDotAux]
  | t :: ts, v :: vs, h, k => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [List.length_cons, Finset.sum_range_succ']
      have ih := sum_range_eq_rowDotAux ts vs h k
      simp only [List.getD_cons_zero, List.getD_cons_succ] at ih ⊢
      rw [ih]
      simp only [rowDotAux]
      split_ifs
      · rw [rowDotAux_add ts vs k (0 - v)]; ring
      · rw [rowDotAux_add ts vs k (0 + v)]; ring

lemma d0_orth_int (i : ℕ) (hi : i < 179) (h86 : i ≠ 86) (h177 : i ≠ 177) :
    (∑ x ∈ Finset.range 171,
      if hasRow (bytes6.getD x (0, 0, 0, 0, 0, 0)) (i + 1) = true then -d0 x else d0 x) = 0 := by
  have h1 : (∑ x ∈ Finset.range bytes6.length,
      if hasRow (bytes6.getD x (0, 0, 0, 0, 0, 0)) (i + 1) = true
      then -(d0List.getD x 0) else d0List.getD x 0) = rowDot i :=
    sum_range_eq_rowDotAux bytes6 d0List (bytes6_len.trans d0List_len.symm) (i + 1)
  rw [bytes6_len] at h1
  dsimp only [d0]
  rw [h1]
  have hall := List.all_eq_true.mp rowDot_zero_all i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
  rcases hall with (h | h) | h
  · exact absurd h h86
  · exact absurd h h177
  · exact h

lemma d0_bounds (x : ℕ) (hx : x < 171) : -9 ≤ d0 x ∧ d0 x ≤ 9 := by
  have hx' : x < d0List.length := by rw [d0List_len]; exact hx
  have hmem : d0 x ∈ d0List := by
    unfold d0
    rw [List.getD_eq_getElem _ _ hx']
    exact List.getElem_mem hx'
  have hall := List.all_eq_true.mp d0_abs_le_all (d0 x) hmem
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hall

lemma d0_abs_le (x : ℕ) (hx : x < 171) : |(d0 x : ℝ)| ≤ 9 := by
  have ⟨h1, h2⟩ := d0_bounds x hx
  have h1r : (-9 : ℝ) ≤ (d0 x : ℝ) := by exact_mod_cast h1
  have h2r : (d0 x : ℝ) ≤ (9 : ℝ) := by exact_mod_cast h2
  exact abs_le.mpr ⟨h1r, h2r⟩

lemma lt_134 : 134 < 171 := by decide
lemma le_3_171 : 3 ≤ 171 := by decide
lemma lt_49 : 49 < 171 := by decide
lemma lt_86 : 86 < 179 := by decide
lemma lt_177 : 177 < 179 := by decide

lemma pair_of_mem_card2 {α : Type*} [DecidableEq α] {x : α} {C : Finset α}
    (hC : C.card = 2) (hx : x ∈ C) :
    ∃ y, y ≠ x ∧ C = {x, y} := by
  rcases Finset.card_eq_two.mp hC with ⟨u, v, huv, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h1 | h2
  · subst h1; exact ⟨v, Ne.symm huv, rfl⟩
  · subst h2; exact ⟨u, huv, Finset.pair_comm u x⟩

lemma lin_eq_sum_sub_two {α : Type*} [DecidableEq α] {D U : Finset α}
    (hU : U ⊆ D) (f : α → ℝ) [DecidablePred (· ∈ U)] :
    (∑ x ∈ D, if x ∈ U then -f x else f x) = (∑ x ∈ D, f x) - 2 * ∑ x ∈ U, f x := by
  have hsplit : (∑ x ∈ D, if x ∈ U then -f x else f x) =
      (∑ x ∈ U, -f x) + ∑ x ∈ D \ U, f x := by
    rw [← Finset.sum_sdiff hU, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun x hx => by simp [hx]
    · exact Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_sdiff.mp hx).2]
  have htot : (∑ x ∈ D, f x) = (∑ x ∈ U, f x) + ∑ x ∈ D \ U, f x := by
    rw [← Finset.sum_sdiff hU, add_comm]
  rw [hsplit, Finset.sum_neg_distrib, htot]
  ring

lemma main (enc : Finset ℕ → Prop) :
    ¬ (open scoped Classical in
      letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
      let D := Finset.range 171
      let I := Finset.range 179
      let r := fun i : ℕ => D.filter fun x =>
        ∃ j ∈ Finset.range 6, (of06Tape / 2^(8*(6*x+j))) % 256 = i+1
      let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
      let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
      let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
      let old := I.image r
      let cuts := (D.powersetCard 2).filter fun C => enc C ∧ C ∉ old
      let inj := fun (p : (ℕ → ℝ) → Prop) (H : Finset (Finset ℕ)) =>
        ∀ w v, p w → p v → (∀ C ∈ H, (lin C w)^2 = (lin C v)^2) → eqD w v
      ∃ H ∈ cuts.powersetCard 3, (∀ C ∈ H, 134 ∈ C) ∧
        ∀ E ∈ (old ∪ H).powersetCard 2, inj good ((old ∪ H) \ E)) := by
  let _dec : (p : Prop) → Decidable p := Classical.propDecidable
  rintro ⟨H, hH_mem, h134, hE⟩
  let D : Finset ℕ := Finset.range 171
  let I : Finset ℕ := Finset.range 179
  let r : ℕ → Finset ℕ := fun i => D.filter fun x =>
    ∃ j ∈ Finset.range 6, (of06Tape / 2 ^ (8 * (6 * x + j))) % 256 = i + 1
  let lin : Finset ℕ → (ℕ → ℝ) → ℝ := fun U w => ∑ x ∈ D, if x ∈ U then -w x else w x
  have hH_sub := (Finset.mem_powersetCard.mp hH_mem).1
  have hH_card : H.card = 3 := (Finset.mem_powersetCard.mp hH_mem).2
  have hC_info : ∀ C ∈ H, C ⊆ D ∧ C.card = 2 := fun C hC =>
    Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hH_sub hC)).1
  rcases Finset.card_eq_three.mp hH_card with ⟨C1, C2, C3, h12, h13, h23, hHeq⟩
  have hC1_mem : C1 ∈ H := by rw [hHeq]; simp
  have hC2_mem : C2 ∈ H := by rw [hHeq]; simp
  have hC3_mem : C3 ∈ H := by rw [hHeq]; simp
  obtain ⟨a, ha134, hC1eq⟩ := pair_of_mem_card2 (hC_info C1 hC1_mem).2 (h134 C1 hC1_mem)
  obtain ⟨b, hb134, hC2eq⟩ := pair_of_mem_card2 (hC_info C2 hC2_mem).2 (h134 C2 hC2_mem)
  obtain ⟨c, hc134, hC3eq⟩ := pair_of_mem_card2 (hC_info C3 hC3_mem).2 (h134 C3 hC3_mem)
  have hab : a ≠ b := fun h => h12 (by rw [hC1eq, hC2eq, h])
  have hac : a ≠ c := fun h => h13 (by rw [hC1eq, hC3eq, h])
  have hbc : b ≠ c := fun h => h23 (by rw [hC2eq, hC3eq, h])
  have haD : a ∈ D := (hC_info C1 hC1_mem).1 (by rw [hC1eq]; simp)
  have hbD : b ∈ D := (hC_info C2 hC2_mem).1 (by rw [hC2eq]; simp)
  have hcD : c ∈ D := (hC_info C3 hC3_mem).1 (by rw [hC3eq]; simp)
  have h134D : 134 ∈ D := Finset.mem_range.mpr lt_134
  let T : Finset ℕ := {134, a, b, c}
  have hTD : T ⊆ D := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  let R : ℝ := ∑ x ∈ D \ T, (|(d0 x : ℝ)| + 1)
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun x _ => by positivity
  let s : ℕ → ℝ := fun x =>
    if x = 134 then 10 + R
    else if x ∈ ({a, b, c} : Finset ℕ) then 10
    else |(d0 x : ℝ)| + 1
  let d0R : ℕ → ℝ := fun x => (d0 x : ℝ)
  let w : ℕ → ℝ := fun x => s x + d0R x
  let v : ℕ → ℝ := fun x => s x - d0R x
  have hpos_wv : ∀ x ∈ D, 0 < w x ∧ 0 < v x := by
    intro x hx
    have hbd : |d0R x| ≤ 9 := d0_abs_le x (Finset.mem_range.mp hx)
    have hs_gt : |d0R x| < s x := by
      dsimp only [s]
      split_ifs <;> linarith
    have ⟨hs1, hs2⟩ := abs_lt.mp hs_gt
    exact ⟨by dsimp only [w]; linarith, by dsimp only [v]; linarith⟩
  have hgood_w : (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card := by
    refine ⟨fun x hx => le_of_lt (hpos_wv x hx).1, ?_⟩
    have hfilt : (D.filter fun x => 0 < w x) = D :=
      Finset.filter_true_of_mem fun x hx => (hpos_wv x hx).1
    rw [hfilt, Finset.card_range]; exact le_3_171
  have hgood_v : (∀ x ∈ D, 0 ≤ v x) ∧ 3 ≤ (D.filter fun x => 0 < v x).card := by
    refine ⟨fun x hx => le_of_lt (hpos_wv x hx).2, ?_⟩
    have hfilt : (D.filter fun x => 0 < v x) = D :=
      Finset.filter_true_of_mem fun x hx => (hpos_wv x hx).2
    rw [hfilt, Finset.card_range]; exact le_3_171
  have hsum_s : ∑ x ∈ D, s x = 40 + 2 * R := by
    rw [← Finset.sum_sdiff hTD, add_comm]
    have hsum_T : ∑ x ∈ T, s x = 40 + R := by
      dsimp only [T]
      rw [Finset.sum_insert (by simp [Ne.symm ha134, Ne.symm hb134, Ne.symm hc134])]
      rw [Finset.sum_insert (by simp [hab, hac])]
      rw [Finset.sum_insert (by simp [hbc])]
      rw [Finset.sum_singleton]
      simp only [s, ↓reduceIte, ha134, hb134, hc134, Finset.mem_insert, Finset.mem_singleton,
        true_or, or_true]
      ring
    have hsum_rest : ∑ x ∈ D \ T, s x = R := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hxT
      simp only [s, hxT.1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
        hxT.2.1, hxT.2.2.1, hxT.2.2.2, or_self]
    rw [hsum_T, hsum_rest]
    ring
  have hlin_s_H : ∀ C ∈ H, lin C s = 0 := by
    intro C hC
    rw [hHeq] at hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    have hpair : ∃ y ∈ ({a, b, c} : Finset ℕ), y ≠ 134 ∧ y ∈ D ∧ C = {134, y} := by
      rcases hC with rfl | rfl | rfl
      · exact ⟨a, by simp, ha134, haD, hC1eq⟩
      · exact ⟨b, by simp, hb134, hbD, hC2eq⟩
      · exact ⟨c, by simp, hc134, hcD, hC3eq⟩
    rcases hpair with ⟨y, hy_abc, hy134, hyD, rfl⟩
    have hsub : ({134, y} : Finset ℕ) ⊆ D := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    change (∑ x ∈ D, if x ∈ ({134, y} : Finset ℕ) then -s x else s x) = 0
    rw [lin_eq_sum_sub_two hsub s, hsum_s, Finset.sum_pair (Ne.symm hy134)]
    simp only [s, ↓reduceIte, hy134, hy_abc]
    ring
  have hr86_ne : r 86 ≠ r 177 := by
    intro heq
    have hmem86 : 49 ∈ r 86 := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr lt_49, ?_⟩
      exact (mem_row_iff 86 49).mpr r86_has_49
    have hmem177 : 49 ∈ r 177 := heq ▸ hmem86
    have hfalse := (mem_row_iff 177 49).mp (Finset.mem_filter.mp hmem177).2
    rw [r177_no_49] at hfalse
    exact Bool.false_ne_true hfalse
  let E : Finset (Finset ℕ) := {r 86, r 177}
  have hE_mem : E ∈ (I.image r ∪ H).powersetCard 2 := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair hr86_ne⟩
    intro U hU
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hU
    rw [Finset.mem_union]
    left
    rcases hU with rfl | rfl
    · exact Finset.mem_image_of_mem r (Finset.mem_range.mpr lt_86)
    · exact Finset.mem_image_of_mem r (Finset.mem_range.mpr lt_177)
  have hlin_add : ∀ U : Finset ℕ, lin U w = lin U s + lin U d0R := fun U => by
    dsimp only [lin, w]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have hlin_sub : ∀ U : Finset ℕ, lin U v = lin U s - lin U d0R := fun U => by
    dsimp only [lin, v]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have hsq : ∀ C ∈ (I.image r ∪ H) \ E, (lin C w) ^ 2 = (lin C v) ^ 2 := by
    intro C hC
    rw [Finset.mem_sdiff, Finset.mem_union] at hC
    rcases hC with ⟨hC_old | hC_H, hC_notE⟩
    · rcases Finset.mem_image.mp hC_old with ⟨i, hiI, rfl⟩
      have hi179 : i < 179 := Finset.mem_range.mp hiI
      have hi86 : i ≠ 86 := fun h => hC_notE (by simp [E, h])
      have hi177 : i ≠ 177 := fun h => hC_notE (by simp [E, h])
      have hd_zero_int : (∑ x ∈ D, if x ∈ r i then -d0 x else d0 x) = 0 := by
        rw [← d0_orth_int i hi179 hi86 hi177]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hiff : x ∈ r i ↔ hasRow (bytes6.getD x (0, 0, 0, 0, 0, 0)) (i + 1) = true := by
          rw [Finset.mem_filter, and_iff_right hx]
          exact mem_row_iff i x
        by_cases h : x ∈ r i
        · simp only [h, hiff.mp h, ↓reduceIte]
        · simp only [h, mt hiff.mpr h, Bool.false_eq_true, ↓reduceIte]
      have hd_zero : lin (r i) d0R = 0 := by
        dsimp only [lin, d0R]
        have hcast : ((∑ x ∈ D, if x ∈ r i then -d0 x else d0 x : ℤ) : ℝ) = 0 := by
          exact_mod_cast hd_zero_int
        rw [← hcast, Int.cast_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      rw [hlin_add, hlin_sub, hd_zero, add_zero, sub_zero]
    · have hs0 : lin C s = 0 := hlin_s_H C hC_H
      rw [hlin_add, hlin_sub, hs0, zero_add, zero_sub, neg_sq]
  have heq := hE E hE_mem w v hgood_w hgood_v hsq 134 h134D
  have h134_val : d0R 134 = -5 := by
    dsimp only [d0R]
    exact_mod_cast d0_134
  dsimp only [w, v] at heq
  linarith

end Of06Refute

theorem Conjectures.Cuts.Refute81775ef148f64c222a12e556 : ¬ (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 179
let tape : ℕ := 42882158278272245206145695092341156403660429561207476491625895752242165522945756696018230409974341125148045698009406393638226550736476580190131101500489828218457832321579624457184952244868966655812508442115022701423624696381022461508875864503891145046032156381465689105410984226832080074919877793762991364257955702837658089170667801542059078281368693350665756886136579475840568827858144963327892125530717457558699940358740963447319394162075870783531453173865867183058700480859617439203004484857304332384862856250173289290627894038271886198327515455965241369254640722433054778927249056793501678912529434897257126275120864714051280951173036307848896674391779072934640708833169722330313319783947566478200491960917987250143273300654091698266244800719436673353138056652417105181552762297150439276340588424124286322901868186797484123344508734244978809564506827561124182523689420203080442606461136135107241663772084887155142734698002155797163078899121241858540026488684478912674202109437973377873294999744232591213092998250635771134220536837083600850045340477054247132368028778240408593897507420548197462671097780432044390574636753972951273225497555862327821026229494214731074544412639619560755642884242306002035357827924661979284484675132526172077216780666093751924467746296342827118328715277085252550197267823286395833922662377131329320571461693153192336535515851615841981732921143666930476694169715444850643900032466903984185815873591932958589301680186820290563359288024837916853651472778483637823242158533629836230210786349216955789216891293231117439323911036575658746780426133636012828205375009789801117639853023427363456924021866194928130412428171421061475169102634133029256573148141675455406764196609402023581836226897683156633228287629675523974546980349776143721656594446360872291358126263335122562842222152479775553766322772435924952158204850109584797636195312471328028735849700950269049670447916687996279774939870789804354606021187869314885176479972235626838159271351914570826630017613537175060087572132283695896198026311692959578502796330144925279285225842560773030336277532383031493186952536075628445556846324345633129379558211218738018707051823868408873265066947897334102353946809567900117151740909321264407589612729029029751735262630523017869276070569281564394645714062969121649444685036539696832228735531566432045789670016328387388435171611735945423397478786288352503990235806712829889906078626681393135808675209826327596575861923355098531766892012293262474153217
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let A : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
let B : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}
let enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let old := I.image r
let cuts := (D.powersetCard 2).filter fun C => enc C ∧ C ∉ old
let inj := fun (p : (ℕ → ℝ) → Prop) (H : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → (∀ C ∈ H, (lin C w)^2 = (lin C v)^2) → eqD w v
∃ H ∈ cuts.powersetCard 3, (∀ C ∈ H, 134 ∈ C) ∧
  ∀ E ∈ (old ∪ H).powersetCard 2, inj good ((old ∪ H) \ E)) :=
  Of06Refute.main _
