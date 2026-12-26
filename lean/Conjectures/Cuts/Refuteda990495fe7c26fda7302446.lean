import Mathlib

/- SPDX-License-Identifier: Apache-2.0 -/

namespace Ou03Refute

private def tapeVal : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170

private def words : List ℕ :=
  [188654191774722, 177629128035075, 158898222205700, 175438711425795, 193060861774850, 177611998497284, 185372887026946, 193000916781572, 166556048362754, 190857577106435, 173209472403969, 182039958784770, 191948532354051, 193069384600833, 180931890776834, 180957559917569, 184217524046338, 168750541769986, 179845398268676, 173256935148548, 180979286412548, 174360624303107, 176564076743684, 179862309702657, 189783935945988, 156651752983297, 185299587371524, 190879135829252, 177675248602374, 183126770125572, 179823738882562, 188593391144708, 168780338040067, 175335397331201, 172144253405953, 174347689069314, 176430446219521, 186480871148801, 151180132616707, 170967013330179, 157810924391172, 181966793347075, 189719461104131, 179884002643203, 178737078602497, 161036981898241, 166576818228483, 184268946214145, 151136578767361, 163291101400068, 183148060412930, 162144513035265, 185342872587011, 155539289344769, 167672672750851, 153348151380481, 150076057586179, 182065695034369, 182018618165764, 152305514514948, 154444374870529, 152291556067843, 184190848274948, 172049680240642, 184234217376521, 154507926768132, 185238786740481, 172152809786376, 183065499734275, 159940993288961, 156694165654276, 189619754111489, 186411967121929, 190744465116930, 177650334436359, 176472691249155, 172178143382791, 153382444206595, 174239694131457, 178663476957187, 191974000168198, 169857905134850, 165481635449859, 191836041122305, 188524688445953, 172087814852100, 191887463288580, 183104204769801, 187519934466569, 174317305530888, 191921537813257, 186386146988548, 188666741132550, 186372809101571, 176524717394440, 177555207622658, 161087548361731, 173286278499591, 185354499197960, 174380756962567, 187428699968001, 175420977908232, 187558018747400, 152269946882562, 193025646398217, 180905047230981, 184160196301059, 186449950739464, 183035015533057, 176589443894535, 173160852033026, 188636793801477, 185308093417993, 182086129683718, 190808973511169, 187475877499139, 188614446549513, 189739627318025, 178753067289607, 191905129695749, 175394302135812, 465652945417, 301806981641, 173177864130563, 413912206345, 175467652123655, 189653392428034, 362171273731, 190830884555525, 388041869831, 327677448193, 457029456136, 500147032328, 176450595655170, 267312891397, 344924295682, 431159184649, 422535892232, 353547259395, 258689470982, 241442426889, 336301003010, 491523543047, 405288913672, 284559937800, 379418448132, 370794893316, 232819134472, 163831026183, 250065916169, 482899988487, 189701557769, 474276496901, 155207733511, 181078004232, 319054025225, 293183492360, 275936448519, 448405901833, 310430535429, 439782409733, 129337200645, 396665359111, 172453989896, 206948273671, 198324981249, 146584244486, 120713645573, 224195317513, 137960688646, 215572090631]

private def wList : List ℤ :=
  [232299, 405094, 413931, 199826, 236909, 305887, 1, 173898, 285090, 62186, 28429, 133534, 197080, 523159, 166293, 266288, 38442, 285090, 5613, 307428, 475480, 235880, 340523, 394355, 343041, 464374, 381520, 214422, 232299, 216054, 446471, 105806, 168317, 365609, 345830, 530048, 224745, 276259, 264293, 305887, 244419, 197080, 108914, 293921, 203488, 185279, 285583, 193781, 285090, 285090, 211472, 405893, 480684, 274793, 384901, 286915, 442002, 409686, 516833, 222139, 348041, 230474, 548822, 323115, 413931, 320682, 248168, 365609, 343296, 105806, 303299, 206394, 381520, 464374, 197080, 226884, 285090, 235219, 185279, 384901, 247065, 334961, 266881, 274793, 464374, 105806, 363786, 548822, 222139, 224745, 244419, 77501, 375906, 442002, 264293, 285090, 466010, 305887, 405893, 249498, 339706, 348041, 343296, 330980, 206394, 232299, 230474, 248168, 105806, 323115, 464374, 247065, 194274, 168317, 320682, 235219, 285090, 303299, 266881, 375906, 285090, 188660, 21358, 319332, 156249, 226884, 463802, 105806, 363786, 285090, 285090, 345435, 204571, 330980, 337881, 295387, 348041, 222139, 464374, 401863, 325761, 128178, 373100, 305887, 226884, 384901, 185279, 164287, 230474, 285090, 247065, 285090, 323115, 339706, 464374, 363786, 322012, 343296, 375906, 206394, 194274, 47941010, 264293, 105806, 320682, 249498, 334961, 239200, 266881, 235219, 303299]

private def vList : List ℤ :=
  [337881, 165086, 156249, 370354, 333271, 264293, 570179, 396282, 285090, 507994, 541751, 436646, 373100, 47021, 403887, 303892, 531738, 285090, 564567, 262752, 94700, 334300, 229657, 175825, 227139, 105806, 188660, 355758, 337881, 354126, 123709, 464374, 401863, 204571, 224350, 40132, 345435, 293921, 305887, 264293, 325761, 373100, 461266, 276259, 366692, 384901, 284597, 376399, 285090, 285090, 358708, 164287, 89496, 295387, 185279, 283265, 128178, 160494, 53347, 348041, 222139, 339706, 21358, 247065, 156249, 249498, 322012, 204571, 226884, 464374, 266881, 363786, 188660, 105806, 373100, 343296, 285090, 334961, 384901, 185279, 323115, 235219, 303299, 295387, 105806, 464374, 206394, 21358, 348041, 345435, 325761, 492679, 194274, 128178, 305887, 285090, 104170, 264293, 164287, 320682, 230474, 222139, 226884, 239200, 363786, 337881, 339706, 322012, 464374, 247065, 105806, 323115, 375906, 401863, 249498, 334961, 285090, 266881, 303299, 194274, 285090, 381520, 548822, 250848, 413931, 343296, 106378, 464374, 206394, 285090, 285090, 224745, 365609, 239200, 232299, 274793, 222139, 348041, 105806, 168317, 244419, 442002, 197080, 264293, 343296, 185279, 384901, 405893, 339706, 285090, 323115, 285090, 247065, 230474, 105806, 206394, 248168, 226884, 194274, 363786, 375906, 47849230, 305887, 464374, 249498, 320682, 235219, 330980, 303299, 334961, 266881]

private def pack48 : List ℕ → ℕ
  | [] => 0
  | w :: ws => w + 2 ^ 48 * pack48 ws

private def wordHas (w k : ℕ) : Bool :=
  (w % 256 == k) || ((w / 2 ^ 8) % 256 == k) || ((w / 2 ^ 16) % 256 == k) ||
  ((w / 2 ^ 24) % 256 == k) || ((w / 2 ^ 32) % 256 == k) || ((w / 2 ^ 40) % 256 == k)

private def isL (i : ℕ) : Bool :=
  i == 30 || i == 37 || i == 47 || i == 103 || i == 121 || i == 173

private def listMem (u : List ℕ) (x : ℕ) : Bool :=
  u.contains x

private def h0Rows : List (List ℕ) :=
  [[12,142],[80,86,90],[83,119,132],[0,17,30,63,135,141],[124,126,169],
   [46,121,131,164],[55,134,148],[83,91,135,139,158],
   [0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170],
   [164,165],[21,34,35,63,67,76,78,85,89,99,158,160],[37,43]]

private def linFromPred (p : ℕ → Bool) (l : List ℤ) : ℤ :=
  let rec go (k : ℕ) : List ℤ → ℤ
    | [] => 0
    | a :: as => (if p k then -a else a) + go (k + 1) as
  go 0 l

private def linWordRow (k : ℕ) (ws : List ℕ) (fs : List ℤ) : ℤ :=
  match ws, fs with
  | w :: ws', a :: as => (if wordHas w k then -a else a) + linWordRow k ws' as
  | _, _ => 0

private def checkB : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if isL n then true
     else
       let lw := linWordRow (n + 1) words wList
       let lv := linWordRow (n + 1) words vList
       lw * lw == lv * lv) && checkB n

private def checkH0 : List (List ℕ) → Bool
  | [] => true
  | u :: us =>
    let lw := linFromPred (listMem u) wList
    let lv := linFromPred (listMem u) vList
    (lw * lw == lv * lv) && checkH0 us

private lemma pack48_eq : pack48 words = tapeVal := by decide +kernel
private lemma words_len : words.length = 171 := by decide +kernel
private lemma wList_len : wList.length = 171 := by decide +kernel
private lemma vList_len : vList.length = 171 := by decide +kernel
private lemma words_lt : ∀ w ∈ words, w < 2 ^ 48 := by decide +kernel
private lemma wList_pos : ∀ a ∈ wList, 0 < a := by decide +kernel
private lemma vList_pos : ∀ a ∈ vList, 0 < a := by decide +kernel
private lemma wv0_ne : wList.getD 0 0 ≠ vList.getD 0 0 := by decide

private lemma ite_neg_congr {p q : Prop} (dp : Decidable p) (dq : Decidable q) (h : p ↔ q) (a : ℝ) :
    @ite ℝ p dp (-a) a = @ite ℝ q dq (-a) a := by
  cases dp with
  | isTrue hp =>
    cases dq with
    | isTrue _ => rfl
    | isFalse hnq => exact absurd (h.mp hp) hnq
  | isFalse hnp =>
    cases dq with
    | isTrue hq => exact absurd (h.mpr hq) hnp
    | isFalse _ => rfl

private lemma pack48_div_mod : ∀ (l : List ℕ) (x j : ℕ),
    (∀ w ∈ l, w < 2 ^ 48) → x < l.length → j < 6 →
    (pack48 l / 2 ^ (8 * (6 * x + j))) % 256 = (l.getD x 0 / 2 ^ (8 * j)) % 256
  | [], _, _, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | w :: ws, 0, j, hlt, _, hj => by
      have hpow : 2 ^ 48 = 2 ^ (8 * j) * (256 * 2 ^ (8 * (5 - j))) := by
        have h1 : 48 = 8 * j + (8 + 8 * (5 - j)) := by omega
        rw [h1, pow_add, pow_add]
        norm_num
      simp only [Nat.mul_zero, Nat.zero_add, pack48, List.getD_cons_zero]
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (by positivity)),
        mul_assoc 256, Nat.add_mul_mod_self_left]
  | w :: ws, x + 1, j, hlt, hx, hj => by
      have hw : w < 2 ^ 48 := hlt w (by simp)
      have hpow : 2 ^ (8 * (6 * (x + 1) + j)) = 2 ^ 48 * 2 ^ (8 * (6 * x + j)) := by
        rw [← pow_add]
        congr 1
        omega
      simp only [pack48, List.getD_cons_succ]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hdiv : (w + 2 ^ 48 * pack48 ws) / 2 ^ 48 = pack48 ws := by
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hw, Nat.zero_add]
      rw [hdiv]
      exact pack48_div_mod ws x j (fun y hy => hlt y (by simp [hy])) (Nat.lt_of_succ_lt_succ hx) hj

private lemma wordHas_iff (w k : ℕ) :
    wordHas w k = true ↔ ∃ j ∈ Finset.range 6, (w / 2 ^ (8 * j)) % 256 = k := by
  constructor
  · intro h
    simp only [wordHas, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((((h | h) | h) | h) | h) | h)
    · exact ⟨0, by decide, by simpa using h⟩
    · exact ⟨1, by decide, by simpa using h⟩
    · exact ⟨2, by decide, by simpa using h⟩
    · exact ⟨3, by decide, by simpa using h⟩
    · exact ⟨4, by decide, by simpa using h⟩
    · exact ⟨5, by decide, by simpa using h⟩
  · rintro ⟨j, hj, hval⟩
    rw [Finset.mem_range] at hj
    simp only [wordHas, Bool.or_eq_true, beq_iff_eq]
    interval_cases j
    · left; left; left; left; left; simpa using hval
    · left; left; left; left; right; simpa using hval
    · left; left; left; right; simpa using hval
    · left; left; right; simpa using hval
    · left; right; simpa using hval
    · right; simpa using hval

private lemma linFromPred_go_eq (p : ℕ → Bool) :
    ∀ (l : List ℤ) (k : ℕ),
    ((linFromPred.go p k l : ℤ) : ℝ) =
      ∑ i ∈ Finset.range l.length,
        if p (k + i) = true then -(l.getD i 0 : ℝ) else (l.getD i 0 : ℝ)
  | [], _ => by simp [linFromPred.go]
  | a :: as, k => by
      simp only [linFromPred.go, List.length_cons, Finset.sum_range_succ', Nat.add_zero,
        List.getD_cons_zero, List.getD_cons_succ, Int.cast_add]
      rw [add_comm]
      congr 1
      · rw [linFromPred_go_eq p as (k + 1)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : k + 1 + i = k + (i + 1) := by omega
        rw [this]
      · split_ifs <;> simp

private lemma linFromPred_eq (p : ℕ → Bool) (l : List ℤ) :
    ((linFromPred p l : ℤ) : ℝ) =
      ∑ i ∈ Finset.range l.length,
        if p i = true then -(l.getD i 0 : ℝ) else (l.getD i 0 : ℝ) := by
  simpa [linFromPred] using linFromPred_go_eq p l 0

private lemma linWordRow_eq (k : ℕ) :
    ∀ (ws : List ℕ) (fs : List ℤ), ws.length = fs.length →
    ((linWordRow k ws fs : ℤ) : ℝ) =
      ∑ i ∈ Finset.range fs.length,
        if wordHas (ws.getD i 0) k = true then -(fs.getD i 0 : ℝ) else (fs.getD i 0 : ℝ)
  | [], [], _ => by simp [linWordRow]
  | w :: ws, a :: as, hlen => by
      have hlen' : ws.length = as.length := Nat.succ.inj hlen
      simp only [linWordRow, List.length_cons, Finset.sum_range_succ',
        List.getD_cons_zero, List.getD_cons_succ, Int.cast_add]
      rw [add_comm]
      congr 1
      · exact linWordRow_eq k ws as hlen'
      · split_ifs <;> simp

private lemma checkB_true : checkB 175 = true := by decide +kernel
private lemma checkH0_true : checkH0 h0Rows = true := by decide +kernel

private lemma checkB_spec : ∀ n i, checkB n = true → i < n → isL i = false →
    linWordRow (i + 1) words wList * linWordRow (i + 1) words wList =
    linWordRow (i + 1) words vList * linWordRow (i + 1) words vList
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, h, hi, hL => by
      simp only [checkB, Bool.and_eq_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact checkB_spec n i h.2 hlt hL
      · have h1 := h.1
        rw [hL] at h1
        simpa [beq_iff_eq] using h1

private lemma checkH0_spec : ∀ l u, checkH0 l = true → u ∈ l →
    linFromPred (listMem u) wList * linFromPred (listMem u) wList =
    linFromPred (listMem u) vList * linFromPred (listMem u) vList
  | [], _, _, hu => by cases hu
  | a :: as, u, h, hu => by
      simp only [checkH0, Bool.and_eq_true, beq_iff_eq] at h
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hmem
      · exact h.1
      · exact checkH0_spec as u h.2 hmem

private lemma list_getD_pos (l : List ℤ) (hpos : ∀ a ∈ l, 0 < a) (x : ℕ) (hx : x < l.length) :
    (0 : ℝ) < (l.getD x 0 : ℝ) := by
  have hmem : l.getD x 0 ∈ l := by
    rw [List.getD_eq_getElem _ _ hx]
    exact List.getElem_mem hx
  exact_mod_cast hpos _ hmem

private def triple012 : Finset ℕ := {0, 1, 2}
private lemma card_triple_012 : 3 ≤ triple012.card := by decide
private lemma mem_triple012_iff (x : ℕ) : x ∈ triple012 ↔ x = 0 ∨ x = 1 ∨ x = 2 := by
  simp [triple012]

private lemma h0_mem_0 : [12,142] ∈ h0Rows := by decide
private lemma h0_mem_1 : [80,86,90] ∈ h0Rows := by decide
private lemma h0_mem_2 : [83,119,132] ∈ h0Rows := by decide
private lemma h0_mem_3 : [0,17,30,63,135,141] ∈ h0Rows := by decide
private lemma h0_mem_4 : [124,126,169] ∈ h0Rows := by decide
private lemma h0_mem_5 : [46,121,131,164] ∈ h0Rows := by decide
private lemma h0_mem_6 : [55,134,148] ∈ h0Rows := by decide
private lemma h0_mem_7 : [83,91,135,139,158] ∈ h0Rows := by decide
private lemma h0_mem_8 : [0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170] ∈ h0Rows := by decide
private lemma h0_mem_9 : [164,165] ∈ h0Rows := by decide
private lemma h0_mem_10 : [21,34,35,63,67,76,78,85,89,99,158,160] ∈ h0Rows := by decide
private lemma h0_mem_11 : [37,43] ∈ h0Rows := by decide

private lemma listMem_iff (u : List ℕ) (x : ℕ) : listMem u x = true ↔ x ∈ u := by
  simp [listMem]

private lemma not_strong_M0 (tape : ℕ) (hpack : pack48 words = tape) :
    open scoped Classical in
    letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
    let D := Finset.range 171
    let I := Finset.range 175
    let r := fun i : ℕ => D.filter fun x =>
      ∃ j ∈ Finset.range 6, (tape / 2 ^ (8 * (6 * x + j))) % 256 = i + 1
    let L : Finset ℕ := {30,37,47,103,121,173}
    let B := (I \ L).image r
    let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
    let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
    let H₀ : Finset (Finset ℕ) := {{12,142},{80,86,90},{83,119,132},{0,17,30,63,135,141},{124,126,169},{46,121,131,164},{55,134,148},{83,91,135,139,158},{0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170},{164,165},{21,34,35,63,67,76,78,85,89,99,158,160},{37,43}}
    let M₀ := B ∪ H₀
    ∃ w v : ℕ → ℝ, good w ∧ good v ∧ (∀ U ∈ M₀, (lin U w) ^ 2 = (lin U v) ^ 2) ∧ ∃ x ∈ D, w x ≠ v x := by
  let w : ℕ → ℝ := fun x => (wList.getD x 0 : ℝ)
  let v : ℕ → ℝ := fun x => (vList.getD x 0 : ℝ)
  have h0D : 0 ∈ Finset.range 171 := Finset.mem_range.mpr (by omega)
  have h1D : 1 ∈ Finset.range 171 := Finset.mem_range.mpr (by omega)
  have h2D : 2 ∈ Finset.range 171 := Finset.mem_range.mpr (by omega)
  refine ⟨w, v, ?_, ?_, ?_, 0, h0D, ?_⟩
  · have hw_pos : ∀ x ∈ Finset.range 171, 0 < w x := fun x hx =>
      list_getD_pos wList wList_pos x (by rw [wList_len]; exact Finset.mem_range.mp hx)
    refine ⟨fun x hx => le_of_lt (hw_pos x hx), ?_⟩
    have hsub : triple012 ⊆ (Finset.range 171).filter (fun x => 0 < w x) := by
      intro x hx
      rw [Finset.mem_filter]
      rcases (mem_triple012_iff x).mp hx with rfl | rfl | rfl
      · exact ⟨h0D, hw_pos 0 h0D⟩
      · exact ⟨h1D, hw_pos 1 h1D⟩
      · exact ⟨h2D, hw_pos 2 h2D⟩
    exact le_trans card_triple_012 (Finset.card_le_card hsub)
  · have hv_pos : ∀ x ∈ Finset.range 171, 0 < v x := fun x hx =>
      list_getD_pos vList vList_pos x (by rw [vList_len]; exact Finset.mem_range.mp hx)
    refine ⟨fun x hx => le_of_lt (hv_pos x hx), ?_⟩
    have hsub : triple012 ⊆ (Finset.range 171).filter (fun x => 0 < v x) := by
      intro x hx
      rw [Finset.mem_filter]
      rcases (mem_triple012_iff x).mp hx with rfl | rfl | rfl
      · exact ⟨h0D, hv_pos 0 h0D⟩
      · exact ⟨h1D, hv_pos 1 h1D⟩
      · exact ⟨h2D, hv_pos 2 h2D⟩
    exact le_trans card_triple_012 (Finset.card_le_card hsub)
  · intro U hU
    letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
    rcases Finset.mem_union.mp hU with hUB | hUH
    · rcases Finset.mem_image.mp hUB with ⟨i, hi, rfl⟩
      rcases Finset.mem_sdiff.mp hi with ⟨hiI, hiNotL⟩
      have hi175 : i < 175 := Finset.mem_range.mp hiI
      have hiL : isL i = false := by
        cases h : isL i
        · rfl
        · exfalso
          apply hiNotL
          simp only [isL, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      have hmem_iff : ∀ x ∈ Finset.range 171,
          x ∈ (Finset.range 171).filter (fun x =>
            ∃ j ∈ Finset.range 6, (tape / 2 ^ (8 * (6 * x + j))) % 256 = i + 1) ↔
          wordHas (words.getD x 0) (i + 1) = true := by
        intro x hx
        have hx' : x < 171 := Finset.mem_range.mp hx
        rw [Finset.mem_filter, wordHas_iff]
        refine ⟨fun h => ?_, fun h => ⟨hx, ?_⟩⟩
        · rcases h.2 with ⟨j, hj, hval⟩
          refine ⟨j, hj, ?_⟩
          have hdiv := pack48_div_mod words x j words_lt
            (by rw [words_len]; exact hx') (Finset.mem_range.mp hj)
          rw [hpack] at hdiv
          rw [← hdiv, hval]
        · rcases h with ⟨j, hj, hval⟩
          refine ⟨j, hj, ?_⟩
          have hdiv := pack48_div_mod words x j words_lt
            (by rw [words_len]; exact hx') (Finset.mem_range.mp hj)
          rw [hpack] at hdiv
          rw [hdiv, hval]
      dsimp only
      have hlw : (∑ x ∈ Finset.range 171,
          if x ∈ (Finset.range 171).filter (fun x =>
            ∃ j ∈ Finset.range 6, (tape / 2 ^ (8 * (6 * x + j))) % 256 = i + 1)
          then -w x else w x) =
          (linWordRow (i + 1) words wList : ℝ) := by
        rw [linWordRow_eq (i + 1) words wList (by rw [words_len, wList_len]), wList_len]
        exact Finset.sum_congr rfl fun x hx => ite_neg_congr _ _ (hmem_iff x hx) (w x)
      have hlv : (∑ x ∈ Finset.range 171,
          if x ∈ (Finset.range 171).filter (fun x =>
            ∃ j ∈ Finset.range 6, (tape / 2 ^ (8 * (6 * x + j))) % 256 = i + 1)
          then -v x else v x) =
          (linWordRow (i + 1) words vList : ℝ) := by
        rw [linWordRow_eq (i + 1) words vList (by rw [words_len, vList_len]), vList_len]
        exact Finset.sum_congr rfl fun x hx => ite_neg_congr _ _ (hmem_iff x hx) (v x)
      rw [hlw, hlv, sq, sq]
      exact_mod_cast checkB_spec 175 i checkB_true hi175 hiL
    · have hU_list : ∃ u ∈ h0Rows, ∀ x, x ∈ U ↔ listMem u x = true := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hUH
        rcases hUH with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨_, h0_mem_0, fun x => by simp [listMem_iff]⟩
        · exact ⟨_, h0_mem_1, fun x => by simp [listMem_iff]⟩
        · exact ⟨_, h0_mem_2, fun x => by simp [listMem_iff]⟩
        · exact ⟨_, h0_mem_3, fun x => by simp [listMem_iff]⟩
        · exact ⟨_, h0_mem_4, fun x => by simp [listMem_iff]⟩
        · exact ⟨_, h0_mem_5, fun x => by simp [listMem_iff]⟩
        · exact ⟨_, h0_mem_6, fun x => by simp [listMem_iff]⟩
        · exact ⟨_, h0_mem_7, fun x => by simp [listMem_iff]⟩
        · exact ⟨_, h0_mem_8, fun x => by simp [listMem_iff]⟩
        · exact ⟨_, h0_mem_9, fun x => by simp [listMem_iff]⟩
        · exact ⟨_, h0_mem_10, fun x => by simp [listMem_iff]⟩
        · exact ⟨_, h0_mem_11, fun x => by simp [listMem_iff]⟩
      rcases hU_list with ⟨u, hu, hiff⟩
      dsimp only
      have hlw : (∑ x ∈ Finset.range 171, if x ∈ U then -w x else w x) =
          (linFromPred (listMem u) wList : ℝ) := by
        rw [linFromPred_eq, wList_len]
        exact Finset.sum_congr rfl fun x _ => ite_neg_congr _ _ (hiff x) (w x)
      have hlv : (∑ x ∈ Finset.range 171, if x ∈ U then -v x else v x) =
          (linFromPred (listMem u) vList : ℝ) := by
        rw [linFromPred_eq, vList_len]
        exact Finset.sum_congr rfl fun x _ => ite_neg_congr _ _ (hiff x) (v x)
      rw [hlw, hlv, sq, sq]
      exact_mod_cast checkH0_spec h0Rows u checkH0_true hu
  · intro heq0
    dsimp only [w, v] at heq0
    exact wv0_ne (by exact_mod_cast heq0)

end Ou03Refute

theorem Conjectures.Cuts.Refuteda990495fe7c26fda7302446 : ¬ (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let L : Finset ℕ := {30,37,47,103,121,173}
let B := (I \ L).image r
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let laws := D.powerset.filter fun W => Even W.card ∧ ∀ U ∈ B, Even (U ∩ W).card
let ok := fun U : Finset ℕ => ∀ W ∈ laws, Even (U ∩ W).card
let small := fun C : Finset ℕ => C ⊆ D ∧ C ∉ B ∧ C.card ≤ 85
let quads := fun M : Finset (Finset ℕ) => (M.powersetCard 4).filter fun F =>
  ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧ ∀ C ∈ F, lin C m = 0
let free := fun M : Finset (Finset ℕ) => quads M = ∅
let full := fun M : Finset (Finset ℕ) =>
  ∀ d : ℕ → ℝ, (∀ C ∈ M, lin C d = 0) → ∀ x ∈ D, d x = 0
let double := fun M : Finset (Finset ℕ) => ∀ F ∈ M.powersetCard 2, full (M \ F)
let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let strong := fun M : Finset (Finset ℕ) => ∀ C ∈ M, ∀ w v : ℕ → ℝ, good w → good v →
  (∀ U ∈ M.erase C, (lin U w)^2 = (lin U v)^2) → ∀ x ∈ D, w x = v x
let H₀ : Finset (Finset ℕ) := {{12,142},{80,86,90},{83,119,132},{0,17,30,63,135,141},{124,126,169},{46,121,131,164},{55,134,148},{83,91,135,139,158},{0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170},{164,165},{21,34,35,63,67,76,78,85,89,99,158,160},{37,43}}
let M₀ := B ∪ H₀
let fixes := D.powerset.filter fun C => small C ∧ ok C ∧ C ∉ M₀ ∧ free (insert C M₀) ∧ double (insert C M₀)
∃ C ∈ fixes, strong (insert C M₀)) := by
  open scoped Classical in
  letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
  intro h
  rcases h with ⟨C, hC, hstrong⟩
  have hCnotM0 : C ∉ _ := (Finset.mem_filter.mp hC).2.2.2.1
  rcases Ou03Refute.not_strong_M0 Ou03Refute.tapeVal Ou03Refute.pack48_eq with ⟨w, v, hgw, hgv, heq, x, hxD, hne⟩
  have h1 := hstrong C (Finset.mem_insert_self C _) w v hgw hgv (by
    rw [Finset.erase_insert hCnotM0]
    exact heq) x hxD
  exact hne h1
