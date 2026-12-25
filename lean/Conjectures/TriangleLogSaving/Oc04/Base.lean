import Mathlib

namespace Oc04Proof
open Finset

def D : Finset ℕ := Finset.range 171
def I : Finset ℕ := Finset.range 175

def tape : ℕ := 45959180122458850824264489642639112495715737178210841147084406045072186493789106686546492742633422984881043557048435199002130415590474513310817495718879228397179341638765565844842007521320988819034294274157274548125756202080943301157050122987050221063712221033842417996115456241362747141886783119991195445041236496491502294114003272072590257859703287965751943041055267777788594452711193534156636598899060331327174785777703616733142435624525322175525396462909545804293087869970245163714067802642415812460836710638467373455121978209163703050724838465964452258063032091005582442640692992739220050546915615887364825373011460717026901312078947911378449313023559840919551361153783153449737348165361751195365295305091843037193853639440420650145612656033768832596903615853328811878309781447637184187575446453403661695032526039738660662136023908763178521578868437825809662457144429530762603162346669240312360570613936652433238831803124563764671547882369918228349704153269466204622897102080247503902713815346729379523137400088801844827080636468153120859224679409711405488078487108213313107908861627332689872256542693232297176077911412070803489482528644514349315558670461681309441587268687159543377689334810682765862028394944452992181608902368175445026121549243190327654979877064609583053456491599295954815265419786427431474547926297624149052111236012578421472004490174467927783831068326499371712329332440965821627618017553173211991174176633058800493918323846523209435014809214273424901167695021473222550230877500285508563079140347285517750612756042547315271851443473586851860568155738399850239927241044534200025987825809623719166395703252221526639326814858337943440105899497653327312982005581682198356729417510411422766757505282114997604737949635970991030872934718081600577184069352153246889925202166994691160693194007869219980809546776618736046515821624703791065385912768212140869582529946343430965372913911771223189275744788422504348145432660419505936315571557467818258406205935519430986653080387933343819942141963889629329017302861243203922877155976877435000168047097269952039260248064573198370329591607547695509319004507759348287562174164353400851232406519185281468305621477064378342334360093527299624053180579734164868480093842383455684347506907700409831259414413119705002162950203650111899151449884088735797350338619629328011153086101448948202243411278281934321442814419701145087828709623079917639259842177764122430798109703527067314635131915300198831073575834290467735605000

def peelBytes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, t => (t % 256) :: peelBytes n (t / 256)

lemma peelBytes_getD : ∀ (n k t : ℕ), k < n →
    (peelBytes n t).getD k 0 = (t / 2 ^ (8 * k)) % 256 := by
  intro n
  induction n with
  | zero => intro k t hk; omega
  | succ n ih =>
    intro k t hk
    cases k with
    | zero => simp [peelBytes]
    | succ k =>
      simp only [peelBytes, List.getD_cons_succ]
      rw [ih k (t / 256) (by omega), Nat.div_div_eq_div_mul]
      have hpow : 256 * 2 ^ (8 * k) = 2 ^ (8 * (k + 1)) := by
        rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add]
        congr 1; omega
      rw [hpow]

def tapeBytes : List ℕ := peelBytes 1026 tape

lemma tapeByte_eq {x j : ℕ} (hx : x < 171) (hj : j < 6) :
    tapeBytes.getD (6 * x + j) 0 = (tape / 2 ^ (8 * (6 * x + j))) % 256 :=
  peelBytes_getD 1026 (6 * x + j) tape (by omega)

def row (i : ℕ) : Finset ℕ :=
  D.filter fun x => ∃ j ∈ Finset.range 6, (tape / 2 ^ (8 * (6 * x + j))) % 256 = i + 1

def allIdxAux {α : Type*} (p : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | k, a :: l => p k a && allIdxAux p (k + 1) l

lemma allIdxAux_getD {α : Type*} (p : ℕ → α → Bool) (d : α) :
    ∀ (l : List α) (k idx : ℕ), allIdxAux p k l = true → idx < l.length →
      p (k + idx) (l.getD idx d) = true
  | [], _, _, _, h => by simp at h
  | a :: _, k, 0, h, _ => by
    simp only [allIdxAux, Bool.and_eq_true] at h
    simpa [Nat.add_zero] using h.1
  | _ :: l, k, idx + 1, h, hlt => by
    simp only [allIdxAux, Bool.and_eq_true] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hlt
    have := allIdxAux_getD p d l (k + 1) idx h.2 hlt
    rwa [show k + 1 + idx = k + (idx + 1) by omega] at this

def colList : List (List ℕ) :=
[
[7,14,27,28,29],[6,12,21,60,118,130],[6,14,22,59,119,159],[0,1,24,30,31],[2,18,21,32,33],[8,11,25,51,122,168],
[6,17,19,43,119,151],[6,13,24,44,118,134],[9,10,11,34,35],[4,10,20,34,113,153],[3,16,26,36,37],[4,11,23,35,114,164],
[8,16,22,42,124,143],[5,15,27,38,39],[7,13,21,28,135,156],[3,13,27,29,109,136],[0,1,22,40,41],[6,12,21,55,131,156],
[7,12,24,56,120,132],[3,12,22,36,42],[8,17,24,43,44],[9,13,24,48,125,136],[6,13,19,47,137,152],[6,14,25,45,46],
[7,13,21,49,136,157],[8,13,27,50,122,137],[6,16,24,47,48],[1,17,25,57,146,169],[9,15,25,58,125,170],[0,14,26,30,138,171],
[7,17,27,49,50],[1,15,26,31,141,172],[8,14,23,46,52,124],[6,18,23,45,148,164],[7,11,23,51,52],[2,16,22,37,106,160],
[5,13,25,53,54],[7,18,25,32,120,170],[6,15,24,55,56],[7,16,21,33,121,144],[5,16,21,53,145,158],[1,15,21,57,58],
[2,16,25,54,107,143],[8,15,22,38,122,161],[8,12,27,39,123,132],[3,14,21,59,60],[0,12,25,40,130,168],[1,16,25,41,145,170],
[8,15,19,61,62],[8,14,26,61,139,172],[7,16,19,71,72],[7,15,22,71,142,159],[5,16,22,72,115,162],[2,17,24,108,146,166],
[5,14,22,116,138,160],[4,15,26,62,113,171],[3,17,19,112,147,152],[9,16,20,126,143,154],[0,12,25,105,132,170],[2,14,22,107,139,161],
[9,14,21,127,138,157],[9,15,22,126,141,162],[3,16,20,112,144,153],[4,12,21,114,132,157],[1,18,19,73,74],[9,18,22,73,80,125],
[9,13,19,74,126,134],[0,13,23,75,76],[4,13,22,75,114,160],[4,16,23,76,113,144],[0,10,20,77,78],[8,10,11,77,123,129],
[8,12,20,78,122,131],[7,10,22,79,80],[7,18,24,79,148,167],[2,10,19,85,86],[2,17,24,85,147,165],[6,17,19,86,118,146],
[1,11,23,87,88],[3,10,11,87,111,128],[3,15,23,88,109,142],[4,12,21,113,133,158],[2,13,23,106,135,164],[9,13,24,127,135,167],
[2,12,20,107,133,153],[2,11,26,95,96],[2,13,22,95,134,159],[8,13,26,96,124,136],[7,18,24,98,121,149],[5,11,24,97,98],
[5,18,26,97,148,172],[3,11,25,109,129,169],[6,10,20,63,64],[8,10,21,63,122,157],[8,15,20,64,124,142],[4,14,19,65,66],
[9,12,19,66,125,130],[9,14,24,65,126,165],[6,11,27,67,68],[3,11,25,67,110,170],[3,15,27,68,111,141],[4,17,24,69,70],
[5,14,24,70,115,139],[5,17,25,69,116,168],[5,16,21,117,143,157],[2,16,20,108,145,155],[8,13,26,123,135,173],[3,16,23,111,145,164],
[3,13,22,110,135,162],[6,14,22,118,140,162],[9,18,22,127,149,161],[3,17,22,111,146,161],[2,14,19,108,140,152],[7,12,27,121,130,174],
[5,17,23,81,82],[5,12,24,81,130,166],[2,17,24,82,107,167],[9,12,23,83,84],[5,12,20,84,115,154],[9,14,20,83,139,155],
[0,14,21,105,140,158],[5,17,26,115,146,171],[9,15,25,127,142,168],[4,13,22,113,136,161],[5,14,24,117,140,167],[2,15,27,107,142,174],
[4,10,20,114,128,155],[8,18,27,91,92],[8,12,20,91,130,155],[2,12,27,92,108,131],[4,18,20,93,94],[4,15,26,93,142,173],
[2,15,20,94,106,141],[4,15,25,114,141,169],[8,15,23,123,141,163],[3,16,23,110,143,163],[5,17,25,117,147,170],[7,13,26,121,137,172],
[2,14,19,106,138,151],[9,18,21,126,148,156],[8,10,21,124,128,156],[9,14,26,125,140,173],[9,12,19,127,133,152],[8,14,23,122,140,164],
[3,18,22,109,148,160],[8,14,20,123,138,154],[3,13,24,111,137,165],[3,13,27,112,134,174],[3,18,25,112,150,168],[5,18,25,115,149,169],
[2,13,23,108,136,163],[6,18,21,119,149,158],[5,12,24,116,131,165],[4,11,27,113,129,174],[3,18,19,110,149,151],[7,13,26,120,134,171],
[9,16,27,89,90],[7,16,22,90,120,161],[9,17,22,89,147,160],[0,1,27,99,100],[0,12,25,99,133,169],[1,16,25,100,144,168],
[1,17,20,101,102],[0,1,26,101,105,173],[9,17,26,102,127,172],[7,13,20,103,104],[7,18,24,103,150,165],[6,13,24,104,119,166],
[8,16,22,123,144,159],[5,18,22,117,150,159],[6,18,23,118,150,163]
]

def colRows (x : ℕ) : List ℕ := colList.getD x []

lemma colList_len : colList.length = 171 := by decide +kernel

def colCheckPoint (x : ℕ) (cs : List ℕ) : Bool :=
  let b0 := tapeBytes.getD (6 * x) 0
  let b1 := tapeBytes.getD (6 * x + 1) 0
  let b2 := tapeBytes.getD (6 * x + 2) 0
  let b3 := tapeBytes.getD (6 * x + 3) 0
  let b4 := tapeBytes.getD (6 * x + 4) 0
  let b5 := tapeBytes.getD (6 * x + 5) 0
  decide cs.Nodup &&
  cs.all (fun i => decide (i < 175)) &&
  (List.range 175).all fun i =>
    let t := i + 1
    cs.contains i == (b0 == t || b1 == t || b2 == t || b3 == t || b4 == t || b5 == t)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma colCheck_ok : allIdxAux colCheckPoint 0 colList = true := by decide +kernel

lemma colCheck_at {x : ℕ} (hx : x < 171) : colCheckPoint x (colRows x) = true := by
  have h := allIdxAux_getD colCheckPoint [] colList 0 x colCheck_ok (by rw [colList_len]; exact hx)
  simpa [colRows] using h

lemma colRows_nodup {x : ℕ} (hx : x < 171) : (colRows x).Nodup := by
  have h := colCheck_at hx
  unfold colCheckPoint at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

lemma colRows_lt {x i : ℕ} (hx : x < 171) (hi : i ∈ colRows x) : i < 175 := by
  have h := colCheck_at hx
  unfold colCheckPoint at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.2 i hi

lemma mem_colRows_iff {x i : ℕ} (hx : x < 171) (hi : i < 175) :
    i ∈ colRows x ↔ x ∈ row i := by
  have h := colCheck_at hx
  unfold colCheckPoint at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have hi' := h.2 i (List.mem_range.mpr hi)
  have h1 : i ∈ colRows x ↔ (colRows x).contains i = true := List.contains_iff_mem.symm
  rw [h1, hi']
  simp only [row, Finset.mem_filter, D, Finset.mem_range, hx, true_and,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro hor
    rcases hor with (((((h0 | h0) | h0) | h0) | h0) | h0)
    · exact ⟨0, by omega, by rw [← tapeByte_eq hx (by omega)]; exact h0⟩
    · exact ⟨1, by omega, by rw [← tapeByte_eq hx (by omega)]; exact h0⟩
    · exact ⟨2, by omega, by rw [← tapeByte_eq hx (by omega)]; exact h0⟩
    · exact ⟨3, by omega, by rw [← tapeByte_eq hx (by omega)]; exact h0⟩
    · exact ⟨4, by omega, by rw [← tapeByte_eq hx (by omega)]; exact h0⟩
    · exact ⟨5, by omega, by rw [← tapeByte_eq hx (by omega)]; exact h0⟩
  · rintro ⟨j, hj, hbj⟩
    rw [← tapeByte_eq hx hj] at hbj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.add_zero] at hbj; simp only [hbj, true_or]
    · simp only [hbj, true_or, or_true]
    · simp only [hbj, true_or, or_true]
    · simp only [hbj, true_or, or_true]
    · simp only [hbj, true_or, or_true]
    · simp only [hbj, or_true]

def maskOfAux (i : ℕ) : ℕ → List (List ℕ) → ℕ
  | _, [] => 0
  | x, cs :: rest => (if cs.contains i then 2 ^ x else 0) ||| maskOfAux i (x + 1) rest

lemma maskOfAux_testBit (i : ℕ) : ∀ (css : List (List ℕ)) (k x : ℕ),
    (maskOfAux i k css).testBit x =
      if k ≤ x ∧ x < k + css.length then (css.getD (x - k) []).contains i else false
  | [], k, x => by simp [maskOfAux]
  | cs :: rest, k, x => by
    simp only [maskOfAux, Nat.testBit_or]
    rw [maskOfAux_testBit i rest (k + 1) x]
    by_cases hxk : x = k
    · subst hxk
      have h1 : (if cs.contains i = true then 2 ^ x else 0).testBit x = cs.contains i := by
        cases hci : cs.contains i <;> simp
      have h2 : ¬ (x + 1 ≤ x ∧ x < x + 1 + rest.length) := by omega
      have h3 : x ≤ x ∧ x < x + (cs :: rest).length := by simp
      rw [h1]
      simp only [h2, h3, and_self, ↓reduceIte, Bool.or_false, Nat.sub_self, List.getD_cons_zero]
    · have h1 : (if cs.contains i = true then 2 ^ k else 0).testBit x = false := by
        cases hci : cs.contains i
        · simp
        · simp [Ne.symm hxk]
      rw [h1, Bool.false_or]
      by_cases hlt : k + 1 ≤ x ∧ x < k + 1 + rest.length
      · have hlt' : k ≤ x ∧ x < k + (cs :: rest).length := by simp; omega
        simp only [hlt, hlt']
        have hsub : x - k = (x - (k + 1)) + 1 := by omega
        rw [hsub, List.getD_cons_succ]
      · have hlt' : ¬ (k ≤ x ∧ x < k + (cs :: rest).length) := by simp; omega
        simp only [hlt, hlt', ↓reduceIte]

def rowMasks : List ℕ := (List.range 175).map fun i => maskOfAux i 0 colList
def rmask (i : ℕ) : ℕ := rowMasks.getD i 0
lemma rowMasks_len : rowMasks.length = 175 := by simp [rowMasks]

lemma rmask_eq {i : ℕ} (hi : i < 175) : rmask i = maskOfAux i 0 colList := by
  unfold rmask rowMasks
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

lemma testBit_rmask {i x : ℕ} (hi : i < 175) (hx : x < 171) :
    (rmask i).testBit x = true ↔ x ∈ row i := by
  rw [rmask_eq hi, maskOfAux_testBit, colList_len]
  have hlt : 0 ≤ x ∧ x < 0 + 171 := by omega
  simp only [hlt, Nat.sub_zero]
  exact List.contains_iff_mem.trans (mem_colRows_iff hx hi)

lemma rmask_testBit_ge {i x : ℕ} (hi : i < 175) (hx : 171 ≤ x) :
    (rmask i).testBit x = false := by
  rw [rmask_eq hi, maskOfAux_testBit, colList_len]
  have hlt : ¬ (0 ≤ x ∧ x < 0 + 171) := by omega
  simp only [hlt, ↓reduceIte]

lemma row_subset_D (i : ℕ) : row i ⊆ D := fun _ hx => (Finset.mem_filter.mp hx).1

def adjB (i j : ℕ) : Bool :=
  let mi := rmask i
  let mj := rmask j
  let m := mi &&& mj
  m != 0 && m != mi && m != mj

def fullMask : ℕ := 2 ^ 171 - 1

def pairsDistinctAux : List ℕ → Bool
  | [] => true
  | m :: rest =>
    rest.all (fun m2 => m != m2 && (m ||| m2) != fullMask) && pairsDistinctAux rest

lemma pairsDistinctAux_getD : ∀ (l : List ℕ) (i j : ℕ),
    pairsDistinctAux l = true → i < j → j < l.length →
    l.getD i 0 ≠ l.getD j 0 ∧ (l.getD i 0 ||| l.getD j 0) ≠ fullMask
  | [], _, _, _, _, hj => by simp at hj
  | a :: rest, 0, j + 1, h, _, hj => by
    simp only [pairsDistinctAux, Bool.and_eq_true, List.all_eq_true] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
    have hmem : rest.getD j 0 ∈ rest := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact List.getElem_mem hj
    have h2 := h.1 (rest.getD j 0) hmem
    simp only [bne_iff_ne, ne_eq] at h2
    exact h2
  | _ :: rest, i + 1, j + 1, h, hij, hj => by
    simp only [pairsDistinctAux, Bool.and_eq_true] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
    exact pairsDistinctAux_getD rest i j h.2 (by omega) hj

set_option maxHeartbeats 80000000 in
lemma rows_distinct_and_union_lt : pairsDistinctAux rowMasks = true := by decide +kernel

lemma row_ne_of_lt {i j : ℕ} (hi : i < 175) (hj : j < 175) (hij : i < j) : row i ≠ row j := by
  intro heq
  have h2 := pairsDistinctAux_getD rowMasks i j rows_distinct_and_union_lt hij (by rw [rowMasks_len]; exact hj)
  change rmask i ≠ rmask j ∧ (rmask i ||| rmask j) ≠ fullMask at h2
  apply h2.1
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < 171
  · apply Bool.eq_iff_iff.mpr
    rw [testBit_rmask hi hx, testBit_rmask hj hx, heq]
  · rw [rmask_testBit_ge hi (by omega), rmask_testBit_ge hj (by omega)]

lemma exists_outside_union {i j : ℕ} (hi : i < 175) (hj : j < 175) (hij : i < j) :
    ∃ x ∈ D, x ∉ row i ∧ x ∉ row j := by
  have h2 := pairsDistinctAux_getD rowMasks i j rows_distinct_and_union_lt hij (by rw [rowMasks_len]; exact hj)
  change rmask i ≠ rmask j ∧ (rmask i ||| rmask j) ≠ fullMask at h2
  by_contra hall
  have hall' : ∀ x ∈ D, x ∉ row i → x ∈ row j := fun x hx hxi =>
    Classical.byContradiction fun hxj => hall ⟨x, hx, hxi, hxj⟩
  apply h2.2
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < 171
  · have hmem : x ∈ D := Finset.mem_range.mpr hx
    have hfull : fullMask.testBit x = true := by
      unfold fullMask; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hx
    rw [hfull, Nat.testBit_or]
    by_cases hxi : x ∈ row i
    · rw [(testBit_rmask hi hx).mpr hxi]; rfl
    · have hxj : x ∈ row j := hall' x hmem hxi
      rw [(testBit_rmask hj hx).mpr hxj]; simp
  · have hfull : fullMask.testBit x = false := by
      unfold fullMask; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
    rw [hfull, Nat.testBit_or, rmask_testBit_ge hi (by omega), rmask_testBit_ge hj (by omega)]
    rfl

lemma adjB_props {i j : ℕ} (hi : i < 175) (hj : j < 175) (ha : adjB i j = true) :
    (∃ x ∈ D, x ∈ row i ∧ x ∈ row j) ∧
    (∃ x ∈ D, x ∈ row i ∧ x ∉ row j) ∧
    (∃ x ∈ D, x ∉ row i ∧ x ∈ row j) := by
  unfold adjB at ha
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at ha
  refine ⟨?_, ?_, ?_⟩
  · by_contra hno
    apply ha.1.1
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hx : x < 171
    · cases h1 : (rmask i).testBit x <;> cases h2 : (rmask j).testBit x <;> simp
      exfalso; exact hno ⟨x, Finset.mem_range.mpr hx, (testBit_rmask hi hx).mp h1, (testBit_rmask hj hx).mp h2⟩
    · rw [rmask_testBit_ge hi (by omega)]; rfl
  · by_contra hno
    apply ha.1.2
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_and]
    by_cases hx : x < 171
    · cases h1 : (rmask i).testBit x
      · rfl
      · have hxj : x ∈ row j := Classical.byContradiction fun h =>
          hno ⟨x, Finset.mem_range.mpr hx, (testBit_rmask hi hx).mp h1, h⟩
        rw [(testBit_rmask hj hx).mpr hxj]; rfl
    · rw [rmask_testBit_ge hi (by omega)]; rfl
  · by_contra hno
    apply ha.2
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_and]
    by_cases hx : x < 171
    · cases h2 : (rmask j).testBit x
      · simp
      · have hxi : x ∈ row i := Classical.byContradiction fun h =>
          hno ⟨x, Finset.mem_range.mpr hx, h, (testBit_rmask hj hx).mp h2⟩
        rw [(testBit_rmask hi hx).mpr hxi]; rfl
    · rw [rmask_testBit_ge hj (by omega)]; simp

def lin (U : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ x ∈ D, if x ∈ U then -w x else w x

lemma lin_eq_sub {U : Finset ℕ} (hU : U ⊆ D) (w : ℕ → ℝ) :
    lin U w = (∑ x ∈ D, w x) - 2 * (∑ x ∈ U, w x) := by
  unfold lin
  have h1 : (∑ x ∈ D, if x ∈ U then -w x else w x) =
      (∑ x ∈ D, w x) - 2 * (∑ x ∈ D, if x ∈ U then w x else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have hfilt : D.filter (fun x => x ∈ U) = U := by
    ext x; simp only [Finset.mem_filter]
    exact ⟨fun hx => hx.2, fun hx => ⟨hU hx, hx⟩⟩
  rw [h1, ← Finset.sum_filter, hfilt]

lemma lin_add (U : Finset ℕ) (w v : ℕ → ℝ) :
    lin U (fun x => w x + v x) = lin U w + lin U v := by
  unfold lin; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring

lemma lin_sub (U : Finset ℕ) (w v : ℕ → ℝ) :
    lin U (fun x => w x - v x) = lin U w - lin U v := by
  unfold lin; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring

lemma lin_smul (U : Finset ℕ) (c : ℝ) (w : ℕ → ℝ) :
    lin U (fun x => c * w x) = c * lin U w := by
  unfold lin; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring

lemma flip_adj {w v : ℕ → ℝ} (hw : ∀ x ∈ D, 0 < w x) (hv : ∀ x ∈ D, 0 < v x)
    {i j : ℕ} (hi : i < 175) (hj : j < 175) (hij : i < j)
    (hfi : lin (row i) w = -lin (row i) v) (hfj : lin (row j) w = -lin (row j) v) :
    adjB i j = true := by
  let u : ℕ → ℝ := fun x => w x + v x
  have hu : ∀ x ∈ D, 0 < u x := fun x hx => add_pos (hw x hx) (hv x hx)
  have hui : lin (row i) u = 0 := by rw [lin_add]; linarith
  have huj : lin (row j) u = 0 := by rw [lin_add]; linarith
  have hsi : 2 * ∑ x ∈ row i, u x = ∑ x ∈ D, u x := by
    have := lin_eq_sub (row_subset_D i) u; linarith
  have hsj : 2 * ∑ x ∈ row j, u x = ∑ x ∈ D, u x := by
    have := lin_eq_sub (row_subset_D j) u; linarith
  have hnot_disj : (rmask i &&& rmask j) ≠ 0 := by
    intro h0
    have hdisj : Disjoint (row i) (row j) := by
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have hx : x < 171 := Finset.mem_range.mp (row_subset_D i hxi)
      have hb : (rmask i &&& rmask j).testBit x = true := by
        rw [Nat.testBit_and, (testBit_rmask hi hx).mpr hxi, (testBit_rmask hj hx).mpr hxj]; rfl
      rw [h0] at hb; simp at hb
    obtain ⟨z, hzD, hzi, hzj⟩ := exists_outside_union hi hj hij
    have hsub : insert z (row i ∪ row j) ⊆ D := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | h1 | h2
      · exact hzD
      · exact row_subset_D i h1
      · exact row_subset_D j h2
    have hsum_le : ∑ x ∈ insert z (row i ∪ row j), u x ≤ ∑ x ∈ D, u x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => le_of_lt (hu x hx)
    have hz_not : z ∉ row i ∪ row j := by simp [hzi, hzj]
    rw [Finset.sum_insert hz_not, Finset.sum_union hdisj] at hsum_le
    linarith [hu z hzD]
  have hnot_sub_ij : (rmask i &&& rmask j) ≠ rmask i := by
    intro hsub_bit
    have hsub : row i ⊆ row j := by
      intro x hxi
      have hx : x < 171 := Finset.mem_range.mp (row_subset_D i hxi)
      have hb : (rmask i &&& rmask j).testBit x = true := by
        rw [hsub_bit]; exact (testBit_rmask hi hx).mpr hxi
      rw [Nat.testBit_and, Bool.and_eq_true] at hb
      exact (testBit_rmask hj hx).mp hb.2
    have hssub : row i ⊂ row j := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, row_ne_of_lt hi hj hij⟩
    obtain ⟨z, hzj, hzi⟩ := Finset.exists_of_ssubset hssub
    have hle : ∑ x ∈ insert z (row i), u x ≤ ∑ x ∈ row j, u x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset_iff.mpr ⟨hzj, hsub⟩)
        fun x hx _ => le_of_lt (hu x (row_subset_D j hx))
    rw [Finset.sum_insert hzi] at hle
    linarith [hu z (row_subset_D j hzj)]
  have hnot_sub_ji : (rmask i &&& rmask j) ≠ rmask j := by
    intro hsub_bit
    have hsub : row j ⊆ row i := by
      intro x hxj
      have hx : x < 171 := Finset.mem_range.mp (row_subset_D j hxj)
      have hb : (rmask i &&& rmask j).testBit x = true := by
        rw [hsub_bit]; exact (testBit_rmask hj hx).mpr hxj
      rw [Nat.testBit_and, Bool.and_eq_true] at hb
      exact (testBit_rmask hi hx).mp hb.1
    have hssub : row j ⊂ row i :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, (row_ne_of_lt hi hj hij).symm⟩
    obtain ⟨z, hzi, hzj⟩ := Finset.exists_of_ssubset hssub
    have hle : ∑ x ∈ insert z (row j), u x ≤ ∑ x ∈ row i, u x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset_iff.mpr ⟨hzi, hsub⟩)
        fun x hx _ => le_of_lt (hu x (row_subset_D i hx))
    rw [Finset.sum_insert hzj] at hle
    linarith [hu z (row_subset_D i hzi)]
  unfold adjB
  simp [hnot_disj, hnot_sub_ij, hnot_sub_ji]

lemma list_sum_eq_finset_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

lemma list_map_getD_eq {α : Type*} (d : α) :
    ∀ (l : List α), (List.range l.length).map (fun i => l.getD i d) = l
  | [] => rfl
  | a :: l => by
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.getD_cons_zero]
    congr 1
    have hcomp : (fun i => (a :: l).getD i d) ∘ Nat.succ = (fun i => l.getD i d) := funext fun _ => rfl
    rw [hcomp, list_map_getD_eq d l]

lemma colRows_sum_eq {α : Type*} [AddCommMonoid α] {x : ℕ} (hx : x < 171) (f : ℕ → α) :
    ∑ i ∈ I.filter (fun i => x ∈ row i), f i = ((colRows x).map f).sum := by
  have hset : I.filter (fun i => x ∈ row i) = (colRows x).toFinset := by
    ext i
    simp only [Finset.mem_filter, I, Finset.mem_range, List.mem_toFinset]
    exact ⟨fun ⟨hi, hxi⟩ => (mem_colRows_iff hx hi).mpr hxi,
      fun hm => ⟨colRows_lt hx hm, (mem_colRows_iff hx (colRows_lt hx hm)).mp hm⟩⟩
  rw [hset, List.sum_toFinset _ (colRows_nodup hx)]

-- Exact 4 x 175 integer cokernel K with K * M = 0
def kRow0 : List ℤ := [-1,-1,-1,-1,-1,-1,-1,-3,-1,-1,-1,-1,-3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,1,-3,-1,2,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,-2,0,0,2,0,0,2,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,-2,-2,2,2,2,0]
def kRow1 : List ℤ := [1,1,1,1,1,1,1,-5,1,1,1,1,6,1,1,1,1,1,1,1,1,1,1,1,1,7,6,1,6,0,0,0,0,0,0,0,-5,0,0,0,0,0,0,0,0,0,-6,0,0,6,0,0,6,0,-6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,6,0,0,0,0,-5,0,0,0,0,0,0,0,0,0,0,0,-5,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,6,0,0,0,0,0,0,0,0,-5,-5,-5,-5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-6,-6,-6,-5,-5,-5,0]
def kRow2 : List ℤ := [23,19,6,0,-4,-8,22,5,15,-9,-19,15,7,-16,-5,-23,-33,-25,12,-6,6,-42,-49,2,-16,-18,-16,-36,-4,22,-22,-22,1,5,19,-24,8,23,25,24,-11,0,16,16,-8,-18,1,4,5,0,38,-7,-33,34,-10,-22,21,4,24,1,28,-12,8,17,-44,5,-8,-19,0,31,-4,-3,19,-25,-18,4,-31,-8,-20,-1,46,0,13,3,-21,-5,6,-30,-24,9,51,-27,18,-3,-29,-9,-14,7,-16,-13,-11,-31,13,-10,-3,-15,1,6,0,1,3,20,7,13,13,18,12,10,-24,-13,-19,12,-13,-12,2,7,7,16,-4,-9,-9,-13,-16,-10,24,9,11,-6,-2,-3,3,21,26,31,35,13,9,22,-16,-15,-9,-12,-16,-33,-20,-10,30,24,18,26,34,27,35,-21,-20,0,8,-2,-10,-7,1,4,3,2,3]
def kRow3 : List ℤ := [0,20,20,59,48,25,44,23,19,33,31,41,1,17,50,25,28,28,31,65,52,30,78,58,102,69,-10,54,-6,-19,11,-31,-20,41,10,-13,3,22,-11,9,7,-3,-39,8,-55,-16,-45,-12,-60,-1,-2,-25,5,-2,-7,-9,-60,33,-6,-32,-5,-23,16,-7,-18,-31,-30,-19,-18,-7,-69,-17,3,-6,-8,19,8,22,-3,0,-30,-23,14,-10,20,4,-18,9,-26,9,-22,-2,0,-24,-5,4,47,-27,-39,27,1,13,-11,9,1,25,-4,-9,4,-23,-33,-32,-30,-36,-18,12,-1,-1,-5,-22,14,-16,10,-3,15,-4,-4,-22,-6,-8,37,23,22,41,-1,25,14,4,-8,-18,-21,14,9,1,-4,3,-12,-4,-1,1,-15,-21,-16,-3,-8,-5,13,19,18,-16,-42,-19,-44,-11,-14,-48,-40,-53,-12,-36,-15,59,84,54,3]

def kRow (r : ℕ) : List ℤ :=
  match r with
  | 0 => kRow0
  | 1 => kRow1
  | 2 => kRow2
  | _ => kRow3

lemma kRow0_len : kRow0.length = 175 := by decide +kernel
lemma kRow1_len : kRow1.length = 175 := by decide +kernel
lemma kRow2_len : kRow2.length = 175 := by decide +kernel
lemma kRow3_len : kRow3.length = 175 := by decide +kernel

lemma kRow_len (r : ℕ) : (kRow r).length = 175 := by
  match r with
  | 0 => exact kRow0_len
  | 1 => exact kRow1_len
  | 2 => exact kRow2_len
  | _ + 3 => exact kRow3_len

def Kval (r i : ℕ) : ℤ := (kRow r).getD i 0
def Ktotals : List ℤ := [-6,6,-36,204]
def Ktot (r : ℕ) : ℤ := Ktotals.getD r 0

lemma Ksums_ok : (List.range 4).all (fun r => (kRow r).sum == Ktot r) = true := by decide +kernel

def kOrthRow (r _ : ℕ) (cs : List ℕ) : Bool :=
  Ktot r - 2 * (cs.map (Kval r)).sum == 0

set_option maxHeartbeats 80000000 in
lemma Korth_ok : (List.range 4).all (fun r => allIdxAux (kOrthRow r) 0 colList) = true := by
  decide +kernel

lemma K_annihilate (d : ℕ → ℝ) {r : ℕ} (hr : r < 4) :
    ∑ i ∈ I, (Kval r i : ℝ) * lin (row i) d = 0 := by
  have he (i : ℕ) (_ : i ∈ I) :
      (Kval r i : ℝ) * lin (row i) d =
        ∑ x ∈ D, ((Kval r i : ℝ) - 2 * if x ∈ row i then (Kval r i : ℝ) else 0) * d x := by
    rw [lin_eq_sub (row_subset_D i), mul_sub,
      ← mul_assoc, mul_comm (Kval r i : ℝ) 2, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    have hfilt : D.filter (fun x => x ∈ row i) = row i := by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun hx => hx.2, fun hx => ⟨row_subset_D i hx, hx⟩⟩
    have hf : ∑ x ∈ row i, (Kval r i : ℝ) * d x =
        ∑ x ∈ D, if x ∈ row i then (Kval r i : ℝ) * d x else 0 := by
      rw [← Finset.sum_filter, hfilt]
    rw [hf, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl he, Finset.sum_comm]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x < 171 := Finset.mem_range.mp hx
  rw [← Finset.sum_mul]
  suffices hzero : (∑ i ∈ I, ((Kval r i : ℝ) - 2 * if x ∈ row i then (Kval r i : ℝ) else 0)) = 0 by
    rw [hzero, zero_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  have hsum : (∑ i ∈ I, Kval r i) = Ktot r := by
    have h := beq_iff_eq.mp (List.all_eq_true.mp Ksums_ok r (List.mem_range.mpr hr))
    unfold I
    rw [← list_sum_eq_finset_sum_range]
    change ((List.range 175).map fun i => (kRow r).getD i 0).sum = Ktot r
    have hmap := list_map_getD_eq (0 : ℤ) (kRow r)
    rw [kRow_len r] at hmap
    rw [hmap]; exact h
  have hcol : (∑ i ∈ I.filter (fun i => x ∈ row i), Kval r i) = ((colRows x).map (Kval r)).sum :=
    colRows_sum_eq hx' (Kval r)
  have horth : Ktot r - 2 * ((colRows x).map (Kval r)).sum = 0 := by
    have h1 := List.all_eq_true.mp Korth_ok r (List.mem_range.mpr hr)
    have h2 := allIdxAux_getD (kOrthRow r) [] colList 0 x h1 (by rw [colList_len]; exact hx')
    unfold kOrthRow at h2
    exact beq_iff_eq.mp h2
  have hcast : (Ktot r : ℝ) - 2 * (((colRows x).map (Kval r)).sum : ℝ) = 0 := by
    have h0 : ((Ktot r - 2 * ((colRows x).map (Kval r)).sum : ℤ) : ℝ) = ((0 : ℤ) : ℝ) :=
      congrArg (Int.cast : ℤ → ℝ) horth
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_zero] using h0
  have hsumR : (∑ i ∈ I, (Kval r i : ℝ)) = (Ktot r : ℝ) := by exact_mod_cast hsum
  have hcolR : (∑ i ∈ I.filter (fun i => x ∈ row i), (Kval r i : ℝ)) =
      (((colRows x).map (Kval r)).sum : ℝ) := by exact_mod_cast hcol
  rw [hsumR, hcolR]; exact hcast

-- Elementary Cramer linear independence
def det2Z (r0 r1 c0 c1 : ℕ) : ℤ :=
  Kval r0 c0 * Kval r1 c1 - Kval r0 c1 * Kval r1 c0

def det3Z (r0 r1 r2 c0 c1 c2 : ℕ) : ℤ :=
  Kval r0 c0 * (Kval r1 c1 * Kval r2 c2 - Kval r1 c2 * Kval r2 c1) -
  Kval r0 c1 * (Kval r1 c0 * Kval r2 c2 - Kval r1 c2 * Kval r2 c0) +
  Kval r0 c2 * (Kval r1 c0 * Kval r2 c1 - Kval r1 c1 * Kval r2 c0)

def det4Z (r0 r1 r2 r3 c0 c1 c2 c3 : ℕ) : ℤ :=
  Kval r0 c0 * det3Z r1 r2 r3 c1 c2 c3 -
  Kval r0 c1 * det3Z r1 r2 r3 c0 c2 c3 +
  Kval r0 c2 * det3Z r1 r2 r3 c0 c1 c3 -
  Kval r0 c3 * det3Z r1 r2 r3 c0 c1 c2

lemma lin_indep1 {r0 c0 : ℕ} {y0 : ℝ}
    (hdet : Kval r0 c0 ≠ 0) (h0 : (Kval r0 c0 : ℝ) * y0 = 0) : y0 = 0 := by
  have hd : (Kval r0 c0 : ℝ) ≠ 0 := by exact_mod_cast hdet
  exact (mul_eq_zero.mp h0).resolve_left hd

lemma lin_indep2 {r0 r1 c0 c1 : ℕ} {y0 y1 : ℝ}
    (hdet : det2Z r0 r1 c0 c1 ≠ 0)
    (h0 : (Kval r0 c0 : ℝ) * y0 + (Kval r0 c1 : ℝ) * y1 = 0)
    (h1 : (Kval r1 c0 : ℝ) * y0 + (Kval r1 c1 : ℝ) * y1 = 0) : y0 = 0 ∧ y1 = 0 := by
  have hd : (det2Z r0 r1 c0 c1 : ℝ) ≠ 0 := by exact_mod_cast hdet
  unfold det2Z at hd; push_cast at hd
  have e0 : ((Kval r0 c0 : ℝ) * Kval r1 c1 - Kval r0 c1 * Kval r1 c0) * y0 = 0 := by
    linear_combination (Kval r1 c1 : ℝ) * h0 - (Kval r0 c1 : ℝ) * h1
  have e1 : ((Kval r0 c0 : ℝ) * Kval r1 c1 - Kval r0 c1 * Kval r1 c0) * y1 = 0 := by
    linear_combination -(Kval r1 c0 : ℝ) * h0 + (Kval r0 c0 : ℝ) * h1
  exact ⟨(mul_eq_zero.mp e0).resolve_left hd, (mul_eq_zero.mp e1).resolve_left hd⟩

lemma lin_indep3 {r0 r1 r2 c0 c1 c2 : ℕ} {y0 y1 y2 : ℝ}
    (hdet : det3Z r0 r1 r2 c0 c1 c2 ≠ 0)
    (h0 : (Kval r0 c0 : ℝ) * y0 + (Kval r0 c1 : ℝ) * y1 + (Kval r0 c2 : ℝ) * y2 = 0)
    (h1 : (Kval r1 c0 : ℝ) * y0 + (Kval r1 c1 : ℝ) * y1 + (Kval r1 c2 : ℝ) * y2 = 0)
    (h2 : (Kval r2 c0 : ℝ) * y0 + (Kval r2 c1 : ℝ) * y1 + (Kval r2 c2 : ℝ) * y2 = 0) : y0 = 0 := by
  have hd : (det3Z r0 r1 r2 c0 c1 c2 : ℝ) ≠ 0 := by exact_mod_cast hdet
  unfold det3Z at hd; push_cast at hd
  have e0 : ((Kval r0 c0 : ℝ) * (Kval r1 c1 * Kval r2 c2 - Kval r1 c2 * Kval r2 c1) -
      Kval r0 c1 * (Kval r1 c0 * Kval r2 c2 - Kval r1 c2 * Kval r2 c0) +
      Kval r0 c2 * (Kval r1 c0 * Kval r2 c1 - Kval r1 c1 * Kval r2 c0)) * y0 = 0 := by
    linear_combination
      ((Kval r1 c1 : ℝ) * Kval r2 c2 - Kval r1 c2 * Kval r2 c1) * h0 -
      ((Kval r0 c1 : ℝ) * Kval r2 c2 - Kval r0 c2 * Kval r2 c1) * h1 +
      ((Kval r0 c1 : ℝ) * Kval r1 c2 - Kval r0 c2 * Kval r1 c1) * h2
  exact (mul_eq_zero.mp e0).resolve_left hd

lemma lin_indep4_all
    {a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 y0 y1 y2 y3 : ℝ}
    (hdet :
      a00 * (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)) -
      a01 * (a10 * (a22 * a33 - a23 * a32) - a12 * (a20 * a33 - a23 * a30) + a13 * (a20 * a32 - a22 * a30)) +
      a02 * (a10 * (a21 * a33 - a23 * a31) - a11 * (a20 * a33 - a23 * a30) + a13 * (a20 * a31 - a21 * a30)) -
      a03 * (a10 * (a21 * a32 - a22 * a31) - a11 * (a20 * a32 - a22 * a30) + a12 * (a20 * a31 - a21 * a30)) ≠ 0)
    (h0 : a00 * y0 + a01 * y1 + a02 * y2 + a03 * y3 = 0)
    (h1 : a10 * y0 + a11 * y1 + a12 * y2 + a13 * y3 = 0)
    (h2 : a20 * y0 + a21 * y1 + a22 * y2 + a23 * y3 = 0)
    (h3 : a30 * y0 + a31 * y1 + a32 * y2 + a33 * y3 = 0) :
    y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 := by
  have e0 : (
      a00 * (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)) -
      a01 * (a10 * (a22 * a33 - a23 * a32) - a12 * (a20 * a33 - a23 * a30) + a13 * (a20 * a32 - a22 * a30)) +
      a02 * (a10 * (a21 * a33 - a23 * a31) - a11 * (a20 * a33 - a23 * a30) + a13 * (a20 * a31 - a21 * a30)) -
      a03 * (a10 * (a21 * a32 - a22 * a31) - a11 * (a20 * a32 - a22 * a30) + a12 * (a20 * a31 - a21 * a30))) * y0 = 0 := by
    linear_combination
      (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)) * h0 -
      (a01 * (a22 * a33 - a23 * a32) - a02 * (a21 * a33 - a23 * a31) + a03 * (a21 * a32 - a22 * a31)) * h1 +
      (a01 * (a12 * a33 - a13 * a32) - a02 * (a11 * a33 - a13 * a31) + a03 * (a11 * a32 - a12 * a31)) * h2 -
      (a01 * (a12 * a23 - a13 * a22) - a02 * (a11 * a23 - a13 * a21) + a03 * (a11 * a22 - a12 * a21)) * h3
  have e1 : (
      a00 * (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)) -
      a01 * (a10 * (a22 * a33 - a23 * a32) - a12 * (a20 * a33 - a23 * a30) + a13 * (a20 * a32 - a22 * a30)) +
      a02 * (a10 * (a21 * a33 - a23 * a31) - a11 * (a20 * a33 - a23 * a30) + a13 * (a20 * a31 - a21 * a30)) -
      a03 * (a10 * (a21 * a32 - a22 * a31) - a11 * (a20 * a32 - a22 * a30) + a12 * (a20 * a31 - a21 * a30))) * y1 = 0 := by
    linear_combination
      -(a10 * (a22 * a33 - a23 * a32) - a12 * (a20 * a33 - a23 * a30) + a13 * (a20 * a32 - a22 * a30)) * h0 +
      (a00 * (a22 * a33 - a23 * a32) - a02 * (a20 * a33 - a23 * a30) + a03 * (a20 * a32 - a22 * a30)) * h1 -
      (a00 * (a12 * a33 - a13 * a32) - a02 * (a10 * a33 - a13 * a30) + a03 * (a10 * a32 - a12 * a30)) * h2 +
      (a00 * (a12 * a23 - a13 * a22) - a02 * (a10 * a23 - a13 * a20) + a03 * (a10 * a22 - a12 * a20)) * h3
  have e2 : (
      a00 * (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)) -
      a01 * (a10 * (a22 * a33 - a23 * a32) - a12 * (a20 * a33 - a23 * a30) + a13 * (a20 * a32 - a22 * a30)) +
      a02 * (a10 * (a21 * a33 - a23 * a31) - a11 * (a20 * a33 - a23 * a30) + a13 * (a20 * a31 - a21 * a30)) -
      a03 * (a10 * (a21 * a32 - a22 * a31) - a11 * (a20 * a32 - a22 * a30) + a12 * (a20 * a31 - a21 * a30))) * y2 = 0 := by
    linear_combination
      (a10 * (a21 * a33 - a23 * a31) - a11 * (a20 * a33 - a23 * a30) + a13 * (a20 * a31 - a21 * a30)) * h0 -
      (a00 * (a21 * a33 - a23 * a31) - a01 * (a20 * a33 - a23 * a30) + a03 * (a20 * a31 - a21 * a30)) * h1 +
      (a00 * (a11 * a33 - a13 * a31) - a01 * (a10 * a33 - a13 * a30) + a03 * (a10 * a31 - a11 * a30)) * h2 -
      (a00 * (a11 * a23 - a13 * a21) - a01 * (a10 * a23 - a13 * a20) + a03 * (a10 * a21 - a11 * a20)) * h3
  have e3 : (
      a00 * (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)) -
      a01 * (a10 * (a22 * a33 - a23 * a32) - a12 * (a20 * a33 - a23 * a30) + a13 * (a20 * a32 - a22 * a30)) +
      a02 * (a10 * (a21 * a33 - a23 * a31) - a11 * (a20 * a33 - a23 * a30) + a13 * (a20 * a31 - a21 * a30)) -
      a03 * (a10 * (a21 * a32 - a22 * a31) - a11 * (a20 * a32 - a22 * a30) + a12 * (a20 * a31 - a21 * a30))) * y3 = 0 := by
    linear_combination
      -(a10 * (a21 * a32 - a22 * a31) - a11 * (a20 * a32 - a22 * a30) + a12 * (a20 * a31 - a21 * a30)) * h0 +
      (a00 * (a21 * a32 - a22 * a31) - a01 * (a20 * a32 - a22 * a30) + a02 * (a20 * a31 - a21 * a30)) * h1 -
      (a00 * (a11 * a32 - a12 * a31) - a01 * (a10 * a32 - a12 * a30) + a02 * (a10 * a31 - a11 * a30)) * h2 +
      (a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) + a02 * (a10 * a21 - a11 * a20)) * h3
  exact ⟨(mul_eq_zero.mp e0).resolve_left hdet, (mul_eq_zero.mp e1).resolve_left hdet,
    (mul_eq_zero.mp e2).resolve_left hdet, (mul_eq_zero.mp e3).resolve_left hdet⟩

-- Exact 79 dependent triples with primitive kernel directions
structure DepWit where
  i : ℕ
  j : ℕ
  k : ℕ
  yi : ℤ
  yj : ℤ
  yk : ℤ

def depWits : List DepWit :=
[
⟨13,24,108,4,-4,85⟩,⟨29,109,136,-267,517,487⟩,⟨34,113,153,1227,273,814⟩,⟨35,114,164,-542,-76,601⟩,
⟨37,106,160,-47,-857,57⟩,⟨38,122,161,-23,178,107⟩,⟨42,124,143,-463,-1225,318⟩,⟨43,119,151,-9,-240,248⟩,
⟨44,118,134,-9,83,80⟩,⟨45,148,164,-6,-2,7⟩,⟨47,137,152,-20,-32,7⟩,⟨48,125,136,71,-365,200⟩,
⟨50,122,137,4,-70,177⟩,⟨53,145,158,45,-162,32⟩,⟨59,119,159,-130,136,73⟩,⟨63,122,157,-487,-491,79⟩,
⟨64,124,142,31,6,52⟩,⟨65,126,165,-336,240,197⟩,⟨68,111,141,476,-189,180⟩,⟨70,115,139,-96,45,398⟩,
⟨72,115,162,-1212,941,174⟩,⟨73,80,125,13,-71,513⟩,⟨74,126,134,89,-210,128⟩,⟨75,114,160,-6,-74,29⟩,
⟨76,113,144,302,39,253⟩,⟨77,123,129,69,-262,288⟩,⟨82,107,167,336,-661,201⟩,⟨83,139,155,165,-115,84⟩,
⟨85,147,165,264,60,17⟩,⟨86,118,146,-111,30,154⟩,⟨87,111,128,-62,-54,195⟩,⟨88,109,142,607,-460,578⟩,
⟨89,147,160,394,-342,117⟩,⟨94,106,141,98,301,121⟩,⟨95,134,159,358,40,87⟩,⟨104,119,166,696,-112,79⟩,
⟨105,140,158,9,15,5⟩,⟨106,135,164,374,94,61⟩,⟨106,138,151,54,-69,16⟩,⟨106,138,160,-178,47,8⟩,
⟨107,139,161,-181,43,45⟩,⟨107,142,174,17,-15,96⟩,⟨108,136,163,-173,84,44⟩,⟨108,140,152,96,16,3⟩,
⟨108,145,155,35,40,52⟩,⟨108,146,166,66,-8,9⟩,⟨109,148,160,-706,740,369⟩,⟨110,135,162,-41,-33,12⟩,
⟨110,143,163,-160,363,513⟩,⟨110,149,151,-109,-153,164⟩,⟨111,137,165,-18,-60,7⟩,⟨111,145,164,-61,460,238⟩,
⟨111,146,161,153,-484,48⟩,⟨112,134,174,75,-111,713⟩,⟨112,144,153,-237,1011,1022⟩,⟨112,147,152,-52,74,79⟩,
⟨113,129,174,3,147,428⟩,⟨113,136,161,-587,-725,578⟩,⟨113,144,153,-237,1227,1208⟩,⟨114,128,155,8,-49,30⟩,
⟨116,138,160,-178,-235,49⟩,⟨117,140,167,201,-532,207⟩,⟨117,143,157,565,-214,41⟩,⟨117,150,159,-534,-134,159⟩,
⟨118,140,162,603,-1231,519⟩,⟨118,150,163,-72,-53,105⟩,⟨119,149,151,-327,9,343⟩,⟨119,149,158,288,162,343⟩,
⟨122,140,164,-462,-382,243⟩,⟨123,138,154,-8,-2,5⟩,⟨123,141,163,-21,23,35⟩,⟨123,144,159,-152,-90,51⟩,
⟨124,128,156,16,53,6⟩,⟨126,141,162,-101,12,13⟩,⟨126,143,154,-228,136,131⟩,⟨126,148,156,178,211,71⟩,
⟨127,135,167,-427,892,598⟩,⟨127,138,157,-77,416,86⟩,⟨127,149,161,-129,145,157⟩
]

def depTriples : List (ℕ × ℕ × ℕ) := depWits.map fun w => (w.i, w.j, w.k)

def isDep3 (i j k : ℕ) : Bool :=
  depTriples.any fun t => t.1 == i && t.2.1 == j && t.2.2 == k

-- Bron-Kerbosch clique verification (all non-dep cliques are independent; no 4-cliques)
structure Node where
  idx : ℕ
  mask : ℕ
  k0 : ℤ
  k1 : ℤ
  k2 : ℤ
  k3 : ℤ

def nodeOf (i : ℕ) : Node :=
  ⟨i, rmask i, kRow0.getD i 0, kRow1.getD i 0, kRow2.getD i 0, kRow3.getD i 0⟩

def Node.k (u : Node) (r : ℕ) : ℤ :=
  match r with
  | 0 => u.k0
  | 1 => u.k1
  | 2 => u.k2
  | _ => u.k3

lemma nodeOf_k (i r : ℕ) : (nodeOf i).k r = Kval r i := by
  match r with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

def buildNodes : ℕ → List ℕ → List ℤ → List ℤ → List ℤ → List ℤ → List Node
  | idx, m :: ms, a0 :: l0, a1 :: l1, a2 :: l2, a3 :: l3 =>
    ⟨idx, m, a0, a1, a2, a3⟩ :: buildNodes (idx + 1) ms l0 l1 l2 l3
  | _, _, _, _, _, _ => []

def allNodes : List Node := buildNodes 0 rowMasks kRow0 kRow1 kRow2 kRow3

lemma buildNodes_eq_map : ∀ (base : ℕ) (ms : List ℕ) (l0 l1 l2 l3 : List ℤ),
    ms.length = l0.length → ms.length = l1.length → ms.length = l2.length → ms.length = l3.length →
    buildNodes base ms l0 l1 l2 l3 = (List.range ms.length).map fun idx =>
      ⟨base + idx, ms.getD idx 0, l0.getD idx 0, l1.getD idx 0, l2.getD idx 0, l3.getD idx 0⟩
  | _, [], [], [], [], [], _, _, _, _ => rfl
  | base, m :: ms, a0 :: l0, a1 :: l1, a2 :: l2, a3 :: l3, h0, h1, h2, h3 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h0 h1 h2 h3
    simp only [buildNodes, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.getD_cons_zero, Nat.add_zero]
    rw [buildNodes_eq_map (base + 1) ms l0 l1 l2 l3 h0 h1 h2 h3]
    congr 1
    refine List.map_congr_left fun idx _ => ?_
    simp only [Function.comp, List.getD_cons_succ]
    congr 1; omega
  | _, [], _ :: _, _, _, _, h0, _, _, _ => by simp at h0
  | _, [], _, _ :: _, _, _, _, h1, _, _ => by simp at h1
  | _, [], _, _, _ :: _, _, _, _, h2, _ => by simp at h2
  | _, [], _, _, _, _ :: _, _, _, _, h3 => by simp at h3
  | _, _ :: _, [], _, _, _, h0, _, _, _ => by simp at h0
  | _, _ :: _, _, [], _, _, _, h1, _, _ => by simp at h1
  | _, _ :: _, _, _, [], _, _, _, h2, _ => by simp at h2
  | _, _ :: _, _, _, _, [], _, _, _, h3 => by simp at h3

lemma allNodes_eq : allNodes = (List.range 175).map nodeOf := by
  unfold allNodes
  rw [buildNodes_eq_map 0 rowMasks kRow0 kRow1 kRow2 kRow3
    (by rw [rowMasks_len, kRow0_len]) (by rw [rowMasks_len, kRow1_len])
    (by rw [rowMasks_len, kRow2_len]) (by rw [rowMasks_len, kRow3_len]), rowMasks_len]
  refine List.map_congr_left fun idx _ => ?_
  simp [nodeOf, rmask]

def adjN (u v : Node) : Bool :=
  let m := u.mask &&& v.mask
  m != 0 && m != u.mask && m != v.mask

lemma adjN_nodeOf (i j : ℕ) : adjN (nodeOf i) (nodeOf j) = adjB i j := rfl

def pairs2 : List (ℕ × ℕ) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def triples3 : List (ℕ × ℕ × ℕ) := [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]

lemma pairs2_lt : pairs2.all (fun p => decide (p.1 < 4 ∧ p.2 < 4)) = true := by decide
lemma triples3_lt : triples3.all (fun p => decide (p.1 < 4 ∧ p.2.1 < 4 ∧ p.2.2 < 4)) = true := by decide

def det2N (r0 r1 : ℕ) (u v : Node) : ℤ := u.k r0 * v.k r1 - v.k r0 * u.k r1
def det3N (r0 r1 r2 : ℕ) (u v w : Node) : ℤ :=
  u.k r0 * (v.k r1 * w.k r2 - w.k r1 * v.k r2) -
  v.k r0 * (u.k r1 * w.k r2 - w.k r1 * u.k r2) +
  w.k r0 * (u.k r1 * v.k r2 - v.k r1 * u.k r2)

lemma det2N_nodeOf (r0 r1 i j : ℕ) : det2N r0 r1 (nodeOf i) (nodeOf j) = det2Z r0 r1 i j := by
  simp only [det2N, det2Z, nodeOf_k]

lemma det3N_nodeOf (r0 r1 r2 i j k : ℕ) :
    det3N r0 r1 r2 (nodeOf i) (nodeOf j) (nodeOf k) = det3Z r0 r1 r2 i j k := by
  simp only [det3N, det3Z, nodeOf_k]

def indep1N (u : Node) : Bool := (List.range 4).any fun r => u.k r != 0
def indep2N (u v : Node) : Bool := pairs2.any fun p => det2N p.1 p.2 u v != 0
def indep3N (u v w : Node) : Bool := triples3.any fun p => det3N p.1 p.2.1 p.2.2 u v w != 0

def go3 (u v : Node) : List Node → Bool
  | [] => true
  | w :: rest =>
    (indep3N u v w || isDep3 u.idx v.idx w.idx) && (rest.filter (adjN w)).isEmpty && go3 u v rest

def go2 (u : Node) : List Node → Bool
  | [] => true
  | v :: rest =>
    indep2N u v && go3 u v (rest.filter (adjN v)) && go2 u rest

def go1 : List Node → Bool
  | [] => true
  | u :: rest =>
    indep1N u && go2 u (rest.filter (adjN u)) && go1 rest

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma go1_ok : go1 allNodes = true := by decide +kernel

lemma sublist_filter_of_all {α : Type*} {p : α → Bool} {l₁ l₂ : List α}
    (h : List.Sublist l₁ l₂) (hp : ∀ x ∈ l₁, p x = true) : List.Sublist l₁ (l₂.filter p) := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons a _ ih =>
    simp only [List.filter_cons]
    split_ifs
    · exact List.Sublist.cons _ (ih hp)
    · exact ih hp
  | cons_cons a _ ih =>
    have ha : p a = true := hp a (by simp)
    simp only [List.filter_cons, ha, ↓reduceIte]
    exact List.Sublist.cons_cons _ (ih fun x hx => hp x (by simp [hx]))

lemma sublist_range_of_lt : ∀ (n : ℕ) (l : List ℕ),
    l.Pairwise (· < ·) → (∀ x ∈ l, x < n) → List.Sublist l (List.range n) := by
  intro n
  induction n with
  | zero =>
    intro l _ hlt
    cases l with
    | nil => exact List.Sublist.slnil
    | cons a _ => exact absurd (hlt a (by simp)) (Nat.not_lt_zero _)
  | succ n ih =>
    intro l hp hlt
    rw [List.range_succ]
    induction l using List.reverseRecOn with
    | nil => exact List.nil_sublist _
    | append_singleton init a _ =>
      have ha_lt : a < n + 1 := hlt a (by simp)
      have hp_app := List.pairwise_append.mp hp
      have hinit_lt : ∀ x ∈ init, x < a := fun x hx => hp_app.2.2 x hx a (by simp)
      by_cases han : a < n
      · have hall : ∀ x ∈ init ++ [a], x < n := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact lt_trans (hinit_lt x h1) han
          · rw [List.mem_singleton.mp h2]; exact han
        exact (ih (init ++ [a]) hp hall).trans (List.sublist_append_left _ _)
      · have haeq : a = n := by omega
        subst haeq
        exact List.Sublist.append (ih init hp_app.1 hinit_lt) (List.Sublist.refl [a])

lemma go3_check {u v w : Node} : ∀ {L : List Node},
    go3 u v L = true → List.Sublist [w] L → indep3N u v w = true ∨ isDep3 u.idx v.idx w.idx = true
  | [], _, hsub => by cases hsub
  | a :: rest, h, hsub => by
    simp only [go3, Bool.and_eq_true, Bool.or_eq_true] at h
    cases hsub with
    | cons _ hsub' => exact go3_check h.2 hsub'
    | cons_cons _ _ => exact h.1.1

lemma go3_no4 {u v w z : Node} : ∀ {L : List Node},
    go3 u v L = true → List.Sublist [w, z] L → adjN w z = true → False
  | [], _, hsub, _ => by cases hsub
  | a :: rest, h, hsub, hadj => by
    simp only [go3, Bool.and_eq_true] at h
    cases hsub with
    | cons _ hsub' => exact go3_no4 h.2 hsub' hadj
    | cons_cons _ hsub' =>
      have hz : z ∈ rest := List.Sublist.subset hsub' (by simp)
      have hzf : z ∈ rest.filter (adjN w) := List.mem_filter.mpr ⟨hz, hadj⟩
      have hemp : rest.filter (adjN w) = [] := List.isEmpty_iff.mp h.1.2
      rw [hemp] at hzf
      exact List.not_mem_nil hzf

lemma go2_indep2 {u v : Node} : ∀ {L : List Node},
    go2 u L = true → List.Sublist [v] L → indep2N u v = true
  | [], _, hsub => by cases hsub
  | a :: rest, h, hsub => by
    simp only [go2, Bool.and_eq_true] at h
    cases hsub with
    | cons _ hsub' => exact go2_indep2 h.2 hsub'
    | cons_cons _ _ => exact h.1.1

lemma go2_step {u v : Node} {tail : List Node} : ∀ {L : List Node},
    go2 u L = true → List.Sublist (v :: tail) L → (∀ x ∈ tail, adjN v x = true) →
    ∃ L', go3 u v L' = true ∧ List.Sublist tail L'
  | [], _, hsub, _ => by cases hsub
  | a :: rest, h, hsub, hadj => by
    simp only [go2, Bool.and_eq_true] at h
    cases hsub with
    | cons _ hsub' => exact go2_step h.2 hsub' hadj
    | cons_cons _ hsub' => exact ⟨rest.filter (adjN v), h.1.2, sublist_filter_of_all hsub' hadj⟩

lemma go1_indep1 {u : Node} : ∀ {L : List Node},
    go1 L = true → List.Sublist [u] L → indep1N u = true
  | [], _, hsub => by cases hsub
  | a :: rest, h, hsub => by
    simp only [go1, Bool.and_eq_true] at h
    cases hsub with
    | cons _ hsub' => exact go1_indep1 h.2 hsub'
    | cons_cons _ _ => exact h.1.1

lemma go1_step {u : Node} {tail : List Node} : ∀ {L : List Node},
    go1 L = true → List.Sublist (u :: tail) L → (∀ x ∈ tail, adjN u x = true) →
    ∃ L', go2 u L' = true ∧ List.Sublist tail L'
  | [], _, hsub, _ => by cases hsub
  | a :: rest, h, hsub, hadj => by
    simp only [go1, Bool.and_eq_true] at h
    cases hsub with
    | cons _ hsub' => exact go1_step h.2 hsub' hadj
    | cons_cons _ hsub' => exact ⟨rest.filter (adjN u), h.1.2, sublist_filter_of_all hsub' hadj⟩

lemma clique_indep1 {i : ℕ} (hi : i < 175) : ∃ r < 4, Kval r i ≠ 0 := by
  have hsub : List.Sublist [nodeOf i] allNodes := by
    rw [allNodes_eq]
    exact (sublist_range_of_lt 175 [i] (by simp) (by simpa)).map nodeOf
  obtain ⟨r, hr, hne⟩ := List.any_eq_true.mp (go1_indep1 go1_ok hsub)
  rw [nodeOf_k] at hne
  exact ⟨r, List.mem_range.mp hr, bne_iff_ne.mp hne⟩

lemma clique_indep2 {i j : ℕ} (hi : i < 175) (hj : j < 175) (hij : i < j) (ha : adjB i j = true) :
    ∃ r0 r1, r0 < 4 ∧ r1 < 4 ∧ det2Z r0 r1 i j ≠ 0 := by
  have hsub : List.Sublist [nodeOf i, nodeOf j] allNodes := by
    rw [allNodes_eq]
    exact (sublist_range_of_lt 175 [i, j] (by simp [hij]) (by simp [hi, hj])).map nodeOf
  obtain ⟨L1, hgo2, hsub1⟩ := go1_step go1_ok hsub (by simp [adjN_nodeOf, ha])
  obtain ⟨⟨r0, r1⟩, hmem, hne⟩ := List.any_eq_true.mp (go2_indep2 hgo2 hsub1)
  rw [det2N_nodeOf] at hne
  have hlt := decide_eq_true_eq.mp (List.all_eq_true.mp pairs2_lt (r0, r1) hmem)
  exact ⟨r0, r1, hlt.1, hlt.2, bne_iff_ne.mp hne⟩

lemma clique_check3 {i j k : ℕ} (hi : i < 175) (hj : j < 175) (hk : k < 175)
    (hij : i < j) (hjk : j < k) (haij : adjB i j = true) (haik : adjB i k = true)
    (hajk : adjB j k = true) :
    (∃ r0 r1 r2, r0 < 4 ∧ r1 < 4 ∧ r2 < 4 ∧ det3Z r0 r1 r2 i j k ≠ 0) ∨
    (i, j, k) ∈ depTriples := by
  have hik : i < k := lt_trans hij hjk
  have hsub : List.Sublist [nodeOf i, nodeOf j, nodeOf k] allNodes := by
    rw [allNodes_eq]
    exact (sublist_range_of_lt 175 [i, j, k] (by simp [hij, hik, hjk]) (by simp [hi, hj, hk])).map nodeOf
  obtain ⟨L1, hgo2, hsub1⟩ := go1_step go1_ok hsub (by simp [adjN_nodeOf, haij, haik])
  obtain ⟨L2, hgo3, hsub2⟩ := go2_step hgo2 hsub1 (by simp [adjN_nodeOf, hajk])
  rcases go3_check hgo3 hsub2 with hind | hdep
  · left
    obtain ⟨⟨r0, r1, r2⟩, hmem, hne⟩ := List.any_eq_true.mp hind
    rw [det3N_nodeOf] at hne
    have hlt := decide_eq_true_eq.mp (List.all_eq_true.mp triples3_lt (r0, r1, r2) hmem)
    exact ⟨r0, r1, r2, hlt.1, hlt.2.1, hlt.2.2, bne_iff_ne.mp hne⟩
  · right
    obtain ⟨t, ht, heq⟩ := List.any_eq_true.mp hdep
    simp only [Bool.and_eq_true, beq_iff_eq] at heq
    rcases t with ⟨a, b, c⟩
    simp only [nodeOf] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ht

lemma no_clique4 {i j k l : ℕ} (hi : i < 175) (hj : j < 175) (hk : k < 175) (hl : l < 175)
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (haij : adjB i j = true) (haik : adjB i k = true) (hail : adjB i l = true)
    (hajk : adjB j k = true) (hajl : adjB j l = true) (hakl : adjB k l = true) : False := by
  have hik : i < k := lt_trans hij hjk
  have hil : i < l := lt_trans hik hkl
  have hjl : j < l := lt_trans hjk hkl
  have hsub : List.Sublist [nodeOf i, nodeOf j, nodeOf k, nodeOf l] allNodes := by
    rw [allNodes_eq]
    exact (sublist_range_of_lt 175 [i, j, k, l]
      (by simp [hij, hik, hil, hjk, hjl, hkl]) (by simp [hi, hj, hk, hl])).map nodeOf
  obtain ⟨L1, hgo2, hsub1⟩ := go1_step go1_ok hsub (by simp [adjN_nodeOf, haij, haik, hail])
  obtain ⟨L2, hgo3, hsub2⟩ := go2_step hgo2 hsub1 (by simp [adjN_nodeOf, hajk, hajl])
  exact go3_no4 hgo3 hsub2 hakl

def rowCardZ (i : ℕ) : ℕ :=
  (colList.filter fun cs => cs.contains i).length

lemma rowCard_lt_168 : (List.range 175).all (fun i => decide (rowCardZ i < 168)) = true := by
  decide +kernel

lemma row_card_lt_168 {i : ℕ} (hi : i < 175) : (row i).card < 168 := by
  have h := decide_eq_true_eq.mp (List.all_eq_true.mp rowCard_lt_168 i (List.mem_range.mpr hi))
  have hcard : (row i).card = rowCardZ i := by
    unfold rowCardZ
    have hmap := list_map_getD_eq ([] : List ℕ) colList
    rw [colList_len] at hmap
    rw [← hmap, List.filter_map, List.length_map]
    have hsub : ((List.range 171).filter fun x => (colRows x).contains i).toFinset = row i := by
      ext x
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨hx, hc⟩; exact (mem_colRows_iff hx hi).mp (List.contains_iff_mem.mp hc)
      · intro hxr
        have hx : x < 171 := Finset.mem_range.mp (row_subset_D i hxr)
        exact ⟨hx, List.contains_iff_mem.mpr ((mem_colRows_iff hx hi).mpr hxr)⟩
    rw [← hsub, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    rfl
  omega

end Oc04Proof
