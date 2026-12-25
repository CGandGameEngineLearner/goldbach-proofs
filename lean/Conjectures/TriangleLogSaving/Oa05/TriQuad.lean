import Conjectures.TriangleLogSaving.Oa05.Data

namespace OA05Proof

open Finset

def sepP (U : Finset ℕ) (x y : ℕ) : Prop := (x ∈ U ↔ y ∉ U)

lemma iff_not_symm {p q : Prop} (h : p ↔ ¬ q) : q ↔ ¬ p :=
  ⟨fun hq hp => (h.mp hp) hq, fun hnp => by_contra fun hnq => hnp (h.mpr hnq)⟩

instance (U : Finset ℕ) (x y : ℕ) : Decidable (sepP U x y) :=
  inferInstanceAs (Decidable (x ∈ U ↔ y ∉ U))

def tabOf (z : Finset ℕ × Finset ℕ × Finset ℕ) (i : ℕ) : Finset ℕ :=
  if i = 94 then z.1 else if i = 95 then (oldRow 94 ∪ oldRow 95) \ z.1 else
  if i = 138 then z.2.1 else if i = 140 then (oldRow 138 ∪ oldRow 140) \ z.2.1 else
  if i = 175 then z.2.2 else if i = 176 then (oldRow 175 ∪ oldRow 176) \ z.2.2 else oldRow i

def triP (z : Finset ℕ × Finset ℕ × Finset ℕ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ u ∈ D, x ≠ y → x ≠ u → y ≠ u →
    2 ≤ (I.filter fun i => sepP (tabOf z i) x y ∧ sepP (tabOf z i) x u).card

def quadP (z : Finset ℕ × Finset ℕ × Finset ℕ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ u ∈ D, ∀ v ∈ D,
    x ≠ y → x ≠ u → x ≠ v → y ≠ u → y ≠ v → u ≠ v →
    2 ≤ (I.filter fun i => sepP (tabOf z i) x y ∧ ¬ sepP (tabOf z i) u v).card

def tri0P (U : Finset ℕ) : Prop :=
  103 ∉ U ∧ (21 ∈ U ↔ 106 ∉ U) ∧ (22 ∈ U ↔ 110 ∉ U) ∧ (46 ∈ U ↔ 112 ∉ U)

def tri1P (U : Finset ℕ) : Prop :=
  150 ∉ U ∧ (52 ∈ U ↔ 134 ∉ U) ∧ (93 ∈ U ↔ 111 ∉ U)

def tri2P (U : Finset ℕ) : Prop :=
  89 ∉ U ∧ 108 ∉ U ∧ (34 ∈ U ↔ 128 ∉ U) ∧ (42 ∈ U ↔ 169 ∉ U)

def quad0P (U : Finset ℕ) : Prop :=
  46 ∉ U ∧ (21 ∈ U ↔ 22 ∉ U) ∧ (106 ∈ U ↔ 110 ∉ U)

def quad2P (U : Finset ℕ) : Prop :=
  (141 ∈ U ↔ 169 ∉ U)

def isTriPair (k x y : ℕ) : Bool :=
  match k with
  | 0 => (x == 19 && y == 103) || (x == 103 && y == 19) ||
         (x == 21 && y == 106) || (x == 106 && y == 21) ||
         (x == 22 && y == 110) || (x == 110 && y == 22) ||
         (x == 46 && y == 112) || (x == 112 && y == 46)
  | 1 => (x == 24 && y == 150) || (x == 150 && y == 24) ||
         (x == 52 && y == 134) || (x == 134 && y == 52) ||
         (x == 93 && y == 111) || (x == 111 && y == 93)
  | _ => (x == 7 && y == 89) || (x == 89 && y == 7) ||
         (x == 7 && y == 108) || (x == 108 && y == 7) ||
         (x == 34 && y == 128) || (x == 128 && y == 34) ||
         (x == 42 && y == 169) || (x == 169 && y == 42)

def triGuarAt (k x y u : ℕ) : Bool :=
  (HMask k).testBit x &&
  (!(HMask k).testBit y || isTriPair k x y) &&
  (!(HMask k).testBit u || isTriPair k x u)

def triGuar (x y u : ℕ) : Bool :=
  triGuarAt 0 x y u || triGuarAt 1 x y u || triGuarAt 2 x y u

def sepMasks (mx my : List ℕ) (x y : ℕ) : List ℕ :=
  (mx.filter fun m => !m.testBit y) ++ (my.filter fun m => !m.testBit x)

def checkTriPair (x y : ℕ) (mx my : List ℕ) : Bool :=
  if x == y then true else
  let R := sepMasks mx my x y
  let (s1, s2) := R.foldl (fun (p : ℕ × ℕ) m =>
    let mm := if m.testBit x then ALL171 ^^^ m else m
    (p.1 ||| mm, p.2 ||| (p.1 &&& mm))) (0, 0)
  let rem := (ALL171 ^^^ s2) &&& (ALL171 ^^^ (1 <<< x)) &&& (ALL171 ^^^ (1 <<< y))
  if rem == 0 then true else
  (List.range 171).all fun u =>
    if !rem.testBit u then true else s1.testBit u && triGuar x y u

def checkTriAll : Bool :=
  let tbl := List.zip (List.range 171) (fixColsL.map fun fc => fc.map fm)
  tbl.all fun (x, mx) => tbl.all fun (y, my) => checkTriPair x y mx my

set_option maxHeartbeats 250000000 in
lemma checkTriAll_ok : checkTriAll = true := by decide +kernel

def isQuadPair (k x y : ℕ) : Bool :=
  match k with
  | 0 => (x == 19 && y == 46) || (x == 46 && y == 19) ||
         (x == 21 && y == 22) || (x == 22 && y == 21) ||
         (x == 106 && y == 110) || (x == 110 && y == 106)
  | 2 => (x == 141 && y == 169) || (x == 169 && y == 141)
  | _ => false

def quadGuarAt (k x y u v : ℕ) : ℕ :=
  let H := HMask k
  let xin := H.testBit x; let yin := H.testBit y
  let uin := H.testBit u; let vin := H.testBit v
  if xin && yin then
    if isQuadPair k x y then
      if !uin && !vin then 2
      else if uin != vin then 1
      else 0
    else 0
  else if xin != yin then
    let a := if xin then x else y
    if !uin && !vin then 1
    else if uin && !vin then (if isQuadPair k a u then 1 else 0)
    else if vin && !uin then (if isQuadPair k a v then 1 else 0)
    else (if isQuadPair k a u && isQuadPair k a v then 1 else 0)
  else 0

def quadGuar (x y u v : ℕ) : ℕ :=
  quadGuarAt 0 x y u v + quadGuarAt 1 x y u v + quadGuarAt 2 x y u v

def degMasksM (R : List ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  R.foldl (fun (c : ℕ × ℕ × ℕ × ℕ × ℕ) m =>
    let c1 := c.1; let c2 := c.2.1; let c3 := c.2.2.1; let c4 := c.2.2.2.1; let c5 := c.2.2.2.2
    (c1 ||| m, c2 ||| (c1 &&& m), c3 ||| (c2 &&& m), c4 ||| (c3 &&& m), c5 ||| (c4 &&& m)))
    (0, 0, 0, 0, 0)

def getMaskAt (c : ℕ × ℕ × ℕ × ℕ × ℕ) (t : ℕ) : ℕ :=
  match t with
  | 0 => ALL171
  | 1 => c.1
  | 2 => c.2.1
  | 3 => c.2.2.1
  | 4 => c.2.2.2.1
  | _ => c.2.2.2.2

-- Scan only set bits of a 171-bit mask using 16-bit chunks (11 chunks instead of 171!)
def allMaskBits (mask : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range 11).all fun ch =>
    let base := 16 * ch
    let word := (mask >>> base) % 65536
    if word == 0 then true else
    (List.range 16).all fun off =>
      let bit := base + off
      if bit < 171 && word.testBit off then f bit else true

lemma allMaskBits_ok (mask : ℕ) (f : ℕ → Bool) (h : allMaskBits mask f = true)
    {u : ℕ} (hu : u < 171) (hb : mask.testBit u = true) : f u = true := by
  have hch : u / 16 < 11 := by omega
  have hoff : u % 16 < 16 := by omega
  have h1 := List.all_eq_true.mp h (u / 16) (List.mem_range.mpr hch)
  have hbit_word : ((mask >>> (16 * (u / 16))) % 65536).testBit (u % 16) = true := by
    rw [show (65536 : ℕ) = 2 ^ 16 by norm_num, Nat.testBit_mod_two_pow,
        decide_eq_true hoff, Bool.true_and, Nat.testBit_shiftRight,
        show 16 * (u / 16) + u % 16 = u by omega]
    exact hb
  have hnz : ((mask >>> (16 * (u / 16))) % 65536 == 0) = false := by
    apply beq_false_of_ne
    intro h0
    rw [h0] at hbit_word
    simp at hbit_word
  dsimp only at h1
  rw [hnz] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := List.all_eq_true.mp h1 (u % 16) (List.mem_range.mpr hoff)
  have heq : 16 * (u / 16) + u % 16 = u := by omega
  rw [heq, hbit_word, decide_eq_true hu] at h2
  simpa using h2

def checkQuadPair (x y : ℕ) (mx my : List ℕ) : Bool :=
  if y ≤ x then true else
  let R := sepMasks mx my x y
  let k := R.length
  let c := degMasksM R
  let ban := (ALL171 ^^^ (1 <<< x)) &&& (ALL171 ^^^ (1 <<< y))
  if (c.2.2.2.2 &&& ban) != 0 then false else
  if 10 ≤ k then true else
  let uMask := (getMaskAt c (k / 2)) &&& ban
  if uMask == 0 then true else
  allMaskBits uMask fun u =>
    let du := R.countP fun m => m.testBit u
    let need := if k - 1 ≤ du then 0 else k - 1 - du
    let vMask := (getMaskAt c need) &&& ban &&& (ALL171 ^^^ (1 <<< u))
    if vMask == 0 then true else
    allMaskBits vMask fun v =>
      let cnt := R.countP fun m => m.testBit u == m.testBit v
      decide (2 ≤ cnt + quadGuar x y u v)

def checkQuadAll : Bool :=
  let tbl := List.zip (List.range 171) (fixColsL.map fun fc => fc.map fm)
  tbl.all fun (x, mx) => tbl.all fun (y, my) => checkQuadPair x y mx my

set_option maxHeartbeats 250000000 in
lemma checkQuadAll_ok : checkQuadAll = true := by decide +kernel

-- Soundness helpers for fold_s1_s2 and degMasksM
lemma fold_s1_s2 (L : List ℕ) (f : ℕ → ℕ) (u : ℕ) :
    ∀ s1 s2 : ℕ,
      let res := L.foldl (fun (p : ℕ × ℕ) m => (p.1 ||| f m, p.2 ||| (p.1 &&& f m))) (s1, s2)
      (res.1.testBit u = true → s1.testBit u = true ∨ 1 ≤ (L.countP fun m => (f m).testBit u)) ∧
      (res.2.testBit u = true → s2.testBit u = true ∨
        (s1.testBit u = true ∧ 1 ≤ (L.countP fun m => (f m).testBit u)) ∨
        2 ≤ (L.countP fun m => (f m).testBit u)) := by
  induction L with
  | nil => intro s1 s2; simp
  | cons a t ih =>
    intro s1 s2
    simp only [List.foldl_cons]
    have hih := ih (s1 ||| f a) (s2 ||| (s1 &&& f a))
    simp only [List.countP_cons]
    constructor
    · intro h1
      rcases hih.1 h1 with h | h
      · rw [Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with hs | hf
        · exact Or.inl hs
        · right; simp [hf]
      · right; omega
    · intro h2
      rcases hih.2 h2 with h | ⟨h1, hc⟩ | hc
      · rw [Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with hs2 | hand
        · exact Or.inl hs2
        · rw [Nat.testBit_and, Bool.and_eq_true] at hand
          right; left; exact ⟨hand.1, by simp [hand.2]⟩
      · rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with hs1 | hfa
        · right; left; exact ⟨hs1, by omega⟩
        · right; right; simp only [hfa, ↓reduceIte]; omega
      · right; right; omega

lemma degMasksM_ge (R : List ℕ) (w : ℕ) :
    let c := degMasksM R
    let d := R.countP fun m => m.testBit w
    (1 ≤ d → c.1.testBit w = true) ∧
    (2 ≤ d → c.2.1.testBit w = true) ∧
    (3 ≤ d → c.2.2.1.testBit w = true) ∧
    (4 ≤ d → c.2.2.2.1.testBit w = true) ∧
    (5 ≤ d → c.2.2.2.2.testBit w = true) := by
  have hgen : ∀ (L : List ℕ) (c1 c2 c3 c4 c5 : ℕ),
      let res := L.foldl (fun (c : ℕ × ℕ × ℕ × ℕ × ℕ) m =>
        (c.1 ||| m, c.2.1 ||| (c.1 &&& m), c.2.2.1 ||| (c.2.1 &&& m),
         c.2.2.2.1 ||| (c.2.2.1 &&& m), c.2.2.2.2 ||| (c.2.2.2.1 &&& m))) (c1, c2, c3, c4, c5)
      let d := L.countP fun m => m.testBit w
      (c1.testBit w = true ∨ 1 ≤ d → res.1.testBit w = true) ∧
      (c2.testBit w = true ∨ (c1.testBit w = true ∧ 1 ≤ d) ∨ 2 ≤ d → res.2.1.testBit w = true) ∧
      (c3.testBit w = true ∨ (c2.testBit w = true ∧ 1 ≤ d) ∨ (c1.testBit w = true ∧ 2 ≤ d) ∨ 3 ≤ d → res.2.2.1.testBit w = true) ∧
      (c4.testBit w = true ∨ (c3.testBit w = true ∧ 1 ≤ d) ∨ (c2.testBit w = true ∧ 2 ≤ d) ∨ (c1.testBit w = true ∧ 3 ≤ d) ∨ 4 ≤ d → res.2.2.2.1.testBit w = true) ∧
      (c5.testBit w = true ∨ (c4.testBit w = true ∧ 1 ≤ d) ∨ (c3.testBit w = true ∧ 2 ≤ d) ∨ (c2.testBit w = true ∧ 3 ≤ d) ∨ (c1.testBit w = true ∧ 4 ≤ d) ∨ 5 ≤ d → res.2.2.2.2.testBit w = true) := by
    intro L
    induction L with
    | nil => intro c1 c2 c3 c4 c5; simp
    | cons a t ih =>
      intro c1 c2 c3 c4 c5
      simp only [List.foldl_cons, List.countP_cons]
      have h := ih (c1 ||| a) (c2 ||| (c1 &&& a)) (c3 ||| (c2 &&& a))
                   (c4 ||| (c3 &&& a)) (c5 ||| (c4 &&& a))
      by_cases ha : a.testBit w = true
      · simp only [ha, decide_true, Nat.testBit_or, Nat.testBit_and, Bool.and_true, Bool.or_true,
          Bool.or_eq_true, true_or, true_and, ↓reduceIte] at h ⊢
        refine ⟨fun _ => h.1 trivial, ?_, ?_, ?_, ?_⟩
        · rintro (h2 | ⟨h1, _⟩ | hd)
          · exact h.2.1 (Or.inl (Or.inl h2))
          · exact h.2.1 (Or.inl (Or.inr h1))
          · exact h.2.1 (Or.inr (Or.inl (by omega)))
        · rintro (h3 | ⟨h2, _⟩ | ⟨h1, hd⟩ | hd)
          · exact h.2.2.1 (Or.inl (Or.inl h3))
          · exact h.2.2.1 (Or.inl (Or.inr h2))
          · exact h.2.2.1 (Or.inr (Or.inl ⟨Or.inr h1, by omega⟩))
          · exact h.2.2.1 (Or.inr (Or.inr (Or.inl (by omega))))
        · rintro (h4 | ⟨h3, _⟩ | ⟨h2, hd⟩ | ⟨h1, hd⟩ | hd)
          · exact h.2.2.2.1 (Or.inl (Or.inl h4))
          · exact h.2.2.2.1 (Or.inl (Or.inr h3))
          · exact h.2.2.2.1 (Or.inr (Or.inl ⟨Or.inr h2, by omega⟩))
          · exact h.2.2.2.1 (Or.inr (Or.inr (Or.inl ⟨Or.inr h1, by omega⟩)))
          · exact h.2.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
        · rintro (h5 | ⟨h4, _⟩ | ⟨h3, hd⟩ | ⟨h2, hd⟩ | ⟨h1, hd⟩ | hd)
          · exact h.2.2.2.2 (Or.inl (Or.inl h5))
          · exact h.2.2.2.2 (Or.inl (Or.inr h4))
          · exact h.2.2.2.2 (Or.inr (Or.inl ⟨Or.inr h3, by omega⟩))
          · exact h.2.2.2.2 (Or.inr (Or.inr (Or.inl ⟨Or.inr h2, by omega⟩)))
          · exact h.2.2.2.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr h1, by omega⟩))))
          · exact h.2.2.2.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
      · have haf : a.testBit w = false := Bool.eq_false_iff.mpr ha
        simp only [haf, Bool.false_eq_true, decide_false, Nat.testBit_or, Nat.testBit_and,
          Bool.and_false, Bool.or_false, Nat.add_zero] at h ⊢
        exact h
  have h0 := hgen R 0 0 0 0 0
  exact ⟨fun h => h0.1 (Or.inr h), fun h => h0.2.1 (Or.inr (Or.inr h)),
    fun h => h0.2.2.1 (Or.inr (Or.inr (Or.inr h))),
    fun h => h0.2.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr h)))),
    fun h => h0.2.2.2.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))⟩

lemma getMaskAt_ge (R : List ℕ) (w t : ℕ) (hw : w < 171) (ht : t ≤ 5)
    (hd : t ≤ R.countP fun m => m.testBit w) :
    (getMaskAt (degMasksM R) t).testBit w = true := by
  have h := degMasksM_ge R w
  match t with
  | 0 => exact ALL171_bit hw
  | 1 => exact h.1 hd
  | 2 => exact h.2.1 hd
  | 3 => exact h.2.2.1 hd
  | 4 => exact h.2.2.2.1 hd
  | 5 => exact h.2.2.2.2 hd

lemma countP_same_ge (R : List ℕ) (u v : ℕ) :
    R.length ≤ (R.countP fun m => m.testBit u == m.testBit v) +
      (R.countP fun m => m.testBit u) + (R.countP fun m => m.testBit v) := by
  induction R with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.countP_cons]
    cases a.testBit u <;> cases a.testBit v <;> simp <;> omega

-- Relate sepMasks ((fcol x).map fm) ((fcol y).map fm) x y to fixed rows separating x and y!
def fixSepIds (x y : ℕ) : List ℕ :=
  ((fcol x).filter fun j => !(fm j).testBit y) ++ ((fcol y).filter fun j => !(fm j).testBit x)

lemma fixSepIds_nodup {x y : ℕ} (hx : x < 171) (hy : y < 171) : (fixSepIds x y).Nodup := by
  unfold fixSepIds
  rw [List.nodup_append]
  refine ⟨(fcol_nodup hx).filter _, (fcol_nodup hy).filter _, ?_⟩
  intro a ha b hb hab
  subst hab
  have ha1 := List.mem_filter.mp ha
  have hb1 := List.mem_filter.mp hb
  have hlt := fcol_lt hx ha1.1
  have hax := (mem_fcol_iff hx hlt).mp ha1.1
  have hnb := hb1.2
  rw [hax] at hnb
  simp at hnb

lemma sepMasks_eq_map (x y : ℕ) :
    sepMasks ((fcol x).map fm) ((fcol y).map fm) x y = (fixSepIds x y).map fm := by
  simp [sepMasks, fixSepIds, List.map_append, List.filter_map, Function.comp_def]

lemma fixIds_inj_on_fixSepIds {x y : ℕ} (hx : x < 171) (hy : y < 171) :
    ((fixSepIds x y).map fun j => fixIds.getD j 0).Nodup := by
  refine List.Nodup.map_on ?_ (fixSepIds_nodup hx hy)
  intro a ha b hb hab
  have ha_lt : a < 173 := by
    simp only [fixSepIds, List.mem_append, List.mem_filter] at ha
    rcases ha with ⟨h, _⟩ | ⟨h, _⟩
    · exact fcol_lt hx h
    · exact fcol_lt hy h
  have hb_lt : b < 173 := by
    simp only [fixSepIds, List.mem_append, List.mem_filter] at hb
    rcases hb with ⟨h, _⟩ | ⟨h, _⟩
    · exact fcol_lt hx h
    · exact fcol_lt hy h
  have h1 : fixIds[a]'(by rw [fixIds_len]; exact ha_lt) = fixIds[b]'(by rw [fixIds_len]; exact hb_lt) := by
    rw [List.getD_eq_getElem _ _ (by rw [fixIds_len]; exact ha_lt),
        List.getD_eq_getElem _ _ (by rw [fixIds_len]; exact hb_lt)] at hab
    exact hab
  exact (List.Nodup.getElem_inj_iff fixIds_nodup).mp h1

lemma tabOf_fixId (z : Finset ℕ × Finset ℕ × Finset ℕ) {j : ℕ} (hj : j < 173) :
    tabOf z (fixIds.getD j 0) = oldRow (fixIds.getD j 0) := by
  have hmem : fixIds.getD j 0 ∈ fixIds := by
    rw [List.getD_eq_getElem _ _ (by rw [fixIds_len]; exact hj)]
    exact List.getElem_mem _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fixIds_not_var _ hmem
  simp only [tabOf, h1, h2, h3, h4, h5, h6, ↓reduceIte]

lemma fixId_mem_I {j : ℕ} (hj : j < 173) : fixIds.getD j 0 ∈ I := by
  have hmem : fixIds.getD j 0 ∈ fixIds := by
    rw [List.getD_eq_getElem _ _ (by rw [fixIds_len]; exact hj)]
    exact List.getElem_mem _
  exact Finset.mem_range.mpr (fixIds_lt _ hmem)

lemma mem_oldRow_fixId_iff {j x : ℕ} (hj : j < 173) (hx : x < 171) :
    x ∈ oldRow (fixIds.getD j 0) ↔ (fm j).testBit x = true := by
  have hi : fixIds.getD j 0 < 179 := Finset.mem_range.mp (fixId_mem_I hj)
  rw [← om_testBit_iff hi hx, ← fixMasks_eq ⟨j, hj⟩]

lemma sepP_oldRow_fixId_iff {j x y : ℕ} (hj : j < 173) (hx : x < 171) (hy : y < 171) :
    sepP (oldRow (fixIds.getD j 0)) x y ↔ ((fm j).testBit x != (fm j).testBit y) = true := by
  rw [sepP, mem_oldRow_fixId_iff hj hx, mem_oldRow_fixId_iff hj hy]
  cases (fm j).testBit x <;> cases (fm j).testBit y <;> simp

lemma fixSepIds_sep {x y j : ℕ} (hx : x < 171) (hy : y < 171) (hj : j ∈ fixSepIds x y) :
    j < 173 ∧ ((fm j).testBit x != (fm j).testBit y) = true := by
  simp only [fixSepIds, List.mem_append, List.mem_filter] at hj
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hlt := fcol_lt hx h1
    have hfx := (mem_fcol_iff hx hlt).mp h1
    have hfy : (fm j).testBit y = false := by simpa using h2
    exact ⟨hlt, by simp [hfx, hfy]⟩
  · have hlt := fcol_lt hy h1
    have hfy := (mem_fcol_iff hy hlt).mp h1
    have hfx : (fm j).testBit x = false := by simpa using h2
    exact ⟨hlt, by simp [hfx, hfy]⟩

-- Lower bound on fixed-row count for any predicate P on rows in I!
lemma card_fix_ge (z : Finset ℕ × Finset ℕ × Finset ℕ) (P : Finset ℕ → Prop) [DecidablePred P]
    {x y : ℕ} (hx : x < 171) (hy : y < 171) (pM : ℕ → Bool)
    (hp : ∀ j ∈ fixSepIds x y, pM (fm j) = true → P (tabOf z (fixIds.getD j 0))) :
    ((sepMasks ((fcol x).map fm) ((fcol y).map fm) x y).countP pM) ≤
      ((I.filter fun i => i ≠ 94 ∧ i ≠ 95 ∧ i ≠ 138 ∧ i ≠ 140 ∧ i ≠ 175 ∧ i ≠ 176 ∧ P (tabOf z i))).card := by
  classical
  rw [sepMasks_eq_map, List.countP_map]
  let L := (fixSepIds x y).filter fun j => pM (fm j)
  have hL_len : L.length = (fixSepIds x y).countP (pM ∘ fm) := by
    rw [List.countP_eq_length_filter]; rfl
  rw [← hL_len]
  let L' := L.map fun j => fixIds.getD j 0
  have hnd : L'.Nodup := by
    have hsub : L.Sublist (fixSepIds x y) := List.filter_sublist
    exact (fixIds_inj_on_fixSepIds hx hy).sublist (hsub.map _)
  rw [← List.length_map (f := fun j => fixIds.getD j 0), ← List.toFinset_card_of_nodup hnd]
  apply Finset.card_le_card
  intro i hi
  simp only [L', L, List.mem_toFinset, List.mem_map, List.mem_filter] at hi
  rcases hi with ⟨j, ⟨hj_sep, hpm⟩, rfl⟩
  have hj_lt := (fixSepIds_sep hx hy hj_sep).1
  have hmem : fixIds.getD j 0 ∈ fixIds := by
    rw [List.getD_eq_getElem _ _ (by rw [fixIds_len]; exact hj_lt)]
    exact List.getElem_mem _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fixIds_not_var _ hmem
  rw [Finset.mem_filter]
  exact ⟨fixId_mem_I hj_lt, h1, h2, h3, h4, h5, h6, hp j hj_sep hpm⟩

-- Variable-row count helpers for TRI and QUAD sufficiency!
lemma triGuarAt_sound (k : ℕ) (H : Finset ℕ) (U : Finset ℕ) (a b : ℕ)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (hU : U ⊆ H)
    (hH_mask : ∀ w < 171, (HMask k).testBit w = true ↔ w ∈ H)
    (hpair : ∀ w1 w2, isTriPair k w1 w2 = true → (w1 ∈ U ↔ w2 ∉ U))
    {x y u : ℕ} (hx : x < 171) (hy : y < 171) (hu : u < 171)
    (hg : triGuarAt k x y u = true)
    (f : ℕ → Finset ℕ) (hfa : f a = U) (hfb : f b = H \ U) :
    1 ≤ (({a, b} : Finset ℕ).filter fun i => sepP (f i) x y ∧ sepP (f i) x u).card := by
  classical
  simp only [triGuarAt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hg
  obtain ⟨⟨hxH, hyOk⟩, huOk⟩ := hg
  have hxInH : x ∈ H := (hH_mask x hx).mp hxH
  have hsep_y : ∀ W, (W = U ∧ x ∈ U) ∨ (W = H \ U ∧ x ∉ U) → sepP W x y := by
    intro W hW
    rcases hyOk with hny | hpy
    · have hyNotH : y ∉ H := by
        intro h; have := (hH_mask y hy).mpr h; rw [hny] at this; simp at this
      rcases hW with ⟨rfl, hxU⟩ | ⟨rfl, hnxU⟩
      · exact ⟨fun _ hyU => hyNotH (hU hyU), fun _ => hxU⟩
      · exact ⟨fun _ hyU => hyNotH (Finset.mem_sdiff.mp hyU).1, fun _ => Finset.mem_sdiff.mpr ⟨hxInH, hnxU⟩⟩
    · have hxy := hpair x y hpy
      rcases hW with ⟨rfl, hxU⟩ | ⟨rfl, hnxU⟩
      · exact ⟨fun _ => hxy.mp hxU, fun _ => hxU⟩
      · have hyU : y ∈ U := by by_contra h; exact hnxU (hxy.mpr h)
        exact ⟨fun _ hyS => (Finset.mem_sdiff.mp hyS).2 hyU, fun _ => Finset.mem_sdiff.mpr ⟨hxInH, hnxU⟩⟩
  have hsep_u : ∀ W, (W = U ∧ x ∈ U) ∨ (W = H \ U ∧ x ∉ U) → sepP W x u := by
    intro W hW
    rcases huOk with hnu | hpu
    · have huNotH : u ∉ H := by
        intro h; have := (hH_mask u hu).mpr h; rw [hnu] at this; simp at this
      rcases hW with ⟨rfl, hxU⟩ | ⟨rfl, hnxU⟩
      · exact ⟨fun _ huU => huNotH (hU huU), fun _ => hxU⟩
      · exact ⟨fun _ huU => huNotH (Finset.mem_sdiff.mp huU).1, fun _ => Finset.mem_sdiff.mpr ⟨hxInH, hnxU⟩⟩
    · have hxu := hpair x u hpu
      rcases hW with ⟨rfl, hxU⟩ | ⟨rfl, hnxU⟩
      · exact ⟨fun _ => hxu.mp hxU, fun _ => hxU⟩
      · have huU : u ∈ U := by by_contra h; exact hnxU (hxu.mpr h)
        exact ⟨fun _ huS => (Finset.mem_sdiff.mp huS).2 huU, fun _ => Finset.mem_sdiff.mpr ⟨hxInH, hnxU⟩⟩
  by_cases hxU : x ∈ U
  · refine Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
    · rw [hfa]; exact hsep_y U (Or.inl ⟨rfl, hxU⟩)
    · rw [hfa]; exact hsep_u U (Or.inl ⟨rfl, hxU⟩)
  · refine Finset.one_le_card.mpr ⟨b, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
    · rw [hfb]; exact hsep_y (H \ U) (Or.inr ⟨rfl, hxU⟩)
    · rw [hfb]; exact hsep_u (H \ U) (Or.inr ⟨rfl, hxU⟩)

lemma quadGuarAt_sound (k : ℕ) (H : Finset ℕ) (U : Finset ℕ) (a b : ℕ)
    (hab : a ≠ b) (hU : U ⊆ H)
    (hH_mask : ∀ w < 171, (HMask k).testBit w = true ↔ w ∈ H)
    (hpair : ∀ w1 w2, isQuadPair k w1 w2 = true → (w1 ∈ U ↔ w2 ∉ U))
    {x y u v : ℕ} (hx : x < 171) (hy : y < 171) (hu : u < 171) (hv : v < 171)
    (f : ℕ → Finset ℕ) (hfa : f a = U) (hfb : f b = H \ U) :
    quadGuarAt k x y u v ≤
      (({a, b} : Finset ℕ).filter fun i => sepP (f i) x y ∧ ¬ sepP (f i) u v).card := by
  classical
  have hsub_not : ∀ w, w ∉ H → w ∉ U ∧ w ∉ H \ U := fun w hw =>
    ⟨fun h => hw (hU h), fun h => hw (Finset.mem_sdiff.mp h).1⟩
  have hmem_sdiff : ∀ w ∈ H, w ∈ H \ U ↔ w ∉ U := fun w hw => by simp [hw]
  have hnot_sep_iff : ∀ (W : Finset ℕ), ¬ sepP W u v ↔ (u ∈ W ↔ v ∈ W) := fun W => by
    unfold sepP; tauto
  unfold quadGuarAt
  dsimp only
  cases hxB : (HMask k).testBit x <;> cases hyB : (HMask k).testBit y
  · simp
  · -- x ∉ H, y ∈ H
    have hxN : x ∉ H := fun h => by have := (hH_mask x hx).mpr h; rw [hxB] at this; simp at this
    have hyH : y ∈ H := (hH_mask y hy).mp hyB
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.bne_true, Bool.not_false]
    cases huB : (HMask k).testBit u <;> cases hvB : (HMask k).testBit v
    · have huN : u ∉ H := fun h => by have := (hH_mask u hu).mpr h; rw [huB] at this; simp at this
      have hvN : v ∉ H := fun h => by have := (hH_mask v hv).mpr h; rw [hvB] at this; simp at this
      simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
      by_cases hyU : y ∈ U
      · refine Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
        · rw [hfa, sepP]; simp [(hsub_not x hxN).1, hyU]
        · rw [hfa, hnot_sep_iff]; simp [(hsub_not u huN).1, (hsub_not v hvN).1]
      · refine Finset.one_le_card.mpr ⟨b, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
        · rw [hfb, sepP]; simp [(hsub_not x hxN).2, hmem_sdiff y hyH, hyU]
        · rw [hfb, hnot_sep_iff]; simp [(hsub_not u huN).2, (hsub_not v hvN).2]
    · have huN : u ∉ H := fun h => by have := (hH_mask u hu).mpr h; rw [huB] at this; simp at this
      have hvH : v ∈ H := (hH_mask v hv).mp hvB
      simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte]
      split_ifs with hp
      · have hyv := hpair y v hp
        by_cases hyU : y ∈ U
        · refine Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
          · rw [hfa, sepP]; simp [(hsub_not x hxN).1, hyU]
          · rw [hfa, hnot_sep_iff]; simp [(hsub_not u huN).1, hyv.mp hyU]
        · have hvU : v ∈ U := by by_contra h; exact hyU (hyv.mpr h)
          refine Finset.one_le_card.mpr ⟨b, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
          · rw [hfb, sepP]; simp [(hsub_not x hxN).2, hmem_sdiff y hyH, hyU]
          · rw [hfb, hnot_sep_iff]; simp [(hsub_not u huN).2, hmem_sdiff v hvH, hvU]
      · omega
    · have huH : u ∈ H := (hH_mask u hu).mp huB
      have hvN : v ∉ H := fun h => by have := (hH_mask v hv).mpr h; rw [hvB] at this; simp at this
      simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hp
      · have hyu := hpair y u hp
        by_cases hyU : y ∈ U
        · refine Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
          · rw [hfa, sepP]; simp [(hsub_not x hxN).1, hyU]
          · rw [hfa, hnot_sep_iff]; simp [(hsub_not v hvN).1, hyu.mp hyU]
        · have huU : u ∈ U := by by_contra h; exact hyU (hyu.mpr h)
          refine Finset.one_le_card.mpr ⟨b, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
          · rw [hfb, sepP]; simp [(hsub_not x hxN).2, hmem_sdiff y hyH, hyU]
          · rw [hfb, hnot_sep_iff]; simp [(hsub_not v hvN).2, hmem_sdiff u huH, huU]
      · omega
    · have huH : u ∈ H := (hH_mask u hu).mp huB
      have hvH : v ∈ H := (hH_mask v hv).mp hvB
      simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hp
      · obtain ⟨hpu, hpv⟩ := Bool.and_eq_true_iff.mp hp
        have hyu := hpair y u hpu
        have hyv := hpair y v hpv
        by_cases hyU : y ∈ U
        · refine Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
          · rw [hfa, sepP]; simp [(hsub_not x hxN).1, hyU]
          · rw [hfa, hnot_sep_iff]; simp [hyu.mp hyU, hyv.mp hyU]
        · have huU : u ∈ U := by by_contra h; exact hyU (hyu.mpr h)
          have hvU : v ∈ U := by by_contra h; exact hyU (hyv.mpr h)
          refine Finset.one_le_card.mpr ⟨b, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
          · rw [hfb, sepP]; simp [(hsub_not x hxN).2, hmem_sdiff y hyH, hyU]
          · rw [hfb, hnot_sep_iff]; simp [hmem_sdiff u huH, hmem_sdiff v hvH, huU, hvU]
      · omega
  · -- x ∈ H, y ∉ H
    have hxH : x ∈ H := (hH_mask x hx).mp hxB
    have hyN : y ∉ H := fun h => by have := (hH_mask y hy).mpr h; rw [hyB] at this; simp at this
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.true_bne, Bool.not_false]
    cases huB : (HMask k).testBit u <;> cases hvB : (HMask k).testBit v
    · have huN : u ∉ H := fun h => by have := (hH_mask u hu).mpr h; rw [huB] at this; simp at this
      have hvN : v ∉ H := fun h => by have := (hH_mask v hv).mpr h; rw [hvB] at this; simp at this
      simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
      by_cases hxU : x ∈ U
      · refine Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
        · rw [hfa, sepP]; simp [(hsub_not y hyN).1, hxU]
        · rw [hfa, hnot_sep_iff]; simp [(hsub_not u huN).1, (hsub_not v hvN).1]
      · refine Finset.one_le_card.mpr ⟨b, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
        · rw [hfb, sepP]; simp [(hsub_not y hyN).2, hmem_sdiff x hxH, hxU]
        · rw [hfb, hnot_sep_iff]; simp [(hsub_not u huN).2, (hsub_not v hvN).2]
    · have huN : u ∉ H := fun h => by have := (hH_mask u hu).mpr h; rw [huB] at this; simp at this
      have hvH : v ∈ H := (hH_mask v hv).mp hvB
      simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte]
      split_ifs with hp
      · have hxv := hpair x v hp
        by_cases hxU : x ∈ U
        · refine Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
          · rw [hfa, sepP]; simp [(hsub_not y hyN).1, hxU]
          · rw [hfa, hnot_sep_iff]; simp [(hsub_not u huN).1, hxv.mp hxU]
        · have hvU : v ∈ U := by by_contra h; exact hxU (hxv.mpr h)
          refine Finset.one_le_card.mpr ⟨b, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
          · rw [hfb, sepP]; simp [(hsub_not y hyN).2, hmem_sdiff x hxH, hxU]
          · rw [hfb, hnot_sep_iff]; simp [(hsub_not u huN).2, hmem_sdiff v hvH, hvU]
      · omega
    · have huH : u ∈ H := (hH_mask u hu).mp huB
      have hvN : v ∉ H := fun h => by have := (hH_mask v hv).mpr h; rw [hvB] at this; simp at this
      simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hp
      · have hxu := hpair x u hp
        by_cases hxU : x ∈ U
        · refine Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
          · rw [hfa, sepP]; simp [(hsub_not y hyN).1, hxU]
          · rw [hfa, hnot_sep_iff]; simp [(hsub_not v hvN).1, hxu.mp hxU]
        · have huU : u ∈ U := by by_contra h; exact hxU (hxu.mpr h)
          refine Finset.one_le_card.mpr ⟨b, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
          · rw [hfb, sepP]; simp [(hsub_not y hyN).2, hmem_sdiff x hxH, hxU]
          · rw [hfb, hnot_sep_iff]; simp [(hsub_not v hvN).2, hmem_sdiff u huH, huU]
      · omega
    · have huH : u ∈ H := (hH_mask u hu).mp huB
      have hvH : v ∈ H := (hH_mask v hv).mp hvB
      simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hp
      · obtain ⟨hpu, hpv⟩ := Bool.and_eq_true_iff.mp hp
        have hxu := hpair x u hpu
        have hxv := hpair x v hpv
        by_cases hxU : x ∈ U
        · refine Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
          · rw [hfa, sepP]; simp [(hsub_not y hyN).1, hxU]
          · rw [hfa, hnot_sep_iff]; simp [hxu.mp hxU, hxv.mp hxU]
        · have huU : u ∈ U := by by_contra h; exact hxU (hxu.mpr h)
          have hvU : v ∈ U := by by_contra h; exact hxU (hxv.mpr h)
          refine Finset.one_le_card.mpr ⟨b, Finset.mem_filter.mpr ⟨by simp, ?_, ?_⟩⟩
          · rw [hfb, sepP]; simp [(hsub_not y hyN).2, hmem_sdiff x hxH, hxU]
          · rw [hfb, hnot_sep_iff]; simp [hmem_sdiff u huH, hmem_sdiff v hvH, huU, hvU]
      · omega
  · -- x ∈ H, y ∈ H
    have hxH : x ∈ H := (hH_mask x hx).mp hxB
    have hyH : y ∈ H := (hH_mask y hy).mp hyB
    simp only [Bool.and_self, ↓reduceIte]
    by_cases hp : isQuadPair k x y = true
    · simp only [hp, ↓reduceIte]
      have hxy := hpair x y hp
      have hsepA : sepP (f a) x y := by rw [hfa, sepP]; exact hxy
      have hsepB : sepP (f b) x y := by
        rw [hfb, sepP, hmem_sdiff x hxH, hmem_sdiff y hyH]
        exact ⟨fun h hny => h (hxy.mpr hny), fun h hxU => h (hxy.mp hxU)⟩
      cases huB : (HMask k).testBit u <;> cases hvB : (HMask k).testBit v
      · have huN : u ∉ H := fun h => by have := (hH_mask u hu).mpr h; rw [huB] at this; simp at this
        have hvN : v ∉ H := fun h => by have := (hH_mask v hv).mpr h; rw [hvB] at this; simp at this
        simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
        have hEq : (({a, b} : Finset ℕ).filter fun i => sepP (f i) x y ∧ ¬ sepP (f i) u v) = {a, b} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro (rfl | rfl)
          · exact ⟨hsepA, by rw [hfa, hnot_sep_iff]; simp [(hsub_not u huN).1, (hsub_not v hvN).1]⟩
          · exact ⟨hsepB, by rw [hfb, hnot_sep_iff]; simp [(hsub_not u huN).2, (hsub_not v hvN).2]⟩
        rw [hEq, Finset.card_pair hab]
      · have huN : u ∉ H := fun h => by have := (hH_mask u hu).mpr h; rw [huB] at this; simp at this
        have hvH : v ∈ H := (hH_mask v hv).mp hvB
        simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Bool.bne_true]
        by_cases hvU : v ∈ U
        · refine Finset.one_le_card.mpr ⟨b, Finset.mem_filter.mpr ⟨by simp, hsepB, ?_⟩⟩
          rw [hfb, hnot_sep_iff]; simp [(hsub_not u huN).2, hmem_sdiff v hvH, hvU]
        · refine Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨by simp, hsepA, ?_⟩⟩
          rw [hfa, hnot_sep_iff]; simp [(hsub_not u huN).1, hvU]
      · have huH : u ∈ H := (hH_mask u hu).mp huB
        have hvN : v ∉ H := fun h => by have := (hH_mask v hv).mpr h; rw [hvB] at this; simp at this
        simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Bool.true_bne]
        by_cases huU : u ∈ U
        · refine Finset.one_le_card.mpr ⟨b, Finset.mem_filter.mpr ⟨by simp, hsepB, ?_⟩⟩
          rw [hfb, hnot_sep_iff]; simp [(hsub_not v hvN).2, hmem_sdiff u huH, huU]
        · refine Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨by simp, hsepA, ?_⟩⟩
          rw [hfa, hnot_sep_iff]; simp [(hsub_not v hvN).1, huU]
      · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, bne_self_eq_false, ↓reduceIte]
        exact Nat.zero_le _
    · simp only [hp, ↓reduceIte]
      exact Nat.zero_le _

-- Full TRI sufficiency!
lemma tri_suff {z : Finset ℕ × Finset ℕ × Finset ℕ}
    (h0 : z.1 ⊆ H0L.toFinset) (h1 : z.2.1 ⊆ H1L.toFinset) (h2 : z.2.2 ⊆ H2L.toFinset)
    (h19 : 19 ∈ z.1) (h24 : 24 ∈ z.2.1) (h7 : 7 ∈ z.2.2)
    (ht0 : tri0P z.1) (ht1 : tri1P z.2.1) (ht2 : tri2P z.2.2) : triP z := by
  intro x hx y hy u hu hxy hxu hyu
  have hx' : x < 171 := Finset.mem_range.mp hx
  have hy' : y < 171 := Finset.mem_range.mp hy
  have hu' : u < 171 := Finset.mem_range.mp hu
  have hlen : fixColsL.length = 171 := by decide +kernel
  let tbl := List.zip (List.range 171) (fixColsL.map fun fc => fc.map fm)
  have htx : (x, (fcol x).map fm) ∈ tbl := by
    rw [List.mem_iff_getElem]
    exact ⟨x, by simp [tbl, hlen, hx'], by simp [tbl, fcol, hlen, hx']⟩
  have hty : (y, (fcol y).map fm) ∈ tbl := by
    rw [List.mem_iff_getElem]
    exact ⟨y, by simp [tbl, hlen, hy'], by simp [tbl, fcol, hlen, hy']⟩
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp checkTriAll_ok _ htx) _ hty
  dsimp only [checkTriPair] at hchk
  have hne_b : (x == y) = false := beq_false_of_ne hxy
  rw [hne_b] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  let R := sepMasks ((fcol x).map fm) ((fcol y).map fm) x y
  let fsep : ℕ → ℕ := fun m => if m.testBit x then ALL171 ^^^ m else m
  let res := R.foldl (fun (p : ℕ × ℕ) m => (p.1 ||| fsep m, p.2 ||| (p.1 &&& fsep m))) (0, 0)
  have hcnt_le : (R.countP fun m => (fsep m).testBit u) ≤
      (I.filter fun i => i ≠ 94 ∧ i ≠ 95 ∧ i ≠ 138 ∧ i ≠ 140 ∧ i ≠ 175 ∧ i ≠ 176 ∧
        (sepP (tabOf z i) x y ∧ sepP (tabOf z i) x u)).card := by
    refine card_fix_ge z (fun S => sepP S x y ∧ sepP S x u) hx' hy' (fun m => (fsep m).testBit u) ?_
    intro j hj hfm
    obtain ⟨hj_lt, hxy_b⟩ := fixSepIds_sep hx' hy' hj
    rw [tabOf_fixId z hj_lt]
    refine ⟨(sepP_oldRow_fixId_iff hj_lt hx' hy').mpr hxy_b, ?_⟩
    rw [sepP_oldRow_fixId_iff hj_lt hx' hu']
    dsimp only [fsep] at hfm
    split_ifs at hfm with hmx
    · rw [Nat.testBit_xor, ALL171_bit hu'] at hfm
      have hmu : (fm j).testBit u = false := by cases h : (fm j).testBit u <;> simp_all
      simp [hmx, hmu]
    · have hmxF : (fm j).testBit x = false := Bool.eq_false_iff.mpr hmx
      simp [hmxF, hfm]
  have hfold := fold_s1_s2 R fsep u 0 0
  have hfix_sub : (I.filter fun i => i ≠ 94 ∧ i ≠ 95 ∧ i ≠ 138 ∧ i ≠ 140 ∧ i ≠ 175 ∧ i ≠ 176 ∧
      (sepP (tabOf z i) x y ∧ sepP (tabOf z i) x u)) ⊆
      (I.filter fun i => sepP (tabOf z i) x y ∧ sepP (tabOf z i) x u) := by
    intro i hi; simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.2.2.2.2.2.2⟩
  by_cases hs2 : res.2.testBit u = true
  · have h2 : 2 ≤ R.countP fun m => (fsep m).testBit u := by
      rcases hfold.2 hs2 with h | ⟨h, _⟩ | h
      · simp at h
      · simp at h
      · exact h
    exact le_trans (le_trans h2 hcnt_le) (Finset.card_le_card hfix_sub)
  · have hrem_bit : (((ALL171 ^^^ res.2) &&& (ALL171 ^^^ (1 <<< x)) &&& (ALL171 ^^^ (1 <<< y))).testBit u) = true := by
      have hs2f : res.2.testBit u = false := Bool.eq_false_iff.mpr hs2
      have hxbit : (1 <<< x).testBit u = false := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [show x ≠ u by omega]
      have hybit : (1 <<< y).testBit u = false := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [show y ≠ u by omega]
      simp [Nat.testBit_and, Nat.testBit_xor, ALL171_bit hu', hs2f, hxbit, hybit]
    have hrem_nz : (((ALL171 ^^^ res.2) &&& (ALL171 ^^^ (1 <<< x)) &&& (ALL171 ^^^ (1 <<< y))) == 0) = false := by
      apply beq_false_of_ne
      intro h0'; rw [h0'] at hrem_bit; simp at hrem_bit
    change (if ((ALL171 ^^^ res.2) &&& (ALL171 ^^^ (1 <<< x)) &&& (ALL171 ^^^ (1 <<< y))) == 0 then true
      else (List.range 171).all fun w =>
        if !(((ALL171 ^^^ res.2) &&& (ALL171 ^^^ (1 <<< x)) &&& (ALL171 ^^^ (1 <<< y))).testBit w) then true
        else res.1.testBit w && triGuar x y w) = true at hchk
    rw [hrem_nz] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hu_chk := List.all_eq_true.mp hchk u (List.mem_range.mpr hu')
    rw [hrem_bit] at hu_chk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hu_chk
    obtain ⟨hs1, hguar⟩ := hu_chk
    have h1_fix : 1 ≤ R.countP fun m => (fsep m).testBit u := by
      rcases hfold.1 hs1 with h | h
      · simp at h
      · exact h
    have hpair0 : ∀ w1 w2, isTriPair 0 w1 w2 = true → (w1 ∈ z.1 ↔ w2 ∉ z.1) := by
      intro w1 w2 hp
      simp only [isTriPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨h103, h21, h22, h46⟩ := ht0
      rcases hp with (((((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
      · exact ⟨fun _ => h103, fun _ => h19⟩
      · exact ⟨fun h => (h103 h).elim, fun h => (h h19).elim⟩
      · exact h21
      · exact iff_not_symm h21
      · exact h22
      · exact iff_not_symm h22
      · exact h46
      · exact iff_not_symm h46
    have hpair1 : ∀ w1 w2, isTriPair 1 w1 w2 = true → (w1 ∈ z.2.1 ↔ w2 ∉ z.2.1) := by
      intro w1 w2 hp
      simp only [isTriPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨h150, h52, h93⟩ := ht1
      rcases hp with (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
      · exact ⟨fun _ => h150, fun _ => h24⟩
      · exact ⟨fun h => (h150 h).elim, fun h => (h h24).elim⟩
      · exact h52
      · exact iff_not_symm h52
      · exact h93
      · exact iff_not_symm h93
    have hpair2 : ∀ w1 w2, isTriPair 2 w1 w2 = true → (w1 ∈ z.2.2 ↔ w2 ∉ z.2.2) := by
      intro w1 w2 hp
      simp only [isTriPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨h89, h108, h34, h42⟩ := ht2
      rcases hp with (((((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
      · exact ⟨fun _ => h89, fun _ => h7⟩
      · exact ⟨fun h => (h89 h).elim, fun h => (h h7).elim⟩
      · exact ⟨fun _ => h108, fun _ => h7⟩
      · exact ⟨fun h => (h108 h).elim, fun h => (h h7).elim⟩
      · exact h34
      · exact iff_not_symm h34
      · exact h42
      · exact iff_not_symm h42
    have hvar : 1 ≤ (({94, 95, 138, 140, 175, 176} : Finset ℕ).filter fun i =>
        sepP (tabOf z i) x y ∧ sepP (tabOf z i) x u).card := by
      simp only [triGuar, Bool.or_eq_true] at hguar
      rcases hguar with (hg0 | hg1) | hg2
      · have hle := triGuarAt_sound 0 H0L.toFinset z.1 94 95 (by simp [I]) (by simp [I]) (by omega)
          h0 (fun w hw => HMask0_iff hw) hpair0 hx' hy' hu' hg0 (tabOf z)
          (by simp [tabOf]) (by simp [tabOf, h0_eq])
        refine le_trans hle (Finset.card_le_card ?_)
        intro i hi; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        rcases hi with ⟨rfl | rfl, hp⟩ <;> simp [hp]
      · have hle := triGuarAt_sound 1 H1L.toFinset z.2.1 138 140 (by simp [I]) (by simp [I]) (by omega)
          h1 (fun w hw => HMask1_iff hw) hpair1 hx' hy' hu' hg1 (tabOf z)
          (by simp [tabOf]) (by simp [tabOf, h1_eq])
        refine le_trans hle (Finset.card_le_card ?_)
        intro i hi; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        rcases hi with ⟨rfl | rfl, hp⟩ <;> simp [hp]
      · have hle := triGuarAt_sound 2 H2L.toFinset z.2.2 175 176 (by simp [I]) (by simp [I]) (by omega)
          h2 (fun w hw => HMask2_iff hw) hpair2 hx' hy' hu' hg2 (tabOf z)
          (by simp [tabOf]) (by simp [tabOf, h2_eq])
        refine le_trans hle (Finset.card_le_card ?_)
        intro i hi; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        rcases hi with ⟨rfl | rfl, hp⟩ <;> simp [hp]
    let Sfix := I.filter fun i => i ≠ 94 ∧ i ≠ 95 ∧ i ≠ 138 ∧ i ≠ 140 ∧ i ≠ 175 ∧ i ≠ 176 ∧
      (sepP (tabOf z i) x y ∧ sepP (tabOf z i) x u)
    let Svar := ({94, 95, 138, 140, 175, 176} : Finset ℕ).filter fun i =>
      sepP (tabOf z i) x y ∧ sepP (tabOf z i) x u
    have hdisj : Disjoint Sfix Svar := by
      refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
      simp only [Sfix, Svar, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi1 hi2
      rcases hi2.1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hi1
    have hunion : Sfix ∪ Svar ⊆ I.filter fun i => sepP (tabOf z i) x y ∧ sepP (tabOf z i) x u := by
      intro i hi
      simp only [Sfix, Svar, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton] at hi ⊢
      rcases hi with h | ⟨hv, hp⟩
      · exact ⟨h.1, h.2.2.2.2.2.2.2⟩
      · refine ⟨Finset.mem_range.mpr ?_, hp⟩; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    calc 2 = 1 + 1 := rfl
      _ ≤ Sfix.card + Svar.card := Nat.add_le_add (le_trans h1_fix hcnt_le) hvar
      _ = (Sfix ∪ Svar).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (I.filter fun i => sepP (tabOf z i) x y ∧ sepP (tabOf z i) x u).card :=
          Finset.card_le_card hunion

-- Full QUAD sufficiency!
lemma quad_suff {z : Finset ℕ × Finset ℕ × Finset ℕ}
    (h0 : z.1 ⊆ H0L.toFinset) (h1 : z.2.1 ⊆ H1L.toFinset) (h2 : z.2.2 ⊆ H2L.toFinset)
    (h19 : 19 ∈ z.1)
    (hq0 : quad0P z.1) (hq2 : quad2P z.2.2) : quadP z := by
  have hmain : ∀ x y u v : ℕ, x < 171 → y < 171 → u < 171 → v < 171 →
      x < y → x ≠ u → x ≠ v → y ≠ u → y ≠ v → u ≠ v →
      2 ≤ (I.filter fun i => sepP (tabOf z i) x y ∧ ¬ sepP (tabOf z i) u v).card := by
    intro x y u v hx' hy' hu' hv' hxy hxu hxv hyu hyv huv
    have hlen : fixColsL.length = 171 := by decide +kernel
    let tbl := List.zip (List.range 171) (fixColsL.map fun fc => fc.map fm)
    have htx : (x, (fcol x).map fm) ∈ tbl := by
      rw [List.mem_iff_getElem]
      exact ⟨x, by simp [tbl, hlen, hx'], by simp [tbl, fcol, hlen, hx']⟩
    have hty : (y, (fcol y).map fm) ∈ tbl := by
      rw [List.mem_iff_getElem]
      exact ⟨y, by simp [tbl, hlen, hy'], by simp [tbl, fcol, hlen, hy']⟩
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp checkQuadAll_ok _ htx) _ hty
    dsimp only [checkQuadPair] at hchk
    have hnotle : ¬ (y ≤ x) := by omega
    rw [if_neg hnotle] at hchk
    let R := sepMasks ((fcol x).map fm) ((fcol y).map fm) x y
    let k := R.length
    let c := degMasksM R
    let ban := (ALL171 ^^^ (1 <<< x)) &&& (ALL171 ^^^ (1 <<< y))
    have hban : ∀ w < 171, w ≠ x → w ≠ y → ban.testBit w = true := by
      intro w hw hwx hwy
      have hxb : (1 <<< x).testBit w = false := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [show x ≠ w by omega]
      have hyb : (1 <<< y).testBit w = false := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [show y ≠ w by omega]
      simp [ban, Nat.testBit_and, Nat.testBit_xor, ALL171_bit hw, hxb, hyb]
    have hc5_zero : (c.2.2.2.2 &&& ban) = 0 := by
      by_contra hne
      have h1 : ((c.2.2.2.2 &&& ban) != 0) = true := bne_iff_ne.mpr hne
      change (if ((c.2.2.2.2 &&& ban) != 0) then false else _) = true at hchk
      rw [h1] at hchk
      simp at hchk
    have hdeg_le4 : ∀ w < 171, w ≠ x → w ≠ y → (R.countP fun m => m.testBit w) ≤ 4 := by
      intro w hw hwx hwy
      by_contra hge
      have h5 : 5 ≤ R.countP fun m => m.testBit w := by omega
      have hb := (degMasksM_ge R w).2.2.2.2 h5
      have h0' := congrArg (fun n => n.testBit w) hc5_zero
      simp only [c, Nat.testBit_and, hb, hban w hw hwx hwy] at h0'
      simp at h0'
    let Sfix := I.filter fun i => i ≠ 94 ∧ i ≠ 95 ∧ i ≠ 138 ∧ i ≠ 140 ∧ i ≠ 175 ∧ i ≠ 176 ∧
      (sepP (tabOf z i) x y ∧ ¬ sepP (tabOf z i) u v)
    have hfix_cnt : (R.countP fun m => m.testBit u == m.testBit v) ≤ Sfix.card := by
      refine card_fix_ge z (fun S => sepP S x y ∧ ¬ sepP S u v) hx' hy' (fun m => m.testBit u == m.testBit v) ?_
      intro j hj hfm
      obtain ⟨hj_lt, hxy_b⟩ := fixSepIds_sep hx' hy' hj
      rw [tabOf_fixId z hj_lt]
      refine ⟨(sepP_oldRow_fixId_iff hj_lt hx' hy').mpr hxy_b, ?_⟩
      rw [sepP_oldRow_fixId_iff hj_lt hu' hv']
      have hEq := beq_iff_eq.mp hfm
      rw [hEq]; simp
    have hfix_sub : Sfix ⊆ I.filter fun i => sepP (tabOf z i) x y ∧ ¬ sepP (tabOf z i) u v := by
      intro i hi; simp only [Sfix, Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.2.2.2.2.2.2⟩
    let du := R.countP fun m => m.testBit u
    let dv := R.countP fun m => m.testBit v
    have hdu4 : du ≤ 4 := hdeg_le4 u hu' hxu.symm hyu.symm
    have hdv4 : dv ≤ 4 := hdeg_le4 v hv' hxv.symm hyv.symm
    have htri := countP_same_ge R u v
    by_cases hsum : du + dv + 2 ≤ k
    · have h2 : 2 ≤ R.countP fun m => m.testBit u == m.testBit v := by omega
      exact le_trans (le_trans h2 hfix_cnt) (Finset.card_le_card hfix_sub)
    · have hk10 : ¬ (10 ≤ k) := by omega
      have hquad_symm : ∀ a b : ℕ, quadGuar x y a b = quadGuar x y b a := by
        intro a b
        have hs : ∀ kk, quadGuarAt kk x y a b = quadGuarAt kk x y b a := by
          intro kk
          unfold quadGuarAt
          cases hxB : (HMask kk).testBit x <;> cases hyB : (HMask kk).testBit y <;>
            cases haB : (HMask kk).testBit a <;> cases hbB : (HMask kk).testBit b <;>
            simp [hxB, hyB, haB, hbB, Bool.and_comm]
        simp [quadGuar, hs 0, hs 1, hs 2]
      have hcnt_symm : (R.countP fun m => m.testBit u == m.testBit v) =
          (R.countP fun m => m.testBit v == m.testBit u) :=
        List.countP_congr fun m _ => by cases m.testBit u <;> cases m.testBit v <;> decide
      have hbound_ordered : ∀ a b : ℕ, a < 171 → b < 171 → a ≠ x → a ≠ y → b ≠ x → b ≠ y → a ≠ b →
          (R.countP fun m => m.testBit b) ≤ (R.countP fun m => m.testBit a) →
          k ≤ (R.countP fun m => m.testBit a) + (R.countP fun m => m.testBit b) + 1 →
          2 ≤ (R.countP fun m => m.testBit a == m.testBit b) + quadGuar x y a b := by
        intro a b ha' hb' hax hay hbx hby hab hba hsum'
        have hc5_f : ((c.2.2.2.2 &&& ban) != 0) = false := by simp [hc5_zero]
        have hchk2 : (if (getMaskAt c (k / 2)) &&& ban == 0 then true else
          allMaskBits ((getMaskAt c (k / 2)) &&& ban) fun u' =>
            let du' := R.countP fun m => m.testBit u'
            let need := if k - 1 ≤ du' then 0 else k - 1 - du'
            let vMask := (getMaskAt c need) &&& ban &&& (ALL171 ^^^ (1 <<< u'))
            if vMask == 0 then true else
            allMaskBits vMask fun v' =>
              let cnt := R.countP fun m => m.testBit u' == m.testBit v'
              decide (2 ≤ cnt + quadGuar x y u' v')) = true := by
          dsimp only [R, k, c, ban] at hc5_f hk10 ⊢
          rw [if_neg (by rw [hc5_f]; simp), if_neg hk10] at hchk
          exact hchk
        have ha_ge : k / 2 ≤ R.countP fun m => m.testBit a := by omega
        have hk2_le5 : k / 2 ≤ 5 := by omega
        have ha_bit : ((getMaskAt c (k / 2)) &&& ban).testBit a = true := by
          rw [Nat.testBit_and, getMaskAt_ge R a (k / 2) ha' hk2_le5 ha_ge, hban a ha' hax hay]; rfl
        have hu_nz : (((getMaskAt c (k / 2)) &&& ban) == 0) = false := by
          apply beq_false_of_ne; intro h0'; rw [h0'] at ha_bit; simp at ha_bit
        rw [if_neg (by rw [hu_nz]; simp)] at hchk2
        have hchk3 := allMaskBits_ok _ _ hchk2 ha' ha_bit
        dsimp only at hchk3
        let da := R.countP fun m => m.testBit a
        let need := if k - 1 ≤ da then 0 else k - 1 - da
        have hneed_le : need ≤ R.countP fun m => m.testBit b := by dsimp only [need]; split_ifs <;> omega
        have hneed_le5 : need ≤ 5 := by dsimp only [need]; split_ifs <;> omega
        have hab_bit : (1 <<< a).testBit b = false := by
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [show a ≠ b by omega]
        have hb_bit : ((getMaskAt c need) &&& ban &&& (ALL171 ^^^ (1 <<< a))).testBit b = true := by
          simp only [c, Nat.testBit_and, Nat.testBit_xor, getMaskAt_ge R b need hb' hneed_le5 hneed_le,
            hban b hb' hbx hby, ALL171_bit hb', hab_bit]; rfl
        have hv_nz : (((getMaskAt c need) &&& ban &&& (ALL171 ^^^ (1 <<< a))) == 0) = false := by
          apply beq_false_of_ne; intro h0'; rw [h0'] at hb_bit; simp at hb_bit
        change (if ((getMaskAt c need) &&& ban &&& (ALL171 ^^^ (1 <<< a))) == 0 then true else _) = true at hchk3
        rw [if_neg (by rw [hv_nz]; simp)] at hchk3
        have hchk4 := allMaskBits_ok _ _ hchk3 hb' hb_bit
        exact of_decide_eq_true hchk4
      have h2_total : 2 ≤ (R.countP fun m => m.testBit u == m.testBit v) + quadGuar x y u v := by
        by_cases hdv_le : dv ≤ du
        · exact hbound_ordered u v hu' hv' hxu.symm hyu.symm hxv.symm hyv.symm huv hdv_le (by omega)
        · rw [hcnt_symm, hquad_symm]
          exact hbound_ordered v u hv' hu' hxv.symm hyv.symm hxu.symm hyu.symm huv.symm (by omega) (by omega)
      -- Now bound quadGuar x y u v by variable rows!
      have hqp0 : ∀ w1 w2, isQuadPair 0 w1 w2 = true → (w1 ∈ z.1 ↔ w2 ∉ z.1) := by
        intro w1 w2 hp
        simp only [isQuadPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
        obtain ⟨h46, h21, h106⟩ := hq0
        rcases hp with (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
        · exact ⟨fun _ => h46, fun _ => h19⟩
        · exact ⟨fun h => (h46 h).elim, fun h => (h h19).elim⟩
        · exact h21
        · exact iff_not_symm h21
        · exact h106
        · exact iff_not_symm h106
      have hqp1 : ∀ w1 w2, isQuadPair 1 w1 w2 = true → (w1 ∈ z.2.1 ↔ w2 ∉ z.2.1) := by
        intro w1 w2 hp; simp [isQuadPair] at hp
      have hqp2 : ∀ w1 w2, isQuadPair 2 w1 w2 = true → (w1 ∈ z.2.2 ↔ w2 ∉ z.2.2) := by
        intro w1 w2 hp
        simp only [isQuadPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hq2
        · exact iff_not_symm hq2
      let V0 := ({94, 95} : Finset ℕ).filter fun i => sepP (tabOf z i) x y ∧ ¬ sepP (tabOf z i) u v
      let V1 := ({138, 140} : Finset ℕ).filter fun i => sepP (tabOf z i) x y ∧ ¬ sepP (tabOf z i) u v
      let V2 := ({175, 176} : Finset ℕ).filter fun i => sepP (tabOf z i) x y ∧ ¬ sepP (tabOf z i) u v
      have hv0 : quadGuarAt 0 x y u v ≤ V0.card :=
        quadGuarAt_sound 0 H0L.toFinset z.1 94 95 (by omega) h0 (fun w hw => HMask0_iff hw) hqp0 hx' hy' hu' hv' (tabOf z) (by simp [tabOf]) (by simp [tabOf, h0_eq])
      have hv1 : quadGuarAt 1 x y u v ≤ V1.card :=
        quadGuarAt_sound 1 H1L.toFinset z.2.1 138 140 (by omega) h1 (fun w hw => HMask1_iff hw) hqp1 hx' hy' hu' hv' (tabOf z) (by simp [tabOf]) (by simp [tabOf, h1_eq])
      have hv2 : quadGuarAt 2 x y u v ≤ V2.card :=
        quadGuarAt_sound 2 H2L.toFinset z.2.2 175 176 (by omega) h2 (fun w hw => HMask2_iff hw) hqp2 hx' hy' hu' hv' (tabOf z) (by simp [tabOf]) (by simp [tabOf, h2_eq])
      have hd01 : Disjoint V0 V1 := Finset.disjoint_left.mpr fun i a b => by simp [V0, V1] at a b; omega
      have hd02 : Disjoint (V0 ∪ V1) V2 := Finset.disjoint_left.mpr fun i a b => by simp [V0, V1, V2] at a b; omega
      have hdF : Disjoint Sfix (V0 ∪ V1 ∪ V2) := Finset.disjoint_left.mpr fun i a b => by
        simp only [Sfix, V0, V1, V2, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at a b
        rcases b with ((⟨rfl | rfl, _⟩ | ⟨rfl | rfl, _⟩) | ⟨rfl | rfl, _⟩) <;> simp at a
      have hsubAll : Sfix ∪ (V0 ∪ V1 ∪ V2) ⊆ I.filter fun i => sepP (tabOf z i) x y ∧ ¬ sepP (tabOf z i) u v := by
        intro i hi
        simp only [Sfix, V0, V1, V2, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton] at hi ⊢
        rcases hi with h | ((⟨hi, hp⟩ | ⟨hi, hp⟩) | ⟨hi, hp⟩)
        · exact ⟨h.1, h.2.2.2.2.2.2.2⟩
        · exact ⟨Finset.mem_range.mpr (by rcases hi with rfl | rfl <;> omega), hp⟩
        · exact ⟨Finset.mem_range.mpr (by rcases hi with rfl | rfl <;> omega), hp⟩
        · exact ⟨Finset.mem_range.mpr (by rcases hi with rfl | rfl <;> omega), hp⟩
      calc 2 ≤ (R.countP fun m => m.testBit u == m.testBit v) + quadGuar x y u v := h2_total
        _ ≤ Sfix.card + (V0.card + V1.card + V2.card) := by unfold quadGuar; omega
        _ = (Sfix ∪ (V0 ∪ V1 ∪ V2)).card := by
            rw [Finset.card_union_of_disjoint hdF, Finset.card_union_of_disjoint hd02,
                Finset.card_union_of_disjoint hd01]
        _ ≤ (I.filter fun i => sepP (tabOf z i) x y ∧ ¬ sepP (tabOf z i) u v).card :=
            Finset.card_le_card hsubAll
  intro x hx y hy u hu v hv hxy hxu hxv hyu hyv huv
  have hx' := Finset.mem_range.mp hx
  have hy' := Finset.mem_range.mp hy
  have hu' := Finset.mem_range.mp hu
  have hv' := Finset.mem_range.mp hv
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact hmain x y u v hx' hy' hu' hv' hlt hxu hxv hyu hyv huv
  · have hEq : (I.filter fun i => sepP (tabOf z i) x y ∧ ¬ sepP (tabOf z i) u v) =
        (I.filter fun i => sepP (tabOf z i) y x ∧ ¬ sepP (tabOf z i) u v) := by
      ext i
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ => and_congr_left' ⟨iff_not_symm, iff_not_symm⟩
    rw [hEq]
    exact hmain y x u v hy' hx' hu' hv' hgt hyu hyv hxu hxv huv

-- Necessity witnesses!
def fixTriCnt (x y u : ℕ) : ℕ :=
  (fixMasks).countP fun m => (m.testBit x != m.testBit y) && (m.testBit x != m.testBit u)

def fixQuadCnt (x y u v : ℕ) : ℕ :=
  (fixMasks).countP fun m => (m.testBit x != m.testBit y) && (m.testBit u == m.testBit v)

lemma wit_fixCnt_ok :
    fixTriCnt 19 73 103 = 1 ∧ fixTriCnt 21 20 106 = 1 ∧ fixTriCnt 22 20 110 = 1 ∧ fixTriCnt 46 44 112 = 1 ∧
    fixTriCnt 24 54 150 = 1 ∧ fixTriCnt 52 14 134 = 1 ∧ fixTriCnt 93 48 111 = 1 ∧
    fixTriCnt 7 5 89 = 1 ∧ fixTriCnt 7 30 108 = 1 ∧ fixTriCnt 34 32 128 = 1 ∧ fixTriCnt 42 41 169 = 1 ∧
    fixQuadCnt 17 19 16 46 = 1 ∧ fixQuadCnt 20 21 0 22 = 1 ∧ fixQuadCnt 84 110 55 106 = 1 ∧
    fixQuadCnt 141 162 142 169 = 1 := by decide +kernel

lemma fixIds_card_eq (P : Finset ℕ → Prop) [DecidablePred P]
    (z : Finset ℕ × Finset ℕ × Finset ℕ) (pM : ℕ → Bool)
    (hiff : ∀ j < 173, P (tabOf z (fixIds.getD j 0)) ↔ pM (fm j) = true) :
    (I.filter fun i => i ≠ 94 ∧ i ≠ 95 ∧ i ≠ 138 ∧ i ≠ 140 ∧ i ≠ 175 ∧ i ≠ 176 ∧ P (tabOf z i)).card =
      fixMasks.countP pM := by
  let Fset := I.filter fun i => i ≠ 94 ∧ i ≠ 95 ∧ i ≠ 138 ∧ i ≠ 140 ∧ i ≠ 175 ∧ i ≠ 176 ∧ P (tabOf z i)
  let L := (List.range 173).filter fun j => pM (fm j)
  have hlenM : fixMasks.length = 173 := by decide +kernel
  have hcnt : fixMasks.countP pM = L.length := by
    rw [List.countP_eq_length_filter]
    have hmap : fixMasks = (List.range 173).map fm := by
      refine List.ext_getElem (by simp [hlenM]) fun j hj1 hj2 => ?_
      simp only [List.getElem_map, List.getElem_range, fm]
      exact (List.getD_eq_getElem fixMasks 0 hj1).symm
    rw [hmap, List.filter_map, List.length_map]
    rfl
  rw [hcnt]
  let L' := L.map fun j => fixIds.getD j 0
  have hnd : L'.Nodup := by
    refine List.Nodup.map_on ?_ ((List.nodup_range).filter _)
    intro a ha b hb hab
    have ha' := List.mem_range.mp (List.mem_filter.mp ha).1
    have hb' := List.mem_range.mp (List.mem_filter.mp hb).1
    exact (List.Nodup.getElem_inj_iff fixIds_nodup).mp (by simpa [List.getD_eq_getElem, fixIds_len, ha', hb'] using hab)
  have hEq : Fset = L'.toFinset := by
    ext i
    simp only [Fset, L', L, Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hiI, h1, h2, h3, h4, h5, h6, hP⟩
      have hi' := Finset.mem_range.mp hiI
      rcases fixPos_ok ⟨i, hi'⟩ with rfl | rfl | rfl | rfl | rfl | rfl | ⟨hpos, heq⟩
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
      · exact (h3 rfl).elim
      · exact (h4 rfl).elim
      · exact (h5 rfl).elim
      · exact (h6 rfl).elim
      · refine ⟨fixPosL.getD i 173, ⟨hpos, ?_⟩, heq⟩
        exact (hiff _ hpos).mp (by rwa [heq])
    · rintro ⟨j, ⟨hj, hpm⟩, rfl⟩
      have hmem : fixIds.getD j 0 ∈ fixIds := by
        rw [List.getD_eq_getElem _ _ (by rw [fixIds_len]; exact hj)]
        exact List.getElem_mem _
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fixIds_not_var _ hmem
      exact ⟨fixId_mem_I hj, h1, h2, h3, h4, h5, h6, (hiff j hj).mpr hpm⟩
  change Fset.card = L.length
  rw [hEq, List.toFinset_card_of_nodup hnd, List.length_map]

lemma tri_nec_pair {z : Finset ℕ × Finset ℕ × Finset ℕ}
    (h0 : z.1 ⊆ H0L.toFinset) (h1 : z.2.1 ⊆ H1L.toFinset) (h2 : z.2.2 ⊆ H2L.toFinset)
    (htri : triP z)
    (x y w : ℕ) (hx : x < 171) (hy : y < 171) (hw : w < 171)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hfix : fixTriCnt x y w = 1)
    (hy0 : y ∉ H0L.toFinset) (hy1 : y ∉ H1L.toFinset) (hy2 : y ∉ H2L.toFinset)
    (k : ℕ)
    (hk : (k = 0 ∧ x ∈ H0L.toFinset ∧ w ∈ H0L.toFinset ∧ x ∉ H1L.toFinset ∧ x ∉ H2L.toFinset ∧ w ∉ H1L.toFinset ∧ w ∉ H2L.toFinset) ∨
          (k = 1 ∧ x ∈ H1L.toFinset ∧ w ∈ H1L.toFinset ∧ x ∉ H0L.toFinset ∧ x ∉ H2L.toFinset ∧ w ∉ H0L.toFinset ∧ w ∉ H2L.toFinset) ∨
          (k = 2 ∧ x ∈ H2L.toFinset ∧ w ∈ H2L.toFinset ∧ x ∉ H0L.toFinset ∧ x ∉ H1L.toFinset ∧ w ∉ H0L.toFinset ∧ w ∉ H1L.toFinset)) :
    (k = 0 → (x ∈ z.1 ↔ w ∉ z.1)) ∧
    (k = 1 → (x ∈ z.2.1 ↔ w ∉ z.2.1)) ∧
    (k = 2 → (x ∈ z.2.2 ↔ w ∉ z.2.2)) := by
  classical
  have hge2 := htri x (Finset.mem_range.mpr hx) y (Finset.mem_range.mpr hy) w (Finset.mem_range.mpr hw) hxy hxw hyw
  let Fset := I.filter fun i => i ≠ 94 ∧ i ≠ 95 ∧ i ≠ 138 ∧ i ≠ 140 ∧ i ≠ 175 ∧ i ≠ 176 ∧
    (sepP (tabOf z i) x y ∧ sepP (tabOf z i) x w)
  have hFcard : Fset.card = 1 := by
    rw [← hfix]
    refine fixIds_card_eq (fun S => sepP S x y ∧ sepP S x w) z
      (fun m => (m.testBit x != m.testBit y) && (m.testBit x != m.testBit w)) ?_
    intro j hj
    rw [tabOf_fixId z hj, sepP_oldRow_fixId_iff hj hx hy, sepP_oldRow_fixId_iff hj hx hw, Bool.and_eq_true]
  let Vset := ({94, 95, 138, 140, 175, 176} : Finset ℕ).filter fun i =>
    sepP (tabOf z i) x y ∧ sepP (tabOf z i) x w
  have hsub : (I.filter fun i => sepP (tabOf z i) x y ∧ sepP (tabOf z i) x w) ⊆ Fset ∪ Vset := by
    intro i hi
    simp only [Fset, Vset, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    by_cases hv : i = 94 ∨ i = 95 ∨ i = 138 ∨ i = 140 ∨ i = 175 ∨ i = 176
    · exact Or.inr ⟨hv, hi.2⟩
    · push_neg at hv; exact Or.inl ⟨hi.1, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2, hi.2⟩
  have hVpos : 0 < Vset.card := by
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le Fset Vset)
    omega
  obtain ⟨i, hiV⟩ := Finset.card_pos.mp hVpos
  simp only [Vset, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hiV
  obtain ⟨hi_mem, hxyS, hxwS⟩ := hiV
  have hmiss : ∀ (H U : Finset ℕ), U ⊆ H → x ∉ H → y ∉ H → ¬ sepP U x y ∧ ¬ sepP (H \ U) x y := by
    intro H U hUH hxH hyH
    have hxU : x ∉ U := fun h => hxH (hUH h)
    have hyU : y ∉ U := fun h => hyH (hUH h)
    have hxS : x ∉ H \ U := fun h => hxH (Finset.mem_sdiff.mp h).1
    have hyS : y ∉ H \ U := fun h => hyH (Finset.mem_sdiff.mp h).1
    simp [sepP, hxU, hyU, hxS, hyS]
  have hhit : ∀ (H U : Finset ℕ), U ⊆ H → x ∈ H → w ∈ H → y ∉ H →
      ((sepP U x y ∧ sepP U x w) ∨ (sepP (H \ U) x y ∧ sepP (H \ U) x w)) → (x ∈ U ↔ w ∉ U) := by
    intro H U hUH hxH hwH hyH h
    have hyU : y ∉ U := fun h' => hyH (hUH h')
    have hyS : y ∉ H \ U := fun h' => hyH (Finset.mem_sdiff.mp h').1
    rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · have hxU : x ∈ U := h1'.mpr hyU
      exact ⟨fun _ => h2'.mp hxU, fun _ => hxU⟩
    · have hxS : x ∈ H \ U := h1'.mpr hyS
      have hnxU : x ∉ U := (Finset.mem_sdiff.mp hxS).2
      have hnwS : w ∉ H \ U := h2'.mp hxS
      have hwU : w ∈ U := by by_contra h'; exact hnwS (Finset.mem_sdiff.mpr ⟨hwH, h'⟩)
      exact ⟨fun h' => (hnxU h').elim, fun h' => (h' hwU).elim⟩
  rcases hk with ⟨rfl, hx0, hw0, hx1, hx2, _, _⟩ | ⟨rfl, hx1, hw1, hx0, hx2, _, _⟩ | ⟨rfl, hx2, hw2, hx0, hx1, _, _⟩
  · refine ⟨fun _ => hhit H0L.toFinset z.1 h0 hx0 hw0 hy0 ?_, fun h => by omega, fun h => by omega⟩
    rcases hi_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · left; simpa [tabOf] using And.intro hxyS hxwS
    · right; simpa [tabOf, h0_eq] using And.intro hxyS hxwS
    · exact ((hmiss _ _ h1 hx1 hy1).1 (by simpa [tabOf] using hxyS)).elim
    · exact ((hmiss _ _ h1 hx1 hy1).2 (by simpa [tabOf, h1_eq] using hxyS)).elim
    · exact ((hmiss _ _ h2 hx2 hy2).1 (by simpa [tabOf] using hxyS)).elim
    · exact ((hmiss _ _ h2 hx2 hy2).2 (by simpa [tabOf, h2_eq] using hxyS)).elim
  · refine ⟨fun h => by omega, fun _ => hhit H1L.toFinset z.2.1 h1 hx1 hw1 hy1 ?_, fun h => by omega⟩
    rcases hi_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ((hmiss _ _ h0 hx0 hy0).1 (by simpa [tabOf] using hxyS)).elim
    · exact ((hmiss _ _ h0 hx0 hy0).2 (by simpa [tabOf, h0_eq] using hxyS)).elim
    · left; simpa [tabOf] using And.intro hxyS hxwS
    · right; simpa [tabOf, h1_eq] using And.intro hxyS hxwS
    · exact ((hmiss _ _ h2 hx2 hy2).1 (by simpa [tabOf] using hxyS)).elim
    · exact ((hmiss _ _ h2 hx2 hy2).2 (by simpa [tabOf, h2_eq] using hxyS)).elim
  · refine ⟨fun h => by omega, fun h => by omega, fun _ => hhit H2L.toFinset z.2.2 h2 hx2 hw2 hy2 ?_⟩
    rcases hi_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ((hmiss _ _ h0 hx0 hy0).1 (by simpa [tabOf] using hxyS)).elim
    · exact ((hmiss _ _ h0 hx0 hy0).2 (by simpa [tabOf, h0_eq] using hxyS)).elim
    · exact ((hmiss _ _ h1 hx1 hy1).1 (by simpa [tabOf] using hxyS)).elim
    · exact ((hmiss _ _ h1 hx1 hy1).2 (by simpa [tabOf, h1_eq] using hxyS)).elim
    · left; simpa [tabOf] using And.intro hxyS hxwS
    · right; simpa [tabOf, h2_eq] using And.intro hxyS hxwS

lemma quad_nec_pair {z : Finset ℕ × Finset ℕ × Finset ℕ}
    (h0 : z.1 ⊆ H0L.toFinset) (h1 : z.2.1 ⊆ H1L.toFinset) (h2 : z.2.2 ⊆ H2L.toFinset)
    (hquad : quadP z)
    (x y u v : ℕ) (hx : x < 171) (hy : y < 171) (hu : u < 171) (hv : v < 171)
    (hxy : x ≠ y) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v)
    (hfix : fixQuadCnt x y u v = 1)
    (hx0 : x ∉ H0L.toFinset) (hx1 : x ∉ H1L.toFinset) (hx2 : x ∉ H2L.toFinset)
    (hu0 : u ∉ H0L.toFinset) (hu1 : u ∉ H1L.toFinset) (hu2 : u ∉ H2L.toFinset)
    (k : ℕ)
    (hk : (k = 0 ∧ y ∈ H0L.toFinset ∧ v ∈ H0L.toFinset ∧ y ∉ H1L.toFinset ∧ y ∉ H2L.toFinset) ∨
          (k = 2 ∧ y ∈ H2L.toFinset ∧ v ∈ H2L.toFinset ∧ y ∉ H0L.toFinset ∧ y ∉ H1L.toFinset)) :
    (k = 0 → (y ∈ z.1 ↔ v ∉ z.1)) ∧
    (k = 2 → (y ∈ z.2.2 ↔ v ∉ z.2.2)) := by
  classical
  have hge2 := hquad x (Finset.mem_range.mpr hx) y (Finset.mem_range.mpr hy)
    u (Finset.mem_range.mpr hu) v (Finset.mem_range.mpr hv) hxy hxu hxv hyu hyv huv
  let Fset := I.filter fun i => i ≠ 94 ∧ i ≠ 95 ∧ i ≠ 138 ∧ i ≠ 140 ∧ i ≠ 175 ∧ i ≠ 176 ∧
    (sepP (tabOf z i) x y ∧ ¬ sepP (tabOf z i) u v)
  have hFcard : Fset.card = 1 := by
    rw [← hfix]
    refine fixIds_card_eq (fun S => sepP S x y ∧ ¬ sepP S u v) z
      (fun m => (m.testBit x != m.testBit y) && (m.testBit u == m.testBit v)) ?_
    intro j hj
    rw [tabOf_fixId z hj, sepP_oldRow_fixId_iff hj hx hy, sepP_oldRow_fixId_iff hj hu hv, Bool.and_eq_true]
    cases (fm j).testBit u <;> cases (fm j).testBit v <;> simp
  let Vset := ({94, 95, 138, 140, 175, 176} : Finset ℕ).filter fun i =>
    sepP (tabOf z i) x y ∧ ¬ sepP (tabOf z i) u v
  have hsub : (I.filter fun i => sepP (tabOf z i) x y ∧ ¬ sepP (tabOf z i) u v) ⊆ Fset ∪ Vset := by
    intro i hi
    simp only [Fset, Vset, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    by_cases hv' : i = 94 ∨ i = 95 ∨ i = 138 ∨ i = 140 ∨ i = 175 ∨ i = 176
    · exact Or.inr ⟨hv', hi.2⟩
    · push_neg at hv'; exact Or.inl ⟨hi.1, hv'.1, hv'.2.1, hv'.2.2.1, hv'.2.2.2.1, hv'.2.2.2.2.1, hv'.2.2.2.2.2, hi.2⟩
  have hVpos : 0 < Vset.card := by
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le Fset Vset)
    omega
  obtain ⟨i, hiV⟩ := Finset.card_pos.mp hVpos
  simp only [Vset, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hiV
  obtain ⟨hi_mem, hxyS, huvS⟩ := hiV
  have hmiss : ∀ (H U : Finset ℕ), U ⊆ H → x ∉ H → y ∉ H → ¬ sepP U x y ∧ ¬ sepP (H \ U) x y := by
    intro H U hUH hxH hyH
    have hxU : x ∉ U := fun h => hxH (hUH h)
    have hyU : y ∉ U := fun h => hyH (hUH h)
    have hxS : x ∉ H \ U := fun h => hxH (Finset.mem_sdiff.mp h).1
    have hyS : y ∉ H \ U := fun h => hyH (Finset.mem_sdiff.mp h).1
    simp [sepP, hxU, hyU, hxS, hyS]
  have hhit : ∀ (H U : Finset ℕ), U ⊆ H → x ∉ H → u ∉ H → y ∈ H → v ∈ H →
      ((sepP U x y ∧ ¬ sepP U u v) ∨ (sepP (H \ U) x y ∧ ¬ sepP (H \ U) u v)) → (y ∈ U ↔ v ∉ U) := by
    intro H U hUH hxH huH hyH hvH h
    have hxU : x ∉ U := fun h' => hxH (hUH h')
    have huU : u ∉ U := fun h' => huH (hUH h')
    have hxS : x ∉ H \ U := fun h' => hxH (Finset.mem_sdiff.mp h').1
    have huS : u ∉ H \ U := fun h' => huH (Finset.mem_sdiff.mp h').1
    rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · have hyU : y ∈ U := by by_contra h'; exact hxU (h1'.mpr h')
      have hnvU : v ∉ U := by intro hvU; exact h2' ⟨fun h' => (huU h').elim, fun h' => (h' hvU).elim⟩
      exact ⟨fun _ => hnvU, fun _ => hyU⟩
    · have hyS : y ∈ H \ U := by by_contra h'; exact hxS (h1'.mpr h')
      have hnyU : y ∉ U := (Finset.mem_sdiff.mp hyS).2
      have hnvS : v ∉ H \ U := by intro hvS; exact h2' ⟨fun h' => (huS h').elim, fun h' => (h' hvS).elim⟩
      have hvU : v ∈ U := by by_contra h'; exact hnvS (Finset.mem_sdiff.mpr ⟨hvH, h'⟩)
      exact ⟨fun h' => (hnyU h').elim, fun h' => (h' hvU).elim⟩
  rcases hk with ⟨rfl, hy0, hv0, hy1, hy2⟩ | ⟨rfl, hy2, hv2, hy0, hy1⟩
  · refine ⟨fun _ => hhit H0L.toFinset z.1 h0 hx0 hu0 hy0 hv0 ?_, fun h => by omega⟩
    rcases hi_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · left; simpa [tabOf] using And.intro hxyS huvS
    · right; simpa [tabOf, h0_eq] using And.intro hxyS huvS
    · exact ((hmiss _ _ h1 hx1 hy1).1 (by simpa [tabOf] using hxyS)).elim
    · exact ((hmiss _ _ h1 hx1 hy1).2 (by simpa [tabOf, h1_eq] using hxyS)).elim
    · exact ((hmiss _ _ h2 hx2 hy2).1 (by simpa [tabOf] using hxyS)).elim
    · exact ((hmiss _ _ h2 hx2 hy2).2 (by simpa [tabOf, h2_eq] using hxyS)).elim
  · refine ⟨fun h => by omega, fun _ => hhit H2L.toFinset z.2.2 h2 hx2 hu2 hy2 hv2 ?_⟩
    rcases hi_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ((hmiss _ _ h0 hx0 hy0).1 (by simpa [tabOf] using hxyS)).elim
    · exact ((hmiss _ _ h0 hx0 hy0).2 (by simpa [tabOf, h0_eq] using hxyS)).elim
    · exact ((hmiss _ _ h1 hx1 hy1).1 (by simpa [tabOf] using hxyS)).elim
    · exact ((hmiss _ _ h1 hx1 hy1).2 (by simpa [tabOf, h1_eq] using hxyS)).elim
    · left; simpa [tabOf] using And.intro hxyS huvS
    · right; simpa [tabOf, h2_eq] using And.intro hxyS huvS

lemma tri_iff {z : Finset ℕ × Finset ℕ × Finset ℕ}
    (h0 : z.1 ⊆ H0L.toFinset) (h1 : z.2.1 ⊆ H1L.toFinset) (h2 : z.2.2 ⊆ H2L.toFinset)
    (h19 : 19 ∈ z.1) (h24 : 24 ∈ z.2.1) (h7 : 7 ∈ z.2.2) :
    triP z ↔ tri0P z.1 ∧ tri1P z.2.1 ∧ tri2P z.2.2 := by
  constructor
  · intro ht
    have hw := wit_fixCnt_ok
    have p19 := (tri_nec_pair h0 h1 h2 ht 19 73 103 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw.1 (by decide) (by decide) (by decide) 0 (Or.inl (by decide))).1 rfl
    have p21 := (tri_nec_pair h0 h1 h2 ht 21 20 106 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw.2.1 (by decide) (by decide) (by decide) 0 (Or.inl (by decide))).1 rfl
    have p22 := (tri_nec_pair h0 h1 h2 ht 22 20 110 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw.2.2.1 (by decide) (by decide) (by decide) 0 (Or.inl (by decide))).1 rfl
    have p46 := (tri_nec_pair h0 h1 h2 ht 46 44 112 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw.2.2.2.1 (by decide) (by decide) (by decide) 0 (Or.inl (by decide))).1 rfl
    have p24 := (tri_nec_pair h0 h1 h2 ht 24 54 150 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw.2.2.2.2.1 (by decide) (by decide) (by decide) 1 (Or.inr (Or.inl (by decide)))).2.1 rfl
    have p52 := (tri_nec_pair h0 h1 h2 ht 52 14 134 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw.2.2.2.2.2.1 (by decide) (by decide) (by decide) 1 (Or.inr (Or.inl (by decide)))).2.1 rfl
    have p93 := (tri_nec_pair h0 h1 h2 ht 93 48 111 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) 1 (Or.inr (Or.inl (by decide)))).2.1 rfl
    have p7a := (tri_nec_pair h0 h1 h2 ht 7 5 89 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) 2 (Or.inr (Or.inr (by decide)))).2.2 rfl
    have p7b := (tri_nec_pair h0 h1 h2 ht 7 30 108 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) 2 (Or.inr (Or.inr (by decide)))).2.2 rfl
    have p34 := (tri_nec_pair h0 h1 h2 ht 34 32 128 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) 2 (Or.inr (Or.inr (by decide)))).2.2 rfl
    have p42 := (tri_nec_pair h0 h1 h2 ht 42 41 169 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) 2 (Or.inr (Or.inr (by decide)))).2.2 rfl
    exact ⟨⟨p19.mp h19, p21, p22, p46⟩, ⟨p24.mp h24, p52, p93⟩, ⟨p7a.mp h7, p7b.mp h7, p34, p42⟩⟩
  · rintro ⟨ht0, ht1, ht2⟩
    exact tri_suff h0 h1 h2 h19 h24 h7 ht0 ht1 ht2

lemma quad_iff {z : Finset ℕ × Finset ℕ × Finset ℕ}
    (h0 : z.1 ⊆ H0L.toFinset) (h1 : z.2.1 ⊆ H1L.toFinset) (h2 : z.2.2 ⊆ H2L.toFinset)
    (h19 : 19 ∈ z.1) :
    quadP z ↔ quad0P z.1 ∧ quad2P z.2.2 := by
  constructor
  · intro hq
    have hw := wit_fixCnt_ok
    have q19 := (quad_nec_pair h0 h1 h2 hq 17 19 16 46 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 0 (Or.inl (by decide))).1 rfl
    have q21 := (quad_nec_pair h0 h1 h2 hq 20 21 0 22 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 0 (Or.inl (by decide))).1 rfl
    have q110 := (quad_nec_pair h0 h1 h2 hq 84 110 55 106 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 0 (Or.inl (by decide))).1 rfl
    have q141 := (quad_nec_pair h0 h1 h2 hq 162 141 142 169 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
      have : fixQuadCnt 162 141 142 169 = 1 := by decide +kernel
      exact this) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 2 (Or.inr (by decide))).2 rfl
    exact ⟨⟨q19.mp h19, q21, iff_not_symm q110⟩, q141⟩
  · rintro ⟨hq0, hq2⟩
    exact quad_suff h0 h1 h2 h19 hq0 hq2

end OA05Proof
